import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s1095578 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128108474212521) (lf 155653) (lf 155653)) (node (lf 125905424130211) (lf 3227943) (lf 125905424130211) (lf 125905424130211)) (node (lf 34638576050203) (lf 136349643374616) (lf 34638576050203) (lf 34638576050203)) (lf 8855378520966094717072)) (node (node (lf 1695919) (lf 132507192090831) (lf 1695919) (lf 1695919)) (node (lf 128104984289417) (lf 3391829) (lf 128104984289417) (lf 128104984289417)) (node (lf 69823216672815) (lf 131954281152576) (lf 69823216672815) (lf 69823216672815)) (lf 1117015867454570696)) (node (node (lf 7895918115861830975622) (lf 8121032793) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452267) (lf 3383707) (lf 16040452267) (lf 16040452267)) (lf 15235342531) (lf 140202699612319)) (node (node (lf 12684861589) (lf 141303419248833) (lf 12684861589) (lf 12684861589)) (node (lf 1396149973103861782) (lf 13422878792) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 128106595147913) (lf 128108474179749))) (node (node (node (lf 172037) (lf 130307900334251) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 3178801) (lf 56627600613411) (lf 56627600613411)) (node (lf 855787295844221098) (lf 139649252048936) (lf 855787295844221098) (lf 855787295844221098)) (lf 52232641372183)) (node (node (lf 10403094675) (lf 9372026984762365821102) (lf 10403094675) (lf 10403094675)) (node (lf 102815948431523) (lf 3342685) (lf 102815948431523) (lf 102815948431523)) (node (lf 140200551833775) (lf 15301640276) (lf 140200551833775) (lf 140200551833775)) (lf 120960977617050)) (node (node (lf 119307817394327) (lf 17181802684) (lf 119307817394327) (lf 119307817394327)) (node (lf 97318524526761) (lf 11274616837) (lf 97318524526761) (lf 97318524526761)) (lf 1026932878649892996) (lf 53332555735073)) (node (node (lf 10671579287) (lf 3383707) (lf 10671579287) (lf 10671579287)) (node (lf 855784546461073558) (lf 16644104312) (lf 855784546461073558) (lf 855784546461073558)) (lf 1486237360290627650) (lf 128108608643271))) (node (node (node (lf 40134926082057) (lf 132507057873125) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338427555) (lf 3178813) (lf 127005338427555) (lf 127005338427555)) (node (lf 106115557187765) (lf 105565330604086) (lf 106115557187765) (lf 106115557187765)) (lf 999917328870719638)) (node (node (lf 83417800140907063963435012) (lf 111225898279995991998988336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703013) (lf 3506535) (lf 3288703013) (lf 3288703013)) (node (lf 70922862567457) (lf 126458467762266) (lf 70922862567457) (lf 70922862567457)) (lf 15101304989)) (node (node (lf 50029725442067) (lf 140754603065534) (lf 50029725442067) (lf 50029725442067)) (node (lf 12148170915) (lf 14630469637) (lf 12148170915) (lf 12148170915)) (lf 127007083520195) (lf 123709890961617)) (node (node (lf 87046200935750735069642768) (lf 3358995) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 66524279119913) (lf 688145) (lf 66524279119913) (lf 66524279119913)) (lf 15906611405) (lf 57731273498697))) (node (node (node (lf 1417349) (lf 69826572574827) (lf 1417349) (lf 1417349)) (node (lf 89464347826474012186542088) (lf 3260743) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7084401006900703232156) (lf 119859250413626) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 48933972287513)) (node (node (lf 47830836371475) (lf 8892402629997261095088) (lf 47830836371475) (lf 47830836371475)) (node (lf 8707709976289488486564) (lf 3506545) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 106115557171377) (lf 128658296356966) (lf 106115557171377) (lf 106115557171377)) (lf 69825364451359)) (node (node (lf 837756402579759250) (lf 17249067249) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996995733) (lf 1187847) (lf 103915996995733) (lf 103915996995733)) (lf 40136939708425) (lf 15504007363)) (node (node (lf 12013838499) (lf 3522841) (lf 12013838499) (lf 12013838499)) (node (lf 106115288703129) (lf 17046683665) (lf 106115288703129) (lf 106115288703129)) (lf 1071978771065200838) (lf 66527500509225)))) (node (node (node (node (lf 1204357) (lf 136904835670185) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 3457321) (lf 99517413531813) (lf 99517413531813)) (node (lf 1414163272302936090) (lf 102265856147496) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 14698602707)) (node (node (lf 270353) (lf 140203907735759) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 3539285) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691405471) (lf 117661166649416) (lf 106115691405471) (lf 106115691405471)) (lf 1794139)) (node (node (lf 18143619768341) (lf 141303956054201) (lf 18143619768341) (lf 18143619768341)) (node (lf 8781505959783715651750) (lf 3506559) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 55530236715075) (lf 8265145767599913156766)) (node (node (lf 1302559) (lf 3195139) (lf 1302559) (lf 1302559)) (node (lf 105015777091763) (lf 14362402902) (lf 105015777091763) (lf 105015777091763)) (lf 119310502109321) (lf 1044961022799544484))) (node (node (node (lf 1220741) (lf 130857723322538) (lf 1220741) (lf 1220741)) (node (lf 56628003266595) (lf 3424565) (lf 56628003266595) (lf 56628003266595)) (node (lf 855786745484361882) (lf 109963242962996) (lf 855786745484361882) (lf 855786745484361882)) (lf 12617996333166656798742)) (node (node (lf 12013723795) (lf 70926084202605) (lf 12013723795) (lf 12013723795)) (node (lf 129204361715875) (lf 3440993) (lf 129204361715875) (lf 129204361715875)) (node (lf 9371810785588751548574) (lf 16643981396) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 53332555817037)) (node (node (lf 88520954912905) (lf 2089087) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849705) (lf 12214255621) (lf 132503030849705) (lf 132503030849705)) (lf 47834058006599) (lf 106389051217826615441096736)) (node (node (lf 14966579351) (lf 3178765) (lf 14966579351) (lf 14966579351)) (node (lf 31339772813337) (lf 11274616849) (lf 31339772813337) (lf 31339772813337)) (lf 761933) (lf 128108608413863))) (node (node (node (lf 110512261243017) (lf 130307900350637) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 3375425) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 103916399665325) (lf 119858981978166) (lf 103916399665325) (lf 103916399665325)) (lf 66526426882133)) (node (node (lf 702645114753925252) (lf 132507192107217) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7315365933) (lf 3441003) (lf 7315365933) (lf 7315365933)) (node (lf 96718788228421268288241712) (lf 139652607492186) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 53332690034767)) (node (node (lf 50031738740763) (lf 2105473) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388627) (lf 15301640197) (lf 12282388627) (lf 12282388627)) (lf 118211393151171) (lf 141302345441441)) (node (node (lf 123708011454621) (lf 3178773) (lf 123708011454621) (lf 123708011454621)) (node (lf 66524279021593) (lf 14630920282) (lf 66524279021593) (lf 66524279021593)) (lf 5436465223) (lf 62129454243881))) (node (node (node (lf 1679533) (lf 62129856897103) (lf 1679533) (lf 1679533)) (node (lf 101716168335525) (lf 3424585) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738356244511) (lf 128655343566906) (lf 35738356244511) (lf 35738356244511)) (lf 66526963769369)) (node (node (lf 84023517438318590189256710) (lf 1859795) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449485359) (lf 3252619) (lf 7449485359) (lf 7449485359)) (node (lf 9445602264933595545760) (lf 131957099724906) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 123710025195727)) (node (node (lf 2214830107) (lf 141304358969569) (lf 2214830107) (lf 2214830107)) (node (lf 101716973625493) (lf 10201653272) (lf 101716973625493) (lf 101716973625493)) (lf 99135164195684672269221896) (lf 8634112179769926238370)) (node (node (lf 15235080355) (lf 3277083) (lf 15235080355) (lf 15235080355)) (node (lf 136901614280857) (lf 100065759117336) (lf 136901614280857) (lf 136901614280857)) (lf 53331750395977) (lf 128108608659625)))) (node (node (node (node (lf 1335431) (lf 9150634525732254580904) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 3195179) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105016045559963) (lf 117659019165736) (lf 105016045559963) (lf 105016045559963)) (lf 14698569875)) (node (node (lf 1319057) (lf 131407411994799) (lf 1319057) (lf 1319057)) (node (lf 32438613270563) (lf 3473751) (lf 32438613270563) (lf 32438613270563)) (node (lf 140200686117047) (lf 126457259802696) (lf 140200686117047) (lf 140200686117047)) (lf 1558297154291458074)) (node (node (lf 84628054144109948558278664) (lf 140754200232120) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 62125695688745) (lf 1089543) (lf 62125695688745) (lf 62125695688745)) (lf 97926681079912863791333380) (lf 9371950412022486253726)) (node (node (lf 2080595991) (lf 3285391) (lf 2080595991) (lf 2080595991)) (node (lf 101717107859607) (lf 15301640199) (lf 101717107859607) (lf 101717107859607)) (lf 7969930299079227113608) (lf 61029942616103))) (node (node (node (lf 188423) (lf 62129722712165) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 3473719) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738222026781) (lf 123157382692916) (lf 35738222026781) (lf 35738222026781)) (lf 122610110881991)) (node (node (lf 7748434236364146507923) (lf 62129856913457) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053937981860438178) (lf 3539297) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1581121) (lf 125358687682646) (lf 1581121) (lf 1581121)) (lf 53332555767837)) (node (node (lf 7969714099905612644488) (lf 14093889002892771967038) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607913) (lf 12885426181) (lf 132504104607913) (lf 132504104607913)) (lf 56630151012419) (lf 106390194929469984315408416)) (node (node (lf 35736342749209) (lf 3293453) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524816023607) (lf 12214255633) (lf 66524816023607) (lf 66524816023607)) (lf 7315529805) (lf 1071984270166999238))) (node (node (node (lf 237573) (lf 132507057823917) (lf 237573) (lf 237573)) (node (lf 1384489) (lf 3506497) (lf 1384489) (lf 1384489)) (node (lf 12685107357) (lf 128655075131446) (lf 12685107357) (lf 12685107357)) (lf 53332287348761)) (node (node (lf 1237015) (lf 141303419347177) (lf 1237015) (lf 1237015)) (node (lf 12684992683) (lf 3309933) (lf 12684992683) (lf 12684992683)) (node (lf 96718788228420168508112928) (lf 131956428636256) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 69825498701911)) (node (node (lf 87421711769747) (lf 70927023743073) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482805) (lf 15704342533) (lf 1482805) (lf 1482805)) (lf 7896134315035445444742) (lf 9445746397716005126304)) (node (node (lf 8265006124671624773776) (lf 3227927) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 136901614297269) (lf 15302008932) (lf 136901614297269) (lf 136901614297269)) (lf 7449731143) (lf 66528037642341))) (node (node (node (lf 1302673) (lf 69826438324327) (lf 1302673) (lf 1302673)) (node (lf 101716168335497) (lf 3162443) (lf 101716168335497) (lf 101716168335497)) (node (lf 69823350956087) (lf 109964048269376) (lf 69823350956087) (lf 69823350956087)) (lf 123709622509721)) (node (node (lf 100615985504407) (lf 991333) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449600047) (lf 3449251) (lf 7449600047) (lf 7449600047)) (node (lf 1597507) (lf 139654083887216) (lf 1597507) (lf 1597507)) (lf 140202833862871)) (node (node (lf 4093878293) (lf 17249018081) (lf 4093878293) (lf 4093878293)) (node (lf 828761849185206420) (lf 12080701492) (lf 828761849185206420) (lf 828761849185206420)) (lf 114912455614661) (lf 130307766132963)) (node (node (lf 1351717) (lf 3178785) (lf 1351717) (lf 1351717)) (node (lf 136901614182553) (lf 10201235480) (lf 136901614182553) (lf 136901614182553)) (lf 101553310987325458780586000) (lf 136904835915977)))) (node (node (node (node (lf 1597603) (lf 61030211084331) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 3391789) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 105015911276715) (lf 126455112319016) (lf 105015911276715) (lf 105015911276715)) (lf 6241820693)) (node (node (lf 1543675923) (lf 140203773452463) (lf 1543675923) (lf 1543675923)) (node (lf 10994520702001000833058) (lf 3391835) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 105015911309471) (lf 139651399532616) (lf 105015911309471) (lf 105015911309471)) (lf 122610245066907)) (node (node (lf 84628054252200188107194376) (lf 17248919741) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 62126769446957) (lf 1089553) (lf 62126769446957) (lf 62126769446957)) (lf 125907840344261) (lf 53332689952801)) (node (node (lf 10805829787) (lf 3449251) (lf 10805829787) (lf 10805829787)) (node (lf 855785096552530086) (lf 15704580202) (lf 855785096552530086) (lf 855785096552530086)) (lf 8560262142083443753096) (lf 1612349146718330918))) (node (node (node (lf 1237127) (lf 62129722662989) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 3391803) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738221977629) (lf 131953475846196) (lf 35738221977629) (lf 35738221977629)) (lf 999917878962176198)) (node (node (lf 46731190509587) (lf 62129454063665) (lf 46731190509587) (lf 46731190509587)) (node (lf 1417261) (lf 3359079) (lf 1417261) (lf 1417261)) (node (lf 70922862583841) (lf 136353804124246) (lf 70922862583841) (lf 70922862583841)) (lf 123709890977949)) (node (node (lf 1269787) (lf 141304358887615) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497287824) (lf 688133) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 98531217785703672605851654) (lf 141302345490649)) (node (node (lf 53328528777241) (lf 3244303) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737953542185) (lf 12885426193) (lf 35737953542185) (lf 35737953542185)) (lf 14832771277) (lf 1071983720075411622))) (node (node (node (lf 1286289) (lf 15906676909) (lf 1286289) (lf 1286289)) (node (lf 57727649128457) (lf 3260741) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953559213) (lf 105565599039546) (lf 12953559213) (lf 12953559213)) (lf 53332287332425)) (node (node (lf 30238650343447) (lf 141303419314353) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906250925) (lf 3408241) (lf 15906250925) (lf 15906250925)) (node (lf 141300197744829) (lf 128658162139236) (lf 141300197744829) (lf 141300197744829)) (lf 52232909938767)) (node (node (lf 120409073885339) (lf 70926621089857) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447603) (lf 16643981317) (lf 103916265447603) (lf 103916265447603)) (lf 8486466157489704943750) (lf 15772459235)) (node (node (lf 2886000675) (lf 3408153) (lf 2886000675) (lf 2886000675)) (node (lf 101717107875993) (lf 16107044881) (lf 101717107875993) (lf 101717107875993)) (lf 16040730831) (lf 57731139051561))) (node (node (node (lf 1433735) (lf 69826438291535) (lf 1433735) (lf 1433735)) (node (lf 128104984289445) (lf 3178833) (lf 128104984289445) (lf 128104984289445)) (node (lf 34638576148511) (lf 123158187999296) (lf 34638576148511) (lf 34638576148511)) (lf 136904298930377)) (node (node (lf 118208171532435) (lf 827445) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819243183) (lf 3187075) (lf 12819243183) (lf 12819243183)) (lf 13356277955) (lf 122610245099727)) (node (node (lf 14832345243) (lf 17248821441) (lf 14832345243) (lf 14832345243)) (node (lf 34638441930775) (lf 12483354682) (lf 34638441930775) (lf 34638441930775)) (lf 119311039013063) (lf 130307497681061)) (node (node (lf 55528357437477) (lf 3178789) (lf 55528357437477) (lf 55528357437477)) (node (lf 9150449853405299277976) (lf 125354526933016) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 132505178579145) (lf 132506789388489))))) (node (node (node (node (node (lf 286725) (lf 136905372803273) (lf 286725) (lf 286725)) (node (lf 99517413499043) (lf 3375401) (lf 99517413499043) (lf 99517413499043)) (node (lf 11584834534455803985946) (lf 139648178307096) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855446076609906966672)) (node (node (lf 927837191354318982) (lf 140203907735783) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 3424597) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 69823216672799) (lf 136352327729216) (lf 69823216672799) (lf 69823216672799)) (lf 1008925627905540248)) (node (node (lf 7896026205551489900678) (lf 13872528070709319761976) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819226791) (lf 3408255) (lf 12819226791) (lf 12819226791)) (lf 1017928977795809475) (lf 140202699579599)) (node (node (lf 14832345237) (lf 9482770504547611443392) (lf 14832345237) (lf 14832345237)) (node (lf 1396146674501730326) (lf 688135) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 119311039013061) (lf 130307497435301))) (node (node (node (lf 303109) (lf 131407411962027) (lf 303109) (lf 303109)) (node (lf 30239724216359) (lf 3211569) (lf 30239724216359) (lf 30239724216359)) (node (lf 855787295844221082) (lf 100067638165556) (lf 855787295844221082) (lf 855787295844221082)) (lf 1540282755513507910)) (node (node (lf 12013707411) (lf 9372026984762097385646) (lf 12013707411) (lf 12013707411)) (node (lf 129204227498147) (lf 3318163) (lf 129204227498147) (lf 129204227498147)) (node (lf 140200551833759) (lf 15435874388) (lf 140200551833759) (lf 140200551833759)) (lf 122060489244826)) (node (node (lf 101715094462601) (lf 17181671612) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751783085) (lf 11275378728) (lf 106114751783085) (lf 106114751783085)) (lf 1630279) (lf 53332287299617)) (node (node (lf 12819095707) (lf 3178761) (lf 12819095707) (lf 12819095707)) (node (lf 1515577) (lf 17046683655) (lf 1515577) (lf 1515577)) (lf 1486246156383649858) (lf 128108608643239))) (node (node (node (lf 79790579942186610048679940) (lf 16175177963) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875298467) (lf 3277117) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115557187757) (lf 109963377180726) (lf 106115557187757) (lf 106115557187757)) (lf 1777753)) (node (node (lf 99516071190675) (lf 111225898279995991730552880) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315267629) (lf 3539303) (lf 7315267629) (lf 7315267629)) (node (lf 35737953509409) (lf 128657491050586) (lf 35737953509409) (lf 35737953509409)) (lf 1008927827197264028)) (node (node (lf 50031738724379) (lf 140754602934462) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170899) (lf 14630821978) (lf 12148170899) (lf 12148170899)) (lf 118211393167559) (lf 141302345474265)) (node (node (lf 87046201075363972919820304) (lf 3391763) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35737953443865) (lf 1187924) (lf 35737953443865) (lf 35737953443865)) (lf 1062970472298815684) (lf 57731273498665))) (node (node (node (lf 1679493) (lf 62129856929871) (lf 1679493) (lf 1679493)) (node (lf 89464347826477860678582280) (lf 3342663) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1564735) (lf 123157785346106) (lf 1564735) (lf 1564735)) (lf 66526426865689)) (node (node (lf 47832446984211) (lf 9445818464107209818288) (lf 47832446984211) (lf 47832446984211)) (node (lf 1433647) (lf 3539313) (lf 1433647) (lf 1433647)) (node (lf 141300197728441) (lf 131956831289446) (lf 141300197728441) (lf 141300197728441)) (lf 69825364418639)) (node (node (lf 981871590655615122) (lf 17249067233) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 99517816152213) (lf 1105937) (lf 99517816152213) (lf 99517816152213)) (lf 48933703852103) (lf 15504007331)) (node (node (lf 15235063971) (lf 3162395) (lf 15235063971) (lf 15235063971)) (node (lf 136902151184565) (lf 17046839422) (lf 136902151184565) (lf 136902151184565)) (lf 1712209) (lf 132506789404901)))) (node (node (node (node (lf 1335429) (lf 9150666052579048063176) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 3506473) (lf 125905692598437) (lf 125905692598437)) (node (lf 1414164371814563866) (lf 105564391079976) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 14430134467)) (node (node (lf 401425) (lf 140203907735727) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 3359063) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140200686117051) (lf 119860189937736) (lf 140200686117051) (lf 140200686117051)) (lf 6376104027)) (node (node (lf 31338296188951) (lf 136904835801273) (lf 31338296188951) (lf 31338296188951)) (node (lf 1450033) (lf 3539327) (lf 1450033) (lf 1450033)) (lf 46734412161093) (lf 9371954918371161194654)) (node (node (lf 2214846491) (lf 3219847) (lf 2214846491) (lf 2214846491)) (node (lf 101717107957927) (lf 14630838362) (lf 101717107957927) (lf 101717107957927)) (lf 128106595131529) (lf 1062975421309026468))) (node (node (node (lf 1351813) (lf 129758144512170) (lf 1351813) (lf 1351813)) (node (lf 56628540137507) (lf 3359031) (lf 56628540137507) (lf 56628540137507)) (node (lf 1548349) (lf 12080283700) (lf 1548349) (lf 1548349)) (lf 1540282755446259734)) (node (node (lf 14161207443) (lf 62129856946257) (lf 14161207443) (lf 14161207443)) (node (lf 129205167055019) (lf 3473761) (lf 129205167055019) (lf 129205167055019)) (node (lf 9371810785588751483038) (lf 17046683732) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 53332555816989)) (node (node (lf 119307817394325) (lf 1720445434923434078) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751766697) (lf 12214902838) (lf 106114751766697) (lf 106114751766697)) (lf 56630151028807) (lf 106390194929471084095537184)) (node (node (lf 14966841503) (lf 3195149) (lf 14966841503) (lf 14966841503)) (node (lf 66524279136309) (lf 11275477032) (lf 66524279136309) (lf 66524279136309)) (lf 893005) (lf 131407143526599))) (node (node (node (lf 6198790635083801870468) (lf 15906726093) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 3408193) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 103916399665309) (lf 123157516910646) (lf 103916399665309) (lf 103916399665309)) (lf 48934106603545)) (node (node (lf 810731505810817156) (lf 141303419363561) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 90673421238059478307651620) (lf 3457387) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 96718788228421268288241696) (lf 125359358771296) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 69825498701915)) (node (node (lf 50031738707987) (lf 70927023808625) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824099) (lf 15301910628) (lf 12550824099) (lf 12550824099)) (lf 127007486173379) (lf 9445746397716005191888)) (node (node (lf 123708011454617) (lf 3195157) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288719541) (lf 15033171985) (lf 106115288719541) (lf 106115288719541)) (lf 647239) (lf 66527500755017))) (node (node (node (lf 918828892453732484) (lf 62129856897071) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 92919941079177) (lf 3457353) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823350956091) (lf 131953878499386) (lf 69823350956091) (lf 69823350956091)) (lf 66526426767385)) (node (node (lf 84023517546408279781031942) (lf 1859763) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3154468903) (lf 3375481) (lf 3154468903) (lf 3154468903)) (node (lf 9445602264933595480224) (lf 136355146301546) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 140202833862875)) (node (node (lf 4093878299) (lf 141304358969537) (lf 4093878299) (lf 4093878299)) (node (lf 103915996881045) (lf 11274616839) (lf 103915996881045) (lf 103915996881045)) (lf 99135754527523827993837576) (lf 1876069)) (node (node (lf 12013887651) (lf 3408159) (lf 12013887651) (lf 12013887651)) (node (lf 106115288604825) (lf 102264782405656) (lf 106115288604825) (lf 106115288604825)) (lf 62127843418185) (lf 136905372803303)))) (node (node (node (node (lf 1597575) (lf 9150666052579047833768) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 3260715) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916399648939) (lf 119858042454056) (lf 103916399648939) (lf 103916399648939)) (lf 981902380672499858)) (node (node (lf 1450129) (lf 140203773485263) (lf 1450129) (lf 1450129)) (node (lf 58827831877675) (lf 3490135) (lf 58827831877675) (lf 58827831877675)) (node (lf 140200686117039) (lf 128656283091016) (lf 140200686117039) (lf 140200686117039)) (lf 122610379350227)) (node (node (lf 84628054252200188107210772) (lf 136904768684216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62126769446959) (lf 1106053) (lf 62126769446959) (lf 62126769446959)) (lf 97926681115943859833552900) (lf 1843297)) (node (node (lf 4228112407) (lf 3326211) (lf 4228112407) (lf 4228112407)) (node (lf 105015642841239) (lf 15301927012) (lf 105015642841239) (lf 105015642841239)) (lf 8560226109437932765320) (lf 57731273252903))) (node (node (node (lf 319495) (lf 62129722712141) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 3506487) (lf 96218610196643) (lf 96218610196643)) (node (lf 33539064504365) (lf 125356405981236) (lf 33539064504365) (lf 33539064504365)) (lf 122610110881943)) (node (node (lf 1220629) (lf 62129856716849) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 3375461) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 35738356260913) (lf 126458199326806) (lf 35738356260913) (lf 35738356260913)) (lf 12839352759550854397980)) (node (node (lf 7969822186296669536392) (lf 14093889002892771967038) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7084346957107568115856) (lf 12885991488) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 56630687883331) (lf 123710025212121)) (node (node (lf 53328528793625) (lf 3326221) (lf 53328528793625) (lf 53328528793625)) (node (lf 31339772715033) (lf 12215001142) (lf 31339772715033) (lf 31339772715033)) (lf 7315497029) (lf 1071984270166999206))) (node (node (node (lf 368645) (lf 16175177933) (lf 368645) (lf 368645)) (node (lf 26940786663433) (lf 3522881) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115557138605) (lf 131953610063926) (lf 106115557138605) (lf 106115557138605)) (lf 66526426882121)) (node (node (lf 17044108140563) (lf 132507057856721) (lf 17044108140563) (lf 17044108140563)) (node (lf 15906218155) (lf 3342701) (lf 15906218155) (lf 15906218155)) (node (lf 106115691421881) (lf 136354475212896) (lf 106115691421881) (lf 106115691421881)) (lf 53332690001951)) (node (node (lf 120407194837147) (lf 70927023743041) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074917) (lf 15704563818) (lf 4094074917) (lf 4094074917)) (lf 8486430125394151096454) (lf 9445746397715736690848)) (node (node (lf 8265006124671624741008) (lf 3277079) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115288719529) (lf 15435874321) (lf 106115288719529) (lf 106115288719529)) (lf 7449862223) (lf 62129454227529))) (node (node (node (lf 1433745) (lf 61030076833871) (lf 1433745) (lf 1433745)) (node (lf 128105521160359) (lf 3195211) (lf 128105521160359) (lf 128105521160359)) (node (lf 69823350956079) (lf 12885590080) (lf 69823350956079) (lf 69823350956079)) (lf 136903762043081)) (node (node (lf 118208171548823) (lf 991317) (lf 118208171548823) (lf 118208171548823)) (node (lf 91277957943850287122169894) (lf 3473785) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 4765294659) (lf 139654620758136) (lf 4765294659) (lf 4765294659)) (lf 123710025162911)) (node (node (lf 10805813403) (lf 17249018049) (lf 10805813403) (lf 10805813403)) (node (lf 846776247694688404) (lf 12214255623) (lf 846776247694688404) (lf 846776247694688404)) (lf 119310502125765) (lf 128108474425541)) (node (node (lf 29139809902627) (lf 3211553) (lf 29139809902627) (lf 29139809902627)) (node (lf 7084382990303170461848) (lf 117657945423896) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 101553901283135817486237712) (lf 136904835915945)))) (node (node (node (node (lf 873787397950718084) (lf 7315742763) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 3457325) (lf 1368103) (lf 1368103)) (node (lf 105015911276699) (lf 128654135607336) (lf 105015911276699) (lf 105015911276699)) (lf 5704818709)) (node (node (lf 1812127763) (lf 9372026984762366017742) (lf 1812127763) (lf 1812127763)) (node (lf 10994736874783114616866) (lf 3440987) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 140200551866551) (lf 14362001492) (lf 140200551866551) (lf 140200551866551)) (lf 122060556427474)) (node (node (lf 88520954929301) (lf 17248788669) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446953) (lf 1187973) (lf 62126769446953) (lf 62126769446953)) (lf 918844288368394372) (lf 70925010329633)) (node (node (lf 10805829783) (lf 3482023) (lf 10805829783) (lf 10805829783)) (node (lf 855785096552530070) (lf 16107044871) (lf 855785096552530070) (lf 855785096552530070)) (lf 7181393997) (lf 1612345848116068390))) (node (node (node (lf 1368199) (lf 62129722662957) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 3440955) (lf 127005338443943) (lf 127005338443943)) (node (lf 11658630518499585654812) (lf 136351522422836) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 999917878962176150)) (node (node (lf 29139004497941) (lf 111225898279995991999184976) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703019) (lf 3408231) (lf 3288703019) (lf 3288703019)) (node (lf 35738222010401) (lf 139652339056726) (lf 35738222010401) (lf 35738222010401)) (lf 14832853197)) (node (node (lf 32437673631771) (lf 141304358756543) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855301943827363070096) (lf 1089620) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 98531217821735768159698950) (lf 123710025179297)) (node (node (lf 53330676293661) (lf 3260687) (lf 53330676293661) (lf 53330676293661)) (node (lf 35737953542169) (lf 12886089792) (lf 35737953542169) (lf 35737953542169)) (lf 15906513101) (lf 1908841))) (node (node (node (lf 1417361) (lf 8855504637150434525356) (lf 1417361) (lf 1417361)) (node (lf 89462576903014139050622984) (lf 3342661) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12953559197) (lf 109963645616186) (lf 12953559197) (lf 12953559197)) (lf 66526963769429)) (node (node (lf 47830836387863) (lf 141303419117745) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992677) (lf 3441009) (lf 12684992677) (lf 12684992677)) (node (lf 141300197744825) (lf 131956697071716) (lf 141300197744825) (lf 141300197744825)) (lf 69825364451415)) (node (node (lf 120407194820755) (lf 70926620958785) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973740197) (lf 16644087928) (lf 101716973740197) (lf 101716973740197)) (lf 1646665) (lf 15369789635)) (node (node (lf 1306066984232058915) (lf 3424537) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 136901614297257) (lf 16107315312) (lf 136901614297257) (lf 136901614297257)) (lf 14966972615) (lf 66528037642313))) (node (node (node (lf 1695879) (lf 69826438291503) (lf 1695879) (lf 1695879)) (node (lf 128104447385737) (lf 3244369) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823216705591) (lf 125357211287616) (lf 69823216705591) (lf 69823216705591)) (lf 123709622395033)) (node (node (lf 118209782145171) (lf 696373) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040468655) (lf 3219847) (lf 16040468655) (lf 16040468655)) (lf 14161584323) (lf 140202699612375)) (node (node (lf 10805813397) (lf 141303956250849) (lf 10805813397) (lf 10805813397)) (node (lf 31339772698647) (lf 12885426183) (lf 31339772698647) (lf 31339772698647)) (lf 128107132035271) (lf 125909316706469)) (node (node (lf 55528894308389) (lf 3195173) (lf 55528894308389) (lf 55528894308389)) (node (lf 1531963) (lf 126454038577176) (lf 1531963) (lf 1531963)) (lf 132506252353741) (lf 132506789388457))))) (node (node (node (node (node (lf 548869) (lf 136905372803241) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 3408169) (lf 125905692565667) (lf 125905692565667)) (node (lf 1414164371881812010) (lf 98967321215016) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 8855446076609906933904)) (node (node (lf 1187857) (lf 132507192058063) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123428) (lf 3473749) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691405495) (lf 139650862661696) (lf 106115691405495) (lf 106115691405495)) (lf 1117015867454570648)) (node (node (lf 7896026205551422750854) (lf 141303956185305) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040452263) (lf 3441023) (lf 16040452263) (lf 16040452263)) (lf 1613893) (lf 140202699579551)) (node (node (lf 14832607389) (lf 3162371) (lf 14832607389) (lf 14832607389)) (node (lf 11437260579666835849238) (lf 1106004) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 128107132035269) (lf 1062977070778040516))) (node (node (node (lf 565253) (lf 130857723322594) (lf 565253) (lf 565253)) (node (lf 56628003282983) (lf 3375413) (lf 56628003282983) (lf 56628003282983)) (node (lf 855787295844155546) (lf 102266661453876) (lf 855787295844155546) (lf 855787295844155546)) (lf 1540282755513507862)) (node (node (lf 14161191059) (lf 9372022478413690945710) (lf 14161191059) (lf 14161191059)) (node (lf 129205167038635) (lf 3375457) (lf 129205167038635) (lf 129205167038635)) (node (lf 7084410014100092207262) (lf 15704342612) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1810525)) (node (node (lf 119307280507017) (lf 15839494332) (lf 119307280507017) (lf 119307280507017)) (node (lf 132503030849709) (lf 12080021509) (lf 132503030849709) (lf 132503030849709)) (lf 47833655337027) (lf 70925010214945)) (node (node (lf 14966579355) (lf 3211529) (lf 14966579355) (lf 14966579355)) (node (lf 35737953558581) (lf 17046757502) (lf 35737953558581) (lf 35737953558581)) (lf 1679437) (lf 131407277777095))) (node (node (node (lf 79791760533807327459983364) (lf 15906726117) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 3309885) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115557187741) (lf 12214501430) (lf 106115557187741) (lf 106115557187741)) (lf 53332287348821)) (node (node (lf 99516339626131) (lf 111225898279994892218925104) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009381) (lf 3359083) (lf 4094009381) (lf 4094009381)) (node (lf 70922862469153) (lf 131956025983066) (lf 70922862469153) (lf 70922862469153)) (lf 1826911)) (node (node (lf 32437673615379) (lf 1153061708313116862) (lf 32437673615379) (lf 32437673615379)) (node (lf 12550856883) (lf 15033171973) (lf 12550856883) (lf 12550856883)) (lf 127007486189767) (lf 123709890961569)) (node (node (lf 106113677910169) (lf 3424531) (lf 106113677910169) (lf 106113677910169)) (node (lf 66524816023593) (lf 14362001425) (lf 66524816023593) (lf 66524816023593)) (lf 1695823) (lf 66528037642343))) (node (node (node (lf 1417373) (lf 62129856929839) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678565896) (lf 3375433) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35738356244535) (lf 125356808634426) (lf 35738356244535) (lf 35738356244535)) (lf 66526963769417)) (node (node (lf 47832447049751) (lf 9445818464106941382832) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719399) (lf 3277173) (lf 3288719399) (lf 3288719399)) (node (lf 7121298999747529801888) (lf 136354877866086) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 69825364418591)) (node (node (lf 981886983952629915) (lf 17249067201) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447589) (lf 1187975) (lf 103916265447589) (lf 103916265447589)) (lf 57729259986953) (lf 15772442819)) (node (node (lf 11476983971) (lf 3195163) (lf 11476983971) (lf 11476983971)) (node (lf 101716973658265) (lf 92369177608216) (lf 101716973658265) (lf 101716973658265)) (lf 53331750412361) (lf 136904835916005)))) (node (node (node (node (lf 1597573) (lf 9150666052579048063144) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 3522857) (lf 125906229469349) (lf 125906229469349)) (node (lf 105016045559987) (lf 109962437656616) (lf 105016045559987) (lf 105016045559987)) (lf 14430134419)) (node (node (lf 663569) (lf 140203773485287) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 3408215) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691372719) (lf 123158724870216) (lf 106115691372719) (lf 106115691372719)) (lf 52233044189211)) (node (node (lf 48930482233367) (lf 140754200363224) (lf 48930482233367) (lf 48930482233367)) (node (lf 62125695688749) (lf 57349) (lf 62125695688749) (lf 62125695688749)) (lf 55530505183301) (lf 9371954918371161129118)) (node (node (lf 2214846487) (lf 3227907) (lf 2214846487) (lf 2214846487)) (node (lf 105015777091751) (lf 15033171975) (lf 105015777091751) (lf 105015777091751)) (lf 128107668971721) (lf 1062977070777794724))) (node (node (node (lf 1613957) (lf 130857656139946) (lf 1613957) (lf 1613957)) (node (lf 56628540203047) (lf 3408183) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738222026805) (lf 117659824472116) (lf 35738222026805) (lf 35738222026805)) (lf 122610110882003)) (node (node (lf 12013756563) (lf 62129856946225) (lf 12013756563) (lf 12013756563)) (node (lf 129205167022243) (lf 3490145) (lf 129205167022243) (lf 129205167022243)) (node (lf 9371810785588483047582) (lf 119861129461846) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 51133398294557)) (node (node (lf 119307280490633) (lf 1720445434923434046) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030833321) (lf 12482723845) (lf 132503030833321) (lf 132503030833321)) (lf 56630687899719) (lf 106390194929471084095471648)) (node (node (lf 8191210140627843104918) (lf 3244301) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35737953558569) (lf 12080021521) (lf 35737953558569) (lf 35737953558569)) (lf 5436448837) (lf 127008828350631))) (node (node (node (lf 7379382255801213173892) (lf 15906726061) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707362447494) (lf 3440961) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12685107381) (lf 125356540198966) (lf 12685107381) (lf 12685107381)) (lf 53332287348809)) (node (node (lf 810733704834072708) (lf 132507192074449) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11879686315) (lf 3506539) (lf 11879686315) (lf 11879686315)) (node (lf 96718788228421268288176160) (lf 126458870415456) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 53332690034719)) (node (node (lf 10404224882845128286226) (lf 70927023808609) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824083) (lf 15435874309) (lf 12550824083) (lf 12550824083)) (lf 127008023044291) (lf 8302034753247350751392)) (node (node (lf 7084274890716363292816) (lf 3162391) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 101717107974313) (lf 15033573472) (lf 101717107974313) (lf 101717107974313)) (lf 909391) (lf 66527500754985))) (node (node (node (lf 647215) (lf 69826572574799) (lf 647215) (lf 647215)) (node (lf 128104447402149) (lf 3490121) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738356211759) (lf 136351925076026) (lf 35738356211759) (lf 35738356211759)) (lf 123709622509769)) (node (node (lf 100615582834835) (lf 1728691) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243495) (lf 3408249) (lf 4228243495) (lf 4228243495)) (node (lf 9445602264933327044768) (lf 139653681234026) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 123710025195679)) (node (node (lf 4093911069) (lf 141304358904001) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163571364) (lf 11275395112) (lf 846777897163571364) (lf 846777897163571364)) (lf 99135754527527676485877768) (lf 59930162274341)) (node (node (lf 15235113123) (lf 3440927) (lf 15235113123) (lf 15235113123)) (node (lf 136902151184553) (lf 105563317338136) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192781) (lf 132506789404873)))) (node (node (node (node (lf 1335443) (lf 1925227) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 3309867) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103916399648923) (lf 123156577386536) (lf 103916399648923) (lf 103916399648923)) (lf 5973385285)) (node (node (lf 1712273) (lf 140203773485231) (lf 1712273) (lf 1712273)) (node (lf 58827831894059) (lf 3539287) (lf 58827831894059) (lf 58827831894059)) (node (lf 140200686117023) (lf 131954818023496) (lf 140200686117023) (lf 140200686117023)) (lf 122610379350171)) (node (node (lf 84628054252196339615170568) (lf 1153058409375531192) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737416605737) (lf 139269) (lf 35737416605737) (lf 35737416605737)) (lf 125907571876035) (lf 70925010329693)) (node (node (lf 6375596055) (lf 3350935) (lf 6375596055) (lf 6375596055)) (node (lf 105015642742935) (lf 15435874311) (lf 105015642742935) (lf 105015642742935)) (lf 8560262138234951729288) (lf 61029808136231))) (node (node (node (lf 581639) (lf 62129722712109) (lf 581639) (lf 581639)) (node (lf 100616656707747) (lf 3522871) (lf 100616656707747) (lf 100616656707747)) (node (lf 33539064504349) (lf 126455917625396) (lf 33539064504349) (lf 33539064504349)) (lf 119311441649815)) (node (node (lf 29138736029715) (lf 62129722695729) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944578930204834) (lf 3391845) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 70922862583869) (lf 128657222615126) (lf 70922862583869) (lf 70922862583869)) (lf 123709890977997)) (node (node (lf 7969822190145161576584) (lf 1720444884026638398) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8855234388183685070992) (lf 13422362629) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 56630687948871) (lf 141302345490653)) (node (node (lf 53330676293663) (lf 3162383) (lf 53330676293663) (lf 53330676293663)) (node (lf 66524279136297) (lf 12482723857) (lf 66524279136297) (lf 66524279136297)) (lf 7315628109) (lf 1044962122311188646))) (node (node (node (lf 630789) (lf 16175177901) (lf 630789) (lf 630789)) (node (lf 57727649128487) (lf 3547567) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115557138589) (lf 136351656640566) (lf 106115557138589) (lf 106115557138589)) (lf 48934106505241)) (node (node (lf 30238247673875) (lf 132507057856689) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686309) (lf 3285391) (lf 11879686309) (lf 11879686309)) (node (lf 106115691421873) (lf 139653010145376) (lf 106115691421873) (lf 106115691421873)) (lf 69825498701903)) (node (node (lf 102814874558611) (lf 70927023611969) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557072917) (lf 16107044869) (lf 3557072917) (lf 3557072917)) (lf 8486466154191170060422) (lf 9445746396616225063072)) (node (node (lf 8265006124671490523280) (lf 3326231) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115288719513) (lf 15436226662) (lf 106115288719513) (lf 106115288719513)) (lf 14027448519) (lf 62129454227497))) (node (node (node (lf 1695889) (lf 61030076833839) (lf 1695889) (lf 1695889)) (node (lf 128104447402121) (lf 3244363) (lf 128104447402121) (lf 128104447402121)) (node (lf 69823350956063) (lf 117660629778496) (lf 69823350956063) (lf 69823350956063)) (lf 119311441666201)) (node (node (lf 118209782161559) (lf 991285) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702699) (lf 3506553) (lf 11879702699) (lf 11879702699)) (lf 565315) (lf 140202833862863)) (node (node (lf 10537361557) (lf 17248952545) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163456660) (lf 12214919222) (lf 846777897163456660) (lf 846777897163456660)) (lf 128106595147973) (lf 128108474425509)) (node (node (lf 55528088969251) (lf 3277089) (lf 55528088969251) (lf 55528088969251)) (node (lf 9150449853405433594024) (lf 119856968712216) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 101553901350691461298487312) (lf 128108608430249)))) (node (node (node (node (lf 1089541) (lf 1630363545496281130) (lf 1089541) (lf 1089541)) (node (lf 25841275035683) (lf 3522861) (lf 25841275035683) (lf 25841275035683)) (node (lf 105015911211163) (lf 131952670539816) (lf 105015911211163) (lf 105015911211163)) (lf 12544200349672429617172)) (node (node (lf 1234000593027235859) (lf 9372026984762366017710) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 102816082665643) (lf 3473755) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200551866543) (lf 14630469716) (lf 140200551866543) (lf 140200551866543)) (lf 999920078253867162)) (node (node (lf 84122774184073) (lf 15906611389) (lf 84122774184073) (lf 84122774184073)) (node (lf 91880723694654925561987088) (lf 10200743941) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1026930679425286276) (lf 53332555800657)) (node (node (lf 12819112095) (lf 3514795) (lf 12819112095) (lf 12819112095)) (node (lf 828762948696850582) (lf 16107233392) (lf 828762948696850582) (lf 828762948696850582)) (lf 7181393999) (lf 13208364209916567142438))) (node (node (node (lf 1630343) (lf 13429720636300764741676) (lf 1630343) (lf 1630343)) (node (lf 127005875314855) (lf 3473723) (lf 127005875314855) (lf 127005875314855)) (node (lf 11658617006051033448476) (lf 139650057355316) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 972895731106496662)) (node (node (lf 46731190542357) (lf 111225898279995991999184944) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009387) (lf 3424615) (lf 4094009387) (lf 4094009387)) (node (lf 35738221944865) (lf 123159932829786) (lf 35738221944865) (lf 35738221944865)) (lf 14832853149)) (node (node (lf 50029859676187) (lf 140203773386943) (lf 50029859676187) (lf 50029859676187)) (node (lf 12282405043) (lf 14362001413) (lf 12282405043) (lf 12282405043)) (lf 113812943986883) (lf 141302345490641)) (node (node (lf 53330676293657) (lf 3293455) (lf 53330676293657) (lf 53330676293657)) (node (lf 66524816023605) (lf 13422362641) (lf 66524816023605) (lf 66524816023605)) (lf 14832738501) (lf 62129454243941))) (node (node (node (lf 1679505) (lf 1957999) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582308) (lf 3211591) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12685058221) (lf 12482936890) (lf 12685058221) (lf 12685058221)) (lf 53332287332377)) (node (node (lf 47832447000599) (lf 9445818464107210014928) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906218149) (lf 3457393) (lf 15906218149) (lf 15906218149)) (node (lf 141300197744817) (lf 136354743648356) (lf 141300197744817) (lf 141300197744817)) (lf 52232909938719)) (node (node (lf 120409073901723) (lf 70926084087873) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973740181) (lf 17046683653) (lf 101716973740181) (lf 101716973740181)) (lf 44535120453701) (lf 15369789603)) (node (node (lf 11208532131) (lf 3473689) (lf 11208532131) (lf 11208532131)) (node (lf 136901614297241) (lf 16643981329) (lf 136901614297241) (lf 136901614297241)) (lf 16040714439) (lf 66528037642281))) (node (node (node (lf 1433759) (lf 132507192090855) (lf 1433759) (lf 1433759)) (node (lf 101716705222793) (lf 3342673) (lf 101716705222793) (lf 101716705222793)) (node (lf 69823216705583) (lf 126456722931776) (lf 69823216705583) (lf 69823216705583)) (lf 136904298930329)) (node (node (lf 118209782210711) (lf 1675405038791065652) (lf 118209782210711) (lf 118209782210711)) (node (lf 11745452199) (lf 3416479) (lf 11745452199) (lf 11745452199)) (lf 15235326147) (lf 122610245099679)) (node (node (lf 12684894365) (lf 141303956250817) (lf 12684894365) (lf 12684894365)) (node (lf 34638307581975) (lf 12886007872) (lf 34638307581975) (lf 34638307581975)) (lf 128107668906183) (lf 130307766132933)) (node (node (lf 88255274414894044026257412) (lf 3227941) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638710399003) (lf 128653061865496) (lf 34638710399003) (lf 34638710399003)) (lf 132506252353737) (lf 136904835899593))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 132506789159081) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 3424553) (lf 125906229436579) (lf 125906229436579)) (node (lf 1414164371881811994) (lf 100066832859176) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8855446076609772716176)) (node (node (lf 139273) (lf 132507192058031) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 3490133) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691405487) (lf 13422461000) (lf 106115691405487) (lf 106115691405487)) (lf 1117015867454455960)) (node (node (lf 1253401) (lf 141303956185273) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 3473791) (lf 16040583343) (lf 16040583343)) (lf 46734143692867) (lf 9371954918371161194702)) (node (node (lf 8117414157133615939732) (lf 3187075) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1396149973036613654) (lf 14362001415) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 128107668906181) (lf 1062977070778040484))) (node (node (node (lf 1122437) (lf 1071986469458690218) (lf 1122437) (lf 1122437)) (node (lf 56628540153895) (lf 3391797) (lf 56628540153895) (lf 56628540153895)) (node (lf 846779546229620890) (lf 105565196386356) (lf 846779546229620890) (lf 846779546229620890)) (lf 1540279456911376406)) (node (node (lf 10403111059) (lf 1974385) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 3408225) (lf 102816082649251) (lf 102816082649251)) (node (lf 9371810785588751548590) (lf 16107044948) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 53332555817045)) (node (node (lf 119309428007063) (lf 140753327849660) (lf 119309428007063) (lf 119309428007063)) (node (lf 106114751783081) (lf 12080685108) (lf 106114751783081) (lf 106114751783081)) (lf 56629748359235) (lf 106390194929471084095537232)) (node (node (lf 12819095703) (lf 3227913) (lf 12819095703) (lf 12819095703)) (node (lf 31339772813353) (lf 10201735192) (lf 31339772813353) (lf 31339772813353)) (lf 663629) (lf 131407277777063))) (node (node (node (lf 79791760605864921497911300) (lf 130307900350669) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6715398561535624495238) (lf 3350935) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953559227) (lf 117659958689846) (lf 12953559227) (lf 12953559227)) (lf 48934106603593)) (node (node (lf 99516339658901) (lf 132507192107241) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234853) (lf 3391851) (lf 7315234853) (lf 7315234853)) (node (lf 96716463925156082222497824) (lf 136354072559706) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 53332690034775)) (node (node (lf 50029859659795) (lf 140203706269886) (lf 50029859659795) (lf 50029859659795)) (node (lf 12282388643) (lf 15033475168) (lf 12282388643) (lf 12282388643)) (lf 127008023060679) (lf 141302345474257)) (node (node (lf 106113677893785) (lf 3522835) (lf 106113677893785) (lf 106113677893785)) (node (lf 66524816023577) (lf 14362484822) (lf 66524816023577) (lf 66524816023577)) (lf 663631) (lf 62129454243913))) (node (node (node (lf 1679517) (lf 69826572574823) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 3408201) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356244527) (lf 126456320278586) (lf 35738356244527) (lf 35738356244527)) (lf 53332287234073)) (node (node (lf 84022336846697872777953286) (lf 9445818463007429755056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228259887) (lf 3342709) (lf 4228259887) (lf 4228259887)) (node (lf 9445602264933595545776) (lf 139653412798566) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 123710025195735)) (node (node (lf 1286173) (lf 141304358969585) (lf 1286173) (lf 1286173)) (node (lf 103916265447573) (lf 10200743943) (lf 103916265447573) (lf 103916265447573)) (lf 99135754527527676485877828) (lf 15772442787)) (node (node (lf 12013854883) (lf 3244315) (lf 12013854883) (lf 12013854883)) (node (lf 136901614280873) (lf 98966247473176) (lf 136901614280873) (lf 136901614280873)) (lf 62128917192783) (lf 128108608659657)))) (node (node (node (node (lf 1204359) (lf 8855486620552901755048) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 3162411) (lf 125906229502117) (lf 125906229502117)) (node (lf 105016045559979) (lf 11274977320) (lf 105016045559979) (lf 105016045559979)) (lf 14698569923)) (node (node (lf 1187977) (lf 131407411994831) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 3424599) (lf 1400875) (lf 1400875)) (node (lf 106115691372703) (lf 125357748158536) (lf 106115691372703) (lf 106115691372703)) (lf 6241869851)) (node (node (lf 48932092846103) (lf 140754200363192) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737416622121) (lf 1105925) (lf 35737416622121) (lf 35737416622121)) (lf 55531042054213) (lf 9371954918370892693662)) (node (node (lf 4228128799) (lf 3252619) (lf 4228128799) (lf 4228128799)) (node (lf 105015777091735) (lf 15033491552) (lf 105015777091735) (lf 105015777091735)) (lf 8560262142083443769540) (lf 1892455))) (node (node (node (lf 73735) (lf 1941613) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 3424567) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738222026797) (lf 119858847760436) (lf 35738222026797) (lf 35738222026797)) (lf 119311441748119)) (node (node (lf 14161240211) (lf 62129856913489) (lf 14161240211) (lf 14161240211)) (node (lf 837765199746654370) (lf 3514795) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 9371806279240076607646) (lf 123159664394326) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 53332555767885)) (node (node (lf 6789122479188201341064) (lf 1720445434923302974) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607917) (lf 12483338298) (lf 132504104607917) (lf 132504104607917)) (lf 47834057990211) (lf 106390194929471083827036192)) (node (node (lf 1318945) (lf 3260685) (lf 1318945) (lf 1318945)) (node (lf 35737953558553) (lf 12080783412) (lf 35737953558553) (lf 35737953558553)) (lf 6241787981) (lf 131407143297191))) (node (node (node (lf 7379454313395251101828) (lf 16175177957) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707295297670) (lf 3473729) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12685107373) (lf 126456051843126) (lf 12685107373) (lf 12685107373)) (lf 66526963769431)) (node (node (lf 810733705035423876) (lf 141303419363537) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11611234469) (lf 3539307) (lf 11611234469) (lf 11611234469)) (node (lf 96718788228421268019740704) (lf 128657893703776) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 53332690001999)) (node (node (lf 10404368998033204142098) (lf 70927023808577) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 6863008549520194945170) (lf 15436128358) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 127008023109831) (lf 9445746397716005191840)) (node (node (lf 8264866511433774596240) (lf 3211543) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 101717107974297) (lf 15301640209) (lf 101717107974297) (lf 101717107974297)) (lf 6375989319) (lf 57731273269289))) (node (node (node (lf 9961593105864873607174) (lf 69826572574767) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289447) (lf 3539273) (lf 128104984289447) (lf 128104984289447)) (node (lf 35738356211743) (lf 139650460008506) (lf 35738356211743) (lf 35738356211743)) (lf 136904298930391)) (node (node (lf 118207768879251) (lf 15168323762) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468967) (lf 3424633) (lf 7449468967) (lf 7449468967)) (node (lf 9445602263833815416992) (lf 136355548954736) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 123710025162959)) (node (node (lf 6241394717) (lf 17249018097) (lf 6241394717) (lf 6241394717)) (node (lf 846777897163571348) (lf 12080021511) (lf 846777897163571348) (lf 846777897163571348)) (lf 99135754527527676485861384) (lf 13134568226422339960868)) (node (node (lf 8338730055520019054755) (lf 3522847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 136902151184537) (lf 109961363914776) (lf 136902151184537) (lf 136902151184537)) (lf 62128917192777) (lf 132506789404841)))) (node (node (node (node (lf 1597587) (lf 7449976939) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 3326251) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399583387) (lf 125355600674856) (lf 103916399583387) (lf 103916399583387)) (lf 51132995510293)) (node (node (lf 1204243) (lf 140203773452495) (lf 1204243) (lf 1204243)) (node (lf 58827831861283) (lf 3359067) (lf 58827831861283) (lf 58827831861283)) (node (lf 105015911309487) (lf 136352864600136) (lf 105015911309487) (lf 105015911309487)) (lf 121510733439131)) (node (node (lf 84628054252200188107210760) (lf 17248919773) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 62125695672361) (lf 1187845) (lf 62125695672361) (lf 62125695672361)) (lf 125907840311491) (lf 53332690051105)) (node (node (lf 86441664369572614550798358) (lf 3416479) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 7010591510958326464662) (lf 15436144742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8560262142083443769480) (lf 1612349146718330950))) (node (node (node (lf 1122439) (lf 59930565189677) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 3359035) (lf 127004935774371) (lf 127004935774371)) (node (lf 35738221977645) (lf 128654940913716) (lf 35738221977645) (lf 35738221977645)) (lf 122609976533143)) (node (node (lf 46730922074131) (lf 62129722499121) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064422562) (lf 3424613) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 35738356162593) (lf 131955757547606) (lf 35738356162593) (lf 35738356162593)) (lf 15101305051)) (node (node (lf 7969822190145161560200) (lf 141304358887647) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8855301943827497320592) (lf 13422862408) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 98530627489893313900199942) (lf 123710025179345)) (node (node (lf 35736342732825) (lf 3211535) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524279136281) (lf 12483436602) (lf 66524279136281) (lf 66524279136281)) (lf 14027432133) (lf 1071984270166769830))) (node (node (node (lf 9887797121271134814212) (lf 15906676941) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31338833174537) (lf 3178821) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953559221) (lf 139650191573046) (lf 12953559221) (lf 12953559221)) (lf 66526426882073)) (node (node (lf 47830433718291) (lf 141303419314385) (lf 47830433718291) (lf 47830433718291)) (node (lf 12685025453) (lf 3375473) (lf 12685025453) (lf 12685025453)) (node (lf 106115691421857) (lf 126459138850916) (lf 106115691421857) (lf 106115691421857)) (lf 69825498701855)) (node (node (lf 120407060603027) (lf 70926621089889) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608667668) (lf 16107217008) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8486466157489772093574) (lf 15504023779)) (node (node (lf 1335331) (lf 3375385) (lf 1335331) (lf 1335331)) (node (lf 136902151184567) (lf 15704662122) (lf 136902151184567) (lf 136902151184567)) (lf 14966989007) (lf 66527500738601))) (node (node (node (lf 1302663) (lf 69826438324271) (lf 1302663) (lf 1302663)) (node (lf 101716705222821) (lf 3342667) (lf 101716705222821) (lf 101716705222821)) (node (lf 34638576148527) (lf 119859653066816) (lf 34638576148527) (lf 34638576148527)) (lf 136903762043033)) (node (node (lf 100615985488019) (lf 827477) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702695) (lf 3539321) (lf 11879702695) (lf 11879702695)) (lf 581699) (lf 140202833862815)) (node (node (lf 12684861595) (lf 17248952513) (lf 12684861595) (lf 12684861595)) (node (lf 1499191) (lf 12482723847) (lf 1499191) (lf 1499191)) (lf 110514274869385) (lf 130307497681093)) (node (node (lf 29140078370853) (lf 3391779) (lf 29140078370853) (lf 29140078370853)) (node (lf 9150449853405433495704) (lf 123155503644696) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 123709085556937) (lf 136905372803301)))) (node (node (node (node (lf 73733) (lf 131407546245291) (lf 73733) (lf 73733)) (node (lf 30239321546787) (lf 3522863) (lf 30239321546787) (lf 30239321546787)) (node (lf 102816351084699) (lf 136350717116456) (lf 102816351084699) (lf 102816351084699)) (lf 1761367)) (node (node (lf 10134659219) (lf 8855513644349823500462) (lf 10134659219) (lf 10134659219)) (node (lf 129204361732267) (lf 3490139) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200551866527) (lf 15033172052) (lf 140200551866527) (lf 140200551866527)) (lf 122060556427418)) (node (node (lf 119307280507029) (lf 17181802716) (lf 119307280507029) (lf 119307280507029)) (node (lf 91882494649641645491191824) (lf 10201636888) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1026932878448541828) (lf 70925010313297)) (node (node (lf 14966595743) (lf 3547567) (lf 14966595743) (lf 14966595743)) (node (lf 855785096552431766) (lf 16643981319) (lf 855785096552431766) (lf 855785096552431766)) (lf 7181393987) (lf 1612349146650951718))) (node (node (node (lf 1122313) (lf 13429734148748914294828) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 3522875) (lf 100617059360931) (lf 100617059360931)) (node (lf 11658630518499183001628) (lf 102266795671606) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 999917878962077846)) (node (node (lf 46732801155093) (lf 111225344864161882050265136) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234859) (lf 3457383) (lf 7315234859) (lf 7315234859)) (node (lf 70922862567473) (lf 125358956118106) (lf 70922862567473) (lf 70922862567473)) (lf 15101305037)) (node (node (lf 32437539397651) (lf 140754603065566) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550840499) (lf 14362386518) (lf 12550840499) (lf 12550840499)) (lf 118210990497987) (lf 141302345490593)) (node (node (lf 87045020344130017658339344) (lf 3326223) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 31339638497305) (lf 13422960712) (lf 31339638497305) (lf 31339638497305)) (lf 15906480325) (lf 66527500755045))) (node (node (node (lf 1286277) (lf 62129856929895) (lf 1286277) (lf 1286277)) (node (lf 89464347790445215167578120) (lf 3227975) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12685058205) (lf 117660227125306) (lf 12685058205) (lf 12685058205)) (lf 66526426865737)) (node (node (lf 30238650327059) (lf 9445818464107210014896) (lf 30238650327059) (lf 30238650327059)) (node (lf 15906349229) (lf 3482023) (lf 15906349229) (lf 15906349229)) (node (lf 141300197744801) (lf 139653278580836) (lf 141300197744801) (lf 141300197744801)) (lf 69825364451407)) (node (node (lf 120409073868947) (lf 17249067257) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996995749) (lf 17046741118) (lf 103915996995749) (lf 103915996995749)) (lf 48933166964805) (lf 15772475619)) (node (node (lf 11476967587) (lf 3490073) (lf 11476967587) (lf 11476967587)) (node (lf 106115288703145) (lf 16644186232) (lf 106115288703145) (lf 106115288703145)) (lf 16040845519) (lf 62129453998121))) (node (node (node (lf 1695903) (lf 140203907735787) (lf 1695903) (lf 1695903)) (node (lf 128105521225897) (lf 3375445) (lf 128105521225897) (lf 128105521225897)) (node (lf 69823216705567) (lf 128655746220096) (lf 69823216705567) (lf 69823216705567)) (lf 136903761928345)) (node (node (lf 6715326495144419672198) (lf 2039929) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226795) (lf 3359103) (lf 12819226795) (lf 12819226795)) (lf 14161600707) (lf 140202699612367)) (node (node (lf 14832378013) (lf 141303956119745) (lf 14832378013) (lf 14832378013)) (node (lf 1396149973103861798) (lf 13422362631) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 119310502125705) (lf 130307766132901)) (node (node (lf 99517145063587) (lf 3211559) (lf 99517145063587) (lf 99517145063587)) (node (lf 33539064422427) (lf 131951596797976) (lf 33539064422427) (lf 33539064422427)) (lf 8265082710607389065360) (lf 136904835899561))))))
set_option maxRecDepth 524288 in
private def p1095578 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ec2b58a6514ce26844cb8a3715fe2a04202842b097a2cc40e187171b5a0f8c509894909dd363e18581af004600846c78a6514ce26844cb8a3715fe289c6da840506ae2cb45928da51662363422083e309dd36d618581af085612f45988d8d09de36c61f18dac9b2f1f944864d8d929225ac4be8b5d16aa21b449643ff81a20644085810d0436088c1138db9169a2cf46da8b3507fe2c54012801f000a2c3403789b51372261c4c78d9714be240c29d8af516a315ac508c99d14d90ffe111810d0216064402880011b1e29ac4cd8af311ea240c5928949098a365c4788b31130e2d2422b89e3029e16745a8829b908a248212ac21b01a20bac12a829b044e2ca41ff87cd1b610ffe59481911b1a0ffc08580d10046008400f8265140a265c5138357164a366c6ca44018a6a188c2e98796853709540c882eb1b1a0ffc200805300a22c540018001161a370411889ff1402262c4c789e5142226e414d814e9b8f2cc40de8b449b8b24d46e1ca8f15e22c126e0cb4d0436043408581af01a22c5c5878055162a00940118021003e2c3406e8b3d1b721eec3eb8b591b222cd43ec87df16922d543ab87b30f6a217444188870a462d7438d888501062bfc4d08a2514ca0d5c2b48b251b7a01bc4da898714f217d40de8b311b7f0f8c4be890e8e3724b449a89490e3624343378b449b7b178c2f28b450cde25ec37987528faf1eec3eb87e116922cd43ab8dbb8a8e1ed26dccb3d169a2c540128023003e00145868265141626745368db5166a363c2b5806f0a7626e46dbcae914bd36d66c88d9484ab086c06882551b672ca46c98db196b236be6cd8dad964a36ae47d8b389b532cd4296856a9b4f21c44964d9f8db214d43114a0f861606bc0118021144a2bac1ab8b251b362d644818949098a2cc41e58d9c8cdb23e45a4429b85361674037425580a2064400082eb1b1a0ffc336814f04aa086c086810b01a203741138a0f1b2b2d646c9c8f31671283e59e8b4d061636341ff8401035e014458a80250046008400f8005161a364459a8a0f00de26d44dc8987131e27c452f853b0ad6299453389a1132e2bfc5138a8106ae2c946d28b3103860f8c6c98717804a008438b861d1671283e18581af00a6014458a80230042000c6c78a6514ce26844cb8aff144e0d5c592859d1b4a0a6c5988a0f07c6261c4f881c30d92364e6cf8a129b1f009400f8d9294270f8c4978b5d12d63672336c25505d6086c086810b01a2014c58a8003161a278c4f289e9130e262c4c889b7139e27fc509806f05363654592866d1652363c55c89a115d6366c5ac8d971205366e19e83d1073919b651089f104aa086c086810b01a2009400f80dd044e2cf45a6866d166a366c5ac8d9712062bcc4cd8a6b1b25366e6cd8da5837a0c6c5a28b550cde368e3f58da192f624326cdc30b035e014c0288b15004a007c59881c3063e0f8c2f3856f14ca29a44d0899915fe2b6c6cd8d9f9292367622b84ee8cdb28844f885471b222d646cb890315d62bbc4d0899915fe2b6c6cd831b0cda2d5442e87ed0f6d366e0298051162a2cc40e1831f0bce218c45d8d1f105e2d746ccc96508ae24826cbca2113e2014c0288b15098a070c4ab831e9b2b086c086810b01a200940118021003e0d5c5128a271342265c55c8a671b1e03741138b3d169a23d45ac8d91166a364e2b585c90add36462a387f10ce61ed4474863c8cdb06f42628b451a3e19b45ae86f10c7d363e0018001161a03ac118853510e61e5a6c6c05300a2000c000814d053227a456a8a129b172c0455c4d898b7a01aa6c3c9690cfa2442428c7890f0e16fc428806a9b0b1e243c385bf0a3535ee2ee8d7a9b0722642ee80829b030ab44164d7f906220726bec2370fe61ed2562cb01158935ee18380829af3259c49f4d778ec6006a6bac21b03dd35ce15384289ae3217c6664d6f8f3235b612e8d6b957235a65808a029acf23b420a869c9acb0a742124d63893e12740414d618eba23ba6afc8891abb258449f4d5b81ca038c6a94d5986fe1e646abca311aab2b7c55f4d53845608b468ecd1d000d354656d88ba9a9f057c34e4d4d8a4617826a5c0dd07013526113837e9a8f268453f4d458f161e143ff82109a871844307801a9a831aec0354d3f88a2349269ec34b069a006a69dc95f128526ae02b81c113562bec4f94d39936e34de02b8d35931626aa699c85f0f3126164c280069a631d944154d2f8eca1d9c00d4d2d800e015c4c28af9135134ae5758d29960228aa693cab90f2d3496426884b00d5348e19f8441084534864758d129a3f11ec496453d8a7a140a68ec06f13122bec4db4d1b936e01ba68ccb0115d5345e27e88249a2b182c306801a9a2708f43da4d1191e6327a685cd0b1a1f23cc6394d0b9a16314c1d889031a1b23cc6824d0b9a160ec44798c449a17240c684c7c519ff23cc6514cfd99fe33f2681c3bd188133fe67f8d03041a3104683c3c5180d341665187c5194d340e67f83b5076208346054d019a0232bc3328c889a03193c3298c8c99ff0e8c1b68cfd875631041de8c2287570eac1d88c268f7f1efc66e8ce50f7a33ba3dfc7bf19ae1f1466d47bf8f7e1f446714cfb99f633f464d864f193d33f632d8649195d33ee6548cb90c8a334a67cc8f111e6328267bc161001201aa67ac029014205d40b0807100d5) (ReplayFast.packedGroup 6 0xfec59e878f1a422d7458b8b0f00a22c541ed8dd71662070c365887b0b8a372c11c8083091e378e6ec8dac90f72c540028b0d00de21ec49a8b0513322af43cc879f0f7614dc48787c71bfd375e1ed84b1037a2d143378e09122637465928dc78ffe19b2455c023003e0dfc51589a1140622ac5908dc704c122ae1bf8a3113362afc51589a1156629940128023003e37c43cc8dd116620fb46eb88090ffe201459a8b4916aa15bc455876e9ba306f46e88b450ffe378c5a447d787b61f5a690cdf51a4109561eb896b09220e6c1cf88ed048a0952703c66f161e007419e8d9b07a20e6c12282431c0d384e1eb8b0f003a0cf46cd8dd906063846124801503ba0db41b884550191383e011801f07a2244c48887bb1c1a09846b4cd6915fd34860d78b0f0af62d140de8b3107ae25ac248839b073e13b41a382f7049115ee33789690de21d4c31d863f0c161754486857b0aa51f5e11e87f3073a1f5c2a68d209c1b25244bd892d1c17219c5aa4e098cde0f6c587801d067a366c1cd8239046a381e2558d150de618ea6fac3db035e2c3c6fa8b45037a2cc44b58491073e13b4137890e9c0b19bc4b486f10ea618fc3a785d50a8e16e448687eb0c01380e3f289129c03008c00f8a2b145e26844cc8a03160a096c1308da50f762cc438d83e31162243c6ffc97d16a937f6011801f04b609846d287bb166225ac6fdc3e3121d371e3dd87c90f9e2d5459a8673121a25ec4be8dc69bf31eec3e487cf16aa2cd44b38df78ce624326fac66f12d21bc43a9863b0c7e1754305890d1012154a6f9c94d1bbf1b2c4974dd9867a0f2c1cd4d9f84c2280c51bc9a114560dfa500c6fd0c8127fe19884ee84ab2c5c58782550e061c140414255962e2c3c320854f0f5e020c24a89448007034412a8dd901ba000c5948b210436118c1cf83db1bbe2d62001c0d10322042c08682551bb2037450087bb1652187c590821b035e041c0118021146e2d641ed8d9b073e0e7459288eb068a243c596894913fe0d5c0018a25169a26843d98aff10ba24e44968b5c946f09546ec80dd16522c8410d80d11bbd2806594861f1642086c0d78107004600846f98b5907b6366c1ce839f164a0d142318b2d13fe0d5c513899714ce28040018b4c94031f5c012801f0fe6348429185410ad62cd24ffcb17003a10ac2168b3112e624444878921124613bc40485c1065601ac36086828007014458a80230042000c0008b0d06ae28944d08a3715161014175822f13fe28044c5898f13ca26e40a78d9f00dd37ce5948b210436377e47a8de5164937666ef8b3d04aa2c8409c80d11b262d643dd821b020e2c5c587801d1be22d346c8804d166a37645a487d316aa36845a281bd16620fb4198828a9b4319bc6d04dd9820e2c3c58b801d1b2201340d78dd116620fb414583271bb137c63dd8dd116620fb4487891312fa19cc5aa87c7166937be37d89429bdb1c1444580829bd7213c4734de988b201aa6efc2551642086c0688ddf165237946d64de792a224ba6f2c33d079a0e726efcb3d04aa2c8410d810d027203441be8d9316b2377c6eec7ff1bb92a1e4ce8a869bc719bc47c8b2507ce37864b889109bbf06bc0838b17161e00746e88b3107da375c5a68d91009a0a2c1938dd91bbb2d2447b8b389bb72bf45404dd9962e2c3c3ab8913121e1ed426e854f0c6206b40414dd7804a007c489890f0cde19cc4b5897d168a2cd45ae8b550bde219c2b7871b1bab36bc5324dd387ce244a6e8c1bd168a373e3378dcd92e224326e0c3df1b7b08341424db39296219c481892d1b632bac6d7cb0115fd3636587801d041a0db4475834306821e2428a801a94f32bbc5788ada94bf23ac1b64a138df61902507caf31205095610d80d104aa03746d947d7961e0074260c349068e006a118cb1500062c34037823113720ffe5748a0084ab095410d819101a22cf41ff8b59098236bc59445f587ae243a260c21b07fe2d643dd810d035e034458b8b0f00aa2c54012801f161a0df41138223169a364459a87d90fbe2d245aa87570f6a1ecc291854f10ba220c4438b5d01061c6c57f89a114ca15a46de806f136a261c53c85f5037a2cc44be84bd9b62243a1ffc7cd0fae2d3212ac25504a2086c086810b035e06440688051162a008c010801f00022c341ff80dd1652364c5ac8d9b164a12f41328a03140a26844cb8aff144e283c596814d068a284c4f2839d074217144c583d708c6126c4db8b3116ba01bc1778357098224b2507cd9b164a2c5c011802106ae10ac21688f916622d241eb8dcb12e6243c04084ef0fee248442c8334897b086c5948d8d05ca014458a8001161a12f403789b7131627940a68a5f1b82283a6e4c9a1146d12f62e28a13097a2cb2509c3451b920e8225ec5c51b962cc425e84b7141e2c045094dcb962e2c3c1eb839f091e12340414dc9962e2c3c24c8497010537064d08a37080936e64b2891e87ff086c06883ff1b6536d64b98d8f87ae24426c6c463096e0e7c1eb8b3094bf0c2c0d7842b097a2cc41eb897309dd284e18581af146e2bfc202842b097a2cc41eb8d8d09dd1c5e2b58a1114150ffe59e825504360434085819101a20df41138223169a36e41ff8b591b222cd41858b3d169a06bc0288b15004a007c0028001161a363c03789b5136e26e44c3898b131e27c44f28a5f029a)) (q (ReplayFast.packedGroup 6 0x8400f8001161a25fc4b58b4516ba120423d814d13ca262c4db806f0daa264457f89a113ae372c08c4715800606440688021003e38dc6cf837b1cc204644eb89d913ba26844cb899b15fe2a04535871516ba3654012801f1c7a2cd425e87bb1c7615ac5a285230de219bc31f4e3b804a007c3dd8e3b0ade17bc5aa47158e2a3652728c457124d1e46373863a8e2b086c0128021003e38f459a8e511cbe19bc5a28b3912a218745aa871f0e2a38ec2b78569126a1e44291885d0f6e2d32731c8fb16493946012801f1ca224bc5a286c50cde27c431f87bb0a4615aa71ec6731c79398672a86431cbf244448683e307da2c945908227169a1f943364e0b8c86382a6cfce370006367c51b83a307660edc5908b591bbb37744874ab595fa2ad26cfce370c86043c6cf8e549cb321540354d9f8046007c488890d07da1eec6cf8b209c8f34a45014e3780060644010801f129238dc1bd8dcb0232275c4d08aff12f22d147238e5180a22c540008b0d125e24b436a86cb05de374271bc0031b9638da723c96516b9277e55789de9c6f28dc1db897316b128de010801f023228dc4eb4dcb9672198c32e8b4512fe2d621cbcb3d01a20e5c7238dcb08c604345ae88b11c6d38e66c58aa49b972ca459e8e391b95382e59c865d0cc22d1459a86f11ca1372e3218b17161e39647058b5d1b962d6459c865d0cc224345a28b350fe21bc42bd863f033a35ec49f4e5d921a200c3f88e4d16aa2d3472dc867125939667058e5796ba38de59c865d1c6d382e7058e559b962d62705c643075e2ce43308b351c16254c5aa8e5390062432705ce4d125e24b4362863f0a8e24345a688031c1539462a3863e9c9f21c43cf4e4d960a2664517837e9c9728ac724cb011491391e59e83971652034471c8dcb1c8a2d6271ece3d12193916321890d1c7a390e59a8661167138f610d8d911c7939064cc8aee9c7f2bbc5788a4c9c771fac4028e3b169938f65a688091c77089c5904e399b962d64716c971168a197459c4e2b9012374a6e5c663167122c64b1895f168a19a45ac439796520ebc0018021003e04644eb89a114560e5c23188b106fd26761bf8b289163118c0c888b08ba724bc2e9892c9163277c4ce8af513b6266452689d9132e2a044eb89a115fe04e401280211c5638b45ae88b116b2372c3378b4516722554718c61d09961a9421589229c5b27644cb8a81004a00846c98b591b9619bc5a28b390c3a1a943538b410c121bec34e439793be267457a89db13322aa452689d713422bfc51581911c620e5c7168b5d1bfb11c41bf439792920e5c5ae8471125a133c1748dfc9c6306441be8e309c6f2d1471ac6f1128538ce19f84229c63277c4ce8af513b626645548a4d13ae268457f8051162a00045868e2b1c5a2d744588b591b9619bc5a28955099e24bc49682e50ba638be3658dd180de053c4db8afb13c9372e4ee899b141224444868dcb16420f9c6e84dcb8f76008c00f822704ca2d3418d87eb16a922c64a784cf125a240c185885d0f7622c44788dcb16a938b658b8b0f1282250c36286f10e0a1c0c37d8b4501062d044458b5512ba1a3c3954e2b9292133c1728dfd072e2d726fec94900a22c540008b0d125e24b42e9806f136e262c4f2814f0d962d144b8897516b22d544588902872f257c6ca400381a2000c06e8dfd072d38a61a2844708450e5e5988b29035e0e5c2468d9316b238946d64e27900a2d52712c3d712e6243c58b801d08ae0cf46cd836d09de077413682d5066a1fdc109439796622ca41cb8b5907ae0e6c1cf8347162e2c3c4b984e909da243c22c82f704de0cd43f58248872f2cc45948b1711ea2c9422b833d0796387c272836d072e25dc17b82d504ce0cd2711cdb1125d38864d08aff125d387e22b83cb09d138761ed825b1641386e22684229c2f0d141cd4dfd837a2d1400180dd1652041c0688dfd1b262d644b88e169c330f444884e179b5a3856587801d067a366c1e88303121e2ce447b8b490fca1ffc124801503ba381e1b6837108be0322702c261164138062b58b210a5a08f45a64dff95e635543cc4dfd8006037459480d11b262d646facdad1be30cf41e8839a9bc7266c504471b8dce1a72001c1af0272034400184631b262d6438d8b311be22d746fa8b2d08f6378c5944df59a4636b26f8c96b1b5a0f8c22b84e89baf21640354da58fe60fb44874991929225f4495886d16a91c6e59e81af01a22c5c58781bd168a04345ae8e050af504360c8805100022c342358471029a03ac4f28afb139d000e59e800302160644068805100022c346c98b59021a2d3438d837f165203ac4e7898b13ca05344c88b311b5a2c5c587801d1b3637641228243091e3454041854f0c82177c59c88f7169229863ab87e50f6126461fd81af162e12c40de8b451c0a381c6d6471b93222c84011801f145628bc4d0899914062c1412d8261061636943dd8b3114c22d7438d8e0110ba22c45928b5511f225f46e5c8df109e2d22530c991164237f46d649f18cde274e4bf890c93231fcc6e78b45037a2cc443dc3ed038725cc487410d9b262d6459e8003021a042c0c8810701a201440008b0d0f1e22ac59480eb1a4227344e789d113a62d744c3898b131e26444f889e5137229840a6814f03862c8443d8b45037a2cc47098dac90f719bc7078dac8387) (ReplayFast.packedGroup 6 0x2cf408780d1004a008400f89b70cde19cc5a28b39166a06f408c89d913b627744cb899913362a045548a6b0c3a1a9c5a0896f0c122d542f7872f0ad21b1472ac5230c8126de4db8a409c8b2cd4721c5ef0add26de59e810f01a22ce44a489b71c7938de1e88912936f0094010801f037a04644eb89d91342265c57f8a810c3a1a9c5a086090c761b14497410f936e043a716c15f0851382e22b89229bf337e457b410f821e39526fcc2611b97267c506410f8c86043c5988dcb0cdb348c6d6410f821e2ca4716866c940f2bc4503466d8c8619b47214d6b8d8a1b7c71b863a944b008c010801f1406289412d84b306ad097e0d583030955043e59e8e2d021e118c2388e56821f190c068810f16ba39147058b4d167219743308b45166a24343788803101218fc5aa8b210a46097a087c643121a043c4a98b551006390a087c10f01a239143218e5d1c85097e011801f1bf20c6c12f8d6b0f3538f64b88b449c6f18245a04003800636524f1c45706d901464298e58800b12446ec4003800600144db80dd1652034402884631be22c944f18b3107ae37b41cf8b2d12e60ff44878379077e22dc59089a1157238da4f1c46302720eec1bc842b07fa2cb41a2842280a3001406e8b29000626dc0c880d113c60e8c0288b5d12be38545988491116e37c41cf89a1164a2ae41df890f1c6e2c8270ac3a3004a007c1dd83c3164a2c846cd823d121e2d343dd8809166a383671b852d16a32d44560405181a20644001800501ba2ca44db89e30746041c7068e15166222dc4d08ab915fe014459283bf164238464878da50f7620244028b4d166a2d54296871790ce1e5a028c0d1003a0cf46cd8df11c32086c246890f0f7638dc5908e11169a1fc43f287eb04862cd45aa805112a22d1471284570e8a0db4493862185ba084a028c191004a008c00f892f00a2188438b825e9c6f1eec10d823d10122d3459a8da98a5a1e6a45bc3a3020e299445b8b25077e2c846d4890e916f2acc5328a03004a008c00f833d1b3637c410d848d121e1eec6d48b2104be38445a687f10fca1fac59a8b4916aa15bc45b876e9c232c3c00e878f1c2136a63dd8025003e36944048da9169938561d18025003e0eec1e18b251642366c11e890f169a1eec4048805166a2d54296895310ce15ac6eacdd5125938367068e0f92e62cc2706c94913c60eec1e18b251642366c11e8b4d1c1e24bc70686d11689383e11e8b4d04362c9419e894907462bfc58289a1133229245528abd1c1e13344b8896f168a2d5436888670e5e22e43cc4e0f88560db4106896f16922d54702c8670f7a1e62700c52d0c45278e00f8021023227744cd8a0914d6275c4d08aff13b6266452689e31bba36b26f6c4851c2d37760128023003e366c1e8821b121e1eec6cf82611c022cd26e8c3450936108a6c9ce151be1289e1bc8b2493c725244f18b3112fe25ac5a28b5d13cb1b4449749e39292133c520805180a22c540008b0d125e24b437186db05d237424dbc0dd1652190c32b86510caa2d645a28b3512e219b670c890d164a1ff4336498b8e06043644b893e800b364c00240538a8e1ec2002c05103220004586805306ee03ac4e7898b13ca053400180d116b2001423183fd1be22c94086837907460efc1dd8b21166225cc6ee48b1925621de6d78aa486f3008c010801f02320d5c4db89d8821b03440298b59000a118c6f88b25000201440c88b0d06ee03ac4e7898b13ca05341fe89d1131e26e459e8b17161e2c540118021003e190c0878357144e265c502837912220f6c1eb8b211662119c086806f16ba17147058b4d1bf2099418d8b550e2b25046f6894286f300146e58b31021a22c45ae400596b201440c88001161a014c1bb80eb139e262c4f2814f029a27444c789b914e62cf400180d1004a00841bc87150746278c7028b31122219bc5a28b390d4e187453f8a811342265c57f8aa7000a2d7424880559be2398a002c055162a001458686cb0e52171c03785a310ee24d2704c303010538161d1802500420eec1e18b2516423864487866f0ce620145a28b39166a2d54353861d0bde25746d5ca830e62351e4cc8aa893c71c544b9894907f62cc41dd83c3164a2c844f18a4192be2d724f1c025004224a47048b4516721b2c353892f0c3a351c57f4715804a008400f811913b2276c4cb899915022aa46d58b250e2a38643378b4516721a9c30e47159292257c4b88b5d168a1b2c39586a716710de65ac805103220004586805306ee03ac4e7898b13ca05340688643021e0de41eb8dcb12210de63218b59167a0de470c8dac89031fac486443b8a461e5a1bcc8b116ba36ac1bc8b25072f086c6cd43799252190c1fd8b0f003a36ac5928d9b1be20f441818913095606ac31d863f167234543d4865d046a2d345a28e0f1641014e59e800303222ca41cb8b310e2a0de41be84811b2a2cc401280230042007c029811913ba266c5048a6b097a1eec6cf8261166a2c842b783ed100a24445aa866f0bde2d12029cb31004600843218d23164a38145028997144e0d5c1fe805300a200040a689e3130e290421d4e058c86008c00f8e37166a199c5a289f112221eec1f68e049c6f24346cfc023003e1eec4048e049a470f8c488448188c604e42408b5911ea2c944b28d2316ba11ec59649b795fa289a240c051162a))) (q (q (ReplayFast.packedGroup 6 0x1f945908b55169a27fc2f7852d141a15a44cf8a6e94531b444f28a279b86188a512caf1151d26fe1f48910933b0fa4321891086af263c0008b1d01a2009400f894906ae26fc33f867d120a2ce459a8b4511ee2d244b7895f12e62d545ae8b310bde1b444ca892f00aa2bfc5828b4d134226643ab8a65145e15bc2b487df0a462c843da821b047a26724dfce3d131e0d5c4a48001163a03445048b3911ee2d244b7895f12e61ff43f28b5516ba26fc5984a0987d2244a1abcb390c8a38f2087c001163a0fa448780d10cfe19f459c8b35168a043c1ab472596022a2a087ca81150a265c4cd8725021e2ca2502cd9b165127fe011801f0f9226424c7c001163a0fa40688b3d0cee24444898949131e25bc4af897112e62d545ae8b4516622ce447b8b490ffa1f944dfcb35169a01544cac46308e237c45944991863609924c7cb3d00022c741f48677122624444b88b451672196447b8b350ffa2d2245bc20d0ff61e1a459c85511571174490462188be117431047d78f8a1eb629687968f231d64477466d87be27fa310c85300d512f619f844106d900060008d94846301bc4ca89be821f28245358ddc821724cc26788b30e5d000600080dd1652043c06882310746042c25e8621164a0efc5908dc7121d1886068800101ba2ca411883a3021e042c25e8e15166222dc4d089111572041c00e8df11b360cf4487848d09222d74708866d168a115c712836d0e8a0774493877f0c4119b66f8848f091a0cf458b871308ae38941b7817b039d12f625e866c8e3f17bc39744bd897a37c46cd8e0f04360e8c1e18b21047a2d3471e8463120a25244b7895f16aa2d7443386d113ca015457f8b05166a26844cc8a49154a2af459c872f0f3223dc45c8b49099a10ac6c644bd897a19b659283bb1c1d12f61d189130f7625245878025003e37c46cd833d08c60c0c25e8b2107862cc44bf896b12fa13645a28b5d16aa0db44f281dd15fe09244d087f114ca391225ec7bb004a007c71587f3166a38345a6437995722c0453242318002037459480d1021e036c11881071672364c73142319c7a2ca41188909097a383c00f80210232275c4d08aff0cda37c41cd8b25068a0de42168b2c8cdb252423189e5148108c611884bd837a383a25cca0304c108c600f8021023227744cd8a0913b6266455489d713422bfc4a48b2909722cc44b5897d07ae2d745aa89131bda1b44596892f0e5e24ac4c8847d0bde219c1188d9f166912e600f8021023227744cd8a0913b626645548a4d13ae268457f89491652008c25c8b2506f210b4596896f12be0d145aa8b5d0da224bc397892b08c611cc25985e710ce0e6c1188e1c8973008c00f8df11b360cf41e884630436244c26587bb085609841b6826d164109560af86a2800718243c84001967a043c068800100062ce473183a3121e1eec25c8b3104aa19cc59a8b390cde2d1408380250042007c25e861d1502265c533856f0bde2d5440287eb1642384c1d98b28897b1a9470544b996720e8c1e18b21121e1ffc51b425587462442001c97316620ebc1dd800316522c942318df08007000c3378b450ce62cd44af8b5d075e0f0c5948b210fae09545a644b59b56187212ac94900aa25bc5aa4055804a007c2f787c710ce37542b740039c1e2c5c587801d075e0eec1e18b29164a2c846f88d9b047208d468a863d0c76176c0d5808280032cf4087800301a20094010801f0f5a00043378673168a2ce459a825508c612e459881bd00aa046425a8b5c89730d5c5408997097a37d45944357804a008430e86a51246115c731405588c611c402a8b2884ab19cc59a8b390cde2d1438f8b5d09722cc401280210cda0d5c30e8a81132e12f459482551a4112f625e872594ce28140128023003e1eec71d82610ade2c842f78e268e3f19bc5a28b390ce62cd425c8b31004a008400f871f0cda0d5c392861d1502265c533856f0f7612f238fc66f168a2ce43398b3509722cc40128021003e19b41ab861d14fe2a044d0899715fe299c49786c50e321b2c2b48b410a46182432043578046008435289230856115c2238b25165a0d5c5148407133228ea336c0250042007c08c89d9132e2a0430e86a5124610ac22b8a2689730094010801f037a385c08c895513b227745ae899713362a04535861d0d4e1c7c5a085690c121bec72a40018f5a00043368b3080031eb459e810f01a20094010801f167222ac231800116ba38c45a281bd023212d64ec8997150218743538def16810006068810f167a1eb4455819308c62c540008b0d08e611ac2388b2d165203ac1a2839b1c320f6c1d089d1164a2c8410d898f144a26e44d0806f15fe35ac72e8b4d1cae12e425a83789cbb0d141d08b0f003a090c68a863d0f522432718cb17161e1bc431f890d128624fc6bd87a5033a15ea51bc8f7169122ae59c8911121a23ec47b8b2516920f441f387e516522c845a68227115628da70bc0250042007c0de811913b2276c4cb89991502293471849b789f2154a3d6c0d1136e1eb44848e0f08c6257c5ae846b08e22cb470b8b288f5b383c52089b70326118c4a48b3d01a22c3c58a801d00022c34235847108e62cb459480eb068a37c41cd89d107422c941ed898f04362c844dc8a2500de26846b58aff1cae2d341218d150c7a1eb44774e5790f224aa4dbce0f1292) (ReplayFast.packedGroup 6 0x2f0c76989970d8a3b0c7628bc3179a257c745855706823b022abc95f121e2f1c3228ed70f7623ac5e386a50126024403a8b6500b62c6c3f287fd0fee2f542ab8bbf17b614b42f78623151626845328aa50ace1c9c282895d0a062eec00d84ef068624746a24e8b9786242c745837b1d813b8e02d8b1b03c20842745c3a317862f1c5e68645174e23ec5d7833d067e0f8c5d98bb717763b247738e8a9d8701c403a8d470e121a545e18bc7179a191476989970d8a2d9458d88ef11e623ec47b8bdf175e2f444af875b0eba006c77183a307c60fa41f383d117762e9c5d58bb301ba3b247618ee795263b965578a329dc7243c3fe87750d06030c1b84ee1802a005c3b44d7796ca2c6c3b08d769a8f2f0c3998d469da72f0c6a3ced31d892bbe6a38aee9da701d40388ed30e6a257c3874ed39da6244276fc70f0d6e1c42769cbc717861b1476987351d820e8c70c83e907ce0f8c5d98ba717562eec06e864b0c4a2a2c4d08a03121a3b645df80411dae3b763dd87e50fee2f545ed82271db70c6c1314ed98ffa3b5e47b8bd09da70e8c5e18bc70d8a1a9403a8071179a1c3c322895f121a3b545d78e1907d20f9c1f18bb3174e2eac5dd80dd037a189454589a113ae2a9408b872b00823b4a76ac8fb17853b4e5df895d10062f6a768c3d717753b0e039805b07060e04113846308e211945ea8be3176e2504214888d0561265e03a807100ba016434987110d86258c39989971d862482767c72515d53b0e4768bc300b22c6c47988fb11ee2f7c5d78bd1121a26fc3bf8373014a032275fc0b3017e0dbc5d749978d26017402c86c30e6601c403a871112c63afc5e488e917862f1c36286a5123a3b0c5d3899712223b12766c78517a1265e7678ec1151a265c54c8a3908562d8458b808500e6016c22b844d17762edc157882b17ae397c479840517be11947664ecf8c9623ec5d7862501ba2ecc70c8ec49d9b0f445d94ecb80e2016405781629d9303743124ec78b2e2efa761cbc30122023c0388b651d8e2ebc7618131026e02ac08283dd11ea2f7a763c9bf1d8b23cc5ef4ec380b22c6c05280cc9d8323ec5d74ebf80320054349805d00b21b0c37886129d7b01cc02d8941124220a42078ebb855e07b44124eb99222134c0398071089a38642524eb7863622f275ac85d0f2d3ace430892a9d6318440b0498f92aa263a757c41502c13ab61ed839c9d5710ac4924ea987ce243a753c2430f693a9602e80590d853a8e35b89229d4306f438f4ddf88d6377a74fc96112413a764b0891e94a72c2c265899f933e294a74dc52d1d3321c43cb4e978da224aa74ac5ef11753a4e4ae85ef11893a462758447176d3a3e43887989d1b0f2448145098a1214942b54e8b867a2ecc744c0dd1d0f11941c04e8586820d0c00d4e8391ee2f0a740c7eb12de243a73fca2b1cfb2c044eb4e7b96c22c5c04280b7017a34b273cc95f123d02ee0db80bb0225262657d89889cef06ec69ccd3900dd39d606e83829ce714b42f78e718f3239be1bc85669cdb22ec56b8d279602349a2d5c81d0b561682502c871140939ae0da846f099d39a61f3828c9ccf10b42654e6584361e624d4c9a900ad261e36286cb130d398e24584ea930f1a6c5e44985930e2612730c593177d397e14982970d2239760a1814b0b3e166c6964e5992a611ac4984a7195f229c272ac1dd07220dc2722c0a901fd37a622d8de89c7b16ec2db87849c6338c471dc6bf10ae247a718cdd7123e24843608de89c4f24fc4a184951af538962de851a9c3b332c3378cb09c2f16f428f4d9f9b3e385c60687d5191d385e3ef87d3182d385644388e49c27024404a8bc7179a19bc3a94e1199621ef46594b5196a22db460e8c0d01061f1c44b8c1896a338443ef87cf173a2d446714e119702325404187c9112e3242707c039007a19045c44d9f9b3e336a6eacdad10ae21646ea4e0d97b625445f14df58f7600ac0168b370f9e1f645a78b4b1bdf1d5c3c44ddd9b5a21544298dd59a8201ac6e3c45b124536b648f892108b235026d5c3bf008204626cfcc950fb230726cacd9519221f6460c4d958f821f0c6064d938c121a8c34d8641014e1af40b04d418d7a35026c6c491128535ae22b836e9a4315143d84b51912e020a5a0c17f0b823962594c5150f112c5611a839c961b23b41cd4a8195be29aa537c82f0f09290629187b8946f119410d837e941b0b6c0354a0588e224b21bdc3e9121d043e3af87b080ab2d64087805506f526565a8879686f70e8c0008b1d01a2009400f890f12221eec321867f0cfa19dc59c8b35168a2cf447d88f7164a2d243fb87e516aa2d342f7852d0ade29944d08ab90f36086c1bd8a048ad3086c1ce4055821e2d642b48055164a23e45a487ff12e62c841dc8b3080ab25240688b3911ee2d244b7895f12e225cc3fe87e516aa2d745a28b31166a2d344ca865900a915a64a483a300022c740688025003e244c321867f0cfa19dc59c8b35168a2cf447d88f7164a2d244b7895f12e62d545ae8b310bde265402a86d113ca2d3457f8757134229945528ad70ade15a439787df0a46130c59087b1041a21744ce878693ff21fc6bc410f96b2043c6d6499d905e23024c7c6d106af11c4497410f80022c74012801f07d2263c1ab899d137e19fc33e810f16722cd45a28b3111ee2d2448787ff0fee)) (q (ReplayFast.packedGroup 6 0x143c2b383811dca29b26f5c7bb07462ecc29180d100e22d945ea8fb901fe0fc45d58227070228c456f8abf0f3a37ac7b24fb997aa1eec29180d116ca01d400b855310062f6c1c08d570e2d3ede4b98fb59b3a3b024d0c6090c7218ec0388b6500ea2524488890d13422f8c70689550902200c5dd855307ae0fbc00b80fe9343252448687bb12220e8c30486390c7601c45b28943127e118c1c787a517662f547d98bbb12ba2f6c4028bab044e26827d9c38f07de3ea407f4fb192d624427d7caf114d13e8e039805b16362d947d14fad945e0e02748ca55146934f670986090aae2c6c5b2854d1d2223bc69e8f9f0d453a463d087ab1d213eae068864089832c6c5b2801b098235827d4c0a70d453e9e4968fa590ce21845ea875f17ad3e8e0f68d2f05613e8610682829f3f01c402c8f9d815a0582260cb1b16ca13027cdc07100b20d141a481609f331d5c7ca4f97802e153407f86409f2b0cf44774f9380822eaa7c8cb1b16ca3a144774f8f814e108a709ce131f1b3a0c5e84f8b92c2220c49f4f899aaa2a427c3c553002e00642808f85869e23ba7c1c44d09493e067b78a4e9eff397c40e4deb812a024c42e88e31bd6210c5ea887117ad3df61d184cb099206f418d8ba707e22eaa7bdc7bd0e2e3bb44974ee98c9a3ba26a3c85d1a8d3de672089029eef21744124f758fca1eca7b6c66b12053d964338bda9eaf1dd44774ecf9d9e240a709ce131ea93bde78d8eb29da3148c3114e139eae384c5e48557012a02447658bdb1e722f5c7b287bb0ffa1f943ff8bbf17aa2eac42f8f6d179a17bc7ba8911127e2f6c3fe8bbf0bde1ffc5d587e517aa1eec5f18e0d0d9624ac5828b0715e22b7c55e8add1dee230c5d9831b1da13dd64a4895f12e62f8c5dd86cb12560c6c7b9cb071ee3230c7b7cadf15b93db64b887529ecb384c02c805d1ec93dae3e387ac9def1eec3ff8ef69ed314b47b3c5ef0acd3d863ac88249eaf384c2ab807300b201d402e8f571eba3b4c5ef8f5f1ec23ae445187e51ecb24344b886c29d73016c02c895f124224444a184d31d7211847b1c40f10553d8603980751142227c4af8d969ebf01cc03a8917108a365c44f4f5d80e601d43ac8757113d3d6e79086229eb30d0c4774f579c26155c04a809100b2017436189750ea53b2e4278095012625bc752c7f711cd384e2ab8ea50e261d0c7658e131eab3b4c5ef4f538eae08343f487889ea311ac4964ecb97863b5c7698bdf1d4a19e45df867d174e2f0c3a186431792155c039807100ea23ec5d78d9d17763d445f1893f128621742318f531766129406e83af067e11341c08921145a20bc427884515fa2f5c44f8ac7103a1d5c477828f1d96109a7a9c46310ba01cc03a83d10936243c5db87bb0fee1f945ea889f0a5a21143ac879712422aec215882b15fa0a3c51c84049ea31b6c7a58bb307a2243c3fb87e517b62f544a98f4f90ce14b47a6ca2712553d2e06e83af1d9211c47a4cee707013676049809107c636727a3c0150032184a7a2c3811ab60dfa4dcc9b900dd3d0e3f187849a332bfc68c89029e8314b479fc62315223cf656f8abf0f2d3cee3f089029e731d647614f379d66168a79ac8770e553cce554873095df06f44ad872b15de240a798c9651b193cbe5578aac9e5b23bc795c41b0d453ca65b28b1b1046207c477841f1a793c9e34b815f1e4e23ba20fc8ed1a62107c3514f2780ea01cc5b28b1b1aee34bc44f4f25837a3b24790872a9e4725ac049809109220f5c2764f218e4a2a9278fc22707053c76433892a9e3722ec78ccaff1e2f2c0456b4f1591462092789c091011e03d4788c3dd02693c3e42f87969e1b255c2f786650e4d3c2e215882f12413c26068863c9d7b257c46288c3105e217442f8ebd17ad28ae5158ab906fe1e64783c46310ba25026b4cee111dd26865ea85230f36266e55f899b14620dfa2abc05d00b2155c4d086f10df61b0a4d0cbc3134235a45ed4ed98cee2e9a762c677137d3a4604a809311ca245c4704deb812a024c4b787eb11c935a604a809311e62f7c4b788f717a21fdc6f549a180ba01646b486c30aae18245e68be317861b143528e91176626845df8ec517c62f0c36286731e063b645ea4999957a2664582892a9db3219c4a8892b160a266455e8ed9012a023c2cb89130a460f6c782c7970f922eaa4d0c9511de62a944d08aff11ee24ac5e8886117ae01cc02d88450eb220ac4778345068e0aba748cbe317861b147484ef99b1629fa748cec51df22f544a8809301223c0c5df8ef3154a268457f8357125e2eec231847b12e63a42781c095011e3bfe2a387f10ce6165a77cc95110ce24ac57f8b05134226645528abd1de62efc77f88f317be3be4780c67312253bfe4a8886712562bfc4d08aa511f62ebc76283e907c62e9c5dd8efd8cba3bee0de872a9df31eec4048ef797563bd611387989de71964774c5ef0e4d35a65f18bc30d8a1ccc39a8ed317be24444868ee917aa35a47604ef192a611c472683569ddf2c14517caf1145d35a61d18e19137e348c1f38bb3174e2eec5d5847111ee2f443fe87f7177e2f6c02088671dba35a449a4eed960a3bae5788abc9dd3243476fc7e51dad3b4e4798bc29d8721144124e8b88f624d26a3c86710c22f545eb8d458ebe20924cbc059163603d407d80c88aaf01d40388edf1a8e) (ReplayFast.packedGroup 6 0x3b960418705128606740d3857b0d853b7e67a818509aa222c44483511342118476f87051dc93cf63fb878c9dbf259c4d088891116250c2698495121e020c3fb8ede9e4f23dc5c94cf593423a744278cf49dc7128c4a14ebd909e3b1a464c8c91d7913564d08967127e250437887030e0a1354771890f121a19dc3398f2707b6129417c8f2991be239442985fe9e4f0d441f984a11dcb020c47d8b849dc71fdc7634edf97263b3647b8b849d8f23ec47c8ca091a7234c75ec5ff0b72247a26ac49308b2116c26a808316260144035891f0b72238a75cc4a30e0a250a74bcba10105396e0d386409c273e1c32049b595f226d267ac9611c2623e467a4e1392463a7431088f71a8518865a58621186537ae3638f3e9a873a744918c2b1676188267acb4b12c23a74491805108be2ab661988fb19412a0e24d83a089832f0c2608ed694d33e2431144c194d226840548e1317861adc5e6864509822f5430f8095011e2d9403a86a51bd62efc2968a8317c633d43688f5a950729a44d084c10aae01cc03a8ebf113e3d747af8eb894d32f0c541895f14d23ed45dd4a699506257c70985571286118c2608bd513422f6c35280a90d6e2f345e18ec714d22af45788e5a94d326845ed8e130d6e2f344ae8a8312be155c4a1846309822f5435280a917863b1c3228e5b15e22a3c53486230a5a2efc33f8ba7037a1cac5568aaf14a2350c2158921108a3b5a72dced715b629344ae895f108a24842158f7d121e1eec3fe87ff177e2eac2f7831b1d7929a670986b7179a02a436784b10aae13045ea89a117b62a0c4af8e5b0d4a2f0c7638a69177e23dc47d8bd1175e21143ac87fd12421e1c1b2890e94d32a3c534895f128619145b0808500b6016458b85ef0a5a1f1c47b85670c4e1e745e8850701a2086c6ad88451766248424d8d9b08c1350e0de8f7d0996243c1e1880917552a0e35285570152130470986b7179a2f0c4d08ec717b619140398b1b00ea01745f18e0d11461b447668917120a3a5c5828aff1a862bc458085051a2e146c5418a8f154a187433f86250e5604245d34e9789822f544d08bdb10ce384c35b8bcd1d2e02a2766c4c117aa26845ed8be310ce384c35b8bcd01521b4403a807311463834352855717863b1c47b88fb12562f445d78b03108a1d646ce8afd1242209c5dd8a39085611341478bb708d61012763cbdb0c8a2f54039807517ae227c42f8ebf17c63834368892b15fe2c045528cf50e562efc33f8ba7037a3edc5dd4ebf92be24fa4d0c9a117853a164b3890c9cfb0c6c4624e619dc623ba72dc85d10ce24fc5f14deb8ffa16642cb85150ab1350e04a808f160a2bfc5788b01151e2a943118ee90a463982260c4c11f1929b658d8b651d09130653684c11a861d7c709855700e6016c58d805d108a1e1428d8d450032183c6988f29055d350e53684c10ebe384c58d8b65178623ec4228baf0f0a1e1c10385151a863e426bbc6b71c2534f65788a829a5f223449f4cf597b62f8c70686d11de5130653684c0956f0d1447744c197ae13040548e13012a023c35286b7179a2f0c48686451292257c4b78be317b62184368892b160a2bfc5788b01151e2a943118ee90a463b1a260c4c10eae3e32536cedf178528d65788ab689832f0c26089a19d963b5a260c0a91c262f0c76f86b7179a190c5eb807300ea2f6c260894912be2f8c45086d110c21ec44958523144d13060548e1317863b7c35b861f00b22c6c5b2890f11ee2f4447d8baf07d21a0c26087890f0e145448e8f9111da1844064837289830d6c1038d4311dd02a67098bc3178e3b4c5ef80a90cee182426088ef16ca155c4d0864100e2391419e8ec089832f1c2ab8ed317be384c4d080a9178613043ad8ed6898318243208677178601c45b28fa901fe130476b49a1978e3b4c5ef80a90ce62f0c5b28075134214042a987571dad26867098bc70c12155c47786a31f3e0cfc3d0ced5175d02a67698bdf1c262f1c304855700e601c45b2863b0152257c4a189111f660e3c2528f2d00e63b4c5ef80a912be384c5e385571286182431d8911071e01c403a8b65127e3ecc2528639121a1e9447585010aa6200c79386a28153384c5e386090aae3b4c5ef86390a4618ec0688bc30d6e2f3458d8b6517c602a478980fb174e197451a88ef1a5e2f5c6bb87a117aa24444868e1910e20e8c1eb87bb175e1e5c5dd80bf157206f473e81128f432f1c2ab8ed317be384c304863b015203ec51a88ef0d6e2f345e18f13174e19744cb8be31342034448d896f12e62f6c5dd81bd0f42118c1c7836f1d7e2ebc1dd8fa702262c144edcaf113b528d67cd86a28f4301c402c88eb1f461a8c210816081532f8c2ab8e13178e3b4c5ef86b7179a268430486390a4618ec5e18091011e01c402d805916362d9402e8bb31f6e2eec2388a6d122e25bc5ed8a3512261eec05488ef0f423e9c7d28bd514d73cf458340a98152391409b80cd067e33d43514a3597b62f8c5d980d10746241c1c08a3514aa2c2c5358e5b17a929ae51a8a5516163e9c2918bc316360174781854d177e146c32c85ef14d61f4c7664a6b946228d456f8a5514d62c2c2b38fa70a1e3b32536cbb30aae384c5e386091da62f7c5e1863b0c72148c7db8bbb08e2034435b8bcd122224341d187bb1bd634f478187e517b62efc5e885ef0cb2)))) (q (q (q (ReplayFast.packedGroup 6 0x408e3af888f104940863af87b8a03f0ea46a5501d89f21ed280dc8770e5d2b2e56f8acaa033012409b501787da3eda7f0c97319523ffc7f05015954a1caa563cafd158d404e3348bf0a0231454281500f8a321e32806c8471049402e0d28422968324845a08922a0130a9421049b5936a01ba803c2d3056140162de878aa00715b42b784f30a25400617882ef06fd3ff624186d7125d3fd67fa8ca91ffa3ffe1ef8fba9ffb3fd47d149b180ae2a8c4d84ffb8db6188a7fcc03f06160a3256ecadd15be2aaa7fbc0dd07520e0c77386289feb0fb44b98b3b1786111c490892309ce13a416c85c102fe01aa7f9c3ed07be3eec65449899312001a7d2cfa50e5d34d618e80571a6a288a7f8c2ab08413fbe22389209fdb20247f5c67f12293fa6404890e9fcf20c46524fe5814205d40664fe383be085a7f0c9731f453f7e2f185230b2d3f760f381e508413f6e47587590eba3f6615884209faf148c3d84fd59e3222f27e9c0490cfe04d27e8c0dd17e13f3e6e18ec89f9b19fc4894fcb84561e627e4ceb319493f1e438892a9f8b0ab42104fc38616086c1454f8f869a3e3a7e0c6fb128d3efe30488ee9f7b06640b981ce9f7723d46154fa39f4632a27dcc805121d3ede3ff890e9f6b3b1c6154a8f95e22a3c3124f1791762ae678b8ab89f6720247804fa79012244a7d2c5e30b2d3e8e47888f5194230ac7cdc20d09793e4628c87849f0711042724f7d80de26d44d14f5f908a209a6b4c0af1ad13d6e11e8398957b2bc455e87989e931f5475b4f2988f6101a793cd1f125a3b7e2358c409d7b090c1d04e4980ce019442d44a981ba3d2470944a7895201f42534a8b875e06f476484cb1c922a2a753cf1b1a3d394e3b18ea69c27037432a86269c1f29ac4964d95957a2bc4582892c9b0b045408981bd182a01046464d638d7e1b040354d438d9e1cbc2e486229a2b138c26c8398961b019c0348460957f0f7407a8b0d026a160455f8910961b05ec0e8819f033a2c3431d4abf8c7a18fc476839b073a24ec12f4ab3835612aa515c48f01e20e6a38acd850af700b43c444d58b7617fa25cc4d5097200e401d807700f22dc46cd871513fe15ec74f49ff88ae3e0a38acf5b09722e5c01c803b09aa2dc46cd8b7512ce13145b6822719ea2e043e7894110ba1e6455f8adf14621c544638e9f08ae11345be8b7911a70eb4464c46506fd1c564b38941097213545b88cf5098a268475e89430de2232403c890f07c6394c2bdcb85109e3c9a262c8051d5112e675e89a112ce1c5475e896719ea268425c888b05f224fc3788f29100a12e417c888b12ce268449f86f11d7a33d479486c50942124c1718d6308c6383c26a8f5b0af63d944b389a119ea3af47ad84d51c1e118c6b184b905c6222c17c8493094224fc36286f11e5215ec7af8967134233d475e8f5b09aa383c2318d6309720b8c44582f90926128449f86c50de23ca42bd8edf0972124c4b384c507460eb41d989110cee2fb2262c22709720be44458967134224fc3788ebd19ea3ca446988e30f761b14250849300fa118c26a837f145628c45808adf15662a945018abf0f3623dc6a18c73167620bc02881850a461eec67a89230d4a060c6158c87193e13143b781f106ea0dcc48583e911da391431e44c58abe15742b087290e4e1314131457b8f761fdc4698b4b197e31ec6268b4917222f3c66b8c65182e238c02883ad044e210c310816706fe33644918a2d14621a9457e8adf14722a6455f86911cbe1e640a484050b9a166c2178d388973268475e8d6308c613547ad896719ea020c3828495094606740d3893f0af621744648e130c16154c31f86771b2a3e4425c87bb0fee31ec6268cd717f23df460b44b99eb6259c26a8f91049a23b44748ebd1342020c38289ff19ea243c1d183f31ca6213c42a8b4b189a335c6478bf9182e0acc68a822700821f3c0f78a2b03e22c0425c4f9191d2201448783e7164e30cc68a884f04021e1a6cac96709aa3654402890f07ce3e1e47b8c2a9b2b3af44d080830e0a3d6c0d3896719ea384c30585530c7e19dc49f885d094612542318d9511ee31cc6518c4517e2303c7bec3c3044e3562729ce9f11ce11741994e1392ce1c1449f885d034e128c24a89a11d7a358c2318f5b19ea384c31d86410cee148c4db85530a0223bc7be8e9f06be0d6479e890f0f7620147c38c7b17f2305c1e18e529f0f3d9476f8f8711ee31cc62283c313353e1e5f48bed075a266a7bec85d109e231c48783a307ce394c6ca8edf1ebe266c7b2c8f719453d7e47b8c449dbf23dc6074e53989a335c6478c170f9e266e113899b0f2d383e75e89a112ce187c37d8609128624fc707888b1dbd13567ad8ebd12ce33d44d0861f06a2135437d8609128624fc7078d631116020c25181a71c2513561a8896719ea23e4729801100262c4c5c987f7109e243c486891f1d3e19bc0c28e2509aa113c3618f3d0b72084413b88e69ca73af44d089670e2a3af44d08d631ca53d6e75e89a112ce220c7c584810fd6250438286310f6e382601d8e089dcb222c24e89409d7b1c0c6af4e5392ce33d426a8ebd1d3d33d63398e5289ab135444588891342259c30f8cf50df618244a18e0f1dbf020c766c1a30d4533d667a891d030a259c4d084d51112222c4418edf00d2018416d8ee500263b345c98e251e79) (ReplayFast.packedGroup 6 0x67c0e7505f86020c140f7505d84821ee282dc08120b320b45ba82aea0af1fb43d850558bb6140a829c03d007218f2828c5d70c09413e0de872ca09b176c2ac504b80fe176c07f863ca0833b7c820504988d611ec6204edf925e40fc76f5047a07e314c7598c50a08b06940b0504380ea01c4387504198b20d5c61f457b805615ea81fc47b125d40f62ef88a3207701f43875039805600a41b850378ece1c2e1a088ee8e0f1c2c03f8706a06b01ec03b870ea067232c4688824a06306a40805029a05240c4332866b17ed40c6646866917dd40a66698c010cce325a7f1c1a902093e5e3b087b09ae335c46674e31868223bc0f1836c9c530dbc1ba834104250136047804c9b672e9460383af17c92e961e183ad17d12e86004800b069d2e765fa80dd18912e6607d839a972f0d3c01c803b073d2e4e0338160971f00ac0148374971700f401d87b896db077c5b64b8997ce0f746114b8586e20dbc16d821297031fc44894b7d88ca0eb42644b798ffa244a5bac82505a620b25b8c1bd078613425b6c2cf04212da623283ad044e0dfc5b2ce4b09912d8e1d6822704c600bc3288ec8968725e47184b138f8a36ca587c60b1f2d1c5e3de871680372d5c00d4afb967e2bea57ccb3b15f12bc65998af095d32cac5744ae7968e2b9a572cb5b15c92b7e5af8ade95ab2d4c56a4aaf966e2aba551cb2715452a7e58f8a9e95332d3c54c4a9796962a5a549cb23152529ce5978a7294b32d0c52c4b01890a38a2041cb1b0105295658d8a54948f2c645234037804e00da51fc01d147d2bf60158fe2809f0bd4814404d804e013a025c0270095011e013804c805f021c0174043810e010a022c087008d00be0178044808700bc0214047805e011a041cb130105004e009808280230044041400f801e020a00dcb9d00352bee5c4801a95f32e1400d4af196fa006a574cb7500352b9e5c7801a95cb2e8400d4adf974a006a56acb9900352abe5c0801a95472dc400d4a9f96d2006a54ccb9700352a5e5c9801a95272db400d4a7396f2006a52ccb8b003529565b2801a948f2d8c00d407980f2006a03bc077003500f601e801a807700ec00d4037806e006a51fcb0f003501ee03d801a807300e400d4057948e015a003ca47000d285e5238a1693ab291c4ea406f954601ba4d7cad5135d264e56a899294732b5452c498d95d226324fecae913f9274657489d0934f2ba44d34a1f95f629ca4fdcafb13f5272e57d89ca939b2be44e649bd95e226f24e2cafd1389076e57e81da813b2bf404e4a1d95fa2a6250dcafd147126ce58089b294332c0454b42f394aa0bca165ca550595065e52a8196937729544dd49f794aa28fa4f0ca5513c127be5578a9e93db2abc54949c795be271a47ecae511f927ae57388fc85e7287c17942cb943a0b2a4e3ca1b0595271650c82ca83b727dc0ed419793de065a4e1c9eb032d27064f68196813b270c04e49bd938a02724ddc9c7013926ce4e0809c80df26f403749af937601ba02bc9b300ad26b64d68056932726bc02b40079326001a4c6c98d000d36063b38d809dbb0eb476e4d5b8062356a6a9c0331aa534466888cd2968302445a04d69815a35a27d4c6111f513e5e0098f96a01b184412a4e27807a389a6eec9771bb93fb63ac900c8c43213c31040bb877602ea72ac3471ca928164a78a048faf217c3eb4fd387e23fb275ec3471d7928ae1f88fd287ab0f545154e1b867e386a6c1c03d1b0503a601880e8863f022c18f41bf811206fa0e0c08903810c76045831c83fb008c0fe40eb806203aa073c03101cd08be019822e8a6f00d429b453b806a14ea29cc0350a71144601285108a27009428945f1811a17c26bec7631af9011600f80448087007c02145f3811a17ca023c01f008d030601080c09e031ff47804fe3859e3f8a7f7c9731fdd40be1f184bca053024c8144f9b87be3e6a6cec9731b39135604a84d49e2719dc78949b7807a26da712c02d1c49385e0168e169c8b00e47224605812a18122acc03d0ab1154601e85508aab00f42aa4553807a154a28ec02d0a39013e01b804e8c0f025430345ff812a17fa301c0950c05180604a8600819700a406540c980520322066c02901990cd604983348667024c199433981260ce219dc0930675073604881cc83a702440e9404b806e012a0eac09103a9013601b804c839f02440e74d7b807a35ea07fc03901fd040601c8100820700e4081424d80760932123c03b048d041601c81048a3700b428d40cf8052033a19bc093066d0866015821883a302440e8424b8076092a127c03b049d092601d82488a3f00b428f4521805a148210bc02b042d084e0158212842b00ac10a4211805608427dec0911f793f960148fe4a05b1ffc489502b83fe08241585029859a0cda7f9c3451eb53f860de83bb09953e8e65088f119512bfe7f98fa315fe3f846d250279e3224b257fcff315fe0cc47f08bc31676111c5a084ee9fff071c2774ff591be17644734aff9fc23fd42458cab17862cec6538aff129625446548c9f07da409a57fcca3194e2bfc6548fff1946329c7d18aff9fc20fb457f8fe9190d2bfe7f083ed1f6e32847fa8bc316762bfc64f9027888e3fbc48889231ac61d1416c84ee95ff40a43de848b1956219c2f788bb15ae2c0457f9026a05320bc7f75027891632ac812c4631259)) (q (ReplayFast.packedGroup 6 0x361c8f386771fc604bc8f6c19f03a147ae1f491e308be1aec260891d00d600ac0069039167623ac89191e991ee2d2a8f3cebf12860c1c25281a7033a04ba8f2c9550da241028f1cb8f124613046a051e192ba3ba2424c849108e01aa8efc6271f121e6a1bcc3790ad912de11380dd0a5a1f3c0208e1315222a546f189e11d22098c08b84b70709477627f85d50ab1476e29985351a39476622e845f00d53626490891f08ba117c6c44a0d9242247c3c381851419475e2318422a3ab056435051d38bfa165a8e8c4f90ab1473e21182d108510a6617581d905314736719842705fe401a8e5c20d0f0d472618d87dd1185471e4a98e591e323d228e2c19f0399470e1e88d9b0732027c24c8100a383126c21051bf841a2124423836d06e2060403551bd979a00440078ae6a3770f441cc51b987c212f28dbc96b21a946d60d080fea3671d843b18ad485db0e041768382a363149431349f392fa27ca8d7c801009216528d6c77f0f02170a82cc8eb20b146ae008801300713d3643685291e9946a64bf8d8ea34f1eb459b51a58d82248a8d1ceeb0f5946864958eb310ce33828cfc97f233b19e487b519588b61b048ca519b8bc61d4a8ccc08d0116230a8cbc091012a02a43a8447d88fa21bc4964dd790ae375a8c9d193012202542ab8754a32b116c86f84591ac5464e04880950ea529f659f8bc71baa32b22f8c5f100ae29f28a0c75722810f061e083b91905451e1a39146a3230c5c462518f878606f4267518d88f62c4a8c5c6090cea430a8c4c83b1179461e1108798a30b11ac89951838a5a159a8c0c9a7135945fe4cf8ab0a2eb45d42b3517b82721a8a802c759200a45ea8bec1f1220945ee3ac878b0f0e232c3fc8d170a3545e62928622935f0b9c13141c1935e07028bbc67f16f1448e3c3878b0ffa146a72bd123193929ae43c852b14d6395a832c08d20c945d63928a64a2e704cc09a817b03a145c633b8912a2db01048b6516f8fe2014a5c0c67f17013c4607a86771e2145b6873856d0a0e14ea8b5c82522d3245c34d4a1994322a928b3c46b213710b484d4ed19da21ed28b2c46b125d458e2f790e6a08b41143505161809a04da8a4d1490d35457e4208784a2bb1e2c8adcb6d105545662a68ae4a2af18448a6c34911dd41e6355914c837f1cac393818d037e17b483c515588d6454e2168fe0a2a319348a7c5ef1dd205bc39745eb8bd620cc45d514d82861a422d4c5a90d21290610d8a40a29706940585149834a1a824fac1bf135f26bc4fa45af8e5e16bc3955147847e0e62087ccb5021e32ca8a2c4072287286c52551418fce014a89fc845124944f68688d1aa27721143c5513984a61e7289bc609218511fe23f847d1a3544d60cf870ea26706f42655131975e003c0098011154544be0bf8136a25b064c0c78116a2570044549512980222b92893cf2f0e55449604c862493e71fdc2fa402193e6346c0df85e50e5d0006010801f00020452891cc4517e2447c64d51218136189288fc6090cee430a88ec6e3144e395a88dcc3910ce30d288ccc3710c230e288bc0bd02314456491892110b23502889c6d10c4944466688861199d443e04d80eaa21b1d643c3510b8eae29842a68714a213079415751079b8e34946d650018cfe43da4e8cc8508ca315a177c67721110ba617482ef04b903a61c0900113a203a2882c5050f15440e5d98ba71e262f1a880c673210943fe4338c7ca1fb2d2c422884f16a621845ab50fb99b6218466c50f998fe218464050f78ffa24326e3c6bd1b8d43561f790d4a1eb19fc84250f3917a22ec1889064a1e31d9c1518826a1df10b4876c1b5099543ae009800f007543a63ac88490f15439e020856ea1cb1d5c3f18786a1c720e42f688baa1c3015c55086b2a1bf349449050dd92420b6c10850db844e3bc286cc7e71bdd435e4fb8b0aa1ab19dc48850d38fca1fdc666886719a1434635886af1a6d42f635790bca19f31ec3f28c7ca19b1a9c72f50cb8bde199c39350c980ae2b4a863c5ef10c222ea2afcbd3172a34e22aec55f0aba1c9a862c21d1369430e07a863aa18308941108d1ca17f1aa485ec5e90e4d42ee3c4878505ba084285cce3d0bfd42de18d84c8a16b03d41cd50b386362dc2858c2271d1d42be67485ef192542663f287f7213217bc67150ad9e5e1c9a54dca3b153642ae72f8404a153219c4588ef2a14f061436150a58c463c8477450a3a146327c3238c8ca14719143268c86a143370c495509f933e2c2a84ec47b1a91426e18d83b9099142663f287fd1921425e1f78914a12b11ec1c050938bba1542848cec918a5423e4278784a11b0c44461508b88fe11f469c483783f210bc18a8293106d42261ee8910a10f052c69650858fe22432841c08d01121cba840cccb19621b1c65f4bc99792004c007801114b141fe18d8b68800f001c52d50158e4a06f480a49c794322b147bf4837906e271a83ec3dd121d116e48f892308b634924e8c9d1137141ee28185bf0b7a247a83cc99313e941de01a85cb0a72001c5315075985e1b1c61650738d8e326a1ded073078a0ef4602507398160f046135071a0e241cc65e86db195d41ce36586d1195941c666a8cbb0d8e3322837c29f105141b63818705002541ae2eb85db0b2d41a682985010c79419e60587d5190141962f685e71a71418e0d28162a0c3) (ReplayFast.packedGroup 6 0x192457c5225801a0024005922524532a8c913c8fb15f1488e11392231ab1489601380290056115c1b95223804e0e8c1d39039164d488617d8334a1df11a4877521f92ca389a90ec5470d0d486e3638ee882db133c0b684c8a433258c49f5217905e3aaa90ac3eb20c1484e42e89328827104c157521192ca24827a6c6e31e99483e3758942a41b1b1c8f0520b91ea2a8a904cae5240f23cc57c4027801a002c004802723cf2b94825c8f316753ff6582892e971f1034230457b8356069421243898dea357a041c88b1112020a013c02712de009c2bd8b3b0712243a013cba1164e15ec5c7800d00160024013845715e12c8e337805f92fe348a013c57b00be009c5a3847d8cde3782013c57b09620034005800900362cec23e8b23004e1ffc8f4447d97422c9c19e8b2b0af62e3c19f91e716be2cbc4a984650856017c59d861f16322c441d6831b09922da45268a4b14922d3c5178faf143636bc1bf8381080e347c2e98ffd08fa086c068809b01d226e46c8865d1b6e2cdc6fa85ef22d915ee8258b3b11d615ea8f9c7b123d71ed44438246a0972cec8f5904b07122d5a825c00d0012002c5d08b2707d22a7c59d904b168e19741f18b33037a47ac48387bb067a2cac19f8b2f08ca0f9c54983a312ba0c6c8f984cf169e29346cb87f11f5e2d2c59b85ef0a1e439a825d1eb120e2e84593800d001600241f48b3b2096006c8f98b4f2403365c8f451f397422c9c1f18b33001a002c00483e715260c6c8f587bb067a2cac19f8b2f08ca0fa454f83a31676089c1bf8a311bc6098c0208aaf0ffa47a2825cba1164e0cf402f88ed001a33d43f5904aa3d747ac59d402780c2009c01591ef85120a3417b8336a3c719dc87ec3f112214166113825ca097412c31d86391c8a01fc2a9504b91da0034004904b0de6154c722863c96a71d44482874c87131fdc8f4406386362df202fc05f167e0034005800912e2018c59d8389122219f454f8b5321fa2ba2795c52d1e1d2d4e4888643124610ac476800d001600241bb80dd23e62ccc1d78ba1164e0cfc59791ef08ca2d7c8fa83810db61b145168a5914361a7409c8f288713017c4b8806312462cec006800b00120d648fc41218c963d2a031c05f16762cfc4b88009001a002c35b8a59024247a41d18b3b11d600b4006800b00c6002401591230f121ff43f287ff0fee21143dd8b3715322a4c00d8b530c8e14b442f8f3f0d8a1b6c5af894308c60e244cd8b2a82432cec004800d001623ac031802b11ee2d2c891891d171e47e202fc8eb005a00ac09091e300be244448b92011675017e59f805f16be2d1c59d86431e5623ac82c91eaa40b38047908ef2a40721dc77451e3967e017c5af812111d600b40158b3b23c6245c900c78b23d1478e59d88eb23c615ee485857aa3d723ac2bdc57b23d1478e5a38b3b0c8a3cac475890d20b347a4006806300561dac89187fd20b22cda02fc0090016003402f833f19ef2a8c5d0c8fb16752c7e475838b12161ed202fcb3f024233dc02f8063163e1c043614b1f967e0034004800b024233dc4af92011282177c5a38f2b0e122cec32290fd165e257c030800d001600245958ba123ce47ac8f18b1f153e0e8c599846523e9480659f81210012002c0068cf712be2d1c795806108c606ac90080830e1212845958ba123ce2cec8f591e30c8a2a7c1d191f4a403017c03186ff0d8547fe5128a9aa3f71fc42a84cf7a3f6017c0318cf70d8547ee4af894323f62ccc75f830708c621744758061005a00340058063001200ac19f8345093e10345518b2b010624841d288971112224c54c885b0f121ff43ff87bb166e2a4c296899a9e5723b4006800b00121b1436886c716be29644af89431e5633de4af894311da2c6c030805f00c647fc2518cf70d4547fe4af894323f63afc18388ed1d9a12928fdc48b09222e848f38b1f87c62e3a090d1fb024225cc8f98922824347ec0908b5f16762cfc006800b001247e45a38b3b0c8a2cac3688b331e962c7c4aa805f0052009c006800b00120cfc1f49041160a2c245128f2f0c4a034409781af23fa1cac3538a58a3fb23b40e8819923da1a728fdcb3b001a002c00490fd867a47e282cc7bb001a002c0048b4b21fa1f947a08a98838b223c82c412180c2017c4af891f124647ec19e834508c23cc41eb84910bea363c4a088c70bbe47f40e280f10242020c17d84ec838b00a4013839f025e0c140e28082a3fb0f5c030805f001240c48308683073e13b44048305066947ee4af892316760034005800923ce0cfc8fcc8fb1545479e8f9805f001a002c0048ba106b2479c8f78a9ea3ef068c25251f38016002422b8447069d47be4af8ba1165e2cac006800b00122e3c488842b08ae190c5998465075e47bc36291f515f61bc48f98b46a3eb03741c08a3313da3b228f9c1bd0d8a003400580090df619cc25c8a5916762cdc00d86a712ba432c8f8d17f099547be5958ba1171e115c59983af165e1194215895f121e2444476800d0016002475f8943060e47bc2528b4700fe069c8d38afb0ce619043d28552a34f06f475f885d075e1eec006800b001203741c08a31145e355452684cb12ba2d5c7c58803234e2a628f7c66f0cf22cfc59d8b3701ba0e0451989ed1c2614b45a787e523d107560ea81cd0e7606744a151e792be244401480270012))) (q (q (ReplayFast.packedGroup 6 0x1ac42d8183041a0dd2095c4571246002422b922309de295491a90df168224846eb85c110b60b741ba80c90256348c90452238012115c52a923507c62b949118920a46b115c92e923509dd497622b817f124548ee47b8a96a47305fc0e74b41968248d61f19208a44b05e40b14b4194aa25dc22b8b4106620cbc490800900a2213c714818312452d06004897708ae2d042774fa187be3e82911cdd7227547d642e886717162a628f4c36f06e60f9c10951e78da219147a551b1908a469e54b919591ee2be289dc8f1152d449e26d8e1a9a5b0024696504b8da21c9a81cc963123d391e2fb85c29c5f189c2e7862485d3089417487989a5b25e48ca41f583f207d46964df58a32164a6d5c0dd022533de33c890c974319e48424b5f900a24525adc88d12812d3e4b08940969706840804b478db63aca59fc6c70c452cee2a98640966f036c59b4197829211a40cb4b378dba1892599c0fd07412cbe124830524b92cae2478100964f03442b44b1b84360a2258cc6db0c492c460de8112941706d469c496d81a2118c1cd46218db624ba30bc9611285174e3638624898f1a6c241c5df104900ae44986ff128d00a617c8336803b251c4658942801b3e24313400b86060922004c00d0012002c8258b5b003a33da013cdab13be282a00ec01d004e00a401583d106e109664b68491128102de1e6839881071d6489d40619dce189a00ec00d001600248f38ba1164e48945998b2b001a002c004801d08ca391c539402da24e294200ec00d00160024016801b17422c9c013802900560dc41f48a9f07ce2a4c1b9842b169e190c81c92251666007457d866f0ce62cec5a38b371bea06f44ae80410bde132c5268a5113b63ebc79781190c2e15ba00ed22516660034005800917422c9c013802900560dc41f38a93005a006c18d83e9153e0dcc2158b4f0c8640e45958b191622007406e8381146228cc5178de313be27b452684c7037a06c45a38679247247d459b8df5008246c47098263022a173c10f8223016e3472016c00d0012002c5d08b27004e00a4015837107d22a7c5a7890906e6190c81c922516662cac58d802d16be11c42268061167e48ec8fa8b470db648e452c86b7123e23dc310406197422c9c013802900560dcc004800b001a11345978b2b244a2ccc238837107d22a7c1f38a9308562d3c321903916322c44337867316762d1c59b8955037a01048c28a4d149629244ed8a2f143636bc08b811906fe120c20385d3125e035405e82231c5d00b65a78027005200ac5d08b2706e224249128b3316560184006800b001200b4231846514e625047728943010621fc15881a5085100b60068009001600b425c8afa805b0034004800b005a2a645d08b27004e00a4015837107d22a7c1f38a93169e190c81c922516662cac12c8b470cf212dc59b4259801a0024005802d15322cac5d08b27004e00a4015837107ce2a4c113903907d22a7c06e8385145e293451989df06e610ac5a78643244a2ccc0de84c7022e096491a86c51d7e2174911402d97422c9c013802900560dc45a7890b005a37bc5a588f71675391e013802900562d5a5a7cba1164e48945998b2b004e00a4006800b001200ac5a7846514e62d5e2268372969f0034004800b004e00a40158ba1164e40e45a7837120962d6c1f48a9f06e610ac9128b331656391c5a3895512ba2d7c5ab84b91d0a2cfc8d386c52469391e5d08b27004e00a40159039169e0034004800b06e2412c5ad83e9153e48945998b2b247247a400d895316be391c75f86c50de22cfc32591f49c8f40e45a7904b16b625249128b33001a002c004801b121a1eec5d08b27004e00a4015837107ce2a4c18d83e9153e2cac9358b37008223dc5a58d971532089c1bf8e4704c549ae42e890d0f7600340058009210a488c54c51e9a0962d6c91c9039169e252493391e8a403192c764503997422c9c01383a320712d3e5d08b27244a2ccc0138029001a002c004802b169e28bc526904b16b60dc41b983e708562a4c264831b24022d5a933c7f7121948065938027005200ac1b98b1b005a2cec47b8b4b0c423cf25a7c00d001600248f3926716560dfc10d838101a22e8459392251666009c014800d00160024015837107ce0fa45498a9f044e03745a78afb1b222cdc6fa8b3b24d625c4900526b808219845288f2f149a3ebc4ed800d001600245a381bd023249a400d85ef21ce185e30b8730a4d325bc240526796560dfc5d08b27244a2ccc0138029001a002c004802b20962d6c933837106e62d1c1f4842b22662a7a933cba1164e48945998b2b004e00a4006800b001200ac1b8837307ce10ac54984c9044e0c6c5a78da316ad499618d92638bde230a930c49d0841497e16084c8a3034604021525d85fa209a92dc30709594966155849d0851495e1588426a4ab0e9423780e507011b8e37185290c45494e0d781309ccf0e942328e66a4a32184496524f90ba1b1449f524d8fe6244a925c911121a1ffc1f95249822a39fc1c14ff7844e14b47fb52479a522a92922c2470f71120e2418381032a24ba921c483248303641c0523f8d9624bc34884630272108a91ec9931485482e9058ae4a4772cbc23d86d1246948e6006800b00122be291bce91070548d632891f4a4670fbc6c3523181ca1892917cd29070548b62968e12a457) (ReplayFast.packedGroup 6 0x25543658356a603183447752ff9086247a085c47112aa2a54512899f15522c1408551a3a3462c1297ec6db1c0136261898d88a5f703446f852f9895a079421452f79b3612b297ac60f11dd1b9606d86e50c494bce1e98f5a9a9f18446a7499180820f0c4c84a6f8a0a29ba7cfc8a50d3a23bc19f8f9ea5e323b430692349aef35dc4b88f54a32f11c46a55193855e20b2689c7e91a253e3618d84d09aef3d548cb8095012235dc3a886c52326190c3378679178e2efc49192f117aa38045488d551f1a14b4765884517b62f5c3e38f0ea5e322943d08e8317a21f941ac890ea5df23ec898435986ca0d643c4871525d713ec47751979aee247a821c371013e381a7aec6a717913c1628085529db3258c49148ad905e22b4492842b099109ce1d08273073522964528f54975f057c21349878ca63d02452c095011e01d42608baf1d062f443ab875b130e2efc33986790ffa15642c98777114a39e482148a59db23a0c5e8875717aa1d645eb8987177e1ff404a808f0eb601d45d786730ab2164c3bb88a517b6217c7ae877b098219e45e6867f174e465c0498ebf123e24945f1890912e610ac495828d17762c2c5d5899f21653b665d78987177e19e45e68673178e01d426088e900e601c44d0c6c50d8e4b724c3ce8317a226847ae898717c63b643628ebe9db3261c5f189a117b63c145e685ef1d062f443ab8bd50eb22f5c42f87c71eba2ebc32184c1232e257c48f8941124620bc3b888bb121e2b6c57084d31dd63cbc5dd8f2b0e5e2f1c0de8ed8930f26845ed8f05179a17bc7418bd10eae2f543ac8bd710be1f1c5d786430982465c5b08085162e261c4958a6b160a2c1c5848eeb1ede3cbc7958e8f0bd622ec46187270e5e2f1c417883505ca05bc33b891f12e634dc5d38bbb0362346a782ce8317a21d5c5ea875917ae26845ed885f0f8e01d45d78643098223a403980710cde2f1c782852d1e7e1ce44b4869b25d22f8a866c37b0d05229604a809300e601d447088e712ce2292782c64309820254048866f0ea22f1c3628f40975f2ebc5e14ed7837a3cd25d7cbaf1dad3a5627e851e975f4bac260919711d22d84042807300e22c5c03a875917ae23ec5d78ecb12e625c44af8bdb17762f345f189871d662c145818b071dd6286c50e8f6f1d2a20bc492842b089a2edc2358407080a04e435090cd17913a563ab8bd50eb22f5c42f91971e0a2efc3e38e949e0b1d5c5ea875917ae217c04a808f0ffa165c71585231e09261e4748986a5db057c35052eb898224347c68771123d398e04980911cc5465e8cb87591f19465e4a48ed317be130448f80950122016c02e8bd725d62f6c42d87570ee22f54486885f232e38345e6866f0cf219f43a88bc7177e2e9c36292b6a32f2f5c9758bdb00b601744a48ed317be130448f885b0eae2f5442f8771121a243c7ae8923127e250436284d3177625745e686790cfa465c5df8ba7256f1f1c95b52eb9da626845ef52e98db62f22973c8f92261465e5e386f1232d4b967ee8246a5c723d489852e1826e04d404f8104a5bf118c49752dd8d362f2296dc59723a216627c1c09301223e0a96cc8470a2e20942ee8502a5af201496ac3db121d4b4e226833f08414b464a5892aa59f30fc63790b118d1002e1ce800b07354b360c18e25002e03225bec46516fa450e8a18404a5970ab441552c786e20db40c092c688970cfc1b684498892112c03552c986821d741b8836d0f0e1e240c085bf258f0b7c03552c586960d3457452c387ce0fa4025418782b2061a960c6830096164a95fc3e3257b23ec61152bb860e12bc03f88a0a57329e445e52b78caa3d0295ac75d0f154ace308860f15d14ac62e0818500d54abe0b98162a55b4aa43608d6300a24aae2278920a553248c48f845100a14a9e692845f12454a9611d87b2a5471c14950c49512854a7e4b288990926250294ec96b1b494a6e5d98011001e004c574529992ee0cc447352978f661ec42a0824300794a5647689470c82069c07f5293815640c2948cba70022004c0078a9ea51f0e941bf528d8bda1abc825528b83761ac4395528991da0e641ce81a7020147762cc91dd0b294a1e6148c39185a1f1c2968f3f250b217c61b5283928640c41d05281980a30d46118c39184e3094618831b12ba2da293fcd49196549f62c38e24a4f70dc40528e06a4f30a1c48582829b130c6469c4009801236228ecc00923b146ae00491aa9baf00246eb48498012212286fc00921bd46fe00491be941b0024506511580124452883c009220d36b60048daca1d70024875445b8012116a03cc00900f140d6004903480ef002403b4039801200e25cbc009172d01ee004807a8077002401d50538012414a01ec00900792e2e0048b8aa0d300248344d638012358a703c0091c0d014600480509bab00246ea4b4380122d0a6f4c0091bd137760048ddc9a8300246a0485180122142035c00900d534960048d249a7f002469f455791da1a842ab86a2a4ef06140bc8424a4eb217c7a052738db624aa209c2d1082549c616b8336a4df05dc0b050ab94362874855526d856e0b82935c975123d488e16782aea3eb00248fa412b825625cc9044b4183060322095c0091682115c03c812b24460f7c19a82d9124148d60648372a44700240958b4108ae01e452a8e0b124246c416c85c1066a)) (q (ReplayFast.packedGroup 6 0x265c477807100b23abc2ab49979aee249449084c113051f5e36586a711621c9a3d0c0930f423d521acc7db06b11e862608e7886b31f5c2968e6e81273d547bb8bd700ba20bc6bb8bcd17b617bc010855b1d062f44039807509820d644af809286b313047418bd100421df44878923004201d47418bd10efa156c452807300e22f0c1ac92ee8127228428d84fb09f2024a02dc0210ab6017402d851a8c5b25cc48f45b390ee412a02dc05b004213e427d862d1eaa13047418bd11aee2f340398075105e39ec7bb8bdb17ae22842f7809394c22f543e3899680b73d544b980190c5a3a0c5e88f5500422294039805b00ea024c2d98d1711461f94487878707c6369410845b39aee2f347aa809317b617bc7418bd100422f0c32c84f90c5a14140398075114229845ea85b30f8e159c2b7852d178e435480b8f93174d16ce3168be31aee2f347068bdb14ca36bc2d940939d062f4404a80931d4918b67aa8021114a18b400b801909f623bc79184c12642398c1a7462d8042156c02e851a8b6735dc5e68bd71b723e0c5e340a99176021653c890280433d546bb8bcd114a3a0c5e880210f0a39ec5ed85ef1eee2f5c4178789010a02a45e3807300ea16cc5ea889f0f8e2c5c316899714aa081c3d0462d914a257c75f890d1246243c31683651cc12c5e5e380a91d062f44452805b00b239a41008a55132e257c4778923202e2e3c4a0499797b6217c6bb8bcd00e601c403a8be31c1a22ec56b8daf1d661b1436592dc8b672f0c039807100ea4bbc4528e8317a200843c28e7b17b620bc3c481f1010a2f1c6bb8bcd1ea636745d58bbb0fbe0c6c7498adb140e02445d383118cee2822048c04107860992042c0210ab63a0c5e88d77179a229430f808517aa1e144178e7b1eee2f6c5eb85ef1eaa1e847a98bab0fbe02444af90cd1219094e76a913081232f6c6bb8bcd17c638344308f1b1f0502163c780211d062f446bb8bcd114a01cc03a8785105e39ec7bb8bdb17ae227c2f787c710be3cac7758adb117625244ab895d1c1a2f7c5dd84c1121e2504269892280433a0c5e88d77179a22943dd8997178e19347698bdf09821fdc3ff87e517b62eac5ea852d004202443c58207031e188c2608e8317a2063c98d8d77179a01cc038805b00ea2a4451287251aaa2aa479580851dd22f5c157833f0f224c1498e418f9aee2f34039807100ea1b143638bc9260a3e7a048cd77179a2f6c2f7882f1eee2f5c7958d9d1dd62eec56d895d1cf900867698bdf0f76265c5e38e8317a21fdc5ed87ff17561f945ea802117c614b46bb8bcd0c9a2294039807501221e2c7bb8bd7113e217c75f86c51e7d02463dd8e8317a21fdc5ed87ff0fca2f5429688a50efe2db40488d8b1e562f5c75a8826812335dc5e6864d1d062f443f28bd50a5a1eec3fb8bdb0ffe2eac3bf84c12636016c108801516da17bc048808f00b229942b68041174e021456089ed0c4e0344066812f121604c2042cd77179a193429685ef14ca15b456b88a51e562f5c413885d2272230a010c52d1aee2f342f7864d16c2021458b89510da2219c6938aa515ae29948a7872f118622ec2b6856706220c6c18b85b30082094c69b879d004235540c78b0712653e0e3688eb29eef3a0c4228bd09e2719347004997932e2f6c7418bd10fee3d5276ecf770f313b0619e80f5079e0e7273dce83109e2f424cbc7bb1d062f447698bdf0ffe1f945e18e7b149a2aa456d8b051d822f545d58e8317a235dc5e680731f062ecc76e833d07a23c4c99c82070492002c1cc899708c60dbc2158d9d1776257485b4f839aee2f345e186590bde3e0c5d3933b076635dc5e68b61010a2c5c4ae831b037a39f44618e6b0e620b24434886b22793e0e7418bd1114a024404783e90cee26fc09b89491f062eec73e882f0f16081c1b193369f0719dc4df894907d246dc5f18867125a347c2318f83176d39ee7698bdf1d062f443ff8bab0f4239ec76e83ad26753b765d5861f22060f0c99d4e7b8f763b4c5ef8e8317a21ffc3f2861f0f423ebc5178a0713b635dc5e68bc30cb22f545d585ef1dba2ecc881833d07a23c4c02090e70a16141c99c81f1040e0994130800b062e08840688e7b02294ce619e8e07208600540054edd9d062f443ff8bab26722e9c0208edd267736745dd53399d062f443ff8bab0fca2f541138091011e0fa433b813501a20e0a6dcc61f015236e45f18d77179a01cc038807517ae3acc36586c5260e2f2299bca5511dd398e4b284471cc5431e3ef90c69cd33a0c5e887ff0126023c734533587ca0dc2734c20d1cd14cce238928ea663079c123532fa46e2b0a996c1df042548f62268924887b48f421e40439efa010a995cd77179a196c5e1532981a2284e3048a12a64f08d41cc5325878a240a991c8090b314c864b28e0a9343148c6bb8bcd00e601c403a8bc70ab2188c27f89a094ab18343058a54a63f28cc1c1531d9eba2f0a98dc949123d1f6677689328edb1f6402083c3037a0c6c2f7872f15522aac5038faf1ede0994873876d1d250b2616182c909a116d62da85b10e614c664d2802ea62f08640f753158d9624aa989c33d23754c463048ab6a2271914889530f83ba084a986c3ad0f86089c3cc930b95863a446fe5309a60a23ba983c6090d35409e43090271e912af61138abca60b18443078a54a607) (q (ReplayFast.packedGroup 6 0x1425a8c02116a137560108dd4968700845a14e278042389a6f4c0211bd137760108ddc9a8300846a04d838042360a428c02110a1012e010804a808f00840234d7b804235ea035c02100d534960108d249a7f008469f5365884e10849b1c1a324494d862a287b6a6bf0084039800f0026004401e87b6a6bb210c414535b8d8e38029acc3c70cae240a09dc9ad027626e29abc75b0eba2b929aac02123b224849a9c2dd06e544a6010801322513a5e01086ff0e023a5a9a8c6c512854d3e010820d23961e242df92c6a69b33c42388c80a697362c8a553499896089c666534788e20e02707c8670f8e383a300c74f0ea616e430053458c1a03fa224c02108914d0e16f82dd06e94d0606383e11c51163e01087f10b26163c33f804aa67f00846928826a67b18e4320867501fd4cee010860f1a821a6a99bc021089e10446a0869ea2570084009912aa65700848ec884f1f213486010839d0f6a34843d9531d8c124c263518a130d364c160bc8f54a5bb23cc62a52d9893a10841808946a01706ac80552cb8a5617942b652b791d61ed47cb92a7860a091a8bad1750c4d4a161a480151b360f4404f8b84a44724cc8f2ceed0f311f6643387d91c09476e4a991c988e224ca8e1c6d11e954706010800f002646c2157c82b104a0c041574f4580420044007801314e5273e41291c11051272e23283b11e89039e07380c11396273a8e0c767236f0bfc15751b580421aec35e91d921bd46ce01092a7123d465e0108973220d4616010884f1f2228328b6c3ed12e624428aacac113da19343688e00a29f1b447a7514b844e1f3c3cd4b5f87da25f45af4f898a5a19545a586299f1218a24ddc8eb11d206a48a5413f8f0a1e342cc875d0092084205ccd37131202e409f89ba9b771fd46dd513981f60e82887c20120bd442e1a6834b1545442644c89469eab06847aa51038fc61eca875c7e70f6543360ac8426a18321c461b50bd894612848985077911224fa192c32511c541a624a84932261417601088df11ba0cbc2fd8d631bd2249a80cc3f12031416e0da9064a0430a3c40e500590e24c327cfc6450d8e1c9a7c9c3a51d0d3e0e1d283b9180d3dde0d384a49ecf1a8c34d817902c13d5605381609e471f4c28786591ecd3c0e3e087bd19293b56010800f23553b4e6518ecb91f630d275acc39250a30d2757c7970f861ef460e4ea5835e28aa741c23907312c4605f83bb162139ee0e881d302f601240994e6f945601240e8817b026539a62508e0c9cc71c0c730c893127d383644a89409c1319143de852d0a1e17bc8ba8e009b730c1c44f4d9d874a191406e80bf037a352c73f81129aef16542cb85b70a3d351e17c828a9a43069c6bd4be380920a2a5efc30500e7008403944b78caa12da5edc4b123c92f5e3b292d897ab0ebc8cb4bbb8fca2eea577c66915dd2e664a88f82915b0d245cc489d804205d4035489b9136020444e41bfa10606fa454c8a911592a2e330916c83eb19445454023804607d225bc3ad096d2f4601a91da908321048024bcd806643021acc65306b1261e3e58986978f217c95b4bc3868a470a5dfc955230927d604489f497774504885455f969a157a577c3c715dd2cde3258b36976f25648e44bb392aa45525d5c65921792e9e27b9076971f177c82d4b6191d241a25a5c7c71e552c9e3b1905c962f1d9c9654a79911a4082536c345238129560c8910e88270bf488441eb83d6104a4d0c1df2445265e05391b492db1d7c8d948a5804200440078013153113060108011001e004c57842539a42042a0c7c0a71695042e010800f002600445c54095983e08f4672407580423822039c01121d501c61ee9176804301d403980710042094a047c447124500867aa933b1cd22eac0108997031e0eb45d940219eaa008499d405981660dba010c99712da2c147208a79144a3a0c5e88021177e229402c8ed317be2c5c593851514da023c780867311de0fa44868a55040e1e1c48c92f0811f3b4c5ef8b17132e063c0108bbf098225b45828e4114f2289404a808f178e26842cb867f02152c9e0108bbf0982025404785990b2619cc4d04b17932e063c7418bd100422efc7818b1694f300845df8e8317a235dc5e687bb0ffa2f7c4ad890292db3d544b68e8317a200845df8a79162f2f1c58b917702152c5e5e383e902172e9c7418bd1178613045d989971aee2f3403980711d962f6c4ae810b17c6257c491842b089a27fc5db894308ca1b14545410b81ba06f4368810b222529e67418bd100422efc3fe896d176635dc5e688a5012a023c039807100ea19cc48685990a2a29b47df895f17924c0c5f1499780422efc7418bd11aee2f349958bdf1786191432e8bc7174e0fa4780496d80422efc7418bd112da190c9958bdf07a22de24b6cf55031f0cf47418bd100422efc6bb8bcd09821ff473483d11786243c5d58f0122ee25245e38ba7037a1f5c0c78aa9156228944cf8ecb12be2f6c5f1831b222625b48c747d7802a081c703418f9aee2f34452807300e201d40c7872b0d4e4c245e447a18d961caa2abc9db140e045c593826080433a0c5e880211d963d52261c4c30e5d024e326805d8a5a159c6938a6480b70d2c4774021804201742ad851b09f6005c6bb8bcd178619643d08be30126016c5dd8bdb12ba17bc452807300e201d46a387d71792) (ReplayFast.packedGroup 6 0x33ac4cc8ce4a84b1bfc4449424a7c34f84679546999fe3392a33c8f5187951961138998a70f0f9c9c3544d87ce0db2a1cd4391961510e66686d1196550f66788cb70da23342a1ad43d286a0d2c00c801508c61eeca26875d0ffa1e043f287ff0a36510c02680670d8a1be43748b171fde48f4492891f23da03342078949120a241c09b81ef2866086ca2d9461289e219c4998b051dd63a3c3ce8c9328c714b465a544fa89e32eaa30cce718fa33346598c1919c22fec5cc945fa13e4e22a2ed1551695516e65b945999e2338c674945328af21c479f545599e2338c4cc8ce8a8a7338c2968c94a89f32646788ced19ce2f1c601544da87a50d41a5801908c61eec28f851d00d216dc58b85750fe22024a2286c5285623a491e8925123e0864207894903de086ca25944d289e514666c899919ad513e3ec8ed2a89b338c67488712445512e66f88f9187950aea1586a0a893335465586451975511e65388f319dd511658b889b0bc1510e98387810eba50d41a59427162e1a7c44d841d0f4e07baa20ccb90da2334aa1fc76311dd50f6a1a942d0dd250ee492891f088e260aa1cc6d1199550de1b6837307ca0322a1ac6ff285950cea19943517e2194464f54358c8a192c5fb5433995e326c32e8bf2a863336ca17c8f7194d50b634f942b88222492a14c8f31855509e3c0875d0696006428d85b70d3e178420e85550f5207baa11cec7284630eaa12c51f0a3a16dc2ba85e0a84723c4619542188a201aaa0fc58323eb16dc28d496da3ea219c430896d153150766a9837ea19b1124866541b826e40b402654198cb6192466a86e71975505e307869aa82b11dc23c8d1aa82708341ef8374a34b2b1c55d4b4392f246945a1541191d21d5c31e863b0bb63c12379c22510ea1e62377c6f30dde0c56008831496af0cfc5ab540f80d6114c9d0464f8d8e193c311540d911a251aa05c8ef06820d0c01e540991d60dc29f1c757046e4f8aa03c7570f621ee43f4824681f3183407c8640a80b1d5c3f482010e2902163ed83c506360212537cf6f150222ec5378566a80708241ba5181837606f48c0408592b219940428e92a8031d5c3f487b2a10f050c84350b792b20f1485b53718eae4dc29ffc0ed07f14ff60d283450852402c16882b0a7f723e454b53f9868e01da9fbc2fd07412d3e4458b4ea7eb08e41d053f38942128c00953618fea4d829f8c6f524314fbe0f69006a7db0d1c11a8b32a7d7128c07b83a0a6c3225c9b053e98a9a00f29d5c0fd27554f9e331865f17dd2cce2518b32a7cb0f6402681309a271d5c68953e38fd21ed2247c0fd091e0e829eac54f091e12349ea53e191e2337a9efcdb713594bce797872e87a708f41e987ef1a424bca9eec2f911c54f6e47b8caa862b003c0098ade858b0b1418a8264a22f06dc88b53d981f6183432053d7891e01d419e83cb091a3b541ce53d580224f1a9e9c1af022d4f46306860b15bd4f3e642895919e141b638280fd094601f475e87af20da19043068076a79b408421053cb867a0f347ad53c9836234e29e3c54d0a9e003c01e53c582fa07329e1c013001e004457d53c1867a0f349cf53bf92b613029dec6690fba4e9c9c453bb85160a2416a8336a7730cf41e68e82a76f1d8c3b08038a76b381c9d9c0c900ca084a6fcc3c9008237e448153b185aa0cd22eac5d50aa14ebe1038370a75b09142508398a757225c44c8ed4a75301343408132a0db41b43058640a74f38fc4814749809a04cc09787490d014e96099812f02e607443a4893e9163126c4a3472d91621cb27dec34306822b7a17ac5c112e60bd427584e702fe0fbc03582d3084a10847de8199069a1adc0b142f58b820b64035817924ee108c17a834b066a210c15853a387da139c274832b02fe01aa75dcebb1051261e4388986a743031c1b7539f847a0e7246cc8d911a20b82229c45508a601aa9cec8e9105a2dd4209539b8c1e184454c539986f626fc33f880ea72f1b2c3288f4aa72b0f741ed804aa013113c804539392c638d29c8c3cd067a4b1a8e2d1c517da0ec45f451c5878e0edc62041f5997230046638cef190631b462a8cd308ca1b1c4ae81f48eab1d548e2874aa71f4a2411a803aa71b1fc40e1538992ba4e224ccc87113323a3a9c5c85d10594e2618d918ea70f07fc1b653859246247c429c85323b1424e3d990930f694e0e4bf8910a703012c2c842a985520042941c46308ca311c1cc83cd079e30445f992830636258c5b88caea6ff23b4101845d06e54df60f282b30102417c9bdc7b90f661f9c2a85379913225029bbc243046a204a9bac42726e7068c0b144458d8a176c49587b910e232ca221c445088601aa9b8c7e704a54dbe492936d88a2113c035536b9246247c2288dd69ebf23a47af52ad92c24aa292fc97525590b16162925ea6d30eb410f8dfca6cf2c0c50d8f28a36f10748db52b199a61a9c663402180424ac2961c02125854b1e01092c68897008422552c180424b02956c02125594aa601092a8a5930084964521f8042487a696c0211a5900260108008a3b300848ec51ab804246aa6ebc0211bad21260108848a1bf008486f51bf804246fa506c021141944560109114a20f00848834dad804236b222dc02108b500460108010801f008400740138042004a836c02120d92afe0108abe9ac700846b140518042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53ec49e85df0026147403d92092a03200c3f888a2a9f7209441488e9083a1a82a7cc3071a2e01e2a76c69b0d3e23a420e882a939f0fe44e787732912103ca7681ab171e004c83787fd035653eaa68c60929a153b61fc89cf0ee6103c23187bb282e41bc2c38575100214643fe87f929da2be401c8a9315ca006c31f8afb0c9244fc48f947b085647644a48af1077a38fe71f90b6a9db184434d542d834601dc308869ca0df41bc28d49cf87f2103c4e74b939b5e40fa4e7d48b1a062e4ca55869b171e177c74a8069139d2e4e5c980130d42147c474906f80d20aba681c30720de273a1fcc40f1a061e04a4583f929da247c492844f08a21034223806b0a32145c4c3942d007600e4362893b095a0e7448394f8a9ff52f4a7eceed1b4d53ee009800f241153b617f82f9295a261c35080790822056428b94eca9f31dcc988898715ca01ec26c87e329e94bb61a292f4930f184497644d995be2bec56a8aaf130e2a621fcc4d907f126566758c9719ca307c65c8c0110e214b40208994a9ef190431c8677132d4b3e63392cf181153d6450810aa9e7194c3248c86a9d753ac6555119a23230f2a67c63b299e3a6a93fcc4724fe3042a78ccd1199a333c62594bd18294536229837287f3522c6818773081e0fe425384ab295a24943508177229a0582a77c40718d953b6170806aa9d732643238cbaa9d332ac6438ca71936328ca73c52d1c1d53966768c9919e232ec93a8ce6a9c7031405854e1867a410c1ce549399e633ac64b8cb919ca369c2968eed1d312c760008b1c87f3524c1fc4f89994a326c6228c8719462fc47c48ca6a9bf31d46388c7d16963202a6ec42d080d536e4798cf2a9b304c41c7813687f3103c1fc869b0c1e1844a5680770949535e04084a487f3340c3c08773081e128c34d88ed0c1e184401d803700720e7434f948502c2019c0bb81730a36448c1b98587100204c41fc54d5a7d218f2a69c33d06e143068608c34a9a31be4009800f20a5533e07d8549007953362ba94c989f21542a1ac0a7020150ae1f2836ea27716142db85fe9a07103ca1a942d123e24ec68189712855340ea1a8d03081e532489d8447124944eea16891f1276522c4c186e922755326a1a942d123e24ec207897528575324307942aa99721c47a054c98a3a161ca6386090c2240d2a63c6a102be53168299034a48b1fcc92254c3801e006aa60c659195d52fe01c800aa277004c007913b225152f61138d329a0750d420794ad28550eae1d58c55074a320a1d5c3ab1a05525663983b1188950d6a45840f286a5254255862d296152ee4a68cd0a9730cf46b554b799e233544ab8cf2a92b522ca5a8b93292952d637f94b38d3652ae307861100f52e4e009800f1726147aa1ac40f295a1a8403e94ab29621fc46b49434a9633e8ca57c8f711e63372a42c0a1290952b6307861100f152ae28e8521002e2e4aa54c57509f214727fbcce3183a32546298bff1fee32da7c4c0dd1f114c5e3188550a08b0c6c63d440f881e411498b875d0f025294008815d294f06ac34f54a586960c0ca51c2a703dd528624e849f00214c5e822834b081e006428f851d00d250b40d5801100ea0a9ca518809247a528498b54a3a47a508aa50c8e92855527e60b8cd719b231346d3948d9dda42c2a13cca5188a31cc6508ca71946303c430930ca08b006400a942711d21dcc28f8067208a1a6aa13c40f291a1e04a13549d925e24b4a1e88672885526e47a949991f632a2a4bc8fb18b9522618382ff104d509ea4494970356004403a82ff03de23b4a1386a0a92f1a7c0a9801100ea0bfc0f788ed0d355236207948d0aea161c00c851f2916019ca448069002a00440b083070d3e525c3508609164e1c3ca4c88090432017c25389711c315266492891f12ea25e440681ff16195066a0c8caaa92f00540b094958d3e524e49d891ea923267c9c4548f980e4e245f4548d8032147428d875d0f02019ca44d489291706ac0d1869ea9130054008807502c20bfc35088ed03dd521e25184a1002152160ba8160a90730d46168c31187a30e46149155290134066808c97197219346694da99976339c6d48c9886b317bc1ac5481986a30b461b8b4b185151fe60c8c6718fa426c61a547d826604d40bd80cca8eb23ec61d5471999a319c63e8c3522a62feaa35c8fb18714d269a48c149d37182431c440f881e020403f946b095618b474d546f994a26646514e9b881e3a6c03f808128d612bc25587810eba51bca3a85df104a51c428c947b9bd22492a3cc45328ef0f2c1b65471868e006428d937728e151d603f801528e750d434f547183de01a4159546f80fe103c040946b1bba12aaa36c8f3194951ae207807f002a388ca1ac161284f05dc4924e9b881e020403f80150032147c03381611c4612ac26cc92509b2247a711c6ff0d3d201e66c8cb119ae3a6c64747ed99b221c466b440fa86a006420788030fee1472207d4350696118c3dd87ed0eba1e043fd87e3162e201ca1686c50df21ba467d923d1bba249448f840f129207bc10d94251c4651a41de899919d50ef61de8902a84b33cc9f0c8f31955201e3fc86ff11124c1ca1347eda86a00643dd851f0a3a01a42db8b170fda201ca1588e9284a50b49f0923d04314f862ef8081124a1b141a5840f03de086c12684850666238c4a493e119f2) (ReplayFast.packedGroup 6 0x36d430794ed09fa13741fc85bd0a4220243079517042a3502a98c6e90bc1085655b8fef089e12b4aa8821511dd545e307954f1e594bb612a807a9b6b0fe42de84dd1b6a1dcc3c091229b6b385c1fc4215867e085226ec39307f216f435284631b6a183c27c94ed29621e0428a8d410d6e113c88a95511292004c97686072aa6545c4c184dd05c2107435186c52a61554eaa789390bc14bb66da83930c1e53b4a58878107f23504227955109fa377474f92ed0959554617f82f905c1495e24b834524ad553e24e86ff002555362f08012aa8b32d43688cceaa1b12b4a76c1ab1d9908561a58214a9370cfca764db587f20e4c3dd8e171c4a1dcc3c085750b0a1f9c40087f91b6a1adc70b95172a1a23b430886970d26526ca448b17104a01ec451549b913617846a0844f222a109c4c182ff05421224a4d550daa1a5224aa5882b083a1a8aa9ec1a71da95436aa384632a1a50a4a7fccf319d6307c6728cef29fe3152a8bc5bd0896002426d8982aa1b12144c18ef99a82113c88a4db587f2385c71287f910021f9c2c587810ee649f41c987bb171e3be46da5505854a20aa77cc49d09160ce4a9e8d41266e0a941704db58d6e36d220cc2a12411103620c840d05c136d624d849d09160ce424f84631b6a184434b81051df20fd4a3e8d412a26543422782e129cf0a845724ef991da33ec2de84492a3e109c03582a12a26545c5724db5893a122c19c8d41089e0b8420c88ee971f1bec77c44af867e23ba1c9c3f90b7a36d43b98781072652245c79123095d4f7661e8c39186a30a4a738c2c971f00647b18b8f0356004a257d3dd072636d43b994890f020fe42de84af1c4a209441587e70ff2228ca559505054601ac35c9544895f0fe49ee83931b6a1dcca4486b7095d552e41285df114555262f7805c895f1e043b985bd1c4a1fe4aa284af22c65462aa2d5452a31551e4a48dd52a7155169bf898323694f761c98db50ee61e041fc85bd2a7a3d8c89193dcaa87392c9c4553f92d6348aa9ec93d10494f761fc86b727b9549e1b68375068603229eec3f91ec60e4c6da877329121e041fc85bd1c4a49f42c588010ff24f74a938611104a224ca9f953d092a5506008949aaa7f128ca43949aaa4f5224a93950f2a7b118c1fa84a51eee067409a95132a1a5362a93c4a311de53ec1a383492937481c89453dda7ba23b4a8f8825105601ac49c82d105354f764779037068648228b1c8ef206e0d0c03b4ef99c4a49f42ba8e9a872736d43c0877307f216f42828ef9293613e428a952727ba0e4c35b81ab0e1e020425584a792e637521c9c7ff0fee06ac34986c50d4a118c37c86e7002635041c984a70c8619dc7ca848d22c654e6a9c953b19a2254c63c553b92a22554640553999aa33c44ae8c84a2c71eeca9b892f160a2c247d78f2f22c6321c64f8ca728d7432c5f85163a8d623ec6028c291862458c5f35537995654d647d8c3ca7bb549c6da949b00323be40d583f90f0216f49ee8d410d6e1c3c04084ab056e37546f484dd05c14f76a938db52936145477c81ab07f21b143c085bd0d4a118c37c86e7002644ec17f82f91a82129c170848d123647649ee9531296e54cc677895119a554ce4a7894b190154c6a14952f995233cc64b8cef19a624bca96c8771de554ae6ea9512aa5306ac37c807500260c1c3dc55279b6a526c00c80171df20fe4349877312761bfc47793f300120d3aa4dcef903560fe46da87810ee616f471291230fce20043fc949b1a821adca949518894f129c2578dd51bd21374a935529a3b200244c1937f09ba12bca93c2ff05c154961a0834320a5526e34986eb12761bfc477950f222a002421595250692526aa92d49b290e489c85e4ef987f23be47b1c0170c1e3d8aa90cca52a4232aaa91c37306da0f3c06455219b4e328aa8fc183030a0dcaa82c07f2a0954761e694d2a903520461c551b88a6504aa3cc307127d3be66da87810ee60fe42de84630f76389493e91230b1615d43f388010ff23be46a086b71d3651e46ea8de909ba136c170951906da0bfc1a082b6aa3350a4a6cd475195150a647a9428a95323cc62e547999f6260ca898009284a52745828b0b1c82267c1de8c6d183e33bc641909b18754dfe19e94788c93198c3248bf29df316f489186a50a0a3a6c6a086b719f652a4a87951326fe02cca8b8ca919d6307c6728c5519de187477c94bca6ff544c67d94d90c224dfca8bcd0b2a2b23cc5798ca5194e328c6078c451aaa52f2a87c9651ba9536676684a505fe0be4170842b23b2526ea4d9280a9531adc35e8d410b7a128c24884a103a252a447686112a26536406680c923b20f3c1b654d988c65364a875513aa2223cc6698cef12ba320aa88cca7193e2574639550faa1a4dfe6548ae526fe51d2a86c8f3194e327c6078bf118e64ef61e393bcaa1752143515509879e534aa54d4a929f623baa83c2a30ece20aa9eec30727b9541604084aeaa073d5435154fb868e0d2403d54a99d9a003c7b1c40f0d4536d61fc85bd2952385c74a8521002e183c2c3840f0d6e1a8c0d58f6329620e4c3878081095636d425743938c7a23bc1c98e45094e53e64b990d49ec7183c00c801712761bfc9f98921139f47647c2440f82f2068c0b043f987f2273c20787731ec644faa76c44906e5103e4e783f9081e522c4c394ed29f2)) (q (ReplayFast.packedGroup 6 0x303c4698c44a40f481c1b95581933e426aaafccd3192e33cc6808cb92b3e27946e18e00a92b54948a653f591da54929b3c8d32b2e28c2469c22711a548be1a18ae4a40f0d041a19206a16748bc53f506f867a3e5430895228e9b23cc607402ba96200ac48f892520de1f8c3a6898308ae54623a6d4b120de00ac3a6891f124a42cc4a4821512f21fa43f1842b0f02146c586936718da33ac6798cef183e320c430831b08d63d44585899f00c6132462a83a3067a0e6ca69839926ee55e29b3d4a927c223cc6528c73194e303c2358861216e427c7a8506f80561d34a58891f124a42cc4a482150f7641bca4a8cd319e633ac64b87730a0a1eec28d8ca900ce19649b38ddd2b4a182435091491ed23efa9b3cce510e2325c636842b0f76204c67785ef00ba32e430486a10d36452409c8f550d8a1be47b483f927ea3acc9b38c54a92b33cc4a4897928c65692837c02b0e9a52c448f8925292a42cc4a487bb20de1fec6ee93e111e631746438c0f193e31cc23583c50cca3464a90549580561d34a58891f124a42cc4a4821512ea25e4409889b0f02146c2db8b0d28c61554a98949511e63174abb94e8a92b0cf4a8e83cd2ab61844aaf827301e24e3aa31c6090dce1a6a3a6d4b1124a42cc3b982152b661f8c3f4874d183e33bca31845729b1518e492842b123e2524641831b18da518c4158c55051e2df23a6d5b329621fa43f1802b123e24948598773042a1eec3a6906f9306115ca14474d924a10ac48f894912f21d32811c46b216d1d36811851b20de518cac0882500ce16dc00a86ed10ba1d3432193e12b6e23cca4a8902ab6f2bac57b8daf133e3c9c6048c6b18b230fc23890b6ab6752c4015892521661dccad987fb24e956d68b290ff125556ce48f892521661dcc8198812ab633d446134db5999a318c6da8c78ab5f0cf485a9338ab5b569467955ab98b611ac63855a7925e569c26e55a980e63b541cf55a790e2568aaccc63b0bb6154a823d0472b3231a2a8bcc6d2a2e53fa4e8c9d118dd569663695a5292528063048a00ab4b11ac64155a398ce11ac63e559d83525672ad0c47118b1567ea208cf2ab3b068434f558d8dda563434f55999d6631aaac6c1990ea155960b98f9c86470c8c170518d876a4632a31d02320de560441583471d7a55940d4869ea6fb1b4462f50ffa1fe3202941c33d079a0db293ac51b20de2094415957300ce0054aba807f11453da60bb8f9c805752c43b98215124a3a740158f6926fa1a840bb8f9d11dd48b66708c93215e518c2b34f69a962247c3b9959900561a6a685cccd0f5a3232151cc2918623da461a402ba962247c4a490391d3a2494a878773042a1eec47686090c2233ec151802b24de1a7c36286ff126e53345c590b30a36204c586955f1a1633ac64b8ce5197249d46774d0b9a162bac39288f32b1547166598ec917f544ce65a8ec917f942ce28c91d92a31390e47a8c30805710aca58950f0f021dcc10a802b2b021f9c400851923b2209430888ed2b0e2f7c0088f45114a1304895801b27fe5632151d4b12072182467d861111da2494215891f12923a74a8787810ee6085428287bb00fa1c049be807724e25034151851b10262c34415869f051e079409c95651c8631b464b8cd319ca32e46778c8318aa17bc29684650ace100c6e48a649c87342c5768af315d62bdc50d8a810e4a267c859913307ca0a0c479803f190e390c6535133a38a48b462f8cb718ea2fcc9419132a45b48b464a8bff18a6514c709522da30623cc6438ca3245a2fc2859cc6318f2312c232840285471dcc28c82a310550b0e46182c31175195e5f88c0f216631ca324c649197232a43258c008c93192464d865717e10a8e151869f02a601aa739cd01192e334c6728cb91ce633ba9bec70100fa01fc3c087730d3623b43048611128e01dc44f87e70f4e146c0f7806926f9566e0078157053e01aaaccc9371049460e6218c4b188e17bc8c155979aaa452aacac3f5025d564e4fb8ac2ab23317c6238c7508ca49faac7cc431c02313a8c1cc432306313aac6d07f2565562e6518c9b193e3c4c6435589999e34cc666558791da417ca564f1f9946311478f8c0eab0b03148a65583a1062f2aac0d06f2ae60042abfd497184955f6640846518a555deabb8c44a08b411460b555f879a557aabdd4af19512e2e0858b27171555e604f8038aaef1194639557582c20aa42ef869eaae72094180882aaae3319468f8c4caadf55b44338c53207e31aaab6cc67207e313aaacc07d11450a7e44a829f104d50d60ad8076a7f30d249fc474d8d3e1d340cc816087b3556411c839907420f64a1a556b98b211c461f50d7a1ae1012ab4c63d013e414aab3c7670552209aab2c1a102b60e840f28076a7ff0e841cc93ff0071558e31e88ef01f61d9c01c555b8d36556c3505561a90a0dca949c8ed07420e641e79292aabf0e6c1cc8039047e3b52aaec47b1889556e0d29484aab3003c8d580730741554e6698c010cba32a2a8bc47b18a953b6632846b18f536d64388f5089bb31a42358c7e87f3003c0b0439388ca31ea10ac3f9072613746da860f09fa53b410a8781156e545c6a095531fde12b2aabd555125a3bb4aab5555aaaa219c4308ce0aaaf24b45838f6f1186338c64a87ad196d5556671887119d1554e2279550aa9f1b1435142158726) (ReplayFast.packedGroup 6 0x3f161a58fc4a897105c41554458696575a119c2330611508eaaa892aa417482c20c9422a41700ac02e877300b6482a9a6cc5108e231fa959c15d0851482e0158419130e482a7eaceb310c23f52738c5db0bbe1ee2222c34b0f51017601584190c2201742228b172699111602e851f0832111428e88091006162c2c380672a4a184430488ed005608543dd8e711fde247c4a4890712e25114ace92b2a88b03340e8813702024ace1cd9183a896509c47b949e9cf351846734e719cf2111202ec4452a4a184430488ed11d200ac10a85050f761fdc3ff87fd00ba2c5c412930f15f200ec557803927362bec00d8a9310ba2e3c32383a10a5a2b9c95985ef044e39c202ec8e9088a1e0489185b700ce1824a9287fd0aaa1ffc3fb861111da00ac20c82150a0a1eec7f7891f1292257c482890712e2428ca6591831926338465a8ced199e42bcaaa805ca307520c85180cd009a460c0ae959d0d3e51f41cd86c5096e516ca308eb3245a2c128c1d0a303a2506c080839b096e5554a30922d160a369c49592350d8a5114a51821b1a662b04508918308e223ec639546199c65064a3044b799ce308464c8cbb18ae321425b8c02a99718248518611155e4e6c57d801b15aa2b9c42f9548a29f324c674914f199d51a61368308888b10642229422a69b4fec55147a980f201ec03b94f4888b1ea42225235a69a314a222c02b088a161c3048681283e1e0420c9234a83331f42388c4ea46b18242aa95cf0c2223a492f903928d1111622287a98c22482401589250fce146c2db87e30f02184447688e9042a2c5c91a943b2b9e5064374869f082e07bc3d487a72a6148d647688e9246a10a40f786990f4e251a222d5d90a3616dc30485550f021844474802b0832111492f90392b9e51a6409930f113654c490591ab91da23a4ae944458c2248243048cfb00562494223891f1292106430895d90a36019c06685b70f0223b447482150a0a1eec58b95db1d3a1fec465804d2ba21b1434c91ed08520a9c0f295dd02620344ace91ab088a2bac1de9469192e32e467994cb19d511163628daf0e4a189465a84451975577667d95dcabbf563c62355d1809a182467d8611019a155447688e90d3e17840ae95d103a2041409895dda85226564ca8cf2abb700ac3048925083223b447482150a0a1eeca1d9235085207bc34c821b128e2174a148e72abb300ac9b7c51926dd3e366748c7f1f1a306aaebc2ad0851527e6268c7b08e2527aaeac33f0ec607fc11b94a2883300ac19f82152baa16f470b8e2508921e043fe84211c660dcc0af84191139575691e802aaba7004411994a2aba3004411f94a2a00b328c6078c73194a401462255cf82ba5736376869ea46b105c153869f1c4648d2a66c52d22e9506630487810ee65334a0c54a3a9460042a0ccb8b2b0e53d291ac7010021136626c8ae4a373315464184712925110619f8441237248d2987cb1700f6404e4128f15aae6228a015c02b0c5a385c48f892512e63c54586851e9e2b18b470b802b124a117c809845d0856247c4b9897112de241c4a49515042a1eec28e88090fe24c3c78a88ef2ab65064a044f158fe22024ae387bb11d23c54ae5d42711ee56bea76949ea73b305463c907f18954c3e8098df1237603447aa821b261e1a7c35095af0d8a40f49ce94552b925554a3791a1160a289477587992b12444c65955c9a7b6337a81dc08120755716433930caaeb09141cc5501aaf2002a78ac7f1100655cc78a8825055e20ac308950100fe55d293acc4d08f6527a316c02b0ffa1ffc3f287f70f021dcca8a82150a0a1eec8918e2500ce01a43169275123e2494809894912e210ac2308fbf21465714ae395c918b6318c63392cf22aa317aae4d5551e4e2c14585899f245a338c60c8c7d00c6313a916cfaf1dd653c49168e991d1e5724a298cb6ab933bac7d7918324fa089c2968c10ab8f31bc6738cf11842321483f8c56ab8b37c48dd80d11eaa086c34f86c529ca55544958b05144a3bac31287991965570e6028ef5184557066028c2711a6308aadfcc7f18a2338483f8c1a9e2b55cc2638f14ab7b1dcc47755bb8cfa017aa92c7e50fe21472a8ac02b12be247c49085bd1c2e350416d87732245530647c8c34a92b0cf41e894d311de50660f18b849fef32546688cb7187219347fb527d992652f4606520f98fa1194627520798ca479647b8c5ca147428c64494c1193546361b9836d07d20322809c8ed0d4245247ce4b8f92d2483a015c7bb29621dcc3c0802b24fa1adc71285750fce20043fc8b8f2a8e404c654947519de33cc6728867183e31b435b85bd0012260c9bf8c55044e479468f5013aa321adc35e8d410b7a002422e898326fe46343049525292a0db41d183e10192027c31f86f90dfa003cab992070d8a50648238b051dd623cc80994f0a40f5454481518da6fe33eca5488f31956328c6538c0f231a31125c7d4b1005638943fc88010fce156c35b86bd1a821e043b985050f76543c5c78cfb2a26481c5cf8bdd18da33946778c1f19a632a46418cb92b6e3154a3a95b988ba41baadbc31b044e0eb423288d3146228cc5178de31aaa27b452682631cd6463c01784010f32565e4d1886b1369481ea8786bd1a821a9468794a92b6650a422e906f240e02ccacb55b3a64a1d32acbcaed15d6376c694861d1946))) (q (q (ReplayFast.packedGroup 6 0x18f474a8ed52026528c9048fbf2bae0cf47d095cb28dd528e6b28d40a8ab04cc37e86f90df61b9c094848300ba1a5434986c50b7a1a9410a87bb0a42146c3b987e50ffe004c809804d1a821af49048d6523da51547ca8f112a6e508c5848f2f241651ac47d8c311852432c5f3546b993e51ac64354559f425154a37cce7184233b46428c5718de52f46ab88d2a8ab3e84a308b05161228bc7758f2f064653c47798c0f19463114113946e9f4330746718c53044e5152221c443084904ce241812900ba1b1435282150a0a04cc5c78d412412257c00489211282113c168885d2a2a34c490a82a32bad265647b8cda85471eec3ff87fd21462654151958b11f63dc69438c348547428c2c58a91144a2a046aa8aa90546537c68588fb23c2321a4caccb7193632bc6448c1118ea3bcc2f7831b1ee22aaa314c7ad0a5a18a22c5cce328a63cfa1b1c98d027504ce241812900ba1a5434986c50b7a08543dd8d410d7a1adc4ca903b003213f409985210ab6161c2c588090fe2552c7d082b7241247b419c95d70012476448388ef05c20d8c19e8137286639e4a5195cb19e22f845d18cbb190a308463795b718ad575e7638c2b29d723dc619520992e636b27d0c7bb239e386c1a28fef230504ce02e86b71a82265427e80192076120c09486c50b7a1eec3c087e50ffe1ff4aa584192aaa04cc15b892b160a2894253833905c24764a4188fb2b1504ce02e848302521f9436287fd0f761adc6a0899509fa40ecaa5841921461ffc02680170d7a1a5410a8505089e473c70d83451fde44540668fe3120a241c0998e79245a2c14a11499580ba1a5410a802b2be6473c1a69034890704a402e85bd064b1fdc40185208647316c6068c911886234c638412980ba1adc4ca86fb02522524aeb41298906265437d821500ba350490495ed064a1adc35e86c50b7a1a94a5884fd09f2005c3c0851502523e84a8c800923b20c8c4c14fa186020bf43dc41298f02204c094942919a632a46778c9719e63bcc43b9422825304a44c1800882530c846f482e105fa504c1ef8fa1019204a42724e4391e6329a4cac32500ba1adc35e8d41241216f410a8995129253ac0048e43242a575e6d695e0a42b1bfc38093790025390e4a4880d1c86334c677895d19060cac90a4e43929252eca5b86ff0e02004c1908e43242b37a4275921509cd52ee4a594baa9d7252402e86b72a55390e721895b29cb255c6404995a9620c9402e86b71a82120c90484fd09f21b1435282150a0a1e0428a89950dfe1c04009835911324de43dc891b226b0bf4aeb435999f60d646698ca9197233946779205192d0d664798ca7194a321c64f8c9b06b2328a4cac05d0d6e0c944ca898314170024a8c499589060c9402e86b7207657ac10a85bd2412006427c8515132a0adc3c08d410d2637a4170832b102654647cc9406932b1adc6a08695089e473c7198d65222a0d14af58983280e204ca4188fb15fd0c9602e86b7064a26546ee95e0932b52c42418325042a017434a8d4124122654af68d6505c60ae435b86c50d4a1eec28a87e31bba44d45ac8b9f17ba334c6548cf319ca325c64195a70cb229ac5848f2f17564a2c505872aa27706d468d51358fc637743fd92090a2a120c10a805d0d2a35044ca95ed1aca1adc36287bb226a569c58288f31c82303c6438c9f18e619949925135864a4f826b2c44f1ac92656192805d0d6e1af46a0848324121a542de8215132a2524af08de9065e13aca729134864b017435b8d4124121bfc38089612276004c4458324932b2654a584d0f867a548a4caccfb002e1b1428287bb0a2a1fec3f18ddd0d0247b44ca94eb15d656b4ad98d0e932b013422791cf1c660d1406683f5285204dc4ca4483a41213f400c805d0d8a1a9410a8d171a62120cab9885d2bd257b40098701033e57d415782d1059a57dca588d1199f61eec28a829b2a8e260c27283a3284a24ac5828b091c823cbc4818d110e4e33bc2f78c96abef40cc49055f5854a3502904c05d0d2a1a4c10a802b1c2e3504ade95f3069a4822af9c34b054210a202ec05d002e183c27e95eeabe30584a42926f00ca47a2af7c9250d424524477841524dd48862759221128157b637c86fd002557ae2ef88a0abd31ba43768012a9bf537c63f55d18886574403555e7991e32843308bf8aac349bcab055e582f64182af1cc870cca327aa75cdaf0e4a569c64c8cbb19ce53ac7004e75988a39d45f8439387263192ad3d5a7125554ce677895319054f3ea9993ceabc357846798c8312aa334aaf0d5e1129e253463c55e199aa256c64255dd995232e4aedc52d0c8e3cfaaecc8f71951575e17b82e0aba711242105461925e51847599234aba30a74191559d98aa11c4641554998f60d5c62655318cbe3232a34c29d28d20b82a92c3b1076a302aa72c5d70bbe238aa30cc7f06ae314298dd1a31971131e3079149098e55cc009520b987223ec653405da636017220cd4eb29c9017602e869b124a5184905805d0056106410a89870d4210547f7891f12be2414483896f12e223bcade94c5287e07a41cc95249ee73dcc49555258f7614744049182900f32c46478cdf100e455466554cb99c233b46498cb5199e5554a63d1550f593b964b38ee4a947333c66a93491331518602e869b241601740158b17123e257c4828971298d) (ReplayFast.packedGroup 6 0x33ac6418c1f19ca30ec1e0930b18aa120c362899904364ffc2318499092e524c37c800e8907057c6a784831a82524c23191ce877b468c3ba88eb24be3774af087f90f760ef491e844d06da2bec1d1890315d636bc26c86c50d2a4b7c70d43bda3461dd43ae875b11d6497c6ee95e10ff21fec01587bb09b20ef4505891f124a235c710c451089e548a505cd410d2a113c8e7900b2aa2003c91443bd80f61be44c3815f1a0235048e783bd08c6388226cc75d0eb623a49768f0511d2403450584d8a347468c679802b0f1649b4a3351a380561e2c936925f1bba57843fc87fb0f764b146728ceb183e325c6418c3b10e20f049858c552622510465c91a312554c2e113930b2161548e2e1806a9c432bac6d78e212886369caa2540f869610a4184815d00214b16015878b24da50a25d7c34d175d49b691e820f1a81092e10882db05aa2db42108441068a057412551758c1e45d28c1c255261d45d628188250bba404a125c24b0612004a29ec53d00f51d3e231848529fd16363a8858d0e9d11065b68441042144d61f0940ea253003c8945005868a4b127f8d4891fe139ce23184249677004c76a8b3a89074c443ad875d090634ee9ec8a0a863f26d4510831e95f7578c32d953089b31d6c3ae84d915f61b445734d11aa3e548a505c2150c812806719842705fe0ac22c2d35711de1e2c307820715c9120e12a803c88830b6c21242158eb61d7401c405d99ca3a64675402b80ba16f4151858b005504a6a1c8cde805752c40158129042a0a8c4a1896500ba246c6a0940d128e225c00e91090f021f9c3f48e250672006493683598c1e004c166c15d0d4500aea58805d0d6e0a8c1ac802b09f21af430781290d463d5400b8161140233ec0cc807d00fe00646a085bd0d4a08543dd87e32a8e54647cc800923b2260ca03885d114234c416684e51a220e8cacf8903284a52a45758daf11e6347c6224359a96201746a0844f0d6e1af415185bd0f021f8c3f391150a36260c00b84412a310c9664c8cd524c633c2151c129042a0d6469d8359241204a402e85bd0546148428f860f10120c9435186b70d7a005c74a82150f76120c2c28f5502c201fc80995d71be218b447b9005195518b6ad78cde8b0b01742de82a30a42147c3078359064a1adc24192091012350474a87bb2a0a2adc477833f23050d66a5882a3825208541ac8d3b00ba1adc2c2862d0a2a04a430784f906b21af43518f550c8216f419292090ffe005c0b0807d0672006403f8d410f021dcc35285050906404c15b82e123b2520ca9b9555054623ec64f86d11935236689a824886b31614316851509f2183c27880170ee604a402e86a5042a14143dd86bd0d6e1a8c09c816100fe01f41ac931d2a1e33ec46c8943128e252442e889f288e34c414795191f2a282c5ac8bdd19ca32a464b8cb918aa334c739852d0bde48148ba86cf1ab5282ea5488f31946326c64395770f5a564c20548d992c2282a1acc5850c5a005c02e86bd0c1e04a4351816100fa01fc35b8d410a2a00643c087730b7a1a9428295b72bc256f446c901313060d6400494292b3d236602e86b70b0a18b428a95bd0b7a1dcc3c080191a82005c35e860f02521a8c0b0807f00fa56dc46c88411a620b4449048d9abc21e043b987bb056e23647ca94292b5923662de8f85139e236400455cba3b2548aadec05d0b0a18b435e860f02521a8c7aa84f90c8156de6ee8de91026404c195926cab2b41244e8554d98d231bc6338c59140a30faaa0c04d2b29161e6088cb31dea311a2c2c129042a161469d877300ba3504a82821500ba35042c38ff791da1a5c8e745878b0a3fdc28a858702520854351815f2b7a0d2c4a3807b245b01e444f4ff780ba1dcc2de851b0c1e23bc19f95189e67327c2f78c868b0b161c3c08773025201742de86a50a0a1eec2c287ff0ffa448c02680170c1e13e455b86a302f20574035950529461adc904844f0906074488a8905120e53dc97090a3290639e47fb8f33096e48b447d8c9ea45b48b43688b0528c13cce73c8cbb195e322463a8bf3245a17bc0de8f329fef50f47fb54a388920cfc8c645858b0e1e043b9812900ba16f410a8d410d7a1adc227911513065744aa085750b0a541444d85e10a2a4034a5155418a36181ca82860f09f2226c35185e102ba004aa8ac8ed0d45528eaa0815d2be601da2c3c781025201742de87f90a36183c27c86a302f20574035844f222a235c465858711b14f9660782271889155644d85550bc20c5400888a5237a4f0caaa94c7155d2e3ea4d833f059e574a349cc930cca333a2c3c29d2a9904ce01e80390c7d04a602e85bd0252162c2c386fb0265162e3f287f10a4104ce02e85bd02520c940998949042a161c5c7858b24120024a88945528622574314c8fb184d162e2c386ff0e02085402e8133129204a44a08bdf10ba2e3c2de83250d2a1a4c36287bb0ee61e043fe91232146005c00c8013112a350435e9209001224846b291ed2a2203344e7858b1f424f9406894a312ba31d4638862918f9528e6578c8d0c5233329f2c39f12164f94a2a895d18ea31c45f68bc718f9515647d8c309f43333c4ae8c7e8b17162c65b4587825204cc02e85bd064a1adc241d2092a7104ce094805d0d2a1a4c36285bd042a1eec24181330df61be437e94550b0e15d43fe88090fe2)) (q (ReplayFast.packedGroup 6 0x8bc18e83ff88ae0dc61078d41227d0c76422875922b508be4228a0b285204ee16d88450eb24b7a02ec371063a017453a94d880bb0dc4675824b18da10ec6778ce5063a0ddcaaa87bb190611ac7a88b0516062c1c5858eeb14363dbc4cf805d1d1e086c09d8c3b067a08bc400820d2926547430492c51ac237943ad9578845f320c67782a30f76307c18d88bd118620bc2f18a0b23b21aec2e1413b97ba2e7c5ac87bb29ba10b484d8405183e0bac0ec8293100208bc64b83ff0bd614ac09d4371863a092c1519429067a29d451083cd041a0dc4941845f23b2375c35d878b11d2556a53ac33d0796115c1b6877f1447083c6a0892494430c74a14833d0f7628845828b0b1c82267c511877110ae1dfc7df92c707460f3c3248902944710ec1258a0b085623cc6078ca718ba408c6394a21863a50a419e824b2b4e1b145108dd70efe1af422f837302ea1a7a510c43b102650a41518a0b23b21aec48f8e471305235e6748ccf215e22ea221d5b118490c7621d955504960a8c3dd844319ca33bc636951719d6315423d82511002347c64b9493160a2c0c5838a2f1dd6286c7b7805d0f323f2c2f585270a560c7446b882f1bae3a9c35e85ef13c7518c66948d7841a2e7c5ac86890f164d5c04b898d14ea168218ec22d18da2f745cf8b591876235c6418dd512f2334c2f788c305860c745108a23136a261469b8145086a53ba46bd4dd1f26064404d8d52888710ecaaa824b05461eeca1488d7100208344f1882f1bae215c35e845f222a110ca8d897907be05d496388ed0d3a1b148238e43160e3dbc47985639e6622ea221d55508862c1477588f31946329c62e8c87188a31ccabb87971d4e0ec42b18b1293c708343c588eb1ce60f7c4f14e73841a1e2c3ae875b2aaa110c5828b03145e3bac50d8a0b085623cc65187970f3223cc62e8c87188a31cc5e08b3915f23ca4293852b07624d1c04b81911aa5282e49291150d6e260a46bc43b2aaa092c3dd88f318ba31146078ca311ae3bb477a48d7aaaa347c96e8c448e3731ac68f8c5288873c9caa6424b8876092c42287711bae215c3bf81590d7a114488a8443067e112c70d91cd09b652944c195cd11ad110e1258dd708a2445435e81590876211442c882f0f76110c400871b068a2c04213842313060bfc24c925711af0044374869e8e374454aaa942919de325c675871b1686334c2f788bb15b22b5c5638daf103a24b41478e728e37260c8dc86090e35110e1258dd708a2056421d88452aaa215c41787bb285233946758443068a109c211828f08c620746d386b995962c1a221cce519d6307c6778c5529fe52f423184d91576110c563902088770a8c427824b2a3210ec349c759261d10eea8c926b109e092c6ee87f90ff61eec21d88f319461a4c35c88d710e2329246bc7bb0ff61fe46ee8a0b24d6213c151950112060e8ca1d820f1a82247c49288d7235a4762695d5a71ea236d43688c749417302462c8a0b26491a4ea628ef910e2306c6288c7f0d2654944698d2b12053be67938b051dd64f943cc443baa3249ac427824b1bba1fe43fd82a30f762d645cf8bdd19ca31b460f8c97190633ac66995a508d621c46d38b0516122c2c5038a2f1dd63cbc4cf88d300ba3a3c8c38c550a4e086c19e86b91df210ec760858507461b14600809700822efc0de898d058a10c42d789ac8d731ae4680550195e62bac6aa8daf1ea2569c63c86c50da210ec63a54c5a59e3bb4aa6526b909e1adc935546781ae2f42814cef5183d1ae63218609258a1ae481494110eb61d7407d94c4a37f08343ac91bf0f1550ee19e878b06e21d6c3ae950088771824962843b1a754ffe0638374a63745d441551378c8215f62be863aa0531b9c35cc6430c1244dc31d90290d361a8c35c8f54a61f1e2c10792df840e0aba962c6091f2948d69cd8f591531468e05a8bcca2eb079459749af844a26ba83bccb90c8e32a277cc33d0c123e543ad875d0eea5404a044a0b95d636bc5798d5518b6319c63488711d321eb4495852318be1b143048d3b1f290a8e3be82a2919724bc495923510ce50623a7d55512591366ace8cf2897b52b435044838dfe41da125c02b04961d643c5926d0782120c8ba84bd1a82261c98744bd8eb25412241c7590ff6232c5b6882687833be448f43bd889e3502125d425077a1eecaaa824b11d223ac3ad875d090633946778ceb26ae057c1e08801192e12f4aa3943b0d4a35048e784632a9e54ba25ec6b7123e353c4a486c50dce4c6c75943c182be33ac67284bd0d6e48f41e044bdaa8e50ec6a0844f239e44543a78982878330ec60f86b7123e353c4a489790d8a1ba43768c8307822664007930b0436315424b93fe8907092c3ba875d0eb623ac1de8483287635042279115130650a409584bd02be136c8e744838d6e48f4a14424b877a555401587bb0f164b14672824b100208041058c971a82247ca1d892508a201ac2418ae51a9e1b1437395dc84974b14015878b24da0ef444d881316da1364a1d8d4105b6081488a8baf1306092c57244d98d6e2494228844f1c8e01aa244c499092e0042241c60f0d361cf48d6424b96da084416d8baf0c1e14f41258489090e004a1ded42523461dd43ae875b11d623a492f8ddd2bc21fe43fd87bb077a4d5c0af848316ae386cabc80c308c61a1ca0894928907) (q (ReplayFast.packedGroup 6 0x543c641824b18da33ac15187bb11d223b4308860f15ca32a4b1d9473128e5844b1882b311f630ec103858503de215c1c692c6ac23339462a95f91aae52f2a39d4b1054623a4307827f0c222b94b1d8d41195223b400e824b2c3651ccab09474a8e7586c151963b1a82227c82f877f28e5092ea5882a30eb221143c5813b22b61d64422878b2c22092aa83cd41109a541ab1ecd8b149158be2318946958b2b1456b458d89261254894427f803a1634a5882a304fe23a4b17961b245a58ec6a094292ac2081cac3889eac772164102878aac5f09fc47688e900ba52c4a8782a3127e251ca14950b2c7258bc308860f11da23a4492878b040e0d94a1694ad0072002c252563991d224fca8588ed041a1e2cb17c9192a061a7aa85cd41122e083c3c5427f8d3600742c694b1054609fcb0d8d4110b250a4107845d0f1623aca858372ac5b18a4639427f84fe1a6aa81c9251bae1dfca81562399c6584e6408c5311a63072a8ecce118fe31444698c1aaa0705d41b94f57999e06f45fe4d3b841a547213fc01d00ba52c4a8782a31a82216413f82b728521174107878b11d61d6c3ae960f128e0dcc1fb9623018601da15bcd4110b21af4a87962d2c6224fcaee8339123658ac15b94fb1ead09fe6a088590546082c3c5893f128e246caa882b704fe583ca14426f8d36017435e826f2a06204a137c93f1236245c6a08fc12a1e0a8c400820b0f1658bcaa888eb0eba584c69d82b7299e09fc1378635073958d64b186b72432586cb1a86111d4658de937869eac6b1adc34d522d8c22183ca55922cac6732cc42f8cb6ac5f350449f8fc12c5e245cb1154d780fe535ab18c4a1128d58beae68fc0ac5b128c4a3562b80fe005c0b086a28b1b00742c6880d108a1d64151878b0276456a2c6d4b1054621143ac878b041a50a20b9c6b70b1a4864449889502e61a7ab14d2bd1889441e4b29106ac4f23a45ba8d40ac4b1304232929aac47554425256219a82246c1049282ac3f0f3c08055618c2223b4a55869f040e5582b0ec5dd0a0601eab0dc07f00fa227ab0cc9a1105550d635195072869585e4498824ac2b177498e56139e0a4c729c0c6852701584610590e8ac1f23ac3ba836cac031d64b00559baace566c03c42b7a1d21e2c15b82e0ac1358244a1560b8a66356ab04c6092b9a35ec98e4273ab5203c419e8272ab6306740d38134aa7b0f7c0ff8374aa07540c89b43c180ce1704758401da96201741e0960929621fe402e801d0dfe1bac74b888b109e258474e8e9f1a821aec16b95b0803b582463694b10ff2325c3fd8c1f19ca01744b0950f2a7a357c6418cb9003a14b4b0555f9abf23392b06c52d26cd0076b06801d094644a2b06c4a10039582e9b38c548783213c1e052ed8eb61d7497643c192c20f02b04d4b100ba213c74e8e9f1a821174a1443f99d9a57720b9c19902e60fe2b03c19d094958169f2837f18890ade3ae82b6ac071d64a449601904e26843c555ff92c24ab46a0885525554d7617f935cabfb258443f893eabf706344fa55f991a63152afbc4a30942120c894408797a6021c5de55d38022004c54b553d8df654f4ae955bdabea323aad6cc7b199632c462695bd17f1231e35b88c6aa7b1824ad6913709060074445953cabeb335c7008cb0abd3319c62f8e0118b5578e6518c9b0f5a321aaeec3f90d45231e49f88c71d39574e30486fb2b5a120c00e888b2b9a2ceaae8c4a11281573637d8eccab7b06f46d555b79b0201e2ad8c5ff11c509564748254ab5f34a41c255ad8df624faad2d2c72b3b0dcc06383f69df3183c77c5593893e5284009800f15f134fe6e883f694a7294c6d346699a4a1af469f89228cc719a43318c9eab03180c2ec8824aa9b0a945d7447388e64192aa3c609271d0a0e1ef84570d763504104832b05064dfc1b68341049e0c0c17e84e7122e0b82aa2c3df08ae350435e95278412549a9bec9791d4536d69be8db4a85750ac4925533867e113491e942ba856031c692553188c64b4aa97c609067a430c76090b50df21bf403a51b5a36a46caa92c5e311854e3e3078611271d548e15681ee8d6b05ec0be836e8bef1ad42fb874aaa2f084c0f181df1055234649188d11249540617f84229d631a6c758869ea9ff0a7421051bd802646f2141c3df04120a0aa62cee1294b0d3447754219a821a5422782a52a0a23ac213408d811a02243985327868e4c9a9f3cc2522ca309a043c08d010e2f14296856ca65b08e403952df80321d9415752dd8eca2dd2866c33f219a01aa8dcc0bd022521e643c85350f2d46b624c84972251462e044808b099d44ae007912aa1db17243cb4e739ce64024a105023a3b22492810c2d7066539ce211842102b239ca794c6c518f231045f686d1231631d277cc7650a0539ce152806a8afb03ec2be93d894eb350434d4a219a6e10f48768d1a94170b3c996405d80ba52c221dc0d1022d0ffe07d853f00790dc69f38bf10cd6321a18ecce31d1e33a2125c201055d017602e9424827704ec1b8422f8b86476202ec05d12923754af0926b279e54ca02ec2a30876092c02e8759108a1e2c1178ce519de219c18e88450eb2307c50583ff22b5282e6368cef108a320c5058f5108d604ec5859581187508be151805d108a1d643c5824b045e0c76100820b055d08be151805d108a1d643c5843b0496) (ReplayFast.packedGroup 6 0x201a137c26f2ca950bea1796559946482647b8cd6878325c435b8ea3123e47642dd958d0781201e40395392ca90a0e1f3920912e6382caa282831a8226fc0969342ac9b59348da9197129225c48519655191e337ca1c8f4f196159569ed88672b8a317c62d94c718c5571643395c51e4d5936b259430aa4f00741f393071eaa1aec35e8d410cee4764a9355cb92e246d2a17c01d04de0f9c404964b0f765954a1785f72c9a53944b886b721824e3e9c7869aa9cb58fc403953927b65394ae5965aac9b17dc137942f003a595440491b5129225c4851964d191e337ca768ccb145232c2b26c01d236a25c440487bb27b65934b2dcc5f18ba316c63196578da23822b26d1b512e22524b2a886729ca572e7a895c5960a3baca77c8f72bc5170e2e19022a9cb219c6388c75298e31e22fbc01d2c9617dc66d542f867a00743048f551f7e24148da869b1dc21aec35e8d410412572a2fbc01d2c9650ba18ed48b1d6109be00e964b101e0c74a188f290bee54e413795c48bef25c433c8ea30bee4762794d64b241225cc1f18dc708ae382c6a0939901470b749a180a306d90c76b26801d2c96203cb2a8a8f1e5254e4117831c9e530074b2594ee951f25c4a72422fac9658fcb2a880f0f76596cb2b8107151e5724b259399101e19fc19e83d10f763d445828b07144a3bac7b787970f32148c10d8d9b01a208bc6078c1522263042117c7bb06363adc461882f0bc600ac2c8811d06de246c1174d2b994a32d48898cce951f0ddc6428c7518e631e463f8f291a561914b178b0501a22a3ab2bd6572cb7317c6378c651812318c6348c590da20c6c4188fd4acaf5964b2b965b19be53b46658bf928be3d42b2dd3db08d6596c66790279062409ab2dc46b1ea22c1c5858f6f133e3adc9c4883117f9596663d91bb91ee31ca18ec01d2caa0cf4b26964b101e1eec6358cf1194e320467495551ea22c145128eeb063a3a6410d85231b364a148dd81a72cb218243398638acb3034465b810122264e644b88cd0acab0cf41e8920912e6382c2e092c705ba3502b26c01d2c9653bc8da91971292241c4b8943126365716b268c6f18ca302461f95c518b15936b2987bb2c9a5954b2bcc0f11ee305ab2ad65111ee32acae28c44aca7332c66a8c151896571463c565199be50e462682272c9f0eb4778564d990a31d46208c0b21fe4124368822724454c6e8cb91b5067a204447486110c1e4c6c8d8884b1a4a2464963836f03ba031c944564b92de22cc6a0938490a7214c49156498ffe0f44b1c8f948147028c06452fb88c64bea93fc5871aae49fa5b2cb65251d591e76a800f28f9573630495cd0039591669e861caab30c0c127416199b6219c66f40ad8d462dd4056816100fe55621fcceeb07f2161a385c75d0e15577603b807b00f25772b21c943127e535c6dc5641aae2337ab1fd55510be33b2b1cc7750ee250eaa61c011298552366228f331d4d1c6e6748c1d18a6523438d437986f21e5ab17cd9b1be2086c23194fd1a6551668518cb7287a5162b06c3410fad582677587ad193557f68518c6b196e32546298cd108f628a2ae9c0391b3557367aa8905128609fc49f95cd1cc60c1c59d555daaf22e12a95c50f193153be137880ea9cb19e470c548989462f7c76a8d9aa6370cf498d8d9b2376069ca4484aaa8e7003cae9530592d6363291bcac3076644f606e9236a18319f484446558c8e19545f84f9d83ba00ea514c52d14513d5630488c7849618ea408c3d1206e0cf4a4a88ef00161d94abc480daaba3172405d0c118791fb63f68cde8b0b32944388caa87f328bc77587ad064505ce6398c87188a5834607401d80ba00744a483f92bfa161435b8173101617fe422891e8b0b57f42c28cef19a625748838c828b0b57f47ce91071ea90fe600e894900ba16141fc96352a5620321fcc3f90ff252c21fcc05d003a2524463858510220a8c88a884f1aa23a746af86bd1a8217fc16b82db11c61e2c44588e907f2185a2c2c585100252c27cec95912b633427aad4e518f1161600e894900ba1614b1a952b101509fe49f827f1285354642b86bb123d16163fd94b0856f357c894427fac2a36e2137c609226e092e34d93050d45007613f824b19d652c4151801d19de01743dd96352a1e334c64182b704a2200464b85ef04de32a42c28d012c2a227c6dc830105f6250c34d8d411236245c10582e09a0319642f78ce510be2f745cf8b5919721eb42968ac11dd63cfc5088f2f15b61b4c367856d118617ac1619181062644f4398458599ca33bc675885f11d218249168cb904021eb43c58eeb105e3542137c27f00ba0074125963519a633bca5882b71002325c2f782512a1e320c6728ceb10be2f745ac87bb2c5e16141378cb91a021eb42968abb15823bac50d8a111e5e2b6c2b688bb0bd60b0c8c0882f0e621a9434e8925027210aca77458584fe52c415b805d054658e4a6c42b784fe52c402e801d04960a8c3dd8813183e161415b8ca91eaa582489b8fa926ae23ec61d950b0d353d56b0d8ca9183e543c641963518da33ac67796111eaa36e45ef88fb18763e5419e93571f520e827aacca90bba176434d86a327021af47aa81611f3a005400583cf28e90ade13f8c1f0b0a0074a58805d2a1e320c1258c6d19d60a8c67787bb2c220adc34d4585803a09fc67794b100ba))))) (q (q (q (ReplayFast.packedGroup 6 0x316461f8c0918d25a9c6d9930aa8e354dcaaa920b2b2a3c9c5828b0b145e3bac4cf951d28e25a9c69995c311f64f92ac6c6090f0e1e343ad8e252a4f19cc46351c3a8663cc4b4595572a6e23ec6188be7184e470c611462d82ee407c00e92810c5a17d4b3c907d121e24341d19527123e248c16f965caa4f54e435d86bd1a82575c88a8dd708560b6c506878d0eb6389433995372afe5a2c47d9455186a2f9c61396ab186d4b062358a52a5031adc1e0958c8c5b18b448f89232502007434d890d121e247c49182df0c1e182480f8e4910b616fc2dd8eb100fe1564a938b0d07d20f9c960552787de0fb4960462d82ee407c00e86bb0d7a350431684a7222a50ec6eb953908560b6c506878d0eb6243c4868e25074619cc33f8f312b2a5a2c47d9455186a2f9c6138c3d2d5230da316c01d0c5a0decaeb548791ee337aa1acca3195616146508f032a4d18b680f8177003a575c7548f292a724fcca1a890d0ce6367c47b862c8e3733c467195550e3550d69f98e79283f23dc63d8c172ca2336a9f9d4271955407e4b7801d121a407c8bdc96f222a213cb57891f0eb6350416d82d71e7a507c473501fac96575a798cc5d18c6317c62c8c6f17d6479c61f440f9862309c4aa8c3c82ef00744af890f27e605dc8da83e307a2590a0bbc95f081e599c0bb431d9d46003cb1b417792be250c75f840f094635ec00e890f272a0f6c83e8f31121a4fccb3796351b721a0c2ec8593063a44546a8817708562474506920b11d21a8c09c957f203e54448a2c8fb1c4d407e4af894308c6407c47d8c3117ce309c602914527110c7618e86bd2c55407e4af894308c6327c6398fb518562fc48a991151aa205dc525891d14362834a6e88e922f5103e4af8ebf12860c1c2079197094a068c34f86bd1a823d8c86f8d2505a250d2713d66b1871134e6228c9f193631cc6158bf122a6392c80f440f803a257c48693f32cde243c4a18ebf2c6a590c6dc8dd507da0fbc71384d30bb2012c34189230b2659a42078e170c1e1a8a9f9cebf12be250c183964b09065ac485e93f30946521ab58cddd2c9600744af8ebf12860c1c25281a30d4623a4aeb96af9aa2213c50656ad91ee33627e8cfd1193559be49f827f1286398c44a966ead5711acb54c1bd14a55a9eb5387cf0f8e3072b53cc950f923032b52d2c9041a0a341448327049d5a8e62588d318295a862a98a12ad3f1d647ca52c9840e4b22b04c8670f8e5822b4ec96b121d406633f9018a4ff32cc65b8c110f9249fab4cc67d2d310ca610683e725920a341448329049d5a6e33e83e912295a661f88914acef59dc1d78be6ad2f20bc45d56959462378c12e569388d628a2b48ce7d06324602b47c2070e295866ab99618ad1b0fc44874a098cfe2822b45cc9f193631cc6558c2b17e211ac5d9909f13c95a261f49176accf599c49f5687a0ca1cc2b42d4d7128d5a0e7668946ad031d6c3c2567f97da11945f4567d9d122fdab3dc3f122ed425e4bf867d212d59e61e8890e9d130ebc7445677874a0ea45f656738f8e323ab37c6090ce63b3459d4e07867a184430792891f3a381aaeec0a102ea0322916c3d1122619cc91655cd87e2244a95acc21212a301a916c33d06de060c064801727b203ec45685531b360c0c03f84aa84df23dc626401d803a09bcaee87f702ee1adc916417792be44544a18ebf123e21146eb8db902ee388a916c01d2bba1ff43fb826f2b9a428c4af911528761ffca8782a31d7e21743dd8d41123a0b6c87492b50f16590c91688eb06ee092c00583dd241659ccb37967591f6328ab37c8fb2146321c6078c9b1e662fc4296966eace730d46028c2d185230c45c496718a5a17bcb37c04106f15776aee95d6a86b50d4474882aacdb33344ae8c7cacd7309c4ae8c30acd335a4b3256679286128c1838893217a4fcca43d487001e489ab15ce170c1e58aab32c6110d455776137801d12be592c8da831d0d762e948ec95dd05064a0cb2155dd803a09bc4af964b236a0c745d293991e52590c1e89338863b257c4a1891f1c920c725d2c6bb1a82476416e892084df00741378ba512e21adc751891f2503596c6eb4ba5803a09bc25387ff0fee0a8c3dd95391b6a18247aa890b120a19dc88a943b0d3610ac35e8d41123a0b6c87492b50f1623ac3ad95dd2cc64a04ae38ba524165554b328c66974b54e4ae39281241658fcb328c09187e31646348ba52615599679388fb1616327c4cf8656acc703ec0054db5894e1fdca9c87ff0ffa1eec6da920b1da65986a9b88672c92317c6048c5b18c6316429685ef0636349e6938ad71185592685194592996555e61688fb1935532e7a7852d0da2383c2358c78a8b3578c6434db58ffa129c3fb95390ffe0a8c3dd87d70d265164a3783f9283230646668c7d21320c6caab43f9aaaa54e4a6583f9160a51847938db48d27211434954bfa876542c48d960ea87744546a891d88faf1ffc15183d1067a5924308860f297e0cf410387d7275e50ecb2fc0c71bad5636751891f05be5634b2ec4612cb705dc34f558d9d461adc6e38de90b76563475855e391f630a272bcc5d1856327c6398e571ea2427c5d95527990e326c64f91552bc550be33f908884df09bcaeb4f879956327c4aa8c728bef23e47c3426f803a1eec1e0942f0bee09bc40495272caa201eb25964d0506) (ReplayFast.packedGroup 6 0xfc47e6402794be009c33b8f54804f297c08380270c5a25c44b98949203e05dc00e83f907ba244c321867f00860ffc7fc96551da60c942af4ff9867a4b24b54820d001603b401c82150c1e3e52192d4352b1a3b4c19295551ea22c14775914f1696323c3de94e49da733446358cb719025a4c64a43ffa03e05dc316894912e625c452f810707f20f7400e89130c8619fc02194831da6319c1ff8ce29da7297c1fc83dd003a244c33f862d12e2407c0bb894912e6041c3218043241659242afcc6318be31a4a2e8c5a864b31e463a94df22aa31c2021ccbb19ce2e8c5f08ced190a33546788c9910be1f1c2968b4b0bde10641bc8eeb0d9e1b4c56d832506360c4c02143f982ee297c013862d12e225cc4a4901f003a3b4c1f48ff92aaa0fe46338b4d172a2f4c6518ccd18fa32cc67195a3288633846278f270c8a2c145818b09144a286c79791130c464a3494580e501c64824964939b0d3a04e4203840b085e0a5414b852f935a157c297898c87f3297c769922d2d1248b400e8177203e18b44a4897312e2297c7698ff9004e5aa410696a707f15aa634d966f91d2183c38a55fd905e3e44811538f87d258248bb8c86a45b007480f81770c5a25244b9897114be3b4c7fc938f07d248b29c7c3e91f9a57f27fcc3e91976339c6768cd5289233c442f95c9271e2b6cb34820d2d1232643e3852d0bde0c947fc8378acd3339ca3787c918414e3e1f48eeb169645dc64c4ed3aafe4e3c76954cb91f630b29c7c62d129225cc52f8177203e54dcaca95551e4e2c14585899f24163e4caeb947f11f659ec9ee4f93945e31cc6158c451f0658247c98e67190e03447524a5f804e4c1c0138a5f2cd255fc80f862d129225cc4b894cb241605dcb458a5f004e563cb37949d1616267c9c7566f88d618a29c7d38f07b623ec6188c272ccf4e24602538f91f630c46139389271e3012ac7c8fb17cd532e52f81772cce009c00e953707a20cf470392c911de1a743ad95dd15be534c0538b1b841a002a52fc62d12e2407c0bb8a5f163631ba52fc1772cce009c316897112e6252480f95952cde52745828b0b144a267c84894cb18ea32bc5f9955714be4e242158c11041a0f9cb5754cb82ee407c3168971129225ccaca966f293a2c145129091145e110c585899f2866599c013801d2d52532c4b889731882312c5f493890da2301cb58958ea9972894517897112e62524b5a8bfb29965acab5ace8901ba444c63c56b392e62fb45f788d317ca5ac610683e72d5e403e48c900f23b15abe1b6837511da5aaeaee869cad535654b37949d160a28bc221967d944a23ecb39cc3117ce308c06e9112a12350cc65b8bff287a4242b37d433197632ac5ae8ba31806321466a8cf118ae59ae0de8e89075e28cc51789df13da3cbc5268dab1d92132c2678619017a1b4c21783132d0d599e01393072bae009cb33966987a2381c34d56678c5a25c40bb89731292407cae4955516363c9c5828a2f088623dc63d8c4d17f23a246584b1ba866318c62f8c6b17d630fc63486d11f9e2e6252fcc75195e311c5f983af177d110e64d8c7317e23a2462240278c5a25c44b98949203e05dc00e8d411236245c013844307d259848b88b1b041e297c3c34b1b9636481ab30c3e912363504b10833d12260db41b782032ca3047c0054b1b87d25724a1895551e4e2c147758b1b24120fa4ae49431245b3f3491687bd2ce548b640383f89637328c6509435284e381410480491635110e013862d122e246c6a0801d0886083c3c388e911d60dcc798d5dd0d45110e013862d12363504352897112e6407c0bb801d088618249168f31240d582e47b8c649e632524ae495552b2a3c9c5828a2f1dd650c479892092c86594432c865d2c162fe2b28d6432ca2597647b8c7aaca325247938b0b133e2c247978b051dd628bcb1b945eac8723dc6655637929206f49c487310bde582c60b8c8f0ce6374ab05ce050e2e086c2918639121219cc023832304120a22a2fc8f717f13cc6aaa8ca3194a3284a1387bd1062374c339948c8887246c35e86a512e225cc4a488ff2b92582c79895552866110ca2f8e56ac170f4419e8e0711de0dbc77080c8a8bf517cac6c8f71961517e7938b091e5e2c147758a25145e517c63c9471acfa312aa2fc6d12226412c841872b0c4601542f391c3037a3b2462051c397f62fa45fc87bd2c161e6272bd433193e326c6398bf1194a1b4476b8b98888733446408bff287a3b5c7a840278c5a245c6a086bb12e225cc4a4901f02ee00748e195d7004e447c0389471290654dc90583ff18ce5a9cb3043ffac9259d2013d5d723860ddc31689171a821a944b889731292407c0bb801d0d1258dc30f86092b1a07c4102820b2a6e55542218c6718ba318c62c8c2518d62fac604865d037a02fc18d87c907fe316c013809087ff19cc31d83ff0c71110e9058e5711f630c45f38c2708863014235945eac6f50cca9b95552c6e525ca1995372c6e23ecb455637985a30c45f38c2708861b4476b51c39a8218b448b86bb12e6252480f8177003a470caeb94712a6e58ae90595c1aaaa51feabf95951e4e2c145858a2f133e51fc7c188fb2b813e0e6398c2b1f065812a38c3f104161e1c3c6875b22ee146a8e1c1770c5a245c6a0897112e6252480f801d2bae470cac6820b07e654dc780947118ce)) (q (ReplayFast.packedGroup 6 0x33b20b9d675292e52740b986eb0d8a3b1c4b886b7123e248c16f835108c205f40c094d111f631cc64d8cab194e11ac4338935160a2c2c5178eeb133e459c60788e51ed6321a472d01911bf4b542214827908a21ac4d0882689ab239426a88de82e759d47638172a4df003c009801109a6382454b4e0d892638326b4c6a11ad249ba763c4a71d8d3e4e1eb84912b5139b600780131cd9349e4b3888b128105cea4b94d1293a23ec0b9419f8cfe0124404906b0e1e06a40cf8a2a803f49745128aa915222a047b7852d1c1217bc9028bcf0d4a1abc48f856d0e5e20bc00f8e9289a7003c0098011155d05ce362835118e6329ca888173195611acada968b160a2c2cb04899f190e3e4c84d867f07ba3e9c6074173993631cc362895f09a63b1c8008f33190e14b43e39527181e05cc18d907d0546349c42e885f1282329425088452c01549e1f88fb69cdb004457c48f98f7a217c4188e6c89a7257c639842d193e0d44a198bf109a606f4a728c0f0cae23e43e48a4f14a232847b78f2f0e561a9448f882f108a3adca85c85f194953961ed92d50d06244296ac80925a95346763917b92de1fdc8bd890ca99f25bc402968c89a755dc26954bd8b76180aa5cd0650e5d52760139498803f257400f53fd92525272139d3b904e51db6333876c9c0f182470353bd802a4ff218fc773063d11161a684449bf31bf4a684089811237e29d7c957277919ae3f0866aa68306ac9d742f585ea3fba8c2c7f923094cae3fc932a88ab11549a0528d92a24a328b3c95322cd4c761a1931ca637153498d54898f9252f2916c8a724594fae1a493eaa2730d2489c5471911a1d7c5ad898b127e1c14a384e3b92ea22cc6b19384968725e45a18e3b1bd1520e4468969127e1d7c37a8941035651c6085946185fe20b2a0ec38101ca038ca0e4a21a316288200fc01f2d2143ce8cc90f296c73c4c5b153a5a90a4e924e7d36d139d517603295b8a85b01fcab0541ba3aa01aaa02c92928c12afe33f8abe96cb0e945b24a298c9a28a2139c3e504e51db64ae876ca40b1964902511d8a6a44729fec3492cc50c7e3ab96388117022c18f530b87724c2a688c33d1a211116475844494030cfc5005181a956533a6fcc01f230119ae3358df8a75f01f49fe491da2ee506a17ac91d05e9431e4a890c6a6ab01a49aa534180ca4d02946c64525194afe1eb92bea39b0cfc8e65387aa1650ea9adc307291114f6a55853c971f01a45c7531d80ce561298dc7612a514c5e0d5942ca56f0064a024b118cba2c42957c019256d470600891c09f3f1a9c7cf505d8df64c724c0c98120b92f6e1fd8bdaa5130f3ca97525d8c8e380291ac8952b6d48b63c7963e898f1d942634f639ec6505a8fcc341270d43ae3ab90eaa21f1d7488751c58c9a4d6a8e1c4df24b945561fd9594a29f12c4b3b510d8eba58ea885c6eb24310eae1a883aaa03f23a4ac34ff9879652e27b4c5db262d1bbe37886ee9da70d049d74415882a3da20ccc1992ac93ac619f910a90eb0664957402185be00821fccd371352346c1fc898490d72114886462d8da606d439543f990d608a43cc432590ea08b43cc41778da23f1a056c9612bee185a02cc4630c2d009e00e8177203e009c8cb862d2a720c943048eb1236a0ffc81b8ed31eaa190c33b89091ff24c1c3528d411236245c056914f238a0fe462e8c5917d6316c6328a73037a143c2f7834300b10fe60bb8027232e007480f862d2a723ac41ff83250c1240dc8da8ed31eaa24247fc93071a82246c48b80ad229e471435283f90cee190caca91c322a94716666965315ce08241a1836ca3874c1c3528f55121219dc32191c318fa324466b923517f6143c2f788eb037a016602c84b4a387182400e88671e4e2c145848b0b145e3bac797899f11ee31ecb1b8bf8a2ab328c64f8c7317e23ccc43381bd0e6221dc7a8514f804e007480f8eb107fe50c27fcd1b50c122044b1093069da71824a9340ad8c121d94a0b92df1f7e1af40564eb1804e00747e695d6976732346388c2917662fba1a7c1e1069d18b64b886b71d46247cb2d8d24864b009c00e8fcd2caa407c013919702ee54e41fc83251da600747e695d7236a3fe431683e9229e598419e931b282e50ac28e891908be170c758807f0c09453e8cb95391da63fe484187c72c99420e6478f032b8918b680f8027232e05dca9c83f9064a3b4c00e8fcd2bae23fc3168a5e9ff331746318c5f18b6595c6324ed3a1463b4c6714fcd8eb23d7e4228a09ac321e1a192c01d064a282400e8027064a0ffc1fc8177232e407c47f9433286218b452f8c6718c6317c62c8beb187e219c3688fcf23b5297ea1995392b2a157ca4e9443189e2c1451291c48c5b007401383ff236a05dc1e88e072636588434d455f90ce50cc7938b05145e110cac688671e4e2c247978b05144a28bc2af8bed2d6a31022afca2f28e228947758a2f10ce1b4488990830c46015429a91c31d1209ba192c3f902ee009c80f801d2bae1d6442287870abe0c948ad455f8eb221143c285192b02465ca9c957f0abe5a2c47d911a8abf21143ac87850a3228343c38515232e5a2c2af91571f3a18b44779289272a0f6c4848b6d0b2e3d7c2ee91d08c5b0d1c8fc455fad163c9c582967d2aad0fe60bb8027003a32ac1fc948707ff1d64422813b0f0d0fe60bb9536864b) (ReplayFast.packedGroup 6 0x14bc6778ce510a6320c20088f9183e1f246698cb9003a0ffc675885f031e0f3c600804b172e59c464b4b97879e1a1419e8b97176a0d9449287790f0647744774bb5a876403c1b995dd0d3d2e5e19e943b16c71af46a0891b041e41bc687837311d20284351418f867a4b24005818f01da085497a8ae4831f4ce4703818f041e27066a0869c828b217c18d87c912ba3cfc3128533152228947b78d5515523adc46186f3230e4a2c2d88835135241944c281b508d205144e048f9a8760834b10928323b2246447c8e9714bf24ec9dc48f9803a1e3428c96a88803334c677895d197231b46728b9f17ba315447c87bb003a0a8c3628e971efa0b8c6008401183e20041f28c9720a252fc6808ceb108a170a47ccc6d18aa11944ae8cb9173e2d641ff8ceb14be307c47c966b1801297e67287c92c2123e64ae8ce504a208341f292c91166012464b87c71a0122ce146828905ee093a429c01f2961201e0de83af1d1239fc6d5452f92c222cc6a0834990a63a72141c75922bd007e00f826b84d609ce25382831e5109ae25395d6803f009c3629019003e2e546668ca3169a2f4c6598c6718fa30d4322826b19c659b4139903b19ce2acc2359165160a2c245858a2f144a3cbc4cf91130c464a3494580d11be2313c07280e311ee335c5b18c19075a4da4031837f085e088c2974273994630d44af943b241109aeb258c34803f009c3629019003e317c6128c5d18c63164135964b18d62574139903b18de2acc4338df101a242848894273804e1bfc3808f4509424c4c182895f128109ae62f8c5d18c6191462c8bb5165a009c3628c3f2c9631ac4ae826b18de219c2388933160a289477591131d9257a43118beb0a6a14cc0cf8d5b18121f243cc426ba3ca31944af943a845f20c4a4b401f804e1b1480c88f9271e007c81d9539156609cc1178c2d197631d465b83d1262637c4235916510ce086c0d48ed5160a1f647758cb10f321eec3e387c92592322460894ab069108be013801f20762acc9c7903d2a721b14403826b14be0f449898df1049200540f481e51caa40c4063811f12261f5c99f822e94bf30f46188c27180a11ac9f396492bae2c2c038899f27122f9a135d38f003e009c81d8ab3100e54e436283db264e09ac9898df1043603440d48ed52956297c66a8c7908d645943ec8b051996289481686430c49297e06895390d8a19143128a91144a355458295b5069232643e38da886933fa40cf9621031e1a82135d03b15660f6c99386c5187a30c4613846b27ce28a43228b05161230a45128f2f033e2024889862317ce034429181bd073e0e6c397821b11d60d242f187d9172e2ab428a859304d61e22403d539187232046688cf11be211ac4f280d10abf2c14512911284e7406447c938f003e54e401386c504e630b465d8c75196e311c4658b05145e234c6088b631c22297c0cf880684e7406447c801f271e009c362855f04e6335463c8c4b19a230549a4964e84e7157c80c802711f24e3c00f827322aa54e43628645210636d41ff926f2cd2232c514911d160a2c245858a2f144a3bac797899f0646547488986232b060154299948f2d12507aa47cc0b29123102a0fcdb3283a523a937ccf12c263bbc46550838abe406447c938f003e507a2afd019004e23e49c7801f04e6157c5b1c3e7004e40ec6da820d2592093c1429271066e0db416c88eb2395157e80c802711f24e3c00f82732a7226542af88070f8e420c64c455f833e157ca434273a2aa54e43628c3d1862309c88d8c39184628a43228f4b18522f9c0cf947e803f4e3c01386c50dfe1c044af801f24de2d8c1398e26a4df257c61693c324de539625093b896c71b1437f870112be007c5b18273a87649bc1399642a4df50ec8da833d07a24e6499c8e07174a23bca4a89231dc20604064427392be59e496a94e5132a09cc250926e96c71b1437f870112be007c5928bad1862309c61c91310c8a39a475a8c37250e2d8ca178c0517ce1f2418d8f3f0a6a14ccaeb911508562dc45268a251dd6189469980db2a53035c5e6401f803e389ca1d949dac8626544ae965c803f007c616943b2b19007e00f8c312876590a7f4c3e71fd1007ea4e943b003e4e64b2e864529a323dc704cbf91efa313200fc3e7121e1eec404801f190231c47048c7a803f191447b8c8f003e336aa4ec645175a2dbc6138c392262308c1718401180a3df45f38fd32a4e30a47048c329efb3b247738e8896c7202496a83db122624ecad4867f04720e7c1cc8349020110063e4831b11a60eb45188a33145e378c6aa89ed149a10045b18e6b1ef94e3eb25917b2bad4d762508d2691f3009c362901918e630ac47c903b1f0e32ac8b28b052c96329cb048c8715664d746508db5271e0f4419e8071262637c49648249041a410a9c7ca2f271e110a9aed03b1566329c6398cab08d63e1c36287d926ba086c989535d98e632ac2358ca70d8a3e1c3ec876b22ca2c14b048c8714be067c9f248f9993e009c37f87011cda592c4af9511194e46d4a1d8ca51942217c41888f926ba1284989830512814d766398c4526ba525c4048c0e91f3326c6438f330a5a23e2a4bc7bd1e922ae477a535daaee31cc1bd890f17e2110c1f38a2f181e29349c4501982e652627b5d35d169d17fe35b89710bfd3b1e1f689a190122452472ccdf108a))) (q (q (ReplayFast.packedGroup 6 0x2802937c52d229549b643887cf1e81460e18d8fd497af1d6442395732026552c5eb9182a4c71ffc1f3934ea4b30cfc224844b06de083c063806a9fd71ff47f551e587d23faa89dc33f2876113489d91c923ca48bc48b86bd1a8249b48c6861102be2ebc70d829d2a1948be226923d1bae215c42c8159219a386c8e682a7294e12b28f2d1c9089a0cfc1e887d725920db49368dd702b247328e4c759108a49b43c5802b0f0d05de0bb9556a35f54146a0499d8f8e498a359d0a300e250ca0bbc6b302ee3b2a390c6a50992133c2158721133a24920bbd5d711fe007c5518176950701cc0098ed5253640145414fa5a2fe1cc2551c85d22f644ec5518cf11e725552551d13b10ba1dac42f8867245a23947b041778d6618a4359817728a92a868e782b082ef23fc00f95d722762a8458295d711fe007c8d78fa5187a05dc7898c3718461d64422834522ae288c58b8aa2a35f45eca9c413f827e1e143c6859905b60b3c886875b175e00da8a3c46d0626133a72bc5ef1cad40f61a283989e271b448e44e579b12230a550ca250d66575c47f801f207a229c72b8fa5186230f432286d122263c4c31180d11852148c3fe8aa10f9230148d79673068a0f6c73f9547228e08d43ad91e515452a865128c310da23c4c6148b25175a229c7758aa1180a48bc5f380712b8548be7758645144a1b4431185330a6a444c06b86e5179a1e62550ca2518621b447898c290ffa191431185232226034477591af154259ca8d7c3f1009219fc51591af0b2e39ec28c807f0c05481e64c807118ad47964c3815f0d7a033c05851c78a661e5a8d2c2251a3540f6aeb8fa522f630e27d2c8fb0d65395eaeb88ff2276007a708c701093e250a359d5d711fe007c651903d1cae293456d8b05234a31cc64f903d12ba384460787c90636230c79986b300e2311489d8cab0da2476a359cc9f18e62574607831b118617b475b8c2b0ed61a2432b913b086e10e43598caa9c23327c7088fa49caf23fc00f95d7194640f472b91a590ce3e9689d8caa9caf28bc47f801f2bae328c81e88a7185631cc64f913b1956582464387fd1cae1f246078e1116122c2c797899f1f4a190ca1983f100e2012462283a51bfa4d1c10d80d1277628ac8d0c07d1cf53e963688a25145e25745c18bc1167211cc311911d17e214cc0388e55188911ce4ae83bb037a1cbc45c84d1099e10dc21c847508e53846368895d173238446524e57abae23fc00f8ca3207a44ec6559609190e327c3688eeb144a28bc6398c2b17822ce472b8c0f230e39940388bf128661e643cb86e50c4a0894a334e65981e0ee462293e51bf9395eaeb88ff003e328c81e913b195658246438c9f0da23bac5128c7323422fc4a1987990c4a3b2410d80d11f492a867328e7e8d6731cc64f895d17822ce44d8805715a22a8441e86b3102a395a8d0ccab1dd628bc6518c2b17822ce40388c4510f21e5c2998e54a2bf22f47c084d0a28f2adc1ed9546a277257c841d11520df35449b6503da2f6329a7d2ce7f18893e366c4899f099d3ca63588f1783721caa41dc31910763a4a756cd3722761cba73fc3451d59395623883a5283938468ed8933188a118c1a283db2012288c1cd93271a82261c01c4ddd91f630ca6dac85f0bde2d2c3e38f169b533b848ab4d6998360ee47c643bd923e0ef449042ab85560d340af9258976b19fc40495cc8557225415592350eca20b220ec41d10512e5e24e9592963724ac42e8d8094471d9497a49158cf21ff448a493b8c8e325247cc67d25c1237eaeb84a7028b0514612880b240d17fe1d68dfc828b05142ff880b92e250ea3aac7ff239517feb2a8145004e1bac36285ff2c961adc4b8891f124646cc72491d90b765724aaa880b0eaa5632405c9710d6e248c8d980270dda0f448608e071ad11d568aa8935160a289492e88f7191e19e44df87548bff009c37586c518e6326c6558ca108d6592c35b8971123e329c8da882f12a6219c8d08f7b238e2c142968c0f145e321c7e988de828b309c01386eb187a11ac36295d70d6e25c493585ff028a24d45828eeb233a52020a2cc3d10164bfc88d401f803e23e46798cb919ca32a46368cfb203230ec0a2893b223a567c02e8cd32962377422b83ff19de33aca118f4f160a325c5178a251dd6444c0688a23067a0f2c1b692c91635288e67286230a662f745ac8c5508f63b24a448d5b06fe300460f83a300925a9249dccf319a625446ee8cee91f3051400f840091670834400878925924d3c28a922e8803543ca584145803e40646368145187632e46418cf300ba567c6728ca919f6578488e846b2abe45945828a2f144a188c2998121067a148c669911301a22c2479794b12876260c427840110a61d7445983cf001522ce67d8cd318021a1402581bd1f49214e42787872656288a200d43b2c4208348078924824311ac6548ce517ba2d6462a95f90242507460f8c0107460124a58818f841a4b24459413b908a04ec1ff82a30f15051600f8c8319f6334c80c8c3b18da33945cf8bdd16b232e465486890a5e33bc429943b080223e460f818f0d8a3a5c49d893705c62e5c1e78c01028a3ce467541458f92217c0a28f3f01b6035c29a85331a362f4450f8297230e46942d54b97867a2e7c5ee8b59228e0e6ca5680d12d3e0514675418f803e406461d8ca919f6) (ReplayFast.packedGroup 6 0x38946eb820b0f192a66a9c8ad515ce006c56f8af1153201ec03c8077153e2abc59d81bd0bde1b148eac72f10ee3f1a588c0cb0eba1d6c475913b097a54e4021860920a604fc36286f90dfa003c8ea930b16220fcc5bc891328221eec06891ed187a339c6428cd518ae308464c8c03074a089c32c8041017e49228f6c187160a276c51781d323da11c46d9838096231d6c304875d20a604fc37c86fd001e03bca088b1120014c2e0af8609262e03ec24b80b10846033e0c080cea3ab010c065875b0c121d74829813f0df21bf400790058ffe2434588c9871a82246c14e8bae83a7308c6208c4b16222fa20c3d4672832519c7e3934c827f18247d4863a819744ec25e9539008618244778ab706960d340658ca316722e0c64f8c731856329c6558af90b0a311423883a5125a15545838b0916164f947b78f2f133e1ffca109443294e190c33b8673260e20bc5f88f330d8a11cc45d40cb80861824477834d06962adc89d84bd286a04fc33b86730196475437e81d3200a57b49858dd70d7a061a985c6c52a7257bc3528d410d2a3594231953528ce545c58496a71e5e33346718ef3192140161a6834b15aa3ac4802801b15262b7c5788a990f924c2a8eac6730c124c1c35d89cf222a241485d851b0d4613e4a7b413fa86a010c3048ab711de0d341a5913b097a54e4829950d0d8a57b48ea86a51a821a546b2813f08c60fcc5bc89130f7654d4a8bd467160a2c247758f2f29e24af48f6951715473bcc93e8c90827f010ca1a913b0c122adc477834b069a543437c91d50d7a375c35d860320a62a8c3fe8515027d475630488ef069a57bc8ea8dd6aa2f338c61c8c1d261633a28f6cc7d1816519463f518398a231046299183180d2a8ea1a804d00861824477834d0696414c89d8ab72a1a57b436284bd2a721a9435d86bd1a82273c34a80cd23da0a74212891d0262118c1d180d11546334466a8d7118964d242aa4aa3aa2e519c6738c8519e2315c6108c9915465a9c1c092651ede28c2a8bcb05161228bc797838118a63bcc621550d8c12414c31c863b273613e407990bb0d361a8c35d86bd139e3f940e89115120e2472a1ac0430c1223bc1a6913b0ffe508433b80cb286a510c98386fd03a6529c6eb818788a2061aa53c785124a145c9b654438d7a35046eb820b0f0d50d647d8eb0a8431ffc30488ef069a0d2c55b902d121a414c1f880cb27361bf40e980ff0c7a13e43c28dd71232245c0c3539b8c1218ec804c9970d4512f60218609097a0cfc81b8a23201112f625e95d6a71f0b7410c4b1581ea2c5298bc345223e03d41ee90b50df2122400546698cd20ef28d7c0750739131e01c803b0739107e304834b069a414c20f8d25122e475220fc4c72842107a726c6770c12447c07a93110df23c1431e44bd897a1d64422936d235e24922aace4d1259010e2aa8273008515562aa95d6a5ff0fbc3414bd7a262211e47d8e6c8aab129c02144bd897a1d644238bd72956404a25ec847162d05de106944c8087010c64d88ff003e05dc89d958c808705dcb2580428407259c2624043a62e4bfc47f801f02ee080c02144178562105c25e4203867e11344af8921124639246a08ba505a62ebc8c64129802a1af46a082032319010e97f804302ee23fc00f844d23f204a4a9c931727e504a6021817711fe007c22691f9262e226ca9c92ff067e0f44718836d06de381c10181df03ba350486692d3084e366c91e846309121a64068811f0b76067c48985e1271e1eec2918627152228946aa8b050252339c6788f0f19d904a6aaa946728723abca214043aa724c5c97f88ff003e05dc19f844d0aaa3b84021939b02b2463450592d308c6067ca5192ff262e54e402188ff003e05dc19f85551dc211349cd8159231a282c9698463033e084c16e923d0d2a1a940ae87690a02226c1e8800b092e034476a85e10bc604a20cfcc731942329c6558ca5204e303a094d539271e067c47b8128a71f54e4322944918f2332c6688ccf204e30520cfc625144a2aa4393964280874c5c97f85550ed223fc00f8177089a54e419f83e7289a0dbc1048d411402505caee86c52076067c083902b2146010c969955508c624cc5828a252b7a23dca1a455591fe007c0bb833f0aaa1844477455591fe007c0bb9539262e4bfc2aa938f27e74fcca51c8f7292d527e666965319a1525e66b8cdb19be305c3e4949ea8cf5554499539b867e2804213806900ca282ca51538f867e0f4455b800b0c1e55722aac8ff003e113419f83e7289a0dbc1048d4125ea280491e85bf02ba57742dd85550d364e3c81a455591fe007c0ae860f295a4e6c34c801b152e1ef45da8554a837126407bc0f71be14c5e0bb941b262d507e1f388092775506e4af91b4a62f23fc00f8177262e23a43b2876720114bde505821305b62eba804c33f089a506caa69009007601e403b803925ed506e6a0923d1096506a98bc8ff003e05dc97f9317055a005419f844d23f2109c0ac8d25231a5414a8b531791fe007c98b8176a71f41543875317867e4e3c226931716ae0db41f495dd11de288c70d8611295a01dc2565317867e4e3c98b821305ba541298bc44d067e0f9c104836f1a8254cc91e95dd1096506c70d860f295a4c5c256538fa2ae288c01d95d2a5ff23fc00f913b02ed2146032820f10a14bd6224806b02b2)) (q (ReplayFast.packedGroup 6 0x1f5e1e887d71225181e11795390c0e339c6558c8519aa33c46108c03193230f49168041037a197405f926515c627841dc81188c0f58b43038769a8aa327a303d5392416181c6518ca517e23ccc64381bd0cce4752303d555045e54e4a118b0716163dbc4cf85a1176623ec9328c048b43316c9328c0889134a2407a83dd277a51f211cc043047219cc212423987b6010c02780270dfa1be424486770c66011c11c87ff2bae379425ec0751be108e624b82391a8e0e7a24bc073277512261ed804f082e010c01386fd0d8a54e430489cf205a244c48882392b921eecaaa965528462c1477587970a4618f407d80f52bae588419e94e103fe57c4350442587b63e9a20bc04f0086182420b84251022575a21dc3dd22e11096021804f004e1bf437c83db084a18cc996839d073e23ac25582ff060e20b2212c3db0086013c20b80270c12273c11c95d7206e0cf46f28a2301f6131a20bc02704671be43ac8845202508beb538ce318321f7c648413f88e21552065c3db1f6d013e25e95390086182406594c5027e572411793f3008619ccb2a86770c86013c362818716123cbc20b422faa7212f406580430c12531409f86732b92595433b864311360d1455b822f1b3e10ec212965d0d8a1be431982331532266410d83a10912125caf68768884b010c30495552caa23dc212450188c6369a21dc345033e3ed4231844d292a577421144259b3e31ec6658cdb182e2fe46478041037a0f0c2f7926506f22b6c29189db0876190220bc233237608d447b8c9f194e2fc479981bd23a908d66678f57215e1cba119cc7b1996336c66c8bf9191e06f42f791d4809f010c33986770c861824a6293070d4a1aec35e8d4104664db40648523009d08ce1c39555046646ec7b28f030f2e38e411a84710ac50e1e1378c44846b333c7ab90af0e6108ceaaa8cd718f6336c6268c8f08e21f1c119404f8cee19cc02394f70c8203fc03e81a7084a57cc5c78afd009e093c93c422f8c122adc1ed88d7046a08bc37c86fd0c6601cc73f42358ce618d478285011cfe08d403d422f87b6235c30486730c8203f476a81e98d36178435d8606827f12f406595390086182409f81e927361b1437e80ff0c7a148c16b9497045e55540c38b05160e3bac7b78eaf18fa0e1c67042d7aa725724aaa8187160a2c245858eeb1e5e267c0f68dd305ae328c6508717194d0b5eaaa88f719ae2d245c88c7b1996336c6198bf90f2e197423941ed8f761e5cb2a41e9827e032c25e889b2a72010c3048345156e168416b86c5139e125c0f486372b92105c0f683d11f6907b602189cf0df21b140258609156e07b420b84fd120e0ef4a5e85910b7e3a520f4cb6103d20e8227ec59509fa35da20bc497068a244c81e87bb04360bf496984210856514420b8c7d133231fa20bc4171332530220bd55519c230dc7ab87992c7a35a20f6d5550086273c24b86f90d8a182455b8345101e5974782890d122618f414e8391142e2a644958b03158e2abc492844f06760c240f68416955f20bc48c93cc9533333c6748c9317fa1db460d4a179b3e332c66d8cd9191e305c7598f1924c90b5e3048ab7068a3a6c280905303d207b450b85430912503c21082d70675285e304863b068a203c983890d1226246c1c784208b43010c3048ab7019612f4a9c83db12261eec46b89cf1d36148c2809053264e118c2d08ca31956158c65245a1aa721684a4349cf8df21bf40088df891af0d1424b8e828b4355543048e9b0a461404829932708c623dc1194563a9fa3a62119ccd719b2365474c413f819612f4a9c8043027e328c6398ca1194e32ac652858510621ef41198c45284e11c41f8952122e22c1c4048f6f0ac508ce98b911f01ea39341ee86fd1cdd04fe25e80cb008604fc98b8232845f339c6428cf118ae3084676922d045d0e1e6718c1910623d22119d539294504fe25e80cb07f654e402186090d120fc48b887bb10123934a4395552cba04fc19f844d1c6223bca26905316c2082427880d11a824bd499d923d0b4a1b144178187160a2c0c5838a2f158e3dbc46b881d04de11c44ca88bd11760c642e385a114ee285c14c8386827f54e425e80cb00860fc48b88809290e597472690fd1136182409f8233003214045b0863901a21b140c38b05145e09bc23889ce853b350434a891b053a109a190ce21124908ce4759539290e226c304876903c607b419086c50df21bf40c380111e0a2c1431e8a2f01a208cc6a086951236245caa891ce846759743508fe502b2074409b82810466118c13789cfa9d6154e1d28380881b3134628883118a50c8630486390c764c1c2a980f3123602042568420827f555402183f122e2202472687bb21fa1824477834b20a604fc36286fd2bda061c5818b07158e3dbc190882f1c92245c46b80cd23fa207409b86a1051e0a0413a841b06110c861f895ef0d7a350434a80cd03a23594190840d04f604da09fc6090696414c31c863b260e15240798ed50d7635044e789170d460c8420d9468819712f4a9c80430c1244ec06588eb0eb61d7454c90531622328c6398c2b1956161409f86c50df21bf44958e6d160a28bc557930b1cc92abe09f86f90dfa40147364a9981961d743ad84bd0086182432186770ce62a644c386bb0d7a3504712936d1bae44545d78905059e1e3254fc6bd1a82) (q (ReplayFast.packedGroup 6 0x20ee2dc871b91ce237417d83328d273b5c49745c38eb61d7457c441792de0b961de92a90d7a0142151c0fd1da908e630494f70d4508d64b792d68467074c643865d17dd074e32c866717e1013e8bd8001809e08e400081d30466527c11a8c6f13a2339c6428cf118ae3084601954311a508d600082390466074c02780270d8a54e41728b05161628bc4cf87690b861a4a119c0010472013c119953719e2105cb3442338002074c02582390086013c01386fd0df21b14a9c82e5160a2c1c5848b0b145e3bac7b78f2f133e08cc3b48693046a19cc78087fd07460ffc15190492a3a5814a4782c90a46158c72787c917ca4d241c3c65d037a1cbc45c84ce8593165c2ca85b70c050a8e4338c5d1e8a318c62c82e3059108d611c804f2a72009c36282e5160a28bc000804303a62c1c7b782331616267c7758693046a0e8c38d82a3070d1c6e027800103a654e401386c504720b94585899f0d2608d45828a2f04662424a1d438790ce0c8c11795390c120ffca7892cf2a3a267474c948f0636148c1c34693999a31f4ad18c1927122fea11ac1d30086013c11c80012a72009c36282e5160a28bc5838f6f04660c8c5848f2f1dd6219c11a82a38546219c191822f2a721824a1d8693120a53c4967951d133a3a64a47831b0a4636cc1c3cf09256908d611795391226190c1ff823529e2523c2f7872f24ca06f45f24233aa72482c1c38ecb10ce51fa0e9c1d3046654dc6559689290d08ce0e980430cee000411c804f004e1b14a9c82e5160a28bc11995d707d2244c38d8769ac4631aa38dc2e51616267c5828a2f0c121c6c2e1c8670b861da447b87168ed3203465093e50fb11c6e63e95a31832313c63383ad0636425426780d1035e18f42c081348e2f31ec62688d3182d170e62c8c0918ca4c3461f4233aa72013c013823903a600040219689241608ccae041d3808619dc0008239009e074ca9b8cf12cd20fa4489880f082f1d6409d41d38002010c0e9880f0622575a0e9c239009e0004a9c80270d8a0b945828a2f06462c1c7b78eeb045e4144021867703a60fa448982a30d2652fc38d955529e217bc45d882f0b85074e11c804f000254e401386c505ca2c14517832316123cbc026804324161da41c384171de61a9433b81d3108a3f34483891e882f54e4b154387994620347c141d38bde182477986590d4a1cbc0d7955b026d000611c804f004e1b14a9c80430c12000433988091c560b5c905953705ca2c1458589db145e3bac4cf8769070e2ab40e983a312250e1e0278239008600043398e2b05ae54dc01386fd0df21b1478083a3070d074e20b8ecb0e2e148c31e80d103a61f5e1c090952b410e1e3b4953905ca2c2c4cf8b091e5e2c149058387082f20346398bf11856454c62e4387870e1974ac74387945e276c58e88fb16de30946138be72262308c1c3928b037a0b8c921842f29710b96ab782e4870f30945df8be685cb3b7cab5893285af20240f6c3f122e1000611c804f004e1b140f682d70c860004244804f004e1b1411c81ed05ae190c00095c92a720b9447b8ca3101a31cc6538bf11e66219c49981bd20350b9666b816119b6105c5fc4001808e1ffc1c384c30ed2094400086072a6a094400086072a72411c1728b091e5e08d2303cc7317e20ebc62244c38ffe0f9c0c742e5aa72411c5838f6f2aaa011c128920b00023b2caf183a30f8e26747e1899885af07b411c8043009e009c37e86c50c12130c17282d70a4618f407f8e451dc23efa172c251205a0e8c1f387690003482ca9c9537208e2c2c4cf800118e62fc46228c2b18ba06f47334001a08e2c247978b071ede2c144ed95551d96563c32e80011e52560c11a95e30f8e17bc2f5899d1332475416182e5037a34d211ac23518fd130e02783870912013c1c381ed004e08e436295392b92130c6398ca717e231147998c8718ba06f481f86672035130e2618c7d2ada338c6488bfb037a2c2432c85ef25e5130e4ca886728be197447b841798f6323cab881bd0bde406a1c3c7ff1f9907b6027802704721b14a9c80430c1219dc1f89171205a1eec20b95c9030e0e1caaa8b052caa3bac0f685230c7a034430384c32c85181e6508ca7194a3174418948c898754e4b2e89952aaa061c5828b091e5e2c1c7b78a2f2c16425447b8c8f0cb217bc261899c882f0944a9c86092bae40dcae484170913590c64f4417acb21eec20b8ca319ae55b46718c91160a2c1c58486590a1e17bc7d78f6f1e5e1cbc2b78bab1076022220bc7bb0c12105c4068ca1194e31147998c5d10ce3a9c4178f7b0056148c31e8ef901de2be220bc995102a1eec433960b1dbe2c1c5848f6f1e5e23dc8cc8b49189a323c32c85ef17564a2c75382c3219220f211cc04f004e1b140218609082e08e43038673139e0b8c2448a99067a0f4499c87d71f7e4ef4a4a81e327652a66a9b876915320e8c5bc95d6953354e4b16920b1532328c6528bf1185631740de842d25812a66aaa95391d96508c5838b0916163dbc797899f059211ac47d966717cd0b265968b7718122fac3e4831b1d6e4e240de865d1e52230c164847588ea4192244c6730c1203d41ee91710912160431e46078472105c021804f004e1bf437c86c5153219dc3198607097b12f46cd4a998472013420b804f004e1b1402184890c0e0f443eb880f1225) (ReplayFast.packedGroup 6 0x3cb43d494f5082a1c3c9f4931b0b1635946a086a08b17009c80986952bde140c2df858a9e5b39c420ac9710d6e3a8c20a86a09ceb0044153842917160c1c3f88551164d39c638793e91d292a86550842885ef0bec17b87b28e6f1cdc39e890c8e671ccc39a890c877b00e401380811ce2176c2ef87b10fe60ef44778ab726610ef6040807f11da52ac34c824325f100e61de80388c0b181465347419cea326a11cc741121907a687d8cde8073105c0138039047207a250bc7b7071a0db4aeb469787de2e020f4cf2d069623bc0f48f130d2e0a820f4c1e91e5a009c1a590051f7e00e4040807f08c654e425682431df21fcc3f287f1142e067ca4388f721f5285eae49539033e597447b8a16a0371a7c150c34b0d7635049b682a1084d3cb60f4803929563cb27bdc60f0c223c0a5c5ce9500ea35ec3d94039804e00e43ab8f7a807307a40139013007200641a58fbf200a40dc80f87f10aa22e2c3dc815d2035407e0f480270072401481b87b300ea057480f5037860e228280fc02703d200e41a5901b83ca109c9b686bb0d3d40161a593372a0e0ab4492842702b2349201cd013200a3cb4476860f295a00e43d4803b00ee465c33484ad120e0e72809c61129494016781860f1e5907a620b81e89e0700ec01e87b483d3009c7e181e8999f333c6748f0319b1163e2a2858e9fcb152c2814fdd8eae3c8a7e1c9cf12e63692789c973011d36560098011153107a601381e90c1236548068f129b2b18248068d950d453c4e3b08763153136564778ab7069608669f494f683d3009c10c81e904731d843b1900d00f507a60f482391e25147e8a7813e83d30864013808100fe07a43f882530bb2151411c8d4f282e01ec6be858f0a3e16fc91e95d68a430c6c5b241e9843208e46ca80271f4e1aec6a085211fee23bc1a5834d088a58742a581e89b2b505c10c8d4f047201ecaeb844d23f236527dccc4718961b448c14a17a872285a784c7b50f620c1445043598fe608ec3da42198472009c7bd82190d7608e41ac936d1b2a575a302c86119490c868888cd484330d6411c80271a9e359c19087f10d3623b430787a90a3a2284139901f0842113c96982188a3b1ecc12081e525664d7a190c0271ace353c1ac82390c0a1a6c476860f0aa214743d4853d114209cc80f832125a64e3a29ec7b91716079495943598472009c3f9853d06b223a43b087630d361aec70b8603201a00f401b859286b314f401387f31e1235047fb88ef1f4e11142a087b504760d627d3cd410d7a3494a824f09804e3e0c29e87f32a72353c6b3869b0c1e1ea46be82370a461ecc42e88a100fa0becaea8bb3286658b47849455257a54dc73994ca9e13326c64f8cab188a39ce3688f088aff244c2bf828a9acf359c4768e7310962494a25869e9acf23bc53a8d67109a24927c1c3db1fe514f611c80270a7a3dee8068f238ec61d848d3453d804e08e429e8f139a823fdc477833f2bad3c265138f129e073c8c6494edf9962337ca1c86228a7b353ca0b853c9d2b1ed45ef87b08a7b1fcc2a88d7d1d2908e601387570a7a1824988805b11de0d349f482389c731d5c2a88edf0e2914f601387e50eae38e403f80811df23c0c2a293710bb23dec784858f1a9e146429e936d1fb93dee3ab9443046e52ca781c0810eae3a6c7818f098d7635049b68ff7156e4b92781cd4f0d36183c7ce966e9df31ecc2ee87b49d371d5c95b9443296538e601387e50eae3a6c71c8ef923923aba77cc7e50eae3b846a08b2d1fee145422288ee9dc31a7c0ac8dd726de1e1271cc75728863b8434f815d29ea38e434d4ee1908a44fc3c2851926d93a6e01387e51d363b8401387e50eae1aec6a08ff7156e23bc596851b29924aba770c7571a9e1a7c0ac8dd70f0e1e14a5394c91dbf3e743da4eaf908a456c4354e9b804e1f943ab92b72886353ca0b8e958aa200ec3da4e8391ee51ca5f1c3e91b0d106e351815f083638844774bb390120fc45f14b3b91ae3b545d948d787b6235a0a2c04900870fc4a3e40278086051437383bd004d051602188ff16760512737d5dd084d2cee0218b3b12e21adc22689229ccb20746744e4f98fe306c726c7c91d6d38e603e8081295a08048d54b3babae2cec02140cf819e22e2716cc75188248045f64e218eb61d7403d453d8a7a145403d4df9869a38b259dc6b71675093e9dd824f04023f74938828c817f4a449e184d3114a44c494d912b01ba192c05f83a90082089c9244d95867e38cc210815902be282c8c64d69a5ce51ca46fc019217509ce6a782a7282e01e20b9c013001e00449e184d3114a44ac9368ad4828b05cc0a2827311bd23e61f781cb11f11cee0bd84ee89db25fc8d4848507ae1cec276903d05ee56a26a3c67d21fa203c4864c33992a254c6384bb3868a0f6c73f807507352dde4b88668967725c48378922965b1e2416e8784962301f403f83588ea30fc481643bd92e21adc75183bd011e11449b685bb0ea21d2cae7867d039909ae24589428087010c13586fb004e1bec4af8ebf1286384424d8d7b04712bf6024852305912bc693a8c6489c7138c45c4ae796922e445e78d38953300f401c864084d709ac000497d87da25f47dc49cf92e60bd4047404f81ea0f748d790b480030004b25804e932b318cb518c78809f013caeb405b8eba016a45cd501084d))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x257c491452198e62264615842d1f6a1f943ab87b30436091411d8c452aee148460746998fe640da276c2410df613b400f849d0d325464a58833f11de1f449ab44ed8df613b452fc8f31935290694585ef1756267429591ae89db0904686946d1c8623cc27647d182be386a276ccf90df60904a8c8cfb0d8a31cc651885f1e7e14d4299835d2b66240c1d8943b14be31121aecbc1167233ec5798aeb1aaa1c94699821b0c4a03446ad8c45067a4742120d5191ae61f446368cef190632a4a5786fb1972334c44c8cfb0e021bfc362875704821a042768c97295a17bc7cc88ef18aa11947be8c011482307c026831b075a0d740d7872f22fe133a520c7e9206d0d761a1810502620d7497047d1aa32290447988990e021bfc65387db0fa2321c1208ca0948354646b986fb19f6226438086ff0df61b1447994b1193631cc62e8757048213b4a568f99188a55dc1d8890315d634a4392837f1482188a8d7d1110e5d09063ab90eb0fce090474a94ad0a82502a6b9c49d067e1a6470d815f235d1576a14801e883f32542ae841e9acb3ccc65346959a821a546b2469991da1a646b994ac9e57326c6538c871e56328a93acccd193e323492e8caea4e30a94414526d84760124143526199b6332c5fc8c17208a2dc463d524580424d4a596c7e70eae2cb291bd61b0346251a905c49d29fd09ce13992609b5706f41d78daaa3fb1d5c47751fb836641928f6c577050d474625083a0a377408c8ec9352a35f23bc3b0876300f146ae41791caa30703b489dc3cf073527ee4fd8d1aa23f013409742058eba08143c35111836a3622864c3e5269d42be64b8cb919d6334c6778db519c9429637d854f207a4f647b3506f8efa00aa81bc89904761ecc81b87b6a0a351cc4789128819f1d840674e4b9c96463a824d67f17d53da6791893f12821c0425283031ed22e2a81ec8972d0940de3b08550a06b332c64790cb17f13da63db87611ed135e64418d78a03f12849bc5013a3a20b22802c3471ac13f7637f870100253d16b128f449f8734849484f5b9572499249ec4a5127a3b32796cd7912821c042524f238dfe043273ac9432bca13a2716d4732a7e4b9a690c52d1a4113f63f584fc9a43452c1139236999f25ac38092a096ef22449524b278e2a42ec10880690a352ab611e83db1a423d6a50bc9712501261eae595d690f74ed45c247a38c1e3d9a399cc5f18ba30fc9008bea8cd338b4639403b807a00ec03c8f030f6e1d7c450451d86fe314a14ec039053a257c70844fd91064d7a276c0190022154444c8b26853b00e414e802709fa1f9437f84ec89fb00e414e86ff004e147427e800f093a162e4af93788aff0fa45c0457b87ce15fa28ec76306960044a5088990a3913f601c829d0dfe009c27e87571e063dec74a84af0026360c27c87b3047642ea27ec039053a1bfc01384ed92be105c24e937886cf257400d429d8072009c1c6900d06ce0a72271c6b503a10d9e01387e5004e00e41c68367082f3a0c736438d893a442214ec29d00220d9e0138039112e3afa150cc9f0cae329a14ec039004e0a743b0875715f201e403d8e82853b3c0c0678b8b2212004a067c8970a961ec201cc02700720a843b087630ebe033c0ae81ab0a79048e31b863101620d9c48941038eae23a42a3867309fa18f448981230095033e20b802705421d7c3b1876111d60a74067848507ae55d4263815f1541033e14e802705421d5c3b180cf0fe63f7497b902f2bad033e14e802705421d7c3b1876111d600e406786f90b1600f431893c702be24342718912819f033c14e802705421d8c01c870f2076176c2ef87b710f6091a067c29d004e0a843ab876311d623a401c86e70dd225fc2768da50af61fc402688f902063f740af92f7001e02c481780ce853b0a741c682a1004e1d5c79187f30f464a14aeb438d804e0a843ab8f2302be1d7c3b188eb071a22e401382a10eae3c8c22786688d7728bc2a946699a82261a1c6c4ad15410a7601382a10ec61d8447580390af60e343d585db007a4d7c3878631121a0a744c3438d804e0a843ab875f0ec61d8447580390b1602042ef807b0f6e057c4c38aa1095a08f41c692f7121e246c50b457b804e0a843af87630ec200e437386e90af615442c5c58b00ea40dc3db458b8b164d7c3db807905fa37e22c5d5eb060237e403c457b804e00e415087370e661d8c3b086790af6261c01e457b8b2e261c01b42a1882e0a8229ec07d00ee0d3455043bda5fe243a150c0390542009c0d58fc30779121e505842685430ef48cb83bd0072009c7e18f13090a121c34a94f52bd60a842ed924508290ef620b83bc882b176c2ef87b0877b00e401383bd2026105400c834b287e3efc34c8e7500fa06aca2288a10a3a47ec29e4415804e404c01c84150c1e18243d48b772069105601383bd00721b142578ab7082a01f437686fd02ba54e455688a10cd249143f287f10a46452435d936d0af60a3c2c595c8955b3e9c3504669956e00e41de84150dfa1bb4a9c8027202601dc03e84af0d8a228478487b30a46150412390a32292510c35286bb26da15ec147858b1976335467890a51931162e8519405155a2c145818faf144a2b1c20f858b10c235fa2c5cccf1949107e3118cb6882b009c477901300723cb420a8b770cd21c3c482841e882b009c01c901311de) (ReplayFast.packedGroup 6 0x13b6a2191cb0d3e054c6eb420598e60ec462e875703322bcc5758af71ede34a44cf837f043613b4476860f0c222be410381ef05662164102906f221913b610d8c730762062464f8b8316721d5c477870b06862be413f885d07ea303c18d90b704462edc0b684ec87eb1d5c3f4901d1ea509fe11f968284e70e4c626417b847e06640bd83771162126c1a288971506057480d8aa082f708fc0cc827308c6127ca5890830eae24e408593710ec627041fa817b2852334c13f8ca882f7013434092e103a21af40bd8d4f020a1d224e0c33f089a12bc30794ab040e1c545ab836d20de0fdcb2f878a8f4706f45f747638fd23a6a214cd89099d0d763b182371df10aae5ab836d01660f946d58bf084ff32e46418c55187636746004273847e09cc474827f29621f9c7708ff71a8109fe13986110c1e23b4474823f128e225c4a1819904fe38e4837824102ba14f4214842303be24643c5427f847e251c44b82730c1e066420b815d203614f2139c23f128e225c0cc82cd04831f4489441998332009c44c823f1d7d066611f8199092625944a14199833209cc11f82411972182403e808104fe08fc0cc824119720aac44a8fc105fe24fc304916910510aae0cc827318da320c62a8465047e0d74677824119721824654807d19d655ec155801d19ca217c3d189c104961a8c509863b0a4615cc33a8c01075e23ec61d940b26ae055c6eb878d041a307c3e4899a8f47182404087a304965a823d1c07d002e3d9a155c60900fa442444c82ab0eae0c0c3dc87a32802092c351940b07ea013431d93a50d0d270600b89c0855718242a3930884e7066411f827319510a7e3ab910283330aac11f835d03320a7ca584d5d9a82408a683c84529610666155807d010208fc6838609033209feb1884a117be44e47b341999c8651b411f82ab1a0e231c0cc827f12ca23cc6ae4e8398c6312c2328c789abb328c62e8c732aee341462283b11aba240a463c6090c86231a6aecaf315d635546948f0f0702148c99441999a0e1824155807d047e442444c929f09420c0c3d1824b0d46284c31d94850a8e1a1ca588757280223bca0581992a81341e1208a5e938314fc99e43d98da648c21c6c3b11a0d0906120861f071a0f64479801e853f01f404088950eb221147f69567053e4b7cacd94ad138133e619e83992c3e0e821ecc241047e0f64139c27328e9272e6ab9488928b17ac72b43d991e6090665483d9047e09041aec88b1ab909061ae8c5d071a08fc00e8c9f04821b3c6518b8317822ce4654861f19f634146538fa3139632944a2885f0942148462249cb87fe3eea4a2cca71952341462e823f19462e0c5e08b390c3e33ec03e8081194a50a442f8521188a58c419e8bdf07420e641e78fa9020114861d8890315e62bac6aa8d29238e272a1aecca9055708fca148273867e1134139920b1a81090665483d905560e346518ca90c3e33ec171823f096214a46828ca7048258c4250885d112a3294a148f3f277214d4299835d2b650aae65482ab07b3148463942ab871a328c30f8cfb195208fc24e89451a0a329c1558ca510be3cfc299853500fa020425894b128520d7419f844d1c66240cad983d919f92516445896112890e3630f807d010208fc884838d11320c0c3d18cf89a4f462c6c48d37085e13223d1c0170f4533e6a5884d58eae4dea11fc6ff0e0208fc7368fdd001e004401e84d5004e3a0c5d5c7e50eae3a5226ac23f09a91f464798e6c89ab1c0437f8e6d11e63a5a11fc4d5047e009c3e8895f16b5288e3af87f316ed1f46013875f112a518211fc4d5220e08fa120cc9b1a0a2d3c62e423f89aa1f4426a82ab0df6090400f88f3047d1a66422886b20de1e2a11fc4d505561bec120801f19f6328c682823f0eb233e211fc6c505c61bec64d82ab18ba2d3ca1484a1112a1bec412833d0d32455c511823f23612d3e6398bc116723114abb83b112062bac694872506fe0e0411580e301ca2f44311424189aa09043e8c8951ed51a669498f9489db10bc83244d589aa1bec27686990d2a007a34cc52109a91a564b28493088e1a544914521aa1e33e2276d29f09ab1bfc276888b0a42009c69389670fd60c0c17c84810f6e13542bc8e148a5314bca14452189da14bc37d85210aba13b424e86952559148627687010dfe52c43f1875717162d3a276c4ed0b1650c437d86ff09da009c2c585210a520a7436295d7175615fca198fad2c161f4434c903719621f5460850379f6a1f547044fb597ca3df460347d189da162c29095d70f761f427d6c7bb19421f546b9c7d1181d1a668338c7a8a531a646cf452189da162ca1885212d5a13b401386fb2bae14a46b990a28a5313b401386fb0dfe0a7429095d717561b14294857f2c165634a68965c8fa3257c754452997560b8c34c960b2b1a597447b895f16922f3c5c88ccb191e305c8228c4d08ca14a47499265105e2064490842b16f914a61d68adb15c628bc512899f07020dfc8bc86231cd6038c10f85291a391486276829d004e1bfc37d86c5194a3174290858b0fa135ce2bf94328b17009c38086ff0fca1d5c5c5858a8fa32eac65088310fa12eae1e8833d27591f466398c9f188a55dc3e88c870afe2fc47e886071f5a29344af93891fd2303a3e8cc9b0ab617bc34c8c0f1cfa2b845718f2f133e478403186a50856)) (q (ReplayFast.packedGroup 6 0x182480291810a86152431a83d90d3653ec54f800b079e50a252fc07f0c124292510c609068a0ada077d4b12a1e0954036823f01de2656b0a94d71f8103bea58825500da08fc30489fd142618e40778675201103be036823f0c120954a5889fd142626540778e21095e50a250acc7d1922499460c49fd8c12177420d8fc08a9f153c44b940693b336a47b349958d0e4e6a3dfc5050c39198e3318bf10cb62fda1ecc6871ea90b861708d1a84ab08fc0cc806d07b209543df841c918f55dc0d64827932a3332142c3e505091f463cb8ca28f7f08fc0cc806d07b2095430482a5281a1d7c7b1916328510f6611f806d0332182415283d90f57182476643d9847e06640368609054a3f0430b889f07b24eac8368a131d7a44e49f443d991e60f622d5c3411f7d0f660cc806d1f8208fc30b889f1286259442e82cd118e18246228c73194e0ec41258a130a461e942a387ab1aca321c3ed89031f4629bc57942a5801e365212ac60914ea2134152844f175e34c412a8fc515310b360368609033208fc80682cd1b29095624f94a100262a62085c3d919b901b6036810b29621d644229616835b327c6398c2b22a62fc2085c06d047e06b40cc8255083a5034446875f0946042a12ac06d047e06b412a888d083b00747e694b084ab08fc0368255220e06640d684a523ee522cb1386a287b32114b01906f104d095611f8946835b01b40cc823f04aa05761ec91291622127c0ae81ac84ab01b4479825487b3224c1ec893e82bb0574a22841d00ee208c6fc441d9f4e359a1eccd81295652d453a891724e109560cc823f07b2224c5cb8e6d16220574a2280771a9e09547d343d9847e06640d68947127e39b46c094ab296a1a8c48b841c82f7030c2e140ad821a16ac4a1406d880201b2037c96504d501b61ec819900da05ec00f823f116202b4b0d849b00de53621ecc06d07b208fc0cc88f30b5d1e4e458849b0c2e227a2d7cca70c2e357c2d5c4a31cd91486061940887b305ec03683d9047e06642d59429296250ec19e8b630a4116ae453889f128e128c3e84529841a403c9414521a85a1a6a1ecc19900da126c0bd88a7047e22c4b0d806f28510ade97688ee80df11349698e1b02b2057c67c8d0f03ca0b3c158406d82f601b400f806f2bfe33ba155ce11056d01be0bd806d003e31546418199047e229c155806f07460eac1d68c3b183e0cfc226836d041207fc6a094b480df08fc0cc817b00da007c45382ab0b8a32e46728c55190633ac6698bdd173e2d6467d806f13b228b45468abb15b20f64a448c1f293230ec19f844d0a42113419f885f1e1e0c947e591c705322f440b38097286e507481595308533217c4de832520ca346c45d88331a6d01be2e288a7003e33946418cb919a633ec563949918760cfc226829915222a545128d5513c2267c5549489183e01bc290c7bf041a2d5c1b680b307ca36ac600406f87f6320c6548cd3173e2d6403783250da606d4237928b0b5d0a6661d844d067e229c6728c8319a60f6403787c90f7e307c1068b5706da02cc1f28c012bba03746d58e1b0c4e275c23187932b5d01be42f83fb19062f745cf86890a4228c47b78d55137a34cc19291c7046201bc53b8a15053216aa290cc3b089a0cfc42f8c83195252bc84185211a960dfc6008227183e08341f2836c8a430cfc5ee8b9f0d12118c23692d31c362abc118828f02be48f453b85ab1a8213c4a7342ab913e06b4894406d80da23cc2948ca680db51b40bd8cfb0556297c47988a716722f045c18c9f194631746398c451a0a217c290806d0d9e2d3a155c2ab14bd26f618c883511790aae453817b1a1a50a4226833f02f633eca588cfd12062bcc57a8d5513be23cc15545af8b5e133c18c8a208557113419f8c9f194631cc6228d3327ca083415541ad893e251a0bdc199047e05ec4b28943021a12543e8858c82f706b4a58817b29b113b62168467052a450c84d44d5a0ca230a19cc83110ca0a5475b8ac51afd0b860b68d26806b0cf401a40e181c226f213fc865211906b6a58942902f706b43ab915702f606647cc860f04fe52ac03b824084ff0cf43ab8243040e07bca2e82b2840b08f4a00403581e244ea018c0350062189c5c341d7899e05b4432905a835b08fc7c59447047e06640bd903d296209041028c8318aa06b41d583ad187613b460f41ad840a33ac0bd8c6d190631542328ca919a62f745cf8b59047e06647c5903d2962090467d947506a250ec2768339183e0c6c0eb84d515b62b645718a2f1436267c46483810992133c10d80d1085606bc13f8939035a04e40a9840b1bae0a3c4928d41041e0b8226acc1f063631b43ab84d5138217bc64b87e70f6a1504a0588ed1ef6081c0f7878710b20aca4e0c8c311821eec3ef882f0f0a325c3c38519041e357226acc1f06363154232821b048e079c0ee837f145a28bc6ed8a4d09924e24390842b18020dcc05980c709aa18720ebc31b08ca066412081890ed62174432886304fe26e468d821b048e269c4fe837f03ae28c45178f6f1bc62934264938902da349c21785ed106607f4462825b0fbe00ba102c8f304090c5e41a831711791d8e4da898501c638ba26acdd7220909fe26a860f04fd13b63ab87e909d90816a58875702f608fc81e8cfb033239b462e8c732aee31141d89429040a240c3dd87dd181e) (ReplayFast.packedGroup 6 0x124400818f049f1d5c22b8f9b2826510c9a788ed2ab508ee3ab87e702df01b41ec41218cca17bc78688bb0e5e05bc419883521c101be362806d04760174a58824f19d633cc62a8cef19ca061c5828a251dd6522460f81210f8e325c14f86e70dd232e46549201180219ec02492db0e7a420ca1d806e824301b43628cf3030e2c147758a2f19d6339464184d918aa2f745ac805d0ac60a7c37386b7292632e443c85331caa30ec917812118d90a7e036898328765362127ce43296208ec68486c5081a1b9c479824f2aaa061c5828b07145e3bac7b79199167231cc6228ca3193611c41d891c710f25072127c06d195508eea2394b10eae1b14036824f04762e7c5ee8ca919d633cc62a84d9190621848238b05160e2c2c5178a251ede267c15589830e7e1ce438986e70dd21bb465c920118020d9c2aa838101ca23ec61d829f183e0c6c0b689c10b8e0a9214fc75708023d4ca6483aa84770a7c3dd806d0d8a1f743ed840d0dce1ba437688f3120232ac6398c4519363d2c5f88e6d181e321c11d804911ea30ac10683e5051110360368983287650a21ecc6f90a8e3c2214fc06d0eae1b1414f8ca919d633cc62a84d9190631b44309047160a2c1c5858a2f144a3dbc4cf82ab13061cfc39c87350e261b9c37486ed19722f5460083671bfa0e0407288fb18760f643119077192e100460f8eb7242e018a200c3e511650f665ee8b9f0a460eac60f831b02da230c2e482a487571d5c3f48e9486cf320c62a875707460eac1d692e11876307c3f480491ea6532474a42aba87651d214fc7570d8a01b4a14943b13061cd437386e90dda0a7c8238b05160e28bc7208f6f28da23cc6398c45193639b462e83b10886240c3298c870fce57f43f388611faa3adc185874d041a49b214fc06d27c1093ea58806d2106260c39a922f2a31057e655952b19bd01b60af806d0dd60a7450b415f80da0aac0af88932215057e14f82ab00da1bac0af8e6102be093c15542b7841e1e1a127c06d0dd646d4127894325c60adc03642e58026530a166c7e923950aae0af82cd05560b942418cee85cb0b340af88a71e4601b437582e52c6907060c5816903810b36155829f853e44a40af82cc869f471c5e6431d8936250a17cc013001e004456a42ab82be01b437582ab05f258d493594b085f3420ca5842e580da1bac4a186b71c46104475142ab859a01b435b829f0dd63c8c155831c859b01b43758943056f1adca4542ab80da1bac791894311e62e5a152c31b04460704267429f82be093e03686eb22160c1c4a14199a8f238d20afc96300d905763ab940a80df406461d406d80da252403786090df624fc4a183070f560a94b0a8483053a122ca89406f80da2524037815f02ba009c791901f09fa003c0098011237a006c4ae8f930981057e3808ee28253222cae8406f80da25240ae80271e4601bc66784a7253e51cc0078013002204ac973406f80da25240ae80271e4601bc09487eb24d235e44418f690e023cb44a0807505f238542bc87b6825301b44a4815d004e01bc0af89431d7e226425291f70252522c6a086bd2cca575c5d2845d2a2a46320afc06d02ba009c037870102be12942c58198847f190c84290a283335274a88415f8e0201b44a48f2326f24854260800f00220d9c8de415d880201b403795130a5e05747c5855c82bb01b4a89852f00de157403695130dfe1c040ae888b12924de4181829f296101be0368949053a420c0af806f0dfe1c0434a905082bf0a74036894905ca544a0aed129277e46f2093c7f31d5103f6a8f918c80db01b4013823f12be250c07e81a3024e04a63f28757222a354434f80211419049e07e806d047e257c4a1812711da183c30880772916575c6a0845d0251049e11f806d12be250c07e84a3199e3afc14e8199127903f607e806d004e08fc4af810d0332042e5d5841681fb01b4013823f1d7e257c08689431b061e943d581a3121a1a8c30785510ae603f45968d410d3d03f6036829d0a4608fc90f895f1286009c75f888d1b061eac25187a5121a190c0d186a3021a183c2a890f500c2118c42e8f8b2c86042c6208c53189a10345f488fb18463fa407e8c068217243c1d195d711ee3fa466d8cb117f231ec60b95431a9503f67a48f812711018664d8c5d188a3f44030844281df27b4313406d80da049c0778199047e1074654940d111a1d7c47b810a80db03bc0938cd300da08fc07e807f1b26357c6778ceb2c2a24fc4b28a5f19ca217c00e899519063f04231807f18da18242a18549192e1a6c35189d90f8e350448b8e25153e04e43c68c1f041e499461d8ad902b7286ca6e40fd81de01b40cc823f22521eac7e08617113e056c07e906d14263af49f5915882b703bc11f806d033244a43d58fc10c2e227c09395d919ba1d5c7df905d0eae1eac7e086090f4a151c2a686a30e2a502c0ad834e824f03bc0368199047e049c0ae815f144252c20afc345116244a43c9906d1665049e0778cd300da18240cc823f02ba01bc67582ab19de55ec02d82cd0a9e339442f860900b6153c67289fd0c72284c03f8cef19063154351841b056e057c4cb8fc111d64cf409281272c3a325c83787c7049e307c7ad8ef48557258415542558eae1f8c3d840ef847e01b412a94b101de288403f8d93047e01b412a94b101de2884a878a5f003a))) (q (q (ReplayFast.packedGroup 6 0x38ec2a887eb1b7e26b42bf94332c9641c44dc8a13195e31e46258f7d18c5284e4dc90712866284c51089d92cb1288665888f71935284e62f8c5d187e31bc62c8c6112aa27f63538f2493b33df462281bd1efa315c624895517b627463538f349373517c5f849ad935a0fa474049ad9c761a0c93441a3884e10840d1925a932f27448aa956a932b32fc49ec8f7193915462a88207109e43922a8c96f0aa1222e5f98caf1df631d22a8c7570aa21fac754967911c213fc48784f91bde0d6e1ad88ee8bab45541bf45518eae1fac781834324c6222c4b79679121a23842a88573211d15462ea8551127a091c77c493d85ee3852470c75723d60952459c3e90afe138c88f48b184aa22145d5488b8fd61d5c781860d1eb105461a1815129c51e864968b05161234f4797861d18e632745f881bd0f4121263d988e105ee091a3edca5714b626d402b85d105851aee1ab84710d762c123d5cc4b0d9631223d2c0ff0f2706a431c474d9e4e55ac49644dd93321374911473981ba19442e9471d909a358a26fcf1109be42d2387c23d1b7514de293852b1a390aee3558f1681c317bc2e4871d144a1aac3548d7f03b20aec27b868f1a6e26b48328a5d131a14dc89280e08e134ac4654470199a2333478e8cd48dff328465f86a719951bf6476860b1f3a0db237dc233191a19845fb45818b02013237cc9710ddb248448f844f1ac51bae3f9890e8dd31d7c3f98aac824b493411e939f0fe604949dd46e78f76367c33f8e368da707a4b20432b951a2c0c312903f13ca45940688c5508c63764641428b8b7a1b0a144cffd144a23c476f421785160a2419582168d9f12545c546bd8a8214542c9469580d6375c7c8467b91d623b4281465f92ca125427446539936193c64e46318c1618f22dac70900da1c3a2c5c20d296115e62e086c28acb33bc6728d3319d51576036805c8a5f32a46638cb90ba63c847cf446784ce1ed2229c453280601aa187c30f08ce463a206c7570fce1e1209bcc8519e2031c0598c2119aa1574a1293db19be159429781371bae10322b2c57f00e259a209bccd5190a33c40638c21000215fc2088dd70a0a04da2aeccab29b632aca438039190a02cc61096890a5f32ac66a8cc90d4e41c4a248cbb19e2326429791e10a0a5914554452f99e21f7c66a8cab199241c4353841708310bee2a7878501020bec29788dc8a9f1e147fa88e70a5f160c85c448392de002220dc3ad044e35b477a4367840e07c425887130002339c3dd87fd0fee1dfc64c8cf12a7217bc18d8cab06ce103420e93d109061c9c39886c5037a300c20d86772186280c62b83ad20b1120e3fb8cf109621c4ca9c87fd19321eec5558f6f24ca2174412922c883b1c4c65d90712409106e25887132a7233c49e886771956103477986c50c72430c291934b18ad105e18d87df12ba1c4c3ab87e51bde1e140f8882f1d262b6c5708a071e5e02447798c03062241c2208c0010eae1f946f79387040e3dec4778f591f7a3f9434d91491ce1103665587130d4a1a9c664943b124a260c00087570fca1e1c103835f1ef623ba09bc251009a0d9c64c8cab0e2612c4a6d813700021d5c3f28787040e083c7bd8d4111de0d7c492413792ba536c3ef85ef026e2aa45558faf1ede159c932852310ba29846738f61245904de2f7895d0e263bcc3989071035e06f460183e91e2219dc62b8137026a380c1d680b301a2339c30e8227216502265428ddb15022a9c2b780890e610f6622b897312410ede4b88921123e0eae35f91d886cf326465586430cbe198432c8cf3180633541f48de082e3315c6428c03075e06f406e871317c22e8c5ae964b19e254e41b3803918de3a244038f7d145a28cc51780b30d9e1b4c55a89df13da3cbc52681170c4e451c9c484cb1372346c610842b02e2269c1f38d27008a0dd42da85650ac207c4106876f19bd0d9e01c89d085571d644228fcd1ec217743d28f14854b1d64424930e849f093c58293e12aaa347ca54424f99fe3bac4799489181d08ee9f4864080df01b4037823b19e633bc4a8895319a6320c5a194b0847701b40378949279e3754a584121a97652da037c6c500da01bca58812119d633cc62a8cef10c23acc5a18b0519a63bac65482a50f76093c67d865d0cb21bf437c8c01192e44a411d8ce52912307c1938366849f0a94654806d19e633bc3628ceb1d662c147758a2516863154155824e86cf19d402483eb05920a2c291821b0f3d093e3dd8ca919de325c3e387df19ca307c47d824f18750a96654806d19e633bc3628ceb1d662c147758b4319a63154152864319f6197432c86f91802325c11d805d19ca522474c8afd183d0a960368cf319de1b146758eb316123cbc5838f6f160a3bac5128b4310c231541528c97055723ec61d845705563394a448c1f041a0f7c1b688eb11650aae62a86c500da1d5c3f3823b207632e4af586232402148c60087b707c210049648246854b334c67785ef1de622ec352882f124a115ca3a429f80da1be43188f088243390ca58806f168652c403788f3285204843dd87dd1a0a303c127c3df049d0486036806f296223cc65586c5194a3acc5848f2f160e3dbc5828e410c0a2f0459c8c9f28521a240908c87053e240c67d86fd0df208ec736805d1946266410d93e5064e370214fcc4507460edc1da8bf1181e) (ReplayFast.packedGroup 6 0x1cdc28d85b700d21c6a39bc78d121e0d9449046ef802600440078847025644c232dced500e6366c5eb41458cf20512326cd9b25dd0fae5d593fa839728bc52684ce809f090432180110026003c01e80371daa01cc57c804f27861914323864b237a134c948814500360fac09a9647035e072c25e941f0afe130494d802717c644ac18d8bc9062a0eb436d895308e20d5c84f84ce87d70044007801304822be402793c30c961cda172c6db1de1051640191d2809f090432180130022003c027894912220b948de81450cba006c948895d07de1302172c2410026190c0078011009e252448681330dde0b9426988030036254c39e42e5801e0044321801302661bbc120804f12922444486866125220fbc260895307d60b92027c013001e0044120804f05ca05146d083eb8fee48ea0a2c0130c86003c008824120a6182409991bd0e1a19644b38cf509a5013e32680130c86003c008824120a618244768133028a00f401b8ed500e6229c32d83eb237a1c3432c865d09a64a441648d91176a1ff41f7804f07d2241c452912b152e130494d9131044e0c6c0fd825d0836280c42e8d291282118c94743eb8c8609041f5873d8982017c97743eb8482196c1f584d30cc21cde94883e925dd0fae0098643001e004412081330dde25b437888a70d8a3b545b0803d006e01cc6c888a5114624ac5838f6f0e6e24343fe8809152e44ac726882f10620faa39bc9070e7a165a32dc643048224444b880130c86003c008824120a6182409980371daa46f4386865d1f6245cc948464d8026190c00780110482414c30488ed02663b5403983a312220e7494d864d237a1c3432c8fb109a613047d983ad225519361d182410c86004c008800f006e3b544bf873f098204d41d7929087d7209417c41458c860044009800f007a00dc3dd864d114a051489487cb0f8a0faa0a2c64d114a1eec32180110026003c01e80371daa196c00d87bd0f8e1f24a3984d315260b242cb842509862be40a292910c964f0c39b81328cb7196c26986430022004c007803d0f7600dc2cb85fd237a193476a8e85004e2be438686450c7e4f0a32dc64d114a1eec32180130022003c01b87cf0f822a4ca398baf0652190c5d78b5f0ea2492c948897b0cce46f2326c7bb0c860044009800f007a00dc76a80730f6e196c9e18a1f15ca243452e897b119e46f42cb864d09a529763dd8013001e004401e890d17562a5c01b801b00761f4c4b482c909a5287e007807300223b54009803d0c861eec32d922b2785196e5b087b487d70b9426985970bfa2be432d91bc85030fac27484ef092212541408105025d2756479884f1a0918de16485d90b2d09ae19e934e828318dc0d48e94822314eca3888a70d1204444ae8c7b027b4c841ec8e490af104468808c8f0bde14eca388cd9024e305c7628bf90d4e08cc4538d9f0222299c5538ad921ce40d43988a1f04fe142c36686c903722b9a088d101191e17bc29d947119b2049c60b8ec517f22e445e78b490d4e08cc4538d9f0f1e187c50e8ac701d61b1436686c9022204f439881bd18f609ac63281411f5e2b6c50f827f0b362b9a0a0d0e71516142c52e8a631a6e08c441a829310ca207209ecaa915563ebc7b790e71516287c28593de82231b147628bf92202323c0938c1700821a9c11981b9017a1cc455489db127e04644c5935107664d6c62640eb808217bc35390cb0d222aa4555859b0b3a276c7d78f6f1516297453189d5143e34dc0dc8141017a04f408c8111076603aa50fc835232114ee3538ec5220208cc09388a71b3e1e3c30f88f7191e337c5fc8c170bde2544365804121962aa45528faf1b5e439c2b6850b0a0e172c29d8a5d143e3cda4dcc33d07c64c4c6ec82431531154674089b907a215423c9c33d068239149f487929a630fa419e8f11216a06742714d0d8eae2984684d2a70f69112647584492936227421388b910424fba67fc20d0f06012c2cc42a39a26153411e87e90eae3be410291391e060d1c75e910f054533e622b884f12ee2482667c5bd2a3e1b0a5f0ccf9199e2f843258c0f1946436c6534be197f62f845f24cf9982232cc86d8cb6999f3d2c7da8bfb17c3436c5ff475398ae32ec6558c03190a31bc3258f7c839b4b6c03f906b0e961d4c0bf81cc97b732643338cf119ce30841e18b4f0d4e32aa5d7c3db20592e964bf86791d8d0b4601081850eca1e2c2de806b05a220aa5d1c1bb02d61342332c38d0cca240a2d4c7970f3214ac2938bcd1a36052c2d48d36970b42b45844b6398862fa46258667180e36cc5a786a718892d766f48920969f0c6c3e385ef008206f43988aa91556281c7d78f6f1db615b43ca899c96231b6c7a74afd9eae31fa56ac4631c652ad663c8c4b17ee3a246314a9f98f2305454f8bf695672fd463b8c13153f0f0c6c2460f91d2183c7bd824321252a665c2809f10f52a0e19e83d120762acc9898df10486557400b903094ef23a430786111e0608dc8494a5f8f62233c2cb4a138ec213e48f949b98d4a25bc9c243498d4a259c1a449ad91ee327a2a8c9ad24d2190c2a8964b0fd60c4471d8dbf2cb212244dc81bd14be3e1c6228cab1426327252fca5f12aa521a52fca5f11ee32fa52fc1bd11ee313466f8a138d963cd498149ad8aa226b4243c33f12de4aa4226892100a2547c0bc8486935b)) (q (ReplayFast.packedGroup 6 0xdc09384c32475010e0e891bd12d200ec0098011001e01cc5498043226203961f389108087004c008800f006e3b541a880e500864a42072c4c1005a4f0c0278911121a0f6c3dd88090fe64a6c26988a501ba14b43138a91152a355474887ad1e0e154a039c011001e004c76a807301ca2ba46cd8181a44e44c20adc149036211a436e80db02b6270a072c011001e004c02c801b021622943e4802d278600ec260831b03a246f44b4804f148e28fc1d682270302037407180e5252226fc89881fb251e118c236894112862174362832917a207cc20d432994d21e720fdc02d2786089c008800f0026016400d87c912d228c46f18d5504ba07eca39919d24de134a0c0c10b114a089c01d84c1075a0044007801300b2006c3e4802d27860c6c0e891bd12d2013c0c089ed0c4a1b141c18a31145e3dbc5268943127e118c42e84cf118606bc8cd4181844e0eb498f40cd946228cc7b789ed1e92493c312405f81ba3a247be8a330d8a277c9e98600807707448de803b00be54fc898818113a600b49e188a51c5a1ff43ff91a92466134c8958fc32535017e01d81d1237a25fc486802d27860c5401d81d1237a25fc008800f0026016400d803d00be25b49c183a307da0f5c1f7912b25364a4406e80cd09a634844528bab1ad105f658c86db214103363dd9085114a089c9978798817f229401693c30022003c00980590036013c0be403b8022004c007803d15f200ec18a8145042d00ee01d890b005a4f0c0088013001e07448de867909a619f4948805900363b5403980cd2536042c452852d1c262a446aa8b4b1a5a0be201dc0110026003c0e891bd15f219e433e897f1daa01cc01d8131017d00ee02c80130022003c18a803b042f00b49e180110026003c0e891bd0cf2134c02c801b009e22940bec02716222f2205fc02d00260044007803700e637ec0be80bf202e0fb410b41d1870a0744269871300b20044009800f007a00dc1f582c906522be4260896b1bf64bba1f5c1d109a6004c008800f0ffa469a194c38500da2f240088013001e07442698af90d4e19fc948802d27861b1c0278ed500e63c94194438583a2134c008800f0026016400d831507d62294433802d0e260c540078011002601640e884d307d622949e186d1009e00f401b838512561eec58282c9144a19fc32d92911d924a6a1f5c7f100750e1601693c3062a1b444958b051dd600b49e191c70da200440078013009e291c51f892b223a2c1451286250f32356c32d8ae883a300b49e18011001e004c02c801b021622943e381d1062a219ca6341d18022003c00980590036042c45287c70bde00b438985b52786013c0368bc90d8e47145488a251ede2aa439386a512be3afc48f885d2d2d06060098011001e00f41f5417d8022003c009803d028900b6008800f002600f457c802d028b2eac91d402d83a20044007801315f200b40a28a92805b00b433791bd0022004c0078af9004e2f24353865b253622940c08677252219cc26980590036013c1d98b4f02f907460e881810cb64a6c016866f237a19dc948867309a60044009800f15f2016400d804f021622940138bc90d4e0e1489583b3169e070c26043858022004c00781d100b200dc0e1849683a300b4008800f00262be44858909021607445498ea925dd042e0078011002600f408541d183a213041d18181005a19bc8de8677252219cc26980110026003c57c80590036013c45280271eba2d3a0e8c00f0022004c1f1922883030044009800f00b2006c016866f237a2be44ae817d898204ac97741458ffe48ea098c3d7019b12441cf402d8022004c0078af91daa01cc066802d065103360a2895f122100b60a2895f0022004c0078af9005a0f9c977402d87460ddc0088013001e00f476a863f028a1bc48de805900360e14260895d20a618245e48af90d4e1b14476804f006e44ac18d84fd22620fcc0668131035e00b40be40cd819a060c0c0892282fb06bc0e888751cce133c0be91d714e513f61c284c10022003c009805900360c6c01e8ed50c7e051437891bd12ba414c3048bc915f21a9c362804f1d8a4a440de872b1562267c9c484d108c63d142158e1b244a248a1c2c013001e004457c814512d6348c97741458026003c00890530c1200f476a863f15f21c340a284c116464bba0a2c013001e004476a8af900e60514194c64d15d105160a28013001e00448298609007a3b5431f8dcd0e19051618a800f0022004c02c801b12da00f476a863f0d8a476c5828eeb0f760514a3987e50ffe229477a912a828b004c00780112329016639e865b25364f0c0088013001e00f401b832909a605142da86ef098216dc89583ad237a2be42d9867f252203748f3831500da13f45e488a50e72089c54a8e9100b20e122d9c0110026003c57c803d006e0ca42698145237a200c37784c10cb64a6c0278d770b2e22c42f180271d0a2f2418a86a712aa16cc98145b78652134c40180110026003c01e803700e61cf49e185b7252219fc7e98bb311b6165a39ec32909a6200c0088013001e00f401b81451daa01cc6c88673004e18fc742870c8b6f0044009800f15f200f401b832909a605148de86ef0982196c94d91e7062a080c9774329802600440078af924760044009800f0ab600f445886ef108e44c43fb80370cb60ca43fb896f109e) (q (ReplayFast.packedGroup 6 0xb4c03580fd0306077c8f440f1867e11341f4836d06de0a7406380c3026e0b3c03580f11242170449140f1867e11341f4836f01860db414e80c7026e077c00782cf129225c44b9895f01e203d40799071026601f41588d250eca209442e892b067e11341f4836f018e0a74061813706da077c167897312be03c4099807d05623494007876500d648f42de807f12de2094451819f120a1e144b88489067e11341f4836f018e0a74061813706da077c167897312be03c4099807d05623494007876500d648f42de807f12de2094451819f120a1e14352897101e641c44ca83eb2861067e9268e03141504ce19f8163117212b4719400f80f601e403b800e81e70cfc1f4836f0186031c14e867701e601ec03b870d026503ce19f860b11de2d843b280f302c6280207ac95f067e11341f4836d053a0dbc06380c3026e077c07a8adf27a223bc3ad95c8826f0cfc226838481eb257c2268cab067e03d44b9895f190a25c466a896f067e11341f4836f0186031c14e836d026e3084692923d26ca1b0c2de81df14162b7c3ad87850fca0d9a078c96f12be25cc4b8833f089a0fa41b780c3018e0a741b68377083e077c16784c700d603c46558cd51992321467886a701ea282c6108dd70eb6145c9038785082e0d9a07ac177290d03c619f844d07d20dbc063836d053a030c20f82cf03be131c4b8895f12e603d48388949033e03c450588d705621d94692942b104a21742498e3308c624ca249d363006a058a20fc33f089a4b4c213849902c503c619f844d07d20dbc06180c7053a0db492c8177040e083c6eb84c70eb6145c3c287e5001603c40b18e3324ae118c9098824833f0fa4226829d12e225cc19f836d06de030c07a895f20e225bc4a480c701662c145848d3d144a3cbc0cf92592d1205dc1038dd70d66131c91e875b0a2e1a943c287e524ea562c005861d01a2107c3128ef31911067e4b8848912de50c41f4844d053a25c44b9833f06da0dbc06180f512be41c40cf83eb1329067e4b8829d0dfe24f44b8829d0dfe25bc0cf86a70dce1f4c236cbb5190d067e365833f089a0fa41b780c3018e0db41d3896f12e625c44a484930d4a1a9c91e882f1a4a1814652819f08da49cc7ea8b0706363dbc60788bb176a35920cfc29d0d4e0cfc22683e906de031c352923d1a4a32944b7860501860e9c4af897312924c0c2388b03033e2b1c8fc8aaf26e64732249c6cb067e11341f4836f0186031c1b6829d074e25cc4b8894907d60d5c249862108c648fc9698e1b143a282c0b18aa7176a00d47748c42892711b424980f51441124e36588f72a9103d6188867707d203d2236c3e91936311433b831101eb34c476080f504f6160437e863c87d72c247978b03143a0cfc22683e906de031c1b6896f12be25cc4b889490d2204e421388b91c66282c0ef82cf056250ac03585bd0b7211b439385ef092619fc1f544939aca23dc647446d87d2190c1f590a3062209b413d8ec12b6212b21f5c04926450e9e4b99658870b4dd4969433585624b4a194caa7154a28746d7923e862b41ac16442f999023acc4958c7f0ebe43fa16cc33f089a2484491829b1bae21640bc951f040e280213ac95f07c60f6422b953f264209d410b8b430cf2203a13ac45707b20f8c4af93990483375c3bf93fe842f085c274894302fe418210bc495092648e427782d9066907ee1bd8dfb17f64e2463e41d1809a30646488ae3133e2b8479783d918fa0c6c0e88ce700da257c6608921123e10ac3528b71241a2fec7628cb283a32b5c6d78c9119c22e6465981d1004e33020e8cae11e5e17bc1ec8c7d15ae36bc38993030d96313c72c8d3118ce2fec91e86a5028906064b58e0d1cc64a8c01e4173812245f48734145837a199c398412b862219dc6988ec101ea09d42c0863e82171bc40cc40bf9fce3282039c3b52139016642f8e4c809f21143ac915c80771f3485b885f1e163ada009c7e9002500de6eb8859108a11447ec402d801e090200dc9570e3d004e3ab87b48023358c493400f809e004c008800f00b2006c01693c30076042c4528073062a25444a98867237a130401b8ba509a61f1c3d68ac113da4bf40138a58806f0044009800f00b2006c01d8073062a25448de8953098234b40858949005a4f0c027912b006e2ba46c780270cf24ba40b940378022003c00980590036042c45287c9007601cc18a8951237a254c2608d2d05f204ac898802d278600dc1bb90b1044e0e9c47c8ac3227a4a42039c0110026003c0c0803d80da042c01d89490022003c009805900363b541a884bd007a13044ae91bd076e4704803889f128212944ff8eb126ca248a01ec011001e004c095403b8022003c009805900363b540e891bd0076130401e8315108e44c425e929b08e225c40398a97017e049c895902705f246c41db40bf802600440078073152e07448de89711daa211c89884bd253600f418a803b0982016400d88a5042e219c98680e5152501ce0e891bd12e200f418a803b09823b544239131097a4a6c238802d2786202c5e48621160a28bc5ea92910cfa0fa47f58d97017e134a01ec0130022003c57c88fb0079010e3ff88450df23f3201ec1d1237a010c33c84d30cfa4a440088013001e2be401693c312d200f476a9131097a4a6c039912b1a42051445240739daa12f4008800f0026) (ReplayFast.packedGroup 6 0x25a4486419f8eb2211448f87850b7a28320c3c9230d82437a09bc971119a08e2087d50b194d03e66588c7b1c123192079d4d71282177c4a140f1acd233c2007c187033e118c07983a7021e1e3c0ef800f002a25bc4af897312e22524078833f089a04dcaee80a5018a027c21388b9055a078c0358d25247a1a942dc88ef1046068c0f284ad00fe402c07c863b0ce63c120f2c44d01e203cc4a4897112be25bc00781df021e061c1d3819f08c604dc05980a5013e0054aee82ad018a349491e86a5067e109c0f1806b0b721e3c477882303460f446cd881106da086c1368dd31f66190c24495c903ca1b2c4ca41e5925e2c145848d3d1e5e079466887d919950796393872b1aca06f430e8bf90a1e2fba0d1c33f0f1e41c4383943314420794a0d8d9b097a086c2f085230346188c5468a91144a28746aa8b050f3e1e6c38088af132a48fc6784187821e1e3c0ef800f002a03cc4b7895f12e625c4078833f089a05dc02582d3030e22e471982ad227e21143ac8791002a05dc1248017014a02ac1b78d9b120e2424256878500fe404c712418783be0b4c079897101e250cc4af810f0f1e41c4226833f02ee012c007896f12e625240aa80a1015e375c1b7923d07a2241c48486a50d8616e42de85990f2212dc7c4822f030e516c5828b09144a3bac79792751546577a169c0f1089a0cfc0bb804b03be003c00a80f312e218344778791055a055405380a11bae0dbc5ab923d120e24243bd86c30b721664a0842ad867e11342138a0100ca078a087c1df001e03cc4b7895f12e625c44a480f1067e1134087860d11de0ab43ab879118fa2fec6738ca3199a3304aaa81bd0cba1a9c365872b154e2a9450e8daf0d2224cc09c8ad4855b043c19f800f0c1a23bc0ef801501e625c4078844d026e5774062842703c628043af965483c701a416986c3247904de0ef800f002a03cc4b8833f089a47a403480650d8646ea087c10f196628840788bf301e625cc63a81df195a25bc65b8971195e257c838800f12920cfc22681770eae3044a198c9b1eb21a9c057888b1c662ac42319490821f03cc4b8895f03be41c40078973129203c419f844d026e0ab40878c7718fa1d5c7ac80af014a38cc1b7846307a218846e18668821f113419f80f1001e04dc00a810f06da0dbc10795dd014a1e44500410f889a0cfc07880f312e225cc4af800f03be41c409b82ad02ee025c00b801512de25241fd83d1120e078c0878d0d08c605740578e1a855b252466a8cc9190a300c67386510eae3d6465580a50d4e0dbc79283d118ad04de079897112be077c007896f01e211341d3819f08c604dcae441df81e6257c01c419f801e005419f844d1c3602845c791e8826f41c404b8949067e0fec08783d106de2f0c10d8136821f50cc0878cbd17ee312c7e78620821f043c5fa8c9d23ce31220a6d02727122fe209bc33f286604dc65e8bf719a2332c6668621160a281c51286251d92034462583d127820db460a81f106361f541e1825c826f0cfc1fd810f17ea327466091e718920f441ca93c106da0dbc5058e6e821f18845828b0316122c2c5128a1d1e5e267c311862501a203f45f88ca71fa2328c9c48c452782303a07ed28b0d4e3e7c31686910e5617240a684f7037a279c5ff8db7241a14e2007c0f312de257c4b98971129203c419f844d01fa48f414e81df074e04dc1b6836f019257747248427117238cc40a8821103e0ab45058463001e067c24c8b3b156e182c27f8bc30e0e178410d826d047a178c0d18ce71982328c08783eb1999068e83881a32b92105c6628cd1194e0fae1f58620882f219c3ec89331942332c65f83eb96123cbc7cf41a3996e32ec3ec8cb0833f0a744a484ad2016069c0cf890511de182c27f8f9707d5067e0cf81a307d728840f2c1e320e250cc1f581e518ae32ac66489fd180507960f2826e87d72fdc6258fcf0e0109be64e8ca7188a3f44433817c83cb09bc8f3945e83c72fec0f18ce68347182c31d413781e6077c14e80fd247a25bc4af897312e22524078833f089a0e8c1f383d12586241c484813706e6463405995dd00ce019472484271172112440f82ad048e23bc3d9800f0c1613ec8ee81a3096d078e6598ca3189e479c66641a3a0e2232ca198b0513b62894ad688f72b1504de19f844d05ba282c10981a3026e078c4168e4883bf03cc19f844d03ca0dbc48481de83cb03f491e8859108a113419f8177053a20bc079896f12be25cc4b8894901e202ccaee8427117238cc500828f08c600643ae960d040e07941e889070f1212b438a8d610a0a069c3098d91059e0e146428cf119da3084916881d158a01621c2d555125a2c0c5838ac71ede20747278e64859f2fec6738cc119463334aaa865d0d4e1e820efc0f1089a0cfc0bb804b01fa48f4422829d105e03cc4b7895f12e625c44a4836f16ae0f4448382070f061de400788ef0c1613fca1990711a1a16541178e79289e55540c38fb928b62c14775927d0f5a161a099cbfb19c633347508c9081fb03cc4af80f1067e113448b803926ca03f40ef82cf001e04cc0c180f506de1d6c4838367a5d61e12099c00f019201ac1b791e90b7a241cb4040f382660a740794133889a248449185c105b20cfc00a80f521be01ac8e680a126a903d6032818323d103ce22689211246170416c833f26ca))))) (q (q (q (ReplayFast.packedGroup 6 0x478c05e8ddb154e162e47d85808a9325742a4458198722f9c6188e27184e152461440bdac5223ec5b78b25175a30d461c8be7186230bc7138c27185230dc3e385ef0d9a453c0a28aa91556276c7758f6f1e1e251488b80bd0ac2187229cc00f0a7254d22a4c5ef028914e614e800f088e1b2ca2a448b890a190c87e86fa890b20246fb4331853a003c57f8331088f23ec6174331801e2bfca2a800f15fe25cc7f785c1088e4e8c24583310d9654d2198caff0a720a74352800f12e636947f785c1088e4e8c231848b090a0fb4361817f09de0cc47658549160a54d42fb85988a93197451288fb2c523b2461e8c39223645b46168951126219cc5848c291e5e432a29ccaff001e563c57f829d001e25cc6d28fef0b82111c9d1846309160fb4361817f09de0cc47658fd321aa428c8388539160a15242c08a911aaa162c47b859911ca2d2c6784599926a058414d95548b1732646f38c948b03188c8e294531bce32622a4ccbb1bce32da29cc00f144a23ec288cc2924ba30b227ec17900d5114e1e892c9041a139419e800b1c6e0404229807689cb0cf41e8800b00fa069c124931289bf4b2419e94d309ae002c08f904289af1d5c6f787870b7e4b1a126c7df04a2281c3f2824d121619dc5fb804109ae31e41e189911db607c499c934889af19dc5fb87e504a23bac5178a0709a6312c9a483b32b1209840f8902f18c60dfc23d818119a9134e33b890b2c1a1f9419e831f277a4ce400580770f02114e31786350a05073e35a81ce849b1f942ad8251009a1f7c775824d19aa434c22983e31a46134c625833d063e137c26b821b073a0e6468a93d706da0dbc10387812af2182c2a490550c71135e3f283e3277a0c7c6668cd521a61e742919339040e1e0403b860b0a05134e66687df1579114e1268cd521a61f9466687df1dd6281c63c831b08a63bd4625445398f21f942ad8251009a114a126c7e50ab6094402687df140e229ca9f8c790636093462584539a620f445fb809103e24ce2126cc79199a09447758a2f140e0ddc11383ad104e53c412e833f0eb21e440f8860b0c1a48d403b824d2a450b7626b93c4828318f40a0863885131e9431e42678c920a2413383d305ba1834305807711da52c43f3960d27c6394c22983f6897b24843a3892488cf358c3a591b3123e16ec42d445388ae25e47058921168249146b142dd84ce192414486430c7a18e40d482dd29610f4e331955285bb1d5c3f383d284270b7410943d3882a3a52193c8ed24f50c363af888d061a29e2144c6490a8e099e1b88c011952198464b420599be332c3658cbe838b325c323865913c632e20cdcd650e4d048613c846680f312b422b8079282652c203cc079095a031c6eb94b081ff4fa43dc84d300e901e622b83df033612b403c8649097a115c1ef80ff26860dd4a09836f2a7a3fe4475833f1c161704aa28d6308a605fc33684ef09d23924193827904ce118c0e287b50cbe148c838812119e633bc669895109310486324812105124f8207fc4bd1682382a03cc3df01fe0cf411e93c127963fe49ea807901f608149db80c90f72223c1e98e4881ff12f4256845707be139427e87ef0fea1fa407f8687030e131c2e08e0a89fb12f422b83df1c1617045a0837506de54f422988eb27d205fc3da826709dd139622b83df03370d0c1b684ad0b1503fe22b83df01fe066c1b681ff00ee4fa4318419b91da0d04a6a40ff88ae0f7c07f81a70336139413c836d11da1e4a260c09f165512f625684bd0fd252c225ec97712ca115c1ef84bd098213f4718851111d60cf41a184b727d23c2403f8415161d144625691fd2961143e320921d0c7513f61ef88e911da18349a78d6b1c920322260c8450981134e0d58e5a897b12b468384bc838b071401644bd897a25e44bb8965129212b422b83df105e131c2698757269d134e7a9820d11d60cfc19e8343096e134c28a94c91e11134e47688eb0c9201fc20a854b1ece1ec433d90710932217428a8047051a0c2c9f09047160a2c1c5128f6f11e642446b288c0898f3924051885a898312b4a5844bd895a215ca5844b791d60d041a187a8895b1fcc03dc9731bf501e69eb93ca80ef01dc03d8079005912666798c01198e31546368cb90db63f3c81f44978cfa368a24ac887110a00b2249c75d042a2d82244c0f917f2192c658445198ce31f46278e8917f511264b585f488270f441f180f8837f2d1c5848f2f0db62c0c50e9079158e286c430847b08161a3c0df883510390be61e790b485e3213c45b424783ba091a151d53b18ea31cc36882a315522a945128daf11f62c64334892f25f6309a151cc730d4e54ec6408c7517da156c3688b7b16623e7c794872b03660a8c584892b05e20be442e90ff21f241943f882b90f6623ec613800f061b104c41642a397da31d4368953b18e61a9c39581b319023e7c2f38f29251a2ee45bd8b31150e27b447d8b190c4619a461380d1021213dc6f88d9b0c3a118c10d88f70a2227940078a5714b62c2c62c8a71136a015c2d1886f052a0c341794205840a0a8c11e8d131af6069c1ce854d27f1107e38284178e0600b2178c92b05e224ba1f5c7ff2d390e9e24589ce872b09d46fd42d38db6576a11cc97119ed06660f193930de206645a194d703cb581c30041e38dda375c36084511245077e36d94568347) (ReplayFast.packedGroup 6 0x36bc1ab8c23125624bc88d84631f0504d614e86a5001e0cc4022894912de257c48d8329185630e46188c2f184e30f4365840f154e2a9450e8daf06ae04d4611440f9de630a45da8efd17cd0ca647d80bd053a01144af896f12920cc43528b8317822ce46398c9f193a329c65586cb06520fc416b867722e2321c6b2902d249a1eec6508ca310ce29ac396892b036a06ec5838f6f0777438c72b4329993e0a7464e804512be32ac4b78ca7066231cc05e891b12921a941948bf10776327c0de86cb16722f045c1946b209e19cc2f685e7084a311423893030d762c2c06c899f1fc214e42674329853a32746398aa7154a28746d79303188a04d61a2923e817b0a74022891b12be2524198800f0d4a41c405e94332a6e0c0447d8c73193e327464d8bf11e4a06f409a8c44860350cc6158be7186230bc6138c2d23ce06f461181358e560d1419440bd853a01144af907112de2524198800f0d4a0fc405e8c2b187230c46178c27185a30f43228125260649cc3108c232236118c7f94125960a2c245128f2f0c4a478439580d11d4a30a205ec3f1053a01144af907112de252435280bd024a2e0447d8c9f194e326c6558c8724062e62092c125053a01144af896f12920cc435288fb07e241c46398c9d194e311464d8cab19460e942df82e50d762024024867f0436034409a91a12775049614e804512be41c44b783310d4a0d1446b8bb5024a23ec6398ca70b7e328a176c81520e232bc65d8c89284621dc22340bd853a01144af907112de0cc435280bd068a2ed447d82ec824b0fc409242ed98e6329c65285bf0dd2328a05ec29d008a257c838896f06621a9447d8c73193e32746538c45193632ac9818b091e5e47842364045801e0bb4a2a82ed053a1a940078331017a0c042078805046a094424592bd001e18a4a65829d001e453ca1988a70d4a23ec5f38c2f23ce037439c81bd187a2a545128e8513c22aa434181170e52156c24f8045186e269c53d85a70b3a17ca24fc84310fe248446e85f926d9122ea67830085db0a74352800f066202f4180840f100a08d41288c2b18e63114a6782ec88df2c1498142ed99360e9464f8bc1170650cc5f88fd11d9206f454a8a25121a27847488aa90d06045c92a82ed0e52156c02289a30b8e26d2207c805046a478c25c890d0c86103c6398c9f193a31145f88f8719563b5c981440f900a243432184b923c608d4a2a8629257a11bc47d840e88df54dc1ab8b091e5e1cac0de958e8603003c18080fd08de0f6c95e446f801e3edcaeb434b992a257463840fd860202f4198800f0d4a03f41a58fd323c6515447d8c351872389c61492051859111e65b8c7512ba3bca1beccb118f6336c66b895d24090d2e07e83010662003c352834b090a122ca2a835dab1e23ec5b78b25175a30d461c8e27184e30a42c0914f037a17bc3e388f715522aac5588ddd13b63bac7b7899f0ffe067c75a8c3711761e64787882f0a56248421584cb08de0df48dc894486970c0405e8331001e1a94a1994550696003cac7434ba9960a8e8a282a281fb0ddc18080bd06620a7400786a50f1e1fcc375890d07e2190c2c5868301fa111c1ae894112864de444b85b5034a127c1a5853d9e8e50fa24fc53d15421d842a088ed0f6a41ec13886c326da180c35e849d9c9224821aec49f093a00b444b835d26c204342ed85d7019e501c1388e170b25111e3f9888d1a5e288c3af8b5b0356094a151c8fb1e4a309a07ec29d07f654e4a9b844728aa0a8c1ab8b0516062c245128a1d1e5e1a44445912101fa188a2c5c6eb07e20c0405e8331001e1a9424285b32a7254dc2c584710c51162e4978b091e5e162a2d9c98b0aa6127c24e802c8aa7262c2a94301817a0cc414e86a518e6327c64e8ca72a2216dc18087f30dd624341ed83f1188a1a0ca358aa51b5e4c0c655898b172e154e4a193790e0a00b2180c29d017a0cc463995110b6e35946438ca7193e1a9465183010aa631142d985bf990e327464f8c9b214648347908e008b670a7405e833118e616dc64e8c9f0d4a478ca358aa51b5e4c0c6558e63172e250c4a08895083d154e14e8c9d07b62444321872715522a945128daf238a326c2a98463093624bc6554553868a4c9c1cd88ad0c5e01dc3b28ab68603328c1989511017a1a9418085b318890c0614e800f017a0cc463995111946154c231810f194e16dc64387c7193e2ce45e08c2b17061a94238846f1956250c4a085df2c36227c2da830123c649dc5f8823328d61b0c5548aab0b4a276c7758f6f0f321e5c4ce837d0a5602ec6c445b7993e1a947e992d5090a2fc4a198c451e4a326a2a9c10f194a329c64e86a50b6631142ce85528b67043c6538c9f25aa0f6c0658c871aca244405f86430f8e22ec56e87268aa730ac2a98bf12a4e575a2a9cc9f0d4a041c2a984851936168ea198f248aa7041c64f8b3917822e0c643946b0f8e2aa45558ab1145e3dbc4cf8553133a17ac7f080d90a7310e46c440bd86620a7400786a50d8a02f45c18c2b17822ce46398c9f193a1b2436586cd0d8e32ac64d893f12862e5c24291e30972262c731885d08c6321c5f88ca72a22328c65287c70a922aac5588f6f133e251421c8fe0817b1b14198829d001e1a9429c893f063a250c42e8307093e00b42e288971abe224c05e945511f641d205ec4850916)) (q (ReplayFast.packedGroup 6 0x7fe034884b01ee003c19e88ef0bb60f441db8c9f07b231cc62e8425027e009c931823519425444154839700ee184c0ff8b15064d0aa6425806912be39a475d882b055e224c7a393ed055103de42583b7193e0f64639800f18ba109409f806911d21d643b287671022328403b82352a220e5c4af8e691d76224c9ad80f700590e5e6538027193a328c65586cb08d653a43ec80fb072d1096425813f004e327465185c111d21d6465095d7001e0f641db8c5d18e6178440883d1046a10947f48fb3194e5444321895f03362884655846b10ce1f640be821b01a237922f0c84b0b821d64aeb83b7193e0f64639800f18ba328409f8027193a328c62295770bba28b45188a2f1436355458293031956257c7f48921181e10ac3e18ef5080a217414788288bbb311463988d3181e0f9c7d98bb50885170603380690b7e575c425800f2c32212c03380690b7e575c1db813f1946009c2e08fe907ce3ecc5da894912be25bc5109433064e32ac7ca826e8b8304fc03380690b7e575c2e0884b07b231cc0078c5d1942328c60787c30bba31149f288d31462355476e45dd87a238dc33f93388b83212c1db8c9f001e31741ec806700d216fc2ad8ca30b4a1eec4048803194e54442eb85db0b82003c42596188bb7006415745d798e6303c18d8b39178231149f2957711a60eb483f8a31145e10bc2188de3149a34dc131938926311706404802710220f44a699339014a2afc30945bf8ffa1a522ddc6f70059162e4f691c5193d15ee3d68eed24e507ae23183a3133504fe3af806900ce212c2c587e51fda1e1434a8787033e2174448888d0a2e16f47e6894912e632ac58b882b0af62494639807703d62db461583310dd2424c622821b074a04fa2c5d5d70af7212c1ec8c73001e31741db875f00d2019c15796191056209400a8341231a0a3c42e888d085632ac7c3846b21ae24b21eecef90f6a424ca6488de84bf006400a8f9d0f4e1e1a095c33d07ba42d4760825f025515664b890c08a7314e45a18cd48a7314e422b95348a73129c66486c70e26187c4b9829b0a72326480b8c21077a339c8e2852d0f9e2a4420c8d5513e6452c62b43bd8fca0ef46cb453992e61ff46fd953689cf005472992970bba2282263c7e71bde2cb43ab8973202e129c4778dfb22023d1c10844c1840e115c10789250d4a35043939071093f10748fe448b8f7a21a487688ba884f0cfc213446d9aae3bd220ec60d0c1601da1ddc21b1db50bde31186270d8e2e72000c71302e20bdc3f98dd300021a0a17bc3d11c0e3e64007949515065aaa081cc21187a003c6378c030cba1c4c081817107a205cc7038f99292a2a0c7984173990a0c6c0de865d114e1c4ca9c8cc920e21cac5538ab1143a267c3488b7107fa4e220b8ccbb001e1c4c0b84103987a229c3898173193200043f8857f0ce6151c02581030c6e1ec20b9cc3d02e60eec18841738cb217bc2ad88a70e2654e46428047180615245548aab140e3ebc7b79487187a321445387e50eae05cc61082cd07ce083442c828d05ee0cda0b9c31b0fbe39f4417817282e31d4c0b8907087771f94a4343ab8fbe321418d8cbb114e1c4ca9c85ef1f3e2aac7b788c31cfa20bc42e88171a8a33b21bec41d0d4e3322000d53710120f9c4878cab12e233544b983e71f6632ec007864506fa41c40008b81034e05c21bec3e71f6625cc0078809176a1d4c2949486841319fc024880928fa28ac00b8e7b00fe156416441a79d0215fc404833d27824f2c11e9043034e08242558029060e15ec3db427ba412337c66d90a9191d06ee01389490d4a2e0c5e08b39193a329c6438ca11946003c4b8897312be066c62e8c9f1aca31cc655886714d656d4583872d1ede06d40dd83ba833725c44af8c9f0d9632aa082c19b193d03d630f87f3100a1ffc00783e70c8624148da91b305ba47e486f818301ea05fc1ba83430d0609e413d812f09de03440828fe3034e250c4cb953920e257243128dc327f90b7635287f3100a1ffc30f845705ba42046658ca106fa323a16ec7f3135a3d94402861f11ee32746538c730d8e16fa0afc7f3100a1ffc48283e702be07548d983ab030d075633e89050c8609b40ea8d630d82117405188aa84db336c6478cd717f23364626852d1696037400641d58c3e009c33e890504da40e499089231c9247640ea85bb16a61b1447b8f8884db23dc30f8cab093e3e220afc7f3004e19f438987ff120a0f9c3218377067a00f416e904304da057c2368c8e85bb1fcc30f87ff120a00f419e8027100a1eec1f386431be20e74231826d289a476435f91b32b92555424f8935160a289477594ef2b79057e30f8447067a1fcc01388050ffe1eec00783e729c24c4c6cd820908c603440d38d63095604048d98081013e1c441b782dd16a6178c245815f093f1b6c4ca415f99ce057ca66448b8c3e106431295551b8911b63f98805120a187c0078643191a32546488c8b1886326433e86db10ce111c61995ab0fb205f410d80d11b35111e19e83e708ae3fe41b6827904da139c2608d9a807b20141f3840f0dea1bdca72803c881f0edc33e93052432250c9ad88930bb239240ea8b5300420d5e35f84c68653575c1948135001e30f41a6c95f26d50cc61a69300865304d4789829d06620ca4365800f185d0cc60078c268653003c61c840f154a) (ReplayFast.packedGroup 6 0x1e242c480468087010c06d80f71942575c00791d92366317449090df030e20bc42180f52a3e23ac09f40f581b6010c07b95d72366476486f817f0306248442681f101ea0f8c71484ef04f23aa207ac0db008603dcaeb91d91242210c6538ca1236a46cc0078c5d21be061c42681cb190e1f4c6b28183105e31cca8880f5181e38a473e83e915b62fc4503899081eb036c02180f72bae47644908843030e54446398ca7194246d48d9800f18ba437c42681cb190e1f4c64f818302ce20bc3528b3917822e0c1f386eb06de328c7548911067a03d4622957719363b145f886070a922aa45558a35145e3bac7b7876f07023a4c245850d05a303646c441cb994e060caeb82032a22072a101c18307c63fa471441cbabae32740cb8ca3193e31cc10184851d8a19cc6078e2917e2386418d83a3037a55dc0e585dc8407327c3528c9d2bae326c36385b71c520f441f48c450b462fc20cbcc9f0fe2440411f90f52cf237ec64d8bf1188a31cc3638f7c827f329c64f81832a3e0dd419e83e307ce0fa4622957718e654446078bf10faa0c6c9c48a4d149e28bc7b7844311a63d247498ca310ba45bc64340f78eb2211414d891f030a01ac16d82d12245036e021894912be25bc4b989711956329c63980f701b621744338ca30ebe1fc48b787b10a4604fcaeb886b108a080a09fcc9f19361b44007857f18ba50cc513916481b703dc4b88c9f12e631cc4b78ca712be32ac4a48b3917822e0c09f882f1a4a21140b38ca12bae003c62e8f51160a2c1c5858a2f1dd63dbc4cf85ab1e92009c6518c0f193a38143de848b07ce066c10d88bd21c63ecc1858d8919362ecc0da819701b62fc209fc0f712e631cc4b78ca712be32ac4b88949027e0cc401c8c5d1ea2109416e95d6866304fc3dd895f195625c44a48043193a066c49584250662575a212cb0b133e2c1451780f712e2327c4b78ca712e6257c00785570b5632843de8ca2827f03dc4b88c9f12e631cc4b78ca712be32ac4a4804316722f045c1813f0bce17b4212800f204631743528f51160a2c0c5838b0b145e3bac50e8f6f133e155c65085ab004e328c3e88c9d033641e4348814b029213dc6c4918907f116ae6558c7318ba11ac2bf8bf12712303c1f381a71f66110a2abc00f01ee1d643fe8a08884b25c407b8043084904fe07b897318e625bc653895f195625c44a48043027e1096aeb87fd0663080c43542dd985631cc2358f511616267c8b381ad2cf6303a101c759105658645b6936d026a44fa09fcc9f001e408c62e86a51ea22c1c5848f6f1e5e230c18d8c0f07ce3ecc64d904b0c8638aa07bc971193e25cc639896f194e257c65589490086321c6b2813f020a3284aeb87d3001e317407b8c9d0406408c19882dd0466428c42e81bb0402303a101c0f7193a257c655897318e6010c4b8813f020a575c0078c5d08d647644b78ca7190e32843e9875f1aca327c4a4882f122e0e5c42e8425181e39f456b8daf22ca27943628c9b282e16ac3048202884b2134007875f0fe62ddc8fc9192872f3c6c7a84331801e31744b88c9f12e631cc4b78ca712be32ac4a490230d4a0b7442e8f5104022c246078f2f0fe605148258dd317e219dc64d42dd9a821d7cb1392dd21e2080e7ac80768403499478c8f5081ef010c4b8813f020a080407b41058ebe1f947e6886b108a003c9b68925026a456a07bc19b12de25c46b28c87193e25cc6398ca712be32ac4a48ca12bae1f4c00791d918ba45945838b091ede3cbc08286a5124a20bc74988bb10da03da100c19b008604fc3af896f12e2359464f897318e6329c4af8cab12922ce45e08b830466428c0dd8c0f009a0c6c0ff87e51942575c0078d3118ba20348208c4516062c1c58583ad1de228747b7899f044641e47358d9f1186231443688391a4e346a0ffc3111d5e575a0ddc7f303d904fe4b789711aca321c64f897318e6329c4af8cab1292009c6518c9d10ce1f1c0cd8093125629ac6078b0716123dbc797899d117620bc07b864304661d44aeb81bb204503de6b28c87193e329c59c8bc11706041439790bf0d564442021c425027e009c64e8ca301ee575c0218c0f009e257c0498caa809f212c48f85bd009d024e64387cf129225bc4b989710336329c6b28c730636219c7b940438eb2321c42580430ffe327c3c28787033e3fb47e685050a2e08044b7885d00ee329c6b283310f8e024c64d40f7884a321c425813f004e327465185a516722f045c1800f07b20edc62e8c73193e03dc622957703fe303c1018cab1f0e1b2c8208b0516062c1c5848b0b1dd628747b78f2f20f20b744b78ca71aca1f1c4338e0f11860b0c5358fcb0a4e36244d481b5032e037c4c242dd87ce0edc48f84c512221a94321810484070f9c0078c5d2aee0edc64f8c73190e257c101891f1d5224847db8911194e5444352842b05ba288433b8bf10c0e06f4154d1f10a9107fe07b8c4510960edc64f83d918e6003c62e8425190e04fc0138c9d1946234c3e79367146228bc2968d55160a326c77a930310ba32ac75f895f083e340c4a040f790960edc1ec800f084a04fc0138c9d194601a4033833d01ee23bc0ff8c0f0552257c0048e692cf23aec152887f101d0aa664387cf067a0f4464f8c7318ba32ac7c3846b1bbe28a45828c9b02562fc41198327008206f41e181f10aad))) (q (q (ReplayFast.packedGroup 6 0x2660228ca30132022c0138c9d137e38ec0728c9e83271b6c49a4099811601146078ca300863294488890d07461eec3fb95d709720f4400783e3195631149f28c5d2162355c2ea408b808a009c64e8ca3008632940ef86770cde327c04584b919561b2c04c8d55160e3f1c0c98f8713e60f5caeb93bd067a4ce40ee887a8133077c3378c9f004e327404584b919561b2c0228c0f03aa321c33b8bf10082328c3e786430086329459c8bc11d323a3c29585270436064c5828b091616276c797899f039e31cc7c383c3037a045c08c872b01a202643528d9b179a4aa461590ef18b9073e4f985f507ae575c9de833d1ff2115c2478b41124e073c46a84ee8327010c2c28cab194a24d47e384631f0e4c4c4f995d68117077c0228c0f1946075464387cf00863294622808b216212e4655408b808a303c0ef867717e231141d98ca327ca075464380410cde327c3e78643114e2e0c5608ac31422372c74892cb04c609846a4838305ce0b042318193011611946fe8c5d19563b9420f894283bf07546438045181e009c64e8ca3193614b40ef8c451a42452c5f88ac10cfa162a0efc043194a009c64e8643193601146078ca303aa321c3e7852d03be32ac59c8bc1170607b464f86830d8e471483e8f3f151a2a443fb885d143a355465095d7090e09643cd834918ba31cc1108691106e39720f6c8a7071204a401686f70b5d075632188a7008a009c64e8ca30086329433c867f0ce6200c64f804b19361b1c07296790bea575c42781d519563a749ae85af1d3e46140c2875b0d8641342fc8df483ab327c5f88c73037a575c427892912aa4754b4585e318ba4aac38d40e597e210946074045808a575c072880512de3aa2072c1ed008a575c1f38ca11946009c0218ca701c202fc3de826b19560754072864301fa3ecc33f826f1935039602295d701c203920eacca712a625446398c9f1a4637ec33c81d484d70f9c65180271d523fa448881d5027a544413541d583aa19bc64d426b8c86321c6508ca70f7a02fc0878c9d194a327c6b2813d1b6a22ec1358c7283db0114aeb8ca1004e32746518043194a08d4653810f017e1ef407096791c323fa43218c8703da32ac01e8c9f1aca04f463995111b6a22ec135cc9b15c219dc7978bf10a9206f4345872e83db0114aeb823501c23fa470c96791946328465387bd008602fc07e895312a231cc64f8d470cde111a07ecc870086328c0878ca7004e3274652857b193619bc64f8d650d963bda070cca31942329c3de8043017e043caeb800f18ba009c64e8ca516722f045c1894912be25cc4b8819b195631ccada8c9f09ba3f542358397160a2c0c1898563143a2b1c6bf80e11cbd01160138c9d194601140658baf01fa329c11c897303d908e632189490cf225a43378c8719562c4464d41ed98e6010c65180fd021e329c0228baf0c86032c4a483db004e32746528c9f12be066c6558eb3160a2c245858a251e5e267c11c826b1332086c0f68c9b2b1605f416e80d11cfe31720f6cc9f0ffe009c64e8ca31e0207b46b28bf1037a16da135cc2b16722e0c3e3847328b201c45f842398196257c655894907b61ffc69d826b0a52170c643809f0f8e58ba07ec04512de032a022c23912fa03f411c896f1fa633d44278c450ffe009c64e8c73008a19e42fe891511ce09f40e6404597e2326c4b78c9f28661b1c9cb8f7d195631740228e9c847303f45da848b185603f465383a918e608e41f69511193e31141d280431946043c0138c9d194a2ce45e08b8317e250cc0de848512be066ca9b91db0d7611c458580d914a6267c21c859b099e10de2ce8d8884731ffc11c43ed891603f41d48c73185631140138c9d2a220fb41f88feb05ae08244af819b01a21aec65543ed891603f41d49511193e31146158c73074a329c0138c9d1946010c6528b3917822e0c5f881bd069a326c242895f033654dc77886bb08e2475411680d914a6179c2f68436869b1b1c9cb8f251efa32ac352834d18b90ea66538ca3004e0fb44b9919f07d63ecc7f58c9f286632ac64d895104dd03f624587ff1946010c6528c870a1a155c64d85a3021e373c64f823301fa25cc80b40fd98e6321c6518ca70f8e2fc40138c9d193e3594a8881bd0b6e32ac4af8bf118e6327c0de9511194e311461583a916722f045c180fd0a921cbc35286ab0d521b34364891f12463624417842b22bd03f6a888ca7188a2aac5588f6f133e22ec463882f18ba03f448f45b78d9647522d1cca30916321c2868c4518562fc41d4855719361ffc0138c9d0086329459c8bc1170625bc6d0897d0972492c64f8f8718e632ac2c286430d9606f428f84710d7647541168a5301b217942f48437886e10e469c455797e2321c6228043194a187c29686551c262a446aa8b4b194e213c4b7897d2496018437c86828a1b31143ff8ca307e245c464d852d0ffe0fc48b88c9b008640b47db81c3299e190c33e894912be31cc0878c9f1ce632aa245c7ff07ce063c106902d0a1a011c2458521825a0dd2286c3e7205a08343ff818f0092162406d878d11d6215c963448b841a0f9c02391d910ae1d5429085c285cb11c42aa82e510ba45bc64d4425a7ca31141d98331988a2fc464d87411dce1ce213cc6bd0a82180c2ec8a6083971d64b0c413f867e0aba07ac3e92741036e3ff818f205a) (ReplayFast.packedGroup 6 0x39464f937d0cfa32745f886db008203f449a8b0516063ebc5128ac70a121b8c31286e51afe035c14b82951a3903f623189b9101903965cc8f19218d02d66548043194a229c0228cab10c2001c05a95d7017e25cc0078b231d8a12b48808c5d193e303c6438f331b3e25448638ea715ae31146d79025137102d64538045195632a400387e513e2327c4a887570ed6010c652886116722f045c18973094e070c6d2910121aa17d464e83a3181e321c7998bf10466311436587df1d662c145838b09145e3ebc7b78a6f1e5e490c873859b04fe0aec3ed84f30a2501166548007008625ac04887570fca01142a9898b0d9d01160038ca9008a022a048c06d2bae04f45f183e308ae4c841ab83d8811725ac5a183bc808b01b464e8ca912d6001c94e87f1174243d40708449121e37ec64f83a32bae0cc43ab821b0f6a15cc6f790bb03c2131a003cca90086009c6518c9d008a022c04881d5193e001c05a8cab01c219cc33f80e509220772070c96b2a7e24343fe95d6816b075464f8ca3008a303c0458ca70f92009c64e8043194a2544365899927ca0f5c05a8f010ce6575c0708e18816b010c651808b021e32940228c0f194e075464f89510f92009c64e86cb1d662c1c7b7831713324f9464d8973008632944a886cb1d662c147758879238e166c5848f2f144a2ce45e08b831b1e50bc3218bf102fa0aec37280d707f1001e654809112e632a46518027193a01140458ca70086043c04881d5193e3ccc0038c87181e1f246528b3917822e0c4878911101e190c3b581ed1e1e34cc37991871e56148c295852704364f9486a93bd09a62fc42e18c2b00820efc05a8a57028e06cc0688131073a32ac476834712a201dc07e907b105e2d720d9c3bf022e04540d991a2828f2774540859b200502d64da89850366034c05a8147022e26cc4eb41ed9952022c0228ca3004e32746538043021e02440ea8c9f1e66001c487880f0ed624443218c87181e1f246528b3917822e0c55d8ac11586286c4ef8a1113da372c748859b238a326c86a8bf10082439c1bc92cb200613cc52b8a5b1472273447e83bf03da07cc1358115022e02d41aa81b3179a0982135c37716722f040688a551bda317420384350866015a0f9c9af225a08c20f6cc0f19462f045c18c451e3e352406c89af1369001e6438c0f0f92010c6528b3917060e8c1f783e307ae2fc411985f7185631149f2804106f252242938ac1158628446e58e910b3609841c1900303e6035400341d599460114607808b194e1f240218027193a32944bf81ed195609acaeb81e3233e321c0ea891123520e8c622880d2912355cb0241d59946190c0ea866f1582326c4f692fc84d725fc1f1826b0cf22442135c1ed1956009c64e8b2319361b6c0458ca71946010c6528c87178e56ec5f841ed808a022c4bf83951686575a048cca90116329c0228c0f1946010c6528c73012231149f29489075a2b0c7758e9115b602641bf88d31956118c62e81ed12d238d43a08be304b3078caeb41ed98e6328ca88895f04b207720cdc21b1a650246654808b18e602440cd9511193e328c0228c0f194e1f240218ca512be07b41778bf10096096456d8ae115c63bac797899f1e1e34cc32b93890a46086c21584632626248c9a889432bae1a94a3587030ce61ff41644259994e0c6c3e4810f194a016446180bf1aca08e633990f683db257c0cd8c9f008a303c0458ca70636328c3e48043021e009c64e8c9b0d8e07b462e81dd08c608e470c96790c863cfc2968c87285e1ff45f88ca1017e463c7c08f488473009c64e8c9f19361b1c6518045181e022c65387c90086043c6528b391782575c61586b3085a13b484d8f3f149a292c5128eeb143618948c384070322088604d8bd083bb257c0ee894283db126c18e81dd9282586c2ef85b48337022c02289692182024c0ef95d703ba066a0efd0c107a259e41db8a8f26721dfc40741dd993601146078bf10786328c0458ca70f92010c0138c9d194a2ce45e095d71856467464380411e5614b45e3865502b61b645608ac3142227b46e5856b0c4e3b6c06b84f51799024e4b48e350cde1bc4251891124320e3c6bd863e81230114607808b194e31cc6518043021e009c64e8ca51956254c0488adb160a01647598f51105e1b2c0ee40918116329c6398cab12a60114607831b19461f24021810f004e32746528b391706281c77586f30126024432181d5193e1b2c7598fd5160e2c2458588351ede3cbc4cf81df24ca2fc4a178c8683bf1b2c4a981bd23aa0aec23a938883ab19e43378f2a8123022c6538c7312a60114607831b19461f24021810f194a386448690892bae30ac3fe8bf1190e02441a981d5149e29247b78daf00b249947a8882f03bb327c37c8c5c83ab329c6398953181e0a848b3819b83c63172049c045181e022c6538c73063632ac4a98ca30f92010c6528eeb1e1e148c0ea808b01c2328c0228c0f194e1f24021810f004e3274652809303362de43fe8eb3272a2c1c2cb8f6f2a4907566518045181e022c65387c90086329477586f3144a31cc65589530636043c0138c9d16722e0c3218239193e1b2c0498eb31faa19fc3398b07161220d45f88c9b1ede3cbc15d86e509a9022e4b7808a8133303c62293e50bfd022e0458099039f38640e74099811602640e7d2672bad)) (q (ReplayFast.packedGroup 6 0x2e8464381a31222365c3f983a32bae303c5f180fd1c322fc432a8897188a010402f405b97424e4c33786f1021616cc4c5809303c9008e05a8cab00da32740228c731952001c01180bf1856257c486864300b6373c88085b30aa619dc64f8c871e6631742318bf1035a06f45258a5114363cbca6e872f0d1a152202dc0b5195602fc654895f000e575c3ab802300da011402180bb03c6033402d80d7063a10549a085b481af1d5c85d890f07e643d46868b270a96532202dcf4700b5033605f95d7016a32ac654895f0176078c64f8c9b00462434321806d193a0114639952701962fc41a68c448177326c6548023016a32ac05f895f121e0e8c615890d0c86575c0368c9d008a31cc0218ca516722f045c18c5d085a0334607952701962fc46228061088655dc0ad80dd1efa173c5198a2f13be293405d84c90b363622066c04518e602fc615842d193602d46558ca912be008c4868643000e575c3ab806d193a229c0218ca516722e0c128831b09da033483e901f17e202b40ad86c5082a00b437b84a30352327c34182a11d7a06f45258a5121762874797851920f21cbc5069065105e0a4c0fb89c4819b31cc615842d1952001c48795d70eae31141f9957716ca43d410d83dc817f008c05a8cab008a31cc654804301ae068c4b48be30c8619bc754967917e2326c6078c4501ba064c65080bf001e03342218c5c832732a40038023016a32ac06b89691d52303c5f18bf1034619e464380410fbe243c1d196790cde190c0228c730eae064c62e80610886148c51887b51bc60eea0c9c00f1951035e65480d7001e31720a3c757083a182cb4786732282151c44b82c881af008c05a8cab00da327402280071952035c0a38c8712be065a0a3cc73193e2fc40de85ef03a6051c5278a511ede3cbc39786c51d7e257c42e8ea9027a303a0a3cbf1028e257cb3c414798e655dc9c48d7281af008c05a8cab1952257c1bd4023816a32ac0368c9d008a31cc0038ca9008632943dd87f10fca1fcc6438ca12bae02fc607895f001e0c6c62e8339004621744318ebf0d8a03f464f8e930eda2b845718bf11e5e267c76290a3217e035c217829303f20b2a07ecca9016a32ac4af89411d7e06ac362800f18ba01146398be327e21bc45f8802d1936128432a8f7d1889008e6548043194a1eec00387e51942011463987f3181e575c0078c5d06720c6c05a8cab12be02fc3f88c8700da32745e08b831e922b6c56c8ae115c6281c5178ac71e5e267c2cd8d7f0b3e167414980d7193e2f8c5f883c30082264476d81f1043603f46229577070203540b6802281fb0f44a7040d7990e01b464e8b3917822e0c38985ef01ae326c851921b0d8e1aac75640d78aa63b14231938917e102d60228c73000e32a40218ca510c2254c05a8b071ede035c3f287f3194202fc7a48c0e81af02d4585899f160e3dbc5828a2f008a31cc4a98ca9008632944308929000e035c6e78c9f01fa3284aeb80bf001e16ac6438f330fa622ea07ecca9000e035c6e78c9f016a2c24797804518e6254c0218ca510c21d5c07e81bb17e2051c64386731b761c3c6e9821b0a3e31120a3c1bd12a6156c33385ef0a924adc39786a5083a1b14365869b193903f6654800701ae373c64f80b51616267c5838f6f160a28bc0228c7312a6010c6528861181e03f46228471075a4d1c2aa80d104363644643813d8fbe499207ec43b181e1d5c6e78c9f18e6254c49488a717e2195c9c4842b08c611ac62e800f156e0d14210841d0c162db415384e70e29035e05a8b0b133e2c14517804518e632a406b95d7185603f44b88dcd03c619f462e844322ce032c60740fd800e035caeb87571856326c05a8b0b133e2c145128a2f008a31cc4a98ca9008632944308929114e327c36880fd05ba317414e813d181e0c6c1dc81470a461504311862b088a190c359943301a223bc6228f470c2611c485d80a5099e15dc929414781ae30ac0228c73016a2c145178a252bae03f409e8c0f077232a40218ca510c2254c00382dd18ba0a7464e8c9f0eae2c2c4cf8929114e298478487b50bb2163c10d85150a320b94222936d188a23bc038861317e202bc8eb9388827b326c64f86d11952001c5da8bf128662f543118c450a46344a07ecc9b193e1b4400380d72bae1d5c61580b516123cbc5838f6f160a2894517804518e6254c6548043194a218459c8bc11706321c8518f331e9a4544311872f0a4606d43da894504361f7c6078d132666311206bcc9b016a2c2c4cf8b091e5e2c1c7b78b03158e2c14517804518e6254c6548043194a2184494800716722f045c18351001e035c62e8971193e1b442d58c8721463ccc7a691510e5e06d44a287d30fbe32844f58c0f0eae08c41668295105e207206bc37b2cf22fc45ea8c44816b011463989531952010c6528861000e3d447598c5d053a327436d86cb1936327c6e7800f0fca575a022c8a71952001c0218ca5008a32ac43080b51936035c3f280fd1732327c4bf85f5094e078c64e880d032503f6654800701ae1f9407e813187de070a07ecb05144a32a400380d70fca02d464d88a7008a32ac4b984a71b2e17d464e8643188a3f4458c40d7816a326c6548043194a229c0228cab10c2001c59c8bc117063284aeb80bf12e6003c1f18457095a37ec6918c5d271a303c3dd8643190e) (q (ReplayFast.packedGroup 6 0x24944548c5d085611a420489b5174626a20d6c7570a46159c327850519361e2c2a68207083a502a0adc00701fa303c1e28023194e1f7405f8cab00da32740308c9f12ae23fca5887572852056c3da87b30a4621740cb8207035a20bc3c284f92816107464d8cfb1d9e193a0d6c7dd12ae021475b8c8715b62894022419780da1d5c3c38def10ae375c27c91d90e2a502c0d485470c25056e0118ca701fa303c18d8007078a1f7405f8cab0962018464f895711fe52c43ab94290436056c62e81970f0e37bc41788571bae02148ec8c870a2a06a403b83412592090cace41a9868603141b941978046329c07e8c0f0636001c1e287dd00c2327c4ab88ff29621d5ca1481f1040e09745018de31a522bcc4648903188a33ec0c9c41d1f29056e47f833f23fa056c0f8820704ba10746f18cfb141d056e19f844d0eae1e1c5ab84d71bae031c0ba8d3e81fb02fc655806d09620184011800711fe52c43ab94290fd20b3410680b5108a03f411b815b18ba0cfc1568b57219257720adc007285223fca588023096202fc65587570fd202d407e821b059a215c1069391188a0ec46eb8167108a32944178f5300da32740308c9f16722f045c188c9145a28cc56389ed026e1ec427c80450e2904de42e88970f5e20742cd8e95052a0a4c2ce81891a7103f61068f530fd21d5c009940107ea226438a833723d902fe2588023194e001c0308c9f12ae23fca588757285224a44c182d92876317464e846b1bbe2c145838b0b1c823dbc4cf80fd022e303c3f480be822f255c3ee83c506362edc4818723099d042e16c884523660a6c0048185054903f642e8ec30c0901860118ca7000e23fca588757285201843f48c0f01fa10ac226845708ba117c62e8c731ac6375c4ac9039195611ac85b8a4b1492286c6d784051ea20a3c42e933f0c0903f600388ff296201843f48c0f0fce1eec0118ca70eae50a45a18c73078a25640668963195602b449286b71ac61b0439a8743193a083c3c58e25002e13ec27c8d0f0c72311464d847129e6346431040cd9242248c42c8d6280c3001c47f94b10eae50a405a8d6300c2303c166885723b23b6405fc007285223fca588757059a01e46398857041a4e4462283b10046329c4ac8845194a20bc655860508e21554928821b160a2c0c5178ac7268e207414780bf07ea12da05fc20d0eae43240f7849f1fa102ee062807680c3001ca1488ff29621d5c05a8d6300c22d0c63940b590b20ada030c023000e23fca58942900c2215c8ec80ad1db232aa056c00711fe52c44228ca5105e329c4ac87dd2852181475b8ad915ae2b1c6d7881d1ea224b4147953118b901860118007285240e491e8cab00873174492846b194e001c4ac842b216e292c5248a1b1b5e10147a8828f10ba20a43024023800e23fca58875728521f8c42782f110a2008c4ba8d63124e115c8ec8e3d0e35008e0038c9f004631cc4ad942911fe52c43ab82f1181e0f143f1884f0f0e081c0f88785008601846438afb1e762bac6d780ad04aa1ed442e8883092a086c655866b125a2fc42318034815b001ca1488ff29620bc46078c9f12b6321c1e28afb1e762bac6d78af315021f8419e8505109e148c27c856b00ee38940208e9d247a2fc46558c5d079e030c0768ddf27523efc64e4061800e50a4021833d193e008c639895b11fe52c43ab87e3109e1e1c103878510a20bc442985150d2a4cac64e8077018a3a7c1b78cab079e1b2c1338bf1009606f40308045144a2aa4582872b1bbe1a9491e8c5c80c30cf4062836f079e415c3da84950722054420e868514be2482022c5230a8e0182021c007193e008c639895b11fe52c4a1487570fc6213c3c3820705e2303c3c28851188a2384509852300861c6c424896110ba32ac238892d160a28947208045190e214c2a3865280c3193c64d404592b61f8433240438ae247d2011c00711fe52c467c9428800f32a40038023194e1fac4b792691d02010c4be8dbf0bea575c3ab884f0f0a1e1c022854f05f60cbc27082470422249c3da80190b7a15cc28d40458eae1fac427878712de17d46df897d130236845d08887048e0f72021cca9000e008c653804324d2190c74087eb008a38ec6d084972bae1d5c4278787015a08d413480610a46004a056c7570fd6213c3c38785092e25bc5d08da11c763a041f983dd04862c9c10884f905b60b5412a8927026e239a022c0070046329c6548e8124d225bc3f580452bae1d5c427854f05f61e1c16a82770665011665480070046329c0218c5d24d225bc3f584c506f6592c2a88c9d0972065c3414043a4d225bc3f5925f2552003c09a95d70eae213c2a78fef12420bec8104023800e32a44538045016a32ac01189492a2202b4021800f04b102b680f80ad00bf1bd42dd4043914e011401195111952317402f867d0c86001c05a8cab129231cc02d8c9b1742321c0368c9d0086329459c8bc11706311403084432aee181c2928a2d1466286c56389df13da166c05d8c2b085a537420282970526421a05dcca90086329405a8cab00da32740228c730046017c32188a72a2219f45f880071292016c64d8f7d0d8a3afc42e859b0dba3f445d08c8716722f045c18127076e303c4178041103a045c14b8295052606dc3b189a880bf32a400388a7008a02d4655802312925444639805b1936) (ReplayFast.packedGroup 6 0x3f6c05082fd16ae0e840f8820d188a303c18d841a8077018407e8163195601b464e800711fe52c43ac8ca5285200ec0f0842b23b216940d9844d18b906ce2038405052606ca0f0c00711fe52c43ac80231946043c6828ca700c203f40b18cab00da170c6399429124224944b18c9f03c2333c3c641e18046328c00388ff296250a40f8820d181e0c6c9d7841b17e231140eac0c3022f0f3c1b7403b80c231cc0038ca712b223fca5887590046328c0878d0501fa058c6558ca5285228ec51e8a1b1f5e3bac7208f6f149634cc10d81d5041a303c08b803b12c6327a0eacca712b201b43c685050012258c64f8117181e06dc8078c8715f635944ce856f061600fc14341b7999e24920d9c29716722f045c18156835b08346074163800e23fca588759194a23a46398023194650a459c8bc11706253c43881631c76358c6538d05247a408c492891f18ba1694215846b1ea2158c5818b071616286c7b7899f080a101c4de90b7052e04e4607820d201e321c3508527210e32720b1c0231946001c47f94b10eb232944388c73129e1d74474942916722f045c18057247a408c4928c5d0b4a10ac2358f511606286c2028407052e0a4c09c81570d4232720abc59f210d015e64f8023194632944388c73000e253c494942911e223fc59c8bc117061a946a08c9d0d9624ac5818a1b143a2b1c348859b02720ab462e846b20f2397c202881d085610bc490805713062b4c453883e81fb001c47f94b10eb232942e188e900c231cc0118ca3285201a4032820f08ba22ac811836d06e625241d180b30186028404f8bf101fa32ac2c2808512021f346828c0f12ea4a0c1968c9f188a06f42388a050aaa2c1410d89db050e00fc08c40fd80da258c3614085929232940428c9f1c761adc39a8743194e327431d8c9b26b236c45a340858d4a1c4c577954f0d850186011800711fe52c4a14845700c22d0c64f8cf9124224946538d051292259465580850eb2170c3ae8ca5012e03f4034820f26fe45341b68c4501420f7c26d91cf049d03f665280231946219c352800728522ce45e08b831a82327436592d1160a2c0c7758a1d158e3a64348859b09ee172c09c8a0118ba41e472f8149017f207441a83f8810b001c47f94b12852008c651806119f2329c22b892112ca32ac43389491a0a24945a18c9f016a472c3c28d41181e16f464e91350d962fc41e992d107923462030c00711fe52c45a18007285223fca58885910ae44d45f888450046328c427810f194e32944ea8dd7105e327c1e98957008a08343c18c0f0792240c5798aeb1b16012c78785231ede22ec2f185931ac901166538957194a115c9bf914d06da547c622817507be4c841279127011d008e00388ff296250a43ab8023194e018464f8957010a31cc22b80bf105e211403c88571bae21646528c0f0fba03f45798aeb1ede2a046d78163226a099c5f8804b035a06cc0db804500ee081c964937f229a547c0ba89232642136c6558e1b101a4942022c757194e327c4ab882f108a01e460787dd08ae215c6eb885901fa2bcc7b78a8111fe099c5f881b300962bac392931d018a1e0c7fc8053008a32749c3815703a701bc34f405380a6164a0dbc7570a2a150435e80538b2a52f434285d900a506ce6438f33008222ec2b6885d1fad06b603c8c0f108a32946eb882f0fce1dfc643951f218e4c846554163800e50a447f94b1010a31cc05f80790eae23b41a0833d068601dc0b192af0efa140a0b1c00711fe50a4a588061010a31cc22b80bf00f2375c0b18267067a31141a183410046329c64f895710ae216460787dd01fa2bac392852327d2326c7e8862682c70d041a18077067a0f840e380c706ea1dfc95793e90a821a048b040fd981e23fc07e83e1226a031c1a0833d06860dd462280770efe0ed4957890327d233ea05fc163000e23fca5880bf081a321ca14808518e6115c0118ca700c2327c3ab8af51e5e248449289650d4a4e1c6558f0d0d9632720b1c0072852008c6538061193e255c47f94b10eae0b3460787dd01fa021463980bf081a2bec48183b5188a3fe406180c7067a0f543c582071e66115c49089251f3225949c3841d195613040b19071154a2c046d782a51f9102fe0118ca7000e23fca589429010a31cc03080be82b7145c03b40fd91fe099c7468bf0817f1d5c1668c0f0fba115c64f895711fe248449289650b7a32ac05f87e70a2a02d43c3806b1a82081c0c18179193a01dc7fc86cb0686311489a8d6b076a099c26d89031c362bac5c98c5c817f16f435285050fba327c4ab8c871e662bec71284fb09f23e6462283b512062bcc57a8a811e5e439c786904b17e21b143658c9b07c232743209259049502160118ca7000e018464f895711fe52c43ab942916722f045c180bf195601b464e80fd181e1f741e2831b02b61f9c6438f3315f60214481882f15e62bac57a8f6f1bc62a043928f2f176e21740d687b9043609740f882c70f1614142b38d450ba23294419827f03661a9478687310d9a39da0d9c023194e018400388ff2962056c3f38f3301fa303c1e287dd193e255c57d890315e63dbc5db8c87010a217405f8cab105e1d5c6f1831b285201b464e8a8115d61c940d687b9043609740f8878b1a8a329440c827f106614142b385d1058e2bdc4cf8aed14362ce45e08b83247a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x256c030885d010a3d84087408598e61fec74e8961181e16e4471830b06662da40948c4480c3001c01f8c9f2852115c639895b00761eec0118ca311fe52c40308c8715f6021445387fb12c2303c1e28f3b15e635543cc87ad04364f9464d81291666105c2d74085800e00fc0308afb190e327ca14845718e6256c8ec85a5089a3174215802311fe00ec2ae8c9d0f76328c59c8bc11706329c4098d65010a3114abb83b112062bb45798a1b1ede355420382c30f2e3f2c2939086810b001ca1488ff296208340308c87007e327c22b8c7312b6117c6eb8023007615743dd8ca3079a02145f894e1078e086c6ff8f6c810b0f3469d820d0186170c7ca878b09f6184c58a807680c3001c01f8c9f2852115c639895b23b2169447f94b108be375c2268c5d085600ec3dd80231946156c40087f90a32303c65383c50636175c03083cf063e1e2c0f88085043635ba042c3cf078a23fc760839919f6118c71f890280c331cc60783c5193e256c47f83d3274e0a8201fc00711fe52c4a14803f0087026422e845f1bae078201fc023000e23fc01d855d193a1eec65194b128522ce45e08b831956018401f842b089a115c62e8c7308d6253c4968b0516062c2c7758a1b133e1e643cb8407080a052c0a482eb03b214dc64388010ff2303c85b8ca6807f32ac01d800711fe52c4a148043002231cc01f9283181e021442780ac810b24840039429007623fca588043002231cc01f837306da0f3caee8bf12506303c1d180231946018465587bb12ea329c05b86bf0d822d04052809f11de1d6404240b78636001c4a7802311fe157464e87bb194652c4a148b3917822e0c91e913f18ba32942358f510ac62c145838b0b1dd63dbc4cf86f30b362edc4de816d099e17249e4403f9956001c4a794290046328c03087bb11fe52c40f8820d0efe083c3c08c0f1ac60f1491e8927227e31744ba8ca508d63d4465388130ac62c145838b130636148c5038f6f0c86230c13285e3007e1642008c97907960db43bf820f0021010e00394290046328c0308cab11fe52c45a1804280c332ac4338e3b194d010e6228c7308e2001c4a788ff296233f401d87bb0046328ca148555125a4f94582820d100239041b6890307ca0dc201dc0231946001c47f94b128522ce45e0806118e600ec422884f10ae2754652810f194e47644ac8043013232ac0568c0f041a4e449638c4519fa0f945f88a0508e215545828563145e13dc2e58381248603546a9409992c60332021c00711fe52c401d884f0046328c422810f13aa01846398043016e317407e846309360264622838d27ca356207ec007285223fca5880b718ba0b640308c730076213c653895910ae47640118ca3108a043c6528859105e2abc7198ac7113a2b645ab8e4d035902de0308c73000e23fca58803b109e329c4ac942910ae47640118ca3108a043c65289d51bae20bc07e84632aee058c08b8bf1016e0f1c25992b91205045e063811682c70f4c17c8cfa81fb327c0308c73000e23fca58803b109e329c4ac942910ae47644228ca51bae20bc0118ca30132303c1e28059275e2b6c5f88a2f018e045cb024099808601b464e8c9f00c231cc00388ff296200ec4278ca712b2375c0b3942910ae47644228ca5004627546518b3917822e0c1069391258e311467e83e517e20f4c4818af315d63dbc6aa8d290b3a490414c4043800e50a447f94b10076215c8ec884f194e01846398023194632ac4c180ad05b2303c62e820d272211ac9638cfd16260f941e9403b80c231cc0118ca3000e23fca589429007602d48e58785181e1f3402181f3195603f464f805718ba113491e86a51a8216f464e806b0d96060c0bc8aef06de386c5f88463079e37cc777809880af001c0118ca318e650a447f94b12396303c05a81f301fa32ac1e287cd0f0e081c3c283fb08d63f3463980071956253c01188ff296250a402b952120462c1428c8e4115f6240a07ec9751ac61c6c49385fb23b1010e003942911fe52c401d91cb181e1e1405a806101fa32ac6398007285223fc00489831ac648f402140fd80c231cc003942911fe52c401d91cb181e329c18d83c50046328c3e68787040e07c43c280b503c2327c07e93af17e2058c62293e52d2a35220b1c06d1f2a0f3c20e84fb001603b430940fd800e50a447f94b1007602d40f0806d0046328c8e58c0f0f9a1e1c10381f10f0a018423180fd1f2a107427d861303ca02ac6528b2f074103f62318c73194e0c6c003802319461f3447f94b128523114abb841b18ba2174087844d247a38cc7f684fc80770184011800711fe52c4a1480fd02c632ac0f98d05000e50a447f94b100c203f40b18cab03e600ec23187590046328c0878ca718e607b4abb81b318b907ce74f8e9d12c247642de85b90f1a083438d41ed800e03f403081631956078447f94b10eb232942e1942903ca118c25184a1007600b474f8e9d12c222248ec85b911b9079664f8c73000e50a48c18bf103ca3a7430b86a50d8a2bba0f2c0072852460c63980231946329c05b842b033507866b19038816f31cc653895911fe2fc41e983c712062bcc57b8d55133e34cc150821b016d066e003895900da32740118ca3285223fc490892512c61a9464f81d517e20f4c1e38aef12061b1c5798c9b1aaa066c89c41b38b8611349698e331f1e) (ReplayFast.packedGroup 6 0x55e43528d4107a6187446c8a7f074236bc280403b867a0014479884f0036120c004896119e625248728ce519f2320c71d8cd300461e1c435875b26ae33ac7128871124a48f42158c6d08d63d44a498b05161603ec775899f0f3215a41d183cf177e3002011c00511e6213c00d848300122584679894921ca339467c8c831c76334c5cf8b5917ba15743b99033198e1c240db8ceb0d9610ac2268fc718da2c0c23590aa8037213c8728cf91c7600144798f3d0f1a020c3c58cd319ca1eec2ae87fb0ff233ac3ae9357198e1c2460f8c97003633ccaf086cb10e215ec4cc8cb90436089c62a8ec101f61a1ca08401b812e307c6728cf9190638ec6698b9f16b22f744278e9d12c23a7c16c88ab0856476463685b9000e3154094824906664fac47188890059001e23288d326ce28b45188a2f1436355454d8405064a1b3414b8536800b001c47f942929620014475801b1956008c653884f12c23a7c004835f0f15008e003942911fe52c400d8cab0086327c036800506820d0c03b833d188a23ac0118ca3114e1f144ab803b18e60ec401f820d00ae01cc41780a910022ca2054cc9f12ae229c57d8d65015101ce1068c9f23961e2c4008517190e2bec6b291d920461b0c48186a503062bd41ba8f2f07ca05145f8405790ba043c4228d17010500fe0039429000a0cf4622803b18e60ec419f8c5d2aee23fca58801b1956010c64f89570046328c3e28bc11706303c9f2960506364ebc5188a2f1d22378c6aa8a4d15ee3b6c77a8e6b0cca00bc43495968077001ca1488ff2962006c6558043193e255c0118ca30f8a229c002833d188a0cfc62e8b391706115c4b2932102162484652810f105e375c0b381832826303c1da948915762b0c7758ac71d222b6c04c960508f243ca00dc007285200141a0834300ee0cf4622833f18ba23b44758023194623fca588b39178224a4406801b194e34144a58867125a2c145818b07145e3bac5638f6f00e61e5c3cc8c0f0a4608b4106803f0f0e1e24435882f1bae145465288bd02ce321ca7480990bd600ec69a403f8046328c0039429000a0cf4622801b1a0a329c433833f101a252c4968b051dd61e6411687970a4631745178073181e2c247978b071ede2c0c50e892911da23fca588b39178215744008c9d190e53a401d8c731686327c57d8d650d96267485f82c320f234d201dc867129624b45828a2f09620ec43eb8b1301a2190c31e401b800e50a4002833d188a0cfc62e88eb0046328c47f94b1109e38ec1788cf900ae327c6078c730aba01cc64e8a2f08dd0016011800711fe52c4a14803b0f76157464e803f193e001465586cb129a006c226845718ba31cc8b28b051c8202fc65387fb0ff2303c57d9324817f008c00388ff0076157464e94290036113462e80051956115c639846b085600fc64f86cb129a45945818a1b080e052c0a484051616267c5828eeb0f76328ca588b3917822e0c43390b70f2e1e6460782eb03b2200429b8c86803700fc64f8007000a32ac4a6802311fe00ec2ae8c9d0d961eec65194b12852006c653886712562c145818eeb143a1e640428983017e31747cd93e5160204e4a8186a50d2102fe00388ff0036001401f9429296200ec04289830962008c65187bb1956329c4338c9f129a157464e86cb12562c1477587990f2e2c247978b03158e287450d88f516722f045c19079017e329489f86a50d223c340a4814b0b9613dc6438bcd1002303a05fc867016f166c04c80ad8b3a029669b847f1362291421f84070292018204cc83505262072030c9a91362422c4da8a45052a10fc20240458b361e5c3488e5f0292052c2e5859f017d006e003803f007623fca5887f915f6321c3fd8c0f193e0014655894d0046157464e942919f2234463986a5078a3cec5768aeb143a36bc6ef923f18b9001601d800711fe52c4a148061010a2584030803f193e008c00388ff0076157464e87bb194652c4a148b3917822e0c6538957008a31cc002820d250620041b68c4519fa321c57d83e512062fc45798af5037a3dbc6aa8f2f0036152436486cd0d4a1aac14c913f19490016003942911fe52c4011803b007e327c030804518e6329c2ae8ca3181e204c0028c4527ca0c6c04c8925014a1b0c28c80ad06da0dcc3c5817b07ed02b6653831b0f7607c43ba841b10ba209408740a5800e0ed401d87bb0046328ca14951f02f207c412e8a031a52234c6a48c5d08c6386a04cc8571bae1dfcad240859242248c6eb877f2a3d01164b2810b1242215c6eb877f0089001601d8023000e23fc4098ca700c200fc65194b12852021404c8c7307963fe42488965000a39d408d84e88133303c01f8c9f000e255c030803b0f7623fca589429078a0c6c04c882f1bae22f408b8adb07a63de204ccc0f00c2001c01f8c9f004623fc01d855d193a1eeca589429124a1a9404c86c30a3202941b68d0f01060f3c6528bf10336118c9d740a5981e001c1e2803f193e255c01188ff0076157464e87bb194652c4a148b39178207c43ba82071f2a107464d8cfb2b661b1c5768af315d62bd479f8a1d1bc635543928f2f0d22461c17485d30c5a088204cc6a50f76547c08b8775040e2fc47ca841d20e62bba042c85d1e72043a030c007007e327c01d8023194623fca5894290856113422b845d08be476462e8c731bae)) (q (ReplayFast.packedGroup 6 0x27c678809b017e54ec640805722ca06f43538b05161233145128f2f0e5e178c06092c307a23bfc84840c18eae58347808f7b1f2a424205fc3e32719026e003800511e633bc47d8c3900a22ffc32e809f19e2003c63588f719b6338c0138cc50d4e026c02b8a2508ae25cc58296790b3211ec629409f801e31ac4af890d2cf237ec3398c5319023df465b409b97fe1c4c0078c6b19e2015c1f189731e0259e48484057aa76320476b916480a31c4c003800511f630e44798cef001e31ac47b8cdb00a225244b9895f190233c48b28b05145e289402b8311196e1914312862301a25a242918311196e0fa4964895f12e6003ca2987571c0629843da80b5060a0cdc7e68f0900fe12ac6f88d0d059a083414689190a41015e3f287fd0ffe338c64a876924ba04ac65b4051800a23ec0038c3911e633bc1f48713001e31ac5ec8b5511ee336ca1d810b1d8a3fac6628ce9214632dc64a86a71f6e0dec60e87bb0fca338ca29925d1e822a345488873143a3554348879b0292052c2cf8bcc800f001447b88f3000e3374aeb964b12de015c6658051100633d45109081013647945fc409b8c8a23dc4798cdd12de59e4626800f18ca592c65f81070e7212242098a252d3a02fc7408b0519be1fb47454051800a23dcaeb88f319ba592c02b86ff1996003c4b78c8f0cb2026c262809f097219dc66f820517f202f46df83e308ae248422b805110aa235439d8e28817f210c1ec40bd98f653b44aa8692813f001447b88f319ba25bcaeb84c5182e026c02b8ccb191e1964b2586ff001e319465f8bcf17222d2447d8a210d06420408383e906f63a043dd8cd72bea3d042968a8d1522376c50e8d550d2241e43cd81490296173411289b5179a272427a80c10c39026e00288f700ae332c64795d711e633744b781cf12de120466b8c4d001e3194b258cbf098a348c4df8c1718f61c5c5fc8a2f1a422c1465893030972337a02bce3b2bad001e00288f311f6001c61d809b00ae25bc800409b800a23cc47d8c3b22f61fdc4b7884f013633d404f80bf017a146405489150bfa039c13e88e6817b25bc67a87f7109e3cf4105890d12fa247c4908679017a061423040bf909e001447988fb187625bc04d809f19ea1fdc02580e7017e3cf43c2875d21b9039e3fb896f233e17f433c81cc817f026c28c800511f623cc61d896f22f6213c054c91f214e248204fc7f70eae439420684811742160c2b9854f11ba1ed409082d504be084204dc00511f623cc61d80578fee25bc427891f1242015c6f484590b7a16e479e878525321d741084057909e25bc490891f0fee015c92f844f26da04d441d4057909e25bc48f81850fee2c342308a0d05b61d6c7128f3c807f355c6a4403b9682005c04f95992ad1008e1e18041222e1bcc00f8bcd0b52052c21782930805007e0d8814902321864348401ba10e26a486281da800f213c003896f0fee120c39b4007909e00144798023000e33943ab8f42800f0014479801b040e083460f8023007633ac67c8c83041e07c471d884f0f1e001c3ba935703e633ccaf0803f10e23504492923d06ca31b400f8f51277a2c1451795f8800f1e3c00288f30036081c1068c1f004600ec6758cf9190638ec6698b9f16b22f7410781f1109e1e143dd855d0ff2331c3848c97007e3a744b08e9f05b210ac8ec8c6d0b72015cafc8c55145a11940038a1b0296101a02bc6591f2a04a420e83331972238c363885d1e8100fe00288f3190633ccaf0805680771d6408590330505008e00d800511e61dec0118ce5007e21f401d403f800a23cc4278cf9041e1e040f98cf3001225243bd820d183e320c1038e3b19d600fc62a84d900e63504492902306be145c03b861123f901ce1d6800511e6334c5cf8b5917ba331c38486cb26062c145818a2f143a4da46fe83810d22088c0c8809b0b3e167468e403f800a23cc679850519a623ec1bb8f991ef613ec20e8cc70e1201dc65c959f19f6025c05782ad18da377c1958b051612376c50e8a251e5e187483c8b190c5a1cac08480e680470014479884f19f2006c107878103e633cc00489490ef6083460f8c831c76334c10381f10f1e008c19e803f00ae35047df923d003d015e00288f319d6334c5cf8b5917ba331c38486cb1f8e2c0c50d8a1d0d22166c2cf859d02720ab4636846b1cbe052c0a48405179a10bc0ed8156807f1dec107884f00762204b0c833d089a48f48d684230b7a13f201dc84f1049008e3c78cf31906315426c8227075a37f42aa8a2f10e22c146759303198e472409d401b99f238ec427800511e6439400d850509060024672894912c233cc01d8c5509b2008c49286a5108233ac4388da7160a34f4775803f0f0e23ac9ab83730166030c1e9861c807f1eec3fd9028804733e400288f3109e006c0048961090600ec26c8cf312924394672842b089a476448d8c6d0b4a145c01f802306820d0c03b403f91e62e7c5ac8bdd0f0e21ac4748ceb1b4e2c0c50d8407080a04e414b82930d42055c663403b800a23cc427801b090600244b08cf3129243946728cf9190638ec19e803f192e00ec01187cf0f0e307c3ae875b26ae4a0c69d844d2af2030c636868708d65044aaf403f867a213c241800912c233cc4a490e519ca141471d87f9201e14543c3886b0a520db41b98925036e1d7467583cf0166) (ReplayFast.packedGroup 6 0x129c0858a7d20e232d4759886101532c0c50d8a1d158e41e405b409f8b3602b2019c00f18be000423d800700a232bc4a88bf3286624a4453800518ea00cc01393fd20e232b458486a71e5e222a019c00f18be11ec3ab87e500663d7c65a4033875e06f44a8886124a21554585821b133e4e242678c1106160f9c6de400180a2003c00388a7000a00045c38b3d197632bc62f806d12be32b4085809f0d4e32d46088033188e02a41bd8dfb121e24345f994330d0631d41d181bd12ba119418d84cf149a292c5288a2f158e3cbcac88e871192222c3988757032a086c11180b51eea16fc42e816701324192054cc4712be027c6088cb50fca09d40ee963318ea118c1d6927e8067000465d895f013e30440858cb500da043c656800f18be01446578b3d178a2e1c00388a707a20cf4b3c8e190f761f943fe8275010a32cc0ee800b2c661a0c6448c750856476423180ed0bde257418d85a500ee230c2788adb15b23bac50d8ac7230e101c006c099210d00060288007000a23ec00687570fca00cc1e8833d155a1accb3c81c312be335405481030d4a1a9c0008cc881530cf43f28757155a59e44af8c2107a2070c1bb8071240e0eac664860f1f2900ce00687e50eae01440038005006625cc4af8cd5289205c41f49689259232640468c211a1a0eac66484111ef613e40ae408d8eae08341668dd712324ffa019c00d0fca0144007943b06f637ec01990710ea500ce3ab87e5016a365c028837b0d0616fc22f8067121e0e8c6fd8127047e042ca1d800f000e02a4491882f0d4a043c6868523032e03bc019885d0f662504181824680670bdc54a89e1163a3a445468ac7143a023423189430d8a046c019904882372dcc5d88c3f18923dfc628403381ba0e0c01980fd1772316463f8f7f18ed03f64ae8f2481df2fdc55a8c4b14660374077408d81fa0bdc54a808d1d22257408d410f9e8e1c2a046ca8d15222a545128a1d158e3dbc4f08e91133e2aa458e808d021e046e5f68d4b1881043e18d93891182133c5b38beb17fa2fd438c8f7e81fb30246058c130d8e3ed2006c051001e001c4538005001a03f4085810f03ba027c1ca80f31b723afc0d585b4821f003c66a94490a7203c4a93817081fb009c4a4897312be3354a248ce706fa05c4b448c98801b009c0288007114e00343ff820d019614a4435895f01fa32643e38ce6801b001c4538005001a25cc1ca8538801b0ddc0138051001e001c002800d1292257c6378cd518423324673837d0d4e481c0b98c02801b0144359833d07a2009c0078007114e042cb3c87bb0ffa0c7c07e81dd1f2a02142318f470856117c0058dd701a2247c352811b001a04846618c130252043a006cd71199a342c296800c825317bc0908cc10a5a217c1bc825723bd048645385d3152228946aa8aa9241a537a08dcb35177a2dfc62d8c8d1916324c36391ff0ba5043e0878c7f18ee31f463c885f0a5a37aa087c31b021e14b43138a91152a35544cf8b4b1f421322087d66d19823334264917f243503f6838841881cf36cc5f0405792a63d42028c971076e033422f8dd6800f001447b88f311f6001c6778c3919b6003c635805119a2202c4b88043198a042c6788057196e1b6c073969b2cf22ffc629864b1efa01ec64040e7996e1eec3f287fd1276516a02bc04319e225c4085800f1b9e2c8c33787bb0fca1ffc70c8ce30ed2555460e846d18a50146002800711ee336c47d8c3911e633bc389805101ce331436586c700ae33c465b895f1d89039e362806d004e50f43ab87e50c1202d453a405780ae1b14389800f0d961b1c6788cb712be3afc085809b013f1ffc754409b92860c1c025809b07a203cc7bb889f0eae1f940a3870b1eb208ea04dc3072c1a243c20e87e52c3603f425240578e260f8c22b8973094e33143658cf126420fac10b83d880a3001c00288fb187223cc677800f18d623dc66d805117fe197404d87bb0fca1ff43ff8ce3004e307466286a701ce015c4b98275021633c4a2d8ce91222134c629822708f60ecc8588d570a39015e028800511ee001c66d88fb187223cc6778bff0cba026c3f28027198a1a9c073960d0ffa32543ff8c1d0082338c3dd8713001e31ac6408057037a0f0c678895f1222042c3418ce9083a027c07ec31f1f29027e6408c1d17362f645aa8c532afa027cb0940e78ffa32543ff8c1d00821f9467187bb001e31ac5cd8bd916aa0e8c48383e307a2042c6408c532afa584c67481bd013f089c07e409b800a001c0288bff0cba23ec61c88f319de003c6358b9b17b22d5447b8cdb013632547e68ce9013e338c0138cc50d4e039c1d183e307a20f9c6408c532afa30741179613037a089c02080fd946228cc5178de31e5e2a6c13184bf0e55039e0e1890f00ae257c678409f800a23dc0038cdb11f630e44798cef001e026c7e6805117fe19743898c6b0eae027cb0681c31226243c341895f083a33c402b86a50d4e331414f92c50d3a3d6410c409f800a23dc0038cdb0eae23cc67780510136011c64a8bff0cba1c4c47d8c39001e31ac1d183e307a20f9c6408c53183a3df40208cb7013e051c38580c19eb24fa4686409f990206f432e871311f630e44798cef001e31ac678953900ae459430c8b0513b6046204dc005000e01445ff865d0e2623ec61c88f319de003c63588f719b6))) (q (q (ReplayFast.packedGroup 6 0x1a9c8568ac081771eec00380b70062310205bc31b014a089c6a48a31145e35545268d3315fa133a052cb63189100fe3ff87e5199a319c5fd909918fa330460c920f037a4e243538fa48063001c00288f718fe433c605803f291d007e000847d000210743f280270ffe1ff43dd861f001e001c00286fb00621d643ad87710eea0c7cb07940900ee55e41ec842b23b202cc04b94110b4a241448f86a5006659a40798f050c821b14382802d05c6007c7d0966d00762d145e58b8d1d06318c6468c15197a093454d403b90be229c4ae834b17da31045988b7b177231646058c77291e17bc02083b3044e2aec1bc9249143a2b1c29580d920f2026469c401f800a1bec013800f000e00ec00f8b4d172a2f4c6668c6719820094775920f1535007e003800f0076001437d885f010e4e740078007000a007c5608ac31e5e3a447798322810f318c62c8beb1812316c6d98b4e807756fc6344025969a2f4c6278bfb192233846608c1915462864075401f804e003c003801f03a2285200fc007003e49f4621401f8f2e1e6400380051de6149c2958aa9154e2aac69e89db143a3dbc30e9199004a158401d8c091816301c5f28c131b66007c6a9403b827a3bd46204033800e229c4949539132e0292018c001083a1f9401387ff0ffa1eec0078007114e021c477834300ee02dc062894912be24140198997006202ec01d86a5014a0aac14440a5800e229c00295550e9e2c145838b09145e3bac7b78f2f104e0c8c50a8ef3014a3bd43d540bba3b20d7c48c80ba80770dd43bf89248063107400388a701660d8401d913f006255543a780d1160a2c1c31e8a2f1dd63dbc29188270f2e2852062c34301b603141b08b41124503161ba80c508be375c48f40db8efe0d7c49040c586ea476401080bb8a2e1e2a05bc45712e6382c1ec8b410efe0dd2055c8a72a5a411a052c007000a30646098c0d0d9642a2043c193000101566308c77191608046094033aa721ffc3fe87e51806332466a8bdb190900c600286fb000e229caaa80310d8a18e4291803313ba275c6aa8daf0f2e568c3a74033953e1b2c5594031800e229caaa80050df6569c5828b071612276c7b78f2f153e2acc50a86a721521cac3d18c70800300cc1e8833d0062583400087e50ffe0c7c272800b020202ac477400180660f44018960d00a2015419e8001000e229cb3c8e370d0614a426f804b041e02942df806708be0dbc04380c50f0601dc13c8452814b24a400388a72a721acc00287570eb2009caaa800b20e224ac0688b05161228947978625111632bc3538cac810f1e142df8515017500c6028803300aa0f4401892c9010e031c0618dd700ee1d6c05a87850a2e01aa043c3d1259259e4038833d1a760dbc0268919010e002c6f8812f033a22ca043c0ed042a0d9c03b4031806601c4000892900a2001c45380552a721acc19e83d1001e00143dd87e50ffe009c83880a51da6002c27280d109c62474482810b2b4e55545828b0716123ebc5128eeb1ede3cbc043927500621894a6f8a15167a32245208796814b003c028800100660f44359805500e21f943ff8027014a117c6eb91d9063e0dac061878b0a2e043c03b40a5925241c418f8007114e54e419e800506da0754120820f040e01dc00580d1124a176c35295a7160a289431282ed1a55015619e83d108ae25cc2fa8ff91b1e405c1b687e50ffa081cb288682806700cc1f4805508ae25cc03d82411241015602a80332d1200044948051000e229ca9c8c7518f231c400286450da224a4007899713ca2c1451286230a462c2479783e9000e23dc7798f4f0d4e31f48678c77259250ec0468d0c80ab0004494800f132e014400388a72a72001402a802727fa41c45828b09145e289479780a50ffa1ffc85195df24ea57a41918ef30d4e304c4698cc0814b01440008929000e229ca9c800f132e4ff45838f6f160a3bac5128a2f004e41c401983e9014a5a247e692752aaa02dc10695270ea2063c096940906ea24643aa40b7800e229c1178323142a3d042c340a587d2190c489405580660fa4000892900a2003c00387570fca15fc05a837b2592428c7e6808d1a1a148c02a86c520e235047bd869a80ab24a4453953920822c145838a251ede188c6578c89196a3044430813c806700044948051001e001c453800511e650cc01980a52a72265c05b86d113ca2c145848b0b144a3cbc4cf8031222619a4311928d2516560c02a852301b61d5c3f28a610f6a02d410d8305066e039c7788be90dca06f46a1842881cf1f941d18db31c0608347a9828d0b121a0a06dc0010066001c00780512866029405b86d11252229ca9c899713ca2c1451286230e6619a4517802708a227642968be917de039c3fe83e7041a3fa480780db11d605da05bc929132e229ca9c8c79156a318c0778a2f0a462c149fe805710ba2982052c03300a250cc0008929001e001c45383e308ae25cc253810b20e202941908bf71896318c23d80ad9b8a3b22052c92920e212c4a198007114e001447988fb12a2411c5828b031612289450d8a1d158e3cbc018911305ee1ccc946958300aa2e7429186a720f23e7c39585e7035e13a495d8a612aaa02b46288099014902b64a88ec92266397c0df4033800224a4028800f000e001447d8b87178a2cf46578c5f188e254401984b112e6) (ReplayFast.packedGroup 6 0x30ba009c001000a23ec027808b03c630940658c230ffe067c616803317ce192c00388a703463edc80b86790746309c07994591efa119436284a91d7e250c2918db9002635f43ab82690e2a1e2400b84fb1f09022e00288fb000230b40198be7009e032c61180dd0ffe067c61b864b000e229c6188051187a01b46179075202e1a9c15140518abe2e62027c00511f60004616803317ce192c00388a7129225cc4b8895f184e30c461e81bd23ce1b44611804f004e446c61789d1125500ce000800511f600cc60287ff013630c4a93895f187a0144045409b92e25a62045c00511f630b40138c2f0db6001c453911b186a0fc4389864512a205f47a780d128b208244b98fd280a3001447d8001187a00cc60283f10ffe30b400388a70eae2e04375924d038625244b88643184e30c4368804f1846263c5828125144a1a943538623185e148c01c8a7714c20d647e695eb0d35013e3ab87ff155a344c1a28523144e4f9a019c107000a23ec0008c2d000e09440198c23171215640388c31214651642f787df009e30f44a886d11e9e30d43ab87e507ba070c1218c27164e42ec18d84f91f2e21747b9404f800a23ec0008033184601c42ac90a31862094400388a700da257c83a907d0fca30d4943804d809e03da019c251000a23ec0008c2d000e0ddc01994590fbe013461e806d12be014461a87570fca0f7404580d703ce14f2028c8fb00da30bc4af8c2d0a5a452c56089ed0a2247143628c311d7e250c6c3885d03d501360038001000a23ec616803328b21f7c453804d186a009c88d82d3185d013600288fb000230b40198251000e1d5c3f283dd0436013433e8c310da2593c0988c26809b1f940008007000a23ec7018dcd07460fbc6188c270da23bc2019c001000e001447d87fd0cfe00fc61e80330eae1a5c5c08dcd184e0e8c6188645131e1b445828ef1144a086c768403384a2001c00288fb186a1f24019403f92be4002019c00511f6009c6178c3506ee001c453911b0db6570c6aa8b071256476c4a88c27212e30c2012c5ef0fbe191c5cc8b05160e2c245128f6f1e5e189413f872f22a257ea00fd2471de50006003800f0002009401f87bb0fca1ffc00f8027009a0fa47628677129225cc4b8895f1a6200cc028913f01360a2c152409b818e44ba028c759108a265c453842b2b8e2094415885d051e1d345828b03160e28bc50d8f6f104e10142d08c58807f00940008007114e0c44023807b007e0f44028820d25061174043405180a200fc19e83d10002009400c841d277a002c10a8f9480a300fc0008025003210747cc403f800201ec0128019083a0c440238007114e00fc0288757016a0304043c20d23dd01460008311004a01ec01f890f12be011c0078fcd1b9e009c2618032804b00040078007114e1ff4b448f010ce6373c1d183e325860f441f380251292257c028805500fe148c2a1853f27ea021c3c8809b01a218ec38681a52816124c4dd812302a20da46eb81b70f19026e4cb8007114e001407895550e9e2c145848b0b145e3bac797899f104e1f5c5f487ab189e31041c38796810f265c4a48007114e23a420e820710d6403c3c3878906e603c44178505016655543a782cf160a0e14775828f1aea1e7a03fc315059218e431f807f2689015633987fd1dfe151c8a085d90591014678083d10ce65a243fe800f004e0ffc3ab816f273500fe1f3801f0002006420e8051007e009a028c001003e006420e8dcf001e3f34012895f07ce00cc01fc757018100c62a6940a804b0f9c1d18001003e373c0078007114e50ec085890d0c8619cc0128757045e02ec01980310d8a00fc7d0966d12ba0d2c42f8bed18822cc45bd8bb918b2302c63b948f0bde01041138abb15860de450e8ac71d2214ac83c80990b360dfc69b9414807f001c453800f07ce2434339822f1b9e02ec32183a3007e01446338c7d241e04cc8bf81fa80a3001c0028087016e031201fc007000a2dac5d48b211812302c60c8be51836304c42f81bd0d4e00ee3958aa9154e3bac50e8ac720f20112012c001003e24343398019083a0d6c0124033800e229ca9c8005045e02eca37955500661a9c02a40258002007c486867300321074321810b28760f9c1d18dcf001e001c45387870e2a1e2441788570a0a13e48ec8d0d045e02ec49186a5006659a401886c5004a3e84b36895d0696217c5f68b3116f62ee462c8c0b18ee17bc4e38a6521cd009600388a7045e02ec002803b004a021c9078c668077313c6248b631881009600388a7045e00140128a31146635547978aa28063042c007809b1d7d009600388a7045e187c002832307020dfc2f780d10c821b143938aa915563ebc7758f6f0ace00943ca88ba803300643ae968e803f007c3ae8341040e5834483808508be375c004878a803f1f9401387ff0ffa1eec0078007114e001400f83a3120e0f8c1e8810b00a21bec01f95391f4259b405d895d06962fb46208c59181631dca4780310bde11dc560846314224d442cd90e70c3600ea05dc8271aae53c201fc0050ffa1bec3f280270ffe1eec003803f010e02ec5b58ba91642302c6038c1517ca306c6098c0d10be1a9c2f78145155228bc77583811e1e3f2c052c32501b2035429b408788c6265c74189430d8a0314052846518c21a9c04340c598e231fc63b948f0bde)) (q (ReplayFast.packedGroup 6 0x549c0cc8d97184e5164602804d1862389c61a8eb5045e04f455c95c280270034000800511f60074748801317ce19dc3a88c0529f2309c0198c3112e2078c2ac8d97184a308c4698c348067001c00288fb000230f44a88033160e3dbc01c800d003a004c5f386770ea23014748813d28b201c48bb8c23074611c49a385551a92034410d8d91186900ce01c800d000a23ec000801d00262f9c33b8c3d000e00dc6188951006624b470183ef171211c461340378072001447d8001003a004c5f38c3d001a001c4b881e321aa00da01cc00d000a23ec000801d00262f9c33b8751187a001c453911922361d643f281fe803b001447d8001187a001c4538b0b003a30c4019803910ba44647f681048073001c00288fb000230f400e8c3112a22c2c49586cb185e00e42538037984a015c6134033800e2544453800511f6009c88d9315185d00765858ac3001a000400388a7000a23ec4b881e31b9e19bc61287bb0fca1ffc4888c352236570c02b83d7184d004e00288fb000230f400680071d22004c4a4895312a2309c618901703c6373c3378c05184a1f944888d8f186a0e8c84e8c228027267c011800511f6000461e800d000e004c362801d18621b2c61780270c1202dc3ab87e5180a510c34d401d8d8a003400288fb00022c945d68b6f000e229c4b881e31b9e19bc6cb8c250f761ff43ff801d186a446ca2c8c05009a30bc61b86e10dbe00cc02b8d1f184e363c6114033800e00145828b031dd62b1c8c38f0f0de602642cd85230a4e346c31f80d10171008e0068001000a23ec32e8661186251643fe8dce8027267c00288fb000230f40068007114e004c6178039004e129c3ab87e5184e4f9c6e78b0918623cbc05b81bd180a1cbc2f794591e0201541388dba8027278400288fb000230f40068b25175a2dbc00388a70026186435386ad186225c40f18dcf0cde30943dd87e50ffa1ffc4888c3522365164602804d074624ac0208c37160a2c0c08c811513323bac50e8ac7031a089404c85a8802727dc7488107000a23ec0008c3d001a001c4538013096225cc80b8c050096013461b91191d662c0c5848a1d158e3cbc348859d0272008c612808f03c60bd45808c3108c6308c39390cb076635242f194591dfe30d2011c0070b36001447d8b25175a2dbc04c814902860182009c9f713c2001447d8001187a00345928bad16de001c4538c27002625c40f18dcf184a4f9c3dd87e50ffa1ffc2358b05160630d488d9459180a01347078eeb143a1e642958527004630da009c001000a23ec6138c3d001a001c4538c31037a1cac5538aa5143a36bc348892b125e4f9c09c885d2232446c2318329163611045dd400d8002001c00288fb185a00cc5f3864b002630140458c31015a0034026894912e6257c6138c3d063606f401b899f016e4e245b88c2f08d610ac3538301184900de5588b0b0e564f9c353829d185d003600288fb0002022c61880ad185a00cc5f3864b000e229c04d80bb00da257c617890f0d4e00345588a950e724afc6138e271df5003605d800511f600040458c31015a026c4af890f074601b461786a7186e004c6028c2d00662f9c3258b25175a2dbc00388a71d2200dc71383d7074e308c61280dd1d92352c1c18a8d08c6087c50e8ac712821a4442e859f0b36003201bc99f1d2202ec00288fb0002022c61880ad0136257c48783a300da30bc3538c3700263014616803317ce192c5928bad16de00dc5468a25143a2aa4348872b0b3e16740de8c27074e4afc61280dd1a960e0ca0a814b043e262201bc00511f600040458c31017601b461786a7015a026c4af890d121e30dc0098c05185a00cc5f3864b164a2eb45b78007114e1ce43128623184603442918449184e0c6c0de938916e21cac231842b154e07749bc89411d7a248c4908ac70eae1ed458f90bb0b7a1b0c417803702ce04dc61240bb800a23ec000808b186202b404d8c370066004c0258c05185a2f9c3258007187a25445cc8051160a2c245858d3d144a3cbc4cf86230a4602dc61786a71f3e432c39585e328b204243df8592816f30f44a88039094e3094613831b08d6463a056cc2d20ea1b440368c3c8117001447d800100263014616803317ce192c5928bad000e229c4b8804d011601b46178b43184e0f0c05686c50dba1b6475f894301761eec3f287fd186a5204a2c852d15822b0c02080b681770c1c00288fb180a2f9c61383c312e230b43258b25175a001c453890f121a0fcc33c90bd0946516444b8b51008230d4a40852d15822b0c05bca1113da372c2b586271db6141ca9440ad8002001447d8b43184e004c4b8804d03c63094616803317ce192c00388a71efa308c04d890f121a19e49438c350eae0f74121838b164e4bac85d409b800a23ec0008c2d00662f9c3258007114e02b2045c001002625c402681e3000a23ec6168c3d0136001447d8001185a00cc5f3864b002630144b881e3184a30f40278c23000e229c88c808b015b1f943fe8f708117001447d8001187a25c40f18c25002630140198be7000e229c2fa890f121a309c1d1867912a6015c235945927ba2c143ef80410eae0f7450383ba809f03741d98ec91dce4252009c00511f60004616803317ce192c00388a70ffe013c065819f1846022c0f18c25002630f488c847b015a026e36286db142e) (q (ReplayFast.packedGroup 6 0x257c0118ccb21021bfc2f792050e4e48245548aab024e28947b78c171b3e188c291802518f639f409e882f10ba205c6a28cd8804b0004aeb800f000e229c04883d9109a0c32011c001000a23dc0098cdf000e229c0118c7b1a5a0242011c001000a23dc0098cdf003a1b1475f885d2bae0edc4178be317f2257c0018a210ab6003c63280070046335c29687c70f2e2b0477589ed15b6384c7268c4d182e59e401e8e18804721744a188a7024e043460b8d9f26b63adc6268adb145e3a2200ec0012bae2f8c4af800500062884323855b001e001c45388f708262444487815f101e520c0488489203e017c20740138ab60004aeb800f000e229c00288f70026007465f8027004625c41e08987076e049c3628cd9105e367c8228fd48047000400288f7003a575c007801329da31ec00380031442191c7a68c65179e2e445a48ccb287217bc4f28023160a2c0c5838b0916161abc3588a2514363dbc797899f22f21cbc0da8d89004a10bc25d8ae710de1c82012c407080a44840a789e713d226341488992803b001447b80012bae003c00994ed000e000c51086471e9a156c34486db1622188466b8b0516062c245858a25143a2b1c7979179003a332c37f921a803b267c00288f70002575c00794ed18f6319400388a712e2049c60b8d9f208a00742158063099231341e1855917f100760008971000a23dcaeb800f18ca2f3c5c88b49000e229c0c38cd921f6166c04c8fd5105e249c35286911cbe05240a1908715ce08741794013800a00040018a210c8e23dcaeb800f18ca001c45383e308ae25cc0068cbf0db62c4466b84ad1a46305c009867d1a5a2fe487d804f02fa3134068833d1372366c1b6848d04864ec410984ef0e8a249a009c00511ee305caeb84570962001c51086471e9a156c5c88ccb0d06041c22a802521be3362006c97308ae009c6d6937d232e12b44178ccb19b2039460b40038ab60004aeb8007114e001447b800d19be000c1f18b2308ae25cc86a8ccb12a2004c29d8cbf1b5a371c49180a31a81000e000800511ee003466f861f2bae003c00388a711f631eca768953003a332c70e89711b9e38644888ec50f7631341d183e717f2305c82280030d8a0f0465f86e10dbe00cc3698021a366061c01083b6806701044a98bcf17222c145858a07145e267c4c8826326d20b140fe822313f5000e00288f70002575c00e8ccb12e23b145fc861f1c3a24441f38c1700820e8c70c8c4d1b9e1eec003800d19be31ec4a9800f29da31945e78b9111f645947788b051616088c10f8a07145e267c4c88e872486018c16281fd01a210ac4fc8003030e26d465f859d19b100760038001000a23dc0068cdf18f6254caeb800f29da156c63288a70e2617bc32c8013003a32fc30480370d4a1abc358803322ca2c1c5848b0b1ede3cbc4cf872f037a2fe4188812b03761eec6268c17208a3a4c1d688a9027900ce0008007000a23dc63d89532bae003ca768c65179e2e445a488a70d8a1b5436b80330d3a3624496813916062c1c50d8f6f080e485c4604037800a23dc00095d7001e31940068cdf18f6001c4a985ef0cb2007465f8609114e156c00994ed00461b14019892d160e2c247b78f2f027a152460b81bb17f100ce42e90fb0ebe45ac8da4023970a459200ecddf0d961a9c5c240138e26009c10286ff04f50036000800511ee575c0078c65179e2e445a4800700da257c65f8ec517f2003463d801319b2008c66b885f0f8e0074626809319961bfc2f7895d0a922aa45538aab1dd6286c5638f6f1a663c3c2cd80991176086c293882f26262484231842b080e101414b9086803b000400288f7000e575c006802319ae004c63d855b12be3b14af38bf900da32fc00788a706ee0e4c079801d19964e4c3788db91d7d007600286a70039008e0368cbf12be229c02d81111995004e000800511ee003463d855b2bae257c76295e717f2187c0078007114e51c48d98cd70d4a004c6268273003a332c70e83b70de2119c16f8186803b0ebc00387c70002001447b95d7001e31945e78b91169217bc4ae81bd0a922aa45588a2f1f5e3bac4cf8e8706fe133c265914701b2035411584310a6e1e5c2b388690a163622009ce631cd23ae4016400d8002575c00388a703020242000c007114e001447d8001001a004c036895f185e00745f38023006e30c40199017074e30140268c25007e0154a2c8039184636346c783d709221c143818633073e2f7c4a04055800a23ec0008007114e00340098037186200cc33980e0807f154c4c590688073010400387df0bde0ecc00288fb186e2c945d68b6f114e30d475a948906f22aec5608ac30a562b1c4ef8a111d22166c04c90e71a92186ca0a8119037234da01bc95f1b9e19bc04987fd033100ce000800511f6309c00e8be7002601b4617895f001a2c945d68b6f000e229c38986a712ba06f401987570fca51c42a985b3131644044878c3708c62e2c612858107460624558899f0b36133c2658431086d00ce000800511f6309c003895d002601b461786a7003a2f9c011895f001a30d401980cb180a0f0c5a7823928b100ce00288fb000230d4613800712ba004c0368c2f0d4e1c4c00e8be70046257c00688a71846492c8a7867328b22d3c1ae8c04803b0004009895f001a001c453800511f619dca7c803f05de) (ReplayFast.packedGroup 6 0x11aca1d894920de00346b18713173e2f74811892523961e1c28c842b183e07c464b81c528c6101c202831b0fbe264465c8295099a3d340e0400d8a0a001447988fb000230eca588859002a02d4006802b198d005600288f311f6000461d845d2962083c42c8069000e010c679800319d6218447488eb0eba1d6c9ab8b43204622ac1b995790186320c35287430e6a02cc02b863b160a1924b22400d800a23cc47d800118761174a588859001a2492009c80107ca4b32006c6a5000a23cc47d8001187652c405a845d041e21640348505000e010c679800319d621845a188ab190625243a1873508d6015c5828b031a7a28bc50e859b001a307c00987e70aea57e419e8d1106e607549ec80b30c921872009c00511e6000460f86a511f630ec22e94b1041e01a415c8b9f16b22f7428d801709e213ec27c8d110c72315465c93690db6421c348400d8f760b3440094930a36182c27c863880070014479800111f630eca58804319e620544228759021634b44a48c83000644fc35b87430e6a358c35f8cc70572083c05a90e90f760034a828c6d0026307c166880119ca325c28d82d309f613e431c8cb88027001c18d800511e600045ac8bdd11ee11ac02b8b03160e286c7b78eb7118616c441e8ad1136210c40a18406801b1d6442e8b748007000400288f31a5a320c47d8c3b2962042c4a48759008633cc003842b089a31b423580031802003460f831b078613245258a49143636bc2028f51051e4e2a006c00511e6000447d8c3b089a31b4235842b29621d644228007059a004a001c001000a23cc6968c8311f630eca58804319e61134636846b021610ac4a48759108a001c0018c55001a307c1f2808d00273394433882b00ae0a3c86b400d88560c6c0318b7d14920a3c6d7882d10ba3d42001c0012962001447988fb18761134003810b1236000c7e6845d0eb2211445383cf001a33941668f990bb6003c20e8077018603b43a4400f8eb2081c9bb86991d82043a006c00511e623ec0008c3b079e0cf4a58844d000e010c679810b129234b4641891b00063f3464b8c6d08d64764453878f1c1e204c291852d237e32e428b8b150ce21074ab14003a3b2211428c8e4680030004aeb8013000625c401040038026000400288f7001a31ec0018c8f2bae003c63280071996257400a8cd7004e32fc37f801d19be08146ef8b05161228bc5128f2f00462fe433f80250e2e202416b8049144219147fd8fdf1f3d009600288f70002575c007800d1996005401386ff000e000c6478013003a337c102802317f232fc6328c7b12ba377c5818a1d0d22052c0a48b051dd6335c4538161179e2d240958bb50dce288460b879910f20d3a011c8f70cba02f200eccd718f6332c4ae800f18ca229c4af91b31fd2305c8229399003a2fe4215892121be21340c18e2907a209cc7258716802b003400288f70002000c64795d7001e005466f806d12be008a00ac005000223dc6658003191e575c2bf8bf90cba004c3af87f1001a31ec0078007114e00541e8833d1c6e23bc3398e0728721bfc05e401597f21fc46658c4d23ce32c433985471c56012c03f40138002001447b800d18f6000c64795d7001e319400388a719b2004c66f81e912a653b402b8b0b133e00cc4b88ccb002a15fc5fc814d0cba305c1f38fb3034e0092019c0070002001447b800d18f6004c66f89530006323caeb88a700662a3c33c8ba1292e0f9c4d040338002001447b801319be00340018c8f2bae003c00a87f10afe421488096790c860096a1c80f8802b000400288f71996001c453801303d2575c0078c6519b2003463d8cdf00ae2c0c5638099143a2c147758b0b29da2f3c5c88b4919ae009c65f82050dfe166c83c8e5f0d2226a42cf859d008a20740a49087136a22d411482f28027000400288f719b2003463d8003191e575c0078c65000e229c036895f1fd2004c00a86ff0046007421589230af22482011c7f10afe421488096790c86420407c401d98f6332c4ae8c17114e335c9cc907f17f24984626865d037a294470c8f2f0ce64204395401592be3fa460b800f18ca2a3c5d08c4d19ae272c469401388be1272006c00511ee00040018c8f2bae001c45380130122003466f401392e6115c22d83d921be2134101400d8002001447b95d70006323c05f8cd712e6003c0038cd91fd201ec69187bb0cf219cc6658a2112a2014457880d12c5d000e000800511ee575c0078c65000e229c2ad80031442191c0098949003a31ec1f184570046337c4a8800d199632fc36d807b1a4656ec0af8bf9182e203c0278c4d067a3fe44dc836d091a4ec427791c30e8a032449380150425008e00095d7000a23dc00e8c7b08ae0f8c00989490006156c00388a7012254fcb4e8d2d21be1a0c07a80c7038e11541a18280803b004c4a480012bae001c00288f712ba332c1db801d0e3a46ca00ec0012bae001447b80070026254c66f895d19962f8c4a480031442191c2ad88a719b2007413696791c3200f40ef401d8002001447b80070026254c66f895d199600743628ebf10ba25244a1806d197e000c51086d90dba575c1db882f17c62fe4323800f18ca049c0868c1726b601041e18c4d1d1228b45198ac713be026440e859b222e0a545734013800a00040018a210c8e156caeb8007114e23dc0098cdf00da))))) (q (q (q (ReplayFast.packedGroup 6 0x4d5c3bd8ce519d6280400b80a7014200344b28ff919e631543659464801b33ac42f88a71906260c18d841b18aa29b424d93f70561000e00288f311f6000461d94b1001a31b40088003041e1de46b1923c8007001c453800511e623ec0008c3b2962010c00180110eae226c9ab875b0eba23a40068c6d05b225e46418949067e11346758cf303520dcc6eb95790186028491e84bd1802386c35b87430e6a006c663863b24a232e43248b050db63d2c5128c551ff635348d640118002001447988fb187652c40068c6d05b225e46418949067e11340038043000633ac5ac8bdd002248f435b8d63198e0ae410780b50f160dcc1b683a30026307c18d80151616267c2cd801b099205b421e401b867e11341b9846309b2386c0508d10802b001447988fb000230ec0068c6d089a0cfca588011247a358c107836d0d6e331c36082d912f225240018ceb008633cc0039251168e136465c83cf25e22ada008c001000a23cc47d8c3b2962003463682d912920cfc2268007008633cc0018ceb10c220bc42b885900221e0c1b9889d1c36109c231828f24a21ae440e40118002001447988fb187652c40068c6d05b2245c6eb897912920cfc226800319d6010c679800700222b2c583925108c6136470d81592a06331c3c48b47040e32e420e8ab680230004a588dd702ce001447988fb1876003463682d9122e216442b882f12f2320c4a4833f089a001c0218cf3000633ac4308b5917ba2abc40e8463051e494486684271616331ca81889d133e166c3c4836f041a0e8c60f831b09920af421e400d800e0014479800111f630eca58804319e6000c6758861001a2c14012400d801a001c00288f3000223ec61d94b1008633cc0018ceb10c21c4c00a801b0f0a1e2c3dd8011041a083c60f8d63006e2c0c5838b0b14362b1c7b7899f0132007464189531d6e20cc755800706360014479800116b22f7420384c9099a0f0c0b4818b1355007622b8979124d006e000800511e623ec61d94b1008633cc6eb801b003a118c235847b190631544bc81c91c3d007600288f3000223ec61d94b1041a307c6eb816710ae4764417801d000e0014479800111f630eca58804319e6000c67588610e262d645ee925116062c1c50d8ac71ede02640118eb706361f7c01088c08047000400288f3000633ac47d8c3b2962010c6798b9f16b22f7464189791baa027c663401b800252c44178015001a001c00288f311f630ec0218cf3000633ac43087890f76004400d8f53183e009c9288b071ede3adc01140278002001447994b111f630ec42b91d90039006e00288f3000252c447d8c3b0022215c8ec804319ca0174663801b003b2524066401b800252c46eb882f000a23cc47d8c3b008633cc0018ceb1b4e00745814015800a23cc47d8001187652c49ab801510ae375c3bc91d90351005600288f3000223ec61d94b1008633cc5a18c8308d6001c4a99357012e1d5c672875b0eba23ac4748eeb144a28bc00683fb000633ac5ac8bdd114e005c2b185650a46006c35b8d63198e083c22e801511560dcc1b6861509e61d0c0619569180232e424c8b370a6a0f345e68c1e80370014479800111f630eca58804319e62d0c641846b000633ac00389530eae339400680170ac6218402b8b03158e0264585899f14364d5c47588e9173e2d645ee9023124a16942158407080a04e414b829500361e3402e8cc70292050c84389a90a6226d200dc42b041a0dac60f80b1063657e407684c90786300200bc7bb0f921e341068c1e801b001c00288f3000223ec61d94b1008633cc0018ceb10c22e7c5ac8bdd114e00346b1801b002e1d5c9ab87770012408c4928ce5012e00dc4a485a50a3210ac5828b03192e3bac50d8ac70f8e383c2b28407080a0264293852b03b20bac1b1401b808633cc2358022802f000400288f3002e331c00388fb187652c40218cf3000633ac4308b9f16b22f742cf859d0b36009c0f8820d183e2d0c641846b00ae2c0c50d8ac7013200cc202840b02d6052400d4033800e0014479800111f630eca58804319e6000c675886100ae2c0c5638099160e3dbc50d831b08d6254c2cd859d0b3e1c4c5cf8b5917ba0a5c40d9087117a230420387df086217c2013c001000a23cc00b8cc7004e000c675859b0b3e00346b1800711f630eca58804319e621845cf8b5917ba1e1c00880371606286c563809900660a5c8438eab080d00de430805724a2320c4a48e508023010c679846b08f6320c62a8457067a0042019ceab0809009e000800511e6000c675800711f630eca58804319e621844178dd70f060074581802580ae008e5a18c82803b059c000800511e6000c675859b0b3a167c00388fb187652c40218cf310c22e7c5ac8bdd143a2b1c04c881d13520a5c14a8985210e26d437086910c32027406980df180231540639508802f00040068d63000e001447988fb187652c40218cf3000633ac430871316b22f74a1d8b4320de25246418057160a2c0c5838a2f158e3dbc04c8017105e375c48c878302ce007460f831b1d6e27043ef80218b4e171c2f8401d800a23cc0009463197252c45a18c83000623ec61d804319e6001c453928318aa01bc5ea869b18021004b374017800e0014479800111f630eca58804319e6000c67588611686320c02b8b0b133e2c0c50d8b05140e) (ReplayFast.packedGroup 6 0x28746aa8aa90d22461c3cc862d029626248d2401d800200144798003002e33ec00a8cb911f630eca58820d183e001c67287c919a6004c0368cc70d8e3d0464b8f3f0a6614d4291801b067a1c2410381f116b22f74490892512922594641831b003a1b0c08b8c01037a0f0c3958aa9140e289412e8625166e54a200ec33d0b7a16e49c083cf06de002c08e811f0b21005e000801300da0034a58800511e623ec61d8207041a001c453841d002e006c19e8f950f224d5c3bc93bd01f60d941b48925016205e40b28705246d006e00288f3000223ec61d94b1041a307c0038ce50f920054001801300da1c24663800d18da334c5cf8b5917ba315477a8abb158628745638e912bf2320c22b896502162484675882f1bae02642cd859d103a059c69b82951cbe1b3468d4017800252c400288f311f630ec103841d041a47f47cc834300ee4fa495787810cf5005600094b1000a23cc47d8c3b040e001c42e801519d6217c6728757002e006ca03801d19721074018401d800a0004479800319a62174a588013000e0054675885f19ca005c47d8c3b041a006c12390eb192e19642f787570f661eec10394070a462194431806d0e12331c0068c6d183e2e7c3638623151a2a445128a1d15022aa483c86910ada48343948149008227d200dc0170026000400288f3000e217400a8ceb10be3394a588757000601b43848cc711f630ec1068c1f040e334c7ca841d1972006c24884a319064dc418d8c970fbe483400f8aaa8037000400288f30006334c009806d198e52c447d8c3b040e001c42e801519d6217c67287571f2a107465c86c719f60cf400b8709041a307c0f88941128e25244b292931906086c00d8c970fce094c3d880350a46300480a862280370c6c65c8cc70fbe17bc906852f15520344503839b0746097200bc00129620014479800710ba0054675885f19ca1d5c00988fb1876081c00d8c551f2a58c42508245002d006e00288f3000223ec61d94b1041a307c003885d002a33ac42f8ce500264a7c641831b0006229ca89807d01021d5c432886300da1c24663800d18da081c6698b9f16b22f7423283ad00362e2c03a87bb0fce1ee464b801d0042293c5558e6b231e48340748cb9012e4fa2010c005000223cc0018cd3000e23ec61d94b1041a307c641831b002a33ac00fcf6f102e3a4a00ec465146228bc7b78a4d1d2639ac41982e080370014479800111f630eca58820d183e001c42e801519d6217c6728013253e320c1d688a7041e0cec001951300fa0204103800d056a01b43848c6d19a6251c18486c50b6a086c8a088c9003e325a00ac001001a0054a584017883a4a4a009c00d000252c400288f3000e33cc009886710c233946758757108a5862009c001000a23cc00694b1002633ac00ac8450395004e40a8007000200144798cf3001a31b447d8c3b2962083c45380150962004c00888ed067a331c0378a74802b0014479800119e6000c6698b9f16b22f7447d8c3b2962001c4538c83130611ac02b943b1606331c3848a1b143a2b1c3658e5f103a3c2c2024013800200144798003001a23ec61d94b1041e12c422b8011198e3504492877900263efca2040138002000c00288f311f630eca58820f08ae00342588011198e35044928857226a0f4c6008dd702ce20bc0038cd312a231b45cf8b5917ba3acc5828b031612289450d8ac71e5e026440e829500261abc8688993148610fc00a847f00c2101c37281391972182435040158002000c1e994b10ef2001447985cb0c463efc65c40138e5647ec3934011800e000400288f30006334c4a88c6d173e2d645ee88fb0d9602a4495400d800252c400288f311f630ec103820f0006334c00388a705b2113419f800d108a215c8e68ceb25ea227409c8cc70e120dbc008898319e6136c3658861155e1a444f78acc8023000400288f3296200344228ceb0ef223ec61d833f05b2083460f81f1000e2594641831b002247f47ca8ce518aa217c3e4841a8023000400288f311f630eca5882d912ca320c1078207001a211400b844d239a375c0aa80770006215c97a8709198e04e4675877f105e25241068c1f19a6001c20e84ff19723e5c3638ce50d22217c7268f6f1539003600288f311f6000461d833f089a52c416c820d183e081c10781f10006001c453923d1a8200340088c8313060c6c009817900d616f43c287bb002a005c00d80af26c6418c4a3401b8002001447981f111f630eca58820d041e081c16c844d067e001c001800d0022320c4538983183e0c6c009923d02f201ac2de87850f76005467591fd1f2a339462a885f0835005e19f844d126e24e496c8334802b307c7f8882b104a46dc42e888d112633948ba802d083606841d08c548027000400388a7000a23cc47d8c3b29620b64001801113060034107844d040e386c50089391049004600288f3000e0004a5888fb1876000c16c800d041e48f46a08cc70d4a252419f844d041a307c1038cd312ca33cc36580111c36280423184db125e0dbc5828b0903063bac797806b1de616f464b8785104a1f9c3dd885d19ca3bd45808c548023000400288f30006334c47d8c3b247a350466386cb0d4a52c416c8949000e04e43488a1d160624ac759885d104a33aa006c20f247a35046638949067e11341068c1f040e07c466987570eb2)) (q (ReplayFast.packedGroup 6 0x331c3848c55001a008c60083d3002e32e41d781bd02ce544c5cf8b5917ba005416c833f16ae12bc4c1951f016605d420e801f247a386c21394a1105e118c14785c5103a2b245668acf1a7a276c797899f0c3a044c39884cf0b5a0b4200dc45f00ca211489f951f068204fa00bc6c701f9005600288f3000e0004a5888fb1876002c22f81a926ae003400a8ceb003e31b46418c55004630041d7800307a6019445380130e12334c00b88ef06e602cc4038cb9083a006c67280210f120074282905f0c3a0acc53f81ef1a5228da00dc7e9032e4f8a00bc00511e6001c00094b111f630ec005845f03524d5c006801519d6007c6368023114e000c0098cc719a623b41a0807700360b347a987e9032e20bc28a80cf002e1a1c0a086c71971006e00288f311f6000461d800b08be06a41a0807711da001ca589357001a0054675801f003631b40118c0118aa000c453951319ca00848e58789003a20bc28a84f9126e42bc343863880430004a58800511e61eec4008021192d008e1f293fe8043001447980030002001c45394b111f630ec00987091906334c5cf8b5917ba0ebc2a48aa9145e3bac7438fcb014a1e5a00ec001000a23cca5888fb1876002c22f81a926ae003400a801d19ca001c00f8c55190631b4232806502ce000c45380130e12331ca898cd323961e244178505002e1b1436486c70d9a251c65c802929ae008c6008021075e148c4db8577050e086c3cf8d571191008e14290c903ce5562010cc5519a62e7c5ac8bdd18020f4c94a81bd075e0dcc059861d096a2a242f68f8c802f001447980030002001c45394b111f630ec0098709198e320ca898cd3173e2d645ee89c7154a3bcc64b840118020f4c0de8016803f217442f8ce5003b1fa40cb87b08037000400288f319d60054636800d296223ec61d800b08be06a49ab8c550006001c45380130e12331c641951319a62484491882f2a3e060c476834106ea03cc1f28c0107a606f400d801701fa217442f8cb9128203fc672401b81e6334c36286c726a224fc65c83071b723ddc2874015800a23cc0008c6d001a52c447d8c3b0016117c0d4935718aa000c00388a700261c246638c832a26334c5cf8b5917ba33cc4c193030d96042c58180ab19d628745638c9710c2397c40091ab10390036000800511e6315400388a7296223ec61d80030026320c0058c1f001a031c00a8b5719e6260c4cb8073021633aa006c00d10ba000400288f31906001c60f831b296223ec61d800b08be06a49ab806718aa000c453951319a630041fb960d089601dc636801b08ca29248c740158002003442e800511e631546418c1f075a001c18d94b111f630ec005845f03524d5c00188a700261c24663951319a62e7c5ac80c716ae0dcc63688ed0682119403b801b154a2b5c5248063085e007464b80150a2a32e40418f9f03ae33aa00ecc83183e0c6c9ab88a70ab61f7c90d8ef31d2632e4362882f128e1e1ca6b80ff1025006e000800511e6315464183ad000e229ca5888fb1876000c0098cc719a634a439295f91192086c87587b9192e148c2a68659167e32e2006c001000a23cc62a8c83183e0eb447d8c3b0016117c0d48003000e229ca5880130e12331ca898cd3001a325c3ef85ef027a007456d8ae1197228bc7758f2f1dea3bcc0a28ce50d8a30040638b5706e631b447683411d0e4fa47d5401380da260ca1d400d800200144798c1f296223ec61d800b08be06a49ab8c55001a32e400a83f72c1a0c9c0098076802f000400288f30006334c5cf8b5917ba1cac4e38aa4802b117c33a80c706e623b49fa80138a7e4042006c001000a23cca5888fb1876002c22f81a926ae320c0018007114e544c6698b9f16b22f7432286c71e4a30040638b5706e631b41a080770a2a020c3c5878919d620bc3dd89c715ae3ada005c001000a23cc0018cd3173e2d645ee88fb187652c400388a703e208341078c1f001a31b4009806d198e1c2400a8017197233ec363800b0f1e1d5c00d8c55003e544c6418f2508ca0eb400e8c970fce1a540b380211a521c9446483810c46087c0718ba680430eb4232831b154a280c5248f9f0c5a179c2f68d27134a346c017822304b5007e3ab820d08ae259494f932112424ec41238dd70efe3be40bf858d09d5006e0008013000a23cc47d8c3b0036366400288f311f6000461d833d2962002c3ab800319a6004c0368cc7002e32e43638cfb002a1c240068c6d041a307c1078007114e544c641831b003a325c3f3869508be045c60081bd0e562a9c5588a1d133e1a445b883fd231d00769068add0279006e00288f311f6000461d833d0016000c669801300da331c00b8cb90d8e33ec00a8709001a31b45cf8b5917ba52c400388a7105e211442b8dd719d6476408b89c718021a14552801b192e17bc8658729129206bca8984911c3d006e106804b0f061dfc3ab805319fe1514a5e400b80020014479800319a6004c0368cc7002e32e43638cfb002a23ec61d94b1041a307c0038ce500361f247a0833d192e002c00e8dd70ef21dfc3c181171f2a012c34291dc801700144798001002e32e4672800319a6004c0368cc70d8e005447d8c3b2962083460f80070f9233ec79f85330a6a006c19e8709001a31b41038b9f16b22f74453845706ca544c641800b01a2174c5468a91144a) (ReplayFast.packedGroup 5 0x5e00288f311f6000461d8009067a000c00388a72962004c3848c832a26002c6698b9f16b24a0c1b9836d183e02cc1d183cf063630041e995dd037a007c6368021271213441878469085e10c483284b50e6214145558017003a3dbc4178ce5118a1eec6f74021800a23cc0008007114e52c447d8c3b00060024005833d06e60db41e795dd003e31b41e98c010166004c3848c8319a629345288d3d1e5e18742a48505192e007486c8ce4803f0b646e88982803b0004a58800b000a23cc47d8c3b002e375c0d493570f121eec0b3882f010633ac641800319a6002419e836d079e30040de83d3000e4a0c60f831b0746229c0098709198e544c5cf8b5910be0164006915f15b62b84366842f1dd63cbc3799686802f000400288f32962002c0418ceb11f630ec004833d06e60db41e795dd2506000c00388a70026331c669878b0f1a23a43ab875d0eb61eec67288132af20ab4636800d0d8a1b1c89b8cb8801b001c42f8001000a23cc641800319a630040de83d3114e52c447d8c3b00261c246639513173e2d645ee803a8013001c45380012962001447988fb1876000c009800b18aa00346eb8009002a0dcc1b681b701061e2c3c68ceb0eae1d749ab8ce50142030c42f82ad18020fdc0108c6c802b375c475878b05162492004c001296200346eb800b000a23cc47d8c3b23b2002447583410686056c3c54009800a23cc00088fb18761134636842b296200346eb8c551906000c00388a72a26002c00a87570eb24d5c00e8ce519d6002483f885f0f1a307c01080171801005600288f30002005465c8c55190623ec61d844d18da11948ec85a50856001ca5880030016229c0098709001a375ca898cd30f161e1c47785050a321eec20e8c97003e30040128c1f06360eb45be8063051e29340f78a2f146d0096002800111e6000c6698659000e17bc45394b111f630ec00987091906544c0058251266a02cc30e8a7f150a02246e48f6f0632101415f88c4803f06f41d782a8803b000400288f3190623ec61d844d18da11942158003000e229ca5880130e12544c0058cd30eae1d649ab8ce519d6217c83f8c1f002e30040de83af0042132c8078a51192e3cbc2a4401781864cd200ac001000a23cc62a8c8311f630ec2268c6d08ca476422e842b296200346eb8007114e000c00995130016187c0fa80150eae4d5c67280c320fe4cd460f4015800252c400288f311f630ec00388a70006004c00587090c3e043c6698cc70d8e31b4a898b9f16b22f743c58519192e0abc7798ceb21562a9a006c001000a23cca5888fb1876002c22f81a926ae006c67580070006334c64188a70026))) (q (q (ReplayFast.packedGroup 4 0x115c005800319a652c400388a710d6003400b87870f1a23a447593570a3206dc8a680a126fe01bc3514017800a23cc0038001296223ec61d800319a6002c004800d10d6115c42b8dd710b24dfc0d493570f12145403b834125924534a8f91352bba003c009d12705b1003e0038001000a23cc67588fb187600249908cf310c212c4453801103a6331a006c86b19d6115c64b80190bde1964007882f10ae375c0d4935700ee1e2427c850526fe00340098c1e801b115c01180470019004e62a82510fbe004c672885f29122b047758a1115b6439c45d88bf1802252418583e11ffd004e68487b0801f1e1c3c6875b1c4a2492006c45707be4a0c1b6818f11d601e43c340098016000400288f30006334c47d8c3b2962001c45395131906004c66387090012005c215844d08ba117c8ec8dd7001e300400e8c1f079a00343c680870a32011a006c001000a23cca5888fb1876002419e80070006002c45380130e12005c22f8dd7089a11748ec800f19a6544c6418cc70856300400e8c1f079a0c9c3c88ceb29c208f404a904318da1eec400800d192e1a1c362863b1a01003e19e83cf2a12030c9ab878b0f0e146428b807726ee003c0f7839905fe0aca00ec31b0cba06f45b88a511e5e15243958c970d8a1b1c28c8cb90f161e34474857d26ad) (ReplayFast.packedGroup 3 0x33ac00b8dd7003a4c840078cf30032331c03781531ecd007600680012962005c3be88591bae001447988fb1876002422b8007114e245c6a0817f0306331ca8d801919e600742c69220803b01dc82a961d127d006600484b1000e218400840138002001447988fb1876002422b800b000652c48a6836d07c2577400e801300310076422875901061a640db40198012001447988fb000230ec005914d08ae0db41f095dd296233ac00b8dd72a3e003a00bc001000a23cc47d8c3b0012115c908800d001212c400288f311f6000461d94b1000e33cc4308011198e51ec015805d0eae4e1a006c001000a23cc47d8c3b0012)) (q (ReplayFast.packedGroup 2 0x4d5c042837319ca1574050896510be331c156801119e5004e00094b1001e215c033800d000a23cc47d8c3b0012115c005800320de00540db400f8002001447988fb1876002422b800b000652c400988eb001e44fc34c801b0d85003e00288f3000223ec61d8013067e0d0c1a088ed11d60024a588007114e) (q (ReplayFast.packedGroup 1 0x23cc0008c3b0016002422b8003067a51da001c00d0002001447988fb1876002422b84b10016000ca588007001e215c00980830f1633ac47587570eba) (ReplayFast.packedGroup 0 0x511f6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095578 : (runProg 6 (evenMask 217) (s1095578,get4 s1095578 0) p1095578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h37 h58 h106 h123 h125 h126
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u101 := (R u37 Z1852 37)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095578 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,Z3501,Z875,Z875⟩,⟨Z1442,Z4029,Z1442,Z1442⟩,Z2060⟩,⟨⟨(R u71 Z313 71),Z2835,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z996,Z3708,Z996,Z996⟩,⟨Z1552,Z4098,Z1552,Z1552⟩,(R Z2270 u106 106)⟩,⟨⟨Z522,(R u58 Z3066 58),Z522,Z522⟩,⟨(R u71 Z1152 71),Z3881,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1682 65),Z2424⟩,⟨⟨(R u70 Z676 70),Z3310,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1345 u25 25) u59 59),Z3956,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1835,Z2583⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2733,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z3545,Z902,Z902⟩,⟨(R Z1476 u125 125),Z4047,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2188⟩,⟨⟨(R u65 Z399 65),Z2856,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1035,Z3749,Z1035,Z1035⟩,⟨Z1578,(R Z4116 u106 106),Z1578,Z1578⟩,(R (R Z2327 u101 101) u125 125)⟩,⟨⟨Z560,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z560,Z560⟩,⟨Z1190,Z3905,Z1190,Z1190⟩,(R Z1745 u106 106),Z2450⟩,⟨⟨(R u71 Z723 71),Z3341,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1374 u123 123),Z3974,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u37 (R Z1874 u5 5) 37),Z2623⟩⟩,⟨⟨⟨Z161,Z2780,Z161,Z161⟩,⟨Z937,Z3598,Z937,Z937⟩,⟨Z1508,Z4064,Z1508,Z1508⟩,(R Z2222 u123 123)⟩,⟨⟨Z442,Z2883,Z442,Z442⟩,⟨(R u6 Z1069 6),Z3791,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1603,Z4134,Z1603,Z1603⟩,(R u126 Z2371 126)⟩,⟨⟨Z587,(R (R Z3259 u123 123) u125 125),Z587,Z587⟩,⟨(R u121 Z1251 121),Z3921,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1775,Z2472⟩,⟨⟨Z761,Z3401,Z761,Z761⟩,⟨Z1390,(R Z3993 u106 106),Z1390,Z1390⟩,(R u70 Z1951 70),Z2650⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2808,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z975,Z3647,Z975,Z975⟩,⟨Z1528,Z4081,Z1528,Z1528⟩,Z2238⟩,⟨⟨Z487,Z2908,Z487,Z487⟩,⟨Z1105,Z3831,Z1105,Z1105⟩,⟨Z1624,Z4153,Z1624,Z1624⟩,Z2398⟩,⟨⟨(R Z627 u69 69),(R u126 Z3292 126),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1301,Z3940,Z1301,Z1301⟩,Z1803,(R u121 Z2528 121)⟩,⟨⟨(R u65 Z826 65),Z3439,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1413,Z4013,Z1413,Z1413⟩,(R Z2005 u101 101),Z2667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2693,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3512,Z882,Z882⟩,⟨(R (R Z1453 u25 25) u61 61),Z4034,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u121 Z2102 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2840,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z3715,Z1001,Z1001⟩,⟨Z1563,Z4103,Z1563,Z1563⟩,Z2276⟩,⟨⟨Z528,Z3097,Z528,Z528⟩,⟨Z1158,Z3885,Z1158,Z1158⟩,Z1696,Z2430⟩,⟨⟨Z686,Z3319,Z686,Z686⟩,⟨Z1349,Z3960,Z1349,Z1349⟩,Z1840,(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2750 u101 101) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z911,Z3566,Z911,Z911⟩,⟨(R Z1480 u125 125),Z4051,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2195 u59 59)⟩,⟨⟨(R u65 Z408 65),Z2861,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1043,Z3760,Z1043,Z1043⟩,⟨Z1583,(R Z4120 u106 106),Z1583,Z1583⟩,Z2331⟩,⟨⟨Z564,Z3211,Z564,Z564⟩,⟨Z1196,Z3909,Z1196,Z1196⟩,Z1751,Z2457⟩,⟨⟨(R u71 Z730 71),Z3372,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1378,Z3981,Z1378,Z1378⟩,(R u37 (R u6 Z1914 6) 37),Z2630⟩⟩,⟨⟨⟨Z187,Z2786,Z187,Z187⟩,⟨Z947,Z3614,Z947,Z947⟩,⟨Z1512,Z4068,Z1512,Z1512⟩,Z2226⟩,⟨⟨(R Z469 u106 106),Z2888,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u6 Z1077 6),Z3805,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1609,Z4139,Z1609,Z1609⟩,Z2384⟩,⟨⟨Z596,Z3264,Z596,Z596⟩,⟨(R u121 Z1258 121),Z3925,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1783,Z2480⟩,⟨⟨Z781,Z3412,Z781,Z781⟩,⟨Z1395,Z3998,Z1395,Z1395⟩,(R u7 Z1965 7),Z2654⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2812,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z979,Z3654,Z979,Z979⟩,⟨Z1537,Z4085,Z1537,Z1537⟩,Z2242⟩,⟨⟨Z496,(R u121 Z2942 121),Z496,Z496⟩,⟨(R u7 Z1120 7),Z3854,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨Z1636,Z4158,Z1636,Z1636⟩,Z2410⟩,⟨⟨(R u6 Z635 6),Z3296,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1309,Z3944,Z1309,Z1309⟩,Z1821,Z2537⟩,⟨⟨(R u65 Z834 65),Z3446,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1417,Z4017,Z1417,Z1417⟩,Z2022,Z2677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2697,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3519,Z892,Z892⟩,⟨Z1457,Z4038,Z1457,Z1457⟩,(R u121 Z2109 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2845,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1009,Z3721,Z1009,Z1009⟩,⟨Z1567,Z4107,Z1567,Z1567⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z549,(R (R Z3101 u122 122) u123 123),Z549,Z549⟩,⟨Z1170,Z3897,Z1170,Z1170⟩,Z1716,Z2434⟩,⟨⟨(R u7 Z697 7),Z3324,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1356,Z3965,Z1356,Z1356⟩,Z1847,Z2601⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2754,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z924,Z3577,Z924,Z924⟩,⟨Z1484,Z4055,Z1484,Z1484⟩,Z2201⟩,⟨⟨Z417,Z2866,Z417,Z417⟩,⟨(R Z1053 u69 69),Z3764,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1587,Z4125,Z1587,Z1587⟩,Z2342⟩,⟨⟨Z575,(R Z3235 u61 61),Z575,Z575⟩,⟨Z1207,Z3913,Z1207,Z1207⟩,Z1758,Z2461⟩,⟨⟨Z745,Z3378,Z745,Z745⟩,⟨Z1382,Z3985,Z1382,Z1382⟩,(R u6 Z1921 6),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2792,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z951,Z3618,Z951,Z951⟩,⟨(R u126 Z1517 126),Z4072,(R u126 Z1517 126),(R u126 Z1517 126)⟩,Z2230⟩,⟨⟨Z474,Z2896,Z474,Z474⟩,⟨(R u70 Z1091 70),Z3816,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1613,Z4143,Z1613,Z1613⟩,Z2388⟩,⟨⟨Z607,Z3272,Z607,Z607⟩,⟨Z1269,Z3929,Z1269,Z1269⟩,Z1794,Z2485⟩,⟨⟨Z789,Z3425,Z789,Z789⟩,⟨Z1405,Z4002,Z1405,Z1405⟩,(R u7 Z1977 7),Z2658⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2817,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z985,Z3661,Z985,Z985⟩,⟨Z1541,Z4090,Z1541,Z1541⟩,Z2256⟩,⟨⟨Z506,(R u58 (R u57 Z2948 57) 58),Z506,Z506⟩,⟨(R u7 Z1130 7),Z3861,(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨Z1640,Z4164,Z1640,Z1640⟩,Z2414⟩,⟨⟨(R u6 Z650 6),(R u126 Z3302 126),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1319 u122 122),Z3948,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1826,Z2568⟩,⟨⟨Z845,Z3469,Z845,Z845⟩,⟨Z1421,(R Z4021 u106 106),Z1421,Z1421⟩,Z2033,Z2681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2704,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z3528,Z897,Z897⟩,⟨Z1465,Z4042,Z1465,Z1465⟩,(R u58 Z2136 58)⟩,⟨⟨(R u1 Z370 1),Z2850,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1025 u5 5),Z3735,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1572,Z4112,Z1572,Z1572⟩,Z2315⟩,⟨⟨Z553,(R u126 Z3199 126),Z553,Z553⟩,⟨Z1178,Z3901,Z1178,Z1178⟩,Z1731,Z2444⟩,⟨⟨(R u71 Z714 71),Z3333,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1370 u123 123),Z3970,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1851,(R (R Z2616 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2765,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z929,Z3591,Z929,Z929⟩,⟨Z1493,Z4059,Z1493,Z1493⟩,(R Z2217 u123 123)⟩,⟨⟨Z428,Z2878,Z428,Z428⟩,⟨Z1057,Z3784,Z1057,Z1057⟩,⟨Z1597,Z4129,Z1597,Z1597⟩,Z2359⟩,⟨⟨Z580,Z3246,Z580,Z580⟩,⟨Z1214,(R Z3917 u106 106),Z1214,Z1214⟩,Z1769,Z2467⟩,⟨⟨Z752,Z3385,Z752,Z752⟩,⟨Z1386,Z3989,Z1386,Z1386⟩,(R u70 Z1946 70),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u126 Z2797 126),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z970,Z3637,Z970,Z970⟩,⟨(R u126 Z1522 126),Z4077,(R u126 Z1522 126),(R u126 Z1522 126)⟩,Z2234⟩,⟨⟨Z480,Z2903,Z480,Z480⟩,⟨(R u70 Z1099 70),Z3827,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1617,Z4148,Z1617,Z1617⟩,Z2393⟩,⟨⟨Z616,Z3282,Z616,Z616⟩,⟨Z1296,Z3933,Z1296,Z1296⟩,Z1798,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z804 1),Z3433,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1409,Z4007,Z1409,Z1409⟩,(R u71 Z1994 71),Z2663⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2823,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z990,Z3689,Z990,Z990⟩,⟨Z1546,Z4094,Z1546,Z1546⟩,Z2266⟩,⟨⟨Z513,(R u58 (R u57 Z2955 57) 58),Z513,Z513⟩,⟨(R u71 Z1144 71),Z3866,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1670 65),Z2419⟩,⟨⟨(R u70 Z668 70),(R u126 Z3306 126),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1328,Z3952,Z1328,Z1328⟩,Z1830,Z2574⟩,⟨⟨Z858,Z3488,Z858,Z858⟩,⟨Z1427,Z4025,Z1427,Z1427⟩,Z2049,Z2685⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2690,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z876,Z3508,Z876,Z876⟩,⟨(R Z1449 u25 25),Z4031,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2061⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2837,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z998,Z3710,Z998,Z998⟩,⟨Z1553,Z4099,Z1553,Z1553⟩,(R Z2271 u106 106)⟩,⟨⟨Z525,(R Z3077 u59 59),Z525,Z525⟩,⟨(R u71 Z1153 71),Z3882,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1687 u101 101),Z2425⟩,⟨⟨(R u70 Z677 70),Z3315,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z3957 u106 106),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1836,Z2586⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2739,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z903,Z3546,Z903,Z903⟩,⟨(R Z1477 u125 125),Z4048,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨(R u65 Z402 65),Z2857,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1037,Z3756,Z1037,Z1037⟩,⟨Z1579,(R Z4117 u106 106),Z1579,Z1579⟩,(R (R Z2328 u101 101) u125 125)⟩,⟨⟨Z561,(R u126 (R (R Z3207 u122 122) u125 125) 126),Z561,Z561⟩,⟨Z1191,Z3906,Z1191,Z1191⟩,Z1746,Z2453⟩,⟨⟨(R u71 Z726 71),Z3351,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1375,Z3977,Z1375,Z1375⟩,(R u37 (R Z1875 u5 5) 37),Z2624⟩⟩,⟨⟨⟨Z162,(R u126 Z2781 126),Z162,Z162⟩,⟨Z939,Z3602,Z939,Z939⟩,⟨Z1509,Z4065,Z1509,Z1509⟩,Z2223⟩,⟨⟨Z450,Z2884,Z450,Z450⟩,⟨(R u6 Z1073 6),Z3792,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1604,Z4135,Z1604,Z1604⟩,(R Z2377 u106 106)⟩,⟨⟨Z590,(R (R Z3260 u123 123) u125 125),Z590,Z590⟩,⟨(R u121 Z1252 121),Z3922,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1777,Z2473⟩,⟨⟨Z763,Z3403,Z763,Z763⟩,⟨Z1392,(R Z3994 u106 106),Z1392,Z1392⟩,(R Z1952 u101 101),Z2651⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2809,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z976,Z3651,Z976,Z976⟩,⟨Z1534,Z4082,Z1534,Z1534⟩,Z2239⟩,⟨⟨Z490,Z2909,Z490,Z490⟩,⟨Z1110,Z3832,Z1110,Z1110⟩,⟨Z1626,Z4154,Z1626,Z1626⟩,Z2399⟩,⟨⟨(R Z628 u69 69),(R u126 Z3293 126),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1303,Z3941,Z1303,Z1303⟩,Z1804,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z828 65),Z3441,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1414,Z4014,Z1414,Z1414⟩,Z2011,Z2674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3514,Z884,Z884⟩,⟨(R (R Z1454 u25 25) u61 61),Z4035,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R u121 Z2104 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2841,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z3716,Z1002,Z1002⟩,⟨Z1564,Z4104,Z1564,Z1564⟩,(R u37 Z2278 37)⟩,⟨⟨Z533,Z3098,Z533,Z533⟩,⟨Z1163,Z3886,Z1163,Z1163⟩,Z1704,Z2431⟩,⟨⟨(R u7 Z688 7),Z3320,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1350,Z3962,Z1350,Z1350⟩,Z1841,(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2751 u101 101) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z913,Z3572,Z913,Z913⟩,⟨Z1481,(R Z4052 u106 106),Z1481,Z1481⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R u65 Z409 65),Z2862,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1045,Z3761,Z1045,Z1045⟩,⟨Z1584,(R Z4122 u106 106),Z1584,Z1584⟩,Z2333⟩,⟨⟨Z566,(R (R Z3232 u59 59) u61 61),Z566,Z566⟩,⟨Z1200,Z3910,Z1200,Z1200⟩,Z1752,Z2458⟩,⟨⟨(R u71 Z732 71),Z3373,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1379,Z3982,Z1379,Z1379⟩,(R u37 (R u6 Z1915 6) 37),Z2632⟩⟩,⟨⟨⟨Z188,(R u126 Z2787 126),Z188,Z188⟩,⟨Z948,Z3615,Z948,Z948⟩,⟨Z1513,Z4069,Z1513,Z1513⟩,Z2227⟩,⟨⟨(R Z471 u106 106),Z2890,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨Z1079,Z3806,Z1079,Z1079⟩,⟨Z1610,Z4140,Z1610,Z1610⟩,Z2385⟩,⟨⟨Z599,Z3269,Z599,Z599⟩,⟨(R u121 Z1260 121),Z3926,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1784,Z2482⟩,⟨⟨Z784,Z3413,Z784,Z784⟩,⟨Z1402,Z3999,Z1402,Z1402⟩,(R u37 (R u7 Z1971 7) 37),Z2655⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2813,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z980,Z3656,Z980,Z980⟩,⟨Z1538,Z4086,Z1538,Z1538⟩,Z2243⟩,⟨⟨Z500,(R u121 Z2943 121),Z500,Z500⟩,⟨(R u7 Z1122 7),Z3858,(R u7 Z1122 7),(R u7 Z1122 7)⟩,⟨Z1637,Z4159,Z1637,Z1637⟩,Z2411⟩,⟨⟨(R u6 Z641 6),Z3297,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1312,Z3945,Z1312,Z1312⟩,Z1823,Z2541⟩,⟨⟨(R u65 Z835 65),Z3462,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1418,Z4018,Z1418,Z1418⟩,Z2023,Z2678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2698,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3522,Z894,Z894⟩,⟨Z1459,Z4039,Z1459,Z1459⟩,(R Z2112 u106 106)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2846,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1013,Z3722,Z1013,Z1013⟩,⟨Z1569,Z4108,Z1569,Z1569⟩,Z2303⟩,⟨⟨Z550,(R (R Z3102 u122 122) u123 123),Z550,Z550⟩,⟨Z1172,Z3898,Z1172,Z1172⟩,Z1718,Z2435⟩,⟨⟨(R u7 Z703 7),Z3327,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1360,Z3966,Z1360,Z1360⟩,Z1848,Z2604⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2756,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z3578,Z925,Z925⟩,⟨Z1486,Z4056,Z1486,Z1486⟩,Z2203⟩,⟨⟨Z421,Z2869,Z421,Z421⟩,⟨(R Z1054 u69 69),Z3775,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1589,Z4126,Z1589,Z1589⟩,(R Z2354 u62 62)⟩,⟨⟨Z577,(R Z3236 u59 59),Z577,Z577⟩,⟨Z1210,Z3914,Z1210,Z1210⟩,Z1760,Z2462⟩,⟨⟨Z746,Z3380,Z746,Z746⟩,⟨Z1383,Z3986,Z1383,Z1383⟩,(R u6 Z1924 6),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u126 Z2793 126),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z957,Z3619,Z957,Z957⟩,⟨Z1518,Z4073,Z1518,Z1518⟩,Z2231⟩,⟨⟨Z475,Z2897,Z475,Z475⟩,⟨(R u70 Z1093 70),Z3817,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1614,Z4144,Z1614,Z1614⟩,Z2389⟩,⟨⟨Z610,Z3273,Z610,Z610⟩,⟨(R u58 Z1287 58),Z3930,(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z1795,Z2486⟩,⟨⟨Z790,Z3427,Z790,Z790⟩,⟨Z1406,Z4003,Z1406,Z1406⟩,(R u7 Z1978 7),Z2659⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2818,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z986,Z3663,Z986,Z986⟩,⟨Z1543,(R Z4091 u106 106),Z1543,Z1543⟩,Z2257⟩,⟨⟨Z507,(R u58 (R u57 Z2949 57) 58),Z507,Z507⟩,⟨Z1132,Z3862,Z1132,Z1132⟩,⟨(R u1 Z1644 1),Z4166,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2415⟩,⟨⟨(R u70 Z661 70),(R u126 Z3303 126),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1320 u122 122),Z3949,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1827,Z2570⟩,⟨⟨Z847,Z3470,Z847,Z847⟩,⟨Z1422,Z4022,Z1422,Z1422⟩,Z2034,Z2682⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 Z2710 37),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3531,Z898,Z898⟩,⟨Z1466,Z4043,Z1466,Z1466⟩,(R u58 Z2137 58)⟩,⟨⟨(R u1 Z379 1),Z2853,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1027 u5 5),Z3737,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1573,(R Z4113 u106 106),Z1573,Z1573⟩,(R (R Z2323 u101 101) u125 125)⟩,⟨⟨Z554,(R u126 Z3200 126),Z554,Z554⟩,⟨Z1181,Z3902,Z1181,Z1181⟩,(R Z1741 u106 106),Z2445⟩,⟨⟨(R u71 Z717 71),Z3335,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1371 u123 123),Z3971,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u37 Z1860 37),(R (R Z2618 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2766,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z931,Z3593,Z931,Z931⟩,⟨(R Z1505 u62 62),Z4060,(R Z1505 u62 62),(R Z1505 u62 62)⟩,(R Z2219 u123 123)⟩,⟨⟨Z433,Z2880,Z433,Z433⟩,⟨(R u6 Z1060 6),Z3786,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1599,Z4131,Z1599,Z1599⟩,(R u126 Z2363 126)⟩,⟨⟨Z583,Z3247,Z583,Z583⟩,⟨Z1215,(R Z3918 u106 106),Z1215,Z1215⟩,Z1772,Z2468⟩,⟨⟨Z755,Z3386,Z755,Z755⟩,⟨Z1387,Z3990,Z1387,Z1387⟩,(R u70 Z1947 70),Z2647⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2802,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z972,Z3641,Z972,Z972⟩,⟨(R u126 Z1523 126),Z4078,(R u126 Z1523 126),(R u126 Z1523 126)⟩,Z2235⟩,⟨⟨Z481,Z2905,Z481,Z481⟩,⟨(R u70 Z1100 70),Z3828,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1620,Z4149,Z1620,Z1620⟩,Z2394⟩,⟨⟨Z619,Z3283,Z619,Z619⟩,⟨Z1297,Z3934,Z1297,Z1297⟩,Z1799,(R u121 Z2522 121)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3434,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1410,Z4008,Z1410,Z1410⟩,(R u71 Z2002 71),Z2664⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2824,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z993,Z3691,Z993,Z993⟩,⟨Z1547,Z4095,Z1547,Z1547⟩,Z2267⟩,⟨⟨Z516,(R u58 (R u57 Z2956 57) 58),Z516,Z516⟩,⟨(R u71 Z1146 71),Z3868,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1675 65),Z2420⟩,⟨⟨(R u70 Z670 70),Z3307,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1330,Z3953,Z1330,Z1330⟩,Z1831,Z2577⟩,⟨⟨Z860,Z3489,Z860,Z860⟩,⟨Z1428,Z4026,Z1428,Z1428⟩,Z2051,Z2686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z878,Z3509,Z878,Z878⟩,⟨(R (R Z1450 u25 25) u61 61),Z4032,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2062⟩,⟨⟨Z315,Z2838,Z315,Z315⟩,⟨Z999,Z3712,Z999,Z999⟩,⟨Z1561,Z4101,Z1561,Z1561⟩,(R Z2272 u106 106)⟩,⟨⟨Z526,Z3095,Z526,Z526⟩,⟨(R u71 Z1155 71),Z3883,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1693,Z2427⟩,⟨⟨(R u70 Z679 70),Z3317,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1347 u59 59),(R Z3958 u106 106),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1837,(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2747 u101 101) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z905,Z3563,Z905,Z905⟩,⟨(R Z1478 u125 125),Z4049,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨(R u65 Z403 65),Z2858,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1039,Z3758,Z1039,Z1039⟩,⟨Z1581,(R Z4118 u106 106),Z1581,Z1581⟩,Z2329⟩,⟨⟨Z562,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z562,Z562⟩,⟨Z1193,Z3907,Z1193,Z1193⟩,Z1748,Z2455⟩,⟨⟨(R u71 Z727 71),Z3352,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1376,Z3978,Z1376,Z1376⟩,Z1905,Z2626⟩⟩,⟨⟨⟨Z163,(R u126 Z2784 126),Z163,Z163⟩,⟨Z942,Z3603,Z942,Z942⟩,⟨Z1510,(R Z4066 u106 106),Z1510,Z1510⟩,Z2224⟩,⟨⟨Z453,Z2885,Z453,Z453⟩,⟨(R u6 Z1074 6),Z3801,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1607,Z4136,Z1607,Z1607⟩,Z2382⟩,⟨⟨Z592,(R Z3262 u123 123),Z592,Z592⟩,⟨(R u121 Z1255 121),Z3923,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1778,Z2474⟩,⟨⟨Z771,Z3405,Z771,Z771⟩,⟨Z1393,Z3995,Z1393,Z1393⟩,Z1958,Z2652⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2810,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z977,Z3652,Z977,Z977⟩,⟨Z1535,Z4083,Z1535,Z1535⟩,Z2240⟩,⟨⟨Z493,Z2910,Z493,Z493⟩,⟨(R u7 Z1116 7),Z3847,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨Z1634,Z4155,Z1634,Z1634⟩,Z2401⟩,⟨⟨(R Z630 u69 69),(R u126 Z3294 126),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1306,Z3942,Z1306,Z1306⟩,Z1809,(R u121 Z2531 121)⟩,⟨⟨(R u65 Z830 65),Z3443,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1415,Z4015,Z1415,Z1415⟩,Z2016,Z2675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2695,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z3515,Z886,Z886⟩,⟨Z1455,Z4036,Z1455,Z1455⟩,(R u121 Z2106 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2843,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,Z3718,Z1003,Z1003⟩,⟨Z1565,Z4105,Z1565,Z1565⟩,Z2280⟩,⟨⟨Z534,(R (R Z3099 u122 122) u123 123),Z534,Z534⟩,⟨Z1167,Z3895,Z1167,Z1167⟩,Z1705,Z2432⟩,⟨⟨(R u7 Z691 7),Z3321,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1353,Z3963,Z1353,Z1353⟩,Z1842,(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z2752 u101 101) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z916,Z3574,Z916,Z916⟩,⟨Z1482,Z4053,Z1482,Z1482⟩,Z2197⟩,⟨⟨(R u65 Z411 65),Z2863,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1048,Z3762,Z1048,Z1048⟩,⟨Z1585,Z4123,Z1585,Z1585⟩,Z2336⟩,⟨⟨Z568,(R (R Z3233 u59 59) u61 61),Z568,Z568⟩,⟨Z1202,Z3911,Z1202,Z1202⟩,Z1754,Z2459⟩,⟨⟨Z735,Z3375,Z735,Z735⟩,⟨Z1380,Z3983,Z1380,Z1380⟩,(R u6 Z1918 6),Z2636⟩⟩,⟨⟨⟨Z189,(R u126 Z2788 126),Z189,Z189⟩,⟨Z949,Z3616,Z949,Z949⟩,⟨(R u126 Z1514 126),Z4070,(R u126 Z1514 126),(R u126 Z1514 126)⟩,Z2228⟩,⟨⟨(R Z472 u106 106),Z2891,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u70 Z1086 70),Z3808,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1611,Z4141,Z1611,Z1611⟩,Z2386⟩,⟨⟨(R Z601 u5 5),Z3270,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1261 121),Z3927,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1786,Z2483⟩,⟨⟨Z786,Z3422,Z786,Z786⟩,⟨Z1403,Z4000,Z1403,Z1403⟩,(R u37 (R u7 Z1974 7) 37),Z2656⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2814,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z981,Z3658,Z981,Z981⟩,⟨Z1539,Z4087,Z1539,Z1539⟩,Z2254⟩,⟨⟨Z503,(R u121 Z2944 121),Z503,Z503⟩,⟨(R u7 Z1127 7),Z3859,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨Z1638,Z4161,Z1638,Z1638⟩,Z2412⟩,⟨⟨(R u6 Z647 6),Z3299,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1317 u122 122),Z3946,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1824,Z2560⟩,⟨⟨(R u65 Z837 65),Z3463,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1419,Z4019,Z1419,Z1419⟩,Z2025,Z2679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2700,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z3524,Z895,Z895⟩,⟨Z1460,Z4040,Z1460,Z1460⟩,(R u58 Z2131 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2847,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1019,Z3724,Z1019,Z1019⟩,⟨Z1570,Z4109,Z1570,Z1570⟩,Z2306⟩,⟨⟨Z551,(R Z3104 u122 122),Z551,Z551⟩,⟨Z1174,Z3899,Z1174,Z1174⟩,Z1722,Z2438⟩,⟨⟨(R u7 Z704 7),Z3328,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1365,Z3967,Z1365,Z1365⟩,Z1849,Z2613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2757,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,Z3579,Z926,Z926⟩,⟨Z1487,Z4057,Z1487,Z1487⟩,Z2205⟩,⟨⟨Z424,Z2872,Z424,Z424⟩,⟨(R Z1055 u69 69),Z3776,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1591,Z4127,Z1591,Z1591⟩,Z2357⟩,⟨⟨Z578,(R (R Z3237 u59 59) u61 61),Z578,Z578⟩,⟨Z1212,Z3915,Z1212,Z1212⟩,Z1763,Z2464⟩,⟨⟨Z749,Z3382,Z749,Z749⟩,⟨Z1384,Z3987,Z1384,Z1384⟩,(R u6 Z1925 6),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u126 Z2794 126),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z958,Z3620,Z958,Z958⟩,⟨Z1519,Z4074,Z1519,Z1519⟩,Z2232⟩,⟨⟨Z477,Z2898,Z477,Z477⟩,⟨(R u70 Z1095 70),Z3823,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1615,Z4146,Z1615,Z1615⟩,Z2390⟩,⟨⟨Z612,Z3274,Z612,Z612⟩,⟨(R u58 Z1289 58),Z3931,(R u58 Z1289 58),(R u58 Z1289 58)⟩,Z1796,Z2487⟩,⟨⟨Z791,Z3430,Z791,Z791⟩,⟨Z1407,Z4004,Z1407,Z1407⟩,(R u71 Z1991 71),Z2660⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2819,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z987,Z3665,Z987,Z987⟩,⟨Z1544,Z4092,Z1544,Z1544⟩,Z2258⟩,⟨⟨Z510,(R u58 (R u57 Z2950 57) 58),Z510,Z510⟩,⟨(R u71 Z1139 71),Z3863,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u37 (R u1 Z1647 1) 37),Z2416⟩,⟨⟨(R u70 Z664 70),(R u126 Z3304 126),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1321 u122 122),Z3950,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1828,Z2571⟩,⟨⟨Z849,Z3472,Z849,Z849⟩,⟨Z1423,Z4023,Z1423,Z1423⟩,Z2035,Z2683⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z2722 u49 49) u61 61),Z35,Z35⟩,⟨Z899,Z3534,Z899,Z899⟩,⟨Z1468,Z4044,Z1468,Z1468⟩,(R Z2139 u41 41)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z2854,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1032,Z3738,Z1032,Z1032⟩,⟨Z1575,(R Z4114 u106 106),Z1575,Z1575⟩,(R Z2325 u125 125)⟩,⟨⟨Z555,(R u126 Z3204 126),Z555,Z555⟩,⟨Z1184,Z3903,Z1184,Z1184⟩,(R Z1743 u106 106),Z2446⟩,⟨⟨(R u71 Z720 71),Z3337,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1372 u123 123),Z3972,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u37 Z1866 37),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2778 u62 62),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z933,Z3594,Z933,Z933⟩,⟨(R Z1506 u62 62),Z4062,(R Z1506 u62 62),(R Z1506 u62 62)⟩,(R Z2220 u123 123)⟩,⟨⟨Z434,Z2881,Z434,Z434⟩,⟨(R u6 Z1065 6),Z3787,(R u6 Z1065 6),(R u6 Z1065 6)⟩,⟨Z1601,Z4132,Z1601,Z1601⟩,(R u126 Z2365 126)⟩,⟨⟨Z584,Z3257,Z584,Z584⟩,⟨(R u121 Z1246 121),Z3919,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1773,Z2469⟩,⟨⟨Z758,Z3388,Z758,Z758⟩,⟨Z1388,Z3991,Z1388,Z1388⟩,(R u70 Z1949 70),Z2648⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2806,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z973,Z3644,Z973,Z973⟩,⟨(R u126 Z1525 126),(R Z4079 u106 106),(R u126 Z1525 126),(R u126 Z1525 126)⟩,Z2236⟩,⟨⟨Z484,Z2906,Z484,Z484⟩,⟨(R u70 Z1102 70),Z3829,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1622,Z4150,Z1622,Z1622⟩,Z2395⟩,⟨⟨Z622,Z3284,Z622,Z622⟩,⟨Z1298,Z3937,Z1298,Z1298⟩,Z1800,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z821 65),Z3436,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1411,Z4009,Z1411,Z1411⟩,(R u71 Z2003 71),Z2665⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2833,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z994,Z3696,Z994,Z994⟩,⟨Z1549,Z4096,Z1549,Z1549⟩,Z2268⟩,⟨⟨Z519,(R (R u58 Z2972 58) u62 62),Z519,Z519⟩,⟨(R u71 Z1148 71),Z3875,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1676 65),Z2421⟩,⟨⟨(R u70 Z673 70),Z3308,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1339,Z3954,Z1339,Z1339⟩,Z1833,Z2579⟩,⟨⟨Z870,Z3491,Z870,Z870⟩,⟨Z1431,Z4027,Z1431,Z1431⟩,Z2054,Z2687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2692,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3510,Z880,Z880⟩,⟨(R (R Z1451 u25 25) u61 61),Z4033,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2063⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2839,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z3713,Z1000,Z1000⟩,⟨Z1562,(R Z4102 u106 106),Z1562,Z1562⟩,(R Z2275 u106 106)⟩,⟨⟨Z527,Z3096,Z527,Z527⟩,⟨(R u71 Z1156 71),Z3884,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1695,Z2429⟩,⟨⟨Z682,Z3318,Z682,Z682⟩,⟨(R (R Z1348 u25 25) u59 59),Z3959,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1839,(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2748 u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z907,Z3564,Z907,Z907⟩,⟨(R Z1479 u125 125),Z4050,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2194 u41 41) u59 59)⟩,⟨⟨(R u65 Z405 65),Z2859,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,Z3759,Z1041,Z1041⟩,⟨Z1582,(R Z4119 u106 106),Z1582,Z1582⟩,Z2330⟩,⟨⟨Z563,(R u126 (R Z3210 u122 122) 126),Z563,Z563⟩,⟨Z1194,Z3908,Z1194,Z1194⟩,Z1749,Z2456⟩,⟨⟨(R u71 Z729 71),Z3353,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1377,Z3980,Z1377,Z1377⟩,(R u37 (R u6 Z1909 6) 37),Z2627⟩⟩,⟨⟨⟨Z164,Z2785,Z164,Z164⟩,⟨Z945,Z3613,Z945,Z945⟩,⟨(R u126 Z1511 126),Z4067,(R u126 Z1511 126),(R u126 Z1511 126)⟩,Z2225⟩,⟨⟨Z459,Z2886,Z459,Z459⟩,⟨(R u6 Z1076 6),Z3803,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1608,Z4137,Z1608,Z1608⟩,Z2383⟩,⟨⟨Z593,(R (R Z3263 u123 123) u125 125),Z593,Z593⟩,⟨(R u121 Z1257 121),Z3924,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1780,Z2475⟩,⟨⟨Z777,Z3410,Z777,Z777⟩,⟨Z1394,Z3996,Z1394,Z1394⟩,(R u37 (R u7 Z1962 7) 37),Z2653⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2811,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z3653,Z978,Z978⟩,⟨Z1536,Z4084,Z1536,Z1536⟩,Z2241⟩,⟨⟨Z495,Z2911,Z495,Z495⟩,⟨(R u7 Z1118 7),Z3849,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨Z1635,Z4157,Z1635,Z1635⟩,Z2409⟩,⟨⟨Z633,Z3295,Z633,Z633⟩,⟨Z1307,Z3943,Z1307,Z1307⟩,Z1820,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z832 65),Z3445,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1416,Z4016,Z1416,Z1416⟩,Z2019,Z2676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3517,Z889,Z889⟩,⟨Z1456,(R Z4037 u106 106),Z1456,Z1456⟩,(R u121 Z2107 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2844,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z3719,Z1004,Z1004⟩,⟨Z1566,Z4106,Z1566,Z1566⟩,(R u37 Z2285 37)⟩,⟨⟨Z537,(R (R Z3100 u122 122) u123 123),Z537,Z537⟩,⟨Z1168,Z3896,Z1168,Z1168⟩,Z1707,Z2433⟩,⟨⟨(R u7 Z694 7),Z3322,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1354,Z3964,Z1354,Z1354⟩,Z1846,Z2594⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2753,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,Z3575,Z919,Z919⟩,⟨Z1483,Z4054,Z1483,Z1483⟩,Z2200⟩,⟨⟨(R u65 Z412 65),Z2865,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1051 u69 69),Z3763,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1586,Z4124,Z1586,Z1586⟩,Z2340⟩,⟨⟨Z574,(R (R Z3234 u59 59) u61 61),Z574,Z574⟩,⟨Z1204,Z3912,Z1204,Z1204⟩,Z1757,Z2460⟩,⟨⟨Z739,Z3376,Z739,Z739⟩,⟨Z1381,Z3984,Z1381,Z1381⟩,(R u6 Z1920 6),Z2639⟩⟩,⟨⟨⟨Z190,(R u126 Z2790 126),Z190,Z190⟩,⟨Z950,Z3617,Z950,Z950⟩,⟨(R u126 Z1516 126),Z4071,(R u126 Z1516 126),(R u126 Z1516 126)⟩,Z2229⟩,⟨⟨(R Z473 u106 106),Z2893,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u70 Z1089 70),Z3809,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1612,Z4142,Z1612,Z1612⟩,Z2387⟩,⟨⟨(R Z602 u5 5),Z3271,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1263,Z3928,Z1263,Z1263⟩,Z1789,Z2484⟩,⟨⟨Z787,Z3424,Z787,Z787⟩,⟨Z1404,Z4001,Z1404,Z1404⟩,(R u7 Z1976 7),Z2657⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2815,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z984,Z3660,Z984,Z984⟩,⟨Z1540,Z4089,Z1540,Z1540⟩,Z2255⟩,⟨⟨Z504,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z504,Z504⟩,⟨(R u7 Z1129 7),Z3860,(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨Z1639,Z4162,Z1639,Z1639⟩,Z2413⟩,⟨⟨(R u6 Z648 6),(R u126 Z3301 126),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1318 u122 122),Z3947,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1825,(R Z2564 u49 49)⟩,⟨⟨Z840,Z3467,Z840,Z840⟩,⟨Z1420,Z4020,Z1420,Z1420⟩,Z2028,Z2680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u37 Z2703 37),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z3525,Z896,Z896⟩,⟨Z1462,Z4041,Z1462,Z1462⟩,Z2135⟩,⟨⟨Z368,Z2849,Z368,Z368⟩,⟨Z1022,Z3733,Z1022,Z1022⟩,⟨Z1571,Z4110,Z1571,Z1571⟩,Z2309⟩,⟨⟨Z552,(R u126 Z3198 126),Z552,Z552⟩,⟨Z1176,Z3900,Z1176,Z1176⟩,Z1725,Z2439⟩,⟨⟨Z709,Z3331,Z709,Z709⟩,⟨Z1369,Z3968,Z1369,Z1369⟩,Z1850,(R (R Z2615 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2760,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z3589,Z928,Z928⟩,⟨Z1492,Z4058,Z1492,Z1492⟩,Z2214⟩,⟨⟨Z425,Z2875,Z425,Z425⟩,⟨(R Z1056 u69 69),Z3778,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1595,Z4128,Z1595,Z1595⟩,(R u126 Z2358 126)⟩,⟨⟨Z579,Z3245,Z579,Z579⟩,⟨Z1213,Z3916,Z1213,Z1213⟩,Z1768,Z2466⟩,⟨⟨Z751,Z3384,Z751,Z751⟩,⟨Z1385,Z3988,Z1385,Z1385⟩,(R u70 Z1944 70),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u126 Z2796 126),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z959,Z3632,Z959,Z959⟩,⟨(R u126 Z1520 126),Z4076,(R u126 Z1520 126),(R u126 Z1520 126)⟩,Z2233⟩,⟨⟨Z478,Z2902,Z478,Z478⟩,⟨(R u70 Z1097 70),Z3826,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1616,Z4147,Z1616,Z1616⟩,Z2392⟩,⟨⟨Z613,Z3281,Z613,Z613⟩,⟨(R Z1290 u25 25),Z3932,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1797,(R u121 Z2516 121)⟩,⟨⟨Z792,Z3432,Z792,Z792⟩,⟨Z1408,Z4006,Z1408,Z1408⟩,(R u71 Z1993 71),Z2662⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2821,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z988,Z3670,Z988,Z988⟩,⟨Z1545,Z4093,Z1545,Z1545⟩,Z2259⟩,⟨⟨Z512,(R u58 (R u57 Z2954 57) 58),Z512,Z512⟩,⟨(R u71 Z1142 71),Z3864,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u37 (R u1 Z1653 1) 37),Z2418⟩,⟨⟨(R u70 Z667 70),(R u126 Z3305 126),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1322,Z3951,Z1322,Z1322⟩,Z1829,Z2573⟩,⟨⟨Z856,Z3479,Z856,Z856⟩,⟨Z1426,Z4024,Z1426,Z1426⟩,Z2048,Z2684⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2730,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z900,Z3543,Z900,Z900⟩,⟨Z1471,Z4045,Z1471,Z1471⟩,Z2170⟩,⟨⟨(R u65 Z396 65),Z2855,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1034,Z3739,Z1034,Z1034⟩,⟨Z1576,(R Z4115 u106 106),Z1576,Z1576⟩,(R (R Z2326 u101 101) u125 125)⟩,⟨⟨Z557,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z557,Z557⟩,⟨Z1187,Z3904,Z1187,Z1187⟩,(R Z1744 u106 106),Z2449⟩,⟨⟨(R u71 Z721 71),Z3339,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1373 u123 123),Z3973,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u37 Z1869 37),(R (R Z2620 u49 49) u59 59)⟩⟩,⟨⟨⟨Z141,(R Z2779 u62 62),Z141,Z141⟩,⟨Z935,Z3596,Z935,Z935⟩,⟨(R Z1507 u62 62),Z4063,(R Z1507 u62 62),(R Z1507 u62 62)⟩,(R Z2221 u123 123)⟩,⟨⟨Z437,Z2882,Z437,Z437⟩,⟨(R u6 Z1067 6),Z3789,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1602,Z4133,Z1602,Z1602⟩,(R u126 Z2369 126)⟩,⟨⟨Z586,(R (R Z3258 u123 123) u125 125),Z586,Z586⟩,⟨(R u121 Z1249 121),Z3920,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1774,Z2471⟩,⟨⟨Z760,Z3390,Z760,Z760⟩,⟨Z1389,Z3992,Z1389,Z1389⟩,(R u70 Z1950 70),Z2649⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2807,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z974,Z3645,Z974,Z974⟩,⟨(R u126 Z1526 126),Z4080,(R u126 Z1526 126),(R u126 Z1526 126)⟩,Z2237⟩,⟨⟨Z486,Z2907,Z486,Z486⟩,⟨(R u70 Z1103 70),Z3830,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1623,Z4152,Z1623,Z1623⟩,Z2396⟩,⟨⟨Z625,(R u126 Z3291 126),Z625,Z625⟩,⟨Z1300,Z3938,Z1300,Z1300⟩,Z1801,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z824 65),Z3437,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1412,Z4010,Z1412,Z1412⟩,(R u71 Z2004 71),Z2666⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2834,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z995,Z3707,Z995,Z995⟩,⟨Z1550,Z4097,Z1550,Z1550⟩,Z2269⟩,⟨⟨Z521,Z3052,Z521,Z521⟩,⟨(R u71 Z1150 71),Z3880,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1681 65),Z2422⟩,⟨⟨(R u70 Z674 70),Z3309,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1344 u25 25) u59 59),Z3955,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1834,Z2580⟩,⟨⟨Z873,Z3500,Z873,Z873⟩,⟨Z1436,Z4028,Z1436,Z1436⟩,Z2059,Z2688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095578 ok1095578)
