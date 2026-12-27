import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2185368 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16913031292) (lf 155655) (lf 155655)) (lf 1044931881915957384) (lf 121510599237829) (lf 3391797)) (node (lf 3288604689) (lf 105015642742935) (lf 68725718556701) (lf 3424613)) (node (lf 7895918115861830975622) (lf 140200551866551) (lf 128108541313192) (lf 14227767303)) (node (lf 6375596055) (lf 8560262142083443769540) (lf 1711436586065690716) (lf 12886310976))) (node (node (node (lf 882786900221427845) (lf 15034081376) (lf 882786900221427845) (lf 882786900221427845)) (lf 8707709976289488486540) (lf 119311441764553) (lf 3375425)) (node (lf 1812127763) (lf 136901614182553) (lf 121510330736797) (lf 3457393)) (node (lf 119309428072601) (lf 106115691389105) (lf 139104127393965) (lf 100065759117336)) (node (lf 35736342732817) (lf 7315497029) (lf 3293443) (lf 109963377180726))) (node (node (node (lf 110510650499205) (lf 138552827412566) (lf 110510650499205) (lf 110510650499205)) (lf 16040468655) (lf 136904298930329) (lf 3490121)) (node (lf 10182981046451145187346) (lf 104466155389082) (lf 123709823844560) (lf 3219847)) (node (lf 120407194837147) (lf 46734412161093) (lf 1657385143260282928) (lf 100066027552796)) (node (lf 88521223381137) (lf 778319) (lf 3260687) (lf 116560715481146))) (node (node (lf 253969) (lf 106114751766673) (lf 14832853147) (lf 3490135)) (node (lf 30238650327059) (lf 35738356211743) (lf 1612349146651181094) (lf 1409159)) (node (lf 121506840682651) (lf 98531217821735768159698950) (lf 3080313) (lf 12215189558)) (node (lf 1324087980348203014) (lf 1008921229322190992) (lf 3244315) (lf 138551351017536)))) (node (node (node (node (lf 1204357) (lf 116561655005256) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 52232641372183) (lf 3522869)) (node (lf 10805715085) (lf 101167352037526) (lf 105181121517887267174711324) (lf 3359079)) (node (lf 13745439023113) (lf 140200551833759) (lf 7449960547) (lf 15033171975)) (node (lf 12819112095) (lf 8560262142083443769480) (lf 139104060407996) (lf 1409103))) (node (node (node (lf 319495) (lf 16913129596) (lf 319495) (lf 319495)) (lf 3288719403) (lf 123709622509721) (lf 3522881)) (node (lf 10403094675) (lf 1116998273120665752) (lf 53332690001951) (lf 3391859)) (node (lf 7969822186296669536392) (lf 869299194305118368) (lf 7449960551) (lf 13087473688)) (node (lf 53328528744465) (lf 15906513101) (lf 3449251) (lf 117659958689846))) (node (node (node (lf 92919001391241) (lf 138553498501216) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 9150562459341049888920) (lf 3293515)) (node (lf 86321931657349) (lf 139100906021037) (lf 1013430876934635680) (lf 3441021)) (node (lf 102815008776339) (lf 11953868503918762827842) (lf 1007699) (lf 13087506460)) (node (lf 123705863938193) (lf 1958095) (lf 3178773) (lf 136351925076026))) (node (node (lf 1187975) (lf 417811) (lf 68725987057755) (lf 3342685)) (node (lf 84022336846697872777953286) (lf 11732412989545260630046) (lf 128108608413863) (lf 12483354682)) (node (lf 8117414157133615939732) (lf 8486466157489704943750) (lf 16712016089) (lf 1597608)) (node (lf 100617059377319) (lf 6107619411) (lf 3522845) (lf 1695811)))) (node (node (node (node (lf 1335431) (lf 136352864600136) (lf 1335431) (lf 1335431)) (lf 95669055742114) (lf 1540282755446259734) (lf 3522871)) (node (lf 11879587985) (lf 106115288719513) (lf 121510733455517) (lf 3211631)) (node (lf 1261021641035644936) (lf 35738356162593) (lf 1941613) (lf 16644104312)) (node (lf 1318945) (lf 1794253) (lf 17114710206) (lf 15033794656))) (node (node (node (lf 1368199) (lf 123159530176596) (lf 1368199) (lf 1368199)) (lf 3154468903) (lf 123709622493385) (lf 3227973)) (node (lf 1677893651) (lf 11585104751532957909018) (lf 1843297) (lf 3375481)) (node (lf 32437673631771) (lf 1597507) (lf 140203773452463) (lf 116558433779736)) (node (lf 87046200935750735069642768) (lf 13758931085) (lf 3211529) (lf 138550679928886))) (node (node (node (lf 1155085) (lf 138555109113976) (lf 1155085) (lf 1155085)) (lf 4362477615) (lf 6376104027) (lf 3391829)) (node (lf 954846693886673028) (lf 139101174472861) (lf 7315677253) (lf 3383707)) (node (lf 18143888236565) (lf 117111747289221) (lf 679987) (lf 116558702215196)) (node (lf 123708011454617) (lf 6510223437) (lf 3227927) (lf 13087801408))) (node (node (lf 1433735) (lf 20669939732) (lf 68725718605853) (lf 3318163)) (node (lf 100615582834835) (lf 140200686117051) (lf 127558852591782) (lf 1597447)) (node (lf 1302559) (lf 1477220814650114056) (lf 8389615675) (lf 14228455508)) (node (lf 127005875364007) (lf 51132995624981) (lf 3227943) (lf 14228676692)))) (node (node (node (node (lf 873787397950718084) (lf 14228774996) (lf 873787397950718084) (lf 873787397950718084)) (lf 130303739125901) (lf 118761685827734) (lf 3522875)) (node (lf 1204243) (lf 136901614297241) (lf 139103322218701) (lf 3342703)) (node (lf 88520954929289) (lf 1441187619047604256) (lf 1024109) (lf 2080903)) (node (lf 53328528793625) (lf 5436448837) (lf 3227907) (lf 102266795671606))) (node (node (node (lf 1188963496839159814) (lf 17047388244) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 7449468967) (lf 119311307448473) (lf 3375433)) (node (lf 1946361877) (lf 104466222637226) (lf 1585320401457348688) (lf 3473785)) (node (lf 10404369013426501156891) (lf 811075) (lf 7449976881) (lf 138548666662936)) (node (lf 123705863954589) (lf 8707854109071898083468) (lf 3244301) (lf 13087752250))) (node (node (lf 112711552868493) (lf 106114751783085) (lf 8255168603) (lf 3539285)) (node (lf 47830433718291) (lf 35738356244535) (lf 195720318304324) (lf 10470088732)) (node (lf 10478164980977407000588) (lf 1630279) (lf 2072789) (lf 136349911810076)) (node (lf 11476983971) (lf 6510223377) (lf 3424537) (lf 116561118134336))) (node (node (lf 3288473613) (lf 1396149973036711958) (lf 68725987057741) (lf 3490145)) (node (lf 118209782161559) (lf 140200686117039) (lf 136904835915945) (lf 13422878792)) (node (lf 6375612447) (lf 128107668906183) (lf 68727732019293) (lf 16912810108)) (node (lf 97318121824393) (lf 1531274456545771540) (lf 3309867) (lf 15033983072))))) (node (node (node (node (node (lf 548883) (lf 2080835) (lf 548883) (lf 548883)) (lf 1044936279962468488) (lf 990910679573102740) (lf 3424565)) (node (lf 5436088337) (lf 855785096552431766) (lf 68725718491165) (lf 3457381)) (node (lf 7896026205551422750854) (lf 140200551866543) (lf 136355079848104) (lf 14228185172)) (node (lf 6375858207) (lf 7969930299079227113608) (lf 208915598770268) (lf 1409091))) (node (node (node (lf 1105927) (lf 16643981391) (lf 1105927) (lf 1105927)) (lf 1062952877763674252) (lf 119311441764505) (lf 3408193)) (node (lf 5570224147) (lf 1116998273120780456) (lf 139103053652125) (lf 3482023)) (node (lf 6789122479188201341064) (lf 106115691389089) (lf 16913375436) (lf 102264782405656)) (node (lf 53328528777233) (lf 7315628109) (lf 3326211) (lf 12214460470))) (node (node (node (lf 92919001325701) (lf 17047404630) (lf 92919001325701) (lf 92919001325701)) (lf 11745452199) (lf 136903761928345) (lf 3195211)) (node (lf 86321931657363) (lf 106115557187757) (lf 123709823844512) (lf 3375485)) (node (lf 102814874558611) (lf 5167980613) (lf 202317522141232) (lf 102265050841116)) (node (lf 106113677893785) (lf 909391) (lf 3293455) (lf 117660227125306))) (node (node (lf 253959) (lf 106114751733905) (lf 14765744282) (lf 3359067)) (node (lf 47830836371475) (lf 34638576148527) (lf 1612345298024710182) (lf 12214255623)) (node (lf 86322065875085) (lf 127008023060679) (lf 3080313) (lf 12483625018)) (node (lf 1324114368627269638) (lf 5839167571) (lf 3277083) (lf 17047224384)))) (node (node (node (node (lf 1335429) (lf 117661166649416) (lf 1335429) (lf 1335429)) (lf 163834346455083) (lf 1540282755446358086) (lf 3359031)) (node (lf 14026940557) (lf 855785096552431766) (lf 139103322218715) (lf 3408231)) (node (lf 18143619751945) (lf 7084410014100092207262) (lf 8255299691) (lf 15033491552)) (node (lf 10671579287) (lf 8560262142083443753096) (lf 2089198) (lf 1695916))) (node (node (node (lf 581639) (lf 2080847) (lf 581639) (lf 581639)) (lf 3288719399) (lf 136903762043081) (lf 3547567)) (node (lf 10403111059) (lf 1531963) (lf 52232909938719) (lf 3424627)) (node (lf 7969822190145161576584) (lf 869299194305052832) (lf 7449960495) (lf 109961363914776)) (node (lf 53330676293657) (lf 14027432077) (lf 3514795) (lf 123157516910646))) (node (node (node (lf 110511187435657) (lf 17047486560) (lf 110511187435657) (lf 110511187435657)) (lf 16040452263) (lf 9150593986187843141784) (lf 3342667)) (node (lf 117108525703317) (lf 139100906021021) (lf 843875) (lf 3473789)) (node (lf 981871590655615122) (lf 117111747322053) (lf 1007667) (lf 109961632350236)) (node (lf 123708011454621) (lf 1712209) (lf 3195157) (lf 138550948364346))) (node (node (lf 1302673) (lf 3959873587) (lf 53332555816989) (lf 3211615)) (node (lf 84023517438318590189256710) (lf 106115691405495) (lf 131407143297191) (lf 12885426183)) (node (lf 8117414157133615939724) (lf 1646665) (lf 136904768684216) (lf 13423149128)) (node (lf 127005338443943) (lf 5839151123) (lf 3178785) (lf 1597519)))) (node (node (node (node (lf 1335443) (lf 138551887888456) (lf 1335443) (lf 1335443)) (lf 102266259726498) (lf 119311441649815) (lf 3359035)) (node (lf 14027071633) (lf 136902151184567) (lf 139103053766813) (lf 3244399)) (node (lf 1261025489527685128) (lf 1441187619047604256) (lf 893035) (lf 16912449543)) (node (lf 35736342749213) (lf 1794243) (lf 17114710206) (lf 16644407416))) (node (node (node (lf 1630343) (lf 126458065109076) (lf 1630343) (lf 1630343)) (lf 4228243499) (lf 136904298930389) (lf 3211591)) (node (lf 46730922074131) (lf 11585104751532957843482) (lf 53332690051153) (lf 3408249)) (node (lf 32437539397651) (lf 565315) (lf 131407076245678) (lf 117657945423896)) (node (lf 87046201075363972919820304) (lf 15906611405) (lf 3227913) (lf 17047142454))) (node (node (node (lf 147339658526733) (lf 17047683192) (lf 147339658526733) (lf 147339658526733)) (lf 4362477585) (lf 6241869907) (lf 3424597)) (node (lf 954848892909928580) (lf 139100905906333) (lf 893027) (lf 10200743943)) (node (lf 51129237069845) (lf 954875284611965122) (lf 1666398938913718322) (lf 117658213859356)) (node (lf 123708011454609) (lf 6510223433) (lf 3277079) (lf 109964048269376))) (node (node (lf 1433759) (lf 1499191) (lf 53332555767885) (lf 3375457)) (node (lf 118207768879251) (lf 106115691372719) (lf 1071984270166769830) (lf 1105987)) (node (lf 2214846491) (lf 1477224663142154248) (lf 8255266875) (lf 14362673238)) (node (lf 8486285992611741450374) (lf 46734814781461) (lf 3309863) (lf 14362001475)))) (node (node (node (node (lf 10000343173) (lf 14362001487) (lf 10000343173) (lf 10000343173)) (lf 846773498580123788) (lf 118761685827734) (lf 3244351)) (node (lf 1543675923) (lf 106115288604825) (lf 123709890863261) (lf 3375473)) (node (lf 119307280507017) (lf 175926222913568) (lf 893005) (lf 85772107743256)) (node (lf 53330676293663) (lf 6241787981) (lf 3252619) (lf 105565330604086))) (node (node (node (lf 1188989885118226438) (lf 123159664394326) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 7449600047) (lf 136903762026649) (lf 3408201)) (node (lf 46731190542357) (lf 104466222637210) (lf 1585320401457348640) (lf 3506553)) (node (lf 10404369013426501148690) (lf 1614019) (lf 7449747505) (lf 17046896664)) (node (lf 106113677910169) (lf 1695823) (lf 3162383) (lf 109963645616186))) (node (node (lf 95118293049477) (lf 106114751783081) (lf 6376087579) (lf 3359063)) (node (lf 30238650343447) (lf 35738356244527) (lf 1892455) (lf 1376263)) (node (lf 10478164982626875768844) (lf 56630687899719) (lf 16913465556) (lf 138548935098396)) (node (lf 11409866915) (lf 123709085556937) (lf 3490073) (lf 117660629778496))) (node (node (lf 2214731785) (lf 1396146124410372118) (lf 53332555702301) (lf 3514795)) (node (lf 100615985488019) (lf 140200686117023) (lf 128108608430249) (lf 1695751)) (node (lf 2080595991) (lf 128107132035269) (lf 1711436586065690716) (lf 2080936)) (node (lf 101716168335497) (lf 1531270608053633044) (lf 3326251) (lf 16643981379))))) (node (node (node (node (node (lf 141841429315590) (lf 2080963) (lf 141841429315590) (lf 141841429315590)) (lf 8560118009301034123400) (lf 1761367) (lf 3473717)) (node (lf 5436219409) (lf 104465954168998) (lf 105180088500219139439820828) (lf 3506533)) (node (lf 1253401) (lf 140200551866527) (lf 7315742819) (lf 14362001415)) (node (lf 10805829787) (lf 8560226109437932765320) (lf 16980484317) (lf 1597612))) (node (node (node (lf 73735) (lf 16644694136) (lf 73735) (lf 73735)) (lf 1062952877965025420) (lf 123709622509769) (lf 3440961)) (node (lf 82814444134824463330082835) (lf 1116998273120780440) (lf 9298167940976811344076) (lf 3539313)) (node (lf 7969714099905612644488) (lf 7121298999747529801888) (lf 15906472108) (lf 105563317338136)) (node (lf 53330676293661) (lf 14027432133) (lf 3350935) (lf 13893025846))) (node (node (node (lf 110511187370117) (lf 126458870415456) (lf 110511187370117) (lf 110511187370117)) (lf 12819226795) (lf 9150593986187843240136) (lf 3244363)) (node (lf 117108257235091) (lf 139101174472891) (lf 123709823778976) (lf 3391869)) (node (lf 120407060603027) (lf 5704851525) (lf 202317387923504) (lf 105563585773596)) (node (lf 123705863938201) (lf 1712335) (lf 3358995) (lf 123157785346106))) (node (node (lf 385055) (lf 450611) (lf 1810525) (lf 3244381)) (node (lf 47832446984211) (lf 34638576148511) (lf 1612349146650951718) (lf 12214919222)) (node (lf 6936696433977169445004) (lf 7896134315035445444742) (lf 3080313) (lf 12886278208)) (node (lf 100616656707747) (lf 6107603027) (lf 3391773) (lf 13422362691)))) (node (node (node (node (lf 1597573) (lf 123158724870216) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 1540282755446358038) (lf 3408183)) (node (lf 10805715081) (lf 104465886920854) (lf 123709890977949) (lf 3457383)) (node (lf 10330320810210796666888) (lf 9371810785588751483038) (lf 7449960491) (lf 15436144742)) (node (lf 12819095707) (lf 12175328519692063703106) (lf 17114710206) (lf 14228488276))) (node (node (node (lf 1122439) (lf 2080975) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 119311441666201) (lf 3178821)) (node (lf 84672462880915) (lf 11584834533905444192282) (lf 12913153249393756454942) (lf 3506547)) (node (lf 7969822190145161560200) (lf 869299194036617376) (lf 7449927727) (lf 10201194520)) (node (lf 53330676293649) (lf 14832738501) (lf 3547567) (lf 126456051843126))) (node (node (node (lf 110512261177481) (lf 138553901154406) (lf 110512261177481) (lf 110512261177481)) (lf 16040583343) (lf 9150593986187708924056) (lf 3227987)) (node (lf 117108257235077) (lf 106115557073053) (lf 876643) (lf 3506557)) (node (lf 981886983952621714) (lf 112713432342661) (lf 811091) (lf 10469629980)) (node (lf 106113677861009) (lf 53331750395977) (lf 3227925) (lf 17047175226))) (node (node (lf 1433745) (lf 3691405331) (lf 68725718605909) (lf 3244383)) (node (lf 84023517546408279781031942) (lf 106115691405487) (lf 130857454854342) (lf 12886007872)) (node (lf 8117414155484147122316) (lf 44535120437257) (lf 8389615723) (lf 1376335)) (node (lf 127005875314855) (lf 102157552558725185994768402) (lf 3244321) (lf 1695939)))) (node (node (node (node (lf 1597587) (lf 17047289928) (lf 1597587) (lf 1597587)) (lf 97318390292621) (lf 14497276102) (lf 3391803)) (node (lf 14027202705) (lf 101717107875993) (lf 139103322218709) (lf 3285391)) (node (lf 1261025489527668744) (lf 175926223028272) (lf 8389501035) (lf 16912539772)) (node (lf 53328528793629) (lf 119860593524930) (lf 3162371) (lf 16912842876))) (node (node (node (lf 1122313) (lf 136353669906516) (lf 1122313) (lf 1122313)) (lf 7449468971) (lf 123709622493337) (lf 3227975)) (node (lf 1946329107) (lf 11585104749883086422042) (lf 53332690051105) (lf 3424633)) (node (lf 50031738724379) (lf 581699) (lf 139654017433774) (lf 123155503644696)) (node (lf 88521357631641) (lf 14832738445) (lf 3326217) (lf 105565599039546))) (node (node (node (lf 95117487743109) (lf 17047715964) (lf 95117487743109) (lf 95117487743109)) (lf 1369129474381430800) (lf 8255152219) (lf 3473749)) (node (lf 1237015) (lf 1135011022429847708) (lf 811077) (lf 10201653272)) (node (lf 10477894764999764770828) (lf 918844288368394372) (lf 2072825) (lf 123155772080156)) (node (lf 8265006124671624773776) (lf 53331750363153) (lf 3375385) (lf 12885549120))) (node (node (lf 927837191354318982) (lf 11437260579116744491030) (lf 68725987057749) (lf 3408225)) (node (lf 100615985504407) (lf 106115691372703) (lf 130857387475110) (lf 1597575)) (node (lf 2214846487) (lf 1477224663142137864) (lf 8255135803) (lf 15033761888)) (node (lf 8486322024707362447494) (lf 51132995510293) (lf 3326247) (lf 14362894422)))) (node (node (node (node (lf 13221601413) (lf 14362992726) (lf 13221601413) (lf 13221601413)) (lf 1062952877965025450) (lf 14430027926) (lf 3277119)) (node (lf 1812111379) (lf 136902151184553) (lf 139103322218653) (lf 3408241)) (node (lf 88520954912905) (lf 106115691421881) (lf 8389501005) (lf 11275534360)) (node (lf 35736342732825) (lf 7315529805) (lf 3260675) (lf 12214362166))) (node (node (node (lf 84122371432581) (lf 126458199326806) (lf 84122371432581) (lf 84122371432581)) (lf 11879702699) (lf 136904298930377) (lf 3424585)) (node (lf 5704458261) (lf 855787295844155546) (lf 1585320401457250336) (lf 3539321)) (node (lf 87421711769747) (lf 1630403) (lf 202317522370640) (lf 11275567132)) (node (lf 123705863954585) (lf 663631) (lf 3211535) (lf 12482895930))) (node (node (lf 112711552966797) (lf 106114751766697) (lf 6107586587) (lf 3408215)) (node (lf 47830836387863) (lf 35738356244511) (lf 61029808136231) (lf 1376391)) (node (lf 88521223397525) (lf 98530627489893313900199942) (lf 2039929) (lf 17046929436)) (node (lf 1368103) (lf 123709085524113) (lf 3522841) (lf 123158187999296))) (node (node (lf 3288473609) (lf 1396149973036613654) (lf 68725987057693) (lf 3375461)) (node (lf 118209782210711) (lf 105015911309487) (lf 136904835670185) (lf 1105999)) (node (lf 4228112411) (lf 128107668906181) (lf 208915598884972) (lf 12215222326)) (node (lf 828759099802173576) (lf 12544200348022960848916) (lf 3178801) (lf 16644595832))))) (node (node (node (node (node (lf 1106053) (lf 13422420040) (lf 1106053) (lf 1106053)) (lf 1044936280432255112) (lf 47834326425623) (lf 3506485)) (node (lf 9731940489) (lf 104465954168982) (lf 105181121531399715726917660) (lf 3539301)) (node (lf 18143619768341) (lf 140200551833775) (lf 7315742763) (lf 14362402902)) (node (lf 10805829783) (lf 8560262138234951729288) (lf 16980484285) (lf 13423181896))) (node (node (node (lf 188423) (lf 16912449615) (lf 188423) (lf 188423)) (lf 1433647) (lf 136904298930391) (lf 3506497)) (node (lf 10134659219) (lf 1116994424628641944) (lf 53332690034775) (lf 3359091)) (node (lf 7969822190145161576596) (lf 869299194305118384) (lf 1957999) (lf 10201096216)) (node (lf 35736342700049) (lf 14832771277) (lf 3416479) (lf 116560447045686))) (node (node (node (lf 110512261111941) (lf 136354475212896) (lf 110512261111941) (lf 110512261111941)) (lf 16040452267) (lf 9150593986187843240088) (lf 3260747)) (node (lf 117108525670547) (lf 103916399599773) (lf 123709555343520) (lf 3416479)) (node (lf 120409073885339) (lf 5704884293) (lf 1007715) (lf 10469531676)) (node (lf 106113677893777) (lf 1695943) (lf 3490067) (lf 126456320278586))) (node (node (lf 9961593105864873607174) (lf 483379) (lf 53332555817045) (lf 3277149)) (node (lf 47832447049751) (lf 11732417495893935505438) (lf 131407277777095) (lf 12482723847)) (node (lf 8117288054694580748428) (lf 8486430125394151096454) (lf 3080313) (lf 1376323)) (node (lf 127004935774371) (lf 5704933395) (lf 3490077) (lf 13423370312)))) (node (node (node (node (lf 1204359) (lf 126457259802696) (lf 1204359) (lf 1204359)) (lf 102815948431523) (lf 1540278906820018198) (lf 3506487)) (node (lf 11879456905) (lf 106115288719529) (lf 139103053766869) (lf 3506535)) (node (lf 1261025489527685140) (lf 1581121) (lf 7181459499) (lf 16643981319)) (node (lf 12819095703) (lf 1679555) (lf 2089150) (lf 14362706006))) (node (node (node (lf 1237127) (lf 117661971955796) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 136903762043033) (lf 3195205)) (node (lf 1220629) (lf 11585104751532957909034) (lf 12913148743045081579550) (lf 3252619)) (node (lf 1269787) (lf 869298094524989600) (lf 13503516619794991923246) (lf 13892780056)) (node (lf 87045020344130017658339344) (lf 15906480325) (lf 3178761) (lf 136351656640566))) (node (node (node (lf 110512261243017) (lf 17047535718) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 1794139) (lf 3375445)) (node (lf 117108525670533) (lf 139101174472877) (lf 7181492323) (lf 3539325)) (node (lf 1286173) (lf 117111478853765) (lf 811059) (lf 13892812828)) (node (lf 123705863905425) (lf 5436448841) (lf 3211543) (lf 12885450816))) (node (node (lf 1302663) (lf 417813) (lf 51133398294557) (lf 3277151)) (node (lf 87421443301523) (lf 106115691405471) (lf 130857454854310) (lf 548871)) (node (lf 8117414157133615890572) (lf 1477224663142154308) (lf 8389615707) (lf 1695912)) (node (lf 127005875298467) (lf 1744981) (lf 3211559) (lf 14227767363)))) (node (node (node (node (lf 1597603) (lf 14227767375) (lf 1597603) (lf 1597603)) (lf 130304007577771) (lf 14497276054) (lf 3440955)) (node (lf 7674638256168252833928) (lf 136901614297257) (lf 123709890928797) (lf 3309935)) (node (lf 119307280507029) (lf 175926223028256) (lf 8389501035) (lf 2080775)) (node (lf 35736342749209) (lf 1679437) (lf 3195139) (lf 2080940))) (node (node (node (lf 40133852274697) (lf 138552693194836) (lf 40133852274697) (lf 40133852274697)) (lf 4228243495) (lf 136903762026697) (lf 3342663)) (node (lf 5704425491) (lf 105015911211163) (lf 53332689952801) (lf 3449251)) (node (lf 10404368998033204142098) (lf 680003) (lf 7449976913) (lf 136349643374616)) (node (lf 106113677910173) (lf 15906480269) (lf 3195149) (lf 12482797626))) (node (node (lf 95118293082253) (lf 97318524526761) (lf 6241869851) (lf 3490133)) (node (lf 30238247673875) (lf 1564735) (lf 892997) (lf 10469212167)) (node (lf 10478164982626875818004) (lf 954875284410613892) (lf 2040021) (lf 126454307012636)) (node (lf 8265006124671624741008) (lf 5436416017) (lf 3408153) (lf 13893107776))) (node (node (lf 1187857) (lf 1396149973036711974) (lf 53332555767837) (lf 3440993)) (node (lf 118208171548823) (lf 140200686117047) (lf 136904835915977) (lf 13422362631)) (node (lf 4228128799) (lf 110514274869385) (lf 2072701) (lf 16644374648)) (node (lf 8486322024707295297670) (lf 1531274456545771588) (lf 3195179) (lf 15033172035)))) (node (node (node (node (lf 13221666949) (lf 15033172047) (lf 13221666949) (lf 13221666949)) (lf 1062946280693907596) (lf 123709622509781) (lf 3350935)) (node (lf 5570207763) (lf 136902151184537) (lf 139103053717709) (lf 3441009)) (node (lf 119309428007061) (lf 106115691421873) (lf 8389501005) (lf 11543969816)) (node (lf 53328528777241) (lf 6241755205) (lf 3285391) (lf 13087719478))) (node (node (node (lf 92918464454789) (lf 136353804124246) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 123709622395033) (lf 3457353)) (node (lf 5704491029) (lf 103366643761306) (lf 1585320401323032608) (lf 3187075)) (node (lf 102815008792731) (lf 1613893) (lf 202317522370608) (lf 11544002588)) (node (lf 123708011454623) (lf 647239) (lf 3244303) (lf 13893058618))) (node (node (lf 918828891648401540) (lf 97318390276241) (lf 104576584825608357357961242) (lf 3473751)) (node (lf 47832447000599) (lf 35738356211759) (lf 1612349146651181126) (lf 1409031)) (node (lf 88521223397517) (lf 98531217785703672605851654) (lf 3080313) (lf 1409192)) (node (lf 56628540203047) (lf 941365585509941392) (lf 3195163) (lf 136352327729216))) (node (node (lf 5435957257) (lf 105015777091735) (lf 68725718556749) (lf 3391845)) (node (lf 6715326495144419672198) (lf 105015911309471) (lf 136355080093896) (lf 1695879)) (node (lf 4228112407) (lf 128107668971721) (lf 208915598884956) (lf 12483657786)) (node (lf 1044936280432255142) (lf 1531274456545656852) (lf 3375413) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ee1e8847b097d 0xb84206855104f1 0x138242bc0e70952 0x103a42cc1df0a5a) (w 0xd141fb485b81be 0x1d242ec7bb0f82 0x17f242fc1c90372 0x18022fec5bb0d7e)) (q (w 0x218e35988618d8e 0x1b14432c6c70d65 0x21a62be88678ac2 0x180a435c5710af9) (w 0x1abc322486d8b52 0x21be002838d0b32 0x21c6035806d0615 0x18a2439c6c70ca1))) (q (q (w 0x99413848758b5a 0x21e6351868290ef 0x142cdc59b0b31 0x1eec18087a090f7) (w 0x16f243ec26704ca 0x1403385970d82 0x1ad435b862490ff 0x182a440c565062e)) (q (w 0x221631088838da2 0x19f4443c6d10d11 0x222e44186b09113 0x188c446c6c70d89) (w 0x224618b857f111f 0x2242449c88f062d 0x99c13848918356 0x225e2d58656912b)))) (q (q (q (w 0x9c444cc86d0d91 0x202a44dc2670b02 0xcfc1fd489d885e 0x15942d686bc913f) (w 0x1d2451c6091143 0x7da452c1bf03a6 0x3bc05648a783b2 0x22ae02b82249153)) (q (w 0x22b6270854f04f5 0xec2dd86bf0b5d 0x1a9c2a948af80ce 0x22ce0e780749163) (w 0x1b0a45ac8970c0d 0xbdc2c748b78da2 0x22ee36385d69173 0x22fe08888bd8c02))) (q (q (w 0xe52460c5ad0c11 0x118a461c49b091a 0x2ac07f48c5831a 0x221c35840ff8316) (w 0x232635b86b4918f 0x232e23b81a50975 0x1a72308c5ad0c21 0x188c18d48cd911a)) (q (w 0x23463638674919f 0x189c33cc67b0cf1 0x2356447831a91a7 0x190a46bc2d70b1d) (w 0x19c1c685bd0d82 0x182c36885d491b3 0x1b4434d48db821e 0x110c216883e91bb))))) (q (q (q (q (w 0x1ee4374801891bf 0x1a0635b86808f73 0x2386381881900e9 0x238e150829b0fbd) (w 0x239622184391069 0x1aca3f8c7f10031 0x9740fe48e790e6 0x17da475c29b11d3)) (q (w 0x31409445f78d82 0x218431148ed8872 0x169c359856491df 0x23ce473856491e3) (w 0x234625f88d10ca1 0xffa2efc6c10bbd 0xd8c27848f588ee 0x23e6240858091ef))) (q (q (w 0x18a247dc4650b11 0x228618c86299142 0x12fa47ec4810b05 0xfea47fc5a70cea) (w 0x11f40ad490187c6 0x12fc2d486769207 0xe1c1d28356920b 0xbc42c749078712)) (q (w 0x23d647988f49213 0x19fa485c47711a1 0x243e34e890d8d8e 0x19fa488c25b00e9) (w 0x16b42f4467f90ca 0x21960f282888bd3 0x8fc489c18900e9 0x245e33d86cc922b)))) (q (q (q (w 0x24660f482f30515 0x246e34186a30ca9 0x9da177c2ef00e9 0xcf41c3491d84ca) (w 0x248600c891f8676 0x7f2491c2f70b19 0x1a8c365492583ca 0x24a6221856a924f)) (q (w 0xff4495c5490afd 0x24be2b8857e925b 0x138a498c6290635 0xd8c20c48899112) (w 0x169e2d388ce9267 0x1802467c8f307f5 0x163c42545a78b4e 0x23ce0f682028c03))) (q (q (w 0x179249ac309050d 0x91403a45e58d8e 0x110c27e856a926f 0x24ee0f480749273) (w 0x1a2249ec2eb050d 0xbec03a468991ba 0x24fe19488dd85f2 0x13224a0c5590eb5)) (q (w 0xa8449c43db87b6 0x7a417e82829273 0x251618182b89287 0x203a4a3c301050d) (w 0x95c03a480f8996 0xafc0c489369293 0xbb415c49378576 0x96c193494b841a)))))) (q (q (q (q (q (w 0xbbe17682ee929b 0x86a2d2c5a50c95 0xbfc143494f84ae 0x254e0e2812492a3) (w 0xafa4aac20f057d 0x4fc03a4957827e 0x58c4a7807492b3 0xc043f14163827e)) (q (w 0xc0c1828074929f 0x2576178882c92b7 0x18060de81890c01 0xae22f3c5ab0bcd) (w 0x190c1c6495f85fa 0x25860a180ac8c87 0x25624b1c3630839 0x8344af4959841a))) (q (q (w 0x4fc17f82ba92bf 0x259e4af807512cb 0xae24b4c54b0afd 0x744197496b841e) (w 0x1b2432b892c92db 0x180c30385a90b56 0x16ae35b86528b53 0x7143ee46038d92)) (q (w 0x15441fd46538386 0x25be05e892d84e2 0x25c61b8807f06dd 0x15f24b9c3e30819) (w 0x13ec1b249759132 0xf642a2497786d2 0x1b042cb497984a6 0x244120807492f7)))) (q (q (q (w 0x25f61b184148483 0x184a4bfc1ed09e1 0x64418b48b7916e 0x260e07a80749303) (w 0x3042ca86bf0b91 0x24403a45c9800a 0x261e28c8868930b 0x26262e086950c39)) (q (w 0xcb24c5c06705d2 0x26360e682630536 0x196a4c7c2eb0575 0x23542be465b8da2) (w 0xa413d49918356 0x223c18a4993804e 0x26562b882d90afa 0x218e2af886304e1))) (q (q (w 0x3e4144499784ca 0x6f60de88b29333 0x1aec459c67b0bb5 0x84a4cdc567021e) (w 0x8924cec24303b2 0x167c323499f80ba 0x191e333859f871a 0x7f24d0c1e50509)) (q (w 0x2f41fd41198232 0x2696057816e9347 0x3e44d3c295050d 0x26ae16b82849353) (w 0x24024d6c34507fd 0x11dc4d649af868a 0x6ac08749b1817e 0x26d625a810e9367))))) (q (q (q (q (w 0x13624dbc0f90831 0x22ec32849b98996 0x1916322838c9177 0x12fa4ddc3d3097d) (w 0x239c1fc49bd91a6 0x24c24dfc3e30aca 0x7b414249c1834a 0x271635885649387)) (q (w 0x267a4e3c88b0ac9 0x132c26f499f8a42 0x16f62de80669393 0x17622d6c5ad0bb9) (w 0x14642be45d98d6e 0x273633b89ba9397 0x1a0e26c89270d05 0x17f403349278afa))) (q (q (w 0x96403a425584aa 0xd6c27145fd84c2 0x274606f8278939f 0x15f44e9c8cd0a89) (w 0x160430183f893ab 0x27662a883f893af 0x26e24edc3d306e9 0x77414449b9868a)) (q (w 0x36c06b887e93bb 0x27862a483f893bf 0x27424f1c43d0ad5 0x11d41fc49e5910a) (w 0x27a6027838693cf 0x13624f5c44309fa 0xf8c1a283fb1236 0x45401a81fc93db)))) (q (q (q (w 0x27c628c858293df 0x1ad24f9c0bd0229 0xf4c482c567120a 0x27de2ac885493eb) (w 0x27e625084910729 0x27e24fdc2d70519 0x15fa4fcc805105a 0x261a4fec9e70c06)) (q (w 0xb6418b49ff8ae2 0xa1c12489129403 0x1aec2b349138512 0x20e2501c5db0cf6) (w 0x2e41384a058ab2 0x19ec3038270940f 0x99413d45db8bb6 0x176e2ed81149413))) (q (q (w 0x15fa505c55510a5 0x2f42ed4a0d93c2 0x283e44283168bb7 0x284613888bd0219) (w 0x15fa509c64b0719 0x218a50ac57108fa 0x1b1c32880bf13b2 0xfe250bc5630d66)) (q (w 0x286e1388a19916a 0xc9a50ec427082d 0x23fc3624a1f84ba 0x23fe14789188d8b) (w 0xdbc205865b0c71 0x239c1fb491986b6 0x13f4027838a91cf 0x1abc2d9438b8886))))))) (q (q (q (q (q (q (w 0x1ad435b869e8b67 0x288e23a85829443 0x1ad435b86c90a32 0x1abc3184a258ac6) (w 0x1afc2ca80048c63 0x15c0e0816e8b2b 0xfa4253840a944f 0x28ae0a181689453)) (q (w 0x86a516c20f03b5 0x35420b4a2f841e 0x28ce180858e9463 0x28d6431886712d1) (w 0x107251bc6e900e9 0x218a51cc02f0066 0x219c2bf4a3b8aa2 0x28fe0f6828a947b))) (q (q (w 0x13ba520c867125d 0x1512521c1eb0a62 0xf8c2074a4587a6 0x29264338582948f) (w 0x292e2bf854907ed 0x1adc36386c90ca2 0x160a526c6b50d66 0x25a32bc657122e)) (q (w 0x196c35849178092 0x294646e858e949f 0x2bc1384a5387ba 0xc1c184807494ab) (w 0x2446131891094af 0x1d252cc8b90e49 0xa2a52dc2f505e6 0x3d449d4a5d81aa)))) (q (q (q (w 0x13ca49dc287050a 0xfe252fc3c9078e 0x3cc20b4a6187c6 0x160c26b8a4c94c7) (w 0x299635a86b70d92 0x1582533c5490af5 0x2922532c46514ca 0x239c2b14a698a32)) (q (w 0xa6c19748e787c6 0xb0c178832a94d7 0xd5e19d835694db 0xaea537c05702c9) (w 0x7741004a7188c2 0x29d626b857a94e7 0x19a2e0c6950b81 0x1f324c4c2e71312))) (q (q (w 0xa9c1944a7791ba 0x20b41774a7984ba 0x1bfc1ca4a7b85e2 0x1bfc4614a7d8dea) (w 0x149c2a146f58dea 0x16ec35f85ea8dff 0x6be03381af0bd7 0x492461c41b0e0d)) (q (w 0x17ac0334a7f815e 0x2a0629385928bd7 0x24243ae4a838a86 0x2a1e05f8a34950b) (w 0x265a544c2f10b21 0x2a3639f8a8b817e 0x212a547c2c712cd 0x2f44314a9185ee))))) (q (q (q (q (w 0x2a56433857a9527 0x1f8a54bc04f0259 0xa441974a9994ae 0x28de3df8a369537) (w 0xbdc38c882d14b5 0xbc0188282953b 0x1f3254fc0750507 0x3c40694aa18b1e)) (q (w 0xecc1da82209547 0xed64ec82708443 0x18ac36386090ca2 0xa1a4ecc6bd0d66) (w 0x256c3f14aa581fa 0xe342d285fa954f 0x15f411885070416 0x86a2d2c571055e))) (q (q (w 0x17ee163816b056e 0x2a9a554c24d00e9 0x2a9a555c5fb00ae 0x15c2fd4aa78382) (w 0x1f5c5328aaa8bf7 0x11d43298aab8dda 0x1b242d28276955b 0x1b4435b860b0c26)) (q (w 0x2ab435886b50f6a 0x1f3c236847f0ac6 0x169616b82650faa 0x1bb43eb8aa71555) (w 0x2a9c52087b4954f 0x17822d2c79b0b4a 0x166e09b80050b36 0x9e415880a102f6)))) (q (q (q (w 0x1ac4368860b0c26 0xafa050c57104ca 0x6240c6816b042a 0x97c3b2417b858e) (w 0x1f5c0bdc17b00ea 0x2902553c23f0dda 0x11b40504aad88ea 0x2a9c3da85631482)) (q (w 0x1e6c3e786eb14ca 0x16962d282d7029e 0x6409f80c31151 0x16c106820f00ea) (w 0x15c1638225043a 0x62454c2c7044a 0x289c06180c9145e 0x86a553c2c700ae))) (q (q (w 0x2566163816b12b2 0x256410cc2190571 0x2a9a557c2c71152 0x2abc37687d114ca) (w 0x1bb43eb87d114ca 0x3244b58018954f 0xae2557c2c70186 0x6d403a8ab1841a)) (q (w 0x1f5c1638aa70382 0x27fc3da4aa78dda 0x4dc15a4aa7954e 0x2841c682e50a1e) (w 0x1b44309846d08fe 0x187c32585710d62 0x166435785e10b46 0x225405b8265000a)))))) (q (q (q (q (q (w 0x28635e862b0c12 0x2994287caaf02dd 0x166637687d1058e 0x192e16382150571) (w 0x192c2cc8a250ca5 0x1b444584599954e 0x1ac41f880a11163 0x9942b188631482)) (q (w 0x1f3c37580a18ae2 0x16942cc87b50faa 0x1d922ccc14f0f36 0x177413b81dd13de) (w 0x1af4368862b0c16 0x158c05e82650d62 0xb5c3928aab0322 0x169411f817a8b4b))) (q (q (w 0x5ee37687d714ca 0x6411fc1430575 0x874112820f00b6 0xea404b45a5858e) (w 0x50c06883950036 0x25640b7816b028e 0xb1c10c45dd858e 0x11d453389e68433)) (q (w 0x1774106885f0fba 0x169428882190436 0x1adc36386c90ca2 0xfbc2b186b50d66) (w 0x1bb43eb87d114ca 0x25661638725017a 0x85c3b2825f02c5 0x58e16386ed0fae)))) (q (q (q (w 0x1d41ca80950771 0x7c0b18223041a 0x4fc0a3814301a2 0x1f5c3e8816f02d6) (w 0x1d920b1c2c70dda 0xaf40c2807504ae 0xb1c37687d7042e 0x152451e49ef8122)) (q (w 0x217c3ee847513ce 0x19444f78223041a 0x2f42b186b30d8e 0x1f5c376864b058e) (w 0x5ec4ac864b02c6 0x58e3928a6507de 0xa940b180a10f69 0x1bac2ae814f0b32))) (q (q (w 0x58e3cd87d50f9e 0x1e6c0b18a8b0e89 0x22a410c850e82c7 0x16664a7816282f7) (w 0x1f5c3e88a6502f6 0x2a1a0bdc2c70dda 0x253e3a288a98902 0x7044b3417b82f6)) (q (w 0x253c37687d7058e 0x18520bdc17b02c6 0x23c609782b111e2 0x99c43180af02ce) (w 0x256616b87b500ae 0x154c2be850510dd 0x1b4435b86a70d92 0x99c2b186b10d6a))))) (q (q (q (q (w 0x218c05b83f10ae2 0x1bac23f846d04ce 0x1ed452087d50f9e 0x29020bdc17b0d4f) (w 0x2ab432987450902 0xbfc2fd80748ca7 0x99c43146b585fa 0x1ad4520c7b513df)) (q (w 0x58c37687d714ca 0x1ad60bd8725017a 0x299e05e84811469 0x29042d282190bb9) (w 0xfbc53387450d6a 0x1bb43eb87d114ca 0x17760bd8725017a 0x2ab43ee81c91531))) (q (q (w 0x1bb43eb85990f6a 0x299c3a285dd02c6 0x259a35ac17b0e4a 0x641d78021011a) (w 0x51c0a1815d072a 0x86410d820f0576 0x1bb43eb87d10b4a 0x1d1435a82c70bba)) (q (w 0x58c0bd872514ce 0x5ec39280bd1482 0x1f5c4ac8a5682f7 0x58c53287e30dda) (w 0x253c2cc87b50ae2 0x864325850e8433 0x5ec53282c70fa2 0x85c15c450f8dda)))) (q (q (q (w 0x7c54780950772 0x5bc1f7850f01a2 0x5ac0a383950286 0xb1c376817b0c96) (w 0x58c10c87d714ca 0x85e4a786a70fa2 0x1f5c3298a8f0f69 0x85c04881630dda)) (q (w 0x24448a421982f6 0x29040488a8e8a1f 0x1f5c10c8725017a 0x85c0bd81630dda) (w 0x17ec1774163929e 0x85e23a8a3482f7 0x17fc10cc6d10c25 0x9942b888950562))) (q (q (w 0x130a2ccc7ab0f8a 0x85c2cc832f023e 0x289c0b580af025e 0x5ec16b82cd00ae) (w 0xac431586188b33 0x1696497812f0d9e 0x5a22eec57110d1 0x29da2fdc0af11e2)) (q (w 0x27ba2ccc17b0b32 0x166413385710bf6 0x58c1668a6505ae 0x17ee23a8a948b33) (w 0x20ac40180a10f99 0xb342cc832a8c33 0x58c1668a9b02c6 0xb344ae832a8b33)))))))) (q (q (q (q (q (q (q (w 0x192c05087be8c97 0x1fa437d83bb029e 0xc9417b882c8c97 0x166432587a50522) (w 0x7f22ccc163059a 0x84c10d464b807e 0x29940bd832a8ca7 0x18620bdc163059a)) (q (w 0x1ac4368860b1326 0x182e0a782650ac6 0x2a4068800b0ca5 0x186602b816b02de) (w 0xfbc30588dd05f2 0x165c002460b859a 0x2994305832a8b2f 0x5ec2cc8163059a))) (q (q (w 0x15c097816a8c17 0x184c16b88dd0562 0x1ecc2ff86d10656 0x2f41338571112a) (w 0x5ec30587210f32 0x16640b182cd14ca 0x5a4053841c82f7 0x83c02d80190286)) (q (w 0x2074288821d044a 0x279c2a483e30bf6 0x1b1c32883c70fda 0x208210ec5630d66) (w 0x2843df821d098a 0x1fa43d2872f017a 0x5ec1e283bb0df6 0x58c166814f14ca)))) (q (q (q (w 0xbac195417b8b32 0x8760bd8163059a 0xb34179861914b5 0x29941f7821d0656) (w 0x5ec2cc8163059a 0xf24491882c843b 0x5ee0b1817b043a 0x876002897b0b9d)) (q (w 0x27a21ddc5c100cd 0x37c206459986c6 0x5ec3ae45c187c6 0x17ee0b18a6d1152) (w 0xcb405e82910e35 0x1d7430482f7112a 0x1af4050862b0e82 0x1d1c3a685670e86))) (q (q (w 0x1382050c8a90dae 0x17ec05046098996 0x3fa050c16302f6 0x91c10840ff805e) (w 0x5ee19e836682c7 0xda21b2c33d06c9 0xf2429a4367867a 0xd5619d835486d3)) (q (w 0x7da1a9c33b06a5 0xf2429941f78062 0x7ce01881f28a67 0x229a0fac03103e9) (w 0xbc08145358486 0x40601781008207 0xf7a1f0c3c507c1 0xf2412043c5878a))))) (q (q (q (q (w 0xf7e18085928483 0x3b2075c02701d5 0xac1ae40ed804e 0xd7e015835e86bb) (w 0xe21b0c02b06c1 0x9401d4039804a 0xd2619983488077 0x12ba256c3c10959)) (q (w 0xf0c29744af8782 0xfb619b83ec8a5f 0x3a20f1c02903c5 0xa40f040e9804e) (w 0x182e19e89768bf7 0x22ba0f0c02503c1 0x247c4834613804a 0x18ae01389de8c33))) (q (q (w 0x12328c2951275 0x167400245a38b46 0x162d080048b3b 0x19a2d0c5bf00cd) (w 0x170c03345bb8b76 0x16fe2e380a480cf 0xe32052c5c50149 0x19341f6438d8c92)) (q (w 0x117e331845e87db 0x154a2e1c6a90aa5 0x1ab42a945c58d56 0x29636880a48aa7) (w 0x18fa22fc6d108bd 0x1a8c34645c78d46 0x192635186a08c7f 0x1982320c67b0c81)))) (q (q (q (w 0x19ec2df464d8cf6 0x185636386148b7f 0x18f22e1c6c70b85 0x1adc2e2463d8d6e) (w 0x16ee35f85ba8b8b 0x172a2dbc6c10b6d 0x1b0431745cb8d82 0x165e36085968c5f)) (q (w 0x18d2321c6c10c85 0x1abc2e646358d5e 0x174635785d08b9b 0xfb22f8c6af0be1) (w 0x1a542ce43ed8d5e 0x1633880048b3b 0xe32033c67100cd 0x187c2da438d8ce2))) (q (q (w 0x17d630f85f48b6b 0x622d1c61f0b45 0xe3c00c433b8676 0xcc61988018871f) (w 0x6219ec33d0031 0x1bc400c43938726 0x194e3f580188c3f 0x62330c7e70031)) (q (w 0x1da400c46638f0a 0x19ee40280188ce3 0x62346c7490031 0x1f4400c46958fea) (w 0x1a8e3cf80188d43 0x62353c7fd0031 0x200400c46a98e52 0x663fc80188d57)))))) (q (q (q (q (q (w 0xe5200ac0150729 0x5c1ca400d801a 0xd7619a835c802f 0xd821afc33506bd) (w 0xefc1ae4361866a 0xd7e1df835e86bb 0x5ea1b0c3bf06c1 0xf1c1b2417b878e)) (q (w 0xd9e1e3836686cb 0xcc21cac0310a69 0xcc19e43318de6 0x14d6011861e867b) (w 0x182a30fc6fd0ca5 0x1be433043c7878e 0x194e37086628c17 0x19ea330c6dd0ce1))) (q (q (w 0x1b6434646638e32 0x19ee38386948ce3 0x1a82346c7030fe1 0x1b9435146958dda) (w 0x1a8e38886a68d43 0x1aaa353c6d50d51 0x1c2c00c46a98e2a 0x1aae1638a708033)) (q (w 0x1f5c10780150d29 0x1912356c7d7001a 0x1a32357c87b0a3e 0x83c00686b5802a) (w 0x99413c46b79032 0x48c21181028d7f 0x15b432246c1825a 0x160c2be84710906)))) (q (q (q (w 0x1d409f82bc8d8f 0x52405642ef85de 0x133445840ef81de 0x96413082ee8293) (w 0xfc04b42ef8586 0x1b6618082b88da3 0xb02378c26910f5 0x218430642c18602)) (q (w 0x1bee13286bf04e2 0xc92381c5230449 0x1d2394c25d0536 0x3bc09189430092) (w 0x7f2077c0c501e2 0x1d4024872f84be 0xa2414280f505fa 0x95c54f474983ca))) (q (q (w 0x35453f476984be 0x220c46086bf04e2 0x1e1613286b10d7a 0x1e7e198861f10fd) (w 0x49a3e8c2c71155 0x9ec06a812503f6 0x145446c41fb83ba 0x15c10d47e784a2)) (q (w 0x2ac08147e9858e 0x155440947eb8316 0x5435147ed9022 0x235c4e847f1802e) (w 0x1ad600b86b48feb 0x1fe600b80150ce1 0x1ff600b80150f71 0x200600a80170ca5))))) (q (q (q (q (w 0x143400285f90415 0x201605e82708a1b 0x207618a82d71541 0x5c00a800d0d29) (w 0x229e1f383f89043 0x130a400c00d1001 0x14442c448a9884e 0x1fc600687f0915f)) (q (w 0xfe23fec00d0ff9 0x9d22e0c5c1136a 0x170213ac1dd01aa 0x181c32d88b3112e) (w 0x170606f83e30bfe 0x23c62d0863506bd 0x284a483c5270a7d 0x175248ac46708e6))) (q (q (w 0x5435045d58cb6 0x1e963d28017001a 0x225248fc90d0c75 0x241c2c645a78b4e) (w 0x9c0128110920f 0x1fe600687f89247 0xa223ebc7d71041 0xbd42fe44138826)) (q (w 0x20e2410c32f0652 0x2a0249dc2d70b1e 0x3435a494f85ae 0xf9423383f88d6b) (w 0x257606a810e92b3 0x214a068c0a901a1 0x99c40249679172 0x2086167882092ef)))) (q (q (q (w 0x3400b80150cc1 0x26d628d864492f7 0x1dda3b7c76f12f5 0x277e3bc897b8aaa) (w 0x27a619b83391161 0x3b20d9c5eb0365 0x11441fc4a41843a 0x6040874a6787ca)) (q (w 0xb7418b4a6d832e 0xccc1fd4a71832e 0x299c22f4a77866e 0x117e1f2813508de) (w 0x11be2cf8667090d 0x121e1fc839f07f5 0x199e1de83c10979 0x29fe01380250225))) (q (q (w 0xfe4237c48708dd 0x69418b4a6794ce 0x2a1e0d184be9503 0x2a560cc817f1335) (w 0x25da54cc6f10c89 0x2a6e2b386bd1182 0x277254fc1ab1261 0x67449849dd81aa)) (q (w 0x1ad640c86b49543 0x1aa240cc1ab062d 0x20a400b800d002a 0xf9c05983fa9053) (w 0x144c26b8a130b46 0x1a442974aa78a36 0x2aae17282788d23 0x284a557c05b0041))))))) (q (q (q (q (q (q (w 0x15242b98575090e 0x2ad60d385a09567 0x227a55bc52909bd 0x1e0c46c489f815e) (w 0x1b8a55cc7890dbe 0xccc1fb49939326 0x14742bd4abb866e 0x191c2424abd88fe)) (q (w 0xc9455285fc890b 0x66406d81128c8f 0x2b06127853e957f 0x2362561c1a70635) (w 0x16f2562c7171006 0x145432245f78bee 0x2b260ee8284958f 0x2aaa565c54d09c5))) (q (q (w 0x1362566c26b01b6 0x5cc1584acf899a 0x2b4e446892e95a3 0x2b4616e8ad1062d) (w 0x2b560ba81810975 0xfea56bc6bd0acd 0x9844554ad987ce 0x2b6e23a8a3c9157)) (q (w 0x2b7636485ab07ed 0x2b7e36485ab07fd 0xb9617282e30b41 0x1b22448c4751121) (w 0x1424458463d8c7a 0x2b862e386548a13 0x2b7e23a8adf0af5 0x11b456ecadd0afd)))) (q (q (q (w 0x15341fb4ae387ca 0x233429e4ae589b2 0x149c26f48cd8afa 0x2ba6324854495cf) (w 0x160a575c8c11009 0x10d420a48d591aa 0xd2431785b095db 0x2bbe13685968c5f)) (q (w 0x37606e80d910fd 0x21ec32284ab0b41 0x12ae207841107d6 0x2bc61f483eb10dd) (w 0xa1414381f11305 0x26b20f8c29114b6 0x13f440983d311a2 0x11dc0cf80bb0ef2))) (q (q (w 0x16dc2de48d19092 0x55c0ad817d00a6 0x16de55384d882fb 0x25be430887312dd) (w 0x137c29bc53706dd 0x193c32a88870b8e 0x132c1ad89ed1202 0x109c20a4983868a)) (q (w 0x5ec4c1884115e7 0x13f427c8813109a 0x1c5405d88d10ef2 0x2bd617d858e91a3) (w 0x84612181d90421 0x2bde18b88ef12ed 0xc5a57cc8b504e1 0x2bf61708afb8336))))) (q (q (q (q (w 0x162a57fc5c50d91 0x1a3a580c88715ce 0x67c0874b038c9a 0x10342ea810e960b) (w 0x2c261ad87c2960f 0x2c2e06680c50f71 0x43a586c8b10bfd 0x22ee0ce83f91176)) (q (w 0x1efc24c848b0ff9 0x130422087228ffb 0xdbc1b883cb0212 0x1a1432d8641081e) (w 0xd144f684d90cfa 0x2c3e1ad83e30996 0x119426c891b07ed 0x132c1f18b0f068a))) (q (q (w 0x2c4605e86fa961f 0x163c2c5824d0a65 0x2c56439865c9627 0x2c5e1f183f90816) (w 0x71c58cc263065d 0x140626d85009637 0x262a344c68909bd 0x21cc1fc4b1d8476)) (q (w 0xc6c4778270963f 0x150a590c1a5017e 0x17044024b238d12 0x137a592c265017a) (w 0x153426f4b27910e 0x2cae12781fc9653 0x26d2596c03506e5 0x221c31c49b58a26)))) (q (q (q (w 0x102a597c36f09be 0x29c0814b3187c6 0x234c25e4b33825a 0x2cd625b854291a7) (w 0x12f246dc8db0d7d 0xf942db4b3787a6 0x16de1a289a30a9a 0x193c3618a7507f9)) (q (w 0x288c3e04a759162 0xcfc26c4b398aae 0x2cf6254898a9677 0x3a259fc35b06e5) (w 0x14b45914b418136 0x14644ea4b2386b6 0x2c7e58f86749687 0x80a570cae106e9))) (q (q (w 0x2f44f34b458036 0x11d44fe4b4787c6 0x15b42be49fd87c6 0x9443f388d91693) (w 0x145628a8b489697 0x1f1a5a4c52d0a85 0x13e43dd8b0f961e 0x72c2614b4d89fa)) (q (w 0x2d460498382969f 0x2d345a9c4150f85 0x1a043648b390f8a 0x13f43dd817b1372) (w 0x14643e3856b0dd2 0x2ce63b185550f96 0x15ac59c84f90ec5 0x2ce414b87629673)))))) (q (q (q (q (q (w 0x11d421387c49673 0x1f2c48083ff0f86 0x10ac3dd4b558aaa 0x28625abc3450f86) (w 0x25a42bf88050a92 0x16ac1da4a19817a 0x286436786c91182 0x151c2bd43b5817a)) (q (w 0x21e43648a1989b2 0x11d442e86550b56 0xd141b5851907de 0x2d6627c897e90bb) (w 0x21743e28763161e 0x1ba43e1836507c6 0xdac2aa87cb0a32 0x21742a48ade961f))) (q (q (w 0x109c39187c5017a 0x2ce41a28b0f085e 0x2b7e2aa87cb0a32 0x1f145a384750cad) (w 0x110c21e87c30e46 0x146456f87bb0856 0x2b7e59c85550f96 0x9c24e9c9d30b05)) (q (w 0x16842cb86f10162 0x125c2614b0f8b7a 0x2d1e2ab87c09673 0x151c26c4adf95be) (w 0x18fe31f865496b7 0x2d7625484a711b1 0x2bf416f81ad11b1 0xfda5afc3150636)))) (q (q (q (w 0x21d45af4b6190e6 0x1a9423484790ada 0x1a962a289d313aa 0x15f41d184690c89) (w 0x15bc2bf49d58afe 0x1f2a5b2c46916c7 0x2d2a5b3c5550a32 0x15343414b6988f2)) (q (w 0x11d442e86838b06 0x2d4a42ec519068a 0x15ac27c8b4d02f6 0x146442e87c50882) (w 0xdac2aa87cb0dd2 0x217615085570f82 0x247e26c891f06dd 0x2176391885d0ec5))) (q (q (w 0x1eea5a9c42f0ad5 0x2176391885d1272 0x100a5b5c4690b05 0x21743b14b6d8196) (w 0x2dbe16b831490bb 0x12ea5b8c5270b22 0x2dd60d58b7388ea 0x2d1a5bbc29d0ad5)) (q (w 0x1e641328a11017a 0x1f9a508c85d15be 0x2de612987e78a3a 0x99405e88bf1009) (w 0x2b7c3cc88bf81be 0x279a5bdcb4710ba 0x223443984751256 0x279e23a83b49257))))) (q (q (q (q (w 0x2d1c42e85550f96 0x1f1c4dc87ba96fb 0x1d8c27c8b6709fa 0x2844188827896ff) (w 0x2ddc3da841701aa 0x17fc441876316fe 0x994402860510f2 0x2d1c42e8adf0f32)) (q (w 0x1f0c5be87c5084e 0x22fc3e04a1196f6 0x2ddc21384330f86 0x1d8c42e8adf0f32) (w 0x2df65be87c496ef 0x2bcc3e18b4d168d 0x13e45b384fd02f6 0x1d8c3748b7d16ee))) (q (q (w 0x167c33784ae969b 0x15fc1ce856d0ade 0x2dcc55f84bf11aa 0x1764311888d08ea) (w 0xc6c31386790c4a 0x1f142028b470356 0x21745088b4d0f6a 0x15543e58adf0f32)) (q (w 0x44a5b9c7bd0f6e 0x17645b987c301be 0x1f140d5831b0c4a 0x284442e8adf0f32) (w 0x2aa2508cb4d0f6a 0x162c20b8871031e 0x109c3e688718b1e 0x2d345088b7b0f86)))) (q (q (q (w 0x284656f87bf0dd2 0x1fd43e1842710e1 0x99440285ff1106 0x2b7c3cc87bf0dd2) (w 0xc6a438c30f10ba 0x21c45a34aa98356 0x2aa45a6c7c510e3 0xdb43094b7390ba)) (q (w 0x1fc1fb82df05c2 0x12fc084854904f2 0x11d4495857f12d2 0x1f140d585570f82) (w 0x21cc446867910e2 0x188431186271106 0x15543e587bd16e6 0x284442e8adf0f32))) (q (q (w 0x11d45b385828213 0x1f9a1b6c5550f96 0x1f9e2bf85830ade 0xb843f3846916d1) (w 0xdb61b68b468fcf 0x15543e58475168d 0xc5c16f86131376 0x1b3443a867915fa)) (q (w 0x1e643de836d0d9e 0x6ac084807d15be 0xc5a084ca1110ba 0x4245a6436d8fce) (w 0x2d543fa8b568213 0x225c43c8b7f0ad6 0x17fc30386051106 0xa7442e80bd100a))))))))) (q (q (q (q (q (q (q (q (w 0x99408487b50ec6 0x1f345a38adf0f32 0x1b1636285828213 0x217603f807b0979) (w 0x21c608485670f91 0x29aa495cb5b0af9 0x1fc2a24a118386 0x2d1e01d8adf80fa)) (q (w 0x163a3fac2650fe9 0x1efc37488a505f2 0x229452984c4914b 0x1d2452c7bf0dd2) (w 0x26ba529c1c7036e 0x2d41384b4d817e 0x2234269892a96ab 0x2d5e43886b3121a))) (q (q (w 0x2d5a5b3c8c90ac1 0x1f24433857d09a2 0x1f02268c5470212 0x9c405f88678ab2) (w 0x1f242b086bd1182 0x13443e5854f0212 0x7b414a828489a3 0x2da6132879916af)) (q (w 0x158435e88751039 0x168240ec1090f92 0x64c0d08a37044e 0x7f418b80f50092) (w 0x2da414a82d70512 0x1e640f686e70f7a 0x3544fd4b7384ca 0x1c8c0ce899b062e)))) (q (q (q (w 0x1bc43cc81ed16e6 0x1b9c3db827104ca 0x21c435e88c110ea 0x16824fdc1090f92) (w 0x1e641708b7384a6 0x1c8c37387bd16ae 0x1f1c3b1822d05ae 0x68412885bc96af)) (q (w 0x165c5ab83170326 0x27ec05a80b910f6 0x93c43886bd10ea 0x1edc3de87c7103a) (w 0x138240ec7630dce 0x2d524fdc22f0456 0x2d562d0887b0de2 0xc5c0c981a113f6))) (q (q (w 0x1af444388751182 0x24b25abc5610d62 0x1af435988c110e6 0x24b62b080bf068a) (w 0x4ea29cc53909b1 0x1e40aa815b08ae 0x191203cc0610342 0x14a40aa815b08ae)) (q (w 0x1e42de80530326 0x17ec27085390686 0x165c2dc85e10be6 0x99413486f1000a) (w 0x243443085e504e2 0x2bb4584413b93f6 0x2cdc2fd87c509c6 0x64c5ab818305c2))))) (q (q (q (q (w 0x1b9c3db87bd0b7a 0x1aec33c892d0f82 0x1594358888713f6 0x55626881090f92) (w 0x135c2ac86c70f95 0x554042807d06ea 0x21ec2cb87230be6 0x4ec05a80b9000a)) (q (w 0x1ac435d88870c82 0x1b9c3db87bd0aca 0x1f2449687c109a2 0x1594359888d0212) (w 0x168209dc1090f92 0xc540c981a105be 0x2d443d41559262 0x5542f2c2710a73))) (q (q (w 0x17c42d0415584ca 0x137c271823b0bf6 0x1e644db87c306b6 0x684391843502aa) (w 0x24c418a8193033a 0x1af444388751182 0x1edc3de85650d62 0x1f244e087c50dce)) (q (w 0x24b43e0813b0212 0x1ba440e84db02f6 0x4243e487bb09a2 0x2140c185a08277) (w 0x55611684bf0976 0x207643086b310e1 0x7b4102850f0259 0x9945b48799052a)))) (q (q (q (w 0x4a2496c7bf0dd2 0x4aa0c3c12d030e 0x262a576c29501ea 0x1f45874b0980fa) (w 0x69405c8a95022a 0x14e44314a95845a 0x8b41328afd0b42 0x14e60d2831b062e)) (q (w 0x14ec4c581830979 0xa540fe81dd09c2 0x1ef412985390f32 0xc5c11686e70f6e) (w 0x4243e4831b049e 0x2a54391804f034a 0x16b433c83170636 0x1aec44388751182))) (q (q (w 0x6942b086b10d7a 0x134437387b70f7a 0x4243e487630276 0x2a56129831a8a73) (w 0x21ec2d08b698342 0xb8416f8271016a 0x1b9c3db87bd04ca 0x6f4585812c96ef)) (q (w 0x1efc37481e903ca 0x6f45764b0b852a 0x2c2c0fe82570ed2 0xb5c5bb8799052a) (w 0x13c21887bf0dd2 0x21d45ab8314837b 0x4323b4c5610d7a 0x1e401d8b0f02fe)))))) (q (q (q (q (q (w 0x27ec2cb85e10b62 0x9c418d82690de2 0x6f439180b9033a 0x23042d685e90ed2) (w 0x1ac435e888710ea 0x1ef429c87c50ac2 0x4243e486e70f6e 0x1d8c09d836b09a2)) (q (w 0x280c08640798efe 0xa3410080d5006a 0x13ec132879903da 0x93c16b80b90276) (w 0x1f240ce83170636 0x1d8c03c87c70212 0x1f2405c862910c6 0xa54479410d8212))) (q (q (w 0x6f44c087848a73 0x10e42b086bd10ea 0x14e43cc877f103a 0x13ec0868723009e) (w 0x1d8c03c87c70276 0x2dca0dec1090f92 0x2bf418b831b05be 0x1b9c3de86bd10ea)) (q (w 0x6942b085390f32 0x2d443d81bd0f8a 0x1e64132881d04e2 0x434391804f0a72) (w 0x1d8c03c87c709f6 0x4243e486e70f6e 0x11dc50b40798276 0x6f640e8270821b)))) (q (q (q (w 0x7b41448b451545 0x9944968799052a 0x4343e2843f037a 0x2fc08487c9029e) (w 0x13c27d80790f82 0x257414641bd8276 0x1e6416b85ad03da 0x158c13283170d7a)) (q (w 0x1c8c0ce88630c52 0x2fc08487c9037a 0x6f63b180790f82 0x10fc32881cf0985) (w 0x14e616b87bf0dd2 0x45418d807d0075 0x119429c8723033a 0x1e642cb85b1142e))) (q (q (w 0x99413487630ed2 0x21d446085ad04e2 0x1edc3de85610d7a 0x4ec1b584d10dce) (w 0x1f1c08687c5017e 0x1f2403c87c1037a 0x18b41a440798212 0x144447d413b8b2a)) (q (w 0x1eec45287cc837b 0x1b9c3db87bd0b6e 0x1f04359890d10e6 0x1ff403c87b50ab2) (w 0xb3c12e896c89a3 0x1ed43b1877f0536 0x1344391407980f2 0x120c563407980f2))))) (q (q (q (q (w 0x25a4378857d08e2 0x11c45b144d18a96 0x147c28b864508e3 0x9c405a887b0d8e) (w 0x223403c87cb09a2 0x1ef435e86b31182 0x1e643886e70f6e 0x134623e80b91469)) (q (w 0x160c36488c910e1 0x1e43e2847d0a32 0x3e4211841a8a73 0x178607888ec8b6f) (w 0x1f0429c85590f95 0x18b608487c9142e 0x1d4373c0f50515 0xa6c131825b14b6))) (q (q (w 0x18b423b88668dd3 0x14e43e580790f8a 0x14e6266886e80f3 0x7f2316c1170511) (w 0xf941fd476983ba 0x13623c2c4d7154e 0x1f1e1fd87bf8a9a 0x162a3fec0bf137d)) (q (w 0x9240ed481d8792 0xd8c2794867848a 0x6144c244f389f6 0x1d3e3a787f8830b) (w 0x1fe640a89b11071 0x21c605f80b90e61 0x23e0ff808f0405 0xcc126818f00ea)))) (q (q (q (w 0x25fc2778289050a 0x229627c81ed14be 0x4aa464c4e902f5 0x402479c1270036) (w 0x15cc15841018316 0xeec2f188d9026e 0x62e0268206826f 0x13f447dc04f040d)) (q (w 0x257658f84ba925b 0x1d724b6c2eb064d 0x195c1fc49859172 0x280e05d84810caf) (w 0x25760d2847712b9 0xa22055c0ab0201 0x10ac2b5410183da 0x297e565840e942f))) (q (q (w 0x2a8e12f803f040d 0x19342be8549081d 0x138c345868f111a 0x103a563c5190996) (w 0x151c2a484e31606 0x7a418382849597 0xbc01882889607 0x21cc4468a4a9617)) (q (w 0x11f40d286c49497 0x1a26344853c8d8b 0x1e3a58fca570b1d 0x16325a2c753059a) (w 0x14cc2c54b578a66 0x1a16326868496c7 0xd141e98ae11359 0x120405d89d6935b))))))) (q (q (q (q (q (q (w 0x19342a949d787c6 0x104c1b24553881e 0x104e5ac81ed0066 0x2b86144818f0509) (w 0x27525b9c34310dd 0x132c4e74b778a2a 0xb1c0a1816c96f7 0xf540d684be96fb)) (q (w 0xca412d8a5296ff 0xb3c50f4b81864e 0x2e0e2518588943f 0xa125c2c0ab050d) (w 0xd9217ec1e905fa 0x2c6c52d43658066 0x13ec47b4a5b9702 0xde420b48f783da))) (q (q (w 0x144459d4379883a 0x2cee06786a29637 0x103a0c5c2630315 0x2ca632d88871652) (w 0x150604180810a81 0x20b400b80150cc5 0x124081812a970f 0x283c48e410380d6)) (q (w 0x2e261e9836e941f 0x1bea5c5c0df1609 0x2d8431d4b8d85b2 0x138c31f83fa96c3) (w 0x132c1f1835b068a 0x22ee24088ba8c7f 0x18dc509835d156d 0x7660ec81f2956f)))) (q (q (q (w 0xf941f385a3156d 0x20b40068b8683e7 0xb6c0d685a0956f 0x198a5c3c3150636) (w 0x5bc0b4805b0286 0x4243e44b8f858e 0x5ee019817a8f93 0xf1a1b3c03306cd)) (q (w 0xc446443c78066 0x1fc641287f09193 0x22aa3c5c78b1001 0xa844964801859a) (w 0x229614b88a4904b 0x281a325c25f0c95 0x15bc57148ab84ce 0x244e5858912925b))) (q (q (w 0x2b123a4c2950e91 0xcdc5784a079056 0x4ee199813a958b 0x1e7a52dc28f14b5) (w 0xa54077479f8a6a 0x117e2ba845e81df 0x2d7206ec02701b9 0xf0459e4ae38782)) (q (w 0x2cf61998b7295e3 0x552381c01d0e05 0x207452841558cce 0x29461e08a66903b) (w 0x1d22533c2531695 0x3c07747498022 0xd461a8870281df 0x2942381c0bb1175))))) (q (q (q (q (w 0x1b429948bb94ee 0xa6c024812294a3 0x2d760a384629697 0x2fc5b9c3e31435) (w 0x17ac0d84b9188ee 0x76c122830c8bd7 0x160a5c9cae1050a 0xaea5cac51f08f2)) (q (w 0x83410d4b97828e 0x2e6e02d82249733 0x1f1a5cec14702d5 0xbb415e4b9f868a) (w 0x2e8605988a685db 0x25523c2c0bd0f09 0x9c24aac2c7028e 0x2e8e430888d12d2))) (q (q (w 0x2e96217844306c9 0x5a5d3c2c712d5 0x255400b4ba98a42 0x255402e80169757) (w 0x2ebe13289d0975b 0xc525d8c51910a1 0x97c4a44bb38c52 0x28b24a4c011145e)) (q (w 0x8745a04bb583ce 0x1cda5dbc0b7043b 0x16542d74bb9817a 0x2aec05b85969777) (w 0x2efe14c8998977b 0xb1c1078bad0445 0x2f0e2a782769783 0x25225e2c3b302d5)))) (q (q (q (w 0x2f045d4877912ae 0xb1c4aa820f175a 0x22f645e810e92ab 0xb1c00882ef0435) (w 0x76a4abc20f175a 0x9da0f7c20f03de 0x77418a86211106 0xb5c10d81db049e)) (q (w 0x1d84132820f0572 0x7bc1638bad0eca 0x1dea0f7c957176a 0x76c43381f50db2) (w 0x23bc43b41db841e 0x2e9c16381da83eb 0x88c09f8bc483b7 0x28bc28781db1292))) (q (q (w 0x441078bad174e 0x43a0edcbab058e 0x7bc0ed422382fe 0x7be1e9853c83b7) (w 0x23be57082fd00e9 0xf261e4858b1059 0x7fa416c4650981 0x26c13d4949852e)) (q (w 0xd6c44489b892af 0x108c20a48898996 0x2e9e07c841c945f 0x10525d4c24f16dd) (w 0xb2c2c44bab883e 0x3c41444bad893a 0x2b761a28adc9783 0x14745e2c4830b05)))))) (q (q (q (q (q (w 0x2f2602d816c978f 0x2de228ec51d0b05 0x2b243044bcb88d2 0x2f3622b8b789593) (w 0x102a5e7c2b1062a 0x115c5334bd186b6 0xac418a8ad10afe 0x2f4e10c8875111a)) (q (w 0x2c425e7cbcf0afd 0x2c42d14bd581be 0x1ca60e1872897af 0x2a1a5ecc5a30c6d) (w 0x6b454a4a8787b2 0x2f7603f854297b7 0x14f25efc2d90629 0x268a487c9b9121e))) (q (q (w 0x104c2b54be1868a 0x108420a4413852e 0x2f962ab883697c7 0x1d6c25084911051) (w 0xe6c25e4be7906e 0xd641b84be98976 0x24f606a893c97d7 0x2fb627c84f70ed5)) (q (w 0x2f825f7c87909b1 0x2f44d94bf1916a 0x2fce02e821a9367 0x5940b784610299) (w 0x2fd6249878a829b 0x1d242fc3c910bd 0xf2454740758792 0x24fe1e4893e951f)))) (q (q (q (w 0x244a49bc3c9126d 0xf2432849138792 0x23761e488dc8ca3 0x295a4adc3c912b5) (w 0xf242874a578792 0x5e1e480168a1f 0x1d22177c3c905dd 0xf242fe47498792)) (q (w 0x3be1e480ee8bfb 0x3200ac3c90029 0xf24410400d8792 0x191e1e486469043) (w 0x294a0f8c3c903e1 0xf2452d4a538792 0x2c7e1e48b1e94b7 0x1ba25c0c3c91701))) (q (q (w 0xf240c246e98792 0x25561e48954830b 0x76a488c3c91221 0xf2447741db8792) (w 0x12fc22884ae8793 0x2f6c1b68aa891df 0x2fde46b831686db 0x234e0d588d3062d)) (q (w 0x150a5fcc0170cf5 0x11942014b7196e2 0xc4e46b831297f7 0x163c2c58a5114ad) (w 0x4dc11882ae97fb 0x300605582ba97ff 0x2fea601c22d161d 0x5fc0894bfb867e))))) (q (q (q (q (w 0x301e24986b4980b 0x3026425849d0eb9 0x302e418849d0ea1 0x2f82606c9b91089) (w 0x1dea48dc9b91236 0x130a607c81509fa 0x2dbc1424c1190be 0xbc019841896df)) (q (w 0x305614b856a9827 0x1fc260bc0d50225 0x30663ac84a30926 0x301e3a884a3180d) (w 0x624bec42512f9 0x306e00a800d002e 0x2fe6006801517f1 0x5260ec2cb0575))) (q (q (w 0x1d260fc4a10922 0xc041464c2183d2 0x309627d84f09847 0x212224fc49f1835) (w 0x82410d4c278ab2 0x30ae29383de9853 0x296a616c5210fe1 0x149c0f74c2f85a2)) (q (w 0x2cee0638b3a83df 0x30c627a83c709dd 0x5ea619ca27151d 0x13a44db437986f2) (w 0x13e460a44e9977e 0x13e427e817a977f 0x3e420d856b182b 0x40614a81008837)))) (q (q (q (w 0x1d261ac1c10259 0x12c61a4c378096 0x30e601e812c986b 0x30ee5858a570ca1) (w 0x2a924a7c94f0a85 0x81a552c07514ae 0x30ca61ec04d04be 0x28cc3e44c33858e)) (q (w 0x31062988c30987f 0x40261dc2951875 0x30c351410181f2 0x7040918c438192) (w 0x27362d589cc988b 0x2fc23b8c4787f2 0x1aac5ae4c49834a 0x312e2ab87708d57))) (q (q (w 0x1d25a9c2a116a5 0x94418a4c4d8382 0x12403a4c4f85be 0x3de093812d01ee) (w 0x247a628c0150d4d 0xb5c18b4c53868a 0x7340dd807498ab 0xeb61d684a498af)) (q (w 0x53262cc5591069 0x3d449a414d80ae 0x28fe14a8a3e926b 0x1f5a62dc3cb06dd) (w 0x31763a284930946 0x3146006801718a1 0x317e3ca82cd0eb5 0xe2630c34513b5)))))))) (q (q (q (q (q (q (q (w 0x30ea4b8c37112e2 0x244a631c2f7131a 0x214a632c1210382 0x3c44b04c67885e) (w 0x30c064868c98d3 0x30c064867a98d7 0x30c06486a898db 0x214c5d28b5898df)) (q (w 0x32c6354ba58ef6 0x31c602d868c98d7 0x9c0158a470e09 0x23c61df88f098e7) (w 0x31d613480b510c5 0x198a052c1390149 0x93c5b74c778c96 0x7b402784fb040a))) (q (q (w 0x28b463b4b6f852a 0x7b463483c90f2e 0xf260658719052a 0x133416d85f70415) (w 0x86445882b1056a 0x12a442a85710bef 0x26c04e840d0ab2 0x99c44a85c907d6)) (q (w 0xfbc5ed83c90f9a 0x20ac08084451086 0x23045b787171006 0x1ac435e865b10ea) (w 0x1dec2ae81050ac6 0x7f2080c14f174a 0x93c16b8a3f0236 0x1d740d2831b062e)))) (q (q (q (w 0x7b42b186bd10ea 0x1dec0808ba5052a 0x2fc53041019096 0x4043f143c988ee) (w 0x28b624981688203 0x3c0a18a6f00e9 0x2dbe0168c3694df 0x2e96013802b0821)) (q (w 0x2ada61bc35b0e95 0x104263bc4930946 0x6d40b244118952 0x31ee23b87fc98f3) (w 0xae4142824303b1 0x90e565855283b3 0x2fc5c8854b13f9 0x31f62498c1a9597))) (q (q (w 0x3e4216817b0839 0xa0c610828a98ff 0x293e52785629843 0x6d46264c8192e6) (w 0x1240e08122989b 0x269c17f80749907 0xa540658c831286 0x48c0da807485ff)) (q (w 0x269e02180c91906 0x1aea642c1dd16f5 0x30c00c4c878cf2 0x165c2f785fa9913) (w 0x32260648c889917 0x273623b89cd1361 0x319614a8c650245 0x64462acc551841))))) (q (q (q (q (w 0x3152646c12300e6 0x320c0918191036a 0x2abc3cb4c55852a 0x7a41014aaf86fa) (w 0x2abc3cb8aa300ea 0x3d40278719052a 0x7f412b830c955f 0x1e5c0f282950e92)) (q (w 0xa5455786631342 0x13c62a80f501e2 0x97c03a4aaf8fc6 0x323e0fe8c5584ae) (w 0x32406188650cc5 0x1d745578c91822e 0xa541f7810d088a 0x21d4080877b18fe))) (q (q (w 0x212c42985630d7a 0xfac04d840e955f 0x1f3444a85c91927 0x1c5c082814f05fe) (w 0xd6c41c87191006 0x103c254821c85ff 0x153c2a682710816 0xb5c14581dd09c6)) (q (w 0x1d740d28c75062e 0xa54139810505fe 0x21d444388030e2e 0x196c1ad86bd1182) (w 0x80a17fc5630d62 0x153427181dd09fe 0xa5406a811b081e 0x10e440a835b110e)))) (q (q (q (w 0x1ac432d884f1072 0x205417f88530ac6 0x213c55788390872 0x4043bd8c7f1086) (w 0x46e3f1884b10a6 0x1d409ec13d0159 0x10c331828903d2 0x219438c8c8318ca)) (q (w 0xf8c6244aaf852a 0x2e261a28b889893 0x354523865f0b8e 0xd6c21d8839155e) (w 0x1d746488443102a 0x205421d88391892 0x46c14a87e30886 0x212c4278c7f1086))) (q (q (w 0x82080c1010ef6 0x234489411b869e 0x197e07c8129024e 0x1032557c13f18f1) (w 0x21c02f4c4982fe 0x3c4061812880bf 0x2194064833c810f 0xa5407c865f136e)) (q (w 0x31e606686a298cb 0x319263fc02d0251 0x319614a865f0186 0x324647680cd0679) (w 0xa540938c831225 0xa5420d4c958196 0x27360d289cc8837 0x323a64bc01f0c31)))))) (q (q (q (q (q (w 0x26c10e4c9983ca 0x291c20583fb0302 0x18e431d865b10e6 0x4141f1834506e2) (w 0x171c35c421d86b6 0x7a412b81fc8b8f 0x70403a87971937 0xa5438c812d030e)) (q (w 0x1f343a48796993b 0x2bc06488950cc6 0x230414a8087193a 0x4343ae85630d7a) (w 0x4043bd88531096 0x13c6308814810f 0x1aec3208087006a 0x1dec429884b0ac6))) (q (q (w 0x31862aa8854810f 0xfdc48a85f503c1 0x21cc289852d16f6 0x18ec48f8b2f110e) (w 0xd145c483d30c72 0x1c5c139821d06b6 0x213c265882b1006 0x106c42183e31096)) (q (w 0x4043bd8087177e 0x303c2b541e19072 0x20e4043829903c2 0x155c42940878202) (w 0xfac2e4886283c3 0xbfc06a840f0aa2 0x200c38b810506b6 0x8762b186b10cb6)))) (q (q (q (w 0x6440f48b2b1261 0x30d4096818700ea 0x210c10e8815009e 0xfbc38c884f18ca) (w 0x32c0a7884b052a 0x70464d8074843b 0xbfe14a8719025a 0x10c3318bb51725)) (q (w 0x3c407a879705fe 0x32c10e81ed192a 0x21c3bd8853052a 0xa1210ec7e30202) (w 0x21d418b82d7190a 0x210c35886bd110e 0x20540bd85b70abe 0xbfe42781a5052a))) (q (q (w 0x16dc32f88651921 0x13c20dc29501f2 0x1e5c64c86628beb 0x7540498383069e) (w 0x4a4096818701e2 0x2cbe02782950e32 0x31406689250cc5 0xd9c498824f165e)) (q (w 0xa5417f804f0bea 0x1d7442581a510a6 0x404043877b043a 0x26ac18b41018fc6) (w 0x7b42b186bd10ea 0x8743ae81a50202 0xa543f1884b10a6 0x21e04385570ef6))))) (q (q (q (q (w 0xeb2080c3450f0d 0x5bc0b2802108c2 0x151c5f7421d80b6 0x20c2f542ff8caa) (w 0x11860a38a2c875b 0x25822facbd906bd 0x741aa492581e6 0x9c014827c92c3)) (q (w 0x26ae05f887684fb 0x2492247c48f093d 0x3245e4449f8186 0x28b60648660924b) (w 0xc5a597c23904ed 0x2e2605f81f583ea 0x52a5c9c3e71435 0x2dc453414b831a))) (q (q (w 0xf8c1f380ea914f 0xd145b0836e977f 0xae40a582be96c3 0x2f2612b8b988297) (w 0x2faa230c2cb08c1 0x2f6610184f1006a 0x12fa56cc0b715b1 0x2dc5c94beb810a)) (q (w 0x51c24989249727 0x2fbe0f38200924b 0x1622632c19316a9 0x249455b84a30a42) (w 0x8ac43f4c918cc6 0xc5418b891d0102 0x13c1a680208103 0x1e5c4aa8c90869b)))) (q (q (q (w 0xb643e682cb047e 0x2bf405b808105ae 0x1af4441887510c6 0x4342b1875d0d62) (w 0x15dc41588030e2e 0x212c04387b304ca 0x255650288530fc6 0x2be605b8af915b1)) (q (w 0x16f24aac55512a9 0x2d7c16f831117d6 0x26c0404c918c86 0x147c64840818d7e) (w 0x160c28a80810ade 0x223433c8afd0afe 0x1acc35d888310ea 0x158c43186b10d7a))) (q (q (w 0x299c5af4c9184ca 0x21d44468afd0a2a 0x1c5c2b186bd0d66 0x324264ac82b1006) (w 0x212c41588030e2e 0xaec0a38ab69923 0x11e42348c949933 0x255442a884b1922)) (q (w 0x32463f180870f66 0x15fc2c1856f0d5d 0x200c38b8515192b 0x99423a8b931056) (w 0x6b40aa831a993b 0x20443d82df0b42 0x220c460867910ee 0x327436186cf0d9a))))))) (q (q (q (q (q (q (w 0x20ac401871715fa 0x327613284751726 0x223452584d70b05 0x21c3d98c9d0c46) (w 0x20e442584750fc6 0x214c2ab895510aa 0x268c39340879922 0x255619b83330fde)) (q (w 0xea4d1c2691725 0x2f845c9c5970b62 0x2522648c55104d2 0x12fa4a4c4f903da) (w 0xffa64ec47307a2 0x124c5ce4c9f868e 0x32863188348973b 0x2a62209c4f90825))) (q (q (w 0x21845d1827108da 0x328e1f388b09533 0x175a652c0350401 0x21740894ca79746) (w 0x32a629087d690bb 0x94c1ec89bd0631 0x11be23789e0937b 0x278652385d50221)) (q (w 0x16f2655c26b0f91 0x11b42bf4cad834e 0x32c61f18bd0995f 0x32ce19a833909bd) (w 0xff265ac0490259 0x1a043e347bf8f7e 0xd142be86c90b56 0x3ec09e4cb78a32)))) (q (q (q (w 0x223428a8a9881f7 0xed423f80bd027b 0x123424d80149533 0x5a402b89369973) (w 0x50c65c81689977 0xccc19c84d89973 0x2ad60cb8ab4997b 0x5265fc2b702c9)) (q (w 0x1e925becb7d00ba 0x9446324cc18a42 0x230418a831704a6 0x2ad454a4c6590ea) (w 0x201254ac6f1161e 0x65c6564cc384ca 0x13640598538995b 0x26ba059c3450f8e))) (q (q (w 0x1a8a662c877116a 0x33260b78cc780b6 0x291a237c54908dd 0x2a544024ccb81aa) (w 0x1fec36788751182 0x1d2666c8230e1e 0x2bbc13c4ccf84ae 0x21d454a886299a3)) (q (w 0x2f42b186bd1182 0x334e0ce8880952b 0x1d266ac1a10635 0x9c207ec02f01fa) (w 0x336605b8cd784d2 0x258266dc04903f9 0x125424743b18762 0x12560e68b4a891f))))) (q (q (q (q (w 0x23c24b0c0c718d1 0xb2c5ce48f18056 0x166621685989697 0x269a5cec011191d) (w 0x9a457c49a7800e 0x2496163892495f3 0x2e3a634c2c71971 0x10bc2744b8f83b6)) (q (w 0x13a61638a6e885f 0xeb219cc3390a71 0xa0c32343ad877a 0x960128c908a73) (w 0xe9e1d383a90b11 0x26f22ccc4fb0b31 0xf8c0f94647835a 0xb2c164873e83e7))) (q (q (w 0xd1c28d87be937b 0x29be6218cc88f7f 0x2ca647c54b04f1 0x2ce28c8add08fe) (w 0x24ca648c42502f5 0x7b41464cb9884a 0x337628f84d89993 0x337e06380cf0d4d)) (q (w 0x33861638b9718a1 0x21a671cc150829 0x33461c4ce58882 0x2eee5dd80389873) (w 0x31e2673c0bf1989 0xfa42054c79818a 0x33c00c4ce988a2 0x33c0b74ceb818e)))) (q (q (q (w 0x67405c81f499db 0x33be05c86fa83eb 0x15f2267c4cf09bd 0xd0c28f83710c7a) (w 0x15c65f87e886e3 0x5bc6348cc68c7b 0x118a65fc1db058e 0x2cec65f4cc781fe)) (q (w 0xf8c5f88976997f 0x33c64b489d097e3 0x9dc13c81df0c55 0x2c9e59386b099e7) (w 0x1acc4398a3b07f5 0x1a9a1fdc3450ac2 0xfda51dc00f000e 0x1df267ac4d90746))) (q (q (w 0x2c3444a4cf783b6 0x31545cd4b0d84ce 0x32ec0b64c55800e 0x305e01a8c169977) (w 0x24c2657c56f195d 0x11fc28e4cf984a6 0x33ee28c84d88a3b 0x2aec2b683a10b3d)) (q (w 0x21cc2bf85831496 0x2fa2525c88d195e 0x14745334cfd895e 0x293c5984cff995e) (w 0x23645338ac29a03 0x206a561c5150a3a 0x22f2681c3bf1662 0x22f605e8cc301be)))))) (q (q (q (q (q (w 0x94c18d813d0c45 0xed423f80bd034e 0x5dc0bf8b069a0b 0x23043788804960f) (w 0x279c42346f18d9e 0x34264f387aa9a0f 0x278a685ccaf10dd 0x5dc1114d0d89fa)) (q (w 0x343e3648a668447 0x32bc31286c91585 0x246c2a48cb69587 0x343440585191a23) (w 0x104a689c0bd052e 0x32c268ac2971a1a 0x2c1a658ca990cba 0xaa44a34b078306))) (q (q (w 0x17544914cc99992 0x340a2eac40518e6 0x4f43594d178782 0x346651a856308fe) (w 0xaec3aa82c702c5 0x35405587030582 0x41414b89a1128e 0x1b2456141638b26)) (q (w 0x20ac38b8d188583 0xb022c9c0bd1006 0xb84661870390da 0x20ac38b87b305be) (w 0x2c72561c8d71006 0x1a2c2eb84e10446 0x213c0ee84cb027a 0xb5c14b89c3050a)))) (q (q (q (w 0x2f4401882b0e2e 0x1dec1da847f04e6 0x20ac38b8ac31a0a 0x235c2c988531006) (w 0xb7438189768b27 0x20ac401859305b6 0x158a2c9c8d70e2e 0x11dc0ab4703990e)) (q (w 0x1d6c24d88489587 0x321e1f283f8963b 0x14ca682c1a719f1 0xb643d84d19848e) (w 0x34761ec84be9a37 0x347e3e282d90f55 0x2a4a664ccc916ad 0x2c244f94d2184ca))) (q (q (w 0x99c11685ad0446 0x220c3fa4b098d7a 0x204a691c5ff0feb 0xa5c686884d1306) (w 0x2c2418d484d9a2a 0x2f42b188630c52 0x308c0f48cc89613 0xaa608289470552)) (q (w 0x2c241df83c11a01 0x332645e80bd0baa 0x34962aa8d2110a5 0x235c2c988550f66) (w 0x159433f8b9e9a4f 0x2e7e4f787cc8cff 0x2c22694c19d1611 0x2eb45cf4d2b8356))))) (q (q (q (q (w 0x2f42c988d710aa 0x34a6694875c975b 0x9cc4158717175a 0x235c42588d710a6) (w 0x20ac38b8d2a975b 0x1c5c5844d2b91ae 0x3262584c8d71056 0x20543e6842507b6)) (q (w 0x64443183fb04ce 0x212c05e82d71612 0x161469488d71a56 0x1c5c6958bad0b0e) (w 0x155442982731056 0x349c46b859310aa 0x33221edc8d71086 0x99c50d4b09833a))) (q (q (w 0x164c69288549437 0x14841084c9991ae 0xae40558ab7051a 0x1d745cf8b970576) (w 0xf6c20282d7020a 0x214c64c87b3017a 0x235c42a85870aaa 0x214c1ed8b090b26)) (q (w 0x235c2c988550aaa 0x32643d98d2b175a 0x235c42a855510a6 0x6ac44040ab8b26) (w 0x2dd406d84ae8423 0x292c33c82790cde 0x188431186271106 0x224418b854b0ade)))) (q (q (q (w 0xf6e05581ab08ea 0xc5c18a819719fd 0xc5c2a589e48b0f 0x164e05581ab1122) (w 0x15f2448c0ab0421 0xc0414248939126 0xef41e088d293cb 0x1eb21edc0ab07b6)) (q (w 0x2f543d748d397aa 0x188c4308cc29497 0xf6e2c983da9613 0x1fcc160cc4f0581) (w 0x9c06d886d1036 0x2c245888cc317aa 0x1bc433645938156 0x11fc18a84ad14ce))) (q (q (w 0x188c2eb8a6d08da 0x2f454c8cb1076a 0x1e8c3d087ad0f52 0x2bcc2c9879d0dc6) (w 0x12b60bd80ab0962 0x36c43686250581 0x1c242c9cb111986 0x34241ed87f7103e)) (q (w 0x1bc455a43db8156 0x65c411825119fe 0x4f22ebc0bd0baa 0x176431489231046) (w 0x188c5d1847f0c4a 0x175c18a46f1817a 0x175e3fd80ab062e 0x65c1288ccd14cd)))))))))) (q (q (q (q (q (w 0xc5c18a846d08fe 0x1fec38786f1076a 0x2c32536c0ab1046 0x65c54a4a998ae2) (w 0x2ecc3148251062e 0x209c38980ab152b 0xc045ab4b098ffe 0x6260c4830a961b)) (q (w 0xc5c57b86290f91 0x292c41f4af78156 0x99413387989497 0x2dd6126830a96af) (w 0x327a5cfc0d51719 0x2f5441d4bad88e6 0x15cc2ba846e9933 0x1f140d58af688df))) (q (q (w 0x20642b18846993f 0x21b443086250d66 0x327e0558c9f12ee 0x32c63d58997108d) (w 0x207c3848a95108d 0x2202664c0ab0fee 0x324420b4ccd8156 0xde61bc841c9923)) (q (w 0x20f2648cc910839 0x32643d548d391a6 0x231e46385649933 0x161a684c54b1395) (w 0x1a1c34088750d92 0x180c05945878156 0x13642a3854d1396 0x160a059c345125a)))) (q (q (q (w 0x180e23a8317111e 0x14641a28b5b196d 0x1b8c3d187a10b0e 0x9fc05e86fb0f3a) (w 0x29444be84e70ad6 0x162c06a824d00ea 0x109c50e818f0066 0x2ac536858f15e6)) (q (w 0x1e4427e8c3c84ff 0x223e28c8c0d101a 0x2a9444788f70825 0x161c3ba82971606) (w 0x1fdc40f87090e16 0x9fc68383db13ce 0x9fc2ae855a84ff 0x44213fc3ef0aee))) (q (q (w 0x21cc6598805004a 0x1acc44388c10b5a 0x2f42b286b10d7a 0x1ebc2aa87b0804b) (w 0xd145ec877687b7 0x20440ee858b09ce 0x32e420e891d054a 0x220c3208a1d1922)) (q (w 0x2c442ff860701aa 0x156e08283db1986 0x2946648802f17f9 0x29b64288d150ef1) (w 0x2f843e383e5154d 0x181c302889710f2 0x20443e4834512ee 0xc0438788230ff6))))) (q (q (q (w 0x25f4536858f0aaa 0x2ac187855b14a2 0x21222adc27f017a 0x20644234a519032) (w 0x251a528ca510aaa 0x1de44d9829701aa 0xf6a4d9c8511092 0x21846618977187e)) (q (w 0x2ac2ad8a510c46 0x1dc012427f84fe 0x63c37d80750f5a 0x2ac64880d5005e) (w 0x2f8443e4025817a 0x230443988050aa2 0x63e2b286bd0d66 0x15941ee882d13b1))) (q (w 0x25f420b802501fa 0x149c126818f084a 0x9fc05e858f0b16 0x9fc2ae88911992) (w 0x20fc37885d6804b 0x164a07ec0250ff6 0x1ea4382881b0fe6 0x27f8156)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222655533957126),(6,14631403653),(10,14631403667),(11,14631403683),(12,1008895386771816544),(18,1148536108184248345),(28,145137145610249),(29,145140366835721),(47,918828891447042180),(51,14942214005766452543494),(58,95668115996806),(60,12482723869),(64,53175407571512362736882653322480361478),(67,139653010686105),(71,1044936279962468497),(80,435807185773713844141019537472),(82,562193327265861663952377045139369488449555),(85,46733606772761),(89,7220847336553949443402372118421510),(104,954848343355465860),(110,26297014565956549091713040),(116,10256632915856673923090),(117,10256777031044749778962),(118,10256777044239291965458),(119,64382199801014222205427859),(123,4381532844222661455497714086346886),(125,824246153520513171),(126,77078171148509099648884761),(127,100065961246871),(128,109962706198597),(129,4381530368342878032642343640907921),(132,16711630906),(134,66526963736605),(140,55617081717386495095152791),(141,7859218280298627268741),(155,234970917046957106232311787439121556788302328103043078),(157,3099395317541934088198),(158,1032479774832167921515009048582),(164,1860053723494629426),(165,8043627195683057139858),(166,3813553571473073569255707299168401),(170,980554900165229981190756499462),(177,190836400887128422691809915406143103682355270242541593),(189,15436677319),(190,386576056526353756040012522209675296505862),(194,797232802361991302),(195,7969822189595405746312),(196,7084410014100092207265),(197,8560194579841554915473),(199,9408740302528826744857),(215,1582186419313723367543556622385158),(217,1947304459941199242945950717706246),(222,139100838273117),(236,69520245237368733807599784),(237,102815948365981),(240,17047396472),(241,161635054764071),(247,1657456061760413769),(248,8523265057397478129798),(249,59485042142226101870611216057613434886),(250,292768064330768409),(251,1035927981531652258),(253,6288081818312266927601168893272114),(264,544988885588361241),(267,563016480385048596),(268,3383611),(270,41875225651919470524462122477038928005),(272,8154384221869138354346),(273,1261042532360593428),(287,855787295844049043),(288,1076457628526428294),(289,255045269985471697525168979990),(298,23576414886428376251367430),(314,11437733509854981972018),(318,170428463505415),(319,64684246527222729249660953),(321,104465954168967),(340,631424380520765558257672699929),(352,571727548082519689093011555875134000799750),(370,119686534117683002794442758),(374,7121289991997915218074),(375,58337570675921678262050950),(382,842274297670394025),(383,187474987810884),(393,1441292072853569568),(408,89070240825411),(412,3652860693447008468998),(413,887298196832829572),(414,109412279795844),(420,1459212463857270853),(422,61964864607559836041838725),(424,76170185836009530773053573),(425,116561924391109),(426,112163609419908),(427,116561924366468),(430,179226167279687),(431,179227241021511),(432,179227241136199),(434,14362935495),(435,15436792007),(436,17047609518),(438,517282369375199245499814467812648800165894),(440,4612235499918024294408),(444,128108541436054),(453,9187415407943923081369),(454,14942340130748496445506),(455,923326993851793540),(457,986377388634980484),(458,126456052408487),(467,139102248345788),(470,237708969987889299084955287558),(472,13423386765),(474,68725651447833),(477,14794640053176776130566),(482,114912656949392),(483,128107467563177),(484,1531277205459083293),(493,100063880609846),(495,140203705983159),(496,123159329734800),(502,14647120165776485146642),(509,66526158331924),(520,12618009843414641926166),(521,1121523314231533737),(525,534855084593306864616589172872),(535,9187528014428556943513),(559,124834135071054884078067732),(560,9335038892430503157908),(567,56494705144212044425716477835853660180),(568,208915598630941),(573,1585320400316006429),(578,2150173130585465956269840052797468),(579,1531270608053706772),(583,139103053717600),(586,7121204404911619604625),(591,968376734759198867),(597,465523891983550745289209698727642060161030),(598,5050889511736794081165551428182041),(599,1576312102422495262),(615,1612349146919657542),(616,563016480384589849),(628,463042169349179571497212215443),(633,8781690628810659405990),(640,128106527785063),(644,15237560105068705497138),(646,4095474447230580178950),(647,105015240040582),(650,25502392427),(654,208915598581837),(663,1648378493627318318),(665,16040902830),(666,89070240825351),(667,12101564071840387219524),(668,532372554574119449971230351520),(672,1657385143259897873),(681,36875853451942889156657174),(707,883926970117922283029488934918),(714,213859440934918),(715,216058464190470),(716,8523364146487770816665),(717,27203266046670269887692806),(718,220456510701574),(719,14794766178158820032578),(720,14610172612439680614406),(721,224854557212678),(722,46850487745575044143079474),(723,292766414593589268),(724,11400650838089163898900),(725,3449173),(726,3547417),(729,3252489),(730,3350793),(731,968391031162069145),(733,14351918195407746891782),(734,14462598659850004201478),(735,129660319644891343849947155),(736,93393098625440303915671572),(737,1878068121400131634),(738,1896082519909613618),(739,3088713),(740,25389877308238927444983814),(741,3219733),(742,3252501),(744,3252503),(746,391859898503299079),(748,3449113),(749,382833458264875016),(750,68727597793339),(751,3219739),(752,64382716314359581811826824),(754,14648101939497853493254),(755,3514653),(756,3547421),(757,1947304454500553425822304321011718),(760,3252519),(762,3763460089247011323910),(763,562166742543676787401343638356406833381382),(765,161631833538599),(766,869292046472691846),(768,88521357598816),(769,37782916796572980434419744),(772,196819964190758),(773,900808995714924616),(776,3547447),(777,2878016359962641563657),(778,3416379),(780,70125667485961969869062276),(783,89070240825423),(788,2629753),(789,23576488700426268518309904),(790,8006715690937836839061),(791,1193500085842411589),(792,3252549),(794,3252551),(798,3874405756276016454065853748641937),(799,3800421139085892304916),(800,3514697),(801,14499618272979467206722),(802,14610298737421724516418),(803,436899745752399889),(804,3481969),(805,6789181034780523896965),(806,3514711),(808,7010586999660439797894),(809,94568872820868),(811,4612172457770383720468),(813,3383639),(815,7969961814929762885780),(816,92369849565316),(817,139648849559684),(819,193520556695584),(824,729668911339962396),(828,3514721),(829,963859390498111574),(831,12544330965056739680276),(832,3449189),(833,563009333223907396),(834,2924887),(836,4058770141607283523654),(838,954852191243370580),(840,1765472083938951214),(842,864780198695960640),(848,819744202422255670),(849,1116981777828708472),(850,20771378174561053910273186345859284998),(851,729666712316706840),(852,1134996176338190460),(853,986392784549552285),(854,65893984305373307922112576),(855,309517956961044677848062902278),(858,119860996178004),(859,65894279507321682803384404),(863,170428463505430),(864,4320608862524291282464005604655240),(866,4612172460518827106333),(867,119697676230353639839383581),(872,62870636635070970534658181),(876,1148521271623344298),(883,7010591510957521100953),(884,58337423101966889293914246),(890,123709890470023),(893,34088551628820),(895,202326179184688),(897,2891897),(916,58337681405925716353327257),(919,6789181034780523896968),(932,6899906537418279641241),(935,119860458913820),(948,828759099801927719),(951,14631403688),(962,102762716440300402241642502),(965,14631403692),(975,48966882738162446358429712),(978,119860459126838),(988,837758600931737658),(991,13135613054937746481172),(995,13135613063733839429652),(996,12483231802),(1000,8707705472689861009553),(1003,119860459208768),(1011,517249968874847473924858459855352206852102),(1012,6899875012220955107473),(1013,117659959255191),(1014,109959485259848),(1016,136354073247864),(1018,1860126839675478041),(1020,12544930000989502316573),(1022,544986138285875229),(1024,1062955626542637201),(1026,169330495340569),(1031,126457259778120),(1036,1441205211435089945),(1038,140200685731974),(1040,76471679362600695548346502),(1042,1121506819946389657),(1044,138553096503420),(1062,5111783782268614689041988446756884),(1067,103374594995273491332653087),(1068,1612345298024587311),(1069,12617964804669589348377),(1070,871594416043372443829702672401),(1071,1013405584475791494),(1072,3416373),(1073,8120582164),(1074,828762948092846230),(1075,12819226787),(1076,68727665008748),(1077,208915598770235),(1078,3449141),(1079,32039854985043497655091206),(1080,116558433329173),(1081,3416405),(1082,3547457),(1083,20669980692),(1084,3481957),(1085,218257487446022),(1087,23576488659885075309133830),(1088,66524816064544),(1089,3383607),(1090,2629943),(1091,3383655),(1092,3984960638517342969894),(1093,3088695),(1094,3416445),(1095,59155696701940190316491329920549257301),(1096,544988886930563097),(1097,4612235516959917588512),(1098,20670013460),(1099,3514709),(1100,3121461),(1101,4612235516961729503252),(1102,9187455939787927240776),(1103,1531332185201221714),(1104,544971293200875552),(1105,2531449),(1106,136904701305001),(1107,186923151433747),(1108,1121520017039089824),(1109,169328750338073),(1110,108210298332287598609088534),(1111,139102986403949),(1112,1860053722890649650),(1113,3514649),(1114,2793781),(1115,3121467),(1116,17114341559),(1117,6896326306411387140988765131210772),(1118,391859900516663321),(1119,391859900516605960),(1120,3547445),(1121,972886381230612566),(1122,120960977461407),(1123,2941049),(1124,128106528039079),(1125,12986944728738130567197),(1126,563017031013466192),(1127,544982289659494420),(1128,76171514163677233965932569),(1129,69521130654015938212904985),(1130,4612172457769041264672),(1131,2089023),(1132,2150158270771006118235229424582662),(1133,2287643980713353723924),(1134,1148524020670529670),(1135,977391630326628438),(1136,954858789118541908),(1137,833258850064728128),(1138,977391630326628436),(1139,544986138285875268),(1140,7121271969902421655688),(1141,7121222428107295891592),(1142,64382716314343088936083592),(1143,871615572245220233130392420382),(1144,3763460089245669244944),(1145,7969822190145161576581),(1146,4464548961735374250004),(1147,1040449724912951465),(1148,14020088513050138288157),(1149,8560194574893215719577),(1150,1711436585125978141),(1151,869295345141883030),(1152,1531271707766587412),(1153,85838345315523856779345932),(1154,544988887400448032),(1155,1657464863356452912),(1156,17114341563),(1157,12581116354168382291997),(1158,3416421),(1159,4058770141606411108425),(1160,869292046204256390),(1161,828762947555868816),(1162,123314344747336099095494722),(1163,62870636635070971071570060),(1164,31133308234820811571667012),(1165,3984960637417630015513),(1166,170428463505446),(1167,3984938116670110089284),(1168,574469467638996418572978274436),(1169,153933305774087),(1170,76472638606797828695203973),(1171,563017030879166532),(1172,1121523864054464665),(1173,1711563579860025412),(1174,68725584339012),(1175,208915598639163),(1176,66524815949856),(1177,1040450275608436886),(1178,1148519072331456665),(1179,6936818033366131671174),(1180,136902687924377),(1181,14227767359),(1182,869297544769232919),(1183,77076142290422957528449158),(1184,117108458356764),(1185,6899911046515867852950),(1186,1148521271623278762),(1187,1148520721666203798),(1188,1121523313090625705),(1189,869298094726308013),(1190,7121298999747529793705),(1191,1657464855974109232),(1192,842274297670262934),(1193,68010047053911997807755400),(1194,186931205046339),(1195,11437229051169768382483),(1196,1531277205727518740),(1197,1148522920890466438),(1198,29319919496391667547873300),(1199,846779546565206189),(1200,7859155249146438557843),(1201,127008023060630),(1202,846779546565075101),(1203,136352395354232),(1204,208915598639155),(1205,855787295844180131),(1206,7121289991998519304368),(1207,229253879201817),(1208,12102253102791964262424),(1209,1540282755446382614),(1210,169882936098924),(1211,169330495414297),(1212,1657384043010334737),(1213,16979918968),(1214,127008694264009),(1215,1044962120432017577),(1216,175932665503806),(1217,463918596079820820),(1218,106115154280476),(1219,8389607545),(1220,193137991266184144307630505990),(1221,193137688850243785514731831302),(1222,869299193029795985),(1223,869298094726373530),(1224,37783433354953237272592409),(1225,170436516528135),(1226,4612172442925231693872),(1227,8120623124),(1228,968375087236694169),(1229,544953148775776276),(1230,12483649703),(1231,9334975842586549657757),(1232,855785096552456355),(1233,6174711827),(1234,8117414157133615824917),(1235,55617007930405251917725829),(1236,968378385771602073),(1237,169330495381533),(1238,3579082728199514390536),(1239,1531271707766628372),(1240,1531277205324767261),(1241,381158625205538597054283300198710774341657),(1242,1783485381862867010),(1243,972895730301067417),(1244,1603340847884705865),(1245,1585320401322975264),(1246,139100906020892),(1247,544986138285875220),(1248,544988885588246557),(1249,1040435979876753577),(1250,3375225),(1251,2547833),(1252,196819964190790),(1253,25502392442),(1254,436895897998598173),(1255,13208332681419566948390),(1256,11437373172956055093273),(1257,563009333223882800),(1258,980563363679120083354257047618),(1259,37783433354947741056475161),(1260,207264116547604),(1261,1477234008990973960),(1262,101167350997015),(1263,11275305080),(1264,26297272838376434461474824),(1265,1121523865665216696),(1266,1148520721666203814),(1267,68725986992153),(1268,227057338966066),(1269,9187383881097264046233),(1270,3984938120519206117396),(1271,8120655892),(1272,25502392412),(1273,1261054627055607816),(1274,544988887400390688),(1275,17047396476),(1276,139652809531549),(1277,1612345298024538159),(1278,4612235510914080219156),(1279,8389599291),(1280,1441187618846335008),(1281,4612172453921891262489),(1282,17047724116),(1283,76770700660638330011238416),(1284,170427993604118),(1285,17047724152),(1286,14021056788618216644628),(1287,292768064330842144),(1288,7121289985950198505625),(1289,15053020595190753755202),(1290,1711436584387567645),(1291,1121523864994128056),(1292,14021128846213328371780),(1293,414377900465676308),(1294,136904298913942),(1295,9334921800491069710505),(1296,3088753),(1297,1711436585126076501),(1298,68727597703253),(1299,66497856833785376866992273),(1300,1540284404982276166),(1301,66497856896837421186056339),(1302,6198835678227975020690),(1303,118211795796121),(1304,14497275927),(1305,17114292407),(1306,68727597662228),(1307,837765198806908986),(1308,1761415),(1309,89070643503128),(1310,68727665008732),(1311,8523251546599669833878),(1312,25994340335143131013070854),(1313,1148545463831879849),(1314,1657384043010400304),(1315,1540278907021344790),(1316,68727597793372),(1317,74961296842291665103732761),(1318,1697925785170124868),(1319,2809977),(1320,96722330269027684709810201),(1321,869290396399935622),(1322,20670750770),(1323,1148522920622030982),(1324,1148518520494489624),(1325,7121289989798489202822),(1326,855785096552431639),(1327,108211478892374323542409238),(1328,1531274456680013844),(1329,118761685459091),(1330,121504424468565),(1331,63140865323836744350787136037151031302),(1332,8389599324),(1333,7121289985950198530201),(1335,41210530464962942217978345482055991416),(1336,1441187618846138393),(1337,1044931881915711527),(1338,309521885674819531262147313684),(1339,186922681524244),(1340,5030515483991691649144080542466200),(1341,869299743993495686),(1342,14631403655),(1343,153933775577095),(1344,1441205211435089949),(1345,1657464863356223536),(1346,106115422715932),(1347,1585320401322614801),(1348,140203706032315),(1349,66526158184477),(1350,774704905935560759),(1351,6899906537417474179206),(1352,1008912432222363744),(1353,66526158143513),(1354,299607182058718186207935930374),(1355,65289410679062857581273236),(1356,563003834994483220),(1357,66526158217241),(1358,106115691372688),(1359,544988885588246553),(1360,544971292261195801),(1361,8560118007651766509701),(1362,77076953929147253422948486),(1364,1441205211434975257),(1365,11437247068317862322198),(1366,563016480385048635),(1367,56826413320329801267052684),(1368,855787295844196525),(1369,1010261835289819438783794733076),(1370,119686534126683053747281926),(1371,17047437516),(1372,51987721358538431929761808),(1373,186923151433795),(1374,1711436586065502285),(1375,10330613560679854186504),(1376,202322018680940),(1377,85837312243812533516058644),(1378,3911101602428973842438),(1379,4612149937022460805142),(1380,13208724541872590930023),(1381,563003285574426653),(1382,1396148323769114649),(1383,195720318378052),(1384,96725650673923516201844767),(1385,229256563753019),(1386,1585320401322631191),(1387,3539065),(1388,186922681532435),(1389,563017031751573589),(1390,4612235508165166907465),(1391,202317387407369),(1392,101167352037535),(1393,2150175607069896720337866078683142),(1394,13135613063734309331012),(1395,1612420065151172678),(1396,233653469315120),(1397,238049972076569),(1398,65288746528717261757423752),(1399,1769950941131726854),(1400,1967628966458137380985054450286598),(1401,136904298913990),(1402,17114341535),(1403,837716264297431065),(1404,5704810515),(1405,1441205211435089951),(1406,1441205211435032607),(1407,1715938534814793778),(1408,1860126840749572166),(1409,1148519072331587753),(1410,10330613546385800347668),(1411,3210102798631603216404),(1412,9297717526029566222361),(1413,12349530247),(1414,1148544361367527598),(1415,762594640688454134413639417862),(1416,382840056878145558),(1417,2089190),(1418,2810197),(1419,3468402264857574424596),(1420,7121289990348245041297),(1421,195728976158818),(1422,9298154421375527026716),(1423,140200014643334),(1424,3579051192005463244829),(1425,31133455808772301266485295),(1426,436896998315450393),(1427,1697917539571220550),(1428,15237506057473788264470),(1429,828755251309903921),(1430,1477255999693332550),(1431,11437481259347111985199),(1432,1540282755446382662),(1433,4381530368342877992108847482986632),(1434,13577299087541930426401),(1435,1585320401457192992),(1436,1013428677709660317),(1437,9150544416351546679416),(1438,32039854985041848588976134),(1439,12101528030949210136584),(1440,10256632915856673923093),(1441,68727664672816),(1442,963876435813646364),(1443,1657469805655556105),(1444,1657381293090275375),(1445,9335038892430503157900),(1446,1531271707766628381),(1447,1013430876934512797),(1448,65289410742128095838478472),(1449,1121523864993865881),(1450,762594640688454134413907853318),(1451,12483739699),(1452,1121523314097316009),(1453,195721325019204),(1454,120960977428637),(1455,435579043897361967706576557386363226685446),(1456,3394583760616230035526),(1457,17114644654),(1458,208915598680155),(1459,3448953),(1460,175926222757905),(1461,1711436585126076507),(1462,8117540287062857719961),(1463,905319193217540233),(1464,13578244930324090331184),(1465,414379000178556948),(1466,8818408463377465000094),(1467,119697676230361337695944770),(1468,2535571098588731946571302363709446),(1469,1612345297286537254),(1470,66498963701488990584733843),(1471,12986944727637813633041),(1472,58337681405931763667280006),(1473,1139540461855670429),(1474,7896062248644240433304),(1475,8032626513990533241755717719015430),(1476,3136239260594954567709),(1477,84628386433217747979804692),(1478,292766415063269396),(1479,76774906955189633609343124),(1480,436896998315409437),(1481,2656628394086260350982),(1482,208915598680141),(1483,986392784616775837),(1484,6936818041613878403212),(1485,8707709976289488380037),(1486,55616971036922052972101768),(1487,680079281820721172),(1488,1531274456545304595),(1489,229256563752980),(1490,188022797295623),(1491,118210789040281),(1492,175934679687233),(1493,123709488275654),(1494,1531277205324800020),(1495,1396163717401862169),(1496,138555109081197),(1497,66524816064560),(1498,1040434329870999715),(1499,210469755946921769259369668614),(1500,1116976278525354005),(1501,2435078314017396170758),(1502,14500672116392252841990),(1503,10256772556582583205911),(1504,828762947891437715),(1505,1396170314471628838),(1506,1711436585125912605),(1507,208915598516253),(1508,6936818041063988338828),(1509,20771398456974586570857357837525565446),(1510,20771398447066532342024390612902699014),(1511,284378992093234247449779208708134702832377378155773958),(1512,12618036868861838114889),(1513,39556538327808695674283825198311376573608136949766),(1514,391859900986613785),(1515,1842008533156143110),(1517,175928370536465),(1518,1657385139233234953),(1519,1441187618846335024),(1520,1531270608053674009),(1521,118211795820742),(1522,138555176222804),(1523,1135028610454421532),(1524,1585320401457225760),(1525,12986944727636202749969),(1526,136904835915848),(1527,8560329678483520512136),(1528,391859901724844057),(1529,7564011843719496286365),(1530,1139532215451222173),(1531,175938973736992),(1532,119861130395734),(1533,972894627433259077),(1535,1924905698787647186123845082854432114437705965966068940806),(1536,7896062250843532099735),(1537,6247175296520443543986182539051014),(1538,10330460425648139870216),(1539,1139532215987372060),(1540,1144053408404865052),(1541,9335047913369357680668),(1543,139654688743496),(1544,8302025743846253764742),(1545,14497276039),(1546,136904835653801),(1547,1261090917985812505),(1548,1139547059998621724),(1549,123159933714528),(1550,1139515171880018074),(1551,121510330343571),(1552,57430765657765662059315344),(1553,1148520721598955670),(1554,1040442028130115750),(1555,123159597514848),(1556,846773498579877931),(1557,140200283398255),(1558,9335169524311380041848),(1559,9334921796641772249222),(1560,1071983719269867686),(1561,544750141319921844904694808710),(1562,65289410679056260041703569),(1563,7379400247656378327068),(1564,65289853400915678338359429),(1565,1148518521636069520),(1567,140200014446650),(1568,9408879926765283516582),(1569,9150314730021503279224),(1570,5030493192607359946244923663122552),(1571,29319845709415373246562324),(1572,12617996332616565383199),(1573,16711483476),(1574,783714856385847430),(1575,175926222970927),(1576,119860458881048),(1577,3984938119419358945350),(1578,71333560112250490971201669),(1579,869290396399902854),(1580,139104864895060),(1581,1477295581642145860),(1582,1139532214645030940),(1583,1135013221654036508),(1584,17047691388),(1585,1148524020133863577),(1586,130869097962632420547338246),(1587,1144033616793378936),(1588,68008977214817165452148883),(1589,729669461565677652),(1590,7895936133009253769302),(1591,9297888682611179692156),(1592,64079451742694310860136532),(1593,188030850342919),(1594,8120410131),(1595,139654957080733),(1596,9150544416351278243960),(1597,544988887064944669),(1598,9335061429123290472544),(1599,7969822186296669536391),(1600,544987237797502998),(1601,55616823408919120069165201),(1602,1612380482732482633),(1603,1531274456948449300),(1604,8264871014483444801632),(1605,2435213437400923652102),(1606,435592005614818573862963113779566822359105),(1607,1396183508611162134),(1609,1540278906014310419),(1610,940872212699876083762569822214),(1611,574469468045000457171451945096),(1612,67707741924590695915962393),(1613,6789226074075802443912),(1614,1585320400853245984),(1615,9150593969136754761753),(1616,1787975236655317061),(1617,15237560097920403259411),(1618,1044931881915957257),(1619,154489773064212),(1620,9335119974268373672000),(1621,102262634897459),(1622,118477608307068424572575750),(1623,208915598630997),(1624,1117015865104793620),(1626,65288783422205408773832849),(1627,563017029335457812),(1629,544750443698950701151732007046),(1630,23891640387),(1631,41210631956251213171186702333485752440),(1632,9335119974267702583350),(1633,169330495381529),(1634,391859901724811284),(1635,990912326759809175),(1636,9150593919658731511833),(1637,1540314091527774278),(1638,544982288518348825),(1639,6530926617748053295238),(1640,118788399055734680294965254),(1641,544971293200719897),(1642,1441187618107924497),(1643,20669693971),(1644,20670226451),(1645,6789194545579406074001),(1646,1603350193397932100),(1647,7859042644861767557144),(1648,61662227405362346151051288),(1649,1121524414817165481),(1650,1144051209113960601),(1651,391859901724811293),(1652,1540282205959020614),(1653,8265100700813488201824),(1654,66498779238544706290942085),(1655,279253415413096470),(1656,940928126220009540110397136921),(1657,6287802016356599351716692508221456),(1658,107606942173071617273995332),(1659,842273196816441398),(1660,66524815818769),(1661,195721459155012),(1662,871615572245197715132054241310),(1663,7707625160090007762328361745235974),(1664,544987237797503046),(1665,1540348726613811279),(1666,66524815761425),(1667,9150593935603999088665),(1668,25502392371),(1669,7707625166437126623771440829317126),(1670,1121520015763767465),(1671,69787005302761323715306171338552754182),(1672,37782916823594578735210516),(1673,41376785440859979575929013322203701273),(1674,1121523315909255337),(1675,188030850342991),(1676,16040902827),(1677,9297978736455878959163),(1678,1585320401322639377),(1679,8264979114614571147327),(1680,66526158184473),(1681,1391752478428946457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2185368,get4 s2185368 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2185368 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a742adc3cb0a79 0x136419f813d0702 0x12b4265843d09fa 0x14643b0836711a6) (w 0x1e8c2c383b508fe 0x2f543ce80bd0baa 0x4f6055802504fe 0x14644f68547196d)) (q (w 0x163418187c8895b 0x4f426585271532 0x13f46088a4311a6 0x119425687a1087a) (w 0xed437287610e82 0x9fc1f18bd51406 0x2f401280ab0a32 0x345441e413d81fa))) (q (q (w 0x2a6213fc7731a26 0xc040848bf1101e 0x2f414b8d0d0b1e 0x342440243b587c6) (w 0x1d5a2c9c5ff0d86 0x120421e870d1822 0x286c3b584cb08ca 0xc040848bf11532)) (q (w 0xf8c1da858f060e 0xed605e802504fe 0x291a2ebc0bd0959 0x191406c863506be) (w 0x1334236847f0672 0x99c54c8a1b13d2 0x163c18081090ae2 0x164c32d8d170bae)))) (q (q (q (w 0xf8c2ea83b509b6 0x9407e813d04fe 0x58c3e440fd817a 0x223c2658a571532) (w 0xf8c38580bd108a 0x279c3ba82971076 0x23c52b413d9a0e 0xa5c09e89c303da)) (q (w 0x161c406877509fa 0x207c384870b095a 0x3264683883b0fee 0x9405589e701fa) (w 0x155442040fd817a 0x4f61ed8a4b17aa 0x16d40ce803b0229 0x25ca0b1cab308de))) (q (q (w 0x21bc06c81331176 0x22c415884cd08ae 0x22cc44b848702c6 0x17fc30382190cb6) (w 0x25dc1338bf11436 0xc0452b87c900ee 0x4f405e84b10b1e 0x208c388870f0156)) (q (w 0x20fc1f180fd0ff6 0x3541544163804a 0x6ac18085d9021e 0x29444238c9f0c4a) (w 0x4f405e830f02c6 0x58e055802501fa 0x4f405e884d0ef1 0x58c2aa88410156))))) (q (q (q (q (w 0x2bda13fc0fd004a 0x18940d585d91366 0x155413f8a511092 0x2ac07e813d02c6) (w 0x8ac18a40fd804a 0x2f44cb87a8827b 0x2a520b1c02501fa 0x2f542ea879d0f46)) (q (w 0x3f405580bd02c6 0x206c3f98a9482c7 0x3f401280ab0e0a 0x345c4aa8cfe84ff) (w 0x65c32d8873111a 0x158c66686b10d66 0xfbc0828b091766 0x27bc51b42a98156))) (q (q (w 0xed618083070612 0x1d0c24e81c90989 0xed41ee8a9b00f2 0xaa42c78301031e) (w 0x58c05e827f0baa 0x224466480fd004a 0x14ca012c0fd0aba 0x279c42a40fd89b6)) (q (w 0x1c5c16041638aaa 0x36c01288031056 0x21b431280ab1622 0x1464059418f9986) (w 0x205460789e28167 0x1ecc3bd82970166 0x2154425818f0b0e 0x1c5c429855502c6)))) (q (q (q (w 0x2ce01288031056 0xd142b2896f0d65 0x2ac54a80b2831f 0x94401882b0e2e) (w 0xfe01f8020804b 0x2ae0b6808902d1 0x1d442f825f0c79 0x159444589d08167)) (q (w 0x9fe2518c7c82db 0xaa60f483070519 0x105a160c0150cc5 0x35406f883f083e) (w 0x221435f43b5906a 0x943c643db862e 0x37c46b83da8a67 0x1e4c2ab85328b0f))) (q (q (w 0x164e2ab878c8a67 0x175e25084910f15 0x27522ecc02518b1 0x306a31ec6450ade) (w 0x15f2378c4a10922 0x188c441888d191e 0x1d42385c3170c42 0x15543bc47578aae)) (q (w 0x24bc44c88948f5b 0x64459c8758901f 0x107c46b83db03ea 0x7d60128835076a) (w 0x94c46b862b07b5 0x1c3c1e986a504a2 0xed60d587fb1046 0x23e0478ccf03fd)))))) (q (q (q (q (q (w 0x20b60d58a3107b5 0x20b241ec0b910ed 0xed4408842111ae 0x20d40fa88471762) (w 0x7d642887af004a 0x108622e845b0819 0x117624b81db197d 0x46a416c71110be)) (q (w 0xed44088845808e 0x2f245d8882d108e 0x8fc59d86a300b6 0x1ddc29982c703b6) (w 0x1f244288025106a 0x299a1dac2d705b2 0xc6c2388b79178a 0x21dc43686250d92))) (q (q (w 0xb841da87590172 0x1fec411870f07b6 0x2f3c2be482d90a2 0x15c430a888d0c42) (w 0x2ebc3e4860d1106 0x1d6442383b508ba 0x6440ce81970356 0x208c3878533105a)) (q (w 0x37c01288350ff6 0x7d441f885104ca 0x1aba0fac5d90f5e 0x15f4283809d08ae) (w 0xabc1588895125e 0x188c10c8861111a 0x99c2b883170c42 0x11e42348d0e876b)))) (q (q (q (w 0x225440785a710da 0x115c10582b48a0f 0x14542be85f916f2 0x94c10c86c900ce) (w 0x203c2d385ff10da 0xb741338571112a 0xed461f445785b6 0x21443fd88230e1e)) (q (w 0x15f22d3c1f511ae 0x1b241588315179a 0x17fc43682190c4a 0x99c2b88895101e) (w 0xc541288b0e8bb3 0x185c10c886d0c42 0x59c02b8b1e901f 0x2bc40782b1025e))) (q (q (w 0x1f242b882670bb2 0x1d64423849708ba 0x6740cb81a70356 0x214446b85a70322) (w 0x208c388870f0a66 0x7d401288350ff6 0x7d601288350ab2 0x235c37d80d51439)) (q (w 0xdb222ec7a71062 0x1c0440b845d0356 0x21b436486250fde 0x7d401287a710ee) (w 0x20bc691887686db 0x9441b87a706da 0x2bcc686817a86db 0x141a22ec2971a2a))))) (q (q (q (q (w 0x28cc3e483b505ba 0x6ac3f78701102e 0x7d43b8845d1062 0x115c1da4507804a) (w 0x205c51987c908af 0x169e01287ef0e02 0xc044a382c71801 0x137c11c887e8bb3)) (q (w 0x17fc1f5888716f6 0x17643e488951532 0x6740cb81a70ea2 0x20241ad84cb0b4e) (w 0x20c468a8d0d1066 0x1fbc3808817020a 0x7d43b882970a66 0x169e0128507105e))) (q (q (w 0x1d44087847d194d 0x1f244a385d901aa 0x141c2d381ab08ae 0x14cc082836d052e) (w 0x1fbc380881703ea 0xdb601288370ee2 0xcc18183050165 0x115e1638af30b1e)) (q (w 0xfc3f483af0d6d 0x21ba283c25f0fa2 0x19ac4ea856f19fa 0x19e428a859710f6) (w 0x188c31380db111a 0x205c46b881907b6 0x2c420287ef0e02 0x21c43a884571062)))) (q (q (q (w 0xf6e0128105015e 0x1e9a283c05b0a0d 0x20c21edc02507b6 0x1d4422b83db0356) (w 0x9408280af10e2 0x18342328ad287b7 0x41c41882791152 0xb641da81910356)) (q (w 0x14cc13283db0f92 0x1fbc380881703ea 0x1e9c1b688370ee2 0x161c41743db804a) (w 0x1c0594457804a 0x31a418183050d1a 0x6440d588310b1e 0x940ed82c708ae))) (q (q (w 0x115e16c83b48167 0x115c0cb84210b35 0x183c30a864d0562 0x15c416c8baf0c1a) (w 0x9943a880b30f92 0x20bc06f88710162 0x14cc08287a707b6 0x1dc43f78701102e)) (q (w 0xdb40578025106e 0x8fc283868c8167 0xb1c5858b97154a 0xc0417e85d903b6) (w 0x94c4608b0e87b7 0x14644e589910d9e 0x20c43f78701102e 0xb6c16e802508ba))))))) (q (q (q (q (q (q (w 0x117441881ab076a 0x1dc43f78701102e 0x10862b881f5004a 0xfa44078bff158d) (w 0x132c1ad855306e2 0x345468688331012 0x6ac083810b1062 0x1c0440b83b5032e)) (q (w 0x20bc13385710fde 0x1d441ed87c90842 0x238403b82d7052e 0x2c42c78309060e) (w 0x14cc0fa877110e2 0x2cc01280af020a 0x155c012883706da 0xd4401040b383ea))) (q (q (w 0x2112083c2c700b6 0x270c586410b80b6 0x2ca0cbc30105fa 0x2fda0fac1f50aaa) (w 0xb644e843518322 0xcdc207436d84d6 0x27c4584337866a 0xed61cf84d886e3)) (q (w 0x21a0bbc1771809 0x1afa1edc1cf18ae 0x2f4c35944218302 0x15c42b086b10d7a) (w 0x11760f58c4088af 0xcda283c02f18fd 0x15c446c82e901be 0x160c2bf839d0ada)))) (q (q (q (w 0x196c25783bb0c3a 0x12fc359888d0d62 0x16b453f83bb0cde 0x12ec0c186670d7a) (w 0xba635d86790356 0x28f21cec1e51739 0x39c478453388fa 0x14922a9c40d0816)) (q (w 0x7d439b43918722 0x172426983708a4b 0x2ab444a8a150afa 0xc6a1b8c2670ae2) (w 0x8341764587834a 0x299a176c2c714a6 0x11c418a83170326 0x133e29484ce8b4f))) (q (q (w 0x17aa2ecc4790c89 0x1c7a2f5c25304a2 0x34642c6460f83b6 0x136c58946278572) (w 0x21cc4468a0c8fa3 0x15b428b857a8fd3 0x203e05c8b8a8af7 0x251a40cc5711161)) (q (w 0x1e02416c29901f2 0x37c67748339952 0x2b442f58316909b 0x1b3c10c887518ca) (w 0x15c44ca89cb0d86 0xc0c2c7485f84ca 0x23645338cd490fb 0x221628a8471178e))))) (q (q (q (q (w 0x2f1c44282e10b4d 0x5fc0754891989e 0x32ea454c27b04ee 0x2cf466e48b3828e) (w 0x22ee1f583e9158a 0xcbc19381cd14f5 0x3ce079841891a7 0x19c1ad85f303c5)) (q (w 0x88c11b807b0c26 0x9ec5238111021e 0x220c32d85ad175e 0x2f4132864f0cb2) (w 0x108c20d441981be 0x2d45d1441b809e 0x11c42b086af0d66 0x23c62c1857f0ada))) (q (q (w 0x134c4aac4531161 0x14542be83a3090a 0x1ac42b88267125e 0x20144c8c6b3111a) (w 0x26ce35e88c104ce 0x278e02784fb0405 0x335a501ccd91a15 0x14144584a0d8162)) (q (w 0x102c06c85f48a0b 0x153467d40d9881a 0x243428c8a188817 0x1f449845f5911a) (w 0x6745aa8115143b 0x13c0c34a318172 0x1412525c4430542 0xe8c3588a0307e2)))) (q (q (q (w 0x99c359888d0afe 0xfc635e88c1112a 0x141616382ed02d5 0x15f2528c05b19d9) (w 0x20245bc2b1116e 0x220c16c8a6d95fa 0x2a5635e88750d62 0xa540788c831875)) (q (w 0x2a9666d8c3a9537 0x213a553c29503ca 0xbd4488484f9626 0x12ea556c32f0652) (w 0x21d44484ab3832a 0x2246359888d0d7a 0x300a2dac5b50d31 0xc5c498817f00fa))) (q (q (w 0x1a660d5810f022a 0x5a215ac2670569 0xb445084ac7983e 0x2b4e14d88d29423) (w 0x29ea579c13f1839 0x2bde197832904c2 0x2aca0aec15d05d9 0xa6c1034ab388ee)) (q (w 0x60c46c4b09809e 0xc444dd8b3708d2 0x190c34849bb84a2 0x2dac28a858308f2) (w 0x13c216812c8d23 0x28c2585c1c30536 0x1af458388c10b5a 0x158c669822d0aa2)))))) (q (q (q (q (q (w 0x28c605c8aa110c6 0x2d4478848310dd 0x120e28a847110ee 0x21a2478c47f0671) (w 0x2a862b8856107e2 0x234c194826314f5 0x1c62583c29b058a 0xc40178a371846)) (q (w 0x1b94038806f00d2 0x2c4e17b8718961b 0xa2a58fc2950db9 0x1b7414a81fd1752) (w 0xb42b186bd10ea 0x2ce601886e5005e 0x2ce438882990511 0x2ce63728031005e))) (q (q (w 0x28ec012855711c1 0x1a4038806f1672 0x12c44d94b3b8022 0x2c3445586f30dfa) (w 0x2aa25bcc6bd1182 0x8c5bc80191796 0x21d453886f30dfa 0x22342bf857d0d7a)) (q (w 0x3c00385630d66 0x15c438880111476 0x1c5459c8b3b161a 0xbc589828c9553) (w 0x2aa437686e50062 0x1b52554c559051b 0x2aa43468025163e 0x1c00786950dca)))) (q (q (q (w 0xc401782890022 0x2a4c38842898dca 0x4414882931476 0x2aa62498a7c9527) (w 0x99c2ac8a930d19 0xbdc141828d161a 0x44003800f0cc6 0x1a52141c6e50512)) (q (w 0x1c00781c317ee 0x4940c888750022 0x1af4016802f015e 0xa6c36e42898ac6) (w 0x1a414481d5051b 0x2bc092850700de 0x994431802d005e 0x21da0eac7190506))) (q (q (w 0x1af44608289815e 0x2b6443d89b48a0f 0x1bf401183450cfe 0x2f6c3cf46e58de6) (w 0x3c4408afd05be 0x1af443a8011000e 0x2a4e05b82830ac6 0x266e06d81991335)) (q (w 0x2c3616b858f0cc5 0x1ac2554c4a31551 0x198c14185630fea 0x1c00781d51476) (w 0x21ec30d41d58022 0x186e379802305ce 0x230a3fac5590e29 0x756019802f03aa))))) (q (q (q (q (w 0x5da42ec1a910b9 0x1e7c37980231726 0xdac35d867910ba 0x3c00c86bd0b5a) (w 0x8dc1f58011000e 0x15444e880df04f6 0xa0c2b186b11106 0x1564497871490bb)) (q (w 0x22340d584b505ce 0xeec30e85630d66 0xb9e37e82370046 0x16bc173803b0225) (w 0x16b437e80230b76 0x187611b85630d7a 0x44c03e807f1505 0x2174254861d0352))) (q (q (w 0x15444e8827b05ae 0xdac06f86b90c92 0x220c35e85ad0cc6 0x3c00c85630d62) (w 0x1fe1418011000e 0x1374309807d17b9 0x8de1b586fd046e 0x1e7c30d8cad1439)) (q (w 0x9b41358aef0476 0x8c11b827b115a 0x192444386f30dfa 0x12a442d88830d72) (w 0x112c223807f081a 0x37c2ae81d5080a 0x28ec2b186b10cb6 0x1c00780190506)))) (q (q (q (w 0xc461242378022 0x8dc38686dd0066 0x15740ea84050896 0x158c3588883175e) (w 0x8de00882831476 0x9ea30dccf10505 0x220c30d896905ce 0x158c359888d0d62)) (q (w 0x6a4254828301be 0x44c2ac8715096a 0x37c03f840d046e 0x754202844b088e) (w 0x196c35e85ad0aba 0x6451d85630d62 0x44003800f0506 0x1fc51c870680ff))) (q (q (w 0x8c12987e680ff 0x8de14186f30dfa 0x324c13d835b03c5 0x172c2f880c10136) (w 0x161c0d685bd0b42 0x20416f82371262 0x8c2ac871510c6 0xfbc08286f30dfa)) (q (w 0x21d413284390df2 0x215c359888d0d7a 0x108c38388830d2a 0x1ac432d81d500fe) (w 0x3c00c82830ac6 0x21ba11bc011000e 0x1bcc37e8023178e 0x31d423e857f0ada)))))))) (q (q (q (q (q (q (q (w 0x158c359888d08e2 0x44003800f0032 0x70c14686c085cf 0x218c05782e70ce2) (w 0x3c139806f005a 0x99403f8011000e 0x29f211bc2370506 0x5bc0b4805d028e)) (q (w 0x8de11b87f485cf 0x1b74018802d11d5 0xbc1448122881b 0x1af446081c3005a) (w 0xa3403f82830ac6 0x3c008867100fe 0x2a544f7444b800e 0x158c37986fd0046))) (q (q (w 0x4400780070d2a 0x118453e44718506 0x5bc02e8471146e 0x1bc03482d31552) (w 0x1c007801900e2 0xee2230c6e10022 0x2a0c37c83cb06fa 0x80c4ac824f0dca)) (q (w 0x29f42908a93133e 0xaec5cb816102be 0xb416b82d9146e 0x1c403780690062) (w 0x21cc04382370d1a 0x158c35c86490d66 0x1c00780190d2a 0x4840c882830022)))) (q (q (q (w 0x1b7416981d508c2 0x2cac18c416180fe 0xc401686dd02c2 0x1a542b186bd10ea) (w 0x6440088007001e 0x75403f84610242 0x1c00786710dc2 0x2304144844b0022)) (q (w 0x48614185630d7a 0x8c1328a6d10c5 0x1ac444186f30dfa 0x1a542b186bd10ea) (w 0xa0c008800f000e 0x158c23a8a4c82c3 0x620eac2370d1a 0x44003800f02c2))) (q (q (w 0x3c0ea801882c3 0x2faa0eac011000e 0xe845af88d90622 0x2b6c65785830ada) (w 0x58416f82e103aa 0x1aec43a888d0cf2 0x1a542b186bd0d66 0xa0c37986fd0046)) (q (w 0x1a34090871508ea 0x1c0078019046e 0x103432941218022 0x3c003807f0242) (w 0x2a2c141407f8022 0x1c11b868d00fe 0xf1203fc011001e 0x280434a41218756))))) (q (q (q (q (w 0x2bc092819103a2 0x22ac36a8863086a 0x44003802f001e 0x21d4132807f005a) (w 0xa0c2b186bd1182 0xb40178952824b 0xdb45a786ec82c3 0x304c38381611476)) (q (w 0xa0c2b186b11106 0x1ee40928671092e 0x1fc003800f0022 0x1c1c5868bae824b) (w 0x1fc21a841f1476 0xa0c2b186b11106 0x586003800f0022 0x58409280af1129))) (q (q (w 0x1ee42b186bd1182 0x4960088007001e 0xa0c0b0c5070ac5 0x1b54146812283ab) (w 0x2304016802f1986 0x1a3414185630d7a 0x440078007024a 0xb60ea807f0396)) (q (w 0x1afc017c175062d 0xb6444a81d58102 0x220c37986fd0046 0x1af446088750d62) (w 0x3c3dc82830ac6 0x19c2101c011000e 0x80c376802d1356 0x1c00781250d1a)))) (q (q (q (w 0x158c35e88c10022 0x11b4643402d8506 0x1bb4484802c824b 0x29e419542038e32) (w 0x15642418714846f 0x223437986fd0046 0x23044d588e10d66 0x1c403785630d7a)) (q (w 0x44338828300d2 0x198a011c007001e 0x80c35e887506a2 0x44003800f0ac6) (w 0x1b8416382e6800f 0x1bd443180af000e 0x1fc132802d0046 0x13e427840078506))) (q (q (w 0x1c38880330062 0x1b74038871916c6 0x3e0fa8662800f 0x11d456e82ff07ed) (w 0x136c0bd4011868a 0xb626d84fe8047 0x213a018c4db06cd 0x13c4427403389da)) (q (w 0x1be277884e80d3 0x7da038c4f5109d 0x136c1ca407f89b6 0x7de27b884e82f7) (w 0x213a101c4fb109d 0x139c427428389f2 0x7b60f6884e8513 0x213a146c531109d)))))) (q (q (q (q (q (w 0x79c42742e786c6 0xbfe275884e83cf 0x213a0f5c1eb109d 0x25fc42743119266) (w 0xd8e521884e86a3 0x213a0f8c1f1109d 0x2294427436796b2 0xe56279884e86db)) (q (w 0x213a1d0cbb5109d 0x23dc42743ab92c6 0x1036209884e8773 0x213a209cbed109d) (w 0x1664427444b9862 0x10be217884e88c3 0x213a236ca3f109d 0x136c0ec447192fa))) (q (q (w 0x120e5f7884e83b3 0x213a273c949109d 0x136c44744eb9386 0xde626d837889db) (w 0x189a277c9e3109d 0x117442744f189b6 0x136e26d8d1888bb 0x42279c5590d51)) (q (w 0x11d41a285190d06 0x13d62a589868023 0x1aa405784f790c6 0x1a9c012868d0ab2) (w 0xe3c1c985570fe2 0x1c35380250d1a 0x14545068c9489f3 0x13e608284f889f7)))) (q (q (q (w 0x12141a1851f1255 0x10c433d860b1462 0xcc419e80191756 0x100c486861f0a6a) (w 0x119427c85150676 0x1acc44680250d1a 0x187c2ec80070ac6 0x21ec359888d0a2a)) (q (w 0x158c35e88c1141a 0x261a218c3310a6a 0x10c600784310ade 0x1acc460888d09f5) (w 0x14d419885630d7a 0x13cc218800f0c3e 0x2c12007c0250d1a 0x9c52043318172))) (q (q (w 0x1e6467b87408863 0x4fc2fe822489e7 0x1c16383b300b6 0x2fc2408b7289f3) (w 0x141e23a8a4889ff 0x29ea03ac00700e9 0x1c5474531800e 0x1666003893e8a6b)) (q (w 0x9022e5c007126d 0x1c3284241800e 0x186e00388dc8bb3 0x295a30ec00712b5) (w 0x1c287461f800e 0x28600380a08a1f 0xbba1c7c007071d 0x1c49042ef800e))))) (q (q (q (q (w 0xe4e00383928c4f 0x17f219dc0070675 0x1c41045fd800e 0x7c600381f08ca3) (w 0x296a329c00714a5 0x1c40e4671800e 0x1b060038b808d07 0x61236ac0070dd1)) (q (w 0x1c4884185800e 0x3de00380f68dbb 0x30ca370c00718ad 0x1c04746e5800e) (w 0x1ba600388d2811f 0xbb2376c0071899 0x1c45942ed800e 0xf6e00383da8de7))) (q (q (w 0x2b4a282c0070a09 0x1c57b46f5800e 0x576003815c8df3 0x30ba37ec007160d) (w 0x1c5564707800e 0x83c0ed814a800f 0x6ec2fe40138026 0x297a0a5c6f90dd2)) (q (w 0x26e20ddc65b110e 0x1a161ad8a470d0a 0x2122374cad90671 0xbc04046f98aaa) (w 0x1bb4035814c805f 0xa5454d8b031876 0x53607a80748103 0x347c0ea470d934e)))) (q (q (q (w 0x1c243fb881f0f56 0x1af443a86b11106 0x754040875483ab 0x27bc05780bf0eea) (w 0x212c01287350f8a 0xa540f684ee83ab 0x1c4614a84ea89df 0x1bd238aca9d0659)) (q (w 0x7a408c4719858a 0x46614d86e111fe 0xa6c08c8a910659 0x1e7c54587aa8f3f) (w 0x211c4188a110eaa 0x1b7457a884a8f3f 0x212439a87750f3e 0x8f40c2479f8df2))) (q (q (w 0xae44c7800712da 0x1f140c2c2c505d6 0x2124431828f04ce 0x211c3cf8831017a) (w 0x34843d5423d8df2 0x211c3cf8831047a 0x14c415d423d8df2 0x8f611e8774858b)) (q (w 0x158213fc27f0b11 0xaac3c882d303aa 0x161437941d59062 0x212416585211836) (w 0x21240ea87c50f22 0x8f43ee86f9108e 0x20c405f8755015e 0x1e44169827e83ab))))))) (q (q (q (q (q (q (w 0x212405f875503aa 0x65c3e241d59062 0x218c6588267052a 0x1cd4425877503aa) (w 0x20c411e87dd004a 0xc5a0eac6f9108e 0x75211ec2dd0326 0x27ec18a41d5984e)) (q (w 0x230411e8b5505b6 0x1ac435e888710ea 0x16da13fc4cb0ac2 0x61220dc41b0046) (w 0x2bc4314185851e 0x94416f83188b6f 0x3ce17380f28de7 0x1be62ae81f51095))) (q (q (w 0x17f410a813f0a09 0x73430d42ef85de 0x1fd613588188f3f 0x328240cc2e70829) (w 0x160c5e386c70902 0x151c486888d09b2 0x20762b088690d66 0x151c2b78b3d19f5)) (q (w 0x22345068515130e 0x1af435988c1121a 0x207c384880d0ace 0x208637c884703aa) (w 0x13ec424c39f0275 0x243444684d9141a 0x1af435985471182 0x1464012856110d2)))) (q (q (q (w 0x1c24410836b09f7 0x1be4423881f0fee 0x272c0ea46f983aa 0x13fe27f883a9043) (w 0x1582427c99d043d 0x208242dcaa11322 0x22340ea87c50ae2 0x217642385630d66)) (q (w 0x13b2447c0491875 0x208427386c90d02 0x155c61d883104be 0x7543e285710f22) (w 0x217442587350542 0x146442f44e78df2 0x224c0b985ea9043 0x5ce2b88995116e))) (q (q (w 0x207c3fb87091041 0x1eac3e281d50df2 0x251a273c4e71a3e 0xbc13c482181e2) (w 0x1ac435e888310ea 0xbe132856110c6 0x1bb242ec2951041 0x10c02d821d1792)) (q (w 0x187411f821d8032 0x76c1638c89144e 0x160c47e84650eaa 0x20c43c881d50aee) (w 0x32bc28e886e90bf 0x23044468cd90a2a 0x1c242b186bd0d66 0x20c40ea881f0fee))))) (q (q (q (q (w 0x229628c81d49127 0x1a041fb88f119f5 0x24b442f86c90b56 0x1c242568345016e) (w 0x21c0ea84e7103e 0x229418786f90e6a 0x2ac242fc83107c6 0x292c61a80750c3a)) (q (w 0x22b616382a10886 0x217c41d849f0439 0xb1c64488ad101a 0x1e440ea857703b6) (w 0x1be439a808709ce 0x8764498847061e 0x27940f684ed1875 0x230434089ab0f56))) (q (q (w 0x1d5447e86cf0d92 0x211c15088a5043a 0x75427388311126 0xc3c37c8735010e) (w 0x65a24fc557043b 0x158c44887ab052a 0x1c243aa849f108e 0x754273881f0fee)) (q (w 0xc3c37c8735010e 0x65e18084f0810f 0x2ae05585cb02d1 0x6424fc143183e) (w 0x13b63c882c703b6 0x2abc5e4825f00e9 0x13b4021805b020e 0x87404380cb058e)))) (q (q (q (w 0x15dc37c873509ce 0x1692043c79103aa 0x15c40b7816508ca 0x186c425421d84ce) (w 0xb3410e84e780ae 0x8760ea82d70f22 0x872273c4e70435 0x185c4368895015e)) (q (w 0x8241228653055e 0x1eac13581d50ae2 0x1f743c882cd0ce2 0x139a104c2d7010e) (w 0x1f743c882cd04ba 0x752104c209010e 0x1b0414e8847130e 0xb340ea85710412))) (q (q (w 0x8263c880870fba 0x294210ec143158d 0x33ac10e80190de2 0xb3412e80a11062) (w 0x7543c881db0fba 0xbb40af8bc88033 0x2863c882cd0ca6 0x64423829d065d)) (q (w 0xb3410487c50142 0x1e4404387dd04ba 0x2e42ae8cb08033 0x1bd400c87550e6a) (w 0x1f743c882c304ba 0xbc442540a1810e 0x284423829d064e 0x1f743c882c304ba)))))) (q (q (q (q (q (w 0x9744b640a1810e 0x1f743c882c3051e 0x1f12050c0a1010e 0x8260ea80a113fe) (w 0x15ac418842b09fd 0x1d540ea84fd0aae 0x21c3ee829d0032 0x1f14104884704ce)) (q (w 0x22d444a40878142 0x120405f834507fe 0x1d540ea85571062 0x211c05087c50032) (w 0x66043880d0412 0x21e1a2840b07f9 0x19542a3887919f5 0x75602487148143))) (q (q (w 0x82612f825700e9 0x1dd210eca9d064d 0x17f45cc40198032 0x91616181b70ca6) (w 0x28120a5c2c30295 0x11e425f4257804a 0x21457143cd879a 0x5da1fec4bf0976)) (q (w 0x26ec53385b30076 0x223449882110c7a 0x199c2d68a7f0d66 0x11e40d586bb0cf2) (w 0x1af443a8bdb08d2 0x6ac333440b8ac6 0x13b65278bd089cf 0x206a27fc7d11055)))) (q (q (q (w 0x11d405e8b17142e 0x24a22d2c3c1077e 0x345c40b4617853e 0x197423a85f48c7b) (w 0x11041a28d170032 0x24e42b58b53100e 0x13fc2ab88170506 0x169400888068beb)) (q (w 0x345c58a89ae8b4b 0x10f421388071036 0x205c05e85a50032 0x17d4396856b0aae) (w 0x20aa2d2c4ff0506 0xa7439687d50166 0x15742bb85a50542 0x16942aa88268b4b))) (q (q (w 0x10f400c45a58eda 0x17d64608cc2887b 0x209a2e3c5c70ac9 0x171c1b7465d8ab2) (w 0x208c1df83bd068a 0x146432e45c78b4a 0x157c35c86490a7a 0x169441183c3077a)) (q (w 0x1a7a2e3c5c7102e 0x13fc238465d96ce 0x206a238c5c7100e 0xf041df84711a02) (w 0x156440b85a51046 0x1a7e173806888e3 0x206c6808559102d 0x208c1e083bf0772))))) (q (q (q (q (w 0x13fc2e388070b4a 0x12e40de853c8773 0x19e41e083c3077a 0x6f635c86490d76) (w 0x11c400c8789059e 0xefe2d288230ac2 0x150a360c70309cd 0x1bc61e183bd049e)) (q (w 0x205c30c82e71a05 0x1d3416585591736 0x80c1e08667034a 0x1bc429e87890a22) (w 0x1ae432d86790c92 0xf0c1de86b10d76 0x1b04396804f09fe 0x11c400c83bf0faa))) (q (q (w 0x171c40385a51046 0xb2e2d288230ac2 0xf062d286291045 0x1ac44418a731239) (w 0xf045ef824f0ac6 0x13c16587bd05b2 0xefc3ea86c10e5a 0x169441183b90f46)) (q (w 0x13fc2e388070406 0x18f2165c4710032 0x6f21dcc439085a 0x199c0cf874d05a2) (w 0xee439684e70faa 0x201c16586b10cb6 0x19e423880190b8e 0x158441141bd8d76)))) (q (q (q (w 0x6f63b681bd0b4a 0x620e5c1cb0031 0x109c00c42cb8866 0xefe22080188773) (w 0x621e0c4350031 0x72400c4427893a 0x7160e280188393 0x62219c4970031)) (q (w 0x126c00c44358932 0xf761ee80188883 0x6221fc43f0031 0x10a400c4425884a) (w 0x107e20f80188853 0x620e8c1d10031 0x123400c44718916 0x6fe0df80188917))) (q (q (w 0x620dcc1b90031 0x73c00c41d383a6 0x12362648018839f 0x6224bc4c10031) (w 0x131400c44998986 0x6626380188937 0x12921f0c4b107c1 0x12c40eb449d8962)) (q (w 0x111e258844683af 0x1112226c4b10899 0x123c60544458962 0xf6e03683da894b) (w 0x3ca003c28f000d 0xa464540f3885a 0x13062b888b68963 0x2072237c57108dd))))))))) (q (q (q (q (q (q (q (q (w 0x93407e44c38a32 0x12640498496898b 0x125e1738be28127 0xf0c1de85190a79) (w 0x20620dec1bd104e 0x19740de43bd885a 0x620dec5a51046 0x26da1e1c3dd03a6)) (q (w 0x6fc03a44c78852 0x139e07e85908993 0x13fe38f80250f01 0xca419782f50bf9) (w 0x164602b853085eb 0x1c6a2d2c3dd0705 0x2ee441a45c7900a 0x184e0de86128c33))) (q (q (w 0x18aa314c1bd1315 0x6f4363462b837a 0x19760de86ae8c7b 0x19122d0c1bd0b41) (w 0x6f42dd4645837a 0x19e0de80668b77 0xeea2dec1bd0b79 0x6f450943bb837a)) (q (w 0x190e0de86428ccf 0xe322cfc1bd0b3d 0x6f4242438d837a 0x1abe0de88d8890b) (w 0xb920d9c1bd0365 0x6f406e42e5837a 0x5f60de817c81bb 0x12aa360c1bd1311)))) (q (q (q (w 0x6f456244ab837a 0x1bc60de87e68d8f 0x2c3a37ac1bd16bd 0x6f44ea46f9837a) (w 0x1a960de86a48e07 0x4da384c1bd14cd 0x6f448a4137837a 0x1cb60de8b3c8e2b)) (q (w 0x2e1a39ac1bd16ed 0x6f412a474d837a 0x1d560de878484ab 0x6ba0f9c1bd03e5) (w 0x6f42fb41af837a 0xce60de83388bef 0x2ad23b6c1bd16a9 0x6f46324775837a))) (q (q (w 0x1e260de8cf28f0b 0x11ba3c8c1bd10dd 0x6f422b446f837a 0x169e0de85a688af) (w 0x26ca3d1c1bd1109 0x6f44da47ab837a 0x17ae0de85ea8f7b 0x280a20cc1bd0831)) (q (w 0x6f445d47c5837a 0x1a660de86988fa3 0xfc23eac1bd10fd 0x6f434843f1837a) (w 0x1f760de88908d23 0x9fa374c1bd0dd1 0x6f4261427f837a 0x13ee0de84fa8987))))) (q (q (q (q (w 0x5ca3f3c1bd10b5 0x6f40174173837a 0xb8c03d81b2805f 0x17044e888bd117e) (w 0x9c42ff8883159a 0x18bc01d407b84ce 0xd2431886448367 0xd260628662837b)) (q (w 0x2aa2e0c1cf1225 0x50c638462f828e 0x18c60ed816902de 0x23401083af0449) (w 0x1fde10686b700ea 0x9a4458809f04e1 0xd92402c87b09a6 0x15aa403c43d0772))) (q (q (w 0x134100480d877e 0x206e59681fc902f 0xcaa40ec5711135 0x18742c7481f8396) (w 0x1f763ee85629047 0x209e0df81d300e9 0x163a16ec2dd15f5 0x4d43c8482b8c3e)) (q (w 0x74c00341338266 0x10f42b54831953a 0x1dc3c4483b89fa 0x11c421a86b4908f) (w 0x216e0e480749097 0x24bc1d1893b08ad 0x1584359888d10d6 0x1f0438082670fde)))) (q (q (q (w 0xac411985bc8747 0x27c2cd8597056a 0x8ce1338ad10b86 0x1be41cc82510a89) (w 0x115e2e4879114e2 0x217e3d382d90d7d 0x283404d87310102 0x113c119857308ae)) (q (w 0x144429084d90d6a 0x9fc3a882d30b12 0x220c05787010fde 0x1acc48688750432) (w 0x99c43186b90c92 0x1ac441c83a3106e 0x23043b8878d0996 0x8ce3e085610d7a))) (q (q (w 0x69c3d380810e61 0x1d444988bdf05a6 0x218c0578b6904a6 0x217a22bc7c104ce) (w 0x1cc42e480810136 0x2bc3e087010fde 0x94454f40818ea2 0xb4c16e80810df2)) (q (w 0x9fc1198751094a 0x1fbc3c6877108ae 0x230443a88830e02 0x20dc13388630d7a) (w 0x158435888390746 0xb6401740818f82 0x15941ad8b268467 0x115e43d87748747)))))) (q (q (q (q (q (w 0xc5418b8a0d0452 0x86443a88c1055e 0x129613386b10d7a 0xc5418b825108ad) (w 0x283443a87010fde 0x168222bc6bd1182 0x1dd643d877519f2 0x115e2b088d708ad)) (q (w 0x217e38087ef005d 0x1e9c0f682951549 0x21d418a824f10be 0x1e9a42fc5610d7a) (w 0x217c16b82d90e22 0x20e43b884570e62 0x1ba040c7c10102 0xee420a406f83ba))) (q (q (w 0x324061866288af 0x320c07d807490bf 0x2b9207dc0f10186 0x214a437c873121a) (w 0xb64440487f8abe 0x137c29b89b89103 0x1aec443890d0c82 0x132c1a286b10d66)) (q (w 0x44607453786b6 0x1fa624087e8910b 0x2d41cf872d0275 0x218c26c858311fa) (w 0x15b42b7890d111a 0x21a4359854b0a8e 0x224e28c88918ac2 0x10fc246489b8e2e)))) (q (q (q (w 0x8fc33148a5838a 0x22b60ed822500b6 0x76c0a184f90cc5 0x110227cc147156e) (w 0x1aac55b48b393ce 0x59442f873b1166 0x14c445682bd042a 0x21540ed82c31002)) (q (w 0xbb44fc883918ee 0x279c39d421589f2 0x31dc42a81db10be 0x2adc24589f91072) (w 0x592400c2150766 0x2adc40086ab0b22 0x13e417682150766 0x57c12242158586))) (q (q (w 0x91610a8b8f05da 0x8341d4809700e9 0x198c5f9801b044a 0x1740b58143027e) (w 0x15c162401b83b6 0x6c55b81470a0a 0x854177824502ba 0xd1c3c8401b8586)) (q (w 0xf8c1ad8b6082bb 0x9161288b22842b 0x20e41e0843316d9 0x1e5a162c33f068a) (w 0x2054027820704ba 0x155c41c880d0022 0x132c141855510aa 0x185a176c7e3053e))))) (q (q (q (q (w 0x1b7419342ef83ee 0xa3c0038831037e 0x141604184b889f3 0x164602784390259) (w 0x1b82282c5050975 0x183c66f461784b6 0x12ea307c7230e36 0x2a5a0d7c505035e)) (q (w 0xf0424c46ab887e 0x20c621283109003 0x774456c0d51411 0x79e0f3869e9167) (w 0xc0c18281c109d1 0xb1c061823f0c3a 0x73c1ee80188607 0x622274c82b0033))) (q (q (w 0x163c30f861d049a 0x10a404984990b16 0x73c30080748313 0x10520fdc1fb0d3f) (w 0x20143814415883e 0x1acc28b88c1111a 0x158443486b10d7a 0x7f408c81d48e07)) (q (w 0xda422541d5852a 0xbdc0f8806d116b 0x7b414a89990e22 0xa5408c832c83e3) (w 0x1b5245bc049153a 0x1d0a0fcc8b703f2 0x33435446d580f2 0x31e441a48b7906e)))) (q (q (q (w 0x22f61e4875c9177 0x20dc28c847d0b05 0x6ec4e248bf8ea2 0x318c42948c386b6) (w 0x46630b811891a7 0x21cc42f88bd1071 0x176245ec55f0d66 0x4640038263063e)) (q (w 0x22f4066834891b3 0x2a7414088d3092a 0x23640ea832d03ca 0xd2608c8c63052a) (w 0x215423b87070eb9 0x20541e98011042a 0xd242ab89391072 0x1d210acc6303e2))) (q (q (w 0xd2607a8281131a 0x75436e831f0dcd 0x1e08c8007052a 0x75600381e90691) (w 0xc7e027843f0255 0x121c0c0852d140d 0x2f4426784e508be 0x1acc32d888710e6)) (q (w 0xf8c2af88c30d62 0x217c3e6875d06b6 0x2bc0f281dd102a 0xa1c54e807705d6) (w 0x7c463180070246 0x75410a831f03f2 0xefc42982950232 0x318c0ea812b042a))))))) (q (q (q (q (q (q (w 0x20e40fc82950232 0x75409582150782 0x7e414a811918c6 0x21543288796800f) (w 0x106c2148839042e 0x2bc0958c631086 0x75414a81f90246 0x7c60f880070232)) (q (w 0x85606280cd0cf5 0x85e46f889d1021 0x4ac0f88c6318cd 0xa540ea811903f2) (w 0x1e63180071086 0xf22069c55701a5 0x10c10341198c9e 0x1e1c49a820883ab))) (q (q (w 0x157414a802d040e 0x48a0f8c815111e 0x1b520fcc2d71302 0xbae05780c3112a) (w 0x3c414a81f9050d 0x21d446082eb03f3 0xa5441085610d7a 0xfec41c42878092)) (q (w 0x48c175c0af018a 0x3c414a828707b6 0x1d2143c1f10092 0xc321a4c94312a2) (w 0xa2c258818d044e 0x2b44218b7b03ba 0x9cc05f88390836 0x3c404c8007052a)))) (q (q (q (w 0x7a407d40ad9006 0x17221edc2951332 0xf6c421845f8a6e 0x1f3444a80ad0eba) (w 0x221c46082eb0692 0x200c2b086b10d7a 0x3c41438c3b0e2e 0x7c414a81050132)) (q (w 0x2254649845e815b 0x1ac432d88030e2e 0xd6c2b086bd1182 0xdbc1e586d0850f) (w 0xcfc37680750412 0x16c0108c9b155e 0xb1c331885f0086 0x1e5c14387cd0e92))) (q (q (w 0x1aec3208295020a 0xa1e1ad875d0ac2 0x273c175c2390961 0x320c64643498746) (w 0x198c42f8043134e 0xa1c42180f910ca 0x1af443a82950eba 0x170447942878ac2)) (q (w 0x219408686630852 0xa5420d80f91072 0xa54642828a8747 0x35425881ba8517) (w 0xc5c16b822d0516 0x200c13981911262 0x1af443a86b1110e 0xa2e63a835b0ac2))))) (q (q (q (q (w 0xbae0dd82eb1651 0x2bc431854f0691 0xa2c17580d50246 0x200c14a82730086) (w 0xd6c2b086b1110e 0xa54432428b98ea 0xd2406a82ea8693 0xd6c63a828b0cc6)) (q (w 0x1ac414383a31086 0xa1e13988030ac2 0xcdc20783eb05d5 0xd6c2b286b10cb6) (w 0x30ac46384e08517 0x1c32175c9e503ba 0x2541034349852a 0x2560278031070a))) (q (q (w 0x7b4102825f0f1d 0x30ec0278295012a 0xd941a840959086 0x20bc008880c86a3) (w 0x20fc2aa85571082 0xe74551867b015a 0x1ac02483510f1e 0xa5404a880b1876)) (q (w 0x25642180070fb6 0x21040958011039d 0x20ba1a8c5550ad2 0x3c41a8883f0aae) (w 0x20fc40582950cf6 0x146448743858092 0x163442083cb0a4e 0x73c14085550da2)))) (q (q (q (w 0x20bc3a989cd06a2 0x154010821518da 0xe7412f83850c96 0x210c00387db052a) (w 0xf1c4f5880b0506 0x1e3c024806b107e 0xd464218c3b012a 0x10fc1c183dd1875)) (q (w 0xb402783c71086 0xe0e1a880950aba 0x31b4417810d0ea5 0x15401f4215842a) (w 0xe7410a81f90cf6 0x21d41c18c3b00d6 0x210c14a85610d7a 0xb402780070fb6))) (q (q (w 0x25604a83510aba 0x2b84325839d0cf5 0xa545e0888f1876 0x2540f681f99086) (w 0x68449840958f1e 0x20fc13f825304fe 0x1f6c3f987050aaa 0x15c449341a1800e)) (q (w 0x210210ac4cb0a32 0xcfc3e182150342 0x18220d0c1ed012a 0x19f41a8c8871856) (w 0xb24420851909b2 0x25419f81a1032e 0x210c0f684cb03ba 0x10ec1a941a18f1e)))))) (q (q (q (q (q (w 0xdf404b802d074a 0xd24096825f1546 0x7b40d087530dda 0x7400f82951936) (w 0x1e3c421888f012a 0x82430f86e6803b 0xcec00e81fd0c96 0x2544218295111e)) (q (w 0x164427401d8f1e 0x17841ab401f875e 0x97c00f800906aa 0x20845e08c3b0092) (w 0x210c14a878f003a 0x24e42064009812a 0x7940fc878e803b 0x8c4db40098012))) (q (q (w 0x2202cc1ed003f 0x73c09540959352 0xc7c00f41a18092 0x26640f681a11226) (w 0x2407c82950852 0x13c02c8998803f 0x2407c82950256 0x143c1bc820680b3)) (q (w 0x3e432f811d012a 0xa544cc81ed00b2 0x2e9c00440598012 0x8c0f6899881f3) (w 0x2402c842d01f2 0x152c1594009852a 0x3e61148059855a 0x15404b83dd0059)))) (q (q (q (w 0xa04273411d9546 0x1b430588150c96 0x3c414a806b073a 0xf7427e838883f3) (w 0xab63b4863e8453 0x163428c85270d11 0x25c2aa83cb106e 0x192c02a88390502)) (q (w 0xab463580d3019a 0x1ac1ce825f0996 0x7e41ad80af01e2 0x4b420280310452) (w 0x34e00482950342 0x7c208ec25f0239 0xcec35185a50516 0x9cc01880d3023a))) (q (q (w 0x1ac1ce8009080a 0xa540d080f101aa 0x27bc4f287b881a7 0xe3c1c982830fe2) (w 0x7b43258205116a 0x1b4004840501a6 0x3c4035839d04be 0xa5409680af0342)) (q (w 0x25c19f8c5a81a7 0x45c3518055007e 0x1ac1ce825f01e2 0x2bc31f4117852a) (w 0x3c45e0812303ba 0xe74004811d0d46 0xf0441a829500d6 0x7e61df843f1022))))) (q (q (q (q (w 0x7e4114c1ed0e5d 0xa5411441f9852a 0xa2e14a872e8453 0x153c06a8a550245) (w 0xace0ee84e30376 0x1af444388c10516 0x7c42b2835b0d62 0x34c21f81f90452)) (q (w 0xaca069c009052a 0x240f8835b052a 0x1af446086b1110e 0x20e20fcc43f0aca) (w 0x187c52e42299876 0x2b41148287148e 0xd6c358865b03f2 0x2414a81f10aca))) (q (q (w 0x2b621f83c101a6 0x3d418a82d708d9 0x326c0fe8075049e 0x7b42b286bd10ea) (w 0x2b60698295015a 0x2bb40f8cc9b00e9 0x2b60698295015a 0x3d614a80f503e1)) (q (w 0x4ac1df882b10a5 0xa5406980ad01ea 0x180414a81f0815b 0xc5a056c0ad039e) (w 0x38c4b940d38306 0xd6466540f58952 0x2dbc0e785a50256 0x11c424d41f180ea)))) (q (q (q (w 0x7943978c3a83f3 0x22ec48583c88453 0xf2c1bd81a5007e 0x1545518917023a) (w 0x10c00387df04be 0x30ec00484ef052a 0x6ec31c411d90a6 0x31e409180d5022e)) (q (w 0xd6c14a80431872 0x4643ac41178012 0x4b406a8c430376 0x45c41a84450256) (w 0x214c61d8043015a 0x101414a80070fbe 0x7b4408800906b6 0xa5461d872f03ba))) (q (q (w 0x45e351804310a6 0x4b401f837d1545 0x1d64621805b0692 0x10c64d8117023a) (w 0x8a208bc2950d46 0x4664298295111e 0x144103837f122d 0x11dc32c85e902b6)) (q (w 0x2b422283c9034a 0x1d6405780c51176 0x97c62281230256 0x45c0788c3b0092) (w 0x214c0048405052a 0x2b608c80070fbe 0x15cc64e852d0d5d 0x19dc25484a709c2)))))))) (q (q (q (q (q (q (w 0x16ac4ae88871162 0x99c1e480bf0c9e 0x1fec26580c587c6 0x1dc0ee81910e1e) (w 0x243e48bc103da 0xa5402488ed106a 0xaa43768759039e 0x217461d80ad01e2)) (q (w 0x1ddc00387df10a6 0x4a40578c46822f 0x20d422283e308ee 0x1bb43ac80490322) (w 0x73c40880f10552 0xa5442980ad1876 0x285208ec009080a 0x15643458851111a))) (q (q (w 0x45c408811d16f6 0x7b437681cf0eb2 0xaa461d87c903ba 0x24078885d1782) (w 0x1ddc0568853052a 0x75401681ec822f 0x47614a804303fa 0x214c08e825f1875)) (q (w 0x193c1a887c8823b 0x1c3c3fd83c9018a 0x1cbc0ee84cb10a6 0x1f7c4298c3b00ee) (w 0x1bb43ac8191000e 0x2b414a80431936 0x464351811d09de 0x1d2062c8350012)))) (q (q (q (w 0xd3c0c3802100aa 0x1a7c062843918f2 0x1a8c0218c9b023a 0xa5408c80ad022e) (w 0x2d4461c40ad8eee 0x1262062c439069e 0x2b43c9411788ca 0x4660fa8852815b)) (q (w 0x181444b88790f8d 0x4643ef411d8c0e 0x2b6056873712ce 0x1fc208cc1d30659) (w 0xcb20adc471086a 0xfb208cc1190992 0x1f12051c0a301be 0x221c46086c9099e))) (q (q (w 0x19f43438681079e 0x132c28c8cfb123e 0x1e0c36f81cf86b6 0x1e1c2ab878d0202) (w 0x8a62aa87951272 0x8a43c7801108ad 0x1e1c01185550f2a 0x8a62ab878d1272)) (q (w 0x15ac3ca8011077d 0x1e3411482830aaa 0xa8449c85570f0e 0x2f6c66c87d48453) (w 0x23046278afd050f 0xa2e2c186cf10ea 0x1e4a114c2290f25 0x8a43af42a98aae))))) (q (q (q (q (w 0x128c5fa42298e3e 0x13fc2c942b38e7e 0xd463c98229020a 0xd443c9829d0ebd) (w 0x8a448d836686a3 0xf8c21e8787100e 0xee43c782cb0f1a 0x10645f043558f26)) (q (w 0x1d7c1aa877d06af 0x1e1c11486df0a32 0xb2c3c683e3087a 0xd563c983b90f1e) (w 0x2f44c184570f1d 0x305411485570f1a 0xd542b5875f0506 0x1d7a1bcc79306a2))) (q (q (w 0x15ac1bc878709fa 0xd463c9835106aa 0x1e4c1a885550f29 0xd562fa865886a3) (w 0x2ee23b80bb1359 0x1e321bcc5550f25 0x1e541a882a913ce 0x158c114c22906f2)) (q (w 0x6621f80188553 0x79a1a8c9e50f2d 0x1b7c27d41e78406 0x166c07c43798f06) (w 0xc5c18a81a70df2 0x2c466984a50aea 0x1ac410c826710c6 0x1af443a8a711182)))) (q (q (q (w 0xb6c3b640f98ac6 0x15c44c38228834f 0xdf62ac87950efe 0x15cc333834719e9) (w 0x132c2d188b10aea 0x21cc48684ef19b2 0x1ac435e86b31182 0xf8c3c186df0aca)) (q (w 0x8a427f800904ce 0x32040bc81b086ff 0x4b406a8931088a 0x1dc0e08c83049e) (w 0x7b461d888f03fa 0x21ec29b873f0bda 0x2be42b280af017e 0xdfc3c38101119e))) (q (q (w 0xa54004840507c6 0x1e3427f80250f2e 0x1e0c36f877f06fa 0x1d7c3c082290aba) (w 0x5e60f683508203 0x8a414a82eb0201 0x5e43cb875f0996 0x4063af82950202)) (q (w 0x1c7c3c083790451 0x1e320bcc36b0202 0x15643ca41b18ab2 0x13fc3c6817905d7) (w 0x13fc0d841798202 0x18240f643518202 0x1cb426c437983ba 0x272c28c85470ade)))))) (q (q (q (q (q (w 0x1e541bec515141a 0x2304486888d06a2 0x1e1c2b286bd0d66 0x1b7c080871f02f2) (w 0x952080c8b90452 0x4043cb4179810a 0x7c444f812c8203 0xf8c21f806d0096)) (q (w 0x7c61368ca28097 0x8a408089970ef9 0x14fc0bc853c86a3 0x9b6136895682f3) (w 0x15b41bfc56f0c89 0x147428a87908707 0x2dc3c186df195e 0x158c3598351111a))) (q (q (w 0x14543e243518452 0x58411443858a3a 0x261a1c4c1010efa 0x100c19f8cfb0a8e) (w 0x1594359890d0712 0x108c11485590f2a 0x2b3c265852e8747 0x39439643a589b2)) (q (w 0x1f441e0840f1452 0x33ec267833f0806 0x10421e3c4cb06b6 0xe42d785bb01ce) (w 0x14f4117837315be 0x8bc34843db87a6 0x1e0c359888d148a 0x1ae432483d30a7a)))) (q (q (q (w 0xf1c28c82290abe 0x196c44386b3121a 0x1e541c4855f0d62 0x8a41d1878f0ab2) (w 0xfae36f81010efa 0x1c428181eb03f5 0x4043be855d0066 0x1232019c3c10452)) (q (w 0xf2c3cb828d0d3e 0x153c01985270a7a 0xf04201833f19f6 0x1b7c28c83c707d6) (w 0xdac1d183650f1e 0x221c32d88830712 0x1924359890d0d62 0x15643ca855f0d72))) (q (q (w 0xce11481010efa 0xdf20f5ccc7082d 0x243435e88c10dbe 0x1c7c2b286b3111a) (w 0x15643ca82290066 0x14f4117825483f7 0xe262b8870286fb 0x48c06a89c70d7d)) (q (w 0x1e1c2eb80328747 0xd2c02f43c78872 0x100c0b38787069e 0x1fac2eb80cb0066) (w 0xf1c093812d0202 0x2f8a02fc1c30196 0xcc201878706ee 0x70c06583c7025a))))) (q (q (w 0x1d7a019c5d700be 0x8ca019c0330536 0x4043be87830dbe 0xd443c6405f8452) (w 0x313c170876c82cf 0x230443a878516d2 0xdde4d589bc8697 0xf1e39f84270b11)) (w 0x9e21f5c1ad1a39 0x104656a83ed85c2 0x21640ef82df1785 0x20dc8871106))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,222655533957126),(3,106115154387097),(4,100616656592982),(6,14631403653),(7,729663412841750553),(8,68725986992201),(9,981888085410554019),(10,14631403667),(11,14631403683),(12,110511187435616),(13,1144020420774961309),(14,1121496923871846502),(15,824251650809790550),(17,13423403111),(18,5704785945),(22,136355079848039),(23,4464409339151407046662),(24,14362927207),(25,959372835046006937),(28,145137145610249),(29,145140366835721),(31,7231884866604762235013),(37,465562774214884617573800294764204444541013),(44,1414164371814563866),(47,11543257147),(51,1823983139865886726),(52,127556637737062),(55,130857453797415),(56,130855172620390),(58,11678236816),(60,12482723869),(61,1764780104669363918878282581442566),(63,819750800901554279),(64,954865383704789057),(67,107606942294672655704989716),(71,8560118007651766681758),(73,120960775757920),(74,855784545856987222),(80,187475122151492),(81,119989208389033215431745559),(82,562193327265861663952377045139369488449555),(85,8117414171977022914708),(86,16644497528),(89,1148556451498172441),(93,3579051196402100281352),(98,527423212563747031865845940357),(104,954848343355465860),(105,1441204111923216415),(108,6936836652629852366313406721105926),(110,3210030731691313782800),(116,10256632915856673923090),(117,10256777031044749778962),(118,10256777044239291965458),(119,64382199801014222205427859),(121,968384431072108646),(122,12618009843415648559123),(123,534855083523274103454310801556),(124,36572441306328326794846214),(125,55617339994323174164734099),(126,16040444007),(127,100065961246871),(128,1499308),(129,4381530368342878032642343640907921),(131,5111694639100732618938731161780357),(132,16711630906),(133,64382716264812289597800581),(134,66526963736605),(139,118757994004573),(140,7121298997547969658976),(141,7859218280298627268741),(142,1391671664190193684),(144,114912388055181),(146,1531292598890307604),(153,32039338422156889927409670),(155,28682973269609710580374689862505882422717125361670),(157,3099395317541934088198),(158,1441187619047596071),(164,1860053723494629426),(165,869297544769151129),(166,824254399589310608),(170,980554900165229981190756499462),(173,1139547059998621792),(174,32039855016564846755987462),(176,10000212023),(177,1144051201060020249),(179,14228488317),(182,4464503913093844582425),(185,170159129985684600992166132798790010339334),(187,1261042532360593416),(188,111225234174666047389679622),(189,100067035111527),(190,47189460020233977692045471894854565894),(194,1139516821147672745),(195,7969822189595405746312),(196,9408830387720278974560),(197,8560194579841554915473),(199,66526158331929),(203,1148521271623344231),(208,65288783422201560281784416),(211,6247145585657269284991924208533510),(215,58487999441028387660691685199998812166),(216,16979951700),(217,3099395317541934071817),(220,88521357631584),(221,15237474523479162535958),(222,32039855012065095822385218),(223,106113677910112),(226,88521223381088),(228,88521223315552),(229,106113677893728),(231,309516142871316460356556570630),(232,106113677860960),(233,106113677795424),(234,8560118009301034016901),(235,7084274890716094791777),(236,57430913249740898260287591),(237,102815948365981),(240,17047396472),(241,161635054764071),(243,968384432145981542),(245,8117553799512282546328),(246,100616656707686),(247,1657456061760413769),(248,15237560097920403300371),(249,7261357683377209701001245930045446),(250,140195786137625),(251,136904835670118),(252,1139531116207931488),(253,120960574652489),(257,128106594902118),(260,97318390276254),(264,544988885588361241),(266,68726389506107),(267,977365239832690760),(268,3383611),(270,7121289990349184696464),(272,8154384221869138354346),(273,1261042532360593428),(276,1409144),(281,4464409339151205720070),(283,614076597166954547014389727384),(286,1441187618846138397),(287,855787295844049043),(288,131403519107230),(289,255045269985471697525168979990),(290,31133455808772301266624559),(298,2361403943107344596998),(299,139654955802649),(310,1396146123604926483),(314,11437733509854981972018),(318,170428463505415),(319,299612621782180087369815949318),(321,136904835407974),(323,6491133673552321699333059004055558),(324,131407277514854),(325,2535568624824790154539361238441990),(326,140203772993638),(340,3080364),(342,3732399173047869668887786437550100),(345,139103053381660),(346,1414197357163397146),(352,1144034165811069060),(354,9371653138705031962693),(357,136903762026592),(366,1441205211435065375),(370,14610105065593773359110),(371,118210990497894),(372,62642404842752793205316512804772192272),(373,14295597180),(374,9372067478670668488768),(375,1121506821087109222),(378,7121289990349184671904),(382,842274297670394025),(383,131404995551334),(385,9408681745840482754707),(392,972895730502123622),(393,1441292072853569568),(399,60755311598650549368701024),(408,1261061223924047894),(411,188022327369750),(412,445905846233350150),(413,108312768168068),(414,109412279795844),(420,55314776475501594624000133),(421,15975177641145697280006),(422,61964864607559836041838725),(424,11543748693),(425,116561924391109),(426,187472437239833),(427,26297272892446020483620870),(430,179226167279687),(431,179227241021511),(432,179227241136199),(433,1148545460073734246),(434,14362935495),(435,1121505171148709990),(436,17047609518),(438,136901479964774),(440,68629103360654517169626297231441330182),(443,11364333864027207409719),(444,1612389283255345262),(446,911156512862936786423200743430),(447,14610384323958465462338),(449,1783494180170465346),(450,14020912673429670871046),(452,4612231007313043349510),(453,9187415407943923081369),(454,1824016129241743426),(455,112710814679172),(456,15906594988),(457,120407396073604),(458,8781618563517892575334),(462,55617339989819574940057736),(464,842268249416818790),(465,455610297135174820404750958647),(466,13504620004452879335470),(467,139102248345788),(469,118210990096486),(470,237708969987889299084955287558),(472,13423386765),(474,1603340847549227085),(476,136903762042976),(477,1805968741356404742),(478,118210990121062),(479,136903761535072),(480,119311307055200),(481,972888033383817312),(482,114912656949392),(483,9335115454174729076764),(484,1531277205459083293),(486,12987070831176427577376),(493,4103802677308121069465999679572449440995409926),(494,114912455172192),(495,140203705983159),(496,114912656490593),(501,1585320401322909713),(502,11437274089915626545174),(504,933444573054536177513837060102),(509,66526158331924),(510,479135186863247045510128742782848100204550),(517,309521583738535055179316207641),(518,1121506270660337766),(520,871603482987010564493213581343),(521,136904834859080),(522,118211795796064),(524,12581071318170430808070),(525,1860043275315372079),(527,119311441764448),(528,1396168115448373279),(530,119311441666144),(531,139103053258848),(532,119311441272928),(535,9187528005630316191846),(536,3173137247942276734994),(537,121510330343520),(538,139103053652064),(543,119310501748832),(544,121509793472608),(547,9150562459341049495649),(549,1071974370401108070),(550,9150562458240732561505),(555,136903627685984),(558,1148535564469084262),(560,7933005282983690838118),(567,841836404725169441186930458644),(568,139103053766752),(573,1585320400316006429),(577,8560081976655321563238),(578,262472305979671137239836409884),(581,121510732996704),(583,139103053717600),(587,118211795820646),(588,120960775880800),(589,120960239009888),(590,9298154428528259072097),(591,7859159754945089142931),(597,56826646970647679652772969207375724550),(598,562997787881971732),(599,1576312102422495262),(600,297267265307729938),(608,4612172441275964211226),(609,563016478707171357),(610,16040583271),(611,968382783817982048),(615,196819762864198),(616,563016480384589849),(621,16040419431),(628,9408812365624584118368),(629,855785096552456294),(630,4464575988282216300617),(631,905324141758062694),(632,1148522371202113639),(633,819744746271850524),(634,8389599283),(635,8389599252),(636,869298094457823328),(637,37783396299318460837732358),(639,105564660236373),(640,128106527785063),(642,1585320401457348625),(643,563016481123344469),(644,15237560105068705497138),(646,4095474447230580178950),(650,25502392427),(654,208915598581837),(658,1148554254622851137),(663,1648378493627318318),(664,106115691405456),(665,563017031751573533),(666,842273747243344016),(667,1697913690206675017),(668,532372554574119449971230351520),(672,1657385143259897873),(681,6936836652629852366313405983080464),(685,202324166164588),(701,208915598762076),(707,1441205211434975261),(712,64382716314351885700243604),(714,213859440934918),(715,216058464190470),(716,9408708775686396182672),(718,220456510701574),(719,1806001730732261442),(720,1783450743219552262),(721,224854557212678),(723,7708107968794513469805570184945670),(724,11400650838089163898900),(725,3449173),(726,3547417),(729,3252489),(730,3006729),(731,10000212018),(734,1765436344710070278),(735,129660319644891343849947155),(737,1878068121400131634),(738,1896082519909613618),(739,11363896994515541966876),(740,25389877308238927444983814),(741,846779545088639120),(742,3252501),(744,3252503),(746,391859898503299079),(748,855784545856987280),(749,382833458264875016),(750,68727597793339),(751,3219739),(752,64382716314359581811826824),(754,14648101939497853493254),(755,3514653),(756,3547421),(757,237704134395291305010513772550),(760,3252519),(763,68623869939409741106762861032690024454),(765,161631833538599),(766,106114751766686),(768,88521357598816),(769,37782916796572980434419744),(773,900808995714924616),(775,7858997604461138116632),(776,3547447),(777,324284463951511561),(778,3416379),(779,869292046204280985),(780,1117009266021957653),(781,140200686117008),(782,140200551866512),(783,140200551833744),(787,70125667436400930001584260),(788,19042721724462630468452358),(789,2435217940999611539472),(790,8006715690937836839061),(791,8117553784117240504468),(792,4462655056206437877886798097711188),(794,3252551),(798,14611532742963090702365),(800,3514697),(801,1769972933713297474),(803,436899745752399889),(804,3481969),(805,6789181034780523896965),(806,3514711),(808,9334921797192467718304),(809,106114550341789),(811,4612172457770383720468),(813,3383639),(814,37782953730596273345675270),(816,92369849565316),(817,139648849559684),(824,869298094457823389),(828,3514721),(829,963859390498111574),(831,12544330965056739680276),(832,3449189),(833,17114341520),(834,3984960638517342969878),(836,4058770141607283523654),(838,954852191243370580),(840,940872212884415595289923567662),(842,864780198695960640),(844,53175367506837555215464778251519557638),(847,95668317397088),(848,819744202422255670),(849,1116981777828708472),(850,2535568624824347347112648862203910),(851,729666712316706840),(852,1134996176338190460),(853,60755311598650549368684640),(854,65893984305373307922112576),(855,262470491963644309505084358662),(858,119860996178004),(859,65894279507321682803384404),(863,170428463505430),(864,19345137664821423367127046),(866,4612172460518827106333),(867,477429394827739142),(872,62870636635070970534658181),(876,1148521271623344298),(878,106114751733918),(880,106114550341785),(882,66497819985342022083092628),(884,102762347527940775149600774),(886,95668317429913),(888,63140865341164277717481730080164151302),(889,1441187618577834016),(890,53171270007002193249724695823788670982),(892,93089723287726253324500998),(893,34088551628820),(894,9334921798840795529369),(895,202326179184688),(899,1139516820879122589),(900,7707625161601091249870353375412230),(901,37782916652445147303510038),(904,855784545856987238),(906,15053020599040051159106),(908,9334921798841265365145),(916,58337681405925716353327257),(922,14611532742964030480450),(932,6899906537418279641241),(934,980545228758551464768329465862),(935,119860458913820),(938,12544276909215552053254),(939,136899667329052),(950,93089723287726253592936454),(951,14631403688),(954,299601439181369579566423752710),(962,15975177641146167042054),(964,767553956632040318285188898832),(965,14631403692),(968,3911115109378759475206),(975,1148524020670668953),(977,7708107968794144530410048858595334),(978,119860459126838),(981,113945870617079079174897689),(982,16711483516),(988,837758600931737658),(990,217710617903170),(991,13135613054937746481172),(994,940927521757162782092020957190),(995,13135613063733839429652),(996,12483231802),(1002,2435177399806402363398),(1003,119860459208768),(1006,37783396272296312646639622),(1011,37783396407404851491995654),(1012,1878069769794723860),(1014,109959485259848),(1016,136354073247864),(1018,15237573608719084118071),(1019,19915323943548010705657874748689176104932861845588),(1020,12544930000989502316573),(1022,544986138285875229),(1024,990909026748538976),(1026,124836238977180750427209734),(1030,1121523862913359968),(1031,10330613578273650876441),(1035,8560194570494699421841),(1036,118761685852262),(1037,812144282852926846823484170310),(1038,563009333223710740),(1039,7121298999746992775264),(1041,17114292368),(1042,1121506819946389657),(1043,106114550341728),(1044,138553096503420),(1046,9408960992109137420441),(1048,968384430870413408),(1049,1139541012483932224),(1053,1121506820483260512),(1054,169328481902617),(1058,7859218291844036264069),(1059,767566651718223351593166061593),(1060,3431472739665724981254),(1061,1139532215987470420),(1062,391847256132919321),(1067,103374594995273491332653087),(1068,1612345298024587311),(1069,783714856452989024),(1070,9408681751338846199955),(1071,1144003376331301013),(1072,3416373),(1073,8120582164),(1075,12819226787),(1076,68727665008748),(1077,208915598770235),(1078,3449141),(1079,1878060424416108612),(1080,116558433329173),(1081,3416405),(1082,3547457),(1083,20669980692),(1084,3481957),(1085,218257487446022),(1086,17114292399),(1087,25235013880),(1088,544971292999606304),(1089,3383607),(1090,9372067513853161513045),(1091,3383655),(1092,3984960638517342969894),(1093,3088695),(1094,3416445),(1095,1148518521636069513),(1096,563016481122787334),(1097,68727597146118),(1098,20670013460),(1099,3514709),(1100,3121461),(1101,139646366326813),(1104,544971293200875552),(1105,2531449),(1106,8117504251666151710816),(1107,186923151433747),(1108,767606847874486693312988381202),(1109,169328750338073),(1110,170434436194342),(1111,139102986403949),(1112,1860053722890649650),(1113,170435510722615),(1115,76168304069934186304077908),(1116,17114341559),(1119,14020660519684058914900),(1120,3547445),(1122,120960977461407),(1124,128106528039079),(1125,12986944728738130567197),(1126,563017031013466192),(1127,544982289659494420),(1128,76171514163677233965932569),(1130,4612172457769041264672),(1131,2089023),(1133,2287643980713353723924),(1137,833258850064728128),(1138,977391630326628436),(1139,544986138285875268),(1140,7121271969902421655688),(1143,871615572245220233130392420382),(1146,4464548961735374250004),(1148,14020088513050138288157),(1149,8560194574893215719577),(1150,1711436585125978141),(1152,1531271707766587412),(1153,85838345315523856779345932),(1154,544988887400448032),(1155,1657464863356452912),(1156,17114341563),(1158,3416421),(1159,4058770141606411108425),(1164,31133308234820811571667012),(1166,170428463505446),(1167,3984938116670110089284),(1169,153933305774087),(1170,76472638606797828695203973),(1174,68725584339012),(1175,208915598639163),(1176,66524815949856),(1180,136902687924377),(1182,869297544769232919),(1184,117108458356764),(1186,1148521271623278762),(1187,1148520721666203798),(1189,869298094726308013),(1190,7121298999747529793705),(1191,1657464855974109232),(1194,15237560097920940466226),(1196,1531277205727518740),(1198,29319919496391667547873300),(1199,846779546565206189),(1200,7859155249146438557843),(1202,846779546565075101),(1205,855787295844180131),(1207,229253879201817),(1208,12102253102791964262424),(1209,1540282755446382614),(1210,169882936098924),(1211,169330495414297),(1212,1657384043010334737),(1213,16979918968),(1217,463918596079820820),(1218,106115154280476),(1219,8389607545),(1223,869298094726373530),(1225,170436516528135),(1227,8120623124),(1229,4464548945240216772628),(1230,12483649703),(1232,855785096552456355),(1233,6174711827),(1234,8117414157133615824917),(1235,55617007930405251917725829),(1237,169330495381533),(1238,3579082728199514390536),(1239,1531271707766628372),(1240,1531277205324767261),(1244,1603340847884705865),(1246,139100906020892),(1247,544986138285875220),(1248,544988885588246557),(1252,196819964190790),(1253,25502392442),(1254,436895897998598173),(1256,11437373172956055093273),(1257,563009333223882800),(1259,37783433354947741056475161),(1260,207264116547604),(1261,1477234008990973960),(1262,101167350997015),(1263,11275305080),(1264,26297272838376434461474824),(1267,68725986992153),(1268,227057338966066),(1269,9187383881097264046233),(1270,3984938120519206117396),(1271,8120655892),(1272,25502392412),(1273,1261054627055607816),(1274,544988887400390688),(1275,17047396476),(1278,4612235510914080219156),(1279,8389599291),(1282,17047724116),(1283,76770700660638330011238416),(1284,170427993604118),(1285,17047724152),(1286,20669734931),(1287,292768064330842144),(1288,9334921792793481552025),(1292,14021128846213328371780),(1293,414377900465676308),(1295,9334921800491069710505),(1296,3088753),(1297,1711436585126076501),(1298,68727597703253),(1299,66497856833785376866992273),(1300,1540284404982276166),(1301,66497856896837421186056339),(1302,6198835678227975020690),(1303,118211795796121),(1305,17114292407),(1306,68727597662228),(1310,68727665008732),(1314,1657384043010400304),(1315,1540278907021344790),(1316,68727597793372),(1317,9187383865151862284436),(1320,66498779238551853317988485),(1322,20670750770),(1324,1148518520494489624),(1328,1531274456680013844),(1329,118761685459091),(1330,121504424468565),(1332,8389599324),(1333,7121289985950198530201),(1335,41210530464962942217978345482055991416),(1336,1441187618846138393),(1337,1044931881915711527),(1338,309521885674819531262147313684),(1339,186922681524244),(1343,153933775577095),(1344,1441205211435089949),(1345,1657464863356223536),(1346,106115422715932),(1347,1585320401322614801),(1348,140203706032315),(1349,66526158184477),(1350,774704905935560759),(1356,563003834994483220),(1361,8560118007651766509701),(1363,9408663733092046102681),(1365,11437247068317862322198),(1367,56826413320329801267052684),(1369,12986944728738130288669),(1371,17047437516),(1372,51987721358538431929761808),(1373,186923151433795),(1374,1711436586065502285),(1375,10330613560679854186504),(1376,202322018680940),(1377,85837312243812533516058644),(1380,13208724541872590930023),(1381,563003285574426653),(1382,1396148323769114649),(1383,195720318378052),(1384,96725650673923516201844767),(1386,1585320401322631191),(1387,3539065),(1388,186922681532435),(1390,4612235508165166907465),(1391,202317387407369),(1392,101167352037535),(1393,2150175607069896720337866078683142),(1395,1612420065151172678),(1396,233653469315120),(1397,238049972076569),(1398,65288746528717261757423752),(1400,1967628966458137380985054450286598),(1401,1139515171880034461),(1404,5704810515),(1406,1441205211435032607),(1407,1715938534814793778),(1408,1860126840749572166),(1412,8560194579841018044569),(1413,64987179264691596732604564),(1416,382840056878145558),(1420,7121289990348245041297),(1421,195728976158818),(1422,9298154421375527026716),(1424,3579051192005463244829),(1426,436896998315450393),(1431,11437481259347111985199),(1432,1540282755446382662),(1433,4381530368342877992108847482986632),(1434,13577299087541930426401),(1435,1585320401457192992),(1439,12101528030949210136584),(1440,10256632915856673923093),(1441,68727664672816),(1442,963876435813646364),(1443,1657469805655556105),(1444,1657381293090275375),(1445,9335038892430503157900),(1446,1531271707766628381),(1451,12483739699),(1453,195721325019204),(1454,120960977428637),(1458,208915598680155),(1460,175926222757905),(1461,1711436585126076507),(1464,13578244930324090331184),(1466,8818408463377465000094),(1470,66498963701488990584733843),(1471,12986944727637813633041),(1473,1139540461855670429),(1474,7896062248644240433304),(1476,3136239260594954567709),(1478,292766415063269396),(1479,76774906955189633609343124),(1480,436896998315409437),(1482,208915598680141),(1483,986392784616775837),(1485,8707709976289488380037),(1487,680079281820721172),(1488,1531274456545304595),(1490,188022797295623),(1494,1531277205324800020),(1496,138555109081197),(1499,210469755946921769259369668614),(1501,2435078314017396170758),(1502,14500672116392252841990),(1503,10256772556582583205911),(1504,828762947891437715),(1507,208915598516253),(1508,6936818041063988338828),(1512,12618036868861838114889),(1514,391859900986613785),(1515,1842008533156143110),(1517,175928370536465),(1522,138555176222804),(1523,1135028610454421532),(1524,1585320401457225760),(1532,119861130395734),(1533,972894627433259077),(1539,1139532215987372060),(1540,1144053408404865052),(1543,139654688743496),(1546,136904835653801),(1547,1261090917985812505),(1548,1139547059998621724),(1552,57430765657765662059315344),(1556,846773498579877931),(1558,9335169524311380041848),(1563,7379400247656378327068),(1564,65289853400915678338359429),(1565,1148518521636069520),(1569,9150314730021503279224),(1572,12617996332616565383199),(1573,16711483476),(1575,175926222970927),(1576,119860458881048),(1577,3984938119419358945350),(1578,71333560112250490971201669),(1582,1139532214645030940),(1583,1135013221654036508),(1584,17047691388),(1589,729669461565677652),(1591,9297888682611179692156),(1593,188030850342919),(1594,8120410131),(1597,544988887064944669),(1600,544987237797502998),(1611,574469468045000457171451945096),(1613,6789226074075802443912),(1618,1044931881915957257),(1621,102262634897459),(1623,208915598630997),(1626,65288783422205408773832849),(1630,23891640387),(1632,9335119974267702583350),(1633,169330495381529),(1634,391859901724811284),(1640,118788399055734680294965254),(1641,544971293200719897),(1644,20670226451),(1645,6789194545579406074001),(1648,61662227405362346151051288),(1649,1121524414817165481),(1650,1144051209113960601),(1651,391859901724811293),(1652,1540282205959020614),(1655,279253415413096470),(1661,195721459155012),(1664,544987237797503046),(1666,66524815761425),(1672,37782916823594578735210516),(1677,9297978736455878959163),(1680,66526158184473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2185368 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaca21dc8a70b2d 0x16240d88229021a 0x17c3bf810d137a 0x2a0a159c2290362) (w 0x1dc12983d90c3a 0x11162938ac0887b 0x1df41bb89ab078d 0xacc02f877f0202)) (q (w 0xace11488a30362 0x5bc3c380af0cfd 0x26ac39f81c5114a 0x13fc21a83a7076e) (w 0x1acc4398511061e 0xaa435e88c106ee 0x8a402f877f0362 0x1e2c15981010efa))) (q (q (w 0x154a02fc2b30722 0xe443c5437795c6 0x119c5de43918566 0x22821d3c64312b2) (w 0x2cba1dbc19b05c2 0xe9c2de43c785be 0x14fc13283b7078e 0x4043be87830dbe)) (q (w 0x1acc43986b11106 0x144411489790362 0xaa435c86490566 0xf1e1c8839700be) (w 0x168a1d3c873074d 0x104413c871501c2 0x9941d385bd05c2 0x1e0c36f83c704a2)))) (q (q (q (w 0x19e435888830d66 0x6c4080877d0d76 0x1ae4324851112f2 0xe441cb805f0552) (w 0x133c23043a78566 0x16f442b878f06ba 0x4043be86df0c66 0x196c441830f09fe)) (q (w 0x25e40d886b1110e 0xaa435c86490a22 0xacc1c883af00be 0x1d7c12883a70f0e) (w 0xe4466c85968723 0x1af446087830dbe 0x1f521c8c1b10552 0xedc285852b03e2))) (q (q (w 0xe9c26683910a7e 0x6c435887830dbe 0x8a44bc81010efa 0x1ae432482b30a22) (w 0xe20f8c05f0552 0xdd429e852f0b6a 0xd141e98251159e 0x25e40f889b9148a)) (q (w 0x24341598511004a 0x192435d86410d66 0x6c402f82a90d72 0x6c6285850880bf) (w 0x1e543c187dd0e7d 0x4043be822900be 0x1b7c01741f18dbe 0x8a4080877d0f06))))) (q (q (q (q (w 0x13641cf8ab88553 0x14642a3856f0b06 0xb7c170890d1396 0x1acc44685150552) (w 0x1df402f87950ac6 0xaa612982290202 0x8a402f8a690f29 0x15141cd84848567)) (q (w 0x1e0c4e585190ade 0x19241a881f1029e 0x1acc44685150d72 0x8a402f87950ac6) (w 0x1bd20f8c2b30552 0xacc0f8847908d2 0x1e0c36f85150552 0x1acc44686bd10ea))) (q (q (w 0x1df402f87950ac6 0x2d6a02fc2290202 0x14643598869121a 0x7ec3c341f18ac2) (w 0x24bc484877e83f7 0x17c3c081fb08ca 0x7ee359888d0f2e 0xaa62b784691479)) (q (w 0x1e5411481fb0ac1 0x2c438f41fb8ab2 0x1cfc1cf87910066 0x261c26181f10ade) (w 0x17c3c087830dbe 0x99443181fb06d6 0x158c359888d0a2a 0x27c411481010efa)))) (q (q (q (w 0x8a42b186b3111a 0x7c45fd85828067 0x1acc057888d0a32 0xbaa0fdc561132e) (w 0x67c4fa40338066 0x59e01981668567 0x10942c783c30c35 0x1cfc585871e85d7)) (q (w 0x1e0405780bf017a 0x218c019878d00be 0x1df411482650ebe 0x63c38f43918202) (w 0x1e3402f87811422 0x2a343af82290066 0x1d7c2c782fb0dba 0x59c3ca83910f0e))) (q (q (w 0xcc3c6805f0f02 0x1e5c080877d0452 0x1af4575871e82cf 0x194c2cc85650536) (w 0xb44132825b04c6 0x17c3c087970ebe 0x4043be83510f2a 0x63e11480330f1a)) (q (w 0x2f5459282d7103d 0x1d7c0c78a110e3e 0x1e54080877d05a2 0x1e340b3878f06a2) (w 0x2a3402f87810066 0x1df411480330f1a 0x185c37e40338202 0x40620f841680bf)))))) (q (q (q (q (q (w 0xacc59b846b095d 0x19fa0b3c66d033e 0x15943598873017a 0x1eba114c755031f) (w 0x22c24d425b815a 0xd46222832a8567 0x216a1c8cadf0071 0xf943c8439b8372)) (q (w 0xede1fb83a787ce 0x16f21e3c46707ed 0x12f2222c19b035a 0x2dfc1ea845188a2) (w 0x114622884be87ab 0x2f4222fc1b10c85 0x196c1f488b108b2 0xdcc041811287d3))) (q (q (w 0x190435e85ad006e 0x159450540378d76 0x2e413888610d66 0x1d7413380070e76) (w 0x61445c87cd0e0e 0x116645580788107 0x97450f879f065d 0x1d42235c29b0066)) (q (w 0x1d1c36b82290ab2 0x11b62b386b310e6 0x35c2cb85b1168d 0x16b423689f3021e) (w 0x1d1c3aa86b90c92 0x1acc43986bd0dae 0x205a236c0bd0ace 0x7743c484878406)))) (q (q (q (w 0xb5c30d827700ee 0x8a40c8874b0656 0x9742ac875108da 0x9ac3a386d70066) (w 0x1c6c35988731106 0x159c358875d08d6 0x1b72195c9850e82 0x11ae194832f05f6)) (q (w 0xcac236c2cf0065 0xcac4ff875a8657 0xabc0448c288657 0x11ac19382d70c36) (w 0xcc3ae825d053a 0x1b0c10c857104ce 0x7ca044c51910d6 0x12362658345068e))) (q (q (w 0x22c434084d90eae 0x21ac36186c9110e 0x99c3a386d70996 0x62a24ac5710a32) (w 0x2f520c5c283053a 0x46438d8b4505ae 0x1d2c008880d0772 0xd8c3a886830316)) (q (w 0x1254141856b0aae 0x22414e89850e82 0x22416a825d0eba 0x1d6a044c2ab0aee) (w 0x1d6404481198aaa 0xbe44a640898656 0x62e14d846b0dc2 0x235216ac2c31295))))) (q (q (q (q (w 0xf2c4e9432b834a 0xcfc103838b049e 0x160c364868109b2 0xcae23e832a86c7) (w 0xe2e627841b0c41 0xd141fb80a115b9 0xb0c01940a187c6 0xfde28c8a448587)) (q (w 0xca235c35b1601 0x12a462444958ca2 0x157c5108a44894b 0x20a4213874e8993) (w 0x133421a8b1c899b 0xe3c1c9849c899b 0x13961338b9089c7 0x7dc18888b300d1))) (q (q (w 0x20ba173c42b05ce 0x2782188c733004a 0x1332273c0df017a 0xd6457344ff8916) (w 0x8be117853c8a07 0x142628c83d30992 0x162117c22f0a89 0x220c10c891d0462)) (q (w 0x1464362405985c6 0x10d4628450b87a6 0x11ac33e450f88e2 0x2252295c4cb1372) (w 0x8f40d3452d823a 0x8f645c873a834f 0x109c1cd80571349 0x1c8c38d89ef05a6)))) (q (q (q (w 0x187c18383010f0a 0x1cec369872705ae 0x1cdc2b086bd0066 0x1c9439d858f0aaa) (w 0x2d74628423d847a 0xcc21385890a42 0x1c8c1a5871b137a 0x1c9c2b182330d7a)) (q (w 0x154e2aa87370da6 0x15a62c4852118a1 0x11942b44427884e 0x1cc4213871b0ffa) (w 0x109e2aa87370ab2 0x24c224c3dd0891 0x1014213847103f2 0x209c30d85590aaa))) (q (q (w 0xcc167858b049a 0xb3e2a987250b1e 0xdbc1e5850f0935 0x10743958359068a) (w 0x354167873305d6 0x93416b882704f2 0x220c320858b0b1e 0x156439886b10d76)) (q (w 0x15942a9872504ca 0x1c8439d85550e6e 0x9442d0423d847a 0x2f6c16e82cf8e9a) (w 0x21d420ec87b05d7 0x158c43186bd016e 0x1c9c13385590e62 0x1c72213c23d0da6))))))) (q (q (q (q (q (q (w 0x3384353852118aa 0x43438d8965047e 0xc04164896b0e62 0x156411e80330e76) (w 0x1cec52c84270e46 0x143e2aa8736884f 0x1f401c4427884e 0x18d42d9836106e6)) (q (w 0xdce29e85430f7a 0x4b22a1c8ef0979 0x1f8a053c12b014e 0x28c22f455385b2) (w 0x19b4335847908ea 0x37c2a184bf08a2 0x15bc3e284848147 0x130c2c18717073e))) (q (q (w 0x146428a81f11396 0x1e6c004876488bf 0x52e0a580328987 0x108210dc21b0065) (w 0x8ec48e44218306 0x17c38c42398472 0x836106803280bf 0x22c428b851f074d)) (q (w 0x193c2b8826711f2 0x23e21d3c5ab0d92 0x16ac36483a709a6 0xe9e2b8848107fe) (w 0x126a2b4c2cd0e51 0x22aa159c2b30242 0x211c29845939146 0x1974448453185ae)))) (q (q (q (w 0x166e249862e8b33 0xca163c2c70065 0x98401942cd859a 0x97e12f803284c3) (w 0xca164c2c90065 0x14840194225844a 0x17602e80328a43 0xca10fc21f0065)) (q (w 0xb4c019425d84ba 0x83e107803285a7 0xca02dc05b0065 0x154019425984b2) (w 0x15e02b803280ab 0xca29ac5350065 0x257c01945a591d2 0x16ee51380328b6b))) (q (q (w 0xca110c2210065 0x17f401945c18e92 0x17b635680328baf 0xca2fac6b70065) (w 0x287c01945398a72 0x182655180328bfb 0xca30bc64b0065 0x2e3c019461b92d6)) (q (w 0x76e0ed80328c3f 0xca310c6e50065 0x29bc019463f924a 0x192e5cd80328c8b) (w 0xca047c08f0065 0x2f24019464f985a 0x41e08380328ca3 0xca1cec39d0065))))) (q (q (q (q (w 0x294401942d585aa 0x8de11b80328ca7 0xca1d0c3a10065 0x82401942f585ea) (w 0x4e00980328413 0xca32ecb7d0065 0x18c4019410b8216 0xc0e18180328c63)) (q (w 0xca32fc7f70065 0x6c01946679982 0x19ae64d80328037 0x1a9a019c5690065) (w 0x3e00a800d001e 0x1c8200ac0110ed5 0x15a63cd87a7004a 0x19de1358ad51555))) (q (q (w 0x1b6a007c017001d 0x5e36986e3012a 0xd5a04ac0bf074d 0x94404435787c6) (w 0x243d443a78e56 0xa64672856a8cff 0xfb607383ec8d07 0x1ab639a8b950705)) (q (w 0x1c4c42083570f61 0x2f403d46b78e72 0x1b5623884cc8d8b 0x2f4240835507fd) (w 0x223443d86ac86ab 0xb1c5cb800e8dbf 0x218450686de8dcb 0x1b9e00d87cc8dbf)))) (q (q (q (w 0x21dc3e681850f65 0x191237ec0b91156 0x19160ed8c431456 0x224381ca850e85) (w 0x73c22b87528e0f 0xd143ad8c150506 0x1d2c3a885550ad6 0x1b5c41d8557077e)) (q (w 0x1d740fa871b0e8e 0x73e38387450aba 0xd8a08cc0110231 0x15543ad851908ea) (w 0x4643a584fd009e 0x1d740fa871b0ea2 0x1c1c3a281cf0aba 0xa2a08cc5570996))) (q (q (w 0x1d443ad851908ea 0xdb42ab85550e82 0x1c1c3a281cf0232 0x1d7208cc7470dae) (w 0xa7438d874503ea 0x1cf42ae81190542 0x73e126869e8233 0x1b841798259064d)) (q (w 0x966148846d092a 0x1d0402f8d210e35 0x4643ac8743030a 0xa2e39e80890e7a) (w 0xd041ba80770071 0x7e43c883cb078a 0x7e62ca85af089e 0x1d1c36b83f110d5)))))) (q (q (q (q (q (w 0x159c2b886b3111a 0xa2c3ad81190eb2 0x21ec1c1428b8e06 0x160c179c47f0523) (w 0x15f436b874719b2 0x230428c86b3111a 0x4643ac85670d7a 0x196c02580748683)) (q (w 0x12e35988730d62 0x9438d843f09d1 0xd8e14587450eba 0x6042a78bb704e1) (w 0x30dc276846b148e 0x8c263875307c6 0x1d1c36b83630e96 0x1d743a080250e36))) (q (q (w 0x1af446086b10cb6 0x1d6414587450ace 0x12942de41818232 0x1b5c4988317045a) (w 0x1af443a86b10cb6 0xd8e08c87590ace 0x25cc25b82511691 0xd8c0cd844501d2)) (q (w 0x1924358865b0b9e 0x1cf400483e30d72 0x1af44608cd90302 0x1b5c08c87590ace) (w 0x1d14012871b0e82 0x6042cb8bdb0516 0x1af443a88c119b2 0x1d643a386d70ace)))) (q (q (q (w 0x3a614587450232 0x1d0c16b82c909e1 0x1d1c36b8233005e 0x1d7407481190eb2) (w 0xd043ad828b0e8a 0x6062bb86d481d3 0x1cf20a4c5730291 0x7f2044c7430112)) (q (w 0xa5461d888f04be 0x4f40f1428b83da 0xa2c3a082d904ee 0x336439e80050be6) (w 0x1af444188751182 0x1c6c3ae85670d62 0x99c0448745004a 0x4643ac87470dae))) (q (q (w 0x171a044c74301d2 0x1d642b386bd1182 0x1182145c2650232 0x17c145436d867e) (w 0x17e39e80890e8a 0x10f41e98bbb06e9 0x622145c345004a 0xd1456c828b0daa)) (q (w 0x1d1c36b83bd0e96 0x190435988730aee 0x159c35c86490d76 0x1c6c18781190eb2) (w 0x3a43ae80250112 0x1d3c34f81f88313 0x1444290845d159e 0x239c14584650b12))))) (q (q (q (q (w 0xdac4d78345016e 0x243443987470dae 0x192435d86410d66 0x1cf438d85670d72) (w 0x4643ac82c9004a 0x3a43ae81890ea6 0x2cd437941898112 0x97c10041f984a2)) (q (w 0x162c2c782ff0c3a 0x1a2145c0e90112 0x163c16b891d03ba 0x1d7435888830516) (w 0x1d2c02780e90406 0x4643ac85670312 0x17c012871b0e7a 0x224519875c80bf))) (q (q (w 0x1d6a02fc05f0e82 0x189a02fc05f0682 0x80c02781e701e6 0x3e416d877480d3) (w 0xf4c1b183728113 0x14245ed84450d22 0x121432181bd141a 0x15242b7839f0f22)) (q (w 0x272c28a81f10b06 0x17c3a386d70a32 0x223435e88c110ea 0x192435d86410d66) (w 0x4643ac85670d72 0x3ce14a862c81d3 0x1d442ac80e90eb5 0x103a074c74500be)))) (q (q (q (w 0x13dc3ac40f9986e 0x2bc4a081898232 0x1d420f3c05f0ea2 0x170a145c05f1282) (w 0x15bc2bf845304de 0x1acc44680e90996 0x62408c87590ace 0xd0628c828a85b7)) (q (w 0x13642c1839f0909 0x17c3a382db0682 0x145448680e90996 0x159c359888d0516) (w 0x1d4a16dc1190eb2 0x100c1b5842301f2 0xcfc0de85490136 0x1b5c26c886910f6))) (q (q (w 0x132c02f87510e8e 0x2434358865b01d2 0x1acc44685150312 0x17e08c87590ace) (w 0x119402f85791009 0x1ab435e88c10d62 0x1c6c4468b9516ca 0x1d1c2b386b30dbe)) (q (w 0x27c408c87590dae 0x22340f3828b05b6 0x4643ac85670d66 0x8ac116891c80bf) (w 0x17a074c2390a7e 0xb0c15d405f8e0e 0x17e02f873c81f3 0x95c3f141198396)))))))) (q (q (q (q (q (q (q (w 0x11042458ab68313 0x79e29c8b848397 0x8ae14c8ce50259 0x344212bc0b900bd) (w 0x20542068519017a 0xa5c2ab883b1072 0x9c2145c77b0f66 0xb0e2a8854912ea)) (q (w 0x8aa145c28b10a9 0x3bc3318043019a 0x20e417e85c10d3e 0x132c54c89ed0f9a) (w 0x7c0038283181e 0x1ecc14b85190586 0xa5c1df856b0ef6 0x15aa066c7b30ef6))) (q (q (w 0xefc14b80ef8506 0x22c426786c68457 0x8543618343110e 0x132c28c886b0ae2) (w 0x1240a642db86b6 0x49e34f812d024e 0x9bc04782db181d 0x7a43e6877b0e2e)) (q (w 0x2bc093807305fa 0xefc00f822b019a 0x1ecc14b828b0e76 0x1f9a039c8550ef6) (w 0x215440187171136 0x49a066c07310a6 0x1dec14a843f05fa 0x2bc06687cd0f66)))) (q (q (q (w 0x536219805e819b 0x226c02f82c503e1 0x214c42a80cd102a 0x32c30f40cd80e6) (w 0xfec02f8839038a 0x99c23287cd1136 0x215440a8863146a 0x336066807310a6)) (q (w 0x1aac576839d10bd 0x13c44d805f038a 0x1ecc14a80cd087e 0x1cc42988550ef6) (w 0x17c3d586e6819b 0x13ec2b0889b0fc6 0xdac115c8030e2e 0x1cec039885310aa))) (q (q (w 0xd0c1bf428b819a 0x14540f8898710f6 0x1acc460888d141a 0xa2c40a85630d7a) (w 0x1cc42980cd0e76 0x1ce401871710aa 0x88c11680dd01d9 0x34146698931021e)) (q (w 0x2e437e87e3033a 0x165c2e780730ef6 0x3364018717141a 0x17c16984f90311) (w 0x158435e85ad019a 0x336039877b0f66 0x214a06ec55500e5 0x187a066c0dd019a))))) (q (q (q (q (w 0x2bc05f805f1812 0x13c576804a81db 0x3b44d78815087e 0x1a7c2b186b310e6) (w 0x9439d8295003e 0x6143f180dd10a6 0x1ecc16485b50ef6 0x156403940ed80e6)) (q (w 0x198a076c0ed1072 0x2f04570830d10ce 0x205429b81ed0e22 0x7140b786ab00b6) (w 0x158c02f8c0905a6 0x2bc2ac8839017e 0x7c07687cd112a 0x33439d8007052a))) (q (q (w 0x1dec3d980dd10a6 0x1554056401f80e6 0x7c43086b30ac2 0x18a200fc0730f66) (w 0x20c3d94073845a 0x161432540838ef6 0x82407d85bb0cc6 0x259417e853510be)) (q (w 0x17c169829503b6 0x1ecc2ac8839021a 0x1dec2aa8853003e 0xbac05b887a819b) (w 0x3343e680dd912a 0x200c38b85591072 0x158c35e88c110ea 0x1ecc00387e3003e)))) (q (q (q (w 0x3363bd855510a6 0x20c06681890e75 0x17c16686708107 0x1c39d885309a2) (w 0x215400f87b30ef6 0x279c41c40cd8106 0x1dec003873b0aae 0x20c42a801f0f66)) (q (w 0x155c05640cd819a 0x21fa07dc56101db 0x61643086b30aae 0x223417485150815) (w 0x24c415486b3045a 0x6ac10885631a0a 0x215400f88030313 0x84606687e30106))) (q (q (w 0x1f3408585c10cc5 0x223402f83710196 0x178435886b31136 0x200c38b804f01f6) (w 0xa540418855003e 0x1ecc0c282110e76 0x100401f40fb8ef6 0x70402b85bb1872)) (q (w 0x258416385350cc6 0x1c5c1c487cd0b82 0x1ecc3bd82951006 0x32c00f808310aa) (w 0xff201fc2110e76 0x11f42b683cd045a 0x14cc0d285871502 0x21d433c803f00be)))))) (q (q (q (q (q (w 0x158440a86bd0d76 0x84439d800901f6 0x1dec3d988030e2e 0x215400f80cd0fc6) (w 0xfe3d980ed0106 0x215400f88850d05 0x20e4012873b0106 0x1ecc06687e3007e)) (q (w 0x3345128852819b 0x20c42a803f1072 0x2e54503401f803e 0x2f6c6278afd0a2a) (w 0x1af43598875111a 0xfe00f85630552 0xfc3f183890dcd 0x200c38b889b00be))) (q (q (w 0x26ac02f408393ee 0x33600f825d1422 0x210c19f848d08c1 0x31ec47a87f907f2) (w 0x200c38b80bf08ee 0x1acc43986b1110e 0x3ee04188390ac2 0xb5c48e81dd0b49)) (q (w 0xce14d801f0066 0x15843588883009e 0xca085c0fb00be 0x20541a289db006a) (w 0x220c04188390216 0x158435d86410d62 0x25e2019c0fb00be 0xe40d683d50f7a)))) (q (q (q (w 0x2b6443d85970b62 0x1acc439834513b6 0x192435d86790c82 0xeda085c5610d72) (w 0x616289851b0e2a 0x3a40d6cafd0b41 0x21ec2d1818512f2 0x21d4358888315b2)) (q (w 0x1ae432486b310e6 0x78a0c2c5610d7a 0x247438a835d099e 0x17bc170841110ae) (w 0x168c2cb85a10c6e 0x82108c26510f6 0x264331828b80b6 0x135c4bc80e90422))) (q (q (w 0xcfc00f88030e2e 0x42c40a804f030a 0x1f340ed885f020a 0x1f8c38b88030466) (w 0x192407d805f0066 0x221c35d86790d72 0x20e435888830cb6 0xce00f85610106)) (q (w 0x17a034c42d00d1 0x1f341a5808383b6 0x1c5c2b182330d7a 0x33207dc01f1006) (w 0x156441c87e31146 0x71442f861e819b 0x1f341a5805f1812 0x158c11980fb0d7a))))) (q (q (q (q (w 0x7c4018717019a 0x223422f40cd8066 0x1af435982c51182 0x226c2b081f100be) (w 0x33442a80331006 0x2f450240338ef6 0x1f32066c0330e76 0xfc3f1801b13fe)) (q (w 0x2e402f80cd10aa 0x45201fc0330e76 0x27ca066c1a915be 0x44207dc1a915be) (w 0x3a407d862b0c26 0xea088c2290eaa 0x59c2d8854307b2 0x19e443d85970cda))) (q (q (w 0x35c407899b0d76 0x16b40cf81150662 0x218a0b3c5630d7a 0xfe00f8265007e) (w 0x15bc2b680b10f21 0x7c443488630686 0x1c5c42a822b0a32 0xfc00f82651006)) (q (w 0x1564115c0330e76 0x123441842a99072 0x1afc2e1884301aa 0x1f3416b846f13a2) (w 0xfc02f801b103e 0x221c441822b08da 0x1f8c3bd825d0d62 0x13541148815004a)))) (q (q (q (w 0x1c5c40187550f8e 0x15943598873121a 0xcc39d82a9017a 0x1ba00dc01f04ca) (w 0xb5c298891d0406 0xb544138369046e 0x8a440a801b08b2 0x1dec44188c110e6)) (q (w 0x1ac435e86b308da 0xaa401285650fc6 0xcc39d803f0456 0x9cc40187170aba) (w 0x282c00dc01f04ca 0xd1408e403390aa 0x20ec40a8519007f 0x7c661877b053a))) (q (q (w 0x6c42987e3017a 0x6c4298c61004a 0x1be00d885302c6 0x1dea019c0110065) (w 0xcc40a81639272 0x1bc39d801b10a6 0x6c0b188528067 0x58e40a806f0e76)) (q (w 0x8ae4d588990f45 0x76c42f81cb0c3d 0x17ac18a85530f9a 0x17c0e2830f0e2e) (w 0x72e00f86230e76 0x110424580430581 0x76c42f861f025a 0x154c3bd87cd0542))))))) (q (q (q (q (q (q (w 0x214c1df801f062e 0xaa60e2830f0036 0x72c17081750d7d 0x7c311860d0552) (w 0xe120bac05f0e76 0x1c5c43081cb911a 0xb845c442a99006 0x5d4627822b0326)) (q (w 0x200c38b82a90c46 0x5d6019806f003e 0x26ac0c9c2cd00bd 0x1a1c12e88c1065e) (w 0xa7c00f82ed19f6 0xd1400d88530fc6 0x5d43f181d10ef6 0x58c037873b0066))) (q (q (w 0x7e00d885318c2 0x41a00dc01b03c1 0x6c41c4033819e 0xb842d3401b803e) (w 0x1b246278bc70f46 0x32c02f401f8c4a 0x32e2aa8be480df 0x41e12e846d065d)) (q (w 0x40e02480a70205 0x21cc3f483c91081 0x71402f4163817e 0x78614f814a82eb) (w 0x6a115c38d0bf1 0xd6c0dd42a9928e 0x1de400a87708377 0xb06411801a802b)))) (q (q (q (w 0x6a162c2090435 0x163c00d42db8b1a 0xcd468087f285d3 0x122c220800c85db) (w 0xd060a784fe861b 0x15ac305852b0505 0x146433082a113d6 0xcf41df84570cf6)) (q (w 0x195a19dc01b0676 0x2fe219ec0bd07c6 0x1f621b1c471086a 0x314a1b4c8350102) (w 0x1ff43f843718996 0x11c4266884b06c6 0x29aa1b1c57708ca 0x228c22c437383a2))) (q (q (w 0x1a7c21480f686eb 0x82c09a822a81ef 0x1a8a09ac2af0562 0x7141818645061a) (w 0xd2c02f82c703b6 0x1912105c70f0ff6 0x17920e2c2c7038a 0x17c00f863d10da)) (q (w 0x1b3c2c18465038a 0x99438787fb0416 0x6c29285771762 0x1e1436741c58fbe) (w 0x99416c886b02e6 0x5cc0e287c882e7 0x1f7c00d8bb10166 0x2ce2bb870f0ff6))))) (q (q (q (q (w 0x6a0e2c8d70035 0x124402f420b851a 0xa361a0805e8457 0x5a2186c49300bd) (w 0x1712166c05f059a 0x17a1a0c57104ce 0xc0400d437f82de 0xede181805e871b)) (q (w 0x17a1dec9070035 0x26c410b43c5972e 0x2a2400d43cd8792 0xfc6484801a87ab) (w 0x4a609488831159 0x192a0c5c18b0035 0xb1c31843fd8412 0x255424244018f82))) (q (q (w 0x28f42be851f09a6 0xe7c0f8440b8a2a 0x15bc28c8583090a 0x1ac40a780250816) (w 0x158c359888d0a2a 0x53e27a886304ae 0x53c12bc33303e1 0xe7e57f857c829f)) (q (w 0x53e12b8189029d 0x6262b8826713d1 0x1dd212bc5211705 0x159c35e88c1141a) (w 0x197a205c7ef0e02 0x8fc02e838f0122 0x1b942cd80750802 0x1b642da846500be)))) (q (q (q (w 0x1e9c25d80af0172 0x5c417081830446 0x186c0d582ab020a 0x246164801b05ae) (w 0x144411f83fd0d19 0x14fc02f89650ee2 0x1bcc11d85870f4e 0x186c048840b04a2)) (q (w 0x21d40d582c905ae 0x1ae432486bd0b5a 0xc5c2b386bb0cf2 0x159c35e88750356) (w 0x1ad2048c8370102 0x95c0e480571696 0xb5c30e878500be 0x2442b086bd05d2))) (q (q (w 0x1fbc38080810592 0x7d40a788370036 0x10c14540818036 0x76c19f868d18d6) (w 0x1f2426c88bf0606 0x151c2b8890d111a 0xf4c29e88cd0d3a 0x6a048c8370a32)) (q (w 0x38c357423b8b16 0x33a43c882510956 0x1a6c2c185150a7e 0x1a3c443888d0c9a) (w 0x137c1e783d70d16 0x132c417835b0d12 0x203460a828308ae 0x14643b882a10122)))))) (q (q (q (q (q (w 0x1cc43f787010aee 0x149c41a801b0102 0x24641a80cb0476 0x24440489390ee1) (w 0x24641a80810e62 0x32e06a80af0df5 0xb140b281470be9 0x1944557834d0dda)) (q (w 0xc0c163868d00b6 0x1f0402f83a118d6 0x1fbc38082330696 0x38e2b186bd0036) (w 0x7b461d825f0409 0x80c07187a7052a 0x1a32071c01b009e 0x1ac0248617073a))) (q (q (w 0xa540f68c3b1782 0xd2c1db87c0840b 0x6c3f787010466 0x1e9c11fc5630d7a) (w 0xff41d7835284af 0x16c0218aaf0042 0x17c3468c6b058e 0x1af43e0834b0742)) (q (w 0x1fbc38085630466 0x6c10287a701c6 0x8fc04087310122 0x1cc400d82050f4e) (w 0xda2071c0910102 0xc3c2ae801b10ba 0x2c6c1fe420584ae 0x10c02d8aaf0042)))) (q (q (q (w 0xb1c0ed868d18d6 0x8cc1a587c100be 0x158c35e86b3121a 0x81426587ef0e02) (w 0x1b441bd802c847f 0xd24376825f0c12 0x10c02d866b0042 0x95e14a868d18d6)) (q (w 0x7945538ae10411 0xb240cb41e5852a 0x20dc5b4827f0f82 0x158435e88751126) (w 0x17c00d87ef0e02 0x8fc3d381e504ae 0x38c102855d0036 0x20604087310122))) (q (q (w 0x1dc2048c20d1289 0xb1c02f40818102 0x65e519801a81c7 0x81652380090db5) (w 0x2bca11fca250101 0x6a12bc0750c3a 0x154112428b8122 0x1072035c06b0412)) (q (w 0x336443a87130ffe 0x2042b186bd1182 0xbac3b3887a8593 0xcda1a6c6db0693) (w 0xbac2e8887b1682 0xd34004840518e6 0x196c0128273084e 0x21d416e88950d62))))) (q (q (q (q (w 0x158c35e88c119b2 0x1e7425a8880866f 0x264c175887b1576 0x99c66c82c9066e) (w 0x230443a86b11106 0x158c35988730d7a 0x1ac3b042c98102 0x24431f82570cce)) (q (w 0x15a427983030d42 0xcde02f82d30f32 0x16fa0fcc23903f1 0x119c257813901ca) (w 0x10ec33783e7016e 0x16f41dd887b0bbe 0x25e209cc2650b42 0x6140fc813909ae))) (q (q (w 0x21cc35e8875021a 0x1ae432486bb0d66 0x158c35888830842 0x16ec12b41398102) (w 0x2bc23281f98122 0x1c9c53b8abb0f6e 0xcdc13289930272 0x17c012830f05a6)) (q (w 0x21cc3588883021a 0x8fc16485630d66 0x188209cc0810036 0x2aec3db80af08ca) (w 0x1c44330425794ee 0xf7c18180c909b6 0x188436c81db0602 0xc664a7831886d3)))) (q (q (q (w 0x144c13481b10a79 0x9441298ae30faa 0x241f184a90632 0x12d425983690ec6) (w 0x21d4358846508e6 0xb4c35c86490d7a 0x6c012842704ae 0x17c2b186b310e6)) (q (w 0x1f52134c081021a 0x12fc0cd8b7104a2 0x1ae432486bd10ea 0xfac086805f04ae) (w 0x21cc45386bb0cf2 0x34a18cc5630d66 0x34e2b186bd10ea 0x34c3ea82510625))) (q (q (w 0xfac12b86bd10ea 0x21cc45386bb0cf2 0xc6425b85630d66 0x109c086805f04d2) (w 0xb2400d8139004a 0x812069c081047e 0x34c015c0270056 0x109c2b186b10cb6)) (q (w 0x34e04080250272 0xe8c15b82c50545 0x16c01e87b102ca 0x187418283010dda) (w 0x24463786a905ae 0xb1c0ed83030b1e 0x1f2c01ec01b0aba 0xc3c16480d30e72))))))))) (q (q (q (q (q (q (q (q (w 0x43402f823f004a 0x3743e540918102 0x21d4086805f007a 0x1ce42b186bd1182) (w 0xc3c3ff8713004a 0x188201ec081047e 0x1d8c0ed8303145a 0x14ec270835e81a7)) (q (w 0x12c419c88a10c66 0x2cc407a84a50b2e 0x95c069800907c6 0x11942338b3705ba) (w 0x66c25d8be9097a 0x43402f806300ca 0x21d435888870cb6 0x19e435988730d7a))) (q (q (w 0x109c13985630d76 0x18e04080250036 0x269c09180c30f71 0x1eec027866b0dda) (w 0xa544a381e50216 0x43402f8025084e 0x2252032c0810036 0x23040128065176e)) (q (w 0x9cc04085630d7a 0x2e9464082ed01aa 0x1ac432d8009080a 0x20401284270ac6) (w 0x128c3b7406380c6 0x434032c05f0926 0x24401e80630102 0xac66c834881bb)))) (q (q (q (w 0x196c03180dd01a6 0x1af446088750d62 0x9400d84270ac6 0x204086805f0122) (w 0xfd40c2402b807a 0xb4c0fc40638102 0x174407586be81a7 0x34c3db82eb05b2)) (q (w 0x3404057846515fa 0x1c9c53b8abb0f3a 0x9419a86ef0006 0x1ac4441810d00be) (w 0x1acc43986bd10ea 0xe040801b0ac6 0x99c66c89930839 0x230443a86b11106))) (q (q (w 0x21da069c5630d7a 0xcdc132899300c6 0x1ac4441830f01a6 0x6c2b186bd1182) (w 0xac0018081021a 0x4f2031c091007a 0x21d421d844505be 0x158c35e86b310e6)) (q (w 0x247416f87d481bb 0x220c132899301ba 0x21cc45385050d62 0x19e425d819b0d66) (w 0xcda06ec5630d76 0xc03180dd01a6 0x6c048810d061e 0xe0158081007a))))) (q (q (q (q (w 0x9c0148a090dc5 0xa645c801a804f 0xae06780c70d51 0xac24f80330d51) (w 0x10241b0403383b6 0x246145807480c7 0x9411e80030e6d 0x33c1c940d38102)) (q (w 0x31e0ed862f018e 0x88c491807d0c51 0x99435e85ad022a 0x218c2b1822d04ce) (w 0x1f60ce80b919a6 0x37601285590101 0x1f60ce807d1261 0x5bc0eb808d0065))) (q (q (w 0x1b94055805d027e 0x1a6416380af17ce 0x41418787ff0f96 0x29fc02f80250102) (w 0x29c404440338356 0x218c35e80b110ea 0x53c3ff87130ac6 0xe6a044c26701ba)) (q (w 0x1974354865310fa 0xb1c0ed80c70056 0x20421980890f96 0x37403e805f004a) (w 0xca015c14f0036 0x230412780dd029e 0x21d418b82d70b5a 0x6ac49885630d7a)))) (q (q (q (w 0x12241cb800e8067 0x19940aa808508a2 0xcc16e887b0df2 0x1aec33c8025020a) (w 0x24c418b822d141a 0x1c4c43a87ff0356 0x1af446080dd029e 0xb743ba40338ac6)) (q (w 0x24c418b822d141a 0x1c4c43a87ff0356 0x158c35e88c1029e 0x1f2c163862e810b) (w 0x2bc0198491010a 0x21d446085ad0d32 0x1ffc01585630d7a 0x94040814f0e26))) (q (q (w 0xae06e807d00be 0x2142019c52705b5 0x7d400d407d8aae 0x313c0d6402b8056) (w 0x1bd2044cbdb010b 0x8d4286408d8e12 0x16a4199801e8157 0x120405f89ab10da)) (q (w 0x31e2478362803f 0x482040c0810fb1 0x11b462f40dd8116 0x3d611881e281d7) (w 0x312085c82d0035 0xf941e340418082 0x43619981bc818b 0x334208ac295024d)))))) (q (q (q (q (q (w 0x94362412184fa 0x1ee012807a8247 0x362093c54d03e5 0x1a7c02540d9974a) (w 0x4e617b801a8097 0x6a09ec2f10035 0xc1c00d414f8612 0x5be17c801a82ab)) (q (w 0x6a0c2c2fb0035 0x50c02f401b860a 0x5160a2805e8287 0x17a0afc15f00bd) (w 0x50402f413f827e 0x51e0a3805e8283 0x17a0cdc4a300bd 0x17402f419d8942))) (q (q (w 0x30e061805e80bb 0x17a0d5c2d100bd 0x70402f41ad8386 0x7060e3805e837b) (w 0x17a067c0cf00bd 0x16c02f40c98192 0x15e02b805e80b7 0x17a0dbc1b700bd)) (q (w 0x122c02f41b5836a 0x71e220805e8387 0x17a0e4c1c900bd 0xb4c02f41b98372) (w 0x5a60b4805e83af 0x17a0b5c16b00bd 0x7242e5405f82ca 0x76e293823a82cb)))) (q (q (q (w 0x6e403a41e58a7a 0xba20dcc4990126 0x31d42cc41f3829e 0x7d6359888d0a2a) (w 0x7e62ec815500e9 0x81606480c30d29 0x88e11d84c505d1 0x25a116c1c308c5)) (q (w 0x194403a81c907ba 0x4c34a804700b6 0x4fc0a181470412 0x5940b5401381c6) (w 0x8b42f6805d038e 0x4e0718013057e 0xb9c22b85030475 0xcf447c87db0a8e))) (q (q (w 0x1c9444188870d92 0x120449c85ff10da 0x1f8428c80bf10ee 0x88c17340478aaa) (w 0x1ec2ff87db1106 0x24e439280bd1986 0x11c00987b50dd6 0xf7402b80968027)) (q (w 0x20ea023c1c9009a 0x4e009879b052e 0x1c9203dc1bd00e9 0x15543f0893913ce) (w 0x338c2b540138026 0xa5c0b2c3b9012f 0x8d62aa87e0845b 0x4c3e9822d0022))))) (q (q (q (q (w 0xd944c18366845b 0x1f4c05e822d0fb6 0x2774444422d8026 0xa5c28c83670d0a) (w 0x130c2028365046a 0x1f4c3cd822d0e4a 0xf5c3ea422d8026 0xdc407280e703be)) (q (w 0x77e1ad86851112 0x4428c83bf01de 0xd5c39285550fc2 0x1f4c3e786eb0fb6) (w 0x15aa077c22d0026 0x15543f080110772 0x3bc00987d30506 0x305422b40ef8446))) (q (q (w 0x146408e8cc2846b 0x1c9405e85550fc2 0xd1411680ef11c6 0x4e2ae80130fa6) (w 0x3be57184b3045d 0x11602280c90259 0xb6a08ec38d03b1 0x1d920ecc52705ae)) (q (w 0x50c1c740138026 0x476071811c845b 0x4c12bc5570101 0x9a62ac80808027) (w 0xb6a13ec5290a79 0xade29382a3871a 0xe1c1c0804d07c1 0xa8c26d82b8809b)))) (q (q (q (w 0x53420142b9871a 0x149c0bc42bf80de 0xb2624b87da858f 0xcba168c05702d5) (w 0x1f5a169c29b035a 0x5bc03a400f801e 0xd1404a42e7830a 0xbae1d8837e812b)) (q (w 0xafa176c3990219 0x10403a42eb85d6 0x170445b86a9030e 0x10e402785e10cd6) (w 0x10614a83ef1026 0x22ac198893d0f95 0xbc6003828f0e72 0x20f217bc29b0295))) (q (q (w 0xbe62af86bd1182 0xbee3ff87130ed9 0x21ec3c887bd04f9 0x1ffc389845108f6) (w 0x1643b6427d87a6 0x9f40ca81a302a2 0x218c63a87ff0e26 0x1ce417b87cb04ca)) (q (w 0x1af446086b105f2 0x1ae432486bb0cf2 0x1663d888130abe 0x2f6c20d8afd05f5) (w 0x1ac43d880590fc2 0x157c35e88c110ea 0x9440c182fa80b3 0x6944e08a81097a))))))) (q (q (q (q (q (q (w 0x16417887e117b6 0x16b4460887507a6 0x157c35d86790d7a 0x82c16d40599026) (w 0x1541d9822482a3 0x65668d87ca80ab 0x9f64208a2f0079 0x9f41ad80331391)) (q (w 0x221c1b5802305ae 0x1ce213ec5650d62 0xde213ec27d0056 0x6f40fc40338066) (w 0x4b60968187830e 0xaea17bc05700e9 0x6c09fc0e3027e 0xbee0aa828485f3))) (q (q (w 0x2c62131c26305cd 0x984173430183a6 0x872182c32f0607 0xbd40db81c10bae) (w 0x1594445827a843b 0x1741bf427b81be 0x54403a405d833a 0x67620c8a6082a3)) (q (w 0x126a17ac3f10f91 0xba2183c5270ab6 0xdfc02b830985ce 0x2aca189c9bf015e) (w 0x47c20b43198842 0x15c06a832f06fe 0x231417386bf0bae 0xcd60d682e905ae)))) (q (q (q (w 0x6720c5c46d0315 0x84c162419d817a 0x4f41e2400b8016 0x118c07f83aa8427) (w 0xdfc05789ee81ff 0xcf62ac8002866f 0x2ba21a4c0fd0e21 0xb7c17086b9075a)) (q (w 0xac01785631262 0xd9e0a6849886c7 0xe7419d42cb8596 0x45402480c90186) (w 0xcee03a8299077e 0x5341e0806f05d5 0x974147832485d7 0xa5465a85d886d3))) (q (q (w 0xc0e181832886f7 0x64c0d6829f065e 0x15410784e28703 0x51c0a1849d0442) (w 0x15602b837f00be 0x2460e081b70121 0x83e0c982930439 0x6d403a80e30515)) (q (w 0x38c15c41bd837a 0x4540aa837a843b 0x5560ba806f0782 0xa1406a81dd0375) (w 0xc220ddc38d0552 0xa7441d42218786 0x21ec1c1839e850b 0x2be4496847f0672))))) (q (q (q (q (w 0xd1428c83e30142 0x70c0e3800c8527 0x1dcc53184990cc2 0x5cc3b180830526) (w 0x14643b386db0ed6 0x361328175020a 0xc6c18a81d90a81 0xfb462785a104a6)) (q (w 0x1b2c44188750c92 0x21ec1c286c30d9e 0x76628c826519b2 0x178c05b80e50149) (w 0x147428a859f0f22 0x220c36483ed195e 0xf8c0ec85ff10da 0x6c03a40a584ca))) (q (q (w 0x8ec1748019049a 0x1d9c36d81730ec6 0xefc00681050a32 0xefc0ba8366801b) (w 0x3600687608037 0x1dcc256826f0525 0x10bc3b386db0ed6 0x76614c856b0a02)) (q (w 0x8541cf83f30585 0x15c413384cb0a32 0x7dc08e81090527 0x3414c856b03b2) (w 0x4c1df801b0102 0xbe417b400d8eee 0x7c200dc37f0516 0x4261e082bf067e)))) (q (q (q (w 0xbe403a411d8102 0x1ba426c41d98516 0x22343e241f7868a 0x1acc23f856d1182) (w 0x158452488690d7a 0x3428c86db0ece 0x1f7a006c00d023a 0x5d424c411d8026)) (q (w 0x277a146c28d0573 0x37419b42bf801a 0x126424d8763087e 0x14843b78463028e) (w 0x1de40c081d70b12 0x3615f800d02ea 0x1c7215fc23d0e71 0x3600687650056))) (q (q (w 0x8ec24c81cf05d1 0x10fc161c15b039f 0x92c16d42f79022 0x1f62ac807c8497) (w 0x2b22184c9ff0e45 0xd043b1838d056e 0x104c3df84cb024e 0x1d8404382990ad6)) (q (w 0x221c1a585ab0d02 0x23f436186cf0d92 0x1b6c3b385190902 0x2fc015871d077e) (w 0x95c3b2800d0f5a 0x15842b781f484af 0x1b6c3b381f5930e 0xc560e28784856f)))))) (q (q (q (q (q (w 0x1d9c00685610d7a 0x95c3bb87650db6 0x95e2ab8776801b 0x1af435988c10395) (w 0x2043e786eb0ac2 0x42408e41cb823a 0xb1c16d41098396 0xb5c0fe803502ee)) (q (w 0x5c41eb86c082ef 0x5dc12782090a8a 0x5de4e8827b03ba 0x72434a80cf06fd) (w 0xaec03a814300ae 0x5342da838d05f2 0x23a163c08301c6 0x77416d81710512))) (q (q (w 0x1afc50482d70d82 0xd6401180d5006e 0x220c37584150202 0x1ed4163879b0d62) (w 0x5dc3ed402386d6 0x16b408e86eb0046 0x1e6c07482650d7a 0x1ae432487b5058e)) (q (w 0x2122011c6b11106 0x8c0f88a49141a 0x21ac3da82c7054a 0x1af435988c1111a) (w 0x4c37585190ac2 0x42439283ef023a 0xbea011c1cb001a 0x1bac449403783d2)))) (q (q (q (w 0x8e0118109823a 0xc2c1bf81ed01e5 0x634105843f01ba 0xba424c849b028e) (w 0x20cc23182230476 0x75c0c081750b12 0x3ce545811c81bb 0x8c3f0800d01ba)) (q (w 0x7e4036804a82ef 0x1804576404b852a 0x1f4c21f804f0096 0xf8c4678565068a) (w 0x2fc0bb879b0986 0x1f8408e800d01ba 0xde4185406d8046 0x149c1048075102e))) (q (q (w 0x51c0c682030416 0x88c3e9823b05d2 0x1444419818f08c6 0x4740eb81810b12) (w 0x65c079856881bb 0x221c46080dd08b2 0x1c942b286b10d7a 0x474006808100da)) (q (w 0x1f842ac80230fc2 0x77413640238046 0x112c124830a80db 0x60415c40dd85b6) (w 0x5de66d807481e7 0xa0c145820900fe 0x15ac071808305f2 0x5cc15083bf0f92))))) (q (q (q (q (w 0x1ea441f87f30e0a 0x2cc3d7407f8a32 0x1f943fa80a48167 0x28436186f70f42) (w 0x45c1f185190b06 0x24e42b582830996 0x1fc05982a1077e 0x25c203fc175004a)) (q (w 0x1e442d883e90c72 0x2be4289851b0b2e 0xd141ad84cb03be 0x24e42b587ed0506) (w 0x214413282a1077e 0x1c4c3ff88410f62 0x203203fc02500fe 0x2cc42840a18542))) (q (q (w 0x26ac4dc87a08167 0x1b3c36488c10d02 0x45e24085190b06 0x21043d88cc51025) (w 0xa0c03f80bf022e 0x1fe05989390142 0x33644c3851d0521 0x23043588883004e)) (q (w 0x243465e888d0d7a 0x45e28c85610d66 0x32f452482f310d1 0x230466c86b3121a) (w 0x7620c6c5610d7a 0x1bfc16d41d981c6 0x16841298931075a 0xb5c16f82e10c92)))) (q (q (q (w 0xbc35c80b710f6 0x1c4c012856310c6 0x1af20f4c2650ffe 0x1c4c124c5630696) (w 0x45c3d881e90ffe 0x221c019407f80fe 0x23f436181fd0502 0x12410485190676)) (q (w 0xdc0f980750342 0xce05683bf052a 0x12401982ad0fd9 0x2bc0f9820900ea) (w 0x24e42068037022a 0x2414a80ad077e 0xde28c818c8067 0x158c358865b18e6))) (q (q (w 0xc1c03841178066 0x1154458407183da 0x1c43de84d3031b 0x239c137846510f6) (w 0x204c1a28537135e 0x1ffc38983e306ca 0x192435988730d62 0x1af44608cd90d72)) (q (w 0x1aa2038c0090ac6 0x11457680a7073a 0x5d414a843f009e 0x1c6019817500e2) (w 0x1af43ff87130629 0x45c03880330ac6 0x292038c08100fe 0xafc28c8173003e)))))))) (q (q (q (q (q (q (w 0x9439086d30e4e 0x1f2203fc3110102 0x26e410a867d0376 0x20ec1d3840d068a) (w 0xafc05682970a32 0x65c39140a5804a 0x1464359888d10d6 0x1fc05280250ac6)) (q (w 0x9403882bf0622 0x63447340718102 0xd8c26b87bd09a6 0xfb443d85a104a6) (w 0x9941a58cd9189e 0x21d4358888307c6 0x1fe2b186bd1182 0x4fc0ec8209008d))) (q (q (w 0x28611a80a0808f 0x5d424c846514d1 0x2942408a48814b 0x2cc04085190852) (w 0x1c420280090142 0x1af41a5828c814b 0x1ffc38984290ac6 0x29420280090f62)) (q (w 0x101400480a10166 0x286006802300e2 0x24c0e181c718a1 0x5cc00f87c90582) (w 0xee436987270e42 0x9415f85190e6e 0xa5c04b401f8102 0x9439b83b9003e)))) (q (q (q (w 0x1b4c01b401f8102 0x1c400f82bf004a 0x8c0408025001a 0x2ccc18f401f8142) (w 0xba201bc04f087e 0x51c0a0823b16ea 0x14842aa87f108c6 0x1c60eb81810b12)) (q (w 0x2fc41f8cc505ed 0xcc03885550f5e 0xb0a019c025047a 0x8f42aa80330852) (w 0x50c33d4033804a 0xdfc0b4861b00b6 0x60405782d70f86 0xbc11981d702ea))) (q (q (w 0x1ea43f989ab132e 0x1af44608025047a 0x15843588883004e 0x6044578cbc80e3) (w 0x23044d5807f03ae 0x1584359890d0d7a 0x604159837e80ff 0x2d3405781d702ea)) (q (w 0x3ca04bc7a1135e 0x1e7404b843f062a 0x21cc013807100fe 0x1ac435e86b31106) (w 0x1c6012823d0ac2 0xca03fc435018d 0x8c040801f00e2 0x1e743c24071801a))))) (q (q (q (q (w 0x15844cb86bd0dc6 0x73c16b8181017e 0x8f4038842905d2 0x8c0408033004a) (w 0x182a038c00d003e 0x2a405780c907f6 0x15c168839d06fe 0x7cc0fc804b0092)) (q (w 0xa540eb81750302 0xa8a025c0090ac6 0x1e417e838d0692 0xa5402580bf13de) (w 0x9411e803300e2 0x3400f80230102 0x155c05680b2803f 0x7241bf4033803e))) (q (q (w 0x1c62ab87368097 0xce00f85590065 0xcc00f83c103f5 0x11c07182ea812f) (w 0x5d401782d7032a 0x9cc00f8033001a 0x92401187ff0e26 0x8c04b87130ffe)) (q (w 0x16dc20140478066 0x29a419f854b08ca 0xcc04bc1f1130e 0x13aa050c01f0782) (w 0x3c445b40a58376 0x1f2c17e82a9022a 0x2da416b89a1034e 0x1af443a88c10f0a)))) (q (q (q (w 0xa543ff87130ac2 0xfbc05087b102aa 0x11c019801f0782 0x12a006c023001a) (w 0x183c07181d900ae 0xc22023c14d0e46 0x1b4c44980470556 0x7c019800d0e72)) (q (w 0x7c2ac80230056 0x341c08776801b 0x1754091401f8e3a 0x1f243b98771017a) (w 0x2042011c00d07e2 0x12641dc87c7068a 0x1814232889710f2 0x2f44bb881d0c0e))) (q (q (w 0x109411040338ee2 0x14640118033008f 0x3408c83f10f92 0x1dda00fc01f0ef2) (w 0x3400f8761041e 0x3408c82ca803f 0x3408c88008047 0xc1411b4033829a)) (q (w 0x64c0118033054e 0xa4011c00d0232 0xbd200fc00d003e 0x146424080bf103a) (w 0x1d82019c00d0ee2 0xcc3bc404b8052 0x7e3bb8557003e 0x35406f8101107d)))))) (q (q (q (w 0x4f465589d08067 0x93c1de40a185ae 0xdfc08f81b8814f 0x175c19780a980ae) (w 0x4640c282e702de 0x1c7453282e90326 0x9cc011801f0ee2 0x1de400f82b7001a)) (q (w 0x8c025800c8047 0x2ce153832c8047 0x2ce05982d5104d 0x146409e85dd0ec5) (w 0x21ac3b140c7801a 0x223432480a70166 0x15742b086b30d72 0x31c0148519020a))) (w 0x7e011801f001a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,116556353511489),(2,222655533957126),(3,106115154387097),(4,100616656592982),(5,56826376494402245663752325),(6,1572960),(7,119860459208856),(8,68725986992201),(9,16711680064),(10,1135023667753058401),(11,855731211824463879),(12,110511187435616),(13,8117414171977224192028),(14,1121496923871846502),(15,138549740413024),(18,5704785945),(19,20805238791),(20,1581239),(21,532505),(22,136355079848039),(23,4464409339151407046662),(24,14362927207),(25,74961259669567144634556439),(27,4340933362694553271907302096707680),(28,145137145610249),(29,145140366835721),(30,1135023662450876481),(31,1391671664190234644),(32,5111694642425684496291176681275464),(34,65289410679057909309022236),(35,118210990448736),(37,12953387062),(38,574469467749852551992032174177),(42,41874982203582802697944337751825195036),(43,9731940380),(44,623982232326370399802882793501),(45,9463439388),(46,7859236316688711581724),(47,6936696432327499284508),(49,1468229559991722007),(50,139103053348892),(51,1823983139865886726),(52,7933005268139209949286),(53,1062952877495033989),(54,1396207697396932627),(55,117108257234972),(56,117108189888536),(57,19042721724464279735894022),(58,11678236816),(60,12482723869),(61,783714856452956188),(62,14295203960),(63,1139547059999391840),(64,14228652116),(65,12550692892),(66,119695462494940364082905094),(67,107606942294672655704989716),(68,14611262511589399912454),(70,4237577169921814807869888438995100078902067206),(71,1044936279962468510),(72,869298094726193180),(73,120960775757920),(74,37782068138248752974766086),(75,118761551011961),(80,93698872323599718291005465),(81,37728936114918501432308094380131968249271542816791),(82,1022595903326066848467939680329),(84,4462595634177378141026070358130716),(85,499935845407670278),(86,16644497528),(93,3579051196402100281352),(97,84122639949852),(98,1531277205727518788),(100,84122639835164),(101,83023127625783),(102,111231506067669249169719313),(103,117107988668444),(104,954848343355465860),(105,1139547059394904129),(108,846781817947980025184742031385),(110,589324143315577887414889463910),(113,12685107228),(116,1657495094422855727),(117,106115556671516),(118,14295687288),(119,500913590835740121652489754346721986609158),(122,161635054739495),(123,64986551989824697419333728),(124,106115624296602),(125,111231506067669253196292113),(126,16040444007),(127,66499000721093322410754150),(128,118211795402848),(129,534854781291855228594036088977),(131,1139516820946231456),(132,105561505398813),(133,1121514517266096281),(134,3911115113777477517381),(136,33618329207291177740846727076299375950066176131078),(141,7859218280298627268741),(142,12885884992),(144,14500536994108237340694),(146,1531292598890307604),(147,886396201104507686614991388678),(148,1022603761233074248283201134630),(150,534845714311256075135752405020),(153,32039338422156889927409670),(154,52174673550995853869588918259100794909),(155,28682973269609710580374689862505882422717125361670),(156,12953575607),(157,3099395317541934088198),(158,12953575611),(160,120407194820636),(161,102814740275228),(162,120406926319644),(164,1860045475479511090),(165,106115422945433),(166,121510329843740),(167,12819292319),(168,104464209018982),(173,1139547059998621792),(174,32039855016564846755987462),(175,88521089064988),(176,10000212023),(177,15385719582234117840925),(178,1121514517064654944),(179,299610808393405612936837365766),(180,8117414157133414563868),(181,8117414157133414498332),(182,4464503913093844582425),(183,12953575599),(187,55617081739906142835032217),(188,111225234174666047389679622),(189,100067035111527),(190,47189460020233977692045471894854565894),(192,139103052759068),(194,12953575583),(195,4381456091637809803543630306148380),(196,227057540292667),(197,139101174309017),(199,544994934244581401),(201,12953559068),(202,9297996782744185086015),(205,139103053651996),(206,3394592769463074103302),(208,65288783422201560281784416),(213,139101174472732),(214,106113677860892),(215,58487999441028387660691685199998812166),(216,1860047676180676658),(217,3099395317541934071817),(218,88521357598748),(219,106113677910044),(221,124828490786256973323755593),(222,102815142977564),(223,106113677910112),(224,106113677795356),(226,63),(227,121509792972828),(229,116561118470208),(232,106113677860960),(233,106113677795424),(234,8560118009301034016901),(235,16980090908),(236,12550537244),(237,111),(239,267426181535613531009852039174),(240,136902151200921),(241,161635054764071),(242,24696946768),(243,477902286077393015659140702360),(245,8117553799512282546328),(246,100616656707686),(247,1657456061760413769),(248,8389599300),(250,563016478304215046),(251,881516070650760089830098018310),(257,128106594902118),(258,7084279391566741110812),(260,11879653534),(261,16040452198),(262,12550791339),(264,267919560966075856361595249052916662120921392855777286),(265,986394433884217372),(267,977365239832690760),(268,3383611),(269,103365905563788),(270,102816618962972),(271,129754184630412),(273,103),(274,129754989985932),(276,102763159162155422491811846),(277,121510733455388),(278,7564007332422079250460),(279,202317387923503),(281,4464409339151205720070),(283,74960522115106756227235992),(284,170431751839791),(285,238),(286,139098422247448),(287,954831848600248385),(288,131403519107230),(289,255045269985471697525168979990),(290,31133455808772301266624559),(292,4464409339150937071622),(293,12752117927),(298,2361403943107344596998),(299,14295564408),(300,139101174423705),(301,16643981366),(302,12953460905),(303,11879653521),(304,12953460881),(305,106115691323561),(308,16980115540),(310,1396146123604926483),(314,11437733509854981972018),(317,4464503909245218242585),(318,623959260964815701984118579263),(319,299612621782180087369815949318),(321,136904835407974),(322,1121506821087240288),(323,6491133673552321699333059004055558),(325,12617998511),(329,68726389645371),(337,15973441719),(340,102816686727318),(346,1414197357163397146),(351,83571205996568),(354,846770199776706700),(356,7859218304485332533312),(358,8117436675131551416348),(359,980545228758551464767121391622),(360,8117414157133414539292),(361,7121289985950198472732),(365,1949886),(366,1441205211435065375),(370,14610105065593773359110),(371,12953575568),(372,190),(374,3911115113777813061701),(375,1121506821087109222),(376,6247675480516162206715435662712861),(380,12550660124),(383,131404995551334),(384,7121289990348244918368),(385,869298094524997792),(390,139103053766684),(393,4462608014483948675031802898456604),(396,106396909544308964086505501),(405,4612172460517820334109),(408,1261061223924047894),(410,6288091736945924991895338379304988),(412,445905846233350150),(414,139096341880897),(421,15975177641145697280006),(422,11806672865242187784210),(424,111229993817512311543562348),(425,116561924391109),(426,4612068861782800965657),(427,3210116314929654079494),(430,179226167279687),(431,179227241021511),(432,179227241136199),(436,7121298999747462635680),(438,7933005268139209703493),(440,3984960637417495797830),(441,7121289985950198472800),(442,102262701793305),(443,31240779576294896357594730546780128741950580981766),(444,1612389283255345262),(446,911156512862936786423200743430),(447,8117414157133011845148),(448,136902150922268),(449,1783494180170465346),(452,4612231007313043349510),(453,56629211357231),(454,12819325111),(455,112710814679172),(456,1657469805655162889),(458,8781618563517892575334),(463,4612235516962132344882),(466,13504620004452879335470),(467,954873082366459969),(474,1603340847549227085),(479,136903761535072),(480,119311307055200),(482,986392784616775708),(484,1531277205459083293),(486,102766701243288189991034909),(490,15973490875),(493,4103802677308121069465999679572449440995409926),(494,114912455172192),(507,1657393388859236400),(521,136904834859080),(522,118211795796064),(524,12581071318170430808070),(527,119311441764448),(528,170430678097951),(530,119311441666144),(532,119311441272928),(536,3173137247942276734994),(546,14462684238689358585862),(547,9150562459341049495649),(548,614083851607424051560550899808),(550,9150562458240732561505),(552,1585320401255923744),(566,16980123837),(573,1585320400316006429),(577,8560081976655321563238),(579,7416383844085530763366),(582,108202661267640097993932806),(589,120960239009888),(599,1576312102422495262),(608,4612172441275964211226),(609,864775246866546742),(612,544994935049887792),(615,196819762864198),(616,563016480384589849),(621,16040419431),(626,436896998315483165),(627,3210116313280386637832),(629,855785096552456294),(631,905324141758062694),(643,563016481123344469),(645,563003284634738717),(647,139098422444056),(650,25502392427),(656,16980484301),(662,486435493564080148),(663,1648378493627318318),(701,208915598762076),(707,1441205211434975261),(712,64382716314351885700243604),(713,66524413141017),(714,213859440934918),(715,216058464190470),(718,220456510701574),(720,1783450743219552262),(721,224854557212678),(722,869295894495019144),(725,3449173),(726,3547417),(729,3252489),(730,103366643867823),(734,1765436344710070278),(737,1878068121400131634),(740,25389877308238927444983814),(742,3252501),(747,12953460894),(749,382833458264875016),(755,3514653),(756,3547421),(758,8043699256027015110720),(760,3252519),(763,68623869939409741106762861032690024454),(765,161631833538599),(766,1139516821349007529),(769,37782916796572980434419744),(772,1044936279962296453),(775,7858997604461138116632),(776,3547447),(778,3416379),(780,1117009266021957653),(788,19042721724462630468452358),(789,2435217940999611539472),(794,3252551),(800,3514697),(801,1769972933713297474),(803,436899745752399889),(804,3481969),(807,1139547061073166456),(808,846779546028286092),(813,3383639),(816,92369849565316),(821,828762948495548552),(827,106396909544312812645834783),(828,3514721),(831,963863239258193974),(832,3449189),(840,940872212884415595289923567662),(849,1116981777828708472),(850,2535568624824347347112648862203910),(851,729666712316706840),(852,1134996176338190460),(854,1783634368037396546),(858,119860996178004),(859,76170222661923889081917513),(863,170428463505430),(864,19345137664821423367127046),(867,477429394827739142),(872,62870636635070970534658181),(878,106114751733918),(880,106114550341785),(888,63140865341164277717481730080164151302),(892,93089723287726253324500998),(893,34088551628820),(900,7707625161601091249870353375412230),(901,37782916652445147303510038),(904,855784545856987238),(906,15053020599040051159106),(951,14631403688),(962,15975177641146167042054),(968,3911115109378759475206),(978,119860459126838),(990,217710617903170),(991,13135613054937746481172),(996,12483231802),(1002,2435177399806402363398),(1026,124836238977180750427209734),(1036,118761685852262),(1037,812144282852926846823484170310),(1038,563009333223710740),(1042,1121506819946389657),(1049,1139541012483932224),(1054,169328481902617),(1058,7859218291844036264069),(1059,767566651718223351593166061593),(1062,391847256132919321),(1068,1612345298024587311),(1072,3416373),(1073,8120582164),(1076,68727665008748),(1077,208915598770235),(1078,3449141),(1079,1878060424416108612),(1080,116558433329173),(1081,3416405),(1082,3547457),(1083,20669980692),(1084,3481957),(1085,218257487446022),(1089,3383607),(1091,3383655),(1094,3416445),(1098,20670013460),(1099,3514709),(1107,186923151433747),(1108,767606847874486693312988381202),(1120,3547445),(1124,128106528039079),(1125,12986944728738130567197),(1128,76171514163677233965932569),(1130,4612172457769041264672),(1133,2287643980713353723924),(1138,977391630326628436),(1139,544986138285875268),(1146,4464548961735374250004),(1148,14020088513050138288157),(1149,8560194574893215719577),(1152,1531271707766587412),(1153,85838345315523856779345932),(1154,544988887400448032),(1158,3416421),(1159,4058770141606411108425),(1164,31133308234820811571667012),(1167,3984938116670110089284),(1180,136902687924377),(1198,29319919496391667547873300),(1207,229253879201817),(1211,169330495414297),(1212,1657384043010334737),(1213,16979918968),(1219,8389607545),(1223,869298094726373530),(1227,8120623124),(1229,4464548945240216772628),(1230,12483649703),(1233,6174711827),(1237,169330495381533),(1238,3579082728199514390536),(1240,1531277205324767261),(1244,1603340847884705865),(1252,196819964190790),(1254,436895897998598173),(1256,11437373172956055093273),(1259,37783433354947741056475161),(1260,207264116547604),(1261,1477234008990973960),(1269,9187383881097264046233),(1278,4612235510914080219156),(1279,8389599291),(1284,170427993604118),(1287,292768064330842144),(1292,14021128846213328371780),(1293,414377900465676308),(1297,1711436585126076501),(1298,68727597703253),(1300,1540284404982276166),(1317,9187383865151862284436),(1322,20670750770),(1328,1531274456680013844),(1332,8389599324),(1337,1044931881915711527),(1338,309521885674819531262147313684),(1344,1441205211435089949),(1347,1585320401322614801),(1349,66526158184477),(1373,186923151433795),(1374,1711436586065502285),(1375,10330613560679854186504),(1377,85837312243812533516058644),(1381,563003285574426653),(1382,1396148323769114649),(1384,96725650673923516201844767),(1386,1585320401322631191),(1387,3539065),(1388,186922681532435),(1391,202317387407369),(1400,1967628966458137380985054450286598),(1404,5704810515),(1406,1441205211435032607),(1412,8560194579841018044569),(1416,382840056878145558),(1424,3579051192005463244829),(1435,1585320401457192992),(1439,12101528030949210136584),(1441,68727664672816),(1451,12483739699),(1461,1711436585126076507),(1476,3136239260594954567709),(1478,292766415063269396),(1482,208915598680141),(1487,680079281820721172),(1488,1531274456545304595),(1494,1531277205324800020),(1496,138555109081197),(1503,10256772556582583205911),(1514,391859900986613785),(1515,1842008533156143110),(1517,175928370536465),(1524,1585320401457225760),(1539,1139532215987372060),(1547,1261090917985812505),(1548,1139547059998621724),(1552,57430765657765662059315344),(1573,16711483476),(1575,175926222970927),(1576,119860458881048),(1582,1139532214645030940),(1594,8120410131),(1611,574469468045000457171451945096),(1618,1044931881915957257),(1630,23891640387),(1634,391859901724811284),(1644,20670226451),(1651,391859901724811293),(1655,279253415413096470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2185368 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8e06a8101106d 0xb3200fc01f0ef1 0x2bc097815308ca 0x223444a82b10b02) (w 0x29e2b888610c2a 0x1fec38780951021 0x40c1e083bf106a 0xa6c0814095806e)) (q (w 0xd141aa81928167 0xa1441783011016 0x20fc3d48557053a 0x18344e887a6818f) (w 0x64c5ab80a713ae 0x155c14e85190602 0x15c417381d305ae 0x1c82053c13d0f92))) (q (q (w 0x1ccc398872b198a 0x155c0c9809510e2 0x74c0c28165050a 0x1f2414e82e70602) (w 0x29c06340d5827a 0x354173829d02ca 0x74c1df80b2814f 0xa405382e8818f)) (q (w 0x105446485a4814f 0x1a040438835040e 0x11942c086c90b56 0x3dc04980af1762) (w 0x1f242b8816f0852 0x1b74024829b027a 0xb9c00c8811030a 0x66006801f014e)))) (q (q (q (w 0x6404a81930019 0x2b439b829b06e6 0x7c0c286dd014e 0x4f43e482e703a6) (w 0x8c409b4019801a 0x9dc1578125157a 0x183410c88970d92 0x17fc303886d01b6)) (q (w 0x25dc588896f15f2 0x1fec41a8619068a 0x41413585710e1e 0x107c0a68092810f) (w 0x1dc0238811010e 0x8c428b8134808f 0x9dc15788f9157a 0x20d444182190d92))) (q (q (w 0x20f401985ff10da 0x1fec023803399de 0x11e12d826b0ae2 0x9ac2b887fb0065) (w 0x29c02340338f92 0x4bc0b440478f92 0x20d405782b1029a 0x21345ea86fb0c2a)) (q (w 0xb5c18e80a10c1a 0x9ac2b882e703a6 0x96c06f813d0f92 0xc040198192810f) (w 0x64023883f010e 0x96c16b813d05ce 0xba400f800d014e 0xc9c0df82408033))))) (q (q (q (q (w 0x27fc03c40338652 0x74c1e080b2808f 0x2561e581e4810f 0x126c0e385230449) (w 0x192404a80a180ae 0x1b7428c85610d72 0x614173819303a6 0x256006801f0032)) (q (w 0x3409e80470031 0x1ada00cc2e9012a 0x20dc09c82e7018e 0x59414288130aae) (w 0x1ada023c851053a 0xa7412e832d03a2 0x155c41b82851026 0x11c428829d02ca))) (q (q (w 0x8a401140478052 0x1acc441887304f2 0xf742b288130d62 0x1c4c0b688410142) (w 0xa6c39c80470ffe 0xb5c00c801f04ca 0xc8418e832305ce 0x11c09e8375001a)) (q (w 0x3400f829b0e72 0x643d882e90032 0xb9c07583008047 0x204c6738836812b) (w 0x213415f8037010e 0xde0e987b11082 0x10a407b80cb0341 0x21c1ba8738810f)))) (q (q (q (w 0x4f416b87b1006e 0xb9c023818502de 0x7c00c8023012a 0x3401482e9001a) (w 0x2a200fc97b0033 0x2a2c3b840238302 0xb9c011804b0ab2 0x7c18e832302de)) (q (w 0x1574153800d0032 0x3401482e9003e 0x24c224849a803f 0x8c14e807e8047) (w 0xa6c14e82e70646 0x56a011c2e90ab2 0xa740c080790b26 0xba409e829b047a))) (q (q (w 0xb44068837e806f 0x204401f89aa808f 0x2e42c987af106a 0x22c005804700f2) (w 0x24c24d8511084a 0x5bc19180370b12 0xba409e818505ce 0xa7423685590046)) (q (w 0x7c14d823d051e 0xcba00fc019001a 0xb9c0e9801f04c2 0xcc16d4023801a) (w 0x11b400f800d0046 0x842006c00d0032 0x221c324867901d2 0x1b2c36688830cb6)))))) (q (q (q (q (q (w 0x288c32389a30d86 0x14643b0836b08ea 0x1d9c36d80150ef2 0xa1a00cc00d038a) (w 0xb8436788751182 0x14643b08a2305be 0x7e3b386db0ef2 0x6604080190025)) (q (w 0x643b2803d0eed 0x129c3de4019801a 0x11404186608047 0xaa43b980f11596) (w 0xce22182990216 0x1d8a01bccd90699 0x21d446080370066 0x5428c85830d9e))) (q (q (w 0xce006877908ea 0x1c7401980030159 0x643b28081001a 0x146400f86028033) (w 0x6443b287790102 0x232c0de401f801a 0x9443b186290306 0x235401b8bdb062e)) (q (w 0x9cc23a86db0322 0x19e436788c110ea 0x3428c8a230d9a 0x1d9438e801f0ef2) (w 0x1dba00cc0810032 0x7e03781bd00ba 0x172404f809d0bed 0x23045688bdb04e2)))) (q (q (q (w 0x1b0c367821910ea 0xce133857110d6 0x6200fc0e3003d 0x2234046403784ae) (w 0x15b423c82e110ea 0xbc35e86b30ade 0xfe2b0898714d2 0x1163b087670db6)) (q (w 0xe3407183c5003d 0x1ab4402886a803f 0x1b6c3b38388808f 0x1e400f876280f3) (w 0x6401b81f5008a 0x1de438e86db0ece 0x286200cc765001a 0x2dac25f857b05da))) (q (q (w 0x640158764803f 0x6e0de801a8033 0x20c102803798ba 0x30642c4404583ae) (w 0x1fe1c683c480f3 0x62043c5210edd 0xc006408b92f6 0x642ac808b0eca)) (q (w 0x1f84512811c8033 0x2361e981e48117 0x15c11585ed0435 0x76400d805d04be) (w 0x21ac3da80e3037a 0x4742b086b3111a 0x424392806f0a32 0x22e04580810fc2))))) (q (q (q (q (w 0x1ed4023c571008d 0x1ac43f087cf0dd6 0x1acc44686bd1182 0x192428c808c8127) (w 0x3408e85610d72 0x6641be8544811b 0x43400f83d10352 0x14645b58a190af6)) (q (w 0x149c0b88178803f 0xb5c0ee82db011e 0x474375816d04f6 0x23e3cd82030592) (w 0x132c26c85150219 0xa9413280e9011e 0x220c08280130f36 0x1f4c28c8b6b0d62))) (q (q (w 0x1ae4324801f08f2 0x243444686bb0cf2 0x4741f785610d66 0x97c24340138dd6) (w 0x149c0ec80fd06f2 0x1f4c00982a30b6a 0x24c44380e3011a 0x72c26885610d62)) (q (w 0x4743f080190116 0x1ac1c74013801a 0x20943d0401f8286 0xbe4104406b84b6) (w 0x9c43d808500d6 0xe3410e87108117 0x18241c7408b8116 0xaec0ec800f0286)))) (q (q (q (w 0x1c841c6807f052e 0xe9c43d84fd010a 0x336404586d30e6e 0x21d436188830022) (w 0x1a0465e86cf1182 0x1b2c32489790d92 0x20c28c80811446 0x874275408d81c6)) (q (w 0x21ec167408f871a 0x13bc369409385ba 0xa4c04980270dee 0x1b0c441801119b2) (w 0x32f436788c110ea 0x19244bc86c90d02 0x1f2428c8a230d96 0x21ea046c081011a))) (q (q (w 0x2a0466c82d7002e 0x240c02985b91356 0x69405f83c90f7e 0x192465e8979011a) (w 0x23042f485ab0d02 0x1b3c36486cb10ea 0x146404084751446 0x2dac5ca8708802f)) (q (w 0x1a0443a86c915fa 0x38438540538d0e 0x190c384887b088a 0x2e5435685150de2) (w 0x94c128851916d6 0xb40218200811b 0x2640ee81e30d46 0x21dc2f8887b04da))))))) (q (q (q (q (q (q (w 0x220c43a88c1010a 0x94c04686c30d9e 0x1464352824f04a2 0x1c3c3fd83d306d6) (w 0x34041855704b6 0xcc2ab870e805b 0x1f2443586c30312 0x3428c83ef005a)) (q (w 0x38c037801a805b 0x1a8c02d811a812b 0x21d45ed808b0132 0x160c36186cf1106) (w 0x2044027809508ca 0x6404185570ff6 0x1bc009800d0a32 0x62401380328117))) (q (q (w 0x1f2443586c31106 0xb428c83ef0116 0x64009800d002e 0x3400c801701da) (w 0x15bc321402d8026 0x6c42658343073e 0x1a5c04f81e3074a 0x19c2f8887b04da)) (q (w 0x214138853d0b7a 0x21d4460864915fa 0x1b0c36786cb1106 0x944129808d00a6) (w 0xf4c28c82650d4a 0x19e14b808e80a7 0x264201834f0d4d 0x2e5428a879108ca)))) (q (q (q (w 0x1c9c28c8b6b0b06 0x16c422408b8da6 0x21443d80990d4e 0x22c367887517b6) (w 0x1c84029872b086e 0x1f24307808300ce 0x1c9c36987370066 0x6400b83ef005a)) (q (w 0xb6009800d0a32 0x3b403580270695 0x220c195824f0a16 0x1a0465e86cf0d86) (w 0x146423e85830d92 0x4c00b802d00e2 0x21200bc00d0032 0x19fa016cbdb10f6))) (q (q (w 0xe43488053167e 0x2f6c128853d0002 0x192426483d30182 0x173443a888d0c82) (w 0x108c08688630b66 0x1af435986bb0d72 0xccc2a5856d0706 0x25c23c847d08d2)) (q (w 0x29a40f888690ac2 0x628c8a25047e 0xe628c85070101 0x192408681ef0545) (w 0x15b423c87210e46 0xfc01986b90ade 0x15840f8886914d2 0x1b4c393851903ea))))) (q (q (q (q (w 0x5c000803907de 0x6009800d0032 0x21dc43d806d03fd 0x76200bc8c10c22) (w 0x1aa406181bd00aa 0x18a019c08301c6 0x1afc1b784b90c6a 0x183431d8675010a)) (q (w 0xd1443786470c46 0x5c044403987a6 0xce426c401790ea 0x119c23980170d0e) (w 0x75401981950072 0x2be413987ff0e26 0x11cc19c4017868a 0x243443780c509b2))) (q (q (w 0x93c2a2869d10e6 0xd141e98af9002e 0x2e7c3e440178e26 0x6d417c80af0256) (w 0x110c47d82091496 0xce42882a1009e 0x1964062887b0f79 0x21d4016403f868a)) (q (w 0xd1400b8af9007e 0x1c4c14180331026 0x5e42882a10ffe 0x19f426e88831151) (w 0x26e41b881df121e 0x21d4044402d84ca 0x16742e9802d007e 0xd141e98af910f6)))) (q (q (q (w 0x204c27e8032805b 0x1ffc3898017005a 0x209200bc8510e72 0x27345908813049e) (w 0x214439c8265002e 0xdc443d8022802f 0xf4c1ad8af91232 0x4b2011c3e3068a)) (q (w 0x13f422189eb192e 0xc40118813009e 0x1ffc389800d003a 0x101404088510542) (w 0x6400087390012 0x2f6c0398586803b 0x196431184a90f0a 0xf24272816312ba))) (q (q (w 0x10141f1801d017e 0x1ffc38987b10012 0x400680190e72 0x20400b80810026) (w 0x4c0008019001a 0x26c2fd8242802f 0x168404985f1013e 0x23045ed82dd04e2)) (q (w 0x7613384cb10ea 0x1f2c25e80a50ce5 0x745ed82d715e2 0x1ffc38988750f0a) (w 0x9141ad87b1034a 0x5a011c3d30996 0x5e00088510aae 0x3400b803d0025)))))) (q (q (q (q (q (w 0x841a78812805b 0x78c02d804304fa 0x17c404c826d0d52 0x1f2c2d085c90106) (w 0xbc6278afd17b6 0x1c4c03789970466 0x220c1f787390ffe 0x158c35e88750d62)) (q (w 0xbe3ff87130492 0x9340a7820902ed 0xa540f6823b05d2 0x6ec00e87ca8067) (w 0x1c4c1e9835b048a 0x7626587b10ffe 0x10e402781870b21 0x1bc019801d1026))) (q (q (w 0x158c35e86b1052a 0x1f2a00ec7b10012 0x9fc01880230082 0x21d400e803317b6) (w 0x2420285630d7a 0x1c4c01787b1052a 0x5c01687390ffe 0x4c00c800d0002)) (q (w 0xe42000c0130056 0x21ec2ca87bd0b5e 0xd1456c80c513b6 0x4e1a3886e8013) (w 0x5243c887bd0e2a 0x22a40bf8bbf1452 0x196c4418a0904ee 0x16742e985a304ca)))) (q (q (q (w 0xabc2ba87bc802f 0x78c07a80e905c6 0x18dc2f9835f002e 0x336443d85a3000a) (w 0x2435882191106 0x192435e88c104ca 0x21cc35d86410d72 0x1143da855f0d66)) (q (w 0x1bac3e7811d0e4a 0xffc1b687da802f 0x5c23b83c9017e 0x1ae432480090fa6) (w 0x1acc43986bb0c82 0x1f3c08e87250abe 0x75c01b40178dd6 0x116c2ba82b4803b))) (q (q (w 0x1c5433b81af095e 0xd744e484cf0156 0x1aec33c82191106 0x1ac444384cb10b2) (w 0x168c31b887b0cda 0x157c35e88c119b2 0x15d40ae88e68047 0xf8c0a485c30e2a)) (q (w 0x1ed466c85a30046 0x99400486b1003a 0x1ae432486bd1182 0x1acc43986bb0c82) (w 0x1bac3e7811d0abe 0x58400b84cb0e4a 0x12341ff401d823a 0x7423b80bf07f2))))) (q (q (q (q (w 0x221c3e786eb002e 0x157c35988730d62 0x11cc0094017823a 0x336443d87910f7a) (w 0x1af446087cf0dd6 0x170c2ba86b10292 0x157c35984cb04ce 0x13bc02287b5023a)) (q (w 0xf8c1e480090fa6 0x192400b879b0986 0x1aec35c88730c82 0x64392855f0d66) (w 0x4743e786eb0002 0x266c0884013801a 0x16b43588883017a 0x192435988730d7a))) (q (q (w 0x3a00bc5610d72 0x76415d8833003e 0x75c041838d00fe 0x3c4bb87b4801f) (w 0x158435e88c1020a 0x1f3c08e80170f36 0x2b54218400f8dd6 0x11dc1e483311742)) (q (w 0x21cc33c8017001e 0x1af435986bb0b5a 0x4743e786eb0ac2 0x3400080190026) (w 0x6c2007c00104d2 0xf6c2978a09080e 0x3a42a2853d03c6 0x4e1e9865b1106)))) (q (q (q (w 0x1ef436385750b85 0x76289851b09a6 0x68c1d2847b0275 0x9dc07382e502f2) (w 0x3a400981e31412 0x1434985f3003a 0x1ac44418c7510f6 0x19e432086b3121a)) (q (w 0x158c35c86490d76 0x2e40b3400584ce 0x204440c883e8027 0x32406186a2803b) (w 0x75c0418c190036 0x91c1ca83528037 0xb140058021133a 0x247a005c05b0086))) (q (q (w 0x165c319833906c2 0x11cc2968345016e 0x20441a283d30072 0xb6438787fb00d2) (w 0x324005401f907e 0x20fc2318141003e 0x2e22787c9001a 0x283c104820314e5)) (q (w 0x840c881b506a6 0x32402d804306fe 0x860a48790803f 0x11cc19c84d90cfa) (w 0xb641a2803915f2 0x5040b4402384ca 0x82c03d402b836a 0x1a8c0a280dd02d2)))))))) (q (q (q (q (q (q (q (w 0x75c01582090906 0x13c60c864f0036 0x11cc010402b8406 0x2e3450d85ff01ca) (w 0x1c3c3fd80af112a 0x2042010c26507c6 0x7c010802b0046 0x113c005840507c6)) (q (w 0x1444290864f1832 0x2040eb8273001a 0x1f2416c870f0ff6 0x400c85550036) (w 0x75c2aa8079001e 0x1554069400b8002 0x2e000800f0016 0x2434437847303ed))) (q (q (w 0x664398345018a 0x3c00680030015 0xe11180010ab2 0xf244d883cd0039) (w 0xd2c32c82690aaa 0x42aa87fb0e1e 0x2e007800d0006 0x21e401387bf02f9)) (q (w 0x94c44185e7112e 0x2c842ff86070c0a 0x11dc05f8b891356 0x9a413281a504e6) (w 0xc000800b0716 0x143a001c00f001a 0xc2ac8081004a 0x419e800f0002)))) (q (q (q (w 0x96a001c00f001a 0x34001833d0aaa 0xb4a000c00f0002 0xa6c0d5832904c6) (w 0xfdc4284003835a 0x4842de400b9022 0x704173400f8d82 0x1dda00dc327065e)) (q (w 0x5200ec29b053e 0x4006855705de 0x7e1a883d4802b 0x861c080030eed) (w 0x214412e829d0035 0x139a011c1930ef2 0x1341ac82ff194a 0x111c20c8901067e))) (q (q (w 0x148432780ff107e 0x96c3878c190b12 0x2b430c8737106a 0x155411d87770406) (w 0x16240f5864e804b 0x11341ab883f1832 0x1cdc12e80251022 0x96c05688350eee)) (q (w 0x8411185550e1e 0x40c9800d0046 0x11cc0a483768043 0xb9c18983e300ee) (w 0xcd43b182e90ee6 0x144404380e90426 0x220c0d681930b12 0x99400486b10cb6))))) (q (q (q (q (w 0x1acc43982590ec2 0x1aec32086b90c92 0x1b6c3b381050ac2 0x1dc411180650006) (w 0xe000800d0006 0x136c17380570435 0x9740c9823b05d2 0x1c7400b804a8013)) (q (w 0x243b386db0ee2 0x2600680030002 0xb5c0bc80e70d7d 0x3a411d82e90a4e) (w 0x6439580ff0e66 0x192418786d318a2 0x64c2c485210a22 0x8e01380168033))) (q (q (w 0x1ac444186b90032 0x64c2c48511197a 0x662b286b3121a 0x364530814901dd) (w 0x2d5c07f87a907c6 0x84c5d687a10f32 0x1e9405e818f01f6 0x32f400c87210dc6)) (q (w 0x64c2c485110a42 0x1af42d686b10cb6 0x243435c864910e6 0x314200cc5650d66) (w 0xc3435888830046 0x642328abb0336 0xa42b286b310e6 0x64186819b0f4a)))) (q (q (q (w 0x76c0bc40198052 0x1ad410987c1159a 0x1624288852101d2 0x301c3808193061e) (w 0x192400c87310f4e 0x159435886b91106 0x3400180090052 0x97416940038002)) (q (w 0xb9a004c7790326 0x1ec200cc2d7108e 0x97400d828f002e 0x1ffc38981930ef2) (w 0xc0048739106e 0xe000800d0042 0x41c2fe81cd05cd 0x5e000801d12f6))) (q (q (w 0x1f52010c5551069 0x229c54380e90632 0x21cc33c864909ae 0x1acc35d86b91106) (w 0x11dc47a85650d62 0x1b6c3b88761017e 0x62c12c800d0ece 0x5e00180170002)) (q (w 0x16bc44b89b10075 0x26ac2ca85db0c0e 0xb9c46d807701ae 0xba4132819f05ae) (w 0x21c43fd870f0e6e 0xa401085550f5e 0x5c0008003001a 0x159443889d88043)))))) (q (q (q (q (q (w 0x1e9a011c00d08ee 0x1fbc38080290026 0x3400080230e62 0x5e0108003002e) (w 0x87c099805102b1 0x26e4288851b0a26 0x81c0fe828302f6 0x195401a85e910f2)) (q (w 0x204c4d889ad0cb2 0x1c4c12e80071272 0xa7c23b80bf0ffe 0x21440f087c90ef2) (w 0x1c4cb87b08043 0x8601080bf0ef2 0x204c05d8035040d 0x1ec40ce88410856))) (q (q (w 0x214446884770e26 0xa742b580290e72 0x1ce442888d104ba 0x20dc00680010ef2) (w 0x1ffc38980128047 0x23042d682f08027 0x1de400987b115ae 0x8c00680010027)) (q (w 0x5c41b80210e72 0xe000800d0006 0x24000401780fa 0x1ef2004c0030ab2) (w 0x21ec06683d908a2 0x8608780d70c56 0x24143de83b50911 0x1be433483d908a2)))) (q (q (q (w 0x840588bd710f6 0x19e4359890d0b5a 0x230435c86490d76 0x1f2c56685650d7a) (w 0x70403a82270516 0x6411b8191036e 0x132c2b286b11106 0x15743ff871307de)) (q (w 0xa3c3d882650e72 0x6612e81930036 0x894315851101d1 0xb9c35f807700ae) (w 0x15743ff823705ae 0x192435888830326 0x1ce43d885610d72 0x70419181508043))) (q (q (w 0xa3c00c8021036e 0x2400681930036 0x15643bc825d002e 0x4a2004c0010006) (w 0x15844cb86b1015e 0x13c21c81fd03ba 0x1c3d8825d00b2 0x663bc87390536)) (q (w 0x206a010c2031611 0xf4c454836103ba 0x165c31985cf000a 0x23043208877016a) (w 0x1ac435e86bb1106 0x6401088130ac6 0xfbc187814b0f96 0xa6c12e87ff0e26))))) (q (q (q (q (w 0x1ce400387b104ca 0x2400b800d0ef2 0x4c00080030ab2 0x2400b8001001a) (w 0xc0a001c0030ab2 0x1cda002c01b035a 0x2600e871d053a 0x1400d825d0e39)) (q (w 0x4e00480058326 0xc0068a250002 0x4f40c9801e802f 0x192428c886b0ec6) (w 0x158435986b9111a 0xc000829b035a 0x2bc44a860e8033 0x7e0c98090803b))) (q (q (w 0x1740c9821318a1 0x740238723003e 0x1af435988c1111a 0x1c9c36985610d62) (w 0x4c0c980190e62 0x340018001002e 0x4f400f83248027 0x4c00240178326)) (q (w 0x9d409540058002 0xb5c173804903fa 0x49c53a4013865a 0x24e4010870f0996) (w 0x4cc09381488033 0x204437b856b0826 0x64456187bf0032 0x85c133847d0026)))) (q (q (q (w 0x221c441857113fa 0x1b3c2f486c30312 0x288c36486810b56 0x1464003801100d6) (w 0x1362003c25d017e 0x542658a75091a 0x1a0400387770db6 0x1b0c36488870312)) (q (w 0x15c413385191446 0x3423e85770002 0x1f22003c0bf0006 0x400380158296) (w 0x2b2c2158732800f 0x4439584fd0ad6 0x34003871d0e6e 0x1e00080090006))) (q (q (w 0x7f2008c25d0025 0x73437082e70496 0x97402788e50022 0x1dc09882548023) (w 0xc3c16b82e70562 0x8bc29e852705b6 0x204400583d30027 0x15dc387825b0022)) (q (w 0x192436182191106 0x11f428c85830d96 0xc2b88001001a 0xf4c0098b428017) (w 0x155c49c87011012 0x192436182190016 0x11f428c85830d96 0xc2b88001001a))))))) (q (q (q (q (q (w 0x2e000801504ce 0x240058c4b0eed 0x1cc2004c0070002 0x14003800900e2) (w 0x34002847d14d2 0x295402f40058006 0x1304367812f1182 0x1f245ab805710d6)) (q (w 0x4f409c82e70646 0x1464174819305ae 0x6a003c0010006 0x260c981850bae) (w 0xca40db85d7064d 0x400381930012 0x26067805c800f 0x2e36d828f004d))) (q (q (w 0x44a007c62b001d 0x6a41ec8adf0146 0x3e4418179001e 0x2fa459b81b303e1) (w 0x1842108199157e 0x1e645ab80e9001e 0x1af42d686b11106 0x1ae432486bb0cf2)) (q (w 0x243465e8a2513fe 0x462b186b30a32 0x4187800303b2 0x1b441164013801a) (w 0x148c1d983a902d6 0x20c0098057044a 0xc3c153825d0022 0x15740c981050aee)))) (q (q (q (w 0x158c35888830016 0xc00280070002 0x243304013801a 0x263c03f81430ede) (w 0xa3c3b187710106 0x28944ff81930026 0x340018001000e 0x8340af82bc8013)) (q (w 0x41415380110ca2 0x7c3b140138aba 0xc8c03a8013051e 0x2c00481b70382) (w 0x1ac44418193061e 0x1400389ff0ac6 0x2600680030002 0x5c411c8265001d))) (q (q (w 0x9742eb853f0ec2 0x220c013830f049e 0xc3c0138011002e 0x1af42d686b11106) (w 0x1ae432486bb0cf2 0x243428c8cbd13fe 0x19aa005c5630d66 0x70403a8c21182e)) (q (w 0x1d8c1b48191036e 0x158c35e85ad0326 0x7040f3400f93fe 0x4e4007898f03b2) (w 0x240c981050016 0xc000800d000e 0x4f407c4007800a 0x55c097881d0f92))))) (w 0x14642c186cf0bd2 0x2e4268819f08fa 0xc000800d000e 0xa))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h18 h26 h28 h30 h44 h50 h52 h56 h58 h59 h63 h64 h111 h117 h120 h122 h123 h125 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u82 := (R u18 Z864 18)
  have u17 := (R u50 (R u26 (R u18 Z873 18) 26) 50)
  have u20 := (R u50 (R u26 (R u18 Z879 18) 26) 50)
  have u22 := (R u50 (R u26 (R u18 Z882 18) 26) 50)
  have u2 := (R u50 (R u26 (R u18 Z884 18) 26) 50)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2185368 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4100,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1019 u82 82),Z2154,Z3564⟩,⟨(R u7 Z342 7),Z1384,Z2348,Z3778⟩,⟨Z541,Z1592,(R (R Z2696 u114 114) u120 120),Z3921⟩,⟨(R u7 Z723 7),Z1865,(R (R Z3183 u30 30) u58 58),(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4119,(R Z87 u82 82),(R Z87 u82 82)⟩,Z1126,Z2251,Z3614⟩,⟨(R u1 Z398 1),Z1440,Z2373,Z3829⟩,⟨Z591,Z1637,Z2799,Z3943⟩,⟨Z772,(R u37 Z1911 37),Z3325,Z4038⟩⟩,⟨⟨⟨Z180,Z4145,Z180,Z180⟩,(R u71 Z1165 71),Z2268,Z3658⟩,⟨(R Z462 u2 2),(R (R Z1499 u89 89) u125 125),(R (R Z2482 u111 111) u128 128),Z3868⟩,⟨Z629,Z1723,(R (R u56 Z2883 56) u64 64),Z3963⟩,⟨Z795,(R u37 (R u7 Z1973 7) 37),Z3386,Z4056⟩⟩,⟨⟨(R u7 Z304 7),Z1222,(R u101 Z2311 101),Z3722⟩,⟨Z505,Z1559,(R (R Z2616 u52 52) u59 59),(R Z3902 u22 22)⟩,⟨Z682,Z1791,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3982 u20 20)⟩,⟨(R (R Z938 u17 17) u20 20),(R Z2061 u120 120),Z3445,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4105,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,Z2188,Z3570⟩,⟨(R u71 Z362 71),(R (R Z1391 u89 89) u123 123),Z2354,Z3784⟩,⟨Z548,Z1598,(R u37 Z2712 37),Z3925⟩,⟨(R u71 Z739 71),Z1869,(R (R Z3208 u125 125) u128 128),(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4129,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1132 7),Z2256,Z3619⟩,⟨(R u65 Z418 65),(R Z1446 u90 90),Z2389,Z3835⟩,⟨Z596,(R Z1655 u128 128),(R u56 Z2807 56),Z3947⟩,⟨Z776,(R u101 Z1934 101),Z3333,Z4042⟩⟩,⟨⟨⟨Z184,Z4151,Z184,Z184⟩,(R u71 Z1172 71),Z2273,Z3668⟩,⟨Z477,Z1535,(R Z2487 u128 128),Z3876⟩,⟨Z637,(R Z1734 u2 2),(R u57 Z2924 57),Z3967⟩,⟨Z799,(R u101 (R u71 Z2000 71) 101),Z3412,Z4062⟩⟩,⟨⟨(R u71 Z319 71),(R u57 (R u26 Z1245 26) 57),Z2332,Z3749⟩,⟨Z514,(R Z1579 u63 63),Z2630,Z3908⟩,⟨Z701,Z1817,(R u122 Z3092 122),(R Z3986 u20 20)⟩,⟨Z948,(R u57 Z2076 57),Z3458,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4111,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1072 u69 69) u117 117),(R (R Z2195 u44 44) u59 59),Z3579⟩,⟨(R u71 Z368 71),Z1426,Z2362,Z3820⟩,⟨(R (R Z570 u28 28) u44 44),Z1614,Z2753,Z3934⟩,⟨Z758,(R u101 Z1891 101),(R (R (R Z3262 u111 111) u123 123) u128 128),(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4133,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1141 7),Z2260,Z3635⟩,⟨(R u26 Z443 26),(R Z1470 u30 30),Z2435,Z3858⟩,⟨Z602,Z1659,Z2850,Z3951⟩,⟨Z780,(R u101 Z1938 101),Z3352,Z4048⟩⟩,⟨⟨⟨Z247,Z4165,Z247,Z247⟩,(R u56 Z1191 56),(R u37 Z2278 37),Z3708⟩,⟨(R Z490 u90 90),Z1542,(R u50 Z2547 50),Z3881⟩,⟨Z653,Z1756,(R u57 Z2928 57),Z3971⟩,⟨Z803,(R u56 Z2025 56),Z3425,Z4066⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2339,Z3756⟩,⟨Z522,Z1583,(R (R Z2644 u113 113) u123 123),Z3912⟩,⟨Z705,(R (R Z1842 u44 44) u52 52),(R u57 Z3112 57),(R Z3990 u20 20)⟩,⟨Z961,Z2124,Z3501,Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4115,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1112,(R (R Z2220 u105 105) u123 123),Z3596⟩,⟨Z387,Z1430,Z2369,Z3825⟩,⟨Z577,(R (R Z1631 u28 28) u64 64),(R u56 (R u50 Z2764 50) 56),(R Z3938 u63 63)⟩,⟨Z765,(R u37 Z1906 37),Z3321,Z4034⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),(R Z4139 u63 63),(R (R Z162 u2 2) u20 20),(R (R Z162 u2 2) u20 20)⟩,(R u7 Z1148 7),Z2264,Z3652⟩,⟨(R u26 Z452 26),(R (R Z1495 u89 89) u125 125),(R (R Z2456 u44 44) u64 64),Z3862⟩,⟨(R Z623 u5 5),(R u37 (R u1 Z1678 1) 37),(R u56 Z2863 56),Z3958⟩,⟨Z788,Z1957,Z3375,Z4052⟩⟩,⟨⟨Z289,Z1210,(R u37 Z2290 37),Z3715⟩,⟨Z497,Z1554,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3898⟩,⟨(R Z677 u30 30),Z1765,(R u122 (R u121 Z2978 121) 122),Z3977⟩,⟨(R u65 Z849 65),(R u56 Z2031 56),Z3434,Z4070⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z1364 u28 28) u59 59),Z2343,Z3762⟩,⟨Z529,Z1588,Z2682,Z3916⟩,⟨(R u7 Z714 7),Z1852,Z3166,(R Z3997 u20 20)⟩,⟨Z1002,(R (R Z2140 u44 44) u58 58),Z3524,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4101 u63 63),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1020 u82 82),(R Z2165 u105 105),Z3566⟩,⟨(R u7 Z343 7),(R Z1388 u89 89),Z2349,Z3780⟩,⟨Z545,Z1594,(R (R Z2699 u114 114) u120 120),Z3922⟩,⟨(R u7 Z725 7),Z1866,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,(R Z1127 u82 82),Z2253,Z3615⟩,⟨(R u1 Z402 1),(R Z1442 u90 90),Z2375,Z3830⟩,⟨Z593,Z1638,(R (R (R Z2800 u114 114) u117 117) u120 120),Z3944⟩,⟨Z773,(R u37 Z1913 37),Z3327,Z4039⟩⟩,⟨⟨⟨Z181,(R Z4146 u63 63),Z181,Z181⟩,(R u71 Z1167 71),Z2269,Z3663⟩,⟨Z467,Z1528,(R (R Z2484 u111 111) u128 128),Z3873⟩,⟨Z631,(R u50 Z1724 50),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3964⟩,⟨Z796,(R u37 (R u7 Z1974 7) 37),Z3388,Z4057⟩⟩,⟨⟨(R u7 Z311 7),Z1225,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3733⟩,⟨Z506,Z1564,(R (R Z2618 u52 52) u59 59),Z3905⟩,⟨Z683,Z1799,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3983 u20 20)⟩,⟨(R (R Z940 u17 17) u20 20),(R u57 Z2067 57),Z3446,(R Z4078 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4106,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1046 u5 5) u17 17) u22 22),(R (R Z2191 u44 44) u59 59),Z3572⟩,⟨(R u71 Z364 71),(R Z1392 u123 123),Z2358,Z3786⟩,⟨Z557,Z1600,(R u37 Z2714 37),Z3926⟩,⟨(R u71 Z742 71),Z1870,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4130 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1135 7),Z2257,Z3620⟩,⟨(R u65 Z424 65),Z1447,Z2395,Z3837⟩,⟨Z597,(R Z1656 u128 128),(R u56 Z2810 56),Z3948⟩,⟨Z777,(R u101 Z1935 101),Z3337,Z4043⟩⟩,⟨⟨⟨Z185,(R Z4152 u63 63),Z185,Z185⟩,(R u71 Z1174 71),Z2274,Z3670⟩,⟨Z479,Z1536,(R u57 (R u50 Z2490 50) 57),Z3877⟩,⟨(R Z647 u69 69),Z1749,(R u57 Z2925 57),Z3968⟩,⟨Z800,Z2011,Z3413,Z4063⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1248 57),Z2333,Z3752⟩,⟨Z515,Z1580,Z2639,Z3909⟩,⟨Z702,Z1818,(R (R Z3103 u123 123) u128 128),(R Z3987 u20 20)⟩,⟨Z950,(R u57 Z2080 57),Z3469,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1075 u69 69) u117 117),Z2205,Z3589⟩,⟨(R u71 Z369 71),Z1427,Z2365,Z3821⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1627 u28 28) u30 30),(R u56 (R u50 Z2754 50) 56),Z3935⟩,⟨Z761,(R u101 Z1898 101),(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z4014 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4135,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1143 7),Z2261,Z3644⟩,⟨Z444,(R Z1471 u30 30),Z2437,Z3859⟩,⟨Z605,(R u37 (R u1 Z1666 1) 37),(R (R Z2855 u117 117) u120 120),Z3952⟩,⟨Z782,(R u101 Z1939 101),Z3353,(R Z4049 u63 63)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u22 22),(R Z4166 u63 63),(R (R (R Z270 u2 2) u5 5) u22 22),(R (R (R Z270 u2 2) u5 5) u22 22)⟩,(R u56 Z1202 56),(R u37 Z2281 37),Z3710⟩,⟨(R Z491 u90 90),Z1546,(R u50 (R u18 Z2548 18) 50),Z3895⟩,⟨Z659,(R Z1759 u114 114),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3972⟩,⟨Z804,(R u56 Z2028 56),Z3427,Z4067⟩⟩,⟨⟨(R u71 Z330 71),Z1341,Z2340,Z3758⟩,⟨Z523,Z1584,(R Z2645 u123 123),Z3913⟩,⟨(R u7 Z707 7),(R (R Z1843 u44 44) u52 52),(R u57 Z3123 57),(R Z3991 u20 20)⟩,⟨Z966,Z2126,Z3505,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1123 u82 82),(R (R Z2221 u111 111) u123 123),Z3609⟩,⟨(R u1 Z389 1),Z1437,Z2370,Z3826⟩,⟨Z581,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 (R u50 Z2765 50) 56),Z3939⟩,⟨Z768,(R u37 Z1907 37),Z3322,Z4035⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),Z4140,(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,(R u7 Z1149 7),Z2265,Z3653⟩,⟨Z453,(R (R Z1496 u89 89) u125 125),(R (R Z2458 u44 44) u64 64),Z3863⟩,⟨(R Z625 u5 5),(R u101 (R u65 Z1692 65) 101),(R u56 Z2869 56),(R Z3959 u63 63)⟩,⟨Z790,Z1958,Z3382,Z4053⟩⟩,⟨⟨Z290,Z1213,(R u37 Z2291 37),Z3716⟩,⟨Z499,Z1555,Z2594,(R Z3899 u20 20)⟩,⟨(R Z678 u30 30),Z1773,(R u122 (R (R Z2998 u90 90) u114 114) 122),Z3978⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z2048,Z3437,Z4071⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1365 u28 28) u59 59),Z2344,Z3763⟩,⟨Z531,Z1589,Z2683,Z3918⟩,⟨(R u7 Z716 7),Z1856,(R (R Z3179 u58 58) u64 64),(R (R Z3998 u20 20) u63 63)⟩,⟨Z1004,(R (R Z2141 u44 44) u58 58),Z3525,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17),(R Z4102 u63 63),(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17),(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17)⟩,Z1021,Z2170,Z3568⟩,⟨(R u7 Z344 7),(R (R Z1389 u89 89) u123 123),Z2351,Z3782⟩,⟨Z546,Z1595,(R u37 Z2706 37),Z3923⟩,⟨(R u71 Z733 71),Z1867,(R u122 Z3201 122),(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4127,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1128 u82 82),Z2254,Z3616⟩,⟨Z410,(R Z1443 u90 90),Z2376,Z3832⟩,⟨Z594,Z1653,(R (R (R Z2802 u114 114) u117 117) u120 120),Z3945⟩,⟨Z774,(R u101 Z1932 101),Z3328,Z4040⟩⟩,⟨⟨⟨Z182,Z4148,Z182,Z182⟩,(R u71 Z1169 71),Z2270,Z3665⟩,⟨Z470,Z1530,(R (R Z2485 u111 111) u128 128),Z3874⟩,⟨Z632,(R u50 Z1726 50),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3965⟩,⟨Z797,(R u101 (R u71 Z1988 71) 101),Z3401,Z4058⟩⟩,⟨⟨(R u7 Z314 7),(R u57 (R u26 Z1239 26) 57),Z2329,Z3745⟩,⟨Z509,Z1565,(R (R Z2619 u52 52) u59 59),Z3906⟩,⟨Z699,Z1813,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3984 u20 20)⟩,⟨Z945,(R u57 Z2070 57),Z3452,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4107,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1051,(R (R Z2193 u44 44) u59 59),Z3574⟩,⟨(R u71 Z365 71),(R (R Z1393 u89 89) u123 123),Z2359,Z3789⟩,⟨(R Z567 u28 28),Z1603,(R u37 Z2716 37),Z3930⟩,⟨(R u71 Z745 71),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4008 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4131 u63 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1137 7),Z2258,Z3632⟩,⟨(R (R Z436 u89 89) u105 105),(R Z1468 u30 30),(R Z2406 u63 63),Z3840⟩,⟨Z598,(R Z1657 u128 128),(R u56 Z2813 56),Z3949⟩,⟨Z778,(R u101 Z1936 101),Z3339,Z4045⟩⟩,⟨⟨⟨Z186,Z4160,Z186,Z186⟩,(R u71 Z1175 71),Z2275,Z3701⟩,⟨Z481,Z1540,(R u57 (R u50 Z2493 50) 57),Z3878⟩,⟨(R Z651 u69 69),Z1751,(R u57 Z2926 57),Z3969⟩,⟨Z801,Z2022,Z3415,(R Z4064 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1251 57),Z2335,Z3753⟩,⟨Z519,Z1581,(R (R Z2641 u113 113) u123 123),Z3910⟩,⟨Z703,Z1831,(R u57 Z3110 57),(R Z3988 u20 20)⟩,⟨Z952,Z2086,Z3471,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4113 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3591⟩,⟨(R u71 Z370 71),Z1428,Z2367,Z3823⟩,⟨(R (R Z572 u28 28) u44 44),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2755 56),Z3936⟩,⟨Z762,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3317,(R Z4015 u22 22)⟩⟩,⟨⟨⟨Z141,Z4137,Z141,Z141⟩,(R u7 Z1145 7),Z2262,Z3645⟩,⟨(R u26 Z446 26),(R Z1472 u30 30),Z2439,Z3860⟩,⟨Z609,(R u37 (R u1 Z1672 1) 37),(R (R Z2856 u117 117) u120 120),Z3953⟩,⟨Z785,(R u101 Z1940 101),Z3359,Z4050⟩⟩,⟨⟨⟨Z285,(R Z4167 u63 63),Z285,Z285⟩,(R (R Z1203 u20 20) u22 22),(R u37 Z2284 37),Z3712⟩,⟨Z493,(R Z1551 u90 90),(R u50 (R u18 Z2551 18) 50),Z3896⟩,⟨(R Z673 u30 30),(R Z1761 u114 114),(R u122 (R u121 Z2973 121) 122),Z3973⟩,⟨Z808,Z2029,Z3432,Z4068⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1362 u28 28),Z2341,Z3759⟩,⟨Z525,Z1585,(R (R Z2646 u113 113) u123 123),Z3914⟩,⟨(R u7 Z710 7),(R (R Z1844 u44 44) u52 52),(R u57 Z3124 57),(R Z3992 u20 20)⟩,⟨Z968,Z2135,Z3506,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4117,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1124 u82 82),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3610⟩,⟨(R u1 Z392 1),Z1438,Z2371,Z3827⟩,⟨Z583,Z1633,(R u56 Z2767 56),(R Z3940 u20 20)⟩,⟨Z770,(R u37 Z1908 37),Z3323,Z4036⟩⟩,⟨⟨⟨Z178,Z4142,Z178,Z178⟩,(R u71 Z1158 71),Z2266,Z3654⟩,⟨(R u26 Z456 26),(R Z1497 u125 125),(R (R Z2460 u44 44) u64 64),Z3864⟩,⟨Z626,(R u101 (R u65 Z1698 65) 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3960 u20 20)⟩,⟨Z791,(R u37 (R u7 Z1962 7) 37),Z3384,Z4054⟩⟩,⟨⟨Z293,Z1219,(R u37 Z2294 37),Z3718⟩,⟨Z500,Z1556,Z2613,(R Z3900 u20 20)⟩,⟨Z679,Z1787,Z3052,(R Z3979 u63 63)⟩,⟨Z917,Z2055,Z3439,Z4072⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1366 u28 28) u59 59),Z2345,Z3775⟩,⟨Z538,Z1590,Z2693,Z3919⟩,⟨(R u7 Z719 7),Z1858,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4000 u22 22)⟩,⟨(R Z1017 u82 82),(R Z2142 u58 58),Z3545,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4103,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1022 u82 82),Z2185,Z3569⟩,⟨(R u71 Z361 71),(R (R Z1390 u89 89) u123 123),Z2353,Z3783⟩,⟨Z547,Z1597,(R u37 Z2710 37),Z3924⟩,⟨(R u71 Z736 71),Z1868,(R u122 Z3202 122),(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4128,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1129,Z2255,Z3618⟩,⟨(R u65 Z415 65),(R Z1444 u90 90),Z2383,Z3833⟩,⟨Z595,(R Z1654 u128 128),Z2806,Z3946⟩,⟨Z775,(R u101 Z1933 101),Z3331,Z4041⟩⟩,⟨⟨⟨Z183,Z4150,Z183,Z183⟩,(R u71 Z1171 71),Z2272,Z3666⟩,⟨Z473,Z1534,(R (R Z2486 u111 111) u128 128),Z3875⟩,⟨Z635,(R u50 Z1729 50),(R u57 Z2923 57),Z3966⟩,⟨Z798,(R u101 (R u71 Z1997 71) 101),Z3408,Z4060⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 (R u26 Z1242 26) 57),Z2330,Z3746⟩,⟨Z512,(R Z1577 u63 63),Z2626,Z3907⟩,⟨Z700,Z1814,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3985 u20 20)⟩,⟨Z947,(R u57 Z2074 57),Z3456,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4109,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1054,(R (R Z2194 u44 44) u59 59),Z3578⟩,⟨(R u71 Z366 71),Z1425,Z2361,Z3791⟩,⟨(R (R Z569 u28 28) u44 44),Z1606,(R u37 Z2719 37),Z3933⟩,⟨(R u71 Z748 71),(R u101 Z1890 101),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4132,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1139 7),Z2259,Z3633⟩,⟨Z440,(R Z1469 u30 30),(R Z2408 u63 63),Z3854⟩,⟨Z599,(R Z1658 u128 128),(R Z2832 u63 63),Z3950⟩,⟨Z779,(R u101 Z1937 101),Z3351,Z4047⟩⟩,⟨⟨⟨Z187,(R Z4161 u63 63),Z187,Z187⟩,Z1182,Z2276,Z3707⟩,⟨Z484,Z1541,(R u57 Z2499 57),Z3879⟩,⟨Z652,Z1753,(R u57 Z2927 57),Z3970⟩,⟨Z802,(R u56 Z2023 56),Z3424,Z4065⟩⟩,⟨⟨(R u71 Z327 71),(R u26 (R u18 Z1296 18) 26),Z2336,Z3754⟩,⟨Z520,Z1582,(R (R Z2642 u113 113) u123 123),Z3911⟩,⟨Z704,(R (R Z1839 u44 44) u52 52),(R u57 Z3111 57),(R Z3989 u20 20)⟩,⟨Z958,Z2117,Z3500,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4114,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1106,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3593⟩,⟨Z386,Z1429,Z2368,Z3824⟩,⟨Z576,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u50 Z2758 50),(R Z3937 u63 63)⟩,⟨Z764,Z1905,Z3319,(R (R Z4016 u22 22) u63 63)⟩⟩,⟨⟨⟨Z159,Z4138,Z159,Z159⟩,(R u7 Z1146 7),Z2263,Z3651⟩,⟨(R u26 Z450 26),Z1487,Z2444,Z3861⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1677 1) 37),(R u56 Z2862 56),Z3957⟩,⟨Z787,(R u101 Z1941 101),Z3373,Z4051⟩⟩,⟨⟨Z287,Z1209,(R u37 Z2285 37),Z3713⟩,⟨Z496,Z1553,(R u50 (R u18 Z2560 18) 50),Z3897⟩,⟨(R Z675 u30 30),(R Z1763 u114 114),(R u122 (R u121 Z2975 121) 122),Z3975⟩,⟨Z809,(R u56 Z2030 56),Z3433,Z4069⟩⟩,⟨⟨Z334,(R (R Z1363 u28 28) u59 59),Z2342,Z3760⟩,⟨Z526,Z1586,Z2681,Z3915⟩,⟨(R u7 Z713 7),Z1848,Z3158,(R Z3996 u20 20)⟩,⟨Z969,(R (R Z2138 u44 44) u58 58),Z3519,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4118,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1125 u82 82),Z2250,Z3613⟩,⟨(R u1 Z396 1),Z1439,Z2372,Z3828⟩,⟨Z588,Z1634,(R u50 Z2770 50),(R Z3941 u22 22)⟩,⟨Z771,(R u37 Z1910 37),Z3324,Z4037⟩⟩,⟨⟨⟨Z179,Z4144,Z179,Z179⟩,(R u71 Z1163 71),Z2267,Z3656⟩,⟨(R u26 Z459 26),(R (R Z1498 u89 89) u125 125),(R (R Z2461 u44 44) u64 64),Z3866⟩,⟨Z628,Z1712,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3961 u22 22)⟩,⟨Z794,(R u37 (R u7 Z1971 7) 37),Z3385,Z4055⟩⟩,⟨⟨(R Z296 u69 69),Z1220,Z2299,Z3721⟩,⟨Z503,Z1558,(R (R Z2615 u52 52) u59 59),(R Z3901 u22 22)⟩,⟨Z680,Z1788,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z3980 u20 20) u22 22)⟩,⟨Z935,(R Z2060 u120 120),Z3443,Z4076⟩⟩,⟨⟨(R u7 Z341 7),Z1373,Z2346,Z3776⟩,⟨Z540,Z1591,(R (R Z2694 u114 114) u120 120),Z3920⟩,⟨(R u7 Z722 7),Z1861,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4001 u22 22)⟩,⟨(R Z1018 u82 82),(R (R Z2143 u44 44) u58 58),Z3563,Z4099⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
