import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (lf 29140078338053) (lf 1630279) (lf 16443613413)) (node (node (lf 139271) (lf 123155503644696) (lf 139271) (lf 139271)) (lf 15906218125) (lf 12396576851988690042896) (lf 139104127590573)) (node (node (lf 47832447000599) (lf 16107651130) (lf 47832447000599) (lf 47832447000599)) (lf 30239992635415) (lf 9076798001593970114710) (lf 8523849851)) (node (node (lf 4228112411) (lf 125358553464916) (lf 4228112411) (lf 4228112411)) (lf 106115691405487) (lf 52232909938719) (lf 3187075))) (node (node (node (lf 4630585349) (lf 10201653272) (lf 4630585349) (lf 4630585349)) (lf 11745419427) (lf 14564270279) (lf 1892581)) (node (node (lf 5435957257) (lf 123156845821996) (lf 5435957257) (lf 5435957257)) (lf 16040452267) (lf 6107619411) (lf 9372026984762366017742)) (node (node (lf 7896026205551422750854) (lf 13422362691) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9076653869361651925142) (lf 6241869907) (lf 16846250171)) (node (node (lf 2214846489) (lf 126459138850916) (lf 2214846489) (lf 2214846489)) (lf 9371810785588751483038) (lf 1843297) (lf 3162383))) (node (node (node (lf 1105927) (lf 13422878792) (lf 1105927) (lf 1105927)) (lf 1351817) (lf 1679437) (lf 7449960491)) (node (node (lf 3422740499) (lf 15033172020) (lf 3422740499) (lf 3422740499)) (lf 11879686289) (lf 414377900465750036) (lf 811091)) (node (node (lf 119307817394313) (lf 16912449603) (lf 119307817394313) (lf 119307817394313)) (lf 12819325083) (lf 6510321755) (lf 69827243663455)) (node (lf 123705863954585) (lf 17248559281) (lf 123709890961617) (lf 3227943))) (node (node (node (lf 110510650499205) (lf 16912449543) (lf 110510650499205) (lf 110510650499205)) (lf 837765199746654370) (lf 14832738445) (lf 59930162339885)) (node (node (lf 5704458261) (lf 125356540198966) (lf 5704458261) (lf 5704458261)) (lf 3959840803) (lf 1761367) (lf 1859795)) (node (node (lf 119857371898002) (lf 14362001487) (lf 119857371898002) (lf 119857371898002)) (lf 35738356211759) (lf 139103053766869) (lf 9445881521099197104318)) (node (lf 3422871587) (lf 55530236715013) (lf 15772459235) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (lf 10773348923200854310916) (lf 98531217821735768159698950) (lf 9003074083391570215076)) (node (node (lf 9961593105864873607174) (lf 138548666662936) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 132505178579089) (lf 69826438324327)) (node (node (lf 84023517438318590189256710) (lf 13087801408) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 30239925518358) (lf 123709622509769) (lf 8523833451)) (node (node (lf 6375858207) (lf 139652204838996) (lf 6375858207) (lf 6375858207)) (lf 106115691372703) (lf 105785658223678075989245982) (lf 3252619))) (node (node (node (lf 4630814725) (lf 1105972) (lf 4630814725) (lf 4630814725)) (lf 127005875298467) (lf 876635) (lf 16175112393)) (node (node (lf 10805715085) (lf 138550008840236) (lf 10805715085) (lf 10805715085)) (lf 8781505959783715651750) (lf 14698586323) (lf 16175194349)) (node (node (lf 13745371906056) (lf 14227767363) (lf 13745371906056) (lf 13745371906056)) (lf 12953526455) (lf 4501428942933745877018) (lf 8389607532)) (node (node (lf 53330676293663) (lf 16108011622) (lf 53330676293663) (lf 53330676293663)) (lf 35738289045536) (lf 53332622835744) (lf 3293455))) (node (node (node (lf 581639) (lf 14227767303) (lf 581639) (lf 581639)) (lf 1400875) (lf 5436448781) (lf 15906726059)) (node (node (lf 12013707411) (lf 16912449588) (lf 12013707411) (lf 12013707411)) (lf 12953460881) (lf 121510330785941) (lf 2023669)) (node (node (lf 7969822186296669536392) (lf 13422420040) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12953542829) (lf 53332555767885) (lf 69827176546366)) (node (lf 123708011454617) (lf 581699) (lf 9445746397716005191888) (lf 3195179))) (node (node (node (lf 110511187435657) (lf 94568200896536) (lf 110511187435657) (lf 110511187435657)) (lf 26941055131685) (lf 647239) (lf 132507057873125)) (node (node (lf 5704425477) (lf 139650191573046) (lf 5704425477) (lf 5704425477)) (lf 12282388627) (lf 52232641372183) (lf 16980549861)) (node (node (lf 6241345557) (lf 15301640271) (lf 6241345557) (lf 6241345557)) (lf 69823350956063) (lf 139103053717709) (lf 141304359002337)) (node (lf 12013838499) (lf 97926090784102505085681668) (lf 15772442787) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (lf 15369281669) (lf 8486466157489704943750) (lf 61029808136231)) (node (node (lf 1302663) (lf 102266124582956) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 132506252353681) (lf 13503584176538449985582)) (node (node (lf 118207768879251) (lf 116561118134336) (lf 118207768879251) (lf 118207768879251)) (lf 105015642841239) (lf 123709622493337) (lf 8255135803)) (node (node (lf 14966595743) (lf 16107880534) (lf 14966595743) (lf 14966595743)) (lf 105015911309487) (lf 140202833862871) (lf 3326211))) (node (node (node (lf 13221568645) (lf 12483354682) (lf 13221568645) (lf 13221568645)) (lf 1368229) (lf 1794253) (lf 131956832239816)) (node (node (lf 14027071633) (lf 12885426228) (lf 14027071633) (lf 14027071633)) (lf 1369121227842879504) (lf 8043744303020015894674) (lf 17248952557)) (node (node (lf 84122774184073) (lf 15033172035) (lf 84122774184073) (lf 84122774184073)) (lf 105565532897432) (lf 14832853147) (lf 17249050875)) (node (node (lf 4362346513) (lf 17047617662) (lf 4362346513) (lf 4362346513)) (lf 4362469408) (lf 141302345490653) (lf 3277079))) (node (node (node (lf 1630343) (lf 15033171975) (lf 1630343) (lf 1630343)) (lf 58827831877675) (lf 3984911095072614285324) (lf 15772442795)) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 119311307415701) (lf 2007219)) (node (node (lf 3959676955) (lf 123158724870216) (lf 3959676955) (lf 3959676955)) (lf 12886425772) (lf 6510321741) (lf 141304358756543)) (node (lf 1008911880453079184) (lf 1630403) (lf 9445746397715736690848) (lf 3244337))) (node (node (node (lf 3020005381) (lf 105563317338136) (lf 3020005381) (lf 3020005381)) (lf 59926672416805) (lf 1695943) (lf 139104127639725)) (node (node (lf 117108257235077) (lf 109963645616186) (lf 117108257235077) (lf 117108257235077)) (lf 29140480991253) (lf 51682885550102) (lf 17114783975)) (node (node (lf 50579682574348) (lf 1966159) (lf 50579682574348) (lf 50579682574348)) (lf 69823216705583) (lf 1826911) (lf 141304358772929)) (node (lf 15235080355) (lf 117111478853765) (lf 59930162274341) (lf 3293515)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 56628540137507) (lf 43985364631620) (lf 60480052314150)) (node (node (lf 1187857) (lf 109962706092076) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 1728595) (lf 140203907735783)) (node (node (lf 118209782145171) (lf 126456722931776) (lf 118209782145171) (lf 118209782145171)) (lf 135802505322647) (lf 977398781112287384) (lf 16980598971)) (node (node (lf 12819095703) (lf 126458870415456) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 140202699579551) (lf 3227913))) (node (node (node (lf 11074183301) (lf 1597447) (lf 11074183301) (lf 11074183301)) (lf 1515687) (lf 1794243) (lf 8255283307)) (node (node (lf 1812111379) (lf 647220) (lf 1812111379) (lf 1812111379)) (lf 12953460911) (lf 51132995510293) (lf 9445818464107209818288)) (node (node (lf 119307817394327) (lf 15435874371) (lf 119307817394327) (lf 119307817394327)) (lf 549473243359494170) (lf 9224371956933029675162) (lf 16980549869)) (node (lf 53330676293657) (lf 17248559295) (lf 123710025179297) (lf 3277083))) (node (node (node (lf 9739988966106397196292) (lf 15435874311) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 129205167038635) (lf 14832738501) (lf 59930565189677)) (node (node (lf 5704425491) (lf 13893025846) (lf 5704425491) (lf 5704425491)) (lf 3557187603) (lf 9003002018649834406036) (lf 2023603)) (node (node (lf 102815008776339) (lf 138551887888456) (lf 102815008776339) (lf 102815008776339)) (lf 35738356244535) (lf 8389369941) (lf 140203773386943)) (node (lf 2885984291) (lf 46734412161093) (lf 7181475939) (lf 3244351))) (node (node (node (lf 112711552868493) (lf 10201194520) (lf 112711552868493) (lf 112711552868493)) (lf 11611234469) (lf 53331750395977) (lf 139104396091597)) (node (node (lf 30238247673875) (lf 117660227125306) (lf 30238247673875) (lf 30238247673875)) (lf 29140413874196) (lf 8191327264458147414166) (lf 16577781943)) (node (node (lf 2214846487) (lf 17046683727) (lf 2214846487) (lf 2214846487)) (lf 96111964126363120197550110) (lf 69825498701911) (lf 141303419248833)) (node (lf 1351717) (lf 125908377182341) (lf 486444291670442020) (lf 3342673))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (lf 55528894341157) (lf 56630687899719) (lf 15906676933)) (node (node (lf 253969) (lf 125354526933016) (lf 253969) (lf 253969)) (lf 8707655931444491223180) (lf 12396644407632502292496) (lf 139104127393965)) (node (node (lf 47832446984211) (lf 138550948364346) (lf 47832446984211) (lf 47832446984211)) (lf 34638307581975) (lf 123709622509781) (lf 8389615723)) (node (node (lf 6375596059) (lf 126458065109076) (lf 6375596059) (lf 6375596059)) (lf 106115691405471) (lf 69825364418591) (lf 3195139))) (node (node (node (lf 2483134469) (lf 11543085063) (lf 2483134469) (lf 2483134469)) (lf 12282290339) (lf 14027399365) (lf 16175128777)) (node (node (lf 3288604689) (lf 125355869110316) (lf 3288604689) (lf 3288604689)) (lf 12819226791) (lf 5839151123) (lf 8855513644349823500462)) (node (node (lf 1253401) (lf 13423370312) (lf 1253401) (lf 1253401)) (lf 9076626847213796245654) (lf 8255152219) (lf 16846119099)) (node (node (lf 4362346527) (lf 16107995236) (lf 4362346527) (lf 4362346527)) (lf 9371806279240076607646) (lf 53332622934096) (lf 3211535))) (node (node (node (lf 73735) (lf 1695751) (lf 73735) (lf 73735)) (lf 1450121) (lf 5436448837) (lf 7181459499)) (node (node (lf 5570224147) (lf 15301640244) (lf 5570224147) (lf 5570224147)) (lf 16174686381) (lf 50583239688212) (lf 811059)) (node (node (lf 6789122479188201341064) (lf 16913031292) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824107) (lf 68725718605909) (lf 69827243663423)) (node (lf 123708011454623) (lf 9445602264933327044768) (lf 123709890961569) (lf 3260711))) (node (node (node (lf 10268778629) (lf 16912539772) (lf 10268778629) (lf 10268778629)) (lf 1053937981860438178) (lf 15906480269) (lf 68726792233005)) (node (node (lf 29138736029701) (lf 126456051843126) (lf 29138736029701) (lf 29138736029701)) (lf 3959840787) (lf 52232641470535) (lf 1859763)) (node (node (lf 119859250970779) (lf 14362992726) (lf 119859250970779) (lf 119859250970779)) (lf 35738356211743) (lf 123709890928845) (lf 9445881518900173848766)) (node (lf 6644129827) (lf 55531042086981) (lf 15369789603) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (lf 11611185315) (lf 127008023060679) (lf 1892455)) (node (node (lf 1187975) (lf 139648178307096) (lf 1187975) (lf 1187975)) (lf 4228259887) (lf 132506252353737) (lf 61030076833839)) (node (node (lf 84023517546408279781031942) (lf 109964048269376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34088551759894) (lf 123709622509721) (lf 8523833435)) (node (node (lf 10805829787) (lf 123159664394326) (lf 10805829787) (lf 10805829787)) (lf 140200686117047) (lf 123710025195735) (lf 3260675))) (node (node (node (lf 2508919334607006007301) (lf 12214255623) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 127005875364007) (lf 12175328519692063703106) (lf 1974501)) (node (node (lf 10805715081) (lf 139649520484396) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 14295916691) (lf 132507192107217)) (node (node (lf 17593863946248) (lf 14228676692) (lf 17593863946248) (lf 17593863946248)) (lf 106115288719513) (lf 14967087323) (lf 8389607516)) (node (node (lf 2214797329) (lf 138553901154406) (lf 2214797329) (lf 2214797329)) (lf 4362584112) (lf 53332488618016) (lf 3326223))) (node (node (node (lf 1122439) (lf 14228185172) (lf 1122439) (lf 1122439)) (lf 32438747504683) (lf 6241755205) (lf 16040943843)) (node (node (lf 10403111059) (lf 17046683700) (lf 10403111059) (lf 10403111059)) (lf 16174817457) (lf 121510599237829) (lf 2056437)) (node (node (lf 7969822190145161576584) (lf 13893173320) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16980123835) (lf 68725987057749) (lf 69827176415294)) (node (lf 123708011454609) (lf 680003) (lf 8302034753247350751392) (lf 3309867))) (node (node (node (lf 13490135177) (lf 10200973336) (lf 13490135177) (lf 13490135177)) (lf 59926672416811) (lf 778319) (lf 139104396091627)) (node (node (lf 5704687637) (lf 105565599039546) (lf 5704687637) (lf 5704687637)) (lf 12550824099) (lf 51682885648454) (lf 16980549845)) (node (node (lf 6241394709) (lf 15302516836) (lf 6241394709) (lf 6241394709)) (lf 34638576148527) (lf 1008927827197329612) (lf 141304359002305)) (node (lf 15235063971) (lf 97926681115943859833552900) (lf 8634112179769926238370) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 125905692565637) (lf 1646665) (lf 60480052543558)) (node (node (lf 1433735) (lf 105564659515436) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 8265082710607389065360) (lf 132507192090855)) (node (node (lf 100615985504407) (lf 117660629778496) (lf 100615985504407) (lf 100615985504407)) (lf 100617327796375) (lf 119311307448473) (lf 17114833147)) (node (node (lf 10671579287) (lf 138552827412566) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 123710025162911) (lf 3350935))) (node (node (node (lf 10000375941) (lf 12885426183) (lf 10000375941) (lf 10000375941)) (lf 11879637129) (lf 1925325) (lf 1925227)) (node (node (lf 7674638256168252833928) (lf 548916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1369129474381430800) (lf 1744981) (lf 16175177937)) (node (node (lf 101715094462613) (lf 15033983072) (lf 101715094462613) (lf 101715094462613)) (lf 1531963) (lf 14967070931) (lf 16980599021)) (node (node (lf 6509830161) (lf 139654889193596) (lf 6509830161) (lf 6509830161)) (lf 12953575609) (lf 123710025212065) (lf 3326231))) (node (node (node (lf 1122313) (lf 15033491552) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 14027432133) (lf 9224444023324234498218)) (node (node (lf 1677893651) (lf 13087719478) (lf 1677893651) (lf 1677893651)) (lf 3691421747) (lf 121510330671253) (lf 2056439)) (node (node (lf 3959644179) (lf 125357748158536) (lf 3959644179) (lf 3959644179)) (lf 16912957612) (lf 8389402717) (lf 140204578824383)) (node (lf 1008911880453030032) (lf 1728707) (lf 9445746396616225063072) (lf 3309873))) (node (node (node (lf 5167751181) (lf 10201096216) (lf 5167751181) (lf 5167751181)) (lf 59926672416781) (lf 1827023) (lf 139104396091621)) (node (node (lf 83572884127876) (lf 12482895930) (lf 83572884127876) (lf 83572884127876)) (lf 3557179428) (lf 122609976631495) (lf 17114783959)) (node (node (lf 50579682525196) (lf 1966287) (lf 50579682525196) (lf 50579682525196)) (lf 69823216705567) (lf 53332690034775) (lf 141304224686305)) (node (lf 12013887651) (lf 125908377247941) (lf 59380406698052) (lf 3342667)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540203047) (lf 40136872591368) (lf 495452590436827174)) (node (node (lf 3288473613) (lf 13892943916) (lf 3288473613) (lf 3288473613)) (lf 16040468655) (lf 5839167571) (lf 140203907735727)) (node (node (lf 118209782210711) (lf 16107700288) (lf 118209782210711) (lf 118209782210711)) (lf 135801968320663) (lf 1008925627905540248) (lf 17114816747)) (node (node (lf 14966579351) (lf 16107962464) (lf 14966579351) (lf 14966579351)) (lf 140200551833775) (lf 8265145767599913156766) (lf 3293449))) (node (node (node (lf 13221666949) (lf 1105987) (lf 13221666949) (lf 13221666949)) (lf 1368201) (lf 1925315) (lf 7315742763)) (node (node (lf 3422724115) (lf 1695796) (lf 3422724115) (lf 3422724115)) (lf 16174686383) (lf 50583239802948) (lf 1007715)) (node (node (lf 119307280507017) (lf 15436636262) (lf 119307280507017) (lf 119307280507017)) (lf 549473243359428634) (lf 1810525) (lf 16980484317)) (node (lf 53330676293649) (lf 141300197744817) (lf 141302345490641) (lf 3178785))) (node (node (node (lf 9740205138888510980100) (lf 15436144742) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 102816082649251) (lf 15906480325) (lf 68726792478765)) (node (node (lf 46732801122323) (lf 116560447045686) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 9002984002601856041108) (lf 2056419)) (node (node (lf 120407194820755) (lf 139651399532616) (lf 120407194820755) (lf 120407194820755)) (lf 35738356244527) (lf 8389369933) (lf 9445881521099734106334)) (node (lf 3422855203) (lf 55530505183301) (lf 6778806307) (lf 3277119))) (node (node (node (lf 112711552835717) (lf 13892780056) (lf 112711552835717) (lf 112711552835717)) (lf 11611234445) (lf 44535388905489) (lf 139104396091565)) (node (node (lf 47830433718291) (lf 123157785346106) (lf 47830433718291) (lf 47830433718291)) (lf 3557064724) (lf 9076798002144061571222) (lf 16577650871)) (node (node (lf 4228128799) (lf 17047347326) (lf 4228128799) (lf 4228128799)) (lf 96114251527134608588390430) (lf 53332690001951) (lf 1157564759124345056)) (node (lf 29140078338083) (lf 8412670172896167502018) (lf 59380406452260) (lf 3277139))))) (node (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (lf 55528357404677) (lf 98530627489893313900199942) (lf 15906676901)) (node (node (lf 253959) (lf 126454038577176) (lf 253959) (lf 253959)) (lf 1433647) (lf 123709085556937) (lf 9298226494919463764140)) (node (node (lf 47832447049751) (lf 139650460008506) (lf 47832447049751) (lf 47832447049751)) (lf 34088551858214) (lf 119311441764553) (lf 8389615707)) (node (node (lf 4228112407) (lf 16107864148) (lf 4228112407) (lf 4228112407)) (lf 140200686117051) (lf 105784551419033653416149022) (lf 3219847))) (node (node (node (lf 2483200005) (lf 11543830572) (lf 2483200005) (lf 2483200005)) (lf 12282355879) (lf 14564335817) (lf 1974503)) (node (node (lf 5436088337) (lf 126455380754476) (lf 5436088337) (lf 5436088337)) (lf 16040452263) (lf 102157552558725185994768402) (lf 9372026984762097385646)) (node (node (lf 144128933447761928) (lf 1695811) (lf 144128933447761928) (lf 144128933447761928)) (lf 9076653869361651826838) (lf 6241869851) (lf 2072701)) (node (node (lf 6509830175) (lf 138553766936676) (lf 6509830175) (lf 6509830175)) (lf 1581121) (lf 436900847076114464) (lf 3244303))) (node (node (node (lf 188423) (lf 1105999) (lf 188423) (lf 188423)) (lf 1515657) (lf 6241787981) (lf 4501501009324950700074)) (node (node (lf 5570256915) (lf 15435874356) (lf 5570256915) (lf 5570256915)) (lf 132504104607917) (lf 121510599237843) (lf 679987)) (node (node (lf 7969714099905612644488) (lf 17046683715) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550758555) (lf 6241869909) (lf 69826438225983)) (node (lf 106113677861009) (lf 1597507) (lf 141302345474257) (lf 3309863))) (node (node (node (lf 110511187370117) (lf 17046683655) (lf 110511187370117) (lf 110511187370117)) (lf 1053944579064422562) (lf 1695823) (lf 13429720636300764741676)) (node (node (lf 46732801155093) (lf 16107618358) (lf 46732801155093) (lf 46732801155093)) (lf 12550856883) (lf 52232641470487) (lf 1728691)) (node (node (lf 2214813717) (lf 15033172047) (lf 2214813717) (lf 2214813717)) (lf 69823350956087) (lf 139103322218709) (lf 9408965512754617893054)) (node (lf 3615787041520735256611) (lf 55530505150469) (lf 15772475619) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (lf 15369281699) (lf 7896134315035445444742) (lf 61029808365639)) (node (node (lf 1302673) (lf 11543150636) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 123709085524113) (lf 69826438291503)) (node (node (lf 87421443301523) (lf 12885549120) (lf 87421443301523) (lf 87421443301523)) (lf 135802505339063) (lf 119311441666201) (lf 8523833403)) (node (node (lf 10805829783) (lf 125358687682646) (lf 10805829783) (lf 10805829783)) (lf 140200686117039) (lf 140202833862875) (lf 3285391))) (node (node (node (lf 9463472261) (lf 12214919222) (lf 9463472261) (lf 9463472261)) (lf 8486322024707295297670) (lf 1695949) (lf 1876169)) (node (node (lf 14026940553) (lf 12214255668) (lf 14026940553) (lf 14026940553)) (lf 35737416622125) (lf 14698602707) (lf 16175194321)) (node (node (lf 17593863929864) (lf 14362001475) (lf 17593863929864) (lf 17593863929864)) (lf 12416639129) (lf 14832853203) (lf 68727664902236)) (node (node (lf 4362346521) (lf 139653412798566) (lf 4362346521) (lf 4362346521)) (lf 4362584096) (lf 123710025212121) (lf 3211543))) (node (node (node (lf 1237127) (lf 14362001415) (lf 1237127) (lf 1237127)) (lf 58827026571307) (lf 7315497029) (lf 16846282987)) (node (node (lf 12013723795) (lf 102266795671606) (lf 12013723795) (lf 12013723795)) (lf 16174686353) (lf 134705007239381) (lf 2007267)) (node (node (lf 7969822190145161560200) (lf 116561655005256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16980074669) (lf 6510321749) (lf 69826371108926)) (node (lf 864779649745617040) (lf 811075) (lf 9445746397716005191840) (lf 3326251))) (node (node (node (lf 7379382255801213173892) (lf 100065759117336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 59926403964965) (lf 909391) (lf 132507057873069)) (node (node (lf 46732801122309) (lf 12482797626) (lf 46732801122309) (lf 46732801122309)) (lf 12550824083) (lf 51682885648406) (lf 16443547861)) (node (node (lf 17593931038732) (lf 15435874383) (lf 17593931038732) (lf 17593931038732)) (lf 34638576148511) (lf 1135030266232520908) (lf 141304358904033)) (node (lf 11476983971) (lf 117111747322053) (lf 1876069) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (lf 1026915284114751620) (lf 44535120453701) (lf 60480052543526)) (node (node (lf 1433759) (lf 11543273516) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 8855378520966094717072) (lf 140203907735787)) (node (node (lf 118208171548823) (lf 123158187999296) (lf 118208171548823) (lf 118208171548823)) (lf 105015642742935) (lf 123709622395033) (lf 16980599019)) (node (node (lf 12819095707) (lf 139652339056726) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 140202833862815) (lf 3178761))) (node (node (node (lf 11074117765) (lf 12886007872) (lf 11074117765) (lf 11074117765)) (lf 1450151) (lf 1794255) (lf 7449976939)) (node (node (lf 1204243) (lf 1597492) (lf 1204243) (lf 1204243)) (lf 11879702701) (lf 51132995624981) (lf 17248952529)) (node (node (lf 119307280507029) (lf 15301640259) (lf 119307280507029) (lf 119307280507029)) (lf 279255615845777434) (lf 16846151899) (lf 17249050861)) (node (lf 6510092321) (lf 12953575601) (lf 123710025179345) (lf 3195163))) (node (node (node (lf 40133852209157) (lf 15301640199) (lf 40133852209157) (lf 40133852209157)) (lf 96218878664867) (lf 14832771277) (lf 1941613)) (node (node (lf 29138736029715) (lf 109963377180726) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 9003002018649834406084) (lf 2023651)) (node (node (lf 6107389979) (lf 126457259802696) (lf 6107389979) (lf 6107389979)) (lf 16913006764) (lf 68725718556749) (lf 140204310388959)) (node (lf 1335331) (lf 1859779) (lf 1859683) (lf 3326257))) (node (node (node (lf 9887797121270329483268) (lf 13087473688) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 486415151055323172) (lf 1958095) (lf 132507057823949)) (node (node (lf 116558232961156) (lf 13893058618) (lf 116558232961156) (lf 116558232961156)) (lf 3557179412) (lf 122609976533143) (lf 17114783927)) (node (node (lf 1302559) (lf 16912449615) (lf 1302559) (lf 1302559)) (lf 69823216672815) (lf 69825498701915) (lf 141304224686273)) (node (lf 15235113123) (lf 117111747289221) (lf 59380406698020) (lf 3178833)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 10846928735012479320070) (lf 43985364631560) (lf 9076870067985174806694)) (node (node (lf 2214731785) (lf 116559775957036) (lf 2214731785) (lf 2214731785)) (lf 11745452199) (lf 6107603027) (lf 140203773485287)) (node (node (lf 6715326495144419672198) (lf 138551351017536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7010591510958326464662) (lf 1794139) (lf 17114816731)) (node (node (lf 14966841503) (lf 138553498501216) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 9371954918371161129118) (lf 3326217))) (node (node (node (lf 13221798021) (lf 1597575) (lf 13221798021) (lf 13221798021)) (lf 1450149) (lf 1925339) (lf 7449960547)) (node (node (lf 5570207763) (lf 14227767348) (lf 5570207763) (lf 5570207763)) (lf 132504104607919) (lf 50583239802900) (lf 1007699)) (node (node (lf 119307817394325) (lf 1966147) (lf 119307817394325) (lf 119307817394325)) (lf 549471593488007194) (lf 53332555817045) (lf 9445872513900345131228)) (node (lf 87046201075363972919787536) (lf 12953526433) (lf 123710025113761) (lf 3178789))) (node (node (node (lf 84122371432581) (lf 1966087) (lf 84122371432581) (lf 84122371432581)) (lf 129204361715875) (lf 13758931085) (lf 68726792429645)) (node (node (lf 1677893637) (lf 117659958689846) (lf 1677893637) (lf 1677893637)) (lf 3691405347) (lf 9003002017000365523092) (lf 2056403)) (node (node (lf 120409073901723) (lf 14227767375) (lf 120409073901723) (lf 120409073901723)) (lf 35738356244511) (lf 123709890978005) (lf 9445881521099734106302)) (node (lf 6644080675) (lf 55531042054213) (lf 7181492323) (lf 3350935))) (node (node (node (lf 112159850864772) (lf 116558433779736) (lf 112159850864772) (lf 112159850864772)) (lf 15906218155) (lf 53331750395921) (lf 132507057627309)) (node (node (lf 30238650343447) (lf 125356808634426) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 9076770979996205891734) (lf 1144050110474928310)) (node (node (lf 6375612447) (lf 117661971955796) (lf 6375612447) (lf 6375612447)) (lf 96114251522628260181950494) (lf 69825498701855) (lf 1157564758318907584)) (node (lf 55528357404707) (lf 8412634141899923931268) (lf 15906676963) (lf 3211615))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 98531217785703672605851654) (lf 15369543845)) (node (node (lf 385031) (lf 16107372568) (lf 385031) (lf 385031)) (lf 3288719403) (lf 132506252353741) (lf 1957999)) (node (node (lf 84022336846697872777953286) (lf 12885450816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34088551858198) (lf 119311441764505) (lf 8389615675)) (node (node (lf 6375596055) (lf 138552693194836) (lf 6375596055) (lf 6375596055)) (lf 106115691372719) (lf 105785658228184424664121374) (lf 3227907))) (node (node (node (lf 4630683653) (lf 425991) (lf 4630683653) (lf 4630683653)) (lf 15503646887) (lf 7969930299079227113608) (lf 1892553)) (node (node (lf 5436219409) (lf 16107536428) (lf 5436219409) (lf 5436219409)) (lf 16040583343) (lf 14430150867) (lf 9372022478413690945710)) (node (node (lf 17593863946260) (lf 1597519) (lf 17593863946260) (lf 17593863946260)) (lf 9076653868811560468630) (lf 6376087579) (lf 68727664902236)) (node (node (lf 35736342749209) (lf 139653278580836) (lf 35736342749209) (lf 35736342749209)) (lf 35738356162593) (lf 53332622934048) (lf 3260687))) (node (node (node (lf 319495) (lf 1695879) (lf 319495) (lf 319495)) (lf 828759099600830600) (lf 7315529805) (lf 16040960235)) (node (node (lf 10134659219) (lf 1966132) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 121510330785989) (lf 67076786634802)) (node (node (lf 7969822190145161576596) (lf 17047249022) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9224227823600260169882) (lf 8389369947) (lf 69827176546398)) (node (lf 123705863905425) (lf 565315) (lf 123709622460577) (lf 3326247))) (node (node (node (lf 10268844169) (lf 17046757502) (lf 10268844169) (lf 10268844169)) (lf 1417261) (lf 663631) (lf 13429788191944845393964)) (node (node (lf 3556941829) (lf 138550679928886) (lf 3556941829) (lf 3556941829)) (lf 12282388643) (lf 47834326425623) (lf 9224480056518695862450)) (node (node (lf 6241394715) (lf 15034081376) (lf 6241394715) (lf 6241394715)) (lf 69823350956079) (lf 139103322218701) (lf 141304359002353)) (node (lf 11476967587) (lf 55531042021381) (lf 15504007331) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 1597573) (lf 1597573)) (lf 11611185285) (lf 8486430125394151096454) (lf 61029808365607)) (node (node (lf 1433745) (lf 100067101294636) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 132505178546321) (lf 13503516619794991923246)) (node (node (lf 100615582834835) (lf 13893107776) (lf 100615582834835) (lf 100615582834835)) (lf 105015642841255) (lf 123709622493385) (lf 8255266875)) (node (node (lf 12819112095) (lf 126458199326806) (lf 12819112095) (lf 12819112095)) (lf 140200686117023) (lf 123710025195679) (lf 3293443))) (node (node (node (lf 10000343173) (lf 12482723847) (lf 10000343173) (lf 10000343173)) (lf 11208532105) (lf 1679555) (lf 1974473)) (node (node (lf 11879587985) (lf 12482723892) (lf 11879587985) (lf 11879587985)) (lf 35737416605713) (lf 14430134419) (lf 16175194289)) (node (node (lf 88520954929301) (lf 14362894422) (lf 88520954929301) (lf 88520954929301)) (lf 12953526425) (lf 16846135515) (lf 8389492828)) (node (node (lf 6509830169) (lf 16913399932) (lf 6509830169) (lf 6509830169)) (lf 35738289045536) (lf 123710025212113) (lf 3227927))) (node (node (node (lf 1368199) (lf 14362402902) (lf 1368199) (lf 1368199)) (lf 32438613270563) (lf 7315628109) (lf 16040943787)) (node (node (lf 7748434236364146507923) (lf 105565330604086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607889) (lf 121510599237781) (lf 2007251)) (node (node (lf 1269787) (lf 117661166649416) (lf 1269787) (lf 1269787)) (lf 16980123821) (lf 68725987057741) (lf 572024230268092478)) (node (lf 1008911880453079192) (lf 1614019) (lf 9445746397716005126304) (lf 3178801))) (node (node (node (lf 3020038157) (lf 102264782405656) (lf 3020038157) (lf 3020038157)) (lf 26941055082509) (lf 1712335) (lf 139104127639781)) (node (node (lf 117108257235091) (lf 13087752250) (lf 117108257235091) (lf 117108257235091)) (lf 837769598262853778) (lf 47834259308566) (lf 138554908639444)) (node (node (lf 50579682574356) (lf 15436734566) (lf 50579682574356) (lf 50579682574356)) (lf 69823216705591) (lf 1135028616763703500) (lf 141304358904001)) (node (lf 12013854883) (lf 125908377215173) (lf 59930162520101) (lf 3260747)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 44535120437257) (lf 56631426072614)) (node (node (lf 927837191354318982) (lf 13087637548) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 8855446076609906966672) (lf 132507192090799)) (node (node (lf 118209782161559) (lf 125357211287616) (lf 118209782161559) (lf 118209782161559)) (lf 135802505322663) (lf 1008925627905638600) (lf 16980599003)) (node (node (lf 14966579355) (lf 125359358771296) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 140202699612375) (lf 3211529))) (node (node (node (lf 13221601413) (lf 548871) (lf 13221601413) (lf 13221601413)) (lf 12416508041) (lf 1925327) (lf 7315742819)) (node (node (lf 1543675923) (lf 13422362676) (lf 1543675923) (lf 1543675923)) (lf 132503030849709) (lf 46734814781461) (lf 17248952497)) (node (node (lf 88520954929289) (lf 15302418532) (lf 88520954929289) (lf 88520954929289)) (lf 549473243359494186) (lf 14967070875) (lf 17249050845)) (node (lf 35736342700049) (lf 12953575585) (lf 141302345490649) (lf 3244315))) (node (node (node (lf 40133852274697) (lf 15301927012) (lf 40133852274697) (lf 40133852274697)) (lf 102815948431523) (lf 15906513101) (lf 68726792478821)) (node (node (lf 3556941843) (lf 12214460470) (lf 3556941843) (lf 3556941843)) (lf 3557187619) (lf 8117540287063797563540) (lf 2023635)) (node (node (lf 10404369013426501148690) (lf 16107765832) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1564735) (lf 6241820749) (lf 140204310388927)) (node (lf 2617548835) (lf 1613893) (lf 6913040483) (lf 3211583))) (node (node (node (lf 95117487743109) (lf 109961363914776) (lf 95117487743109) (lf 95117487743109)) (lf 11879686315) (lf 1712209) (lf 132507057823917)) (node (node (lf 1237015) (lf 116560715481146) (lf 1237015) (lf 1237015)) (lf 29140413874196) (lf 9076798002144061571270) (lf 16577781975)) (node (node (lf 2214846491) (lf 16913129596) (lf 2214846491) (lf 2214846491)) (lf 69823216672799) (lf 53332690034719) (lf 141304224555201)) (node (lf 8338730055520019054755) (lf 125907840311429) (lf 55531914428452) (lf 3211601)))) (node (node (node (node (lf 2483101701) (lf 10200743943) (lf 2483101701) (lf 2483101701)) (lf 10847144907794593103878) (lf 43985364615176) (lf 16175128805)) (node (node (lf 3288473609) (lf 117659287601196) (lf 3288473609) (lf 3288473609)) (lf 12819226795) (lf 5704933395) (lf 140203773485231)) (node (node (lf 7895918115861830975622) (lf 139650862661696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9076653869361651925158) (lf 6376104027) (lf 17114816699)) (node (node (lf 1318945) (lf 139653010145376) (lf 1318945) (lf 1318945)) (lf 7084410014100092207262) (lf 9371950412022486253726) (lf 3178765))) (node (node (node (lf 7231862348606289805445) (lf 13422362631) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1515685) (lf 1053962173398220994) (lf 8255299691)) (node (node (lf 1812127763) (lf 14362001460) (lf 1812127763) (lf 1812127763)) (lf 12953460909) (lf 46734747664404) (lf 1007667)) (node (node (lf 119307280490633) (lf 1966275) (lf 119307280490633) (lf 119307280490633)) (lf 12819325099) (lf 68725987057755) (lf 2089087)) (node (lf 106113677910169) (lf 12953460897) (lf 141302345490593) (lf 3211559))) (node (node (node (lf 9731907717) (lf 1966215) (lf 9731907717) (lf 9731907717)) (lf 129205167022243) (lf 15906611405) (lf 68726792429613)) (node (node (lf 3556974613) (lf 123157516910646) (lf 3556974613) (lf 3556974613)) (lf 3691405331) (lf 9003002018649834291348) (lf 2056371)) (node (node (lf 102265185853586) (lf 14228774996) (lf 102265185853586) (lf 102265185853586)) (lf 69823350956091) (lf 139103322218715) (lf 9445881521099733975230)) (node (lf 2886000675) (lf 46734143692805) (lf 6913024035) (lf 3178821))) (node (node (node (lf 112161729912964) (lf 117657945423896) (lf 112161729912964) (lf 112161729912964)) (lf 11611185293) (lf 53331750363153) (lf 139104127590605)) (node (node (lf 47830836387863) (lf 126456320278586) (lf 47830836387863) (lf 47830836387863)) (lf 34638307680279) (lf 9076798002144061472918) (lf 2056315)) (node (node (lf 2080595991) (lf 123159530176596) (lf 2080595991) (lf 2080595991)) (lf 106115691405495) (lf 69825364451415) (lf 3162371)) (node (lf 55528894275619) (lf 8412670172895966150788) (lf 130307497681093) (lf 3244383))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc27e4a478e02197c3944a458e0e1caa521c6bd0e552906518890a947f088c1738322947b088c1234a3b87161bd43ae4a398706025a51bc225145728ac1c38a358db20c92519c22305ce0c72518c62f123528be14c8a2d831e025a515c387063928a631788a6944f0ae404b4a2589521362511c1c90289284637686e10bc6284426d4a21893612fa50fc62d13451ed640e87b4943b287415f82c31235287644982cb114d286e28980ef029128662a684c28f9320743e44a17865e22c2495c92b003528562eb85f69427212c4af8096942303bc00d4a0f8956033a477c8ef1062006a506c62f1309282e48b81c9132d282645b8a078c5e231a501c7770ba5280631789a293ff230c31488c693fb1fa44a947c390261f0a4fdc19702c127e61b7874a93c3022421587a3103a1faa4e7c4a709f9272e2a689b7836a169a3f4c62b12ad032e0c980cb02391f9625384fa8f57129c27b478981de12ac26c47878ab21caa3c2c1c7012d1e0624c86c68d5f126c31cc5590979139e16581bf0785138e0d683b0880b175c4fc43e58fd20cc604487930f5501ee31c895907ca1a644aa89e10d361a1c45b807b11aa0b4c179835711aa0b4c420894b080a23c41cc809701320bd40128330880b0d5c46a82d31082252c4fd82f5071e009404b809906632524490883f060e0c1405b821b0432001c3c1862b0f0a254c3d187e50bae02243098105080901ee1f286a90d5e278446a88b705a618e44ac869912aa1a5434d8687129220fc3af86f300f623c438382f30662242c1ac8729060e0cdc1d6817904da272a198c2d305e60bd4012894f0662273c0cf870705a621044a58949124220fc2eb81ff0c261854363821b0946139c2718007060e1e0c1b687850f46022404c8097038625441a2c5530b4d0cc616982f507860cbc4fe407b91aa22dc169807b04f707e4179407b92aa235445b82d30c56254c2eb8615043627fc10b8247140a22641a4890b06620b4c502884112962524490883f05ea01ec04b8099136e1dfc3c187810f0a1f3c3d182b101120d8c1d5407b81a20b4c50288990db21b54420894b12462524490883f01d626dc4a687870f121fb403d8347140209ec01f83d707ea17cc21f865d0cae1474215407b868a05741418a0300f610fa502c20305e527fe315895304760bcc17a820311321b6436a88411296248c06889ff012e27f40318a0114070d1c0fb81590035280636c86d7068a095c00d810d019d27fe03389fd81be21da4fdc3570e0e0ccc46a82d3129220fc485839f02ea272c19b872904d60eaa4f0c63912b21bd44f0875e93f3197c2fa49f785aa0bd24fac1b9075927ce24885ce93c30e5447889e1116d278e0d683ac93c31c1c1ab82d506720bd40b4872a8c73278436486eb0ebe253445b863911aa0e54403c8f10ccf0b544f2463993c21b243af88b70dd2254c1f2869912aa0d5c375894d0d9e21044a58923081e1a6c1698639129e2764280463985a6175c1ab8725124220fc24d8307060a1b1c0818105043608644f1863905e6080c10385f1000e12ec3bf844f0f02201c33349e39082252c4a48921107e17d42f9820707c6001c3c187870f0a1e243d187ed0112026404b839911e21c3c388842a93c30f9434a89e30dea23544f088b693e30d644e249ef82e605bc038815302a227b600380890f0620743d149e38ebe278c45b49eb85aa0b4c478839511a927a600389e78f121e1a4f1c3e50d2a278c46a89e185a6279c39e89e105e5279e4a5892313b625344f2c0eb05e9278e1f286951296248c1ca88f105aa0bcc17a89e10e7a276c075894c93c319ec33988990406254a4efc2d505e5277616982f493b715842b4843e93b303dc18349d187160e541a843e58ec227441f289511216275e1ab89c5836a0eb24e1c08d011e0e7a1f2c75b138a25641f288990de225544e186550ce6254c2eb85f5040622da4eac00708561e1c40c87ec93871d6c36489c512b227441f287611296248c39e855f0ace10fc4e1833f06a1274e2b2873c93a31d6c37a88d50de6253c3b083571082252c1c7838d070a025c47882db060e03dc0808877065e0714033814301a20bd445b49c5907e24844a4875b0ec20d5c379894f0dea2354378895507ca22644e289cf8c56254a4e2c65f0bae17d42f987290e5e08140fe86bf0e061c1422583070856040c3f98791800e1e4c3c843e58ec21d6c1f2867b12b21bd446a86550de22554379894f138a242c1c289ce938b19541338357129220fc39486bf1389273e47889cd8e0e1ca21f2c75b0dea235413386f112aa1bcc4a7876106ae252441f83e5072e0e34478890b05b627164e58105060d0f963ad86f112aa1bd446a82670ec20d5c3798841129627141f2809702ea0e3c4858949107e272e18283ab075a086c05189c981120ac43d0881b0f9d0f9646a894f06ae2524490883f011a026416386b908ee12444a889cb12b2272435d87070e061c14478838512160c1418389bd0436086408180890c561e8c4a987850f061fac003842b0cba0f942f949cb869e0d341cf49c9860e18ac4a985d70d8e13944e3c5530b45271616988b693871a5432986d50eb527061ee84ba887710ec00d49bf820213ba4dec1050af60d8c4ddc4ed0d8a0c1a4dcc5410ae6169a4dbc2d305e60bd410381ff01ae001a4dac3ef09a9) (ReplayFast.packedGroup 6 0x2a6a557c473155d2ab63758aac80db012c036449588de1252249c46f0925125e2378496823f013408f4121809a048208ec04d02391a8e23a86a2845b013c116459d88e61672258c3d309610fee1e783fa87fb0f3c1fe46a188ea1a82352c4750d4917ae1ea85ea8b3f11cc2cf459b88e6166a208c3d108211a9e23a86a6881f0f4420742a185422cf2549c4731525032e02680ca976b0e2c3b783c29767175c30a4bb196221caa5d7c55916951e9e3d38088975b042454bc007152e1eb25d5c77914c11f6e37a871f0ec90de63ed837897531b543648608974f03944fb47838f06001a517c05f048d02be0578a2e974b039417a4ba38d8617d25d0c7010e4d2e7e08c83208eff001c104877f10361ef25cec6c305ed2e3e2ac8b8e856f0b1c15b809693cf152c52247eb800e279c3db47cd88561a3c3f5881d101d1e4e129842b0f261f325cdc0670ec60534230803300fd2e6637d811b06412e5e36f875e972b14bc295875e972719343af82250dbe0c7a5c8c69b0d712e3e0758b40971b00744f44b8b822e13e25a3c8f5168d2e2634a875c970f115422f86b883e307c40f786e6970b019c0a14b838b0615fc4f04b81896e12ea5bfc8a316fb18ac4534b7b8b4610542754b798d3a1d7227fc1150b2613e627c86d709fd1f6e3ed80888f4f204c3d34b77860613ba5bac8fb120a15e447c4b738cfa1ae21ffc3cf07fd2dc634a866d0d712dbe07589dc93b30d5c4ec4b6d893612ea25bc6c1096e17da5b5c53b16952966190831f022629625b4c225063d2d9e01c80f496cb0e241c38096944f0b24513464d8dea1d843af84750dbe193418f82270d452d8e1cd839d012d2d8608b814a96bf24fc21f4b5d8c561a123b1c06701651d863b186d30ec12d6e317851896b303ac5784b578c5e242a5aac65f0e5d2d4e39586bd09752d4624d84ee969f00c41234b4d8c56265a5a5c7010e552d2629d8b06968f20c404b4b45922e2d0e315891a96832a0417a4b3f81ee15c427d4b3d8c9e098a59dc4a10ae613aa59cc7010e952cde40d877f000d1f8640c87e0966b03dc277479990321e62599c6f10bce1b9a598c6d30d922cbe33c873c946f0ca451b4b2d89fa13fc256859c9657118403e4b2986b20eb2593c0eb160f2c1c17a4b258e0e2c8e2a9872a8fe71fcc2154b2185a60c2258fc6d709a92c76253850509b12c6e2b08538945b0c8c19082a31459137e072812c89af135c36784de96331b4c18f4b1787ba12fa58ac5dd0bbe2752589c54b09792c4635e84bc961b0b4c17940f981fa03e44f64ae587ba2b92583c6c509792c1608083069583100c30b47318e62276e38989db160a222a3d1c7a30111298e581890493b71c4c4bd8715128e2b2c4c489db14c61c6448286dd0d96232c56089a707e62bfc26e4ac18e262b0448f834f11561c64586890495d3175c3094ac18e261c5438c8905128e25ec53188cb15d22b2c4c489db05aa2b0457cc0d105e92b0643389470dbe1b7436986cb09ba0fd41d6835706b223a4196831f06422be45604ae98e26232c3898719120a2ba457fc0d113ed2ba63898acb13122c1c44586cb0e2a251c4bd8a6313b6067c57f899f036a247c36e84dd07ae0fcc4d3834f1156080c5744b0f86ae0f0a574ca1515d12c364658b0b8406277a584c1ad123d2c1e3898b058e3224144658b0385aa2c0606f82f495ff1b7436585110ba6114c26a4afd890202243fa881b0f412bee08880ce95f3085c11188e915ef0b6c1ac830495eb089c18f4af3836a0ec2578c49b09792bbe3ba89b095db11743044ac5958a269a575c11906451fb63f6842a95d326b4573c62513612b962eb85f295c7045c27e4ae18372049a56fc0eb15bb153456b4adb8bee1b0425f4ad987ba288256bc3dd09852b5608b832095a70d5c18f4ad18c5a269a567c117065a0c82566c0e5097d2b2e38988cb0e32199c4824ac98c56269a563c713158b18ac4d84ac3826e091a560c10f0035299628a8a648fdf088c18f478d88561e343f74abf853a07b4132478583821e1255ec11706452aee022804706112ae63808a6c956f17d435d8728955b15845564ab581ca0bea559c53102c12a760e282c915392ac6044837d0fb71e9c40987da955f06440578096955b12a426e4aab8226025a554c7790392174a553c19f07592a961b283aa954712a426a42bb8576025a550c0f109b529463898a5089eb00cc01b814509ea109a54fc2cf057a025a54ec32f07852a6e057829b012d2a662eb85f4952f20743c1440d8822189c20641d38e021ca20e7c1cf011a074a54ac6350c7a17ca549c1970a6e1672548c49b09d92a3e20d80a108312a360728a8b85ea1b1425f4a898e1a0cda543c6bf0e9529c615f8a70950b0dbc1834a838d121d1a540c6bf0e5529fe29d84dc94fb1fac2154a7b8dea0c8253cc3970732025a53bc62f133529d63b48a738b221bcc3af4a718416091a537c62f1361293e2898a4e8f671ecc21587938f261fca51cc2d505f10e061c08a3894db15e43a54a6b872a0c82534c22507220c72533c6e109b1299624285d294c71c5438b843e94c3122c28a85d294bf0e341c7809694bb0dfc1904a5b84460c8a52cc225012d295e22d84590e792956389873c94a70d3447d4a518d321d72527c5150a1a25fc510898a949b1c4c374873c94971c7c1a34a498816)) (q (ReplayFast.packedGroup 6 0x136c01881489917158426c4c8987e22a82643c101160a321636284ec9907100c3094c818d0e1d6a63fc1910b3d31f60d7812698ab31543ad4c7b81ee15c45dc4c7993b6309a63bc161068d31d61b18c7383520eb2638c0d1033e0532636c2a3054a1d7214ec29d18d931be10382f698db07b413142bb859a0aea635c2d306ca0c1a52ec2e514b931a626a8c6789b2319601d83fc926f24dc22c8bc498c71afc3a44aab86562d9418f832104562aaa630c4a10946275262fc6fb022e273a62ec25f03ed316e17382e9079d2dce3f685810f1d0b7e07f80fb13d90b7616e82df0f050b1e163848916e531662c887aa97131c843b683950dea2e2262bc6cd0dc2136a34fc69f0eb93156343861298a715e43a34bf189862fc41ec89e098a317cc36084ba989f150c395463d8c7a1b1a1b6c36d06d61e3a626c54b0e55312e24f84be989315c459c4c4782f2061c2d3417786ba05dc1d6494385c2250a0bbc1770671311614687cc985b17642f940fd85b603f46164c438d82185a620c6950e361d6a61fc7ed0bb627a2405c36f0e9110ae332842b101530f642e893d13c130ee0db83b09873268c4cb876d134d30de0ee86c694f70e2c53d446788ce11ac2d14c3587960f1c25d4c33957620aa618c1b70f1d30be0d383ac985b0db41834c2b92ee00640078017112d30a62b8874a8813257c2044bc78e2e1c5443d800f178d309e37486730e792f566118bd4984b2f4433c891a8d0719ec3418b5e984719cc33f8b5f92e62d7a5eac9a312d619e400c800f17a9303e33d8c0e9843229c33988a2983f1c5438b8bd2983b06140934bc790f61c5438b8bc698370b5419c4c1997ee0b6c4684c17808a010c0954c15982626c43b9899e98271da43b3899a9823111422184c2981f1a044d14c0d87a60f543734c0b88ce11ac2d44c09897a112c25f4c018eee1dd44cd4529893a05542a28c010a51301e1e583c7097d30160d3835d0759300e577891f0ece246a577c76b15dd300624e851f09792ffe2bc810a97fb2a5c0854bfb82f605f43a54bf988da11ac3a34bf787960f343634bef8e1a15f45f74bf58caa1cf25f9c35f0e952fc624e853d09792fbe1b9874a8813003c2044bed86be278a5f5c15306792f464878bd082530114021812897d30d9c1b4878e97cf1c341af8a6c97a722ec5e946478c8e1a8a5f2c8d90032003c00b884a97c703845f0c54d09792f7e3868a6c85370a6c3514bd988fe11e45ec4bdd8f1e1f9c2034bdb8bae185a491c00f12452f662ba857d13c1079612785df03c92f5e44d88a70cf22f260078bc897ab005c4094bd38032005c007881c97a3006400b800f10712f3e3878336979b190404488150d1d2f2e32087cb800e1f2c1294bc9802e00644014bc78032005c43a49238032005c47744098032248a125c24b13d90f9623483e508112f1636586dd09b12f0e498896510a227b211bc217061203dc0a28237028d2f0634e85e50ca5299e3668a66977712a42c68bba977f0b9412b820b044607dc36a8323063e044c1c8809700ce0b041234bbd81de043c086814314d2019c04b4bbb8e4614e25dcc4f909f61bdc2074bb78dda2eae2f086e694970b941ca8a4a891f01a424780b2936b1bb44da4afb81de2bea58dc2d705b227a253ec23b048a0c7a52cc45f08b6137202fc05f0165251e2ba85790fe61e3425287911287176c363493f8dda1822086c2ed095604340ac80ce92771cbc39485470ab61c0c3f649378d961b7426d4933829a050c2838120925f1b4437284dc92570b4c183492785a60c12491c017108d24261e784dc91a72cdc4f487bd0fda1974104402d8a1a00b200dc85f003522d642988d2912f218c45a4875904221d2425c82d112d20e641a8838903b20a440e4847909624aa40dc84f1035206642d88189027215c409480d90ce2032401c82510051fee42087fa907b1c5c58d440d88e2103221fc847087d1fc642287f08fbb01043ee43d180a20f421e2c83b078910462388410881f11c4207440988d21022203c469080d10261e48408880f0f24203443f907a10fa00cc019087d003e007843e802f005c21f401b927e006a469c933003522d64a1801a90eb21d400d489791a6006a41cc9090035207645a801a903724bc00d48199276006a409c937003520364a3801a9007225c00d47fb9246006a3f8c92700351f7641c801a887310e400d43d187a2006a1e2c3c500350f4e1e9801a885f10bc00d43cf879e006a1eac3d500351f563ee87d48f8f1f743e3479d8fba1e72215c803085502264018088800f200c003479b90061e6a3c5c8130f151f0640c87c08f5f20643d747e790321f9a3d4c81d14f91e0e40e87828f43206c3d047a590362032252c7fb094910ae3f8842a81131ea404447a18f4202223c7c7a50111001e3c780068f171e2c00344f5865a296207cc04501f100b601684f48f9b11b43e64b15879a2c52508c3d51421139e19784e6967b07245d54b1b89522c6a206c3d1081929a61728a68950b0b6c542421d808e0872083c045020d087e023821e894b0f2c252469188da1a42240c46709011a3e236868e8b1311ac2c4458588d616122c3c46b0b0d0fae1e383ea87d30f1c1f4405b8086016a02cc04300b110260248408880f0124203448388ce120a085c0450215042602281088fb70e543ed4a9b88ea) (ReplayFast.packedGroup 6 0x248e47a8922821b03bc08647238e421c8a206c051081910460288410881f01442074d6d8da61b5414f82a70ca535ae1d583b106b606ec3c74d5d92f6003c6ae4d698d8e185431f86909acf175c1ee85f69acb0fbc26d4d63820231f26b0c08d00ce04840a54d5f87c2081c2fb4d5d92f6006400b880c892b114c24a4c77868e064c63b4c8d991a13ba6adc37f05ca0c7a517c20f145d1086280842109f5356637283130a012e665b28b99012d355e172822507220c7a6aac6e509ed2b760708adc9aa709443224d51895e04642804d4f88fe06ec2d54d4d88fe16a26a5c5d7158135261ed83e113a9351e2bc8a6d0d7a13aa6a2c32303320c7a6a1c7010e8d350638f83950eb934fe174811e9a7b1d743ad819d0b35323e0fc8c8e9a7714ec397445989b6136422c83fc9a73013402783229a6f08941cd831e8c97192c37347ef85ce1fba370c6e109b9310e62184ee9a6b07ec4f44d3386ce1a343a44d318a9a169a697c7d50fe534b61c6869b0eb934ae2be874a9a5311d4239875a9a4f025c52f83c303221d7a260c3cb078e13021d3c1bb074e0cdc0ec828713d934962c6871d0ebd348617382290645347e12d81f6805f051c017814a9a370b9c1e84d0d81d6037c43e4d0b8e022c8a575c2e915d528d64d3895b13122b7c465431d946a0c72576c4030af2184c35d87468e471c643918c2a88c7118c5764c0d8032005c007843f05de3032684c7030cae1ca2659c203196d30fe25f86c10be520c61698a048fd715042ba85a68a4f176461f40839a36240c04188eb1a3e1fac4378d1b120632cc47d85270a9a23dc37585510a8214ec041882f11da23cc35f86c310620bec2fa85f701a2039c32a83d71636135c26e87ed0a0e1b7431a88f90e7a314c60148319a36240c0418d0b11d51fae68d8d0d1205149e65988fb105e23b4418886f01be06bc58082fb024e05bc2d382d705b2081c62385270fd520c64188cf6864b0cbc16482b916ca025c08983249063020c4758d1b120620c46844b7b821e286a418c60b196623ec69088cd164e23dc418882f11da23cc1018a99142a0bcc17d844d0cb21b1416b82d901ce1f7c4f484130fda103c5bd88f91a47045c37d8507139d348604188eb1a36240c1698d1f9a160bca68ec0d105f11fae3f581569a3732cc47d8553105e23b4479872f0e562a0438286570cbe0bcc68ccb4103fe081c06b88d29a2f154c06f8b409a1f0f742ac8b52996720bc47688f31a1e240c68a81ff040e32cc17a80d713d224ec32e86570fda331e2a38cc699671afc5408b1b1965345617d82f301ae039c35f82d7150227a4659c7290a8e156c6594d138406197c688c2f30d7e1ca2687cd0f1a1a21ba687c08311d61ddc1a7889104060bcc17d86c301a203ac2fa88f70caa14443758565178a1cf2686c08311d6037c17d8d0b840634261a7889096f715cc5bd4aab8df22aaa683c69514752e7626a84d907ae03445ce85f68fbf2cdc3ef83e899c31534593408399c2020a682c0f111dd340e04f8ab099c70cb4089814a98bf05340c681488be311341f4408398be020c4788ce3105e23b417982fb0bee17d416b82d901a203ac06f80e707ae0f6c4f488f710de195435f882f11da23cc2f888fb036a0eb4680853b0aa6150426b89030fda141c375863511f213744808c530dba24143b3873c9a030a2c2d585a7014e06243c74c5f8106338c57988fb05e60bec2fb80d101d6037c1eb88f710de17c628884d70a7615945408902810723c4671883103fe081c67b860b081e33fc47b808315e623ec41788ed11e60ec41d581a3035a06c443785110be2233462f88f90806184c30b8295043a1f043c745f185a617c417a8cf981ae27a22f8c3b10756068c0d883610f1d020e67f88f7040e07fc671882f11da23cc04180d101ae037c00389e910de1f4c68080a7013e107c20e83d70be2100c47c8cf90a0e136c375893b120534066718cfb19d9020e67d820705ea0b6458d87b70fa233b404181b1013605b40b9852502ad33fe0758cfd87ba2a2a4e9c6eb13a533ee14682890c2933e624c84a711ee03ac58b4cf791fe18944804a518ece1bc45284ce39202175c6714cf583fe081c58d878319e7035c17a4cf185e61b0c2fb4cef83fe27a2676c203056133ae0758ad8997b32f43944ce98d321bc43ad819d0eb9339e050809d0b51339662184ea99c7189447f4ce18c5e2402546c3dd1519337e0eb82f299bb1c0c32d872899b71fb40eb89e899b306e41d84a438a96290c5894cd78d12278266ac40309e1334e3fe858699a31b142774ccf820204aa666c0d313d1332e36b84da999314fc663c7050e5533163958729089e14fc3f64cc387560ec463a836103762782660c1bb076132fe2bd857313c131562b88c54997b1aec2f94cbb85f60bcc0718b1a99731e8c3c787831636035417a4cb797460bca5cbc18d03222e5a65acca10be532ce32b87ec8c37085c30d4cb18162109a657c367195b0da44f04cab835e0d12654c2170c31329e05b8106994b045c57184f90dca1d441904ca38f5e041a650c6bb0e4d327e2bc857b156132761eb85f2972f2e5c1904c9b85ce1be41148326965b13e427e8b2d0dca06745cc4c938e12324a64cc49b09d5325e1f08b1a992b129c26a4c938e162782648c0530839323e1558246991b1b04309403181e2))) (q (q (ReplayFast.packedGroup 6 0x36ce2b48da89b630e5417283269b5f089404b4dad8ad215846ae4d1b85d2346a6c3cd870ba5362e37485671b1536ae00780170032206a6d4c017001e006445a4a7f8dba1b2c4fb8a4501a229fa1f9c3f907e6369e21f8da5802e00641e74d9f802e006400788189b271bb42b48d8b8cfe29526b7c3f1079d29ae1728a6a9a531da43b689ae9983031c0794c6587e2135a606c71f1819309600c87fa981b0b943734bbf923619ac6124bbd8ece309a2ccc9ed0ebe1d742cc8ba38d36025a5ccc04d009e0c725b2c3570ebd2d8e0688126965b0a2c65c4ae1842e0d5c18e4ad58ad22f42567c3cf09a9180e301873c937f26fc2c4490f894e243a216c42d1b25289e2168a26864b10b41924aab885a3032552c42d17312a7e2168b2c94f310b455542bb885a0aea007c42d001d005e216801694bf10b45de4a57885a2efa00cc42d003128b62168b64815f10b405749ed885a2d8a4bdc42d14f125de2168a5e89eb10b427a42b7885a0ada4b9c42d145925be2168a9e8f0b10b43c24381885a0e0204bc42d012d17e62fc83d709ad25ae0ff88d292cf0394570496389aa00ec26c495f89aa136452b8c64929714d437349258bca1c846b7490f8a0a26d247ac3ef09ad11162d384450b5123661af83ac917703dc44dc2e5064521ee1ac83aa90871bec1728ace8d6f03ac25e4677880613aa274c1d713d911d62ad872e88e715e454844719b160bea237c5791395119607b84f0886f043c19144358df62b52216c90f08e225dc232846f0cee11d44b987730d720aac21a8437085a11cc274897b1086248c38c89d312be1adc29d8b2711751ade237867708ea25cc3b986b70d71210e1af83aa88e711bc33b847512e61dcc35c82ab11b236a41d5446588e225dc487896708e6119446c834d13e223d2232c97312ee259c21a8437085a13a44bd88bb08ca0d344914239864e08e419047ff814e2782232c925108611941d3c2d517de277c4fb835f0e1a0ce401283ab075a02e41d344e98dea34a2239c90f12e6226c45d8967124a210c2328435086e11cc216847509d22364315896b04060bcc17d89df0d7e1b0c5d189230bee198432c87db004e25ec58d87ed0aea1d2c5f48585855e3302274cb0d0406367a238c8bb08e2226c4b98d131b3d11c648788bb12e6099c274896f08e2161407382fa8b0b081c6cf44719b4e25ec0e9844f12e61684492884308e20bd458d8cc70ffe1c0449284650b0911c623880eb12bd11c66d3897b03a62a9446c85a104ce331c227870112e62494421846508e20bcc58d87ff0b0b1fb431a894b0e921d1c1b4858488e3113c4b98925108611c423280df10f6348c4b1894b0856035c6cdc1ff13a925be48788bb04ce13a42a9896689d336ac4b3897308e611d45a0872f0e562d2c54086ff0d7a1c143818da512f60bcc46c8c751b5a0d5c1b087650de21bcc4b7896309d20c0c27784031b3536b6012892510861194493892b03ae02dc4694dab9b4e2d2c4bd4da988e611d41ab836512f61db43b04aa5924a210c2328da712f61c041b28aa50e961d240e98b4b075a18d4146844f0a3e2fec05189e0929718dc31a865712d618a430f894b190625ba35bc46f08e60aac35b83b1033e173a6d3c67712e611bc23984750eda1ae43b08d6985560d5c1d544e9908611943958a810d761af418486171ad213a440b85a71b3306ec1984cf987ba2d4a487c67712e611bc23a890f05961ae43b787790eea25ec4b38d0b12ed2d7628387aa8cef25cc5ae867712d610d43388d710caa18944b78d9911b2175c492884308ca22ec54c872903fe081c382870313ba17cc397844b19f21fb26ccc6550d6236626d2c435086e11cc21684750e0e1c0449187db12f5366639486ff0e0236644bd4da38df61eaa6d0c2af13c1367e315896a9b2f0b4c1b2830496bb226c4b98d97086e10b45ae4d9d8f520ab415787a29b2f25cc21a84371b2e2f52694c7130ece34a26cdc62f1295366637a8d289b2f18944b78655117636561018a989b1b0b6c6c64d939a8a355c04b4c9b9302039444141338df208a464d8133063d2cfe59f874a9b232cdc3ca4a97952e329a6c7c2d3160936361b783049b17039c58d4d89893212f26c3c45309ad361636f8d2c9b070b5419e82f304da1ca26c0c201163530fe1ee8c3e9aff080c17d4d7d8e960a543a34815811220526bdc6db0ebd35e632f872c9aef18ac470410b8f4e1ec40854d75934e0d944704d739a8a0c7c0fb829f074124de33a866918551c8e49b87229ae319f43368c2a9adf096433686930ca519263908649068d35664ed8d518dd6158439e4c23840622aa5c2c32f1709251e5fb89468c73038431c4bbd80222ef25dfc013177d2e5e37a8b9697e317a4611494788d6251a260c4c117e1349e6948d269a03302c6804d49878e35225ecc46b17b1327e2358c9e997f11ac65f42df808a0b7a5b9c46b16e52e0e2358b828a531c442944bbd865a2ef23efc3c70fbd31861e58c60987b25c461e4bbf865a2efa516cd3914592e5e1ce8b96989f1c1462741e585c20792517c2c1145d34de36c8d589a5b1dbc6964c5d8dea34da571c6fb15c5308e1758c5c977715745dd43e580920f9257dc4af15f52f5e3388bd695d71bec57546838df63542338c6710d0530863378c22981f303c6104bc18e362f025e4c89b1791) (ReplayFast.packedGroup 6 0x130610b8d4a88cf2b9c23388b1098215c42bc89130df6045c283850d1222103c28084990d6d13062338ae71232130407b811712262dd4488851319aa242a5baca911225130623388b115ce246419684c112262dd448885131216100c570c4eb0d7a1b043a58ae10c2d2dd66da89128983141c4888ae7123220cc486850d12162dd41ab884311d61c345f783710e8e1a242a680eb036613025bacae70a1a103c37d8e130d6f153435b47b3840227a2233c46715ce2dd46ee87b301ee045c3ff857919af342c4c947b396ea119c5738e330a2e3394060c2fd02461ecc3ff80c11a1626aa060c045065a29a417e8123195a38dc7108e091c7603043d78cd701a20bd435f86c518a62fe42758689080633144ac4cd785ca0cb4716835714662e6419086c91c6a018c0a1819f181616a41d880a717d11ece71c8e1f1c5e38846ff8e0903a62d2c3808d430182113c29f8bf90d121eca5bac467065a2b9c66b80f7022e043c09d8ddd16ea1ffc2358579131e22fc42681b519e62bcc15583ad0e8a2e345f48e41855e0d3444f4b8d925a213423881f9048e085c11186151036177c5c64e3f918638f631588c68fff1ffc4628859127225b44aa898f036a33cc1d884ed1c120eb40d986c506ce2fa404482f505e61f4c0738d3505611ffe7108e3b1c3613b427886bd094211a43a587471a6606d41b48689076216a422287fe9c77253c0da81b31c120eb41b38d4696eb38e45ba846b0af222fc426892d074d38e670f8e390e960d7c4788cd511f138e635e870d09da23e266bc46719ae37762898a0c95070d9c0538c931506278266bc46715ce335c672c5790aea11ac1968e33131e22fc426892d129e06d467983ad06ae0d9c3a2831d042e185436185dd05ea2f6407385ab0aa22c5266bcae719ae231442c893912da25540da81b3076238241d68be913520d9c23880890fa618ac67689a099af119c71985171c4233944e28e09036a1fac1af8367181616a422288f111f220bc23f8cd715d93396656832d14d238dc6ee80d101e238e41ab8a33063a1fec40d82170806339271cca8705e938de71082fd0246004405a8a5f021a067c04b8c0b013216a422283ad06d20d9c6a38e1b06622fa43fc87af0902041c66a4d47888a302c4268c9306621fac3a386890fe532b641388b3117222dc45f8403036a2bb4344868d1a8e2cec0d984451959377617286eb065a0bf40918e211c5a0d5c1b4836714662e6419086d71c6a00740318143033e302c2d385a9088a14ec26e83d707f20fd46ee8e1b1c6e07440c8818b107a0ec400780a70c661e9c19887f30f62128406084ec9c6f02643d087950fea01646fc84809bbb21344a7898d08fe33cc6ee8a149c6b242429d89b69c5b0cb4713832d14d2012c0318067012e0e4c51987fb1c5a206a719c507036a23641d68e3191ee0d5c4214e2f915e2f9c45f4e2d8806351a6fcc403083524261e989089a630ba46fc446788ce14340da84b31c3215e46984e2b8c5e26426d7cb991b5e0c72233c4b30a2e045c37d8ae708ce034471682e51c560d7c67088ae9c5b12cc573832d08ce034428b81170df60c841ab8e2b881e2f865f08e1389321af4614850088cf2b9c2598517022e1bec207832d1c261b9417482e705ca14042b8854d08cd38a635d87410c29384e19684b30a2e045c37d83210646088c1ab8ae7081e37e470980631c4f2a9c0a14e2599c22312233ce1f08ce2fcc4784e1f91fe2fce3868bf288cf30d42d38467033e050c03187dd11de0d7c70f4e078806381a711cd0b130d328e6518be89c430f241e5892d0af213aa70fcd4f0b4e168c3a5874d035211e43468c929c3b1ec40834e1b808a01242784e19917e33844be4e17855e0ec26e6c04b1b99385633c8bd29c27207467088469c1f2f9c47e4db58a9a2d6245dc9130af2089c37c8e0d0d7a1c3427688bb11d52b9e6da8dc11c1e2b9c37c82270c420cb40da88d9075a0d5c18f82e51c23020c47e4e0f8c4a231a706c579044e1be4536874706ae1a1c18f86e31b8d3536031801a836706cc6a64e0b834606c43c74cf385b233ca704c36918e50306653810701820bd2703c57919312f762348bdc9c0b01140248b511099380e16c810688e311c41794e0186be27126ffc99317ce240a6fec9f711dd348637c8d2097030f745c08ad688df11bc4c64dfb9afa1f343a34df9895e04640678a930d0537de3b689a894b70cb408b85071a46103c0358a1b029203c468d8a5b103137d631288869be7106c54780589be3080c4504031822e141c691803107a1378608b85071a4600bc68d4aa1801e00646f04a2b8dda2a82115c32b1bd208ac5154ded865a37b2550c3f9154137be113832496f31c6c5bc421387f2084c49f4ded844e0c726f5c067029537a60e281bf012d379e08b8a5c9bcb0cfc1304de386ae0eb26f0c01710e9377e0a3814d022a019c04b4949907e24844a489531bbb33bc3c74ddb83e6194a6ecc00f002e00644094dd7822a0e7a6eacd3913da13d26e9c08f03a12ede5db83f29ba30d5c3438dcf8ae21d8202ec05d0299373603480969b97018c0178149015e00e41234dc98476052a622c6351889326e64d82f49b8f103430e4dc58d3a179430e4dc393323706312899a9b7f18ac4d44dbd8cde18226ddc62b134136e631289909b6f24646dac6251235)) (q (ReplayFast.packedGroup 6 0x2b3c03580c101ee1ffa567ccd70af222ec70d89c506ce0da4237832d159e03dc08987ff09da13c420986c508d20bd4068814d033e07442d4844501322bf2567c32d0292052c06880f101de067c17a89c505a20d5c2d38b99064228cc29d86c90dae2b3a54fc32d01361bec08b8065153e28fc207806b15a611ba5c6c62d1c1d2b4e50d80f107a111be23788bb9a162322237cce11c45119e196809b08ce20d423787cf117511be48c846f1226290619685791c8a2902237c919065a026c37d8a9f081e0cb437d8117013601ac0a5846f042e2a7c541c4010c5a2f6c48b4a4f844e1be419688bf036a24b44268961074e23e41d682e515a5275e2bc809b065a1be472487cf044e383435f86bd05ea13b406880f708de051a233c09b08ce0cb437c8e490f9e089c37c832d1b7215e47068be70d7a13b407b8ded147e0c8c44d8dcb05d223ba3e7c2270df20cb408b8a9f15d637b451f8dcb07a1119e23386e90dd61b24368832d0136383c7288e250bae045c54f83230802085c30b446788ce275c37d84110da6026c54185790f9e231452785d7036a01ac2d485a708ee14ec213862f07ae1df45fa85f28f9f15e47108e1b171a25b40da85a91c120ec41d680a706ce2fa43d084710f9e33b25c6c5791c360cb47258ae095072a0c23389d70df61b5c04d88bf131e38ac0da83ad06ae0ec42eb892d0bda0cb471d8cf30e8a185410b831d021e2e34031813108b12e362eb8615042e0aac4268247171a07e4680853b17392a0e4eb86fb065a3942233c9d70df6026c2338e4f0df62a0c52788be95071bec17e8123150621644b6898f12aa15e40d981b50ffe33cc7048ca307592a0e37d8e211a3e15e470d8a829a3f1bec36b86d90daa0cb44c68961109a28ac1d381b515e623e41d682ab06ae2e646b780671c32043c089831b1036025c1068d1e9c330cb45198daf021a206a6b7c6d714561bec1968d6f021e0c6c40d820d048d35be1968149146603bc40d446793ae1bec233862d1c3215e471287ff008a3884541c1b518162a0a6a3c04b029132b654884f1080625324ebce39140e026c19689d71c7232b47288e49082201ac1968d4710b224e44b6898f074e15e40da808305ca0eb42d4835708ee1fbc1908427021e35ba6a3c5d7065a38846a3857915c2386c7254d479c420cb44b0884d1c120e9c0da8af311f20eb467d82e506ae0c7c27a8217013218543a28d469ca338642bc8e2515c2386c7108e4b88d22a0a656c32d022e026c71c806b029611bc10b89d7147e32b454f840117b63892237c89b08de0c7271cc9d7065a392404d840f153e394471c8e4b1ca727141af80829ca3231445b8e47117d39361ee820315b5275e4eb8e4d1c9f18b44d0896910aa24d4541898c9c9b01ac1968117147e18b46568e0f918633844c04cad822e129c50d803093af0cb4724809b081e2a7c71c8e4b13ae383a527c579195a23124ebc32d149e392c4eb86e505d20b9c4e28a2b06be23ba725c32d05ca275a71cc32d117e263c4b0884d125a2bcc0da8cf305560e9c47c83ad1c760b941ab874509ea0c8404c8067021e2e345f44a4f9c32389452789d705ca27146708e3893af15e43ff80f713ae0c82724c04d009e02440498b9911360e82723c5791c8b100c570c46515c1390e1a6888c953f045c54f4ad58ac22b52712ce25130538e61af88f69a3711144dc89e080cb1bec08b8a9f1c6e052420780651a3538de37d81170292051c05589729c6b15e42764e3385ae38be22687de9c5b1c6437586e6950706d42bc83b11c120eb42d4844513722a0a70fc0a70b5135963768d649bbb11dc2d54ae78dca346c571409b81362b9c4654d43901e1a42573c09b123e267c5738d43132a26b46ee89890a26256c54b89ad1312144c4ad8403065a03dc089813b09de1b143608617042e09ec4338247057626c254bc403128a219419682fd024606d467983ad06ae0c7410b86170d861b042ef82f509d613bc073857b152d381e25180b709dd37fe0eb86169bbb026c6a184b314de145a6e9c20b048e0ad416080969a87141c4c4899f1a6333844654a4f917e22dc70388bc88df063c6e983a088cf11bc4c0413f844a091a04dc467122a2144498896515ce266419688c1027e03dc08b81130276262c698851312fe2a442bf858301d633cc4fb82f505f6293c35f82d7005234cc4f48bc30f6e382c0ab83b1013605b2698c98b1182214c4a8840309de1b1436086171336085c15d86b784f6091a09fc9990d6e29dc09f4c8f93d21e0c3f687bf18131a2410e8614827f302409f898b10a224c419682fd12a2145c20180f101de2b8445a8ca919ca088c64783aa9813262c428893112ca0cb4698851300d625fc0a1849b033e03ac59383ad149e0bd417d8c090a8a0d5c01486c316360c743f682170d121852698c98b10a224c44b2832d05fa25442018cf315c215fc2c18ce519520eb41d5819f0362050c029841d0836110c0148b150c2e33ec0eb8bc299530d5c3a28ca90639339667982fb05e6039c35f86c305ae34cc30b8b758f061efc10e46b790a621444b28999065a1bec283850d12fe103c4a886b701a227dc47d8a6910860e4c04b83570132384c25e84bf18120f7c6798545075a0eac17a8b15034633ec16b8bc28d6f0cb437d8a3f1a6222d40318143033e236447d8de31085) (ReplayFast.packedGroup 6 0x36c72cc2d905e9235e07582f506ca0d7c466882b11a2235c5f48471163608041a6888e9caf013408d80969cab11c471582f49ca30b741834e4f835a03840934e25975e26ba635cc6b075a27747128b0c9c971be418f4e498df62af271dc34d114d30c61698ba4984b005c0078c24834f069c6184e39866e077c10f4e2d878e0f342f94e2b80522c6a712c17909d100ae038820500aa00aa701c5670e792b86033814c8f87175c201849b05fa1b1c7018bdb1a660b5c3d887c304391d0635d874115c1380e24d82fd15c21b1c5a885831c05388e4aa8e1f8c5e26a270cc55707c612ea706cd6f12b137d636a86529bbb029c6e0c09f083936f631589908e831d043094db98a162e2a6d9c49b0ced36866fa88849b3b18bc43b4d998c56220a6bbcb9909ea019c0e3814c95eb1be457a4bad855a2eb2010c73f074a12cc010410b808a042a6aac4af023213ea645c6570e4d259e6ee86b8882f1af425f40219916259c46081b901c2153450c812d0042105a68fc62f116d328e31588c29917259c032886a97ff0a4430a4b0787ba2d5a4b3c967122a24442a6806510e21e760728b06882f130c2d5812d0142304420b848100b61e743fc4bad99ba3682566cba51b022ad24b3c06512ce22044b2893110a225fc07282f505f61b145668029163606b41d683b1025a027c5f4496780ca259c5d68e0919c221f44ae81b913ea0ec41b38bff01be0bd409682d718e3027c00f8cb897ff0d940dc82f305f632ec16b82d901c62fa43c1809f0f9e1eb45ff812a988f2c6c1794bc38e1615d43a54bad87960f1c4948acd10e5259e022884912ce207a1bacc751b3a330a032c37511960dd448f806511d2267c5d689b30aa6267c1698979128a219417a8c75161a291439584e90e0a0d845e14bf598ea33746d08cc2978706d46798075076113a6012892b016e13a25d6c375175a232a4f8c9f112092eb61ba891f00ca23a45d68359120a0d841b1899f05a625e44a2886505ea33cc0738b0d0b0a0d344554bad938a267a2c2c1fb0f0616143d144e987560eb449380a3051213a2307c70106ca183c49584e51671183e16983650d8e365c307874886eb0dd44608375122a019446f82d306ca2c344958d9707560eb417a80b703ae0a240d180a301ce2f0a3cfc5d70d8d11be2f08dbc86eb1e7c458837508dd0dde502889286eb1e7c03288cf06ee0dbc47583751216019446782d305e618b462346a58dd612a464543778f3e1a944898065119e15e44938a6d0e9a1af427586111232189c48583758f3e019446786a5122615e41698833120e243417a82f3004a2eb41b7837706ea23ac0d98cf30f461e0c0fd834d11252eb60128579124e24ac3a681d702060414149878303661e8a352c0650f3e233c5fa879f146231c437584a70a0e13642b4879f0ac22f4438a80650a76233c27082d3106a20cc483812305ea33cc07382f3175a07e41b788eb1946347c22c88390cde1784310825f17e218ac32982210d49347e253850705da044468f8afa9947129c2838a2b188f245c1a6820311252eb6493892b03ae311c5d6479f80ca1e7c6518d549adf18bc4d74d559a16239a3cfc0650f3e340665188ac99eb0d941d64c6797ce22ba3dccc6719291e7e6518065036a27141b4836709820d3444788d711a220ac1d882af089235dc47244498f461e3c67a847080eb16ac68080a708e21e9c3d087b90f3e055c0b7817101ce1124137807499b70aac1d54ca980c60522638cc711952336c67088b09a3f2a4c5dc4ce5814e16aa66dcca318e1312e06d8c4a99af11b4235874c99532444651c3651389323e3158621135131ee4528625114d31c603288db19c222b2631cb1b03f60bca5fac0d113b92cfe59f892a95fb17a457e4bd998f61d2a5cec9410e022fda57ec2eb1c5911f634787cd102e11f41984acf833e0eba553c11509f12a7e3358408952f19ac5eb4a7785120a34631830494df1b646aa4a4f8ac236ca4ebc1a91b310c2e0228047061500de01b83fc8f9f028c70f46b797b21062260c36506be233204dc459007a136a032c06511960cb448f899f036a026c37c822707620aac1d683571bda1fbc18f810f101a0b4403186b68137019448f809b0f9e267c53789ad119606d4196895b081e348c4ca8403075a0d5c52789d70da21b24376831f0982269a527c32d01a203bc07882f5101a1b1459a8a3293af232c0da83ad080633cc579894510ca2a5c07b84ef09321b1436084d905ea0bcc30b853b01ce075c4f48d008f9f01943e789889177359c4d347cf80ca232c0328ce1133d178e2bc832d1c89119e315898c8887088c3f785e31ae60cfc0fb40c181de03c400d40658182370406088c100ca267448a832d01362ebc4bf8a7713322144498896512a2103c2218d231315019606088c113322454428893112ca0cb404d82fd0f9e25fc37580651316119c221ccf305fa100c7228ce50afe22ec029841b083a110c0148b150c26185c3448cda9177391420188bb01ee13bc64686c50e8a0bd463883ac917732a43ffcaa70295019619686fb022e01942538a3f01de00c23e7ccf301d62c9c17a82fb0aae151435f86c30d8a0b5c69984bf0052323a233ca7712a1030623380c108df342c48e40c188ce0cb404d80c10df239243e78a4f13ae22ea060c46701362a7c2378cd70af2)))) (q (q (q (ReplayFast.packedGroup 6 0x15c44e54c078e261c7c4814bf989c238125f6c18917d905ee0bd8c1c97db06142764ba38eda1d7c3ae859517452e9666e8bad187627824fdc53713f52b362aa88b8956b0a843ae464f8dea1fba14ec64f053922e6331872e8f0f24c44a2892d117224f231cc7870d7a18e2530c65d0e5d235e1d8809f02591886310812c91731db453947b793920ac441b8d2e817f278c1b48367175e02fc3db8861119225040728ab5174a2a2c16b8029117232e40d383b1013e137a45cce2b15691ede5fc870112e909ce29385f6817f02fc5f68a610f6e22ba127c2e1049e2a2205fc719066600840d680e11c9e29841d683b1182e04b407b835706ca0da41b3809f19ae235c1728e6104e602fc3db88b90f46397c3da8e5515e11ede0708c07035a305c1d68ba5159a1eda139c0e102da05bc139826f0a762ad473988c31532231246bc36511ae22b266bc0e1180e06b460b83ad12e21edc4634a61835a03841d683b1182e04b41b48367013e0ac44e487d114c222e2604c22103ed01b6123862f00d929de0fc8a988c43027c4e444ff83f22852003c16b14ee13fc4ab88c712e2217449e80eb164e33cc5b78a6115160bd42ab85450fda0f7c35f86c305ae188400389a90f8a34cc6044c63914e30461a6890094ef18b40b54a6181d6372c545495d89fe3892479c62b110d1d0644384ff8c5605aa20bcc6313d105ae0b584ff082e2574424898507560eb40d881a313920a2414687490e9a38a43128982882f2604494884912ba22f410183ab075a11c41568e0a82d723cc20b84ff14c233fc20b84ff0e8216840b5862f07cb2dbc45b416b87560c2c66b83ad02d60f92530ccd706160eac1d681b1034629dc4e449498cc217ca20bce3b082e23ce27f8969126a215446180eb152e0bd41d583ad0d7e06c40d18749051a382c6c089c8882f23cc73384ff0e8233fc20b80eb152e0bd41d583ad1cb633f410382030d7e06c40d18a610e920a344a44a9781d60bea20bcd1f07560eb41ee832d104e335c2d0819f0362068c0b588bf07ca142c08b89c9028e0a3406884170e910f960d181b107ba3a2c1568e0b07ca1e6420c8df31cf603a4608416b87ba2b640b58b6c94c3122c28a877307560eb4155819f14c217442af85710e9a1a1c54b86b899ff13fc463885d19ae03ac1d583ad19fe0bec17a81b10346189c10186bf1cfe26a2745cae504e2359a733ce671d132ebc4d24e679c4a399c0758cfd175e39be31789589ccf2ebc4644d758022002443a44ff89fe0d5c1b288db06be23dc45e898106ce0da44c2862f05ca24a4424895d10fa2534196884308922bd44be81b113060ec42018ddc89ff0d9439f84ff1aea38ee45688e501d633f431788d489ff0d7c27f88fd0c37020c45744ff91e613fc4d188c30c3618bc4a9461b85ca0d5c07582f50d860cb44218af5131a186c4d044ff89fe23cc7338a0701d618bc17d82031c75399e73380eb19fa0bec101834d1131399e45b82e506ae0cb44218af5117e23142eb8e6e99ff255c67f88c691e7220c4358d0d110e33f46ce44ff89fe1d0639f83a500ca008443e44ff89fe28343178e2489ff13fc4d28baf130113fe1b284ff11b62ebc47344ff86be0d5c27f887d11ee2534172832d10862bd44be89830bae1f0a27fc36706d20d7c1ab8e670e8223cc476882f11e2240c45783dd0e022d2c6258c4f0e52155432b89e11d12026454788f90802045c19684ff1b5d1d061ab82e5175e2564464832d10862bd44c9874113553a2624d83dd15b203b429386c705e217da743c20319e11f0e20187c31c8903e618283070436086407c4c878af2321a6d3c96309aa0fb46d34d1b8d12346a742c05708393a0e0fc82fa9d0314040658538988b074c5a5844f0a3e311273fcd33139139f6331865b0fe539ee3d087f5090539e631a85dd0c2533460808cd09ae71f3c4e44bd98e1a2f645424cd199a22c1212bc1f704ae35ca73bc51f1ceb12842754037806e0ff422d828298cb03c46324e738ee6309a738c3f901e2135a70ec03d079d186e1ab840316a236cc07b87450c360c723c5c78b1c3939be2018db30f871d14309474188061d043e14e6d85ce207202ec0f100b939ae035806308b139a602480470c2d399e5d788889bdf0b6c6c68a890e920a4c3208def0d1e1f1c40b4e658cba17ca731c993022e2222730c6f9044e0c9a72fc17f017e042a566c6bf17f11ede1b48e5b01c206b456687b717d201bc0b681731cab15140ab4c1991da1c3460c46518ca207d42f54dcd9b9a109a71cc6e9118537be16d870d1c72363255ec2270df20cb436d86df157a371a2c2c2010b0900ae06e802a888708342214d838e0e360a216c2e50859375637a8dd49b8b1bec6e24075851601d268dcc0b1a35372e1e38e5480570f84015447d88da11f2221c2e7088535ce1738d729aef0cb46bb495f8dd6257a293c3cd0a4d34e60048dca8063129c01845998dea1662216cd390859329637d8ca49ba7004c6e94dd5865a37526f3c6f91bdd361e2b18d8694b71bec52d4bdd80922f72644c513191137161958de6981b1bd4606413385ce04ca5c2c1c5170913fe28584fe9aab1bec6aa4a4f8aca293a237c6e908dd362e3b48d8a9b631bd46d84a6b8dea29aa5bcc6f116f135c63788dc4926f19ec6b8445d8ce624da01bc45d006d397603382469cb7) (ReplayFast.packedGroup 6 0x216419b828f03062f343a441a584d6246442d8275135a18bc0d2427586520b2c3b78bb50dea2a746f48d851ba906966dd895504d6246417e88c512da24e442c8adf1306296c4c78579036609d447f81a50e020d2c4d541a58af206cc5368c531afa0de40d281850b5226e42228e7f1bf6105454a4275918a36ec135891912da216416a8b250e1a2fbc14789ab18a60cc4044834f102e1f4c452868f0566080c31a825104e93a8e253850709b135ce16a833c9383126c4e0426b84d623142d083a50e7e019444289f51d463ab2135c8c512da24e442c89ad04d6221464fc0df165909ae75e88e30dea0e944b6885915e627141ab828b04d623fc592835d13561c4c3b3875f06a215c41338d7284d7231457989c5051633844c181b51d7a1c7c47182e506660d5c37a85a110b2375452d832d013202344c78a6b0fde327c07b85a7068a13b429d89ab09321bac3b38c2704d61d7a596c2f505ae0bec0dc8127025a0eb41d88185013e007c5964ebf9616268275ecebd118a31d4169896d127221644e2836106b223fc1a688a519e616141794ebd98ea2bcc4e28859127225b446289ab02ce06d475dc55319e6331c03a4eb98a961cba75bc76714a93ad6382853f0e4d27e638689f89af71b546bd4eb38e2e1c546cf4eb18e0e1c0447f838513593abe379875c9d5b36fc4d04cbd8cbe32f2755c00713053aa605f8006900320044e24e5d865a0b9c1118e5d1ba93a9e1ac8c7509d1059e383835905b60ce41d681670e553a963b989a898e306b406f89e305ea0ec41b4836705ae0bec638812c9d470d9c1b4896d127221647504cbb897232ea750c0df035a235c2244c6b86ca31aa6e8c4031ba139661ab892a81ab035472c4e9f8a421b1a68cc72f0cbe1cac3818cc71a312b4e0358507065a1bec08b8d23147e2b4c0a44e9d99ba2b3462787ec9d370b5438686c69d3312bc08884fc9d2f0edc18c814684971c3419c8a8902a2054c1254e6588aa124a5e5c6c71abe1f2e25184a118c23524732410986120c140c2810883b30a3c0128a8906721d2432081d901721f2a05bc28f004a0dbc5428d8d15121d2405b81d71795192e38d864b0eb92c7e3648b1e9b4b0fc41f68da48d3f1c6c34f4e8387de3a0c3044e9596062242749c43f0032003c00b83cf07a6135265cc02519713a463728499166a0c8a12bc2e704ad2f661b78bd890171c344054e8f8eba0a7c3294e8d8e0e1b1a740c0df1ac537460808cd1191a37442784c8b8e06322a390c7210dcd17e617d82f301a21b0c2fc4c458e022ce43a48c45075539fe2bc84f090f321ac4408873103e21e41d3886f036a342c4e283b111120d344348e7f055e11c45f44e4b85ca392a11cc6f5047139e6394872b089e39e4215418386e60ce40c1874a9cff21ac10188f391e6220a733ccdd0e5e397e2a787ec9cab221c73988808dc31b8449f4e4f81c2358a130c33f053e098212fc25f05410a3e1b88337051e1d2271dc50319293366218843d0d092f7627684eb020a2f72655c7470e9a0a2c64949f38b1a157c4f949bf8446374a232c6f50eba1b7c2328326900306e42a98b4b19b20a2c60b8b25198e1cbc3958cab0b56302c22386bd0e06062405389e10f4e2ac41e48801137d38e62488c290ba138ae32f8ab69a8f01346a34e298096018c48445bf8eca16fc3ae4e258e561c1c4488b5511f906360c6811e9c2f197c4e64c1d942a23f229ac71d0a7109ae2cd8535087a30720bbc707066e05dc1d58729050e09ac4e44e03838e37a40324dcb81ee2d8a6c0c44b0be5205623688150d2134be0c48344985f0d8c61741b7836e385a0fac01503ea27ec1a34d2987920f2c2774d2586c2340e15683aa99ff25fc3b68984956b02fc4c388bd017e33fc44e4a4b8dea1c7c55a8a4a99ff26146898cef8c56260266bc6df0ec92e7e1748b9e9933037c4ee4c5981ee15c42784c3b8fda1c146624bbd8e262ef25ebc1e905dd152632f8d948a7b140c62c44b9840e33ba139c5490a7a12e413946718ce22f5c33588a698630a241d54c219c7223225d1c6f513da2e8a603c0f709321402210c5010842103a5fcc6791c0502fe0d680be94eb277446f4a7385a60b54466497993ba23924bac4ad0b2e3a024b0cda90cd6266a2c3cc2117aa19ac4d144df831e0e7a235c8010b0d02fe05f83ac84730e5418f40bf847202fc46580e5017e08e44bc886505ea0b4c0d68974847306b426f846b047118e616882f488d730c45fc897508d211ac64c44df835a137c4b0884d047230c44ba44df89be30ec11c8c17181625d226fc63905fa0d5c05f84df159629d44b28851047225d607280bf19fd18e61ab80bf09be2b2c53a82391862237a26fc2390c72137c5d38c0689bf08e466b82fd14e6039424d8bed035a18e44ba8861017e0bd427182d50516137a539c2fd0c7225d4430823901ca02fc539899d037233fe17a83b105aa0a2c0bd84df9a06137a539c63913260d5c5394cd78c72239c61dcc31047130762f586e697c70d644734239983a126c11c8be3118108e660e8c3b19fe22b437a80bf1596126c1ab87691a4a1d7c3ae857109da03dc4638cd70da208e266bc7690d2a335c5e94cff983a04047274c1d983a22fa66bc6790ace295260ecc3b06ae02fc5658a7511821bcc60e88c6987718e44644a739a5229ca60ec7670ebe)) (q (ReplayFast.packedGroup 6 0x76441d88450082004c0048011069620a4635883883b320a441681e30dea219c1868013002200240ef883905aa07620efc829061a20b4026804f0c060c741ab81e30dea219c38682d5067205540a98a890df2001c37d884f10be012c41d884500820b2c123862b0c5e07e442b884105f228546a58a9901ce0f6c0ef863b13a9078e186882d00260024008845710520b540f1880d07162e6419587d283c70c34386845710520b540f1882d04d20ca4321804d009e0c7419186df10521bac028804b0026002458088211a46213c33781430296133c39e834f076a091c30282148cdf0d5c00980090022072453688b48c871dd442f426990520c3416a8013002200244f2884683b30d7c386883b00820bd454483ab13be09a40ec445780260044004866f1071078e18688630cde20d44148457105a013c0268603063a0d5c1c58867109e1c1c02580130012013400888190ffe050c0a580d11572214c28888470936313c395855505aa1c1c41d88451d360cdc14781e30c8628e4394826d0f251ffe0098009002207243ff481985aa004c3e9cb011ae919be3378829002635d4581830c8cdf013c416804d10520c3402589df03f20cb41238d690639115e18688630e0e20b4028801300120044337884708ae20e405f882112ba203462688530b2236e222bc82d00a2013c02687d310420cac191831d0dca0d5c1c584570a011f4e0098011001219bc423830d174e20a2337c829105a01440098009009a00444e78d230a0635d468b88b4861b20b4049809101162d1c186804d009e004c008800905ca0c9c1bf883906ae2064026804f065a226a186c82d009a013c048808b01262d1c6d8866f06ae0dfc18687d28fff2ae445a47d390ce004c008800910721f4c03288188fa7004c3e987ff1033278c6ba47ff8096013428887fe8fa7004c00480110f0b3aa4423466f905a02440458093168e2e641948785009a013c6d8886700260044004883910762114020866e8f0b2e6419688208eef0344596466f98e220a2301c3291059115e624886683071cec35c4007800e246442d818313061e14462418383062664003891910b61ddc40c888503921bac2b2834f114a115c3528bc51b0e367c39e866f06963afc47f445783062664003891910b622142b28457167a26a222bc0d1000e246442d86eb069e229440c8183133222140e4856514061ddc30184d50dba12a439e84570696367c47f866f0fa5180e0c18999000e2464442881910b61bac2b280f10392280c0c18999000e24643bb84531d66180c1fe485b935222140c18999000e24640e4877912aa206455484911356216c19782cb07860d5c7588a2d070225dc471893911fd25560c189990a76001c48c89a90ef226ac44281c9065e0b2c1e18eb10e5524e66f789ac90b308cc18e4819918a060c4cc88850a22260c40c8b8f135520660c18999110a23142888983000e24643c2c34b11fe0b5407582f9118a001c48c834f114a080c75640079d5a387c4aa8819000e26ac3c288ff0e0e231416a888512da21640b388e30e52296c32b898f13be07fc2f78bca90331e1447f8ea111891ece17a80ed01b636123c2c0071356221409181831332216c40c83571272238c1ca8391072626b43c280971d561c043d985111c7226a249cc939135120664d4881911c624e66dd8007135623144b6893910b226866848cc713ba2c3407380d71a3207fc2ad89d490330e940038355118a26ac4428183133225b449c885905ca295c5c7898319e614444e98cc70a76156c40c89a11a2a34245e649d3918a001c4d58885030626645a08b4b01a226b437a8d76903322140c189990a221bb4738878910311ece1ab8183133237dc00389ab127231144d6400795fe001c1a688a4800f060c4cc8ea5000d1da66798e0b0f6611c2003c00713522bfc0c189990e32274c2b286eb110a14445fc8e730cd6367c254862f12bd001e4d48983110a048c00389ad15fe1da476288e28ed323140c189990ed203ac38c888510b62e8c5c481c713e6367c2b38d8b14ca268472689549d8b2dbc4624aff91fe2bfc1338ec1874a0d4275fcebf11892bfe4d48aff135a1c4c0c189990ed22294462867b13a63a86333898295ff229446288850246060c4cc8eab0a221bac2b289a90ee619ec39e8aff17892fb606f84e305ea278c14586c517da3a826dfc2a70d4d091612280b2910b26a46dd88c5110a36fc35f8b009b7f36fc4d588c5110a25b449c88591d823b0e06f86570cba035417a82fb05ae081c4ea854716813b066df8729135536fe6df81831332159444288c513523b0447f8719069a39cc06f88a51afe2682760c8c516062212711c35f1d3936fe4c18dbf134222144628a8d1c452d86035811716c228dc6f44ebd8dea1c4c1c5876b0ebd02de38680b69d3b1c340ec4dfb8996134c0a6409d813a107251ec20d147904e66f48139146d2a2e0768a8b00520bea6c2c4171d392f3625c87ec96c314345b047d3918a0b544d082b384060be2135c57113f1060e0c189a8834b1dac51d4183830626ac462826b123236ec1a5834f0349060e0c188e3118a0b4c13589191b7628144528b25069223fa0c1c183110a09ac48c88c51a2e26ac581834b11fd069647f8b0b1149060e1358919034a0e2c4d6837f11fe1c3446282d510b628b404c835712da) (ReplayFast.packedGroup 6 0x260048b608273002409c4275801209d2429c0091c05213e0048da4909700245ec484580123872420c009121119be004866e907700246f448358012377a115c009045516660048598864b0024192482d80122a92414c0091a4d20960048c5a8c3b002430e42bb80120aea1e7c009079d0f5600483d48873002421c443b801210ea1e9c00907a510be004842e904300245dc4819801228b2057c009015d204e00489ec900700244bd47ff801225da27ac00909e90ade00482b68fe3002454d47dd801225ba3e9c009155d0e0600483808f27002450840978012025a3c2c009144d1dde2ac872e8dfb2c344ee893b0402035c20b46f98aa61cba378cae7022e0cac01741b7836e1bc237bc403191d0fae4d1898507ae0fac556846f08822d7a378c2d505e607ec17a8c0519720d6c68146a7808a2ff22bec57d17f6169a30fc50509ed09a606f8c7c80eb20740048439085e10ec071887504d222d4375853d101a0f4c3f887dd078a0f3c57989c5051601d447789f706ba034426d89090a2614ec3fd8d4f003611243534075801227145798cf3036a038c43a83d307aa1fc43ee83c5079e0ccc606884b05a60bd463a80d109b62424283853b103626e403a453d8012038c43a83a5085e10e421d873f00ca1e14134c6eb0ded038e07186f9112d038e40e853d017e211c3f887dd078a1bc45a080d104d2291440986ed01c514f6004853b017e211c1e783d10de2203437e890909ae1b2436586ed1026344c40187770e0a14fc39488b50caa006c29e850f0eda206c3fd8e770806058430f875b056e16d435c477780120f143ee80d5017e211c29d86fd12121bb44098cbb1a121fc472f8009017e211c29d86f10dfa242437688130d9220343f887dd078a0f4445a853d17da206a37ec12301e509a668480d51a262a04395872f05e609a4382896a81c7002421d842f0872248c37c8897101a02fc42383d307aa1fc43ee83c5079e2424606853b109620745a08b0d01aa1cac39780e303f21c0c3828655127e204c32f896a8de30e9437e80bf0de2211a37ec0bf108e1fc43ee83c5112e1bf4376881d10263b0c0e946fd8012225c05f88470fe21f741e283cf0dfa206c40e8b4b0a7638ec484877711691bf600480bf108e1fc43ee83c51696074c29d844f121203440d684e3198e049c09683ad051603fc04f8ba513911be605f8847074a1bc637586f08def16842888a4f1d251bc640e80df1bfa002440e883901be0f4c1ea87f10fba0f14638880d181a277442544659b9e1192353c62b10251a8e34d838d0ec1182e3058dbe8537182c14d46518c161942003ce4b000d191e30586468843182c21046a19cc2001a34ecabd000d1a6657a80068d273484003466f9bce001a321cded000d08ae11580068c772de400346319ae2001a313cdc7000d04ce09980068c4b2494003462394a2001a30fcce9000d187653c80068c0b2f0400346039666001a2f5ca49000d08a611480068817102c00345e78d3a001a2f2c693000d16fe2f38006844f089c00344578de2001a21fc6f7000d10463138006881f1be400343558c46001a186c60b0d4508b6305822c84b3187400341d98c161a820b0c699000d024e30585ea81231794003408b8c161042028c60b0d4d013e3058630809b182c207404b8c4a001a020c61f000d004e30586fc80230b2c35c4009861a0e940b081d910520b4c02780930122022c025883b108a01040098009009a004417a8c6b16de034406f880d1426208438f8511028a067c1d6835708ae014421f86030b7e1b6436b834709b209642b283548c07002421f81d9061a20a40088013108a010441d8c6b101a1a5442f443f809e05840ec882905a60c34004801100260bd40688845008220ec635880d0116024c0488b6f1426037c4108511009601340a2819f075a0d5c22b805117761c7c21f856309ae13641f986e50dae215c1a385bf13420a841a6886288af0764414808b012602445b78a131076211402086eb0dda218c4d08856861b20d4027882903b20b4c17a80d101260244045804b009a03ac06f8a1310421444511416183b220a40098009002205845b7884683bf05e41d641618012004400988ef03b220a4169804f0096004c004804d00222c0c41082f50a2203440a2819f03922ca441c4051812200440b0404f80260044004804f108e07645b78828809f076441482d305e607e4028830d009e012c19781de80a307644148051061a141c42780130012004445a8839137a180c4318041107621140ec82d305ea0bcc75389bd09d206d457989b90aa6115a301c0910116024c020883b108a076416982f505e63a9c5a384e906c20d344128cf30b09115e6798074861b076418682d310510c360098d75160220a20f1c6f312e9077e12382cb10bd01460ef801303c635d40048011116a0144026830d109e13e42b881af0b4d0c3600981e31aea07640048011116a3a04414426981c631ba0b0c161156628920efc0130012004445a81e31aea077c427826901be20a20efc0130012004445a81df0a9a211a0efc051009a13e42b881d90126024404589cf0de6219c2ce8a9313f210f45a3830d1672077c431430d8da61b640ec809300260d5c1b28835068e0d2413142699ac607620f1c1d910520b4c17a804b009a03440a28d470122022c19781d083bf))) (q (q (ReplayFast.packedGroup 6 0x124a24bc5a1092d073e2d081ce8b3b16842ce459b8b42166a010c5d10041172e2e580208b9f173c01045cd8b9a00822e4c5c90041174e2e98020838f071c01041cb839600820e0c1c10041070e0e180208b17162c010455f8abe00822aec55d0041170e2e180208393072401045b98b720082281c5030041142e28580208a13142401045158a2a00822e2c5c5004116d62da80208b83170401045c78b8e0082248c491004116f62de8020891b1234010448b891600822d9c5b3004116be2d780208b27164c01045bb8b7600822cac5950041163e2c780208b1b163401045918b2200822d8c5b10041121e24380208ac7158c01045678ace0082242c48500411db63b680208b5b16b401045b78b6e00823bcc7790041144628880208acb159401047738ee600823b8c7710041143e287802080cb1d9c3b9806491831b7438a8717098d11a64b88469009511b63cb805888d311a42eb89690c5625c2234c46908da184a43cc5ab0b4e029c65f410b88f2153c2d5406580ca00840858871123e241c419890d06f303541348b0301be06bc17a812d05f6277435f82d7003e21e4353857914da339c6be837890f305ec695410b804221e40dc8c171816042c4a28c9e8217008443c81b9181638244fa83b101aa0a2c1b288c11c4209a406f84e1025a027c08548c1804221e40dc8c17181631c243cc06510f2222a3c9cbcd08550fbe1f785130f25228600a800d01e521463648cca85830b0415a80968c4320ec1128ac3146d00864cd8b4d1182188447d802112ca24c442882d50e0e1ca417a865d0cae039c06b89df198e366a310c8a10c420d2448a48df85b60c1419b821704920aa2310c99b118218ac3104881865a26aa0efc2d3161a0bd40ef83068c431884440899712a20cb44d088de92a30e94310888100ca267c31789511342237c1728395047210d444d82171a96262a4d0c02112ca24c442889a09357043c535499f933623ec3158997133e0b5446049a9957e0a0a4cfc8fb0042331c383872b0e52113c4b289311a121fb4460893110a20bd417980d7097110de17484368c4306b446080df10a2259409388a104ce0ec41d6828b030a18824cec0df05ea1afc761872893330d94622497b881e356a4bbc4f70ec201340b048a1914223024b6c2db1d1925860e28ae092bb0f5c2f989198bae012a484c55b117122864508dc280130cac00448a19142266c0108549169922d630b821705ca08e2452c2950d21216669680968bd7115c0b0875c89a715646bc44cb82c21d6a12ec5050bd50086460899d0042229448a895d04ba1c5c2b084cb132e228410185610e2e1bac4cd8c010e7a195454c804a899724544cd8c01184d0976452899d04ba22044848914898f1bac5278da684bb2574452899d04ba00821dfc71501221794329425d914221641eb825d07e6265c101899b142a012a12ec85904ba246446f425d922a258460084d30996131c39d8715065e1bac45a8e6b12da37ec0a4883b077e043c112825d108a091a45ac4c70996134c19785e10c5a28ac41286e71d2e22d24b6c4c70996134c1978e6b1bf620ec1db83bf044a0aa434b899a92c31c5421989150dd6258245aca9d1cca266c54e82cb09ce22d435c491985a62284502891890b3228448a8977149e25b442c897b11bd22d634b809690b30cbc4cc84cf027222d44c78785022621640a148b5899e131452786eb10a224c44b2835707160dfc40c899f11f602645c282d50632043c18886e70bd222d400e824b849e092a4ccc4c5149e0cbc37584db01de03c445a85e905ce1b9c4cc838710320c6441d8dea93330cbc5198113025e1e144c7c7370785131619786e50dae1314264897f029a019c4c1c81909e925fe36b86e5107607141c384f492ef24544b686eb12ee258660089610e7925ee1698b0d140a07e4237899692ef24544b686eb12de266a4bac83b029525be3ba8b2e92db0cbc37586dd0da61c545278da909aa137409a80d101de03c42178a3f14e925764ce88a512b925ae2df840f05ce1b9a4aec34f122924fe569804d1a45249637a8d40914b00844ce899b1b8622941d28351114a22841d286eb124a01943158997040624fc5278eb712ab195465b493f874a01943158997114a22841018c130e321a544aa89d1127d25563ae86f5127f2c3446f4925914a228444080df0c5635fc4cb48a5869a0b0c33d83a50dd623ec492873f18261c4c75b8d59149e15a45b886950c5e0134249808f011a255449f88a492ab34f42cd86f5073e1d8249fceaf1a46270a49cc5d7110a11241ad8cfb075524961d28065114b2c0c440488586ba068c1d64021933a25fc4528885122a02fc0108881133e249449c893f05ea29d416882d5065a1bd447d82391aae35043238226927f195433d8673114232cc4cb493992721ba44cb82fb040627dc52988a0927325fc48a8021133e2d2452a492581d625fa48cc9970c56266a484c34b160623ea442c99d133625fc1a588fb05aa03ac3158885132d23fe40c83c284eb0e2c13a48e386562ed2452c99d114a300448a43bb865e0eec3c288c582260c72452c97f133a008460a489b865a1a62274c113012d077e0ef84e8910b0d3c6f882f890cf312c076852685d70bac12d8c0890c70b243b142ed85d60bb400d485f8a762e8242dc2030bf5215e2b4856116bd) (ReplayFast.packedGroup 6 0x240419782cb0eea0f0c0cf80830b4e23f429d8afe86ef0ddc1a58b4286ef0d2c48b834d06ed168e000836506de11f6457844b869622c2203c34b115d0c2e02588c6843f01ac289814c8003321c2bc84e1061638844dd8a6d0e9a2a1c08286bd0e161c2418284eb0526184423e85a3080e1e840448bdd14461e543e2844b083e0164000821e880f15e4536870b06161384710874d0e1226ec0828a87060a0a4c35e84eb0c2211f42d1840719ce107c22587cc8fcf02942d144078af229b43a686bd0e1213ac20387e70d1d30ee3bc81c9078530b62bc87ce98170d940ef4c098a76353c2b24c058d661cf2234cd110cae0bcc6788c9708d125ee194822712f5174603285d097f721945fd8d1103fe081c3bbc7290d7e1aec381870505ea17cc397877701ae112c50187de97f7344c4a288650cae19745fd894510ca27ca5fec65d0cae2fee6638cf30f252fe6035895a96d31c0c39486378c6e18d4641482d8df620645b4882c95c31de45704bf5980626ca5f6c4030bae0f746d98b511a96184c547818705262a5440a45fb8efa025a2a2c3dd0be630fc2fd8c2d0d82176c01280d909761e442a285570fe5130e1498814896f12ec261849d093e03a425b81fd13a92ed63d48d4293072ed44c14be98052009c17d4bd98402105a5e6c94510ca2f344d985590f67396c627872b16a61cbc5408703089a0bcc3d98792979b019463c8bcb8a762c9a5e0c0eb09852eee4c48bb98dd6159439e4bb585ce0ba44064b338b322cca5d6c2bb0d712eae4188980974f0d640ef4599930a23dc45e888513ee16641d583ad0146059445e82d5174e0a1c19a4599917a27dc68689df03f222141af835906b6262446d8ba7013206c41d882ab014e0cb46ea862f0dbe18ac4a6859913022b0c4be4ba7909224a42248cee8a7f153c29f8a26974b1c043958b230a76124461485ce9747163426549718fba0ed44b84b998abe159c2044b898386164c010469f85320a5c6fa869e936f15c44db859096f3100c209810119a232343a28cac96eb08141f085f696e3100c2eb865f0be61ca468486bd0e0a280c5b0c10309dd2d366a589809693276c3ae41bd837a1cca5a3c15302aa275259ec35d18e52cce0258984965f0adc35c4b2d8386072c04b4b158b16172257fc23f184d2a7e33c8a9e95eb12440104ae18922171c47f4ad389221ae2563c67d0cda1022561c4031a96085c6488246957b1bcc2c8875e956712e42f782d90d8e02f417a468f90221a3a558c44f0c6a10aa557c55f0ace0bda554c117065607240a586f100d2206421a4aa58a6e16724dac4a90aba26d254dc15301a605ba265c45709952a4e379871b1755102e21f84a708150fa61f487e10fd911a62348c3a86f311a41bc479388d21e4a0efc46903bd2676234899c8f6711a43d9424b88d2092a49cc4691271219e234886694f311a47614a7588d231c23b4c4690ed129962348eba836f11a40db46fd88d21bf252dc46916591f2e23487ca94a711a47334a5188d239e2527c469195505de234817684e711a41394a4b88d239f24eac46913a91ede23487b6949311a473d40f988d203e2516c469195d069e23481a6889311a4224458588d21612515c4691759272623489c886eb11a41ba4a2788d22fd2511c4691925149e234852693af11a44eb43a788d20e9a509c4691c1528462348d6a940711a46a449f388d234524f7c469198927b62348cc293c311a463042df88d20b7a1b6c46906d9274e2348be8935b11a44f0442b88d210aa3c6c4690f191ea623487a88fe711a43f9433188d20cc23d3c4690f4d1e8e23487a2811311a404447a188d21e823f6c4690fd91e3e234878e91a711a4469493b88d224ea4d0c4691629262e2348ab08e6711a44f74463890e174a1fbc2f308c60bea11fc62b118e08fc0fc871913be240211fce3d0e2e1c5436d86e90bda08fc00b8019001e0f3c5ea8608847f1b6c374867f0c120f5c11f871907ee0bd436282d5097e23da1fbc23f0e320fdc231c2d513150fde36d86e90cfe18241fb845308c61ccc11f8ac70e32034437f86dd0dbe1b6c4c58d0d10c6267c4cb878a933f1b4c36f898293370a9435c478b81d6236a0bfc04502fe1e2a4cbca8506de363407b8339066e085c0a7824903ee033c217498b81d623da399c62b123618ac11f8ac71d52261229ec7170e2a1b7401c800f0ad2137217bcbd1002e0064007853c847f1c5438b83f30db61ba411f87330c1108fe3158211041a08c411f82f70246262a17bc71510ae1c5438b83f30dba1ba426e88c703f2034438c86d30dbe03cc063832314e60bda4c5c62b132e262c44349978e2a215a4c5c7150e2e0fcc36e86e909ba03bc00d494b8d860c0456045338a66252a4b8c5950ec125a60e481468f73129c3dc4965890e158c2e4461f89221ffa205c40b0c3d02c62e680b10b91214e37985911881131e26388530cd61cf24b0c5650b92122c33986ab12be1b5c3ad44db955a136c2cd851092a316445c549318b221d6a48ac5150392174a147c70d051d24360238b748c430cbc31044c78a1e131a47dc39514952306197896090c7071443148538a1e2302351c76f0d451df604788528ef7144c63240658eea01922d0c5a10ef5145e2d0851683a316840e8456d8b4215b22b5c5a10ad5146e2d0851a8ba316843be44938b42)) (q (ReplayFast.packedGroup 6 0x135c229849507fa023405686ed029a05143c48ea30656048200fca4d130a007c4d786eb006215940ee822105aa17c447285f9110e144438485ff13220fbc4ab82f501a2136450289a31ce2324c00d43ef803e26bc0188a4d130a17e4443822103ba0fbc58589a287df15943bd85110dd617b447a89b507de161c0688e828bff00c452689850bf2221c11082d5003e26bc2b286eb15f23a8a2fcc22103ba24f442e81b68be3316c110ca4d130a007c4d78031127a217448087190be208845dc8c15181600c400f89af12021c6452689850be207742b286eb11ca0b942fc8991094e325437d84d912c603442ff80f31aaa162c5db8d7f134517fe3758565094e136437d8c950e32348c08b80c109f625ac57e858b109e01322fcc90111ca007c4d780310e3229344c285f104422ee460985650dd60e942fc80d101be136426b88870dae12ac1eb832d0bfe39c4221801a8bff077474389a28bf300c400f89af12021c6452689850be208845dc8c1503ba24f467982f50d7e1b0c16b8c6305f6268c1008c8f0c5a34cc4ab890d158117c60ee8031149a261449e885d0a22221c06f8a7509c6278c4ee82ad055e0bb60bd898a8443007c4d78719149a261401885650dd608844d18587136a12a4352895709aa258c06885ff05da1b9c4bc81dd149a261400f89af0dd624f417e840f181a1bec4d8899105ea1afc36182d705b234cc56082fb04022432110c655003e26bc0ee8a4d130a00c42b282030bf107760ee8221120107760ee84699606221a110c8a7003e24ea0eec031149a261428888a7003e26bc6088a4d130a007c4d780310aca24f442e82d513be27dc06886a5178a19c45dc8e23182900c65268985006211a4443822103ba239457989c5051621743168c8f12ae24fc4c885f1080637744e4422195e61a8411089c48d432174526898508d2221c0188c8f0c5a255c2f882ad127a23944bc8b0d01ae1612110c85d149a261423488870062323c31689570be22f7415782ad003e26bc17e832d127e2644723898b13be27dc06882208be331d40d488e5075a24fc0c2818919aa2642234c93d10ba111e06f8a5a84431e643f085ed03f208041f586f71be500c64d180311062239450282d905ae1b0c1688b0b120235fc1018a4d127a217457989c501ce037c14583570f22221c48687e31086226c74385f51322352c2f84031803e26bc4538c1113462714579828b055607744728a4d130a007c4d786eb127a217458183a7110a277c44389b1139207e41968e5d0132029c6ea86e505d2006c0188c8900c626444ab82471586089a0edcbfd0e5d055e395854f0e52195c2348ab313dd007e00f893d10ba154c0da872b076227143838d2f14c904966fc899080471bb410883f90dc1007e1108887127a217406f81ad0046278c1d88c9901aa0bec17a835711ca076c16886bf0d421ca407b8a7904e2049400f877e8047088444380df05ea1b0c35f82fb03b62c0c06a8c9910ba24f44ce81ad07621ca41388b410efe33ec4f18cc71562007c0118615024a05b410e81850f7e1ed40ab4237889a111c20c4221949a261464386ed143e144411b8e710f12088400d80d112f207542f68957127a217419682e7044639244c88c8f168233cc17a84030ab6151c35f8a5105f62fc666e88b58402275211bcc87143e255c52689850a76158c2ae8b5f046e23941968c8f127e26442018b4b0e5629144d886bb116a240211bc633127a21740ee82d3161a0bd437e820103f6035c3318cc713a908865268985190e1bb450f89570a2239c43c484d709b22894751884107e6264464988e505a62fc41108237192f071c0e0809697e308345f881671201324e36b832d191e088c2018e90990f24f442e89a318fb344c6244a1f98fa24f442e8a1f189331244f94c7d9a26287a3d9c54b0f6529365268b8f135d293659e8a4d1796338460a4b3d817e12cc565823f02d529365e58ce1149928464ef8b3d03f627a45ee8a10979712cc7544a4d93622f2c63e858d149a03ac6314a4d9346161c5264c7d936231f43af86f516de239263ecb6f11ca0e54333890098cb1bcc2858abd0eb602c463285cc98e7099c1a84c71838e025a631c9f71afe318a637c6c918d71d6c3af8c659026200c15384de98c3200c55e4c5b927a21745d34bdd855e0ab43c741dd83ba2dbc4c241dd85a62c3417a893d10ba07745d3890083bb00940688bdd0bda24f442e80d70efe07740eb8d971361077645381dd12770d344d741dd90ba24f45ee85ed0efe326444383d30c5a255c2f68c8f009a331c49e81dd03ae2b0430a899115621bcc4db8b5c87a71bb4397893b0a76154c4f4851103aa13643c48e7107a52f76169893d10ba268c5ee89af05e631260ff820717fa1dda5eec85d127a2e9c6314a8785122722509c9e91425288e37586e902d51f9e2e785cd091614623e6c59f0b9d1e56287848b0ba51d3621884870b9e06742cf47098a2215943c444eb9a160bfc00089af0c1a13ac317895908062b041818e7e8c1b012c4d7425989b2299c36482588b470ae441d42ff80020d9417f8db700020dbc17f834b19ed0dde07b814886131f9c2d342ff800215e41bb810105fe13b427883090d7a184462942ff8d8a0bfc27644eb8af21b0427586bb0c1a314a1bbc00106de0d941ab85a305a615e41bb886f11d6) (ReplayFast.packedGroup 6 0xd5c2708ae10c562e943b189a500660d3c230c07f07df11843a643c184660cb411d81dd03d60c940a5822b0636144410b894d130a18ac5a64235846a0f0a119c1eb047600ec1968067046623fa18dc06b0a2a052a115c325007608ec0ad832d063601ac0a5851307820f0c165822a87830d5c1bf862f077326c45ef890086371384192823b065a0c6c1dc881900ce145c0a543b9864a07ac11d803b065a2a741e18daf0466145c671431b863607aa192c1eb044a00ec19241eb80760cb40f58785076a231218dc03b0476056c0ee832d044a088c092831b00c6050c192c113062a2a7404b431b89c20c9411d815b007607741968e470636255c08782cb170a23fa192c23b02b600ec0ee832d13620b2c0f583c30446206418a8067170a052c28b812581e2049211dc5a30c410436196810d0785056e01d82211baa0e2c54e410d99c61e1201dc1dd044204340ad822510760ee4045823b00760c944ca43b9865a045c6f5882c864b0cb43b78ca5132100ee11d810d02b6089417580d11076088c11083250772043c01d87fb12b603c43b8876b129a290c4ac403b821a056c11282eb044220ec11d8325077204c40898097021e077427082230c5e00ec3b8876b01820fbc4c2403b89c2022c40680f100750ee61968a7b17f2052a192c1dd021a056c112883b042e0cb41ea80f71b9108ee0ee815b042e0c941dc80f707aa056c11283b9021a0bac0878223077603c411d43bb887610e421787fb0c5e2d7a11dc10d02b6089417583b90262044c41d8097021e077419284e10116088c10b83bb129a211c317803b8076109c11d848c877703dc0688123152211cc5788571180214ec2e5848d0d5e17c21dcc10d02b6089441d832d1b910c96086815b044a20ec1968dc9021a056c11282eb1076088c0878113022e1e1404b881b0066017c35a899085d720ec19688c109d2051a0adc10d04420774196812305fa0eec7248621048e01ac03180671baa206427a831d0daa03dc08781130262025c19282eb02b6206c0fb8255113e291c6de898c82b70bf40ee8221065a39241dd824700d6018c0338dd5103213d436a831d01ee043c31081310d92044c04b8123021a0c9417586d702b61fec0fb82551132291c4fe415b8e021c940ee832d1c8e1cac3bc853b02b613644c242eb850a26544a2895b101a100c0ea82eb03ee241412a87071156310c39584f1043a273428f87c714950c961d28bf50d921b5c1328e63117e1dd4600898f0e6a013c26c8ba912fa0f5c2a68bc084cb09944ac877512ad09961328e470ef226ba132ce47180104960268d2302490436110832d077210d408685130a2a18bc11dc991045726146da88c6821b088419683b9086a0f0408684b30a2e1dc461d8c0102b726bc5d789b0821b088419683b9086a0f040ee8139024608ec086810f022604ec1238217044a088c2ff804f012e238c3ba86b50ec60c6c03b85f102b608ac4a9895b148e2262115cd4b1c8e269a0adcd0b1329043611d8221065a0ee421a83c1064a043428b8c3b180208aa086c221065a29ec1dc8a33086a0774288810d01e20496077831a821b14441dc832d063a088419086d70d9229ec5198a37086a0f040ee813902862e140298063063604344c7877509ba0f5c0928956821b025c086835302b613741fe8037086609920adc09702b62cac21989a8864b088419687350d6208aa18dc81b0ff6391c406415b819e056c2b6423b84420cb41dc8435027218ac192831b06420c741158ba9047630040a184d10a2d0c6e192862b04420cb41dc8435078204e40ee810f022604ec09a8247147a089418d89850a221bb42fc8dfb0c1217f44c786db0bc2168418687648bfb14ac2cd45f98dda008c42045f181ee398c4ac83d588062b0436084ee864b18ac110832d077210d41e081dd0caa1cd430085fd0456044c09d8135048e089418d8647130a14442d083250dba1bfc38d871d14b21ca461543258dce1d94254859a845729ec2d085111309088619686e30da20ba417282e704420c94123862106260c3c1e1814b02860f54115862b0c12195439a85f10c3a1ca43838d0511ed17c639a80d1135e15645d8422b83ba0cb42ff82e50be2034416885f9148608ac3178775134a232456f89588457077402785a1069e231c17c822b0406229a2fcc1dd05ca0b9c2f882e90bf218743ba804f0a26261230ec98701e2225a2ffcc3b0a2a013a2fcc5f901e2342c4c445f9964a23ba2f8c1dd0ede1dc43b5804f0012144c1f788f7092b2c944c343ef81a2290c4c98db511910c9636c823506490f5601d88248457002428a8db51319088636c822104660c92110c2e905ce018c40e806710320b94477806b0ff6077436c832d0c420f0c110806511c630ec44b89831c8e1c1c40d872b127e152c423422185d20b9c6a641dd809610440ee41eb865a091c310806711fd07764ab832d081e089c4bd866f120207744c882211136187419183570716019c08789b1048e1c345ef8749118e1a1c16a86270baa07ac36383d5093600e44c28511118108864ab81dd191e268c4c8866f044e0cb436886e505d20b9c463801b00c6091c0fc88450072083c4538e2b135e33ac4c2809b125e04e44c7831102850776113832d1c92045c0ee8c8f0456261446389a30de22b7c28541dd9c92045c1158de08063))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18bc11ec8a71322268c715847315de26ba01ac211006a109428b81258922013a00dc81b0466026c0ee801b01ee2d4420183ba8037206c196831d06ae0e2c1bf880d11de2f7c092801a806b00d402f41eb83d618bc28b4233846200ea110c54d169636d44c941eb8a160492086c3891189026e0ee803b065a08f4118809b001218bc04581eb0442144c5bd8233084e0434132831100362304068831706fe0c6601d81f9118e28e44804317865a2a743f785a10e6e2c7a188c819092e10bc22a8b1f0fdd04360ee80090116144c213832d16f607242468485103204342e28b1f0fde0c7c21d84390da23a4a0dec32d03790996196838b0dea0c743f7831f022610ec21c842f0da2094c749876b0ad908ce1968b7b0a2618b43178009007608c411e83d7108a209421183ed03ce082c11982650716193a132c32d16f600240ee803b03f209940e2883b133e206451b82a90d0e076421e8c77142a269c4c688fd0e1a314a132c51303ba00ec0fc832d043e034403f8863103204342d0824b8696285460e8a39118508ce0ee832d0392338c6fd85d30b9601fc3b8859f10c610f440c809703b20aa2110ca0d013507ae045803d00722614289877b045e23042138455092d026e01d8231047a077419681eb013608841198211007200d4027815b04ea045c4c4897d1c8e072461d814d10322b843b14233807608c411e81dd065a211c0f4820b041a3924027897d04ea262472381c918761de440c849108c2218a110c1dd065a0ba40878aeb146e0c7453d897d107626240a58e47024a261204dc1eb0442026c119824b101a09d400d42538dea0e2c13a832d17260f0c2cd81c8849707740268d230442094c01d83a505fa0754105820d009e09d445589a71196092c188826512090c4601d820d046208f4196837f1ab628cc1e186c90dae04e4097845884cb0b542eb84031a96184c149821d0f821f6440886910e1e094419b8d7303020dea129c03b03ba206c4ca820d04ea013a119c09b044207740268d2303d600ec0fc8233109a24b440d88bf03aa082c106889f131a291c2eb8993069623e416a870d04a60a3c5f782f9142a2a646af80d707b619644a389e903661e3a129c51104a508ce39f822103ba0134691803b047a0cb411981c90a22338c12984390b3e006c0e48c3b0ef22bd440c4253839200ec11e81dd065a082c106804f18761de440c849104772e6c2e942338bc6077204dc1dd009a348c0f5803b065a084401c804f02b609d4117809b117e391c465409b83ba013407b803b0422013c13a820f007200f46918231065a08cc4ca89a71156092c11d897f02720edc04d88510da20c7a125caef0a9226ca11dc1dd04ea00ec10889a70bae100c10788ab128a00d400e823d065a048c1e1835710320dfc04c805f120a11dc16a823b0482092c3878251066d092e20187ed0f32016420e424187b6252211dc4a109dd08d662184c3191908ce0ee803b0422013c1078039007a00740268d23047a07e419681231c8e21344c6889f0bae291c7318a1515321bac1a587750a7a0f6c32a865911f21cf416a870d1d36131417c80bd0136251c09c8b0f0e9508be0e48511029907ae01d894d044208bc3fd821103d508be01d820d03d707ac45b4221821e03bc0ad41eb83ba0134691894f007608f41968953009e09d44ad81eb0d921b5c110815b01360c6409c85110786342c132422183f2034401c80ef0ff6082c44c8a4712b20d2c51c88f083d70774027827512b60134691894f007608c40fc832d1ab623c416a843703d608843fd87ef06ae20641158d1d118108ae5ef8510844300ec118832d1ab623c416a81dd009e09d44ad8953124220fc11e801d0072083c44c8a4712b21bac3ba8221063e0d5c40c80990495088601d832d0dca0c4404d8139078507ae01d832d147e056c01c87fa837b28dc4ba415b865a28dc41d814282a3090401d412590320b2401d8a3710760cb4092814300721de4570876304fe1182092c03b065a08bc0338819063900ee01d812502a200244ab4151807605444c8412580760544092899082ab03bc078881a824b0774092803b04760c941968233028603440a58221127e1bec285843506ae2614209804d17c1049601d815b136100ee0a8823b064a0cb4119814301a2052c01d815b03ba0b2c1e1837f0c5604944ca88cb120a269c49f850b05aa262452189b305f20d3c6114125865a07740ad803b047607ac11183250466052c0a182cb0c5e0f0c1bf862b009a0c5c1ab80d1037a04940aa851717c225320dec32d02b600ec11d83250466052c0a1815105960f0c40c83570a162b843b1803307de2e9403f834f1325055602680d1024a145c0aa8be1130105562eb8e13162e23dc74d88bc82a308ec192832d03d6085c0ad81dd04560c6c0a8895b1362352c5644151865a00ec11d81eb064a08ac18d823506fe0554480815112ad0556119832d007608ec0ee815b03d60c940a1814b04560c6c11a83b510320d5c270821715c21d8c01984d107de352c03f834f174a25620a8c70d03ba07ac10b832d064a08ec119803b028608ac11a83c101a2352c40c809906ae0e940918ac10d860f342ef85dd09a22a2419c815502a20a3c42e87a30f4230f43e487bb0aae06f412944d184660cb401d823b02b607ac1928143029608ac11a83b51032) (ReplayFast.packedGroup 6 0x7e40a88af3036a271411082ab06ae1bfc35d8247042e185434387650eba15c41a281ea82a300d4196851118be0542110c73f021a08c46ea82e710361b7c371881305ea0344075897d05e607e411088f901ae039c01a892d109a1bd41968af3164628441558993113e091c04d8313012e050c0c88b970eca01943238213009d08c617a80d101d625f417981f9044223e406b80e7125a213404c808d02a222145088af3138a0a2c4e44221909a1bd439f832d05fa0ccc1728a6b072a1c7c6ea81130132054457981b5138a2c8c145899313161bac0c485a70442007c29d875d0d523ada02fc0350dea0cb416886bf0d860b546ea88f9072a08e43f782171036185438f83950dea0cb43438765124a017c0da876d003d017e1d882ab0442071c2db85bb029a00cc02f4221964607ae4c981dd80ca007a0a8c51102a2007a01ac06300ce00d440d4151865a0aec0a8881b00c6091c0a6822518e107662018d2909de1b1425182f501ce310c64684ef052624343628cde82b70a4c486415994d20e4c04b410d80360cb4174810f021a37540ac815b027224144fb89df128a219408782e9016a002419682fd01d6039c4c4893f141e26540de821703ae0c744868195050a0e820decac11a96177c3bf413985d204e20adc94510ca02d40ad415985d204346ea81bd05d204346ea810f065a0564482813994d204e404b80cf07261b5c190415985d204346ea8b0b1589043608782e900360cb4033810d03b21bd44d5832102b20d5c06882f50d860b5c16a8e6911da22441d683ab055a1da20ecc8ab0efa050c0dec0d101de35fc4c489a7179a26c2086c067021e02d41968267021a21944a2877d0286056e06880ef13122a5c17a8a8b19fa0b5c3bf410d84ce019c05a832d1356056406880ef021a27dc2f6882f11da23dc17d82f505ae2a2c3bf4159821e0ba419686f502b60c82086c0d113ee384200dc01b0012242c45b810f05d20cb408680ef02b2256c37a8dd50642019c0adc3571c4d056617480ef021e283c0a7800912160cb439f813f11e2297c3be8138827f1c341af8c1a827305645348096821b00244858123129a04344ad87e902d5043619689ab100d026e15a813e806b0b9c6ea401b92ae20fc004890b024627f431588b7003600d43fd815112b6026c09c810d12b105461738e5d059a375209cc20302d635fc50a84b3004e04e204dc0091216248441f8d1311320b0c52b8e5d11e2026c4ad40358036002448588b713fa18ac490883f0246007401a895b02d612cc09c810d1892256209cc2031afe28147438a99017638ca086c921107e22641a688f101370b541af803b93be3a744fb40358012242c1968063006a22641618247044a026c4a782170bae185434386f50e7e00ec4a680f1021a29ac0a4814311e214440cf8b25075a25641ab806516910436078894f0d0e226437a801d0bae248441f80f702260c4c18a809700ee00fc1eb83f519e217cc54a81ff0caa0a0c328810d0ae213b425181390942234c007859b12b21c6c3b68bb88273248441f851d0a661bac4698958821b1bd43b287db0e362afa01dc6f50e7e00ec07b8315152215c43b287610dfe2b2c3b68c4d12b100ee196803a81370cb449f8117129a00ee5358806806b1bd400e883f065a281416882d705aa0b644f588f1086a0c8438f894f01ee00d41018cb70cc21f7c7434035840632dc32f895900ca2a442b8807a803722dc31589fd03f208c401d87fb108a006c4ad803505a20bca00dc0091216083c44c81f9065a048c0b58a4700362a6449f895901ee19544a78065144614f45dc82f30af2321201dc1f90012242c41f812303aa0b9c1058899006a256c0b58d7f153228542598027089a1f7c16c82f2806b0cb437a831f13d60bca00dc83f040635fc5858e8705e62a644788be905ae02ec2268a6b0fbe2f2c4ad400982a200ec0ee832d0466043400d8009022e1bec7248aeb009a056c0de831d147e1b9428080390a160e2c21c859c803708cc196810d0f0a026c01d801b037a03dc0878139006a076406880390872206c24d84731626203444b876b04a5076601a809b0272006c0de810f00760764108881d1b6a206a0ecc01b065a026c09c81bd01ee077401d81f903b218bc13a81ea83b3006c196814d033e00ec0de810f006a211404d813903ba022c027842708ee15342d540358272006c0ee808b04660cb40868785013612cc01d800d03ce07a410682210c5e00d417588c1070e317415481d908660ffc24b8426806b08cc196810d0f0a0884317803b041a082c04d8139003606f407b81f9025e00d41c589b108e62642110c32d007608340ee804f04ea026c09c801b037a03dc0fc81eb83d622fc4ca898d129e03ac11083dd049507ae0f58e47117507ae239895a82730cb401d801b039205340de810f013612cc5b3401b83d608cc19681390036043c18e837f02b6034418c41eb8272006c174832d021e29ec119831d013612cc0f54139827208cc196810d0f0a026c259803b03ba0034105820d047a18bc13a85170bfe2b843bc881908c21d8a11ec03b041a082c09c8233065a04343c2809b03ba07e40278515006a0d5c1c5837f0772264201ac31d078603dc11e401b827208cc196810d0f0a026c25981dd007607e400d82110072083c0ad80f7006a20642ff83c30a2e)) (q (ReplayFast.packedGroup 6 0xfc2888c5f029a071c04b82251c7a230c01a84e10136091c446840d057602bc3f88139009e15942d988c9016a291c465404f8ef6013c12c41398dca1b5c27a40cf8f52334a01fce3d006a033c4658579007e03dc19684ed17ce1af4457874b05ca0d5c44d8e471411033e50380350e7e230c01f811301ee209c19688b7118e012c15d8d4b0806085c64684f10d0e15c42bd80b50132019c11a82470c6a29da05ac6f51026335c6ea40a98226043c1968067145e26fc40e403f806a1384196803f0152019c05a8221029102a605480b581a200fc45e854d15e200d2054c32d016a36bc01f80350c860c7410b8a3309c202a40c880ab0dea375436f82e90eca207434380630292145c3168bb3118502a6196803509c2033a01fc035016a0cb4519803f103a0ba407783210dea232c054813918cd02a6033877d028500fe0da8035016a190c196831d042e018c07881430292144c45b81750dea0c8436f817f1b5e02a401f8d4b118500fe1fc8211007d05fe37a8035080606443b286870c3105d601a89b90c86209c459832d11961df42bc8aed1b5e11140d9868d0d1205d44d640cf828e050c0358516816b033c1138035016a22f424d854d02fe12ec41385d7118608341ec862d116d08360da854d093612f44dc80e901b226820bfc0cf044e085c01a8ac1140e006a05ac32d019e088c106881300ce29ac4578227042e0d5c459803502460bf405a881d003a03c40a48513116e0f54118815302fe177c5604231958207ae36186bb067102d619680cf041a204c0da8067013229ac457839d006a089c187821706ae209c09182fd016a03bc5078b7b029e058c45b853107aa07ac2bd81070f621e9c1d7828704570cd435f833a83d710c4077873f118e0d144648aad0ece31e40f5420d819e0c3c1128009015608cc0678223044a0cb440e822b00c603c41c985fb0285033e01a80cf07220e6c10640cf819e00241968231103a0ba421b86f5015608ce0778a0f032a025c1d0877d14bd08c601a832d147e1a4c37a80ab119608ac1c9809700ce1df40a585131c8e22da115c035041b319c46540cf865a00d406786f514d6204c1ce83230da21b7c3728d3909c20834110ca070a2d08360068a2f1a72018c00584e10a2603c445b8143015e091c10888451186137429d85fd118e389402588c90806175c30987671901033e1968d3900c60d5c01a80ab119603c40a1818f0efa025c1c8822b115d02ae45e8ea9119500d602f803506ae2714067405f806a02ac37d8117065a142c02f8ae71c920894113816512e6025c18d819d009a2e2a0b2c067038e052a02fc0ab0a1600d437d8117065a00bc69c81c7061e25ca01ac0ab0df6045c19684350dca00d42858ae709f600bc2c981c71b5d00d605581170c860cb418e8217086a033c02f85d70c2e100469b8571139602ac19684350dca017c08b86430bae0c7410b80cf127e17b430b840115c61434091816b117a00d44c4405f80be02ac08b8643127e2e3202fc0cf0156045c321893f065a0c7421a804d1a6e15c44e588bd006a017a067c165001202ac118850b019e0cb437d8117147e083441c80f1122222c41108adf121508c600480ab065a1bec08b8a3f041a20e411080cf01e2244403180d1029608c469c818f044a089c04b804d038e2b8c2a68d888463045c19684350c861b940268ae284430024518420d8156002437d832d15d6085c113820d0a1a2a0c74c420d801202ac45880cf01de24441968aeb044e12bc485804d15c6142c56f816580122d12067c32d0df6045c51f800902ca20e41748aeb173e38dc113850d009a033a0b2c009116220cc37d8117065a007403181430292142c2868507121624440b2808f012a08944b98daf05a20a6412381f90422245c1ee8b8105f2312c1394165801236dc004832d022e083417286e500c605242838911116203ac28681430df6013428081910fa6025c054822102ca0c72110c77d065a0c3c51789d0841b002408b832d00c605242838911116203ac28681430df6392421a8973015e1df40548a6b02cb2d0c47582d5122e0be40fc8203007e224c0b283fa819f0cb471b850b022e12bc0678683032a14dc5528a6b02c507ae00583fd16f60ffa0b2c43308b601e44d4415982b225f2055c991009618bc0558009122600d445f41599ace080c45f40ab917e002448980ab131a0546315801e81570024489899502a224b442680ab0a22342c0da813f13260ec447c89c51c120d9c72084488157002448980ab0096007a055c0090156244a0aac4930d7102ae4ca813f11f205441968155021e03bc52f8149015604e20aac995027e23e40a8832d02b2044c0b2881b02aa018c0a6819f0efa0ec404b82ab044a355c123884510a1059609f88f902a224b44268a57113e05941d883ad055e0ab41b4801f0892119a0b2c1d5033e059406882f505f61afc16c82011a66284a0b2c32d029a07740338096827f236409f816513ed077611182e7065a355c12d86d50d921b5c0fb820d1cd5056619681dd14660d5c1d6819f0296051c03380d113ee056447c41dd9036055465441519d5225f202fcce1125221244c483a71c62271201ac04d065a00d449f811714d6017c6708b3311ee2c940ee898680bf142c4a840358e7e043402f873f021a00d437a832d05ea0344075897d05e6) (ReplayFast.packedGroup 6 0x227c44a840304e6331c5b4823708550a1e01d888f056a1bb414342cf80ca2bfa166c1c5059e02ca15ac8a3056a22a412cc25911190ad601d888f0dd60a1e75180d113ba2232072c1ff01c909d601d888f0a06144444f8dd110d108c625a86c683eb02dc4ef41938e061c143f640e58c56228a036c48b0a2a008201dc88d046200ec03682f505aa22441a58b8f115101b6118803b01ca064a01dc88d03ea01b4455823106fe22441ab82d5112a208c01d406d80da22a4118800906963a54434406d914e07d44558231074a0a1c0048a1d0652012c514889904ea227c20182b51c8e2f6c2f68779042e01b213ac23106521c9437d8275026a355c1a9427584ea08c215ac895080618dc11b842b0afe39d2143c1f503a622aa0fac1f5114d04ce3c2813284e7225441187290d7e0bd406880e701be035c1e9886884732be426e41f5913a07d411c424b8ede1a8c59685ce847308c414b8bc9050e08e4454824b11460fcc33a82b504e60b3444842738dea08c41c5876f0ebe15c42f582730c52303444c8499094e19dc44f427384621dbc51d86870dea34b41c582391152175413942cd93be27dc52281f901a214ec37042b58e3e29fc448424b8496012a14bc76f0e36341a125c5d7047222a422082970e3e092a14bc2310bae08e4454876f0dea0e2c6968a3b0d0e09ca143c239115208c43b786f507161b2c37685eb1a5a28ec45186870d2a175c5e4827384e609d668b819284e71dbc2f58abd165a158c139424b84962242139c795113e320c44c424b8e0e0b5444a882305ea1ca432b86c7017a277c52285210f2507d644e82310ede1bd41c5871d0ebe17ac51d85970d0e227c0fa86ed1146175c12541f58dea08c41c5876f0e3a1d7c2c68239115214dc25481f5164a22420fac6f507161dbc3af82e5181a07d447d423984621dbc1c5873f0e263af43118a3b0d0e1a5411c88a30bae09cc2cb889f0497320c12542738dd619c45e485690e79099610b8bb3044d095612a869084b322544118c48846308c4434888d16fa228c44982fd04b1096e2818c9484b3096444a80df035a33cc4f182f505f6049c096817b07620b5c10386a7013e0b7a12cc4e30516278a12ac295051a0eaa129c671177108f6309823d0c2d092e3178898847b0a4c10e423b81aa243416b8cde847322ac03286731b2635645e4423184622dfa119c2f319e232dc16b82d917d238ba118c231111a00d417e889504661b0c16b82d91abe31ec11acd4b02b6320a119c88d006a0bf444a82f505e600940fc81ff0466175c6a584031906381c0ad4233865a0d441728893081e089c44d842d06ae019c66d8246846328a444c422197fa27ca106ce43112107ce3b68abc83db024439041dd98862cec30b8103134107562b087170952257a0e0c561154506ce2b2895e83270024434418d8e761c5421e84570c76179c302875b033a09840f980150c0607b431884f30bfa159425841758a2225a2099c771026504d63bc8133965a0f0a092c1cb18020f0a087c96319821362036c329063a0f0c0c681cb0016005410a806c816b064c29c40a994f6066c75e403d807a2d3a03bc51307e232c402e403f8b1a157c2e740378a22159426b83d7142900ce196803f1c7a04cc05a803300ee0592019c133011a02d4160803f038e019c71e8123006e05ac46586f511860cb428a88b700ee050c463804b092200cc059407780ce0cb404689bf0582071c08780a9103a089c03b8125016502d601f8133038e019c04680b51c7a048c01b816b11961bd401a88bd0936230c19688c700960aec24880b30c5e22dc201813900662cd40a14033806a0cb409a80331a9628fc40e8217086d04e60e3823a826702d471e8123006e05ac46586f5007e375440986df0eba1d7c2ca80970d36231a05ace3d024600dc0b588cb007e1db446340379c7a230c01f803509c20cb4288803701e203bc40e81390366044c09789bf111a02d4185812502661fbc37a88cb148e23242b281750ba504ce092851102660b34463413381662e6c11d807f0b9610c43a8859e824b123409240b58366044c01b80f101de2074111803509c2025c05a840f0b7e04cc1538626816b04e4196803701e203bc40e81b3022626fc04b8009016a00fc71e88c302720cb401b80f101de20740d98113137e22341738dd51196025c52388c90aca088c28886d5163e0f5c27f8247052e07da0d9c139006e03c4077881d007e1444004832d02ca052c0e08097137e29a41a841758ee6231a09cc03701e203bc40e82e703aa38f446188b3006a0cb417e805300d6019c09888b71baa1a4c46585d7080639142bf8bdb0c26106c346868907b60874027c7c70fe500de01f8511065a013c0338037012e044c0e08146806f013c031806b007e144471e832d044a04e401b881d095610dc3648e6a806f0254160822505ce082c12a81f7006e315a09cc88d009e018c0ba88cb1c7a230c01f813902ff291c4644175844a0cb437a8c5d086e39b209cc0630a22002437585650e1221040ee8350809f00fc2888e3d11860024196814918be053408781c7012e013c40e82e7137e375444688cb148e2324375856509b21b5c05acd5706a1013e196803f0a22317c0a681c7012e05240878e3d118600340278845041e214426b888d1aae14ec2b288af11921c1c6bc404f865a))) (q (q (ReplayFast.packedGroup 6 0xeb419188c70eda031408c82dd062a100c2eb86130d0e2dd46a580bb063208d42b286eb0e26295432a8d95153217cc71681fd07ae0c946e883ad10d60d5c2888b1f0eb90c9620186130d0e085c456808908ca026440943198806175c30986871cd2152432f8ab7139a22bc0fe892516e222b211ac5d7128223241018b0d05e60b6416b8234862b100c2eb86130d0e2dd405d8315131233fc2cc88bd124a080c58688da862b24a46a585ed02d62de411d88bc85bb175c73484b31d522fb208cc1191d160ec20c0c3351159046605d85d7082639a45ba83b1075a0abc0c08119132225f449682dd132a29d445f42dd86ae02ec16e83150666082218ac76d0ebe1d742c686951b560c5433c8bb8862b264c2a488be85bb1c7c38988f91c2e264a08cc3570176104c026826702321bcc2c8825f130a2ad43b687131579097e28187aa82330d5c15782ab0176104c191825f1312232c6898b0b0231097e1ab85d716ea02ec20989d3148e0d7c08c892905ba22f208cc04d0a06046446689030df6159437589cf1b960bfa08cc04d023206ce00f88c68233140c0d981190ee6239c37d87ab139e16c407b8b63062906ce36987231b96273a08cc4a70a06099c2f681b311ce1bec17287ab139e162c07b8119024e034418a85630b5e30ac4fd8649068e097c35c431589ae0f5c74388c88303013418a831906ae060419288dd066720c445f43258a161bcc2c887ab09ee261436e81f283030c8c0c088e913a60b74456432390620d94465431986ae21b443e887f03c2221c1b284a711161bcc2c8876d12ed0c5617e818100be21f443f81e10df61eac2c8888b10d6274c16ec203188d078643e850310fd03162eb82ad01890606468805f10e505b632c86610f51031614a83ae8177271457982ad036a0c541f083db078e175c0f080c51c1231d40c481810b5210545ed861301762a6432c87a9101e229205dc1fd04de0874486816d0f7e02ec05e82b50f5107862eb82dd06460c92062c5d71cd20c541e383e115e60ab4157878f0f821e8c0da833303c20cc440283db135a196454c81fd04de08744f4831906ca16242d484150c260ad405e80c502d90cce2eb8e6915e60abc1568331100a06d418a8bdb1a96185420a83330b521d142c44335806621aa192c4150c250b7619285aa83c3078416e821c86670c541d68323866610a42eb8e69066a1f0419188150e8a1d0c1b285a70b52148420a86c717b6078411e43238bae15dc19185a70b52148c29084150d8e07845ed43359022274c34843339a9e11fc192c51f0b510c8e0c483630b52105411e431b835206ec3d143198806184c1498b3b1cd202244de83750f461e0c16e84a3056902262018613052639a411e890d0f8a128c044831789de061c33b4315836a0c42189c4bb093e12744ea4295852a2ffa188c5d70be617dc13883b085230a4410e4275847a37cc3cd87c4841b198432c83dd186a12da104c6f50de623720cbc503109506363868339049e2d1a072ca530e52105c35f820105e5010606585008077223401d888f00822dbc44e404180822232029c537032e166a020c8a70c5e31ec01d888f11322774029804101be21a2029c20d11260c4445588a70ede00ec44782d311320bcc4ee802501a20634454831304ea158c2ae8bc901be035c31988530d2a21a444f81c90806014c38d83d710a20392029c419083611dc029802118b20512072c20d11261dbc44a882301ca1d6c59b85710f7a19dc10486c10f950c4e29d820d11260c4445588a70ede00ec44782d311320bcc4ee8025031a22a444a8823148a1cac39788910e061c141c280df01ae21a43c983130882227c2b686f3094e141c2cb8976831b226418888ab0076223c169820d11261dac38982f313ba037c07380d710d201042b085650ad22f24319818d009a229c34a8313113e1bcc28389cf13b23aba189c1f9041a224c44a8823037a100c0eb8b3b143a0cbc3bf89d508f22b0a0c6c5610ad22f24375820d11261dac0c643118076223c16982f313ba0c4445482d3112a208c05b8891041a0d2c449431196fe00ec44782d3112a208c187c70103a6195c32e82f316962acc2f78e9f0fd90c2e253843f167d09662e987510b95083610688a916fa096445142ff894e140c26c42eb8eda214a15ac63f0c7908de1b18306841b08dc01d888f16de0ad41064237856a224444e8237114e019472142378076223c11b88ab06ca0ad444888951046077c7214237914e0ad444886eb0e3200ec44788951046390c11b8eb7177214ec317889915e6077c14583631a9e272211bc03b111e0ad444886eb1c860b4c4538655181e19c439d8237095222641aa85d7193a08e216fc0bf02d50b3e1d6819f0f290ad61998ec0850f03dc495427399161c9c32e87f284a70d944f142378076223c020886904a608dc4484253911a01045818868846f32647214157809a323a018c0310ba50106453888d0082104c143889f0076223c167806511462774068815711560bfc2888bc503aa094a0abc6eb14aa1954338895d1559010601d888f112a208c45480411146223416989dd05e607fc11b81571a121c1401286f901ae234a11bc8230076223c143889f0082228c44682d305e607fc4ee802501a2048c44a851109ae0f5c025840301ae36446f94041911a22a402085ed050e) (ReplayFast.packedGroup 6 0x2224110873f03ce23ca191c7011646088213cc7011a660d9c622422190e6207c13c88890646074c479822110d50c8e13c8889148e23ca13cc279178e0c8c33c8886864709e438c886f0e820d7c37f87490d0e1d2c2b88bc70aca221c3b984870d72173c1558ace84f31d042b282791caa220a175c773184d09e66d088870e821dcc5dc86550cf600ec6ca886a83cf079c445425b8a761cdc4b341e7836a207c43983b11c120eb41b3835f10de0d34435803b055e11220bec6c90d961b3c3ad875f09961a1c014862f116e01340f3886b04b61bb445e80bf11620e2c456817d1ba222fa12dc86b06ae1b3c36488c30dde175c64188bf0a02097c07b825b13ea22c212dc38b072622b20f3c6cb099618bc45b86c90eb61a1c014804d0c561b3c36488c30dde175c64188bf0a0e13da014c6cb09961bac01486cb09961c9461086eb117a1b243af86cf1d7a18bc45b88ad0e7e209c5f688bf02fb013428080f7072501a62eb8068805322c40148d1e80d322fc6418d1e805322f401487670e2601a445f86f3138a15344db8b6480d322f401487670e261cfc459882709362fb46d98403118615cc2bd8b5118f214ec6a78af116da009c70383d913420e845608c830dea0a4c45689ad12960ad2014c7670e261cfc05f886b104e00a429d855f0ace0dec5e982eb0d2a22fc045849b09760f5c03488b717da36cc46185710bc211bc3ad87610ca635b413c81e71bc901a634a87670e260c8c24584270d7201a434f8097192e05f2014c04b0ee62bfc46185d70e2622cc1a888bd0dd62ee432a867b06f62a642f9803b0b1a00a41eb81fd12c2096c1918511117e22dc4358ac11ba20c921a8c04b0ee62bfc46187130e7e0e9441380bf10d60d4424588b717da22fc2c88c6486a302fc435877315fe230c025873f074a0ffc64b869b081a1b2475b867b06f60d442c683970ec1103638987730eb61d742c680af06f61ae21ffc8cb104e173c2e98591064622fc5f688b687f700cc45643f38dd615a475b424d8d16093432243ef8f720bfc243812f0b950fb61b7870105a60ce21f0caef09d630021e9c48b12290f0600c800f002e0f421dcc0bf1105096643f80bf12f905f62ca802082f307243b883c2814b22cc41388b104b2349405283ad072205f40bc89ba87230eac1578cdd0662331c52584750fe5029641388b3116209641e98a07116e231c66e8d2506ae0d641b28363115e232c38f876d0bd6100c1da872b0e5239dc33189ad07220276052809c876b100c35d86bd16ee2b021c8c3ad07620d8c51543238a2a143c1c84259916222cc41388bf1a4a0964191853f064614ec28483b503a6232c2c888c706eb122c1ba43b58a12197c46188c7121e122c055859106eb1db42e443238e5e197c4ff4259916e38fc4588cdd117e096445988270cbe1ca439786bb0e0a14ec2f983d707b60f741ba825b1179096646388b1076a1b2c3648323117e0ee437688c30cbe291c4e6872f0e52232c457853b0d7e1db412c83c10ebd09661ab8803075a2c14248819f10d6144412c43b9917e0ed44598827117a02ac6278acd077215c41e08a9106ae041451583aa877322f41da88c701561db45668c4f117e126c36586c91166209c265875f06ae0eac1d6862f145622dc0be8676864722c41da86cf0d961b2417e83b911861bb445e80ab017e16443b6886b157a1d6c285869b09f60c8c6eb43b9876a1b2c13387250bda197c1dc8a470dde273439788cb0a0622bc29d876d016231821dac8b3104e0f8445e86ed1186197c6928eb5076a1cba1dcc72507710f8675c86630cb633241ba43d399923494513854f11710f0646386cb0d9215c42c8876d117e17ac3ae86870c5e22dc1ddcc830d8219da1dcc8b3104e232401d8a470cbe349439788cb0e52164438283b58a9e289a1d7c2db06de2a221d3c48b162a131a184cd7d06121e8a1d0c40318aa36ca099c59502650e4e1ab8385060e0b6c4574391917a02fc43542c5858a00ea1c3c8130ebd0dee3358e14866f15a44b74333869200ea191c6cb0d921d7c1cb8803192e2bd218cc34d00750a6614c875c862f0d3c01d4197894e065a138cb031c21095606f8d7e81ff0d241a78902811311f446440598bae2dd42eb85f708062a3c6a584030bae184c14981fd0176100c2eb8e690c2617cc20c8a950cc2278418b8a48808702ec2eb82ad01fe08140fe82710be6175c7348d4b08060f1c1ed8089008610745248255090606240c38e510fed010e2eb83c71a96022420186130086016412a8319056a252c27743198d8a128c27289e9060e0d8c3c74255880619dc27884a313d204143c7405980860f6c1e3840313c201645b9867680b3010c3cc89e900b203ec27740ff942a0c641f083db078e0ab420185d71cd2184c54c841d0cb20c8c02c80ff1706095440a880f0b0205b207fc4030cee13c425080ff13590c8e32c83db078e1e5c3cc816d16e6128433b431981760f6c24187f50f4a1fdc1e382ad0806175c73486131532292432c816d0d22160438583690e9508d611a80c4862b2ee438a871705ee276a11ac5d702322dd46a58203161a0bcc50a83b105ae0f1c1578088818b031408c82dd062a100c2eb86130d0e2dd46a580bb11660c6446383b105560abc04481fd1532101432a82350aca1bac3b9873d0d72121c60f43198176)) (q (ReplayFast.packedGroup 6 0x26bc00f891b0012239466382d305e627740738cf3127a21744d1883103fe3424011c8d30eed00064638001135e003600f800c800302a444388c7003e246c00488e50002030449e885d0df9000646380a9110e007c48d832f000224f442e813113620e14011865f03b628740bc4023803e246c05488870012239416982f50152221c32a801f123604c44d889a301a203ac4c2862d0046039c06b8001127a217439583330063198c20b8192804714ec2a980230a2207243b88030826302a4443801f1236002447282d3127a2174380830f13ba2dbc4d180d101ae039c4c286ed198e2d2c685853b0ab6144426c89a10f0103366bf8332815302a4060c03b0002231c00f8349123502a646380df0c7202a44d788c710ba24f406f8d17019a03044d840cd803e246c06f813312f1030617a81d305b20b5c331865b05f6331c45a400d801a0002054c001036600361a5891a800324f442e840d074a108c0ba800d118e000447280090652221c68b8379135e26c460186eb07161bd462e80a905761a62000c40d00020cbc2124001918e240458181751202105421180c1110e231c48082d502ea1bac06689b106de000417a899101a2129c283884b1aca39ac1bb8a84819b1034443834f0076108c37588c7001a12cc480893d10ba27744ef8b0b01a2035c07381f903f6268c3c887830c5a1f8c3cb895707d637cc2018991094e3a8c5498856818324040ba8b25135e231c480840d069e00ec585822e801b231c4808469001a0334098840d02ea109c47286df0db224040608785022a066c0cc899109d626c43af8aef082904c62138bd68183030400680cd081a0cbc213824703de0bba060c00d01ee10341978175084e239437286d1084624040988137027613644638b25135e090c72c898e801b1034197817507da109c47286e50db21b4416884231202030400681ef03d2231c59289af0292019c0df83ff02ae264427583e1057226c21ffc40d05a203040f781e9118e090c0a441bf85a22be44634149865e091c3c281bf15f2050a060c42705de103421180c1170a0fb437286d90da2002c0a483ff1322055e28384fd02ae11621ffc90102ea109c4728b25135e1034197842309c213ac1f089b104860ae636f86d90ffe1d7c37286d110520f0c04a81410bfa13620a4c90102ea109c4728b25135e002c206842301822e1419786e50dbe1b643688143029220ec0df85070572264427583e113621ffc636834f0ebe091c26d860704290fb6211840d07fe0fb4066841b110e0cbc0358a1a87ff103448088c707fe0cbc23443ff8c5a268c21388e5118e24040f7840d1606221c0358a7107fd0fb621382ee82eb05d421388e4845f323c4d14175918e2404211840d0852034406f8887065e05d407b822f0ee22a144d8422f881a108c21480d101be221c0e4832f043e08bc031842d135e1444460890106a60afc1e187ff136229140b483ec885b07242888565180200c2214c90105b60bd2211c8c7130a240421182db13c904ce3b88132884f10340048425910e106e20d890088472614472840d0012221c070890113ee231a20dcb03118d04ce194838b18ba04cc3264415964a26ba206c8c7003e246a13dc2d304f50ffe418803a874f0cbc04a81bf1069076e689855303b627ca1c9c035119d0d7e48e8713177e2ee20a5c707198e1ca439586350ab62ed2063c14b018e05321accc9708c50d462b18c2a869b159437584a7074d0c8e19887f8861b079c43841199116221c3b3862f023221da15dc7130ebe1d741868647086610f4325873d0ad6129c2cd42218b1617320e7c8870ee600a4445822110e2073c435834f00762bfc44182030696277c43741cf90d61594686887d0a7618bc315887715ae220a014c7130ee60c8c014866b0d2a295436686c90ca631043ae829f0b2a02ce04b82bb15a500a619180290d921bd475b81cf10d900a63b987130646309c1a6875b0d522ee452a887d005202cc5b7886c869b1dcc2b885910b1a165443f8aa10cf20fcc43e849b064a0584317867710ed0c962438bac864718bc43b87730646046443643238aca21f4155cb6f10d5096e1d882ab04b5073e4438673110619ec01d883110d505de16d8359075a21ec0518176834b02ec10182328167220c0598d9c82333664059c0b3072a073c43740b38166222408c804b034a21c405d803b0cf61c4c37a875f0eba15c4343869515d2100c43f859715420fcc4e5887c839f02cc444804b034a21c440f88731026026449c886a816704640598395039d02ce08c804b0646197c01d80b3039f2c9443740b382321bd402585d70e3e0b946a0875f0d0e1a6c34a861515d2085c201831f064e21fc08d8e570b2e0adc550848900f20ca453e81cf01650c8e37a85d70be62734437871f1a821d7c343857115d210544e342b39a2621aa08cc86b0232222440f887318f9046602585d70dea1cfc17e881f10e61c4c0d2887102322ee443e83dd17da21fc4358591157a312c2fb8d5f0eb60d5c0ff86870c2a30c44864119834a21c4389804b0dea19ec335867900762a842c6855f0eb61a1c35585cf033e046414bc40315d10696389804b0dea0e2c75e8297034a1a1c1598aa10b2e2e5443f8bbd08062ba444142b38cf20fcc4358d0d06960d3c437803b05aa18ac1598882858f0b1c01d41e78646) (ReplayFast.packedGroup 6 0x1dcc265814511d6233c16d8209122e083c2e78c6b015e1bcc3ab86b91226195458281cf0a2a2b94485420f8abe159c5e84209828a1c4c3b982eb05820afa0a2c7130ee61a54335820f0eb61b2452a81450b82082212bc2d11215051634a8773041e1d840a283b90ffd08fe1ee8058828b1c4c3b9820f09961a54335834f0ec21d6c36a8653067e08f40598d6d0dea137c010848b047e01ec2018477073e06643648a550a762bc40688c91028908fe34a87730e2619ac1a7820f0ec21d6c36a8653067e08f405986f5099600a415c80bf1ba2242a11ecb331221083e33586950ee616545d685950cd61c4c3b985af09223adc04b86cd0d923a3a104c7130ee619ac35c875b0ec21b544b88653067e31cc10740b3841216342ca87730e2600340598dab0cf20c92059c7730e261654335823d1d6e1b3436486530eba0a7c059423d8cd61dcc2ca85af175908263b98713001a1d6c1048b6f117d08862af85671b55084e3b986790ace1ae42318b3105321f4a052c8ad014a2322108c65f0e5a14ec2ad8795033e0d5406985d706ed08366638cdd0cbe2d5471587290ab6081435d83e90be507660fe89e8826704cc1b183b1198e242451541d18fba30ea0c2c20d0a8904ce69283ad03460e42085cba3006d041e101800910620be435f8a7309a60d2c47340ed8bda00dc25982df01da242c2f684b305be28c2076c3dd0bda12cc16f8833120e080c6258d6710b62b6c2fb86590cc203b443386bb0bb60c4c28f89e90e8e35f434740c780ce031c6b040cd8abe088202fc62f000100de000803713660fcc564403780be3054000804f134e276c01b88cb10622dbc09b8bba80bf2b1402f89b3006e232c1698a05019a247c18c89f0819b017c18b89b280bf232c5fd8ac4806f017c4d9803707da247c474894510ca03344458035020e256c59181b515e627142a9870302160a2c43c410791960ffc02fc3eb00be2b44465805f11d2002448f8037065a25144328ce1138a26241ab8107120a0b9444d810d834a0c62083c513138a2bcc145806b13ee22140688449043e317c04c81d080bf017c06dc04b0001017e02f89a712b600dc46580db123e174408689890dd6041c000410d91d2219405f8bed006a222a083c9a71196276c4ad80bb128a219409b83190e7a241451a8c091271017e06d891f020e1ba411f8c8f00be00dc47488cb0ba208f4445832d021a110c406821101e20fe42378aad1b5a357433f873c820f256c647803711d2232c36a86fb132a036c48f823d11160434474888b065a00dc465805f10ca33cc0ec8af3138a03dc0c28357020e28cc3d7880d17ba04cc109423d91962514432844681b7232c47483a50696298c161405f931234c401bc037009f18ac00040379196269c02788e9006e033444580db120a27dc4ef80d103f2017c19680090aca1bac288870907e21364533822501361b5c12b8e2881b700dc18c804e806f232c58580cd120a222c6bf80d11196080c01b805f81d6262201bc8e9009e0cb4288803707e2103c6ab404f87d6232c4d983e10c5a036c46588e900be26cc4a2895b05ea2d0435f86c305ae1ca422783f3134e323c2018b69047a39dc02740db919626cc06d83e197f6269a06dc8cb11d210544ad80d101b6241420b83e11311105e647805f065a14441f88a6901ee076220ac8cb07ff26cc5fd8ad081b726cc1f989a70c5a26cc4748009123e0fcc4d387071196017c432895b191e1cac29d80db0e52262432a85110dda13640868c930bf10fce5fd88ca87e3325c0a6814700ce13a21f6c8e900120fae44580cd819a00021f0c9b1179a232a1dcc1cb15e90e866008bb886ef17d42f9820503fa1f7a0d3c1a711ad0d4e37986e6846308c4277434f98262ee212ec4a704b90a0624382b68463061c06740db8a86155416a82f501b603b44d0823081cb1de41e940cd819a2c2407289b3119618ac4d38d130666298a07dc5d30b9e162c28c40e5919603340d680e5123d034e07d80d3024d033606688ca81cb2c0c1a589048063039466e8417006227ba066cac90bda0a04066891e850318bc4ad83b1075a0a0411ac23500950a0643280df051604b40bd80571391033606f89a7019a09c211bc4d512c60ff4218848712ca31fc2e94105820a08da0aac431050205521a4c73f1ab20fcc07142ef8e2604dc5dc42d190ee02fc4a640bd817a1292161c91f0012222a148c1ff040e175c73482d916361e0c3e888110f7e0a441d583ad19f6028c6764291914a0a4430a40e38032038a160c6e90cfe159c52a42bf8abe2f4215dc3f10a1e159426a42b9919e236c05f886c827304e44c040e3802e003c071887484cf175c1d041398772245a07fc267027100ee07f803a8137026c01d42b7965e00ea150cac70075084e109803a853b0b0401d42838c4a00ea130c26704c10a061338cd884ff099c712425784ae00ea13ec267053909de6e9803a84c724dc01d424394ae00ea117c2670541085615b803a841f09dc01d407f84ce01fa105c281007507be13e803a83d3099c34241db857e00ea0dfc26704c505e6141803a80f301e401d417584ce08520abc26706a50526336803a827719f401d41378cf600ea099c681007504c6107803a8183082c01d40a984fe00ea00fc2c30075003637989308003000405488868003231c0008c8f001a)))) (q (q (q (ReplayFast.packedGroup 6 0x19ac38a83a10866003401b877301f2142c03a848b171200843ee86b90d2e025c247802d00fd01d6026810700ea04e4456878b020622b209cc3a507ca2dbc39280890c56230c6b38ae504da0eba03ac8bd00ea236a083c6fb0656045c74c8147005e03d207cc02900120c5c3358715074203e445688db01d6040e315810711c103e6006803706960c5c1d2872501f2040c04488bf0e1a0b6c24d862b0f3e230a081c0eb14e60bd207cc66b0e2a0e8445e80758c562eaa02ac5d90cb217d201fc0e10a5100a601f800d006e1dcc01484410ace121c5988aff062e0d2c02a88c3115e0b2c31786b9116e012c3058051054a01d40e7802b00f602cc194831e8167209c45988ad06de0b6c1d78251031901ee36886df0e7901560148567007e0d2c243877315fe003416586b90096182c02a8075865e30ea02ac271039d00a65e98029039e0d2c5818922805300a4004840916de2f9201fc04b0cf22f5409b86551532080c5e940298aca14443758e92801b05140148655026e00342c68bd519660dea006c03f001a1dcc125861f03c500fe39d8029801a0514389834f0052121c248807b0ffe14ec2af8b9903e60b0a014c00d005207240a28773007e01542b38bd3001218ac5f283171062376202ac773001a0154014824b0b2a1f7404b86b90eb22a72014c00d0e260d3c3b980290166015459680f90c5e01d207cc02901661dcc0068055165a00fc389834f028a159c5cc8bd30c5618bc0258dd9184a359c58182030666020a059c713001a05143b984870922122c3ff862303e601ec2d7855f04423af46128dd117c901ee00684910ffe1c4c3b98eb703c61b242ca885880eb092c2e985910a31015615e8b90801b1c4c3b9800d00aa0d3c03d85670582121c598846300ea084c08185910d0e058464b862f0272095c2eb873f016620cc4888bed122502ce641825880f701ec3898055069e00340a2877317a20064007801701c610241e783d1016615c42c885951b5603e475b86c902b230940c7cdb30095056624581031b9903e6025814500f600345e880e3002e006400783cf07a202cc2ca85af0ee61c4c02a80f902063734612834f081216441338daa82071a6c14c86b881f302cc2d780550b2a1dcc3aa8bac8167051403d871300aa0d3c05986f5031d02ce3898773028a01ec5e880e3001a1d6c34d8c970d5a008203ac055001a1c4c3b9807480f7015400687130ee616342af80758b9a02c46378eb680ab00340a287130ee619e403a820f17a216344b083750b9217340588911121611dc02a81e280eb012c05981370cf219cc32a800d028a03e4101862f00f600640078017184a01d4572884680f71c4c3b9858d03aa22f4572807a81f3012c32a8a99016719e4339800d028a1c4c3b98dd90b1a157c4b083750b92173405881e31302254c23b805581f2200c0818c6a801b05143898773001a16442c685ad184e015433c8137177e36ac07185150a22309454f820900950156389800d0b220d3c5ad804b0a2a00342d687730e260d3c61385910ae2015418c80b302b226046d9895282b300342c887730e2616b4613834f0a2a015418c80b30ae2056445e894d040619dc36282f282b300342c887730e2616b4613834f0a2a015418c80b30ae236cc45b8203152d02ce4c68159129d01563b9800d0b5a1c4c1a78c270b6a16e42c685950b22051411e8055131a36ac05988f9117e1a6c16a82f3012e080c03c82150ec501563b98713069e08f400685150ae236cc4788667116d00360a287130ee6132c02a8477090e124424585c1184e03e400685110a1601ec0f18803047a040c3ad86870d561a6c75b80970d9e065429c8dab052e3762081c3570ee61c4c61384cb028a1b2436b875714aa02cc32a813715ca238442a893511fa245c16d84030412147429a814f060e0c1411584190206086412883df07b22752104c23f1bb1078e389875f0ec21b243558a5481f31bd41c3400d8ee61c4c02a85c10b8e078c343800d01f1078e3b9871300aa170461384cb0916013424381450412245c5e8890b0bae320c0f1891284131c4c3b984cb00aa122c02685c1090e051407181e300aa1dcc38985c10b8e03e63f386b3069d015638980550ee61d7c37a814501f2173c01f85670aca063e175840881f31c4c02a87730ebe1d8436485c30d52295202ac773028a1c940c782bf041e173c0cf81c700aa2444177835f050a31ca02ac0290e261dcc2658209122e175c483809906ae12cc07082f9072a0ae4093812d020202cc48986870a121854485830100aa03e217cc02911d62c0c45842bf831e1c4c3b984cb028a0afc05f81cf0a2a142c0e3807b0b9e00fc2b3822105f2270c37a826784ce18ac6ec42f9872a0bae5f28b6f17a50afe0c781450ee60afc28881c71732173a15fc1450e261dcc15f8349047a22f45cc8395184e236c09c883106310afe0a286730cf204dc0718c73072a0a1445e88db106204e2142c3411079063e3b98803050a08f42b285110b9e063c0e64285828a0afc05f81cf0a160a1429d855f0ace0b0e1108019001e005c5ac881c850b1c4c3b984cb057e02fc0e7851500f6204c4018357028a1cfc61385cf033e31ac05784df0eae2cc435c8285016604dc24d823f11c2215447e82db0cee04141d482af1bb21e9c28e846a857f204c40183570e26) (ReplayFast.packedGroup 6 0x30cc5a88034828b02fc3d9818082732aec18282890635035669a8bdc809f013c06a4131804a07ec1b080d714250356000804b130203544248131034a22f2098c00101aa260400689871a2622f206ac98101aa21f409c80371252212406d814f000204c446d8145117904c600f85d7065a00d40ac884700c604c4123862f042e2b044a641598dea0cb406082e7044639746a2829c829f000409c8037074a053c46d888111ee08f43b384950ed9053e45e8929109205165d388f718920c644c340d5827200dc06a898700021d9c18c8b3281ab260406a88bc827304e4027816a827324a44248a75117904be0068000824b1db401b410f8856199438288090e5627a42908c3681ab344c06a88371602043c0d6811793c60ec4096817b0516027e04f89c8821f0f1c1788cf081ab2c0406a80df05f5035635f872915020b5c6848d1301aa081c17881291976234c28f810f006e09e459c81a713a5043e1d2840d05a6342439f82910095041e2c8803682071c1c47e40fb8dbe2c6207cc06300ce0b2c37580f900122384275898d0a0e129c22c40f98dd600dc4ed87ff066e0f0c1fe883b0282214469640ed84720bd40758980805b00b44c080ed11fa0d2c74440ed85aa326c4c0802d16de002447040e98f1e26b44f4825105c62faa065c323090102ce32c8d528157161c22e89ae812700344ac407583ea27da014c3291059004e2ef8dfe801b01d41a580b30026003401b80ab039e18bc01487730abe01d418b8aff0a3a09c404940b381d21acc31780ab0052162c256855f0e2e14e43b9873d0d9201d41a5804b009a108405980ca81d300a42af84ad0e2e162c29c862f0156004c03a877301f6072c07486550e7a01ec364804b077a20b4065842081d301d43b9862f0052157c00980ab01f62cb40cf81cf15fe033409380f7146e03a407680f3869609c2076c8c3187e22da074c8bd13ba236a066c0e101be22f2055c0290ee6157c03a800d0156142c1e98013062e0e9457f851d006e03342258092819b01d418b80cd040603761a580d393be020a066c0290abe01d43b9801315fe03264c08667069623f2055c7730052157c57f8075062e004c0e483d3019a17342b8800d0a3a00dc1a58093015626044a9818f131902ae10183f6812722cc41388c3117a22bc45f88b70e1a126c1ee84bf01d203644a187911c32151432c87f2802701d43b980290abe2bfc00983d30a220752009c7730052157c57f8075001a073c25486eb087a03e4055848b0a1e0d343ca82bb0b92289408781c303960ef41db8355114203cc04980c90a6636bc00940ab8ee600a42af8aff0e2e01d4006803706960e8432a84a90dd60c5c28e81d50a0609c446188af116e22fc41380ab06e603b402b80d3025a034406e84dd07ae17cc20f847b0a4d03e63b980290abe2bfc38b8075001a00dc0e7834b0742195418b819f034206ac3ca81d50a0603b613888b3104e230c45788b7117e1c3405583710f1e031448c86c70bea00ac25181d8818b0b8c170802b13d102ae386851d049e1d2c2b8883d029e0ce40f5833b05c617cc1288a0280eb003401b8075018a03b445683650156278c0e740ab818a003401b807501da22b41b287730052157c57f80ab0a220b3c0ea40ed80521dcc055855f15fe03b40e785110c5e0752076c00d006e031403a825311a220ac53a40c580521dcc0558431062a04dc03a855f15fe245c4588831119d02ae03a87730052157c57f800d006e02ac458891116de233a055c16b05be094c46d40758ee600a42af8aff001a00dc0558075018a03b40b5812316b503b600680370ee600a42af8aff018a00b405588b11222244c31780ec818b1dcc014855f15fe10c418a8655026e040c006803700ea14440e780290ee610c418a81370caa143c2af8aff009606b460b808f1b2a24d453a408f916e031446140758ee600a42af8aff0e2e10f421880f9024601d437584a9062a07540e08a2512c6195409b848b0f2a20942e4819f0b1e14dc63988a1039a023c0df834706ae0eb4081c103122d01d607c800d006e1dcc014855f15fe00b43178074820732cc45840f9805202ac00687730abe18bc01b8aff03aa00b40b588b11222244c076cceb121502ae014858b095a1bec05581cf022e142c27d40ab824600a42af858b0e2e12b429c8773015617340c580b08157003401b87730052157c57f80ed0dd600b42848075815601d416f8a8d121503b609180290abe162c38b84ad0a7200343b98aff0e7a195409b8c7302ba03b4058c5cd01620732076c0370a0600b465980ab815622c2059c6fb0a021a0c08d815e80a314441ac4029809618ac3178773009a00a4006803701da0bdc5578b310cf202cc03a86eb17721b740818719090e31cc00f86b900a2023c04a80f88207140c17f89cf08c604bc08740f98dd600a40068773046e14440e687cc816700a4006803709660b7c059802c81db003401b8773086619ac18a802d00ea0b7c059c90b1162003407680eb07ba0c645b788eb1606073c510839280eb244445e8849125229d40b5402d922e0b7c4c04029805219ac38a834b062e00b40e7862b04e20e843b9862f0596003401b88bd115e22dc46180e10e1a2b5c015853b0aae01ec059832915b222fc41684910396049435c85cf06ae1a1c2b8874e805b012c0e48029062e)) (q (ReplayFast.packedGroup 6 0xbe315800d134a18bc4ac853b005e144428589871382264a017c00d0012239c0e48779065e0b2c1e1802f00ba0e0c0cc8903028e0b6c06882f5119100be0e48779065e0b2c1e1862f00da06740cc83a7005e208425384af01e901b600689a50012239c0e48779065e0b2c1e1862f00da16bc248809700c60e04151829f120600e416d870d0096175c02686c709f229bc24c811109ee225c36a81f702ae0302036c1d10fba07243bc806d00421ae408382a7012e09b407f833280bb07243bc87dd0786003409c8487019e0174473413980da008435c852b04b60732067c7dd00da1de40e483c30922025c006829f0546121c17e862b0072033c03e88c904f605e2067c9a5017320c446440ab95320eb41d881fd040a0d9c1b482af04de1e3c0b88173017227a2036c00d00da047405589a504c6195406740d99876055c1c0849101fd033e006804b1b2a2322036c00f0caa14ec006855d027201b43bc822880db0474067800f0aba04e4295800d123a03640e4806c823b003c32a885e81b3003c32a853b1742157432a853b001a050c0eb40cf8aba003c32a853b001a033c5d088890f3a2322067cba1130d009e0c682130499003e317800e802f005c1e08107031e13dc280850b0496066407181f30239003e007866908be009c00682bd1855009e0b186a9024a195429d800d0a3a14ac297810b029e0064397886112822564473899315e2126c5b68403004e036433b83d913422d44641818712960ad40674163801e003415e80ab0aba261a0a1c0ab02862322007c6a908be07a40b1800f1302254c006853b0caa075c49a8855024a195429d8019131a2bc424d8b6d004e0f640258db3080615c42778e070496053c1ab88e112960c1410c89e903261c9a0f4c00d001e07a44a6853b0caa075c5c788b683d3003429d8655001e075c09286550a7638b40f483dd07b622f44248129043a17d410181ff05421474295852f0576236c39689dd0e06021a10ec6550a7632820f4c6550a7632d20ebc959134a261c1ee8c508033041c0c78256801f157422f86550a76075c0a482631bb20f040078019002e309412f83c510361cb435d86bd0e061c142f9821d0095075e00686550a76075c39789a483af003422f81e90c660af40eb421d88060f6c118867683af1954006886112822564025804d0bae097c4c98d4b0806320c54c81d705261a4410288110f8227a410e84a316c1097e083818f04bd05360c6829c828714ec2ae8b27130d048600681f500c6055c248820b10c5018e1108215012d00e60058063048e00e40a681430a1604820a7c125029d0af632a8d3a81c7038c5e84229974224720b1c1a1032a37620a7c18d04ad01763bc81c9001a07cc40c838909220084295825b0de238dc2b784c90a2207243bc81f310320e241bf849100ba058c010825b029e37845718e4915f6013411483d0857706340f982508337235445688db11c22a3443640b5833602d215cc02d1185099e12e8267081501ce330855100e60f6c22842a58696020a13bc3a50447003420641139236003448e40af8446144c0358277048e044c67180af063906062538503031e041c0c08820853b06fc126429980a60942133c19b04cd008e45889071066331c14c86bb1abe342468989f319e607fc011429991623424663890710661cac394855b0fda2acc4f9429782920ada148c1eb04990a26343829702c10a160f5809684f30b6c4cb426d8e7e0e8a133c73f0b39096e39f859e806f1d9401b42578eb600da128c75f006d09363ae803684971d8401b423f8b2a00da11ec771006d08de1cb803684570e6401b4221871e00da10ac38d006d084e1cd8036841f0e7401b42098b2e00da0fac385006d07ce1c5803683d71a6c01b41e38d2a00da0b0c161006d07663ab8036839b1d6401b41c18ea600da0dfc395006d06de3b7803683571d9c01b41a788ae00da0d0c71d006d065638d8036831f1bcc01b418d8dea00da0c5c71f006d060628287e482fb096c006417b8afa0c220b7c51107dd05ae37584da82bf027c1bc4043855e010a042c54d010902ce38780b282bb0f1c1f440778bba0932030c06100ed0566380874882a31bac19b414f8a2a2aa2055c5ed0155051633583be809f0b7c02741399d52013a094c04f1221027e0a8809e8237163401b41178df6046c2c984fa813f027c0948855035a037c08b4129813e24d442a8129035a037c1d889e305ea06dc15782ad05a60bb2094c09f126a215453a409f835a0ec40d680df13c60a2c6bf812d02f604a404f408781ce035c4ea407182de05cc0388b46810b03840d78172808f01140238b21105501260248ce1009d01260278049115e06d405f886b16520fea024c04f0092232459e8827116602fc2a681b5139616ac2b88e3d02d6230c01b808715e627140c282af055a0d5c0c480010f421d9c3fa817d0ebe35ec24086d907c60212043c04906322322042cb6d097622fc24c83528093013c2a58c3513ce3aa43958cc91d722d4c5408703089a01243d487d702720514042808715760df20a2c54b186a1eca09cc04f0a961cac3818c3519923ae45a9844d0fe601244138139115a31d41b089ed13ae33941984139809e02fc19a40498a9602fc3958cc91d722d4c35f870317620f1c22683ad07561ea40d487ad0272329c0a28049103e) (ReplayFast.packedGroup 6 0x5a46c14025802600b44d288c3013e220c01a89531346331c1968935004e100c079810314a1004e4708013122e230c4d182cb13ba245c11e88c301a2037c075888313020cbc50585110786230403140139872230c49a8855002603540764013934618bc49a8855005a26944d1817711fa062c461895300a603e40c781a7131a100c58689dd19e60094009877e81f309441268571020e1a1c0b083bb1319009e01689a51186058401340f3831a0b940df810d063e03dc10b83d481331b7c0ca829b0d310196461893510aa302c48b4053918624d442a835703bd00b64618065005a245c0a380990e4a010c39888c3013e220c07988e1031a31cc17281bf029a094419688430fde014c117834681e702640168917028e230c49a885501e60ab407c40d583be2774586836301ae039c06a40f999e631d42c28b0c81e700b448b8099118624d442a80ed8762077c4ee813116190266461809900cb01944d14099805a245c0a380490dd606d439280430e62215418c88fd1346303c064873d0ad237640f1801f0d7218bc24983ad076202641ad835d139100b60168775134500b6461802d01e6220a016c147005a230c42a8009065e0d2c4708a73062e1cec39c81491302268c02582cb0cf2161c254862f12a6075428382f30472263410083d707fa100c01e8419042e11e40ee407b84320792016c8c3069600b41388882805b230c03d834b11fa0b540168715062e0e842198009065e23844d1804b059603b44c685070c5e0bcc0fc89dd01a20e9c07c88c1048e025c249899a81db048c21988c3126a215427582f303c608040fd86b90c5e11dc4ee89530926035c20180990f0611b420e407b9c1e051a016c9a3118605244c086eb069623f416a802d1bb215a439e87310dfe1b7436d807b126a2154006815f05ea220c06882f301da07e41fa800904f223820a4c1470a9a2c9c46140c98e2e3542016c8c3005a3564064402d8e2e00b439e8561057100b646186eb0059051e00689a2827304e42e9411d8b9e047435c41458ef2268a0a1cb2511f904fe2ac872b0266349438287030362068c56689ac822328044a9410d831a06fc19040cb84fa0c7a048c927150e0eaa013c935004e23844cc8167034e049447e818b05060934085822b046e0432013c09f110624d4013813f188a23f41ab80ca804f027c441869d024a103c04882570216009c11f810d9bb20b1c04b4091926a02442f286330506052447e8653148a0b544e687070492113c19e8525085503fe45b840315d2328a07ac8ad10d6040427840118ef221ac02b841d08ee004204ec0ff0002232441388b300be22dc2018ab902b21d2c344868d0ae218ac46185d701ea2a3c04e83dd117a14441d688b103921de45b585cc81ff29b409740f58b0615fc5c183310cba360413940cf83e6063412640bb8a1608fc5534037806e02de44480af813e232201bc5d7052a104c02680bb0bda010c1ab894110c202bc6a58403042e2ba4343803711ce0d8c18184ef1192128c58684b90f1e2bcc23f8dc0806f063419680fb063a316401b40af8086264c0c78861006a239c1b1804916ba15c40da83b10f9e2722055c125020e097c12584010d0e2ba40b0407388f201ca051c9d5168e1c4419c409b86d60db46668732811715741a8406b97c6240a030c16104990176489809f117d00ee0f9823d078500a67068043123a00a401d82d505a6240c4bd88e6807700ec580888880772694021891d12822184004803a80532694021891d12822184014803b91ce0b4c4ee8a0505e602dc01d4029934a175c6af8043123a250417e8009111201744c982710df60024444832906fe0b940148a5d1aae0b2407b89af04d204d202ec5d71a96320c346823a8087013c02e886112822694464809f111202ac4818c0b11ce00d419684e10086033c2eb808b0f860cb443084b312b208cc289806b03f2080c5bd809b0486187444b8c5f00c2025a021c8c9013e222443089411816239c259832d006a02ac48183ad0756067c0518a5f01ea175c67d804312b208cc10f81f9040602bc30e4043808639142c189c881eb0e94025840c819f0d5c1b288e701970b9444d40ab827e232202ec05d0156230c0d9800d01960c6470088ae819722dc00680bb009502ae13b80ab12a604fc47e83a5013e0c344e2835706ca238419682e5006a391c34c40ab84ee0e9420680ab074a013c032831904061c6437584b3036a03d44aa873d0ad2158417b80cb107e253c0d284a7087e05141a181ec819702ec2f2817c8157394c13b405d874a088c02780cb03ce027c0dc88c300ba2364457405d813e209c459841300ba0c640dc86eb074a033c29d85690ac216ac13382f70fd62bcc4e280ab0c66029c3308a2c819f141458e8c9501a20f5c09380f70622097202ec09f104e06e445f85790b52111402e83188197013c06580cf01fe043445f84eb07f504362708035009e340407fc1b501ea33d401a882b0966043420840f5836a13842bc83b11c42386c70489c5185a0d9c22440cf8196033c4c684eb01ea0b9447040f59c1213ac4708579126a21540da89c515e611141ab8367185a293c68d889a819f230c270893510aa00d460588e08197032c461813f11f9032e0658035006615e45f98082819713044e2406d938a04ba02ecaf3138a30b415683690195))) (q (q (ReplayFast.packedGroup 6 0xcbc034806b049501a6002804b00260b2c197861b0ae201a40f5862f00f209c445b88bf080603d203cc87f10da21dc46f84031a960c0c2784069847e001419782cb047a025c248806900d718bc009806b04e222dc14488be80d721fc144887680d30adc1058244805b0b2c025823d00d20ccc09a8c3b03d600b41254069847a0cbc199865f0316012c54c8203005a092c1288687031e01a2016c65f1532080c43588ad104e08f42b88107117e040454880f509da22f420186bd042222da010c013000a08f403181cb005a008432f8001092234ec2e74021805a001403181cb04421e1410a81f303ea0d5c009823d0002012c248811d0bae00842e781c103b2078c317804d076601e4035850b0336186c16d896d180e0c1a035c78500d6020a03cc55d099a158c555406b8396019c02c87630dde01e40548aab048e14b40f8822c805b00140fa8157005901660e5806a805b0014031823d039a046c083822103e60d5c02c8001092200b416382971b56363c5e9408383961e140008519092204e202cc00500b20002035c51100610166110878500c608f424886b9058e0a5c0908aa080a320c4436404785960002018c32f018d00b6248811b039a0b1c14b8be48033158c2314005825e03ec002809f1192001400c801301f600b40d6809f024622b44f183b10516000409280b10c5e22fc00088b3116e0a2448c8065115e052c018402d81f6001405780fb000a004c00c84b3005a197c02384131c5a0832023c001035a0ec415682af13c630bc60b8cdd0e520d5c09988150dfe1aec49087870063320c025402d80be06b44f18c2f07620d840d68c17013e048c45b8001139204940588057199e22fa002c00510d600144448017903e21cc007cc7d0025001607d800f07f6006400980051282239c01a8001024a18bc045895900ca246404180d303fe081c02589f71582320c06b815a800b004c000862f0096000e2eb8e6918fa0f240018005078e09d4490400f85fa004c08180190a2203ec009802d11920004092862f001e097c00b804d02c1003e4ac88611282000416982fd13260a2458681ff040e0bd406880d70f22205c007890300d62bdc02585d70436320c34880df179d003e092818b006208dc11580970922003a018c125049a092c36486d7047e13642d7800e805b03b407d8013003200b44598827000205dc31788af116e014402985d7009a097c45f8ac11a12331c641821b176900b607d80190a22004c000862f005a041c12f80d912ca013401883c0805b0004016804b05a60bf4023810518fa0f241e3892117ee0ed45478090805b24b442680e2803304bc07d8059002604a400c80bf01aa00b40864059803204a400980590176138401a810a80b3004c07d80bb1c1a264c1ee805901b5042e47381039062029205dc0fb002602ec016810a81770004317802d11aa20fc490813e805b0f7465e401981f604a405f801300320354000862f1a1e0b4200cc01301f600b400c80ed0a16041c000862f002e040c0f58161012e013405d4019805a03b427080350a16041c09480010c5e040c00c855919f2235441f817711e1040e0e38af4805b04a405f802d103e0964000804b17da040a086c001020718bc168402d8252040c016410b800218bc00dc01b0095040e70280010c5e00d4000804b17da006a016c02d13260004317895905ba012a016c559000233e468f8001008e396c6848c4f005a1974317804b02162fb446a89210205042e46e892d02071e4c586402d9cb638b465b872f0e5212e42aa81928033041c0c7818b003200b412840fb8226004c07cc83301e7241c63e88b081db049400040e393ba014c58680d70972331c68487ec81bf1904348408b824a00340f181eb0512325c4ac808b0f29034e092806501a5014e2ad8a6080a3062c0d3810b0506014c5e9856300a1005e06c850b020e063c00c86dd034213ec1318017022a0a02007c2b7001e098c08d85c8819733e445b40b5831a062c03281bf01960d1a058c1070302129c281896501b2038c0d0855d016a02c206cc19503c6006206ac1cf111101960c5814c80630684085402d854e08ac04b4013805a26940098d0b0062004c01689a51186345c44180651346055c16581b703ea2a74273809703d6014c125818f0c5e05542cd4065805a26940098333028500c646189170026215449a802d134a00c40884053831608dc1484031836a154c6648cf30e562d042d586bf0e06039c23c82f30062043c39740139402014c009802d134a230c49a885500ca245c004888301be2d2c67982f50ab6151c16a82d711fa0bec5f8833280cb254c0298013005a2694461893510aa027c4418035169633cc2ad854703a6268c0328cdd0fda2f642384065885618dc025405391c2230c06a802d11c2230c0098b6f1302019402989a30ef20b2c197851101b1014e47088c300a6035664c888280a723840098065028a2384461802d134a004c032833311fa291429d8b6f130214441d28a0b04d61732012c1f3047a0ca4004818d03862cb41128a37063e03ec17482bb020e047a009ca010025001e0df80068027004c0c6802d004a245c19481f300a6268c16581351aae055a029c013004a245c00488831186009e1998270804b254c009802d134a230c04f8883006a0cb44d18025009603cc47e827f13ee) (ReplayFast.packedGroup 6 0xc32005c015000a004c1018a0505f6277c6788055196e1afc36282d305ae0b6430d83c70cc2006c6e2800b008a38d4426400b81ce002c043401b854a239a00ac0050086004c1018907106600cc0398cf305e60bec23880550d7e0b5c07387ed00171e0c2ba854102f5001e0028a470025001600a800b000e00140098333164a186a00ac01b1192002c0038027000e002c00e801b0026001401080150c1a232444481ff040e07e400488e705a625044308d6f12b200044ee80d101ae1e0c3d68025042e06f40844025865e076c123806700c60f0c41d814103d60aa40f786b90926114c5c384d68043006c464800700160ccc4ef8902803b0014009801b130e23240758a1907ba383200dc00b062e001a00ac1b7135d002e06d800b000a004c00a801b0a92095444440158002001c009800500160054165886b035e1cc4577801d031a07cc19480cf05760f0c34381e303220994010831d041203dc5e9812702a2033200ec0050016004c003801510d622b400e84070cc219540d788b30e622bbc07e802d117a054431788b7005600940fe807a805b06bc2a68add1c9e038450c803f025a0f9c0b68034803b004c003800b002a101c0038731002600140058015104e22cc43585d70be62a640fe8205115a03f400e88bd02a206bc577862f116e01cc012873b06f612a401d40258dd60b6c459882701921cf45e9853b0c662a6c5a380a302e201bc04d401d835e153404280e107c600fc0388b1100de01dc074401584aa0464028400b800e0014009800b002a006e01688c8802b0024418802d11cd002e398800715de004c02f85d7074a0014000801b00ae285c41388b300120b2c4568049117a054401288bf0806090401880150dae002c2738a9d012e07ac125816b07fa007401e821703b9002e0038009001500c6003873102a20b2c577805f000a03c403f83fd0062139c54e83c300b6124c04b813d163e07ac0c140318dd600243988aef00c60edc0338031059a133c6024025800e1cc40a886eb15de017c026818f0a0e2d743dc805b002a07540e6873b00c600945e9405780260014003805f0002006c56f88310e622bbc004832f0596236c375815100c21954064873d17ca078c35c8493015a02340e28a9d004a015c00a402581de03c426784c9087600942f4818f1bb61b9a030cd950025005600382cb065e002402d800b8442018c10a83b700ce24cc005801502ea08b4123405b8e622bbc2738a9d050a093200dc8b71062006a02bc6d51266194c00a8260804b00240e28030800f001c009802500ae22c412a887080af0004002800700260094016891d0096000400280070026009439881ab00ae04a44588c7304062c34467818d065a24fc17281bf053202d202bc00700be242c4838833004a001400980498a9a061201ac7970ffa016c2c480a10b4900ce6708232805b197c37c4007804a00140098001005a001c01980b6805b00040d58731000a01242598013004a06d401a80571bc600b202bc001000a00940da862f011d00d60d5873100da28141ab86c3005a39a40d240338cbe01242598033082600d42eb84050e521cbc10287050e06153c034404190da027c4564035882200ce159809f037208d445b401b80362352003c049006612cc1018d1310c2069401a88e7065a089c4ef8007120500d6418803380660292012c005002600d43988025000204dc0d5804b0bae06d402486eb06321cf430d853b075a0ec47348885051633944e4403b8dd60014026803b031e0824020883c804b00d40028013180622c4012887100ae233c0c6827104d20b940df806501ee1a1c132832680af0014009805700690096000813718061cc402b88cf07260634270806102521bac0124061809620cc5f68b5680af300c00081371162287439882fd00ae04a4375831901921cf42b48ad503c618bc35c8493011a270c126824b031e166a02bc0eb160e286201dc51b18d100de02b89ac806b00ec01a809f119200ec01a8801000900d601d800500260184444800100d6239c01a804b1cde175c430803719060eb41d5828d037606a44e4406b8002012c4648001128221840ef80371cdd018601d8005002600040308d9d00c21be432e865700d60fec0da83b1138a0a2c2a98c75199233943db406b836a0ec44e2828b0002332403587f318fa1f5404082b080d718bc490406982ba17ca030c6f90cae19742a981b515e627141a28d4f19920a2c0c487b68077004c07c891c805b069c03040258e7a2b540f1824d04ae083c2fe4021863e34fc18e4005825e001411e802103e60ca4012803b05961e1411f824b01320aea010c0130042239c05c806b005a0014010823d03b60ccc1e188c9039201a2035c005004200b403181f506ae239c464804700b201a6138888880b3142c1438164808f239c4c98d8f01aa01645b78986805b00844738005065e232464c8888804300140108329004a011c01d40218042001411e801300020b2c0168069026a30ec1e1809503d6092c2de8157047a0b2c35c824b02360a5c035406980260014000802100d200b40ab4069800a0ef4034406b82762f4c5508c9917c901a6002823d002600b430d8707065e012c03484e1031e041c055825104961b743438ae9080213dc284819b00d609c406688b7117a156456b406b85560782034c005047a)) (q (ReplayFast.packedGroup 5 0x2c5d780048017017c00580d50026005c5468010802f04bc464400b8026007c0058b8f000218bc065400b802e001c00580070032005a00fc017000e1564005801980122dbc18b88e6802f000c002804f01f500460498956800700043178003002e000400c8011003e012c00287010026175c7348023004a183c4968c0a80470fec45f83650139007e00285110e02007c011802506ca0c2a012c01311a220ac63e4023800a0fec4598998803f001400985d7009a39a45b5801f0ae22ce41b288d118fa22b200fc4a70a222d7441086c902dd00460088003119e00644198907000a004c01288b080070004317801705fa00440008019003e0fec02582fd0246000c009401f9216008c0094017800218bc00880190002005c0258013000a0c342eb8e69003e094c020401f81e6004a00bc011003200040258005061a004c2eb8e69002e004c00285d7061a39a402687010a061bec4e78da301ee15c43a38b391afa1a2400f8005061a004c45888b3116e0da42eb8e69035a014c0958cc7006d005e00f8013000a175c02e88b1116622dc2018c830d1206b400b401f813e241c63e4017800a004c2eb8e69075a014c66383b1145a029c7424011800200640088779065e001c002801f03920f0c1ab85110e021cac29d8c290b990046000862f0032000400b886b000a004c00388b71166209c00f8701004e0ca402580530e52342432a802b117e100c6a580ff1c8a1a1c1498011170500ae02680050ef2140c25386fb09ee045c2b887470e961a1c1ab802a804f22b400288b70096009c45f8101080603fc278874519a1009e0028007032e0ccc45740178032009c00b402b975a16f41e14027800e009a00cc001001a001c002804302260b143bc802b0a2207241978009005e00642e683c30ba603940ce8491012e0a8c14f803900fa0ff426b80ef112e0304359817880570034444800d000e009c464402585a60c3a010c007062d002e18b88c8800f0014009800b000e231c006817e800f004c0028a47000e002c06a82550025001e003800b000a010c089800100120b2c197800d11ce055c61d835707020164023400b8016007668580048017002c463802110d600744568013000a010c45888c9009606bc3f585d71166209c194834b0c361c3468f804900e6391c0128689016500962eb87ed0f1a031436384a5017a030c09340218016001402188b1003a0024456401d801600140098043118e012c459882701121c341b782db075e0a3c6c689f910162f0c19c824f0c8218440a9862f116e280c35b400b800e001402180130406002c00a80dd003721844a0815f11110056483883302be) (ReplayFast.packedGroup 3 0x862b001a002c4838007000600244394003801a002c48388b3079a0f2c00180051a2e250474d834b11d9001e006800b000a23440038c1911660b4c18c8b9c801b000c0028d0b0085002e0088003000a003417e800f001636dc007c00d00120042006c00d002620cc467800f123a005c00a88ea802f001c18c400f9066003a009c00d000e0c5c0094015800a0b4c00380748027000c0028d0b005100460068003000a005401080050006342c00d400d9162001c18b88c9003a000a005ca410725000e0058003001a261c4948849002631f445e400d8006002c00689848017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h56 h58 h59 h60 h64 h84 h90 h94 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,Z881,Z1765,(R u116 Z2578 116)⟩,⟨⟨(R u7 Z303 7),Z3953,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u94 Z1122 94),(R Z2034 u56 56),Z2797⟩,⟨⟨Z503,(R Z4061 u56 56),Z503,Z503⟩,Z1355,Z2222,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z719 7),Z4134,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1581,Z2395,Z3318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3896,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z944 84),(R u116 Z1852 116),(R u116 (R u84 Z2677 84) 116)⟩,⟨⟨(R u7 Z341 7),Z4010,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1171 71),(R u57 Z2076 57),Z2853⟩,⟨⟨Z545,Z4079,Z545,Z545⟩,Z1390,(R u37 Z2281 37),(R u121 Z3149 121)⟩,⟨⟨(R u14 Z759 14),Z4153,(R u14 Z759 14),(R u14 Z759 14)⟩,Z1603,Z2435,Z3382⟩⟩,⟨⟨⟨Z88,Z3916,Z88,Z88⟩,(R u116 (R u84 Z1012 84) 116),Z1905,(R u37 Z2716 37)⟩,⟨⟨(R u1 Z401 1),(R Z4027 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u84 Z1220 84),(R (R Z2142 u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨Z590,Z4099,Z590,Z590⟩,(R u94 Z1476 94),(R u14 Z2333 14),Z3225⟩,⟨Z791,(R u94 Z1647 94),Z2472,Z3501⟩⟩,⟨⟨⟨Z180,Z3935,Z180,Z180⟩,(R Z1070 u69 69),(R u101 Z1940 101),Z2772⟩,⟨⟨(R u14 Z453 14),Z4044,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u57 Z1253 57),Z2170,(R u121 Z2942 121)⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4116,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1558,Z2361,Z3261⟩,⟨(R u1 Z825 1),Z1728,(R u121 Z2519 121),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z887 u20 20),Z1791,Z2592⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3958,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1135 7),Z2053,Z2817⟩,⟨⟨Z515,Z4066,Z515,Z515⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2254,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z725 7),Z4139,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1585,Z2408,Z3322⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3904 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,Z958,(R u37 Z1885 37),(R u116 Z2685 116)⟩,⟨⟨(R u71 Z362 71),Z4015,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1177,(R u121 Z2096 121),(R u116 Z2886 116)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4085,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u84 Z1425 84),(R Z2299 u173 173),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z768,(R Z4158 u56 56),Z768,Z768⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3921,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,(R u37 Z1909 37),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z421 65),(R Z4032 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u84 Z1225 84),Z2150,(R u121 Z2930 121)⟩,⟨⟨Z596,Z4103,Z596,Z596⟩,(R u94 Z1528 94),Z2340,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z803,(R u37 (R u1 Z1672 1) 37),Z2482,Z3519⟩⟩,⟨⟨⟨Z185,Z3941,Z185,Z185⟩,Z1077,(R u37 (R u7 Z1971 7) 37),Z2780⟩,⟨⟨(R u14 Z458 14),Z4049,(R u14 Z458 14),(R u14 Z458 14)⟩,(R u121 Z1277 121),Z2188,(R u121 Z2977 121)⟩,⟨⟨(R u14 Z659 14),Z4120,(R u14 Z659 14),(R u14 Z659 14)⟩,Z1563,Z2372,Z3293⟩,⟨(R u65 Z845 65),Z1734,(R u121 Z2532 121),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z906 84),Z1817,Z2613⟩,⟨⟨(R u71 Z327 71),Z4001,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1146 7),Z2057,(R Z2830 u56 56)⟩,⟨⟨Z523,Z4070,Z523,Z523⟩,Z1379,Z2262,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z740 71),(R Z4143 u56 56),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1590,Z2414,Z3327⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3908,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u116 (R u84 Z1000 84) 116),(R u101 Z1891 101),(R (R u116 Z2694 116) u124 124)⟩,⟨⟨(R u71 Z369 71),(R Z4019 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1205 u20 20) u56 56),Z2112,(R u116 Z2896 116)⟩,⟨⟨Z574,Z4089,Z574,Z574⟩,(R (R Z1443 u90 90) u124 124),(R u101 Z2311 101),(R u94 Z3188 94)⟩,⟨⟨(R u14 Z772 14),(R Z4164 u56 56),(R u14 Z772 14),(R u14 Z772 14)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2464,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3925,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1032,(R Z1931 u166 166),(R u101 Z2745 101)⟩,⟨⟨Z440,Z4036,Z440,Z440⟩,Z1235,Z2158,(R u121 Z2934 121)⟩,⟨⟨(R u14 Z602 14),Z4107,(R u14 Z602 14),(R u14 Z602 14)⟩,(R u94 (R (R Z1547 u78 78) u90 90) 94),(R u14 Z2344 14),Z3247⟩,⟨(R Z808 u78 78),(R u101 (R u65 Z1698 65) 101),Z2486,Z3547⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3945,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1089,(R u101 (R u71 Z1997 71) 101),Z2788⟩,⟨⟨Z481,Z4053,Z481,Z481⟩,Z1296,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3036 121)⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R Z4124 u56 56),(R (R (R u14 Z676 14) u30 30) u142 142),(R (R (R u14 Z676 14) u30 30) u142 142)⟩,Z1568,Z2382,Z3300⟩,⟨(R u65 Z853 65),Z1753,Z2560,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,Z932,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z334,Z4005,Z334,Z334⟩,(R u71 Z1163 71),Z2064,Z2837⟩,⟨⟨Z535,Z4074,Z535,Z535⟩,Z1386,(R Z2273 u124 124),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z748 71),Z4148,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1595,Z2427,Z3353⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3912,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u116 (R u84 Z1005 84) 116),(R u101 Z1898 101),(R u37 Z2708 37)⟩,⟨⟨(R u1 Z392 1),(R Z4023 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1213 84),Z2135,Z2909⟩,⟨⟨Z579,Z4093,Z579,Z579⟩,(R (R Z1470 u30 30) u157 157),Z2325,(R u94 Z3202 94)⟩,⟨Z777,(R u94 Z1636 94),Z2468,Z3446⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3929,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1058,(R u101 Z1936 101),Z2760⟩,⟨⟨(R u14 Z447 14),Z4040,(R u14 Z447 14),(R u14 Z447 14)⟩,(R u57 Z1245 57),Z2166,(R u121 Z2938 121)⟩,⟨⟨Z637,Z4112,Z637,Z637⟩,Z1554,(R u14 Z2348 14),Z3257⟩,⟨(R u1 Z817 1),Z1723,(R u57 Z2493 57),Z3609⟩⟩,⟨⟨⟨Z289,Z3949,Z289,Z289⟩,(R u94 Z1107 94),Z2022,Z2793⟩,⟨⟨Z496,Z4057,Z496,Z496⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2218,(R u121 Z3040 121)⟩,⟨⟨(R u7 Z710 7),Z4130,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1574,Z2388,Z3310⟩,⟨Z864,Z1758,(R (R Z2566 u58 58) u178 178),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,Z882,Z1773,(R u116 Z2579 116)⟩,⟨⟨(R u7 Z304 7),Z3954,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1125,(R Z2035 u56 56),Z2799⟩,⟨⟨Z509,Z4063,Z509,Z509⟩,Z1358,Z2250,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z720 7),Z4135,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1582,Z2401,Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3901,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z945 84),(R u116 Z1856 116),(R u116 Z2679 116)⟩,⟨⟨(R u7 Z342 7),Z4011,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1172 71),(R u57 Z2080 57),Z2855⟩,⟨⟨Z546,Z4080,Z546,Z546⟩,Z1391,(R u37 Z2284 37),(R u121 Z3150 121)⟩,⟨⟨(R u14 Z761 14),(R Z4154 u56 56),(R u14 Z761 14),(R u14 Z761 14)⟩,Z1605,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3918,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u116 (R u84 Z1015 84) 116),(R u37 Z1906 37),(R u37 Z2719 37)⟩,⟨⟨(R u1 Z402 1),(R Z4028 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u84 Z1221 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨Z593,Z4100,Z593,Z593⟩,(R u94 Z1478 94),Z2335,Z3226⟩,⟨Z794,Z1657,Z2474,Z3503⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3936,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1072 u69 69),(R u101 Z1941 101),Z2773⟩,⟨⟨Z454,Z4045,Z454,Z454⟩,(R u57 Z1254 57),Z2181,(R u121 Z2943 121)⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4117,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,Z1559,Z2366,Z3262⟩,⟨(R u1 Z830 1),Z1729,(R u121 Z2523 121),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z891 84),Z1799,Z2594⟩,⟨⟨(R u71 Z319 71),Z3959,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1137 7),Z2054,Z2819⟩,⟨⟨Z519,Z4067,Z519,Z519⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2256,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z733 71),Z4140,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1586,Z2409,Z3323⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3905,(R Z61 u130 130),(R Z61 u130 130)⟩,Z961,(R u37 (R Z1888 u5 5) 37),(R u116 (R u84 Z2686 84) 116)⟩,⟨⟨(R u71 Z365 71),Z4016,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,(R u121 Z2100 121),Z2888⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4086,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1426,(R u101 Z2304 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u14 Z769 14),Z4160,(R u14 Z769 14),(R u14 Z769 14)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3922,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1025,(R u37 Z1910 37),(R u101 Z2738 101)⟩,⟨⟨(R u65 Z424 65),(R Z4033 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1226 84),Z2154,(R u121 Z2931 121)⟩,⟨⟨Z597,Z4104,Z597,Z597⟩,(R u94 Z1530 94),Z2341,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z804,(R u37 (R u1 Z1677 1) 37),Z2483,Z3524⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z3942 u90 90),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1080,(R u37 (R u7 Z1973 7) 37),Z2781⟩,⟨⟨(R u14 Z459 14),Z4050,(R u14 Z459 14),(R u14 Z459 14)⟩,(R u121 Z1279 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2978 121)⟩,⟨⟨(R u14 Z665 14),Z4121,(R u14 Z665 14),(R u14 Z665 14)⟩,Z1564,(R Z2377 u78 78),Z3294⟩,⟨(R u65 Z847 65),Z1737,Z2537,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,Z909,Z1818,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z328 71),Z4002,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1148 7),Z2059,Z2833⟩,⟨⟨Z525,Z4071,Z525,Z525⟩,Z1381,Z2264,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z742 71),Z4145,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1591,Z2415,Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3909,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1002 84),(R u101 Z1892 101),Z2700⟩,⟨⟨Z386,(R Z4020 u90 90),Z386,Z386⟩,(R (R Z1207 u20 20) u56 56),Z2117,(R u116 Z2897 116)⟩,⟨⟨Z575,Z4090,Z575,Z575⟩,Z1447,(R u101 Z2313 101),(R u94 Z3193 94)⟩,⟨⟨(R u14 Z773 14),Z4167,(R u14 Z773 14),(R u14 Z773 14)⟩,(R u94 Z1633 94),Z2465,Z3430⟩⟩,⟨⟨⟨Z141,Z3926,Z141,Z141⟩,(R Z1046 u5 5),(R u101 Z1932 101),Z2748⟩,⟨⟨(R u14 Z441 14),Z4037,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u57 Z1239 57),Z2161,(R u121 Z2935 121)⟩,⟨⟨(R u14 Z605 14),Z4108,(R u14 Z605 14),(R u14 Z605 14)⟩,(R u94 (R (R Z1551 u78 78) u90 90) 94),(R u14 Z2345 14),Z3252⟩,⟨(R Z810 u78 78),(R u101 (R u65 Z1703 65) 101),Z2487,Z3550⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3946,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1092,(R u101 (R u71 Z1999 71) 101),Z2790⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4054,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2207,(R u121 Z3037 121)⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R Z4125 u56 56),(R (R (R u14 Z678 14) u30 30) u142 142),(R (R (R u14 Z678 14) u30 30) u142 142)⟩,Z1569,Z2383,Z3304⟩,⟨(R u65 Z854 65),Z1755,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z935,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z337 7),Z4007,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1165 71),(R u57 Z2067 57),Z2841⟩,⟨⟨Z538,(R Z4075 u56 56),Z538,Z538⟩,Z1387,(R Z2274 u124 124),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z749 71),(R Z4149 u56 56),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1597,Z2430,Z3357⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3913,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u116 (R u84 Z1006 84) 116),(R u101 Z1899 101),(R u37 Z2710 37)⟩,⟨⟨(R u1 Z395 1),(R Z4024 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u84 Z1215 84),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨⟨Z581,Z4094,Z581,Z581⟩,(R (R Z1471 u30 30) u157 157),Z2329,(R u94 Z3204 94)⟩,⟨Z778,Z1641,Z2469,Z3469⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3930,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1060,(R u101 Z1937 101),Z2762⟩,⟨⟨Z450,Z4041,Z450,Z450⟩,(R u57 Z1248 57),Z2167,(R u121 Z2939 121)⟩,⟨⟨Z638,Z4113,Z638,Z638⟩,Z1555,(R u14 Z2349 14),Z3258⟩,⟨(R u1 Z819 1),Z1724,(R u57 Z2497 57),Z3610⟩⟩,⟨⟨⟨Z292,Z3950,Z292,Z292⟩,(R u94 Z1110 94),Z2024,Z2794⟩,⟨⟨Z497,Z4058,Z497,Z497⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2219,(R u121 Z3041 121)⟩,⟨⟨(R u7 Z713 7),Z4131,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1578,Z2389,(R Z3311 u124 124)⟩,⟨Z869,Z1759,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,Z883,Z1787,(R u116 Z2580 116)⟩,⟨⟨(R u7 Z311 7),Z3955,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1129,Z2048,Z2804⟩,⟨⟨Z512,Z4064,Z512,Z512⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2251,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z722 7),(R Z4136 u56 56),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1583,Z2404,Z3320⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3902,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z948 84),(R u116 Z1861 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨⟨(R u7 Z343 7),Z4012,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1174 71),Z2086,Z2857⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4082,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1392,(R u37 Z2285 37),Z3158⟩,⟨⟨(R u14 Z762 14),Z4156,(R u14 Z762 14),(R u14 Z762 14)⟩,Z1606,(R (R Z2457 u44 44) u176 176),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3919,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u116 (R u84 Z1016 84) 116),(R u37 Z1907 37),(R Z2722 u181 181)⟩,⟨⟨(R u1 Z405 1),(R Z4029 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1223,Z2144,(R u57 Z2928 57)⟩,⟨⟨Z594,Z4101,Z594,Z594⟩,(R u94 Z1481 94),(R u14 Z2336 14),Z3231⟩,⟨Z801,Z1659,Z2475,Z3505⟩⟩,⟨⟨⟨Z182,Z3937,Z182,Z182⟩,(R Z1075 u69 69),Z1958,(R Z2776 u56 56)⟩,⟨⟨Z456,(R Z4046 u56 56),Z456,Z456⟩,(R u121 Z1274 121),Z2183,(R u121 Z2944 121)⟩,⟨⟨(R u14 Z653 14),Z4118,(R u14 Z653 14),(R u14 Z653 14)⟩,Z1560,Z2367,Z3263⟩,⟨(R Z833 u145 145),Z1731,(R u121 Z2525 121),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z894 84),Z1813,Z2606⟩,⟨⟨(R u71 Z320 71),(R Z3999 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1139 7),Z2055,Z2824⟩,⟨⟨Z520,Z4068,Z520,Z520⟩,Z1374,Z2258,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z736 71),Z4141,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1588,Z2411,Z3324⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3906,(R u65 Z62 65),(R u65 Z62 65)⟩,Z969,(R u101 Z1889 101),(R u116 (R u84 Z2689 84) 116)⟩,⟨⟨(R u71 Z367 71),(R Z4017 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1184,(R u121 Z2102 121),(R u116 Z2891 116)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4087,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u84 Z1428 84),(R u101 Z2307 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨(R u14 Z770 14),Z4161,(R u14 Z770 14),(R u14 Z770 14)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2462,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3923,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1027,(R u37 Z1911 37),(R u101 Z2740 101)⟩,⟨⟨(R u65 Z427 65),Z4034,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u84 Z1227 84),Z2155,(R u121 Z2932 121)⟩,⟨⟨Z598,Z4105,Z598,Z598⟩,(R u94 Z1535 94),(R u14 Z2342 14),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z805 u78 78),(R u37 (R u1 Z1678 1) 37),Z2484,Z3525⟩⟩,⟨⟨⟨Z189,Z3943,Z189,Z189⟩,Z1083,(R u37 (R u7 Z1974 7) 37),Z2783⟩,⟨⟨Z460,Z4051,Z460,Z460⟩,(R u121 Z1280 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2980 121)⟩,⟨⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z4122,(R (R (R u14 Z673 14) u30 30) u142 142),(R (R (R u14 Z673 14) u30 30) u142 142)⟩,Z1565,(R Z2379 u78 78),Z3298⟩,⟨(R u65 Z849 65),Z1749,Z2541,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z915 u90 90),Z1819,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z330 71),Z4003,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1149 7),Z2060,Z2834⟩,⟨⟨Z526,Z4072,Z526,Z526⟩,Z1384,Z2267,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z745 71),Z4146,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1592,Z2418,Z3351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3910,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u116 (R u84 Z1003 84) 116),(R u101 Z1895 101),(R u37 Z2703 37)⟩,⟨⟨Z387,(R Z4021 u90 90),Z387,Z387⟩,(R u84 Z1209 84),Z2124,(R u116 Z2902 116)⟩,⟨⟨Z576,Z4091,Z576,Z576⟩,(R (R Z1468 u30 30) u157 157),(R u101 Z2316 101),(R u94 Z3199 94)⟩,⟨(R u14 Z774 14),(R u94 Z1634 94),Z2466,Z3443⟩⟩,⟨⟨⟨Z156,Z3927,Z156,Z156⟩,Z1050,(R u101 Z1933 101),Z2753⟩,⟨⟨Z443,Z4038,Z443,Z443⟩,(R u57 Z1242 57),Z2164,(R u121 Z2936 121)⟩,⟨⟨(R u14 Z609 14),Z4109,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u94 (R (R Z1552 u78 78) u90 90) 94),Z2346,Z3254⟩,⟨Z811,(R u101 (R u65 Z1704 65) 101),Z2488,Z3551⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3947,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1098 u30 30) u150 150),(R u101 (R u71 Z2000 71) 101),Z2791⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4055,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2214,(R u121 Z3038 121)⟩,⟨⟨Z705,Z4128,Z705,Z705⟩,Z1571,Z2385,Z3305⟩,⟨(R u65 Z856 65),Z1756,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3689⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,(R Z938 u20 20),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2646⟩,⟨⟨(R u7 Z339 7),Z4008,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1167 71),(R u57 Z2070 57),Z2843⟩,⟨⟨Z540,Z4077,Z540,Z540⟩,Z1388,Z2276,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z751 71),Z4151,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1598,Z2432,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u116 (R u84 Z1009 84) 116),(R u101 Z1901 101),(R u37 Z2712 37)⟩,⟨⟨(R u1 Z396 1),(R Z4025 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1217,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨⟨Z585,(R Z4095 u56 56),Z585,Z585⟩,(R (R Z1472 u30 30) u157 157),Z2330,Z3205⟩,⟨Z783,(R u94 Z1644 94),Z2470,Z3488⟩⟩,⟨⟨⟨Z178,(R Z3931 u56 56),Z178,Z178⟩,Z1062,(R u101 Z1938 101),Z2770⟩,⟨⟨(R u14 Z451 14),Z4042,(R u14 Z451 14),(R u14 Z451 14)⟩,(R u57 Z1250 57),Z2168,(R u121 Z2940 121)⟩,⟨⟨Z641,Z4114,Z641,Z641⟩,Z1556,Z2356,Z3259⟩,⟨(R u1 Z821 1),Z1726,(R u57 Z2499 57),Z3613⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z3951,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u94 Z1111 94),Z2026,Z2795⟩,⟨⟨Z499,Z4059,Z499,Z499⟩,Z1341,Z2220,(R Z3050 u124 124)⟩,⟨⟨(R u7 Z714 7),Z4132,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1579,Z2392,(R Z3315 u124 124)⟩,⟨Z871,Z1761,(R u116 Z2568 116),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3810,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z884,Z1788,(R u116 Z2583 116)⟩,⟨⟨(R u7 Z312 7),(R Z3956 u56 56),(R u7 Z312 7),(R u7 Z312 7)⟩,(R u7 Z1132 7),Z2051,Z2806⟩,⟨⟨Z514,Z4065,Z514,Z514⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2253,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z723 7),Z4138,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1584,Z2406,Z3321⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3903 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z952 84),Z1866,(R u116 (R u84 Z2683 84) 116)⟩,⟨⟨(R u7 Z344 7),(R Z4013 u56 56),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1175 71),(R u121 Z2093 121),Z2858⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4083,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1393,(R u37 Z2291 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z764,Z4157,Z764,Z764⟩,Z1614,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3920,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1017 84),(R u37 Z1908 37),(R u101 Z2729 101)⟩,⟨⟨(R u65 Z415 65),(R (R Z4030 u56 56) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1224,Z2148,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z595,Z4102,Z595,Z595⟩,Z1499,(R u14 Z2339 14),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z802,(R u37 (R u1 Z1666 1) 37),Z2479,Z3506⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3938,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1076,(R u37 (R u7 Z1962 7) 37),(R Z2777 u56 56)⟩,⟨⟨(R u14 Z457 14),Z4048,(R u14 Z457 14),(R u14 Z457 14)⟩,(R u121 Z1276 121),Z2185,(R u121 Z2945 121)⟩,⟨⟨(R u14 Z656 14),Z4119,(R u14 Z656 14),(R u14 Z656 14)⟩,Z1562,Z2369,Z3292⟩,⟨(R u65 Z843 65),Z1732,(R u121 Z2529 121),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z902 84),Z1814,Z2607⟩,⟨⟨(R u71 Z321 71),Z4000,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1145 7),Z2056,(R Z2829 u56 56)⟩,⟨⟨Z522,Z4069,Z522,Z522⟩,Z1378,Z2260,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z739 71),Z4142,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1589,Z2412,Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3907,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z999 84),(R u101 Z1890 101),(R u116 (R u84 Z2692 84) 116)⟩,⟨⟨(R u71 Z368 71),(R Z4018 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1196,(R u121 Z2106 121),(R u116 Z2892 116)⟩,⟨⟨Z573,Z4088,Z573,Z573⟩,(R u84 Z1437 84),(R u101 Z2310 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u14 Z771 14),(R Z4163 u56 56),(R u14 Z771 14),(R u14 Z771 14)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2463,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3924,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1028,(R u37 Z1913 37),(R u101 Z2742 101)⟩,⟨⟨Z436,Z4035,Z436,Z436⟩,Z1228,Z2156,(R u121 Z2933 121)⟩,⟨⟨Z599,Z4106,Z599,Z599⟩,(R u94 Z1541 94),Z2343,(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z807 u78 78),(R u101 (R u65 Z1692 65) 101),Z2485,Z3545⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3944,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1088,(R u101 (R u71 Z1988 71) 101),Z2784⟩,⟨⟨Z470,Z4052,Z470,Z470⟩,(R Z1282 u90 90),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z2998 u90 90) u124 124)⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z4123,(R (R (R u14 Z675 14) u30 30) u142 142),(R (R (R u14 Z675 14) u30 30) u142 142)⟩,Z1566,(R Z2380 u78 78),Z3299⟩,⟨(R u65 Z851 65),Z1752,Z2548,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,Z917,Z1831,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4004,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1158 71),Z2061,Z2836⟩,⟨⟨Z529,Z4073,Z529,Z529⟩,Z1385,(R Z2270 u124 124),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z746 71),Z4147,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1594,Z2420,Z3352⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3911,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1004 84),(R u101 Z1896 101),(R u37 Z2706 37)⟩,⟨⟨(R u1 Z389 1),(R Z4022 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1212,Z2126,(R u116 Z2903 116)⟩,⟨⟨Z577,Z4092,Z577,Z577⟩,(R (R Z1469 u30 30) u157 157),(R u101 Z2317 101),(R u94 Z3200 94)⟩,⟨Z775,(R u94 Z1635 94),Z2467,Z3445⟩⟩,⟨⟨⟨Z159,Z3928,Z159,Z159⟩,Z1054,(R u101 Z1934 101),Z2758⟩,⟨⟨(R u14 Z446 14),Z4039,(R u14 Z446 14),(R u14 Z446 14)⟩,(R u57 Z1244 57),Z2165,(R u121 Z2937 121)⟩,⟨⟨(R Z625 u5 5),(R Z4110 u56 56),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1553,(R u14 Z2347 14),Z3255⟩,⟨(R u1 Z814 1),Z1712,(R u57 Z2490 57),Z3608⟩⟩,⟨⟨⟨Z285,Z3948,Z285,Z285⟩,(R u94 Z1104 94),Z2011,Z2792⟩,⟨⟨Z493,Z4056,Z493,Z493⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2217,(R u121 Z3039 121)⟩,⟨⟨(R u7 Z707 7),Z4129,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1572,Z2386,Z3306⟩,⟨Z859,Z1757,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3895,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z940 u20 20),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u116 Z2674 116)⟩,⟨⟨(R u7 Z340 7),Z4009,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1169 71),(R u57 Z2074 57),Z2847⟩,⟨⟨Z541,Z4078,Z541,Z541⟩,Z1389,(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨⟨Z758,Z4152,Z758,Z758⟩,Z1600,Z2434,Z3372⟩⟩,⟨⟨⟨Z87,Z3915,Z87,Z87⟩,(R u116 (R u84 Z1011 84) 116),(R u101 (R Z1904 u69 69) 101),(R u37 Z2714 37)⟩,⟨⟨(R u1 Z398 1),(R Z4026 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1219 84),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨⟨Z587,(R Z4096 u56 56),Z587,Z587⟩,(R u94 Z1475 94),Z2332,Z3211⟩,⟨Z790,(R u94 Z1646 94),Z2471,Z3500⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z3932 u56 56),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1067,(R u101 Z1939 101),Z2771⟩,⟨⟨(R u14 Z452 14),Z4043,(R u14 Z452 14),(R u14 Z452 14)⟩,(R u57 Z1251 57),Z2169,(R u121 Z2941 121)⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4115,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,Z1557,Z2358,Z3260⟩,⟨(R u1 Z823 1),Z1727,(R u57 Z2503 57),Z3632⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z3952,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u94 Z1119 94),Z2029,Z2796⟩,⟨⟨Z500,Z4060,Z500,Z500⟩,Z1353,Z2221,Z3105⟩,⟨⟨(R u7 Z716 7),Z4133,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1580,Z2394,Z3317⟩,⟨Z873,Z1763,Z2573,Z3753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
