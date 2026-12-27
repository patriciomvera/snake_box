import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (lf 286725) (lf 88255274378863047984037892) (lf 778319) (lf 3162383)) (node (lf 95117487743109) (lf 15906218149) (lf 123709622493385) (lf 10200743943)) (node (lf 117108257235077) (lf 531458844581576742) (lf 59930162274341) (lf 100066832859176)) (node (lf 2214846487) (lf 12953460897) (lf 16040902830) (lf 2080835))) (node (node (lf 2483134469) (lf 56628540203047) (lf 1761491) (lf 3277089)) (node (lf 1433735) (lf 12819226795) (lf 1567320846287601692) (lf 13422362631)) (node (lf 118207768879251) (lf 549473243359428634) (lf 531485236082262086) (lf 109962706092076)) (node (lf 1318945) (lf 125908377215173) (lf 1007667) (lf 15034122324))) (node (node (lf 319495) (lf 1384489) (lf 990910679573217428) (lf 3227973)) (node (lf 14027071633) (lf 4362477609) (lf 15101321375) (lf 85772107743256)) (node (lf 396334361072549908) (lf 138550948757660) (lf 128108541542600) (lf 125356540198966)) (node (lf 123705863938201) (lf 1646665) (lf 8389615675) (lf 17047519332))) (node (node (lf 84122371432581) (lf 1044931881915957384) (lf 48934106603593) (lf 3342685)) (node (lf 1946329107) (lf 417811) (lf 1013431976714698912) (lf 92369446043676)) (node (lf 102814874558611) (lf 140200686117039) (lf 7315693613) (lf 109964048269376)) (node (lf 11476983971) (lf 7969930299079227113608) (lf 3162371) (lf 11476983971)))) (node (node (node (lf 9518817198302440767492) (lf 95119098552453) (lf 5436416017) (lf 3326223)) (node (lf 94568470126724) (lf 3288719399) (lf 1008925627905540248) (lf 11274616839)) (node (lf 1237015) (lf 105015642841255) (lf 59380406452260) (lf 109962437656616)) (node (lf 4228112411) (lf 680003) (lf 7315529777) (lf 15034024008))) (node (node (lf 10000343173) (lf 96218610196643) (lf 51132995624981) (lf 3309861)) (node (lf 2214731785) (lf 16040583343) (lf 16980353237) (lf 14227767303)) (node (lf 100615985488019) (lf 12953542829) (lf 131407277777063) (lf 15033794604)) (node (lf 35736342732825) (lf 116561655931012) (lf 549504032302579762) (lf 17047388244))) (node (node (lf 1368199) (lf 26391030841352) (lf 1761367) (lf 3342663)) (node (lf 1543675923) (lf 106114751783085) (lf 17114587351) (lf 102264782405656)) (node (lf 88520954929289) (lf 35738356244511) (lf 7315742763) (lf 105565599039546)) (node (lf 123705863905425) (lf 396360752573235268) (lf 68727664902236) (lf 123705863905425))) (node (node (lf 110511187370117) (lf 10994736881380318601250) (lf 48934106505241) (lf 3318163)) (node (lf 1677893637) (lf 12282388643) (lf 6913040483) (lf 105563585773596)) (node (lf 12550627475) (lf 140200551866551) (lf 68726792429645) (lf 15033958464)) (node (lf 55528088969251) (lf 647245) (lf 3252619) (lf 55528088969251)))) (node (node (node (lf 1204359) (lf 1026915284316102818) (lf 14027391120) (lf 3227927)) (node (lf 385055) (lf 4228243499) (lf 1826971) (lf 12214255623)) (node (lf 47830836387863) (lf 104465887019158) (lf 1062977070778040516) (lf 15033761832)) (node (lf 10805829783) (lf 55530505183301) (lf 60480387940400) (lf 17047289928))) (node (node (lf 13221601413) (lf 127005338443943) (lf 414379549934632980) (lf 3326247)) (node (lf 5436088337) (lf 35737416622121) (lf 123709890928797) (lf 1835015)) (node (lf 7895918115861830975622) (lf 16980074669) (lf 1071984270166999238) (lf 102266795671606)) (node (lf 10625612834976808796176) (lf 56630687899719) (lf 15168323762) (lf 138552827412566))) (node (node (lf 40133852209157) (lf 97318121824393) (lf 4353854988144777674774) (lf 3260747)) (node (lf 10134659219) (lf 106114751766673) (lf 123710025212113) (lf 10201194520)) (node (lf 972865490711134356) (lf 34638576148511) (lf 7315742821) (lf 116560715481146)) (node (lf 1335331) (lf 396360752573218824) (lf 16980484317) (lf 1335331))) (node (node (lf 110512261177481) (lf 95669055742114) (lf 5973385241) (lf 3178861)) (node (lf 5704491029) (lf 409636) (lf 6913024035) (lf 116558702215196)) (node (lf 51129505521691) (lf 140200551833759) (lf 139104127590573) (lf 17047224384)) (node (lf 24741763391493) (lf 6241787981) (lf 3326211) (lf 24741763391493)))) (node (node (node (lf 1089541) (lf 30239724216359) (lf 5839151123) (lf 3326235)) (node (lf 1187975) (lf 11879702699) (lf 68725718556749) (lf 12885426183)) (node (lf 84023517438318590189256710) (lf 1531963) (lf 1062975421309026468) (lf 100067101294636)) (node (lf 12819095707) (lf 55531042021381) (lf 974947) (lf 15301640271))) (node (node (lf 7231862348606289805445) (lf 127005875364007) (lf 121510330785989) (lf 3277119)) (node (lf 11879456909) (lf 35737416605713) (lf 1826911) (lf 16912449543)) (node (lf 13745439023113) (lf 16980123805) (lf 128108608659657) (lf 12214460470)) (node (lf 123705863954585) (lf 127008023060679) (lf 7986798679) (lf 16913268860))) (node (node (lf 40134926082057) (lf 792726454291169416) (lf 972895731106496662) (lf 3244369)) (node (lf 12013756563) (lf 1466419) (lf 123709890961617) (lf 125354526933016)) (node (lf 1269787) (lf 140200686117051) (lf 59930565189677) (lf 126456320278586)) (node (lf 6644080675) (lf 119311039013061) (lf 17114710206) (lf 6644080675))) (node (node (lf 7379454313395251101828) (lf 486415151055323172) (lf 119311441764505) (lf 3309935)) (node (lf 117108257235091) (lf 294932) (lf 15504007331) (lf 126454307012636)) (node (lf 10805813397) (lf 35738356162593) (lf 7449960551) (lf 14362001475)) (node (lf 55528088969221) (lf 7315628109) (lf 3227913) (lf 55528088969221))))) (node (node (node (node (lf 548869) (lf 95119098552483) (lf 909391) (lf 3211535)) (node (lf 95118293082253) (lf 8707655931444491223180) (lf 123709622493337) (lf 10201653272)) (node (lf 117108525670533) (lf 531458844581576726) (lf 59380406698052) (lf 102265856147496)) (node (lf 4228128799) (lf 106115624206496) (lf 17047609518) (lf 13422420040))) (node (node (lf 2483200005) (lf 88858040197222780681601030) (lf 14430134419) (lf 3178789)) (node (lf 95668115996806) (lf 16040452267) (lf 15101305045) (lf 13422878792)) (node (lf 100615985504407) (lf 549471593488007194) (lf 531485236082262054) (lf 11543371820)) (node (lf 18144022470681) (lf 117111478853765) (lf 811091) (lf 125358553464916))) (node (node (lf 581639) (lf 26940786663461) (lf 972894631594852500) (lf 3342661)) (node (lf 14027202705) (lf 3288670225) (lf 140202833862871) (lf 92369177608216)) (node (lf 396330512580509704) (lf 1564735) (lf 128108541313192) (lf 126456051843126)) (node (lf 123705863938193) (lf 44535120453641) (lf 8255266875) (lf 138553901154406))) (node (node (lf 92918464454789) (lf 1044931881915941000) (lf 5973401685) (lf 3211615)) (node (lf 5704425491) (lf 3959873587) (lf 1013431976446263456) (lf 94568469331996)) (node (lf 10537361555) (lf 140200686117023) (lf 8389501005) (lf 12885549120)) (node (lf 8338730055520019054755) (lf 8560226109437932765320) (lf 3187075) (lf 8338730055520019054755)))) (node (node (node (lf 1106053) (lf 125905692598437) (lf 12396576851988690042896) (lf 3178773)) (node (lf 253969) (lf 4228259887) (lf 1810643) (lf 11275395112)) (node (lf 30238247673875) (lf 105015642742935) (lf 128108474425541) (lf 11274936360)) (node (lf 4228112407) (lf 811075) (lf 7382859856) (lf 125357748158536))) (node (node (lf 11074084997) (lf 100616656707747) (lf 51133264076821) (lf 3211559)) (node (lf 3288473609) (lf 1450033) (lf 14832803997) (lf 14228185172)) (node (lf 118209782145171) (lf 12953542813) (lf 128108608413863) (lf 125355869110316)) (node (lf 35736342732817) (lf 125357748953220) (lf 1859795) (lf 15034138710))) (node (node (lf 1630343) (lf 26391030824968) (lf 4353854988144777773126) (lf 3162443)) (node (lf 3422724115) (lf 106114751783081) (lf 17114587295) (lf 105563317338136)) (node (lf 119307280507017) (lf 35738356211759) (lf 7181459499) (lf 12482797626)) (node (lf 123708011454617) (lf 360328107062231048) (lf 8389607532) (lf 123708011454617))) (node (node (lf 110512261111941) (lf 96218878664867) (lf 5973401625) (lf 3342687)) (node (lf 46730922074117) (lf 12282388627) (lf 7181475939) (lf 10469531676)) (node (lf 837756402579759250) (lf 140200551866543) (lf 68726792429613) (lf 125357211287616)) (node (lf 3020202019) (lf 630851) (lf 3260675) (lf 3020202019)))) (node (node (node (lf 1335431) (lf 1026915284316102788) (lf 1728595) (lf 3195163)) (node (lf 647199) (lf 4228243495) (lf 1728667) (lf 12214919222)) (node (lf 47832447000599) (lf 100617260679318) (lf 1062977070778040484) (lf 125355600674856)) (node (lf 12819112095) (lf 55531042054213) (lf 7382630448) (lf 14227767375))) (node (node (lf 11074183301) (lf 127005875314855) (lf 396363501956268052) (lf 3195179)) (node (lf 5436219409) (lf 4362477615) (lf 139103322218653) (lf 1835143)) (node (lf 7896026205551422750854) (lf 16980074653) (lf 1071984270166999206) (lf 105565330604086)) (node (lf 88521357631641) (lf 98530627489893313900199942) (lf 974951) (lf 17047404630))) (node (node (lf 40134925950981) (lf 128104984289447) (lf 4353854987594686316566) (lf 3293515)) (node (lf 10403094675) (lf 106114751733905) (lf 123710025212065) (lf 116558433779736)) (node (lf 972861642219094152) (lf 11732417495893935505438) (lf 8389501035) (lf 117660227125306)) (node (lf 2617548835) (lf 114912455614661) (lf 16980476124) (lf 2617548835))) (node (node (lf 110512261243017) (lf 102266259734699) (lf 5973286937) (lf 3211631)) (node (lf 5704425477) (lf 409620) (lf 106993846205060452603936802) (lf 117658213859356)) (node (lf 51129237069845) (lf 7084410014100092207262) (lf 15906668716) (lf 13422362691)) (node (lf 55528357437477) (lf 7315529805) (lf 3350935) (lf 55528357437477)))) (node (node (node (lf 1409359877) (lf 56628003282983) (lf 14430150867) (lf 3178785)) (node (lf 1302673) (lf 12819243183) (lf 68725718556701) (lf 12886007872)) (node (lf 84023517546408279781031942) (lf 279255615845777434) (lf 1062977070777794724) (lf 102266124582956)) (node (lf 12819095703) (lf 97926090784102505085681668) (lf 974899) (lf 16912449615))) (node (node (lf 1105927) (lf 6715398561535624495238) (lf 121510599237829) (lf 3326271)) (node (lf 11879456905) (lf 4362477613) (lf 192420910841886) (lf 16912539772)) (node (lf 18143619751945) (lf 16979959965) (lf 128108608659625) (lf 116560447045686)) (node (lf 123708011454623) (lf 117661167575174) (lf 7986798647) (lf 2080992))) (node (node (lf 79790579942186610048679940) (lf 1044931881915957412) (lf 999917878962077846) (lf 3342673)) (node (lf 7748434236364146507923) (lf 450611) (lf 1013431976714764496) (lf 126454038577176)) (node (lf 1270031589472165906) (lf 106115691372719) (lf 68726792478765) (lf 138550948364346)) (node (lf 11208532131) (lf 128107132035269) (lf 17114579134) (lf 11208532131))) (node (node (lf 1155085) (lf 486415151055323148) (lf 123709622509769) (lf 3252619)) (node (lf 117108525670547) (lf 1499191) (lf 1876069) (lf 138548935098396)) (node (lf 14832345237) (lf 4362584112) (lf 7449927727) (lf 1835075)) (node (lf 3020201989) (lf 6241755149) (lf 3293449) (lf 3020201989))))) (node (node (node (node (lf 286739) (lf 125905424130211) (lf 1712209) (lf 3244303)) (node (lf 95118293049477) (lf 1433647) (lf 119311307448473) (lf 10469212167)) (node (lf 702645114753925252) (lf 531454995955236886) (lf 59380406698020) (lf 105564391079976)) (node (lf 6375612447) (lf 565315) (lf 7449976913) (lf 116561655005256))) (node (node (lf 4630683653) (lf 88859811084653856798556166) (lf 1728659) (lf 3195173)) (node (lf 1187857) (lf 12819226791) (lf 16980386013) (lf 647175)) (node (lf 118208171548823) (lf 12819325107) (lf 531481387455791142) (lf 116559775957036)) (node (lf 35736342749213) (lf 125907571875973) (lf 811059) (lf 126458065109076))) (node (node (lf 1122439) (lf 26391030841380) (lf 990909030104334484) (lf 3211591)) (node (lf 7674638256168252833928) (lf 4362477585) (lf 123710025162911) (lf 94568200896536)) (node (lf 396334361072549896) (lf 35738356244535) (lf 7449976939) (lf 138550679928886)) (node (lf 123708011454621) (lf 44535120437257) (lf 2072701) (lf 17047535718))) (node (node (lf 110510650499205) (lf 1400875) (lf 48934106603545) (lf 3244383)) (node (lf 1946361877) (lf 3691405331) (lf 1013430876934635680) (lf 100066027552796)) (node (lf 12550643867) (lf 105015911309487) (lf 8389500973) (lf 116561118134336)) (node (lf 1351717) (lf 8560262138234951729288) (lf 3195139) (lf 1351717)))) (node (node (node (lf 1204357) (lf 125905424130181) (lf 123709085524113) (lf 3227925)) (node (lf 385041) (lf 7449485359) (lf 1810587) (lf 11543085063)) (node (lf 47830433718291) (lf 855784546461073558) (lf 130307497681093) (lf 116559507521576)) (node (lf 6375596055) (lf 1613893) (lf 7382859824) (lf 126457259802696))) (node (node (lf 13221568645) (lf 127004935774371) (lf 51132995510293) (lf 3227943)) (node (lf 5435957257) (lf 35737416622125) (lf 16980353181) (lf 14362001415)) (node (lf 118209782210711) (lf 16980123835) (lf 127008828350631) (lf 138550008840236)) (node (lf 35736342700049) (lf 125358554259588) (lf 1859763) (lf 125358687682646))) (node (node (lf 1122313) (lf 97318121824421) (lf 4353854988144777773078) (lf 3195211)) (node (lf 5570207763) (lf 106114751766697) (lf 140202699579551) (lf 10201096216)) (node (lf 720660063086346376) (lf 35738356211743) (lf 4501501009324950700074) (lf 109963645616186)) (node (lf 123708011454609) (lf 396356904081195016) (lf 8389607516) (lf 123708011454609))) (node (node (lf 92919001391241) (lf 102815948431523) (lf 5973385289) (lf 3309923)) (node (lf 5704458261) (lf 12550824099) (lf 6778806307) (lf 109961632350236)) (node (lf 1286173) (lf 140200551866527) (lf 68726792233005) (lf 126456722931776)) (node (lf 6778298403) (lf 876623) (lf 3285391) (lf 6778298403)))) (node (node (node (lf 1335443) (lf 1368103) (lf 5839167571) (lf 3244315)) (node (lf 647215) (lf 7449468967) (lf 122060556353690) (lf 12482723847)) (node (lf 47832447049751) (lf 104465886920854) (lf 8707908163813707907236) (lf 138549740404776)) (node (lf 14966595743) (lf 55530236715013) (lf 7248412720) (lf 14362001487))) (node (node (lf 13221666949) (lf 100617059360931) (lf 414379549934518292) (lf 3211583)) (node (lf 9731940489) (lf 35737416605737) (lf 139103053717661) (lf 15301640199)) (node (lf 1253401) (lf 12953428125) (lf 1044962122311188646) (lf 12214362166)) (node (lf 123705863954589) (lf 98531217785703672605851654) (lf 974935) (lf 15302656100))) (node (node (lf 22541666230281) (lf 97318121808009) (lf 999917878962176198) (lf 3342667)) (node (lf 10403111059) (lf 797232803100295312) (lf 123710025179345) (lf 117657945423896)) (node (lf 972865490711134344) (lf 11732412989545260630046) (lf 7315742765) (lf 15033909306)) (node (lf 2885984291) (lf 119310502125765) (lf 140203773386943) (lf 2885984291))) (node (node (lf 6198790635083801870468) (lf 1417261) (lf 123709622509781) (lf 3244399)) (node (lf 83418980732527781374738436) (lf 3355738132) (lf 15504023779) (lf 15033663516)) (node (lf 18143888187405) (lf 9371810785588751483038) (lf 16913375404) (lf 647235)) (node (lf 2751766533) (lf 6241755205) (lf 3178761) (lf 2751766533)))) (node (node (node (lf 2483101701) (lf 56628540153895) (lf 1745107) (lf 3211553)) (node (lf 1433745) (lf 16040468655) (lf 68725718491165) (lf 548871)) (node (lf 87421443301523) (lf 549473243359494186) (lf 1892455) (lf 105564659515436)) (node (lf 14966579351) (lf 97926681079912863791333380) (lf 1007715) (lf 2080847))) (node (node (lf 73735) (lf 8486285992611741450374) (lf 121510330671253) (lf 3350935)) (node (lf 14026940553) (lf 3288702993) (lf 15101321431) (lf 2080775)) (node (lf 48930482233353) (lf 105565599924380) (lf 128108608430249) (lf 117659958689846)) (node (lf 88521223381137) (lf 126457260597382) (lf 7986667575) (lf 126459138850916))) (node (node (lf 79791760533807327459983364) (lf 8560081976655523119240) (lf 999917328870719638) (lf 3244381)) (node (lf 1220629) (lf 483379) (lf 8302034753247350751392) (lf 138548666662936)) (node (lf 1270046982769172498) (lf 106115691372703) (lf 8389501029) (lf 17047175226)) (node (lf 11476967587) (lf 128107668906181) (lf 140203706269886) (lf 11476967587))) (node (node (lf 9887797112474236461060) (lf 486415151055273996) (lf 123709622509721) (lf 3187075)) (node (lf 86321931657349) (lf 34638307581975) (lf 59930162520133) (lf 17046929436)) (node (lf 8117288054694580748428) (lf 4362584096) (lf 13503516619794991923246) (lf 15301640259)) (node (lf 6778363941) (lf 663631) (lf 3326217) (lf 6778363941))))) (node (node (node (node (lf 548899) (lf 125905692565667) (lf 5436448841) (lf 3260687)) (node (lf 94568470151309) (lf 3288719403) (lf 123709622395033) (lf 10470088732)) (node (lf 954848892909928580) (lf 531458844581478422) (lf 55531914428452) (lf 11274838056)) (node (lf 2080595991) (lf 581699) (lf 7449976881) (lf 117661166649416))) (node (node (lf 4630814725) (lf 88859811120685952352403462) (lf 1744981) (lf 3227941)) (node (lf 3288473613) (lf 16040452263) (lf 15101304989) (lf 1105999)) (node (lf 118209782161559) (lf 855786745484361882) (lf 531485236082032678) (lf 117659287601196)) (node (lf 35736342749209) (lf 125908377182341) (lf 679987) (lf 138552693194836))) (node (node (lf 1237127) (lf 22542538801160) (lf 990910679573102740) (lf 3227975)) (node (lf 1204243) (lf 97318524526761) (lf 140202833862815) (lf 100065759117336)) (node (lf 396334361072533512) (lf 35738356244527) (lf 7315742819) (lf 17047142454)) (node (lf 106113677861009) (lf 48933703852041) (lf 68727732019293) (lf 17047715964))) (node (node (lf 92919001325701) (lf 58827831877675) (lf 5973401673) (lf 3277151)) (node (lf 46731190542357) (lf 12550856883) (lf 1859683) (lf 102265050841116)) (node (lf 102815008776339) (lf 105015911309471) (lf 7315497005) (lf 117660629778496)) (node (lf 2751766563) (lf 8560262142083443769480) (lf 3227907) (lf 2751766563)))) (node (node (node (lf 1335429) (lf 125905692565637) (lf 15034097864) (lf 3211543)) (node (lf 647185) (lf 3154468903) (lf 1827027) (lf 11543830572)) (node (lf 30238650343447) (lf 104465887019174) (lf 130307766132933) (lf 117659019165736)) (node (lf 6375858207) (lf 46734412161093) (lf 60480387940400) (lf 138551887888456))) (node (node (lf 11074117765) (lf 100617059377319) (lf 414379549934633028) (lf 3309863)) (node (lf 3288604689) (lf 3288719405) (lf 139103322218709) (lf 14362402902)) (node (lf 6715326495144419672198) (lf 12550774941) (lf 131407143297191) (lf 17047060524)) (node (lf 10625473221738958618640) (lf 1630279) (lf 1728691) (lf 126458199326806))) (node (node (lf 22541666164741) (lf 92919941079177) (lf 4353827965996922093590) (lf 3244363)) (node (lf 1812127763) (lf 97318390276241) (lf 123710025212121) (lf 109961363914776)) (node (lf 7969714099905612644488) (lf 34638576148527) (lf 1941613) (lf 12482895930)) (node (lf 7084274890716363292816) (lf 396360752573235208) (lf 8389492828) (lf 7084274890716363292816))) (node (node (lf 110511187435657) (lf 102816082649251) (lf 48933972287513) (lf 3342691)) (node (lf 1946329093) (lf 12550824083) (lf 7181492323) (lf 10469629980)) (node (lf 18143888236565) (lf 140200551833775) (lf 110016824868412175078228012) (lf 138551351017536)) (node (lf 3020234789) (lf 1486246156383649858) (lf 3293443) (lf 3020234789)))) (node (node (node (lf 89070240841860) (lf 30239321546787) (lf 5704933395) (lf 3277083)) (node (lf 9961593105864873607174) (lf 7449600047) (lf 1810525) (lf 12483354682)) (node (lf 84022336846697872777953286) (lf 855784546461073558) (lf 1044961022799544484) (lf 17047027752)) (node (lf 10671579287) (lf 55531042086981) (lf 1007735) (lf 1835087))) (node (node (lf 13221798021) (lf 127005875298467) (lf 119311307530437) (lf 3244351)) (node (lf 10805715085) (lf 3288703017) (lf 1135030266232471708) (lf 15301927012)) (node (lf 18143619768341) (lf 16980123821) (lf 1071983720075411622) (lf 109963377180726)) (node (lf 106113677910169) (lf 98531217821735768159698950) (lf 974903) (lf 15436873830))) (node (node (lf 40134926016521) (lf 128104447385737) (lf 999917878962176150) (lf 3211601)) (node (lf 12013723795) (lf 864788446912544912) (lf 123710025179297) (lf 15033630744)) (node (lf 972865490711117960) (lf 106115691405495) (lf 68726792478821) (lf 125356808634426)) (node (lf 3422855203) (lf 110514274869385) (lf 17114710238) (lf 3422855203))) (node (node (lf 7379382255801213173892) (lf 216197523944275980) (lf 119311441764553) (lf 3285391)) (node (lf 86321931657363) (lf 3355738132) (lf 15369789603) (lf 125354795368476)) (node (lf 144131132739452940) (lf 1581121) (lf 1957999) (lf 14227767363)) (node (lf 6778331173) (lf 7315497029) (lf 3211529) (lf 6778331173)))) (node (node (node (lf 4630585349) (lf 56628540137507) (lf 14295916691) (lf 3244321)) (node (lf 1302663) (lf 11745452199) (lf 1567303803253391388) (lf 1105987)) (node (lf 100615582834835) (lf 549473243359494170) (lf 61029808136231) (lf 11543273516)) (node (lf 14966841503) (lf 97926681115943859833552900) (lf 1007699) (lf 117661971955796))) (node (node (lf 188423) (lf 8486322024707295297670) (lf 990910679573217476) (lf 3178821)) (node (lf 11879587985) (lf 35737416572945) (lf 17114603743) (lf 2080903)) (node (lf 144128933447761928) (lf 138551351525532) (lf 128108474212521) (lf 15033876534)) (node (lf 106113677893785) (lf 126458200121478) (lf 8389615723) (lf 138553766936676))) (node (node (lf 79791760605864921497911300) (lf 1044928033423917192) (lf 1777753) (lf 3277149)) (node (lf 1677893651) (lf 417827) (lf 1013431976714764448) (lf 17046896664)) (node (lf 87421711769747) (lf 140200686117047) (lf 7315693645) (lf 12885450816)) (node (lf 12013838499) (lf 8560262142083443769540) (lf 140203706269886) (lf 12013838499))) (node (node (lf 86321394720901) (lf 130304007577741) (lf 119311441666201) (lf 3219847)) (node (lf 117108525703317) (lf 279253416822489110) (lf 59930162520101) (lf 94569274638376)) (node (lf 2214846491) (lf 4362469408) (lf 140203773452463) (lf 16912449603)) (node (lf 6778298373) (lf 647239) (lf 3178765) (lf 6778298373))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10fa3e4c2bb06f5 0xe843c447cb8742 0x1eac3d08467087e 0x119c3c447cd88be) (w 0x15ec29147cf8f56 0x6d405147d18442 0x17042e547d38386 0x1f5e25785d28fab)) (q (w 0xfbc2f3867b0c9d 0x2741b947d98012 0xb6c17947db8136 0x1f7e210845c8fbb) (w 0x242f4c5e90bcd 0x179433f86028fc3 0x16c23f1c009012e 0xb7417947e5884a))) (q (q (w 0x1fa60fb82f08fcf 0x28a3f5c38d0865 0xbc23f6c1bb039a 0x7bc17847ef83fa) (w 0x6dc0e380a28fe3 0x25c2f986088fe7 0x1fd60e480a28c13 0x13dc3fbc3a90a2d)) (q (w 0x3e420f84408ff3 0x1ff62a785ca8ff7 0x1e1a3ffc41b08a9 0x10742d8480188d6) (w 0x201620d84569007 0xdfa403c2eb002d 0x35409748098352 0x14ec299480b832e)))) (q (q (q (w 0x106c22c480d89ea 0x20462578440901f 0x145a409c4b10881 0x193221bc5ab086e) (w 0x25c1f786030cfe 0x205e27b85b0902b 0x20663b581cb0f69 0x36a40dc697002d)) (q (w 0x3e400b481d883e 0x208635580a2903f 0x54a319c67f0c65 0x184a411c48501f2) (w 0xee429a46138cfe 0x209e24d85ce904b 0x20a623184150865 0x16ac27b881f0885))) (q (q (w 0x20ae0e5814e903f 0x28a416c41d0881 0x8bc130482f8596 0xba418948318596) (w 0x64c05148338456 0xc5214dc29b106b 0x20e6117883786b6 0xbd241dc35f0bb1)) (q (w 0xe8428b483d85b6 0x210629785de907f 0xc9a421c5c10b99 0xd143aa48458686) (w 0x21261dc8458908f 0x144a425c23304bd 0x13d4288484d8ae2 0x2146102825e909f))))) (q (q (q (q (w 0x214e17782ed002d 0x28a42ac4bf09bd 0xd5c1884857845e 0x9840ed826290b3) (w 0xd841b180a290b7 0x217e0e0876890bb 0x1102430c5b50f55 0xd9418648638b56)) (q (w 0xda41884865845e 0xfbc2f9865490cf 0xd9e1b383108be7 0x1102434c1c1029d) (w 0x3fc435c4b50836 0x21be26184de90db 0x176a403c2e9100d 0xdb405148718986))) (q (q (w 0xb7417b436d86d6 0x64c2ed87ba90e7 0x217a0cac1b9032a 0x131c2ed485f837e) (w 0xb8c1a2831e90eb 0x193632683ee90ef 0x144243cc19f0929 0x1334051487b8742)) (q (w 0x21fe2d085cc90fb 0x220617985a70865 0x6f40d9c1b30145 0xf3405683c89107) (w 0x221e20a844c910b 0xeea444c19902d5 0x1792445c3bf0a7a 0x13a4282488d8cfe)))) (q (q (q (w 0x224616e82f0911f 0xfba449c1271091 0x176a2f1c5e30c96 0x404221464b86be) (w 0x225e0d0837c912b 0x115244cc1230145 0x227625e889b8842 0x227e262812508ad)) (q (w 0x228610683a70a2d 0x145a451c41b0b61 0x229627a83a10a72 0x229e254841d0889) (w 0x3d42f0867d0c15 0x83412f460b8012 0x22ae2ae85ca9153 0xd5430386770c71))) (q (q (w 0xb4c1c148ad812e 0x3c10948af838e 0x3b417c42118422 0x14142ce85ca8427) (w 0xfc02083049163 0x22d629d825a9167 0xc0245bc5650fa9 0x14d245cc5bb043a)) (q (w 0x22ee27a83b90a72 0x1fd245ec1270625 0xb41d447f58372 0x2284106825f0a2e) (w 0x230616e87f0917f 0x174a461c3a50a2d 0x11cc0a148c5894a 0x17b432848c780b2)))))) (q (q (q (q (q (w 0x194632f85ed87de 0xc3a0f8c1f10495 0x52412c465f8456 0x232e07684329193) (w 0xc42466c53b0a25 0x16cc3e248cf824e 0x11bc02c814691a3 0x234e15d837e88df)) (q (w 0x235628385a30865 0x235e27485610a09 0x116246cc3930a11 0x13a428148db824e) (w 0x237e0d4837c91bb 0x1d1a327c64f07dd 0x4ac18948e18b6e 0xb8c1a288b891c7))) (q (q (w 0x239e20a843091cb 0x9ca474c233061d 0xe341e642998532 0x23b6274852091d7) (w 0x140a301c603012d 0xb2405148ef8aba 0xec429248f185a2 0x44c2de830291e7)) (q (w 0x23de0fb87c091eb 0x10c247cc2150491 0x23f617a88fb8b4e 0x20f246ec39311b9) (w 0x42c3f148ff83ee 0xb6c178410b821e 0x24062cf8430821f 0x1f62481c3b91139)))) (q (q (q (w 0xf92482c4ef09e2 0x3b40a3490780e6 0x242e2d784429213 0x20d2486c343062d) (w 0x20d61898311054a 0x243e2588481088d 0x1102488c4a90929 0xb6c1824913896a)) (q (w 0x245e0fb824a922b 0x51a48cc65507dd 0x106c244491b81ca 0x122625a8445088e) (w 0x3c447dc8fb05e5 0x247e2108458923b 0x17e2490c4f90b61 0x42422745f98cf6))) (q (q (w 0x176c1a183009247 0x190633d8640924b 0x249e33e85e10011 0x982494c87f05e5) (w 0x9b40f1492b80e2 0x24be34b80a2925b 0x22a2498c59b05e5 0x15fc29948a980d6)) (q (w 0x105422749338462 0x17342cf842e926b 0x24e603680c4926f 0x55249dc5650b9d) (w 0x131c0518047008a 0x3743ee493d89c6 0x250642e85da927f 0x250249dc4971275))))) (q (q (q (q (w 0x49c0aa4941881a 0xdbc1b880a29287 0x251e1858258928b 0x252622b85af0625) (w 0x11f426181270466 0x20be169882e9297 0xb9c193800f04e1 0x3441a0848d020e)) (q (w 0x2ec0ab815502f6 0x1344267829d127a 0x72c1c185db0bb2 0x7bc08744cf86be) (w 0x7f40f7871289a3 0x130c4a084e2927b 0xd741ad80a29283 0x2536019810686b7))) (q (q (w 0x253e0df81cb096d 0xc44187812310ad 0x82c27a851492a3 0x254e2a7851a8a2b) (w 0x1ba24aac12108ad 0x1f740788957894e 0x10ba4acc7330ed2 0x1fa24adc41508c6)) (q (w 0x11ec4a0495d85b6 0x257e25386e69283 0x25862da85b70e79 0x22e24b1c4630f55) (w 0x7dc39548b985b6 0x12de19a84b692cb 0x113a4b3c5c5084e 0x19dc30342fd85fa)))) (q (q (q (w 0x109c25b89588c0f 0x12de49d87290b8a 0x116a4b4c10902a1 0x19fc312496b8772) (w 0x125c421875c8c4b 0x25be07882f292db 0x25c648e88430dcd 0x1f9a4b9c9410ea5)) (q (w 0x1a5c4b9497581e2 0x25c4231896d1086 0x253c24b83350652 0x164a4b6c5c5084e) (w 0x250439749718aee 0x1b8c48e84630e4e 0x253c4b6868f094e 0x250624b84270b8a))) (q (q (w 0x157437b853f0a35 0x167c1c685c90a9e 0x23f4218843503ca 0x10d648e86c101da) (w 0x24a24a7c35910e1 0x11c4360896d81e2 0x154c2b185f292e7 0x105c00485c90be2)) (q (w 0x10c40fa81e70b3e 0x1bbc37080ed11fa 0x10d436086850dd6 0x125c2538973123a) (w 0x24ec4ac84b71282 0x180433e861a886b 0x17ce4b38768896f 0x25a47ec0dd029d))))))) (q (q (q (q (q (q (w 0x17cc39444b7896e 0x24744ab45f39276 0x10d424b876108da 0xca44af49418be6) (w 0x210c48e89410be6 0x253c3c84957892e 0x256623684630f0e 0x11b44ac88430e99)) (q (w 0x17cc21a849712ae 0x3b449444359282 0x17ce25385f29283 0x1b8c4abc0f10fb9) (w 0x10d438c85f312b3 0xd7c3dd44359276 0x257e07682f28be7 0x1b624b3c3350ed1))) (q (q (w 0x55a4b9c6c303ee 0x25143b8497780e6 0x259e253896692f3 0x25ee1af86bf06b5) (w 0xb9c02380490619 0x116a186c92f0146 0x25b4374497d824e 0x41a4bfc49712ce)) (q (w 0x25b43734981823e 0x4b418849839086 0x118c23886d4930b 0x25fc1948982930f) (w 0x1cba4b3c49712ce 0x17142138729099e 0x133c4a086c4899f 0x10d44b3871d092e)))) (q (q (q (w 0x17a430a44359276 0x3cc267c15b0012 0xbc40ea80cf030e 0xc0c18e831f0fce) (w 0x10ba0c3c5c105b6 0x18f433745e9871a 0x154c00484f30be2 0x172c17881d9120a)) (q (w 0x3cc07184290b52 0x210c17988ab0932 0x24ee2e082db0b6e 0x24ea4a0c42b0fcd) (w 0x24ee34c875f0ec6 0x259e08482150609 0x24ee197893b0e91 0xd442a5815b0645))) (q (q (w 0x170424c818707de 0x18542f8863d0caa 0x76400485e70cf6 0x38c07982db05e2) (w 0x210c21485a90fce 0x170416d85b705e6 0x152e49d8732830f 0x1ccc2a589570dd1)) (q (w 0x179e2d282f48a97 0x126c4b646558a0a 0x25b619786e91277 0x3740be8159063d) (w 0x1d2404182dd05e6 0x1a6c21a89790686 0x25b43a485c10a96 0x7642a387d88107))))) (q (q (q (q (w 0xb742d485cb05e2 0x210418b49798b82 0x115c22d85af1083 0x1db4093847d0986) (w 0x16d42d987710ece 0x38c214897892ff 0x126416e82f301e6 0x210c3b1875f0d32)) (q (w 0x1da42a5808312fe 0x210a041c96d0e92 0x20c2a5c6e90936 0x188a041c96d0e92) (w 0x2410085e10cfa 0x20c42f854a8bc3 0x1d22041c96d0e92 0x217e197854b8fce))) (q (q (w 0x3b44b6c49b1251 0x25e442f86e892f3 0x20e04186cb01da 0x78a42fc5a50a09) (w 0x9440a6497f89ee 0xa6e05f829a9307 0x177a4c4c3350105 0x18c12c498b8972)) (q (w 0x17962f28008931b 0x1f824c7c1130609 0x264617082df03ea 0x2236004888d0c1d) (w 0x241a303c607012d 0x44c22649078772 0xee42984993882a 0x265e1948082932b)))) (q (q (q (w 0x1b9437e835f0705 0x1bac37786e7030e 0x210a0c3c93b0d0a 0x24042e646ef9282) (w 0x250627485229203 0x61a4ccc40d0145 0x20e0418989132e 0x9c20c3c0471015)) (q (w 0x12411f480b8546 0x8ee024823a847f 0x4ba11ec0490479 0x11c099412f808e) (w 0x4c602381308267 0x1d203bc04500ed 0x11403c4075808a 0x26261b485de80f3))) (q (q (w 0x46a08cc03f0231 0xff4205411b807e 0xece02183b28817 0xeda1dac0430769) (w 0xf402d43b78086 0x17601e805c80b7 0xe6a02fc03d00bd 0xe141cf439b870a)) (q (w 0x12ee20084ba873f 0xe722bec4030af9 0xe2c279439d870a 0x896020822489e7) (w 0x88a08bc03f022d 0x10411342238082 0x21961738864844f 0x1452488c41d1221)))))) (q (q (q (q (q (w 0x16ec3e845158a76 0x1f4623889088b77 0x264a43ac37110e9 0x258c3e6490988ca) (w 0x239e23188e68f9b 0x42a482c38b1209 0x17c4004410b807e 0x17ae2f580088be3)) (q (w 0x25a004c5ef0011 0x180404b45ef8c0a 0xfbe32983ee812f 0x13ca300c66f09e5) (w 0x19f404b44f38cda 0x179633f85e4812f 0x191a302c67f0c99 0x19ec30646478cf6))) (q (q (w 0x184633d86108c1b 0x18b2313c67b0c4d 0x19dc2f5462d8cf6 0x17ee33485fa8bd7) (w 0xfba004c6690011 0x18f42fe43ef8cd2 0x186631e86188bfb 0x18ea318c63d0c61)) (q (w 0x18f42f8463b8c7a 0xece1c383b28be3 0xeda1dac3870769 0xffc1d943b7870e) (w 0xed61ff83b48767 0x5a1dbc3ff076d 0x12c00b463d8d3e 0x194e35180168c9b)))) (q (q (q (w 0x5a334c68f002d 0x1adc00b466d8d7e 0x19de34380168cdf 0x5a33dc6af002d) (w 0x1a6c00b467d8d56 0x1a1e34980168cff 0x5a355c683002d 0x1acc00b49638d76)) (q (w 0x24262de89089327 0x188c32785690401 0x5a4cbc9270fc2 0xb6c180416982d2) (w 0x267616d83029337 0x267e37081f70ded 0x193a4d0c5af0889 0x173c2e5849d0b7e))) (q (q (w 0x4740b380da9347 0x1c4a08ec2ef083e 0x18c06241678aba 0x234411b866c934b) (w 0xb7c17087e0934f 0xb9c1b483269353 0x1b5c23987889357 0x119c23986d4935b)) (q (w 0x26bc40086ce935f 0x1b7c23987909003 0x1eac23586d6935f 0x26ce03680a29363) (w 0x47c08e814d10ca 0xb3c12c411d81f2 0x48c1b280a300da 0x80c1158313061e))))) (q (q (q (q (w 0xb1c18649b585ce 0x12fc24a430d859e 0x42447e49b7883a 0x23f616d899d05e6) (w 0x26e610a89690609 0x26ee15985531029 0x1dec3cb86b10fc5 0x26fe3da81ed137b)) (q (w 0x92a402c80512c1 0x7cc44749c183e6 0x86410b810a9387 0x86615a837a842f) (w 0xdea4e2c5ab08a9 0x39417949c78582 0x272e02c824a9393 0x174a43cc19910f1))) (q (q (w 0xebc1e449cd8a9e 0x1444298838d139f 0x16542c9854f0aee 0xa9c2c149d189ea) (w 0x1bd24e9c5310a6a 0x7cc28249d58352 0x276625f85da93af 0x50a4edc1ef1395)) (q (w 0x25924eec03f007a 0x42418b496583de 0xd0c2bb85d893bf 0x5024f0c37b0b1a) (w 0x13ac28249e38212 0xb744af49e58aa2 0x278615d89e093cf 0x18124f4c55f0c9d)))) (q (q (q (w 0x27ae4f28509072e 0x27b61c4838b0b51 0xdea4f7c88d0235 0xdf24f8c2b1068e) (w 0x10ca4f9c1a70692 0xdfa218c43107ea 0x100c2c949f58582 0xf40a249f787fa)) (q (w 0x16412349f9807e 0x27f609d824a93f7 0x27fe122801d0491 0x280602a81ad028d) (w 0x193a0f4c1e90a09 0x7dc32a4a039352 0x19562a785710eae 0x281615b82c10e39))) (q (q (w 0x21ba503c5b5110d 0x19544624a0988f6 0x84c0f7871b0eaa 0xbc232ac9e701da) (w 0x231627d82dd12e6 0x174c2b888c10d89 0x195436488c50db2 0x23160fb88908cab)) (q (w 0x1c92505c1a911a5 0x1e8c2e985711182 0x195632a8751118a 0x1812506c35f0621) (w 0x157e4f289eb0abe 0x9224f2c2270491 0xdf24f5c24b03a6 0x21401c4a0f834e)))))))) (q (q (q (q (q (q (q (w 0x1b744f3875a9423 0x28560d685ee9427 0x1954509ca130f4d 0x285e14e85d88cab) (w 0x286618082170605 0x1b0a027c04f03e1 0x16c20f8c70d13ce 0xd7c4384a1b8842)) (q (w 0x19540f88702943b 0x1df435a881483e3 0x3743f546558f32 0x13d429c85128fd7) (w 0x7a627681e8943f 0x100e1fe84030b15 0x1722510c8b30d21 0x127a2e4c4990ac6))) (q (q (w 0x11cc3c246518ca2 0x289602c83cc9447 0xdfa513c2ab0b19 0x28ae15f8a29835a) (w 0x28b6358877b1029 0x28be35e87811029 0x3a4518c1e70bc9 0x1f9c178860301be)) (q (w 0xb744f889f31456 0x79c1fc87d89467 0x210c2e580df01d2 0xb742e087e705e2) (w 0x28de2a9864e946b 0x16844d484990b96 0xbe44af892903ea 0x193c27687e09473)))) (q (q (q (w 0x28f62d185249477 0x28fe463818108dd 0xc7a520c57d0b25 0x190c1ce417f82fe) (w 0x29161f886509487 0xd0c4384a478b2a 0xd240bf837c9493 0x28d42a985ca82ff)) (q (w 0x1e4c3bb86a90b82 0x28da51ac1f113ce 0x3cc0f384990fc2 0xbc442185cb01c6) (w 0x1a0436882dd0fce 0x170451a86d30d9a 0x13ac4eb4a3583e2 0x105e20b843293af))) (q (q (w 0x1d3c3a586951471 0x28d43a886c901da 0x1e5c51641f183e2 0x15b42ad8918945b) (w 0xd441a785ee946b 0x28de160880886a3 0x28e609584231091 0x15240ad86191231)) (q (w 0x14822a4c31d063e 0x16ac2214a4b8aee 0x293e26187fe949b 0x293428b4a518906) (w 0x4343f14a538742 0x49c4074a558222 0x296620c87d894af 0x22622acc55913ad))))) (q (q (q (q (w 0xd6c18783110472 0x215625188549133 0x137c27284c71331 0x110401a83aa9333) (w 0x227a52dc43f13af 0x3fc220489f8b5e 0x297624185af0962 0x7dc2f381f70a0d)) (q (w 0x216617388588bcf 0x9c22c2c5850791 0x7fc17a4a5f83c2 0xa7e14f8a5e94c3) (w 0xa9615282a70bb1 0x297e39885c10e89 0x1102531c4850885 0x16bc2204a658952))) (q (q (w 0x29a627a853494cf 0x1d52525ca4b0bad 0xec43a94a6b895e 0x40407c881a94db) (w 0x29c625485d294df 0x1d72539c8710ea5 0x179a53ac34310e2 0xaa42c045e781da)) (q (w 0x29de25f85db0bae 0x160253cc2b71395 0x15842c64a7b86de 0x29fe2f8864294fb) (w 0x2252540c0370751 0xb40a94a838746 0x1482542c1010886 0x106c21f4a878b46)))) (q (q (q (w 0x15462a889e89513 0x14424f4c4150895 0x8dc18b45119502 0xe342814a8185d2) (w 0x2a3606e84409517 0x45a547c3b1079d 0xcc12f4a918192 0x26441794a938052)) (q (w 0x16fc2e5499185f2 0xacc4dd8815152b 0x2a562a98a94952f 0xb0454cc1f70489) (w 0x2a7606083e09537 0x193a2f3c3930bcd 0x217c1784a9f8aae 0x26a406f82f29543))) (q (q (w 0x2a8e30185ef0bca 0xbe417880e91351 0x37424b8440954b 0x2aa62ce8502954f) (w 0x532525c4b91495 0x90c1784aab8342 0x2ab607f84468487 0x24d2557c5a10b95)) (q (w 0x169c2274ab18762 0x4bc0cd85da9567 0x130c22a845b0846 0x35e06b85b0825f) (w 0x2a9e1798aa70b99 0x26ea55ac6630975 0x172a4ddc2c50ac6 0xbc255bc5bf0ab6)))))) (q (q (q (q (q (w 0xb6c4e44ab983a6 0x2af61dc8a569577 0x20a2554caa90b95 0x2afe07888298726) (w 0x2b0617980e10bc9 0x14242d281d903fe 0x1f82561c5890a06 0x2b0c3014ac583da)) (q (w 0x141a561c0b3071a 0x1d72563c2f10b4a 0x16642d1844d14e6 0x140c1a1818b031e) (w 0x2b0c0d2858906fa 0x1d5434a874b0e9e 0x3bc3f04a73871a 0x169427682f301c2))) (q (q (w 0x2b0e07082f289db 0x7b40ff89a91581 0x29ce1598a729583 0x169417884ff1551) (w 0x13f62ce85cb09fa 0xdec2c682970af9 0x106c3a9846714e6 0x12bc2418441088e)) (q (w 0x19d427584e90eaa 0x13b417884ff01ba 0x394364874b0d2a 0x169417980f10ea2) (w 0x1102539c4fd0eb6 0x1d34242841d14d6 0x3943a886c914e6 0x169417980dd01e2)))) (q (q (q (w 0x15f227ec4fd0eb6 0x13fc2c58595051a 0x1d2c27682f10cea 0x13a427585a50d2a) (w 0x119c1db44ed89fa 0x1d7227ec3d10796 0x16dc3a987311296 0x11b421944ff8b6a)) (q (w 0x106c3a880f10726 0x23a439846758826 0x140a4a5c2d905b6 0x374223838d139a) (w 0x120c257894b05e6 0x29d43a98abf0ea2 0x6a4364837b0686 0x7dc38184ed06fe))) (q (q (w 0x155c4cb4a6b8eaa 0x1d3c07087e11346 0x7fc0f686950e96 0x252a539c1f703fa) (w 0x29cc1bd82f30686 0x7dc3818a6b0eb6 0x24bc14285ee94d7 0x48c03681a50356)) (q (w 0xd0c189825906fa 0xb6434a874f1296 0x29ce16d87310466 0x5041be81091219) (w 0x29cc36481a908e6 0xb6c4d487310466 0x1a543a582f305b2 0xba4033881a921b))))) (q (q (q (q (w 0xc541878259023e 0xb142f74a738466 0x1d3c5398731069a 0x1b2415581e50d2a) (w 0x1d64381828b0686 0x6ac159860294e7 0x1794539837d034a 0x243407080e50fc2)) (q (w 0x1d3c3ac8a6b0556 0x7943a686950e96 0x7dc38181ff03da 0xa341448522921b) (w 0x1f844d48ac294d7 0x6940d58a6b0bde 0x2202539c5b306fa 0x3c453ac39308da))) (q (q (w 0x2b2e2c385029593 0x6ac053815d02ed 0x15e4327408b8116 0x88c2918acb0722) (w 0xb844d480090c5e 0x7b40fb82f305b6 0x29b2053ca6b03fe 0x88c3aa852514a2)) (q (w 0x180c539834d0eba 0x7dc34a874b0e9e 0x2b243a881ff03da 0x57627685b314d6) (w 0x1d4c33a84790885 0xf441e7838d0762 0x18bc0ae80b30156 0x39400485e50d92)))) (q (q (q (w 0x1d3c05380dd01c2 0x7b427686950e96 0x2b243a885b303fe 0x1b24528875c814f) (w 0x119c23987530eaa 0x29e5648751014e 0x6940d5834b0bdd 0x1f82059c37f06f6)) (q (w 0xb6c05982f301c2 0x57631685ee8167 0x148429282970446 0x1cc452b87530762) (w 0x6ac36484830166 0xdfc1bd81a50352 0x16cc34a874b0e9e 0x2b243a880a70eaa))) (q (q (w 0x7fc486851d077a 0x13b434b81f703da 0x21fc3ad40a78e9a 0x120c2238497095e) (w 0xe343a886c90167 0x141c06e80f101ca 0x13b43aa82f105f2 0xe3428340a7814e)) (q (w 0xe340594177887e 0x39436487550a0e 0x13b417882f901ba 0x98414d81568167) (w 0xb6c4a587310466 0x6440a946758d2e 0x2af4398490d82ae 0x12142da85b70ea6))))))) (q (q (q (q (q (q (w 0x294609181549297 0xdfa52bc0ab1159 0x2af60d58a6d858a 0xbcc07087e10bde) (w 0x1d3c16d834d0696 0x55a564c6950e96 0x8bc11587f514de 0x1fd45284a6f8d2e)) (q (w 0x29bc12c82c7061a 0x1a5c1a18ac90e62 0xdea186c0730902 0x62c09f4a6f94e6) (w 0x17dc045805f1546 0x26a453585e50c2a 0x6a4179837f05c2 0x29bc18686c901ca))) (q (q (w 0x1d2c3a785b30eaa 0x29c1e084ed0d2a 0x1c0c0ff81ed03ca 0x2cc0fe871b03ee) (w 0x424026813e8117 0x1cc4119831704ba 0x14f40f282d905b6 0xaac1a180e5014e)) (q (w 0x1d640d4837d06fe 0x2cc0fb87030116 0x293a539c0e505e6 0x225c47e4a4f8772) (w 0x1c6c4a58485061a 0x1cc425873103fa 0x29c29e8a730d92 0x7dc381808b0eb2)))) (q (q (q (w 0x2cc0f681ff03ca 0x2a4c4c0408b8eaa 0x19d439882330626 0x121c17982d905b6) (w 0x1d44078816d0eaa 0x29c039853d0116 0x8cc4f183168167 0xb6c1be87310686)) (q (w 0x6a423882f305b2 0x1d4407880b30d92 0x7dc17c40b38116 0x3c40598703061b) (w 0x1b22059c08b0ea2 0x118c2388753119e 0x2740e489988ceb 0x1a5c243875d12a2))) (q (q (w 0x2ac02f46978686 0x1b240d4814706fe 0x19d448e84970d2e 0x1cc42f283430bee) (w 0xb6c170870314de 0x7dc0f681ff05b2 0x1d2c3a782f905e6 0x29c1e084ed0d2a)) (q (w 0x2cc3ac875501e2 0xbe202fc08b0ea2 0x29e0fb808b81e2 0x2ce2bf83610bb1) (w 0x13b6493863f0735 0x14143a8854f0fad 0xbc417c85a501e2 0x1d2419b871b03fa))))) (q (q (q (q (w 0x2abc178405f80be 0x7f42b5c56b0ceb 0x172c24e8a9e8d2f 0xb7c43f87e10eb3) (w 0xbc407080ef0b42 0x26a43ac48fd85f2 0x2a7a3acc5a110fe 0x3843f089a30ad2)) (q (w 0x7b40ff875905e6 0x1d3c02f875b11fa 0x203a02fc6950e96 0x208a3acc12708f2) (w 0x48c18a491d823e 0xb2c1ad80a31297 0x13ac51d498185a6 0x278e10a825889d7))) (q (q (w 0x1d5251dc2db0fdd 0x155c2e5405f80be 0x3c44734a6f8b7e 0x2a7e0f7870094e7) (w 0x34e21280d30929 0x19ec32680470fbd 0x12bc52d47df802e 0x81432685349593)) (q (w 0x238a565c4f5041a 0x39436948e385d6 0x2ec12f4acd81e2 0xba43264acf84b6) (w 0x544014815495a3 0xba411b831295a7 0x204623a881095ab 0x2b5e0748051028d)))) (q (q (q (w 0x2b6607f8485088d 0x9820cbc1970261 0x1c9256dc0450092 0x1c9a56ec7650576) (w 0x164256fc7670576 0x8341314ae18aee 0x1c41ad4ae380d6 0x2b6e56d830f04c2)) (q (w 0xf8a06ac0d5032d 0x113a035c06b074a 0x16ac2224197947a 0x28f6450810307c7) (w 0x98a32fc2e90cbd 0xb3c0318ae58412 0x96c015826095cf 0x8bc1b7830e95d3))) (q (q (w 0x96c56782d695d7 0x35606a89aa95db 0x2bbe02380490625 0x28f61d384ab1479) (w 0x4c2578c3430bb5 0x12418a4af385d6 0x16042ec4af5808e 0x2be60fe888e95ef)) (q (w 0x29ec2eb4afb8ac2 0x7f419d871c94f7 0x153257ec6e905ee 0x17622a6c57904ce) (w 0x66c1874aff86d2 0xe543ec419b8626 0x13a44794b018722 0x108c095845c9607)))))) (q (q (q (q (q (w 0xb4c031826288bb 0x8bc1b2830e960b 0x1dc12f436585ce 0x26140514077959e) (w 0x12c1dd4b0786b6 0x2c1e2d68b068777 0x1222534c53b14d1 0x14f456d44898206)) (q (w 0x22a256dc5ad0466 0x2b6c41248a98a7e 0x2c1a412c2330a7a 0x209429a82d30596) (w 0x209629e82330772 0xc3a4c6c2091319 0x29a256dc35705ce 0x2a1c2274b078466))) (q (q (w 0x2c40578590950f 0x2c2e1d88a869613 0xe561ca81ff0a0d 0x26c036813302a9) (w 0x2c361a2837c8267 0x141a587c3a10885 0xef2588c4e90726 0x12c1df43bd8096)) (q (w 0x222e025888a877f 0x238244fc47d113d 0x128c4db49a7934e 0x281e2318a06936f) (w 0x1aa571c53f15c5 0xb3c4c6406b8a7e 0x272616e89c8931b 0x224a565c53b1595)))) (q (q (q (w 0x22a445f489388fe 0x20d657788349153 0x296245fc79d145d 0x3c3fc4a2f8712) (w 0x13b61c284ec801f 0x29523fcc5b9150d 0xe145804a55807e 0x2a1e1628a9694b3)) (q (w 0x26d2408c41b1021 0x4408e49b58026 0x2a5e04e8580823b 0x1252580c06d0299) (w 0x80c4964b1382ca 0x2622496c2ed09f2 0x12dc0d74b158972 0x130c23e84de896f))) (q (q (w 0x7d40f387e0962f 0x78c15083749633 0x265a150c19b061e 0x108c4aa499783ee) (w 0x18ac11349558986 0x26a258ec5e51637 0x165c2e54b1f81de 0x2c8e16d88f49643)) (q (w 0x24b2592c2c10e21 0x2234548492d845a 0xc02446c0f301c6 0x1d92548c5a50b32) (w 0x166c17f4b27886a 0x3b436c42ff860e 0x62c0a043078f46 0x66c1b280a29653))))) (q (q (q (q (w 0x2cb606483049657 0xbe2597c21b0491 0x47c1894b3183de 0x2cd658c864e9667) (w 0x89a59bc2e30601 0x2c7c17c415d82ba 0x158c24e85ce963f 0xc601882829673)) (q (w 0x1f8a59dc5630b9d 0xec422547e383a6 0xdec0bf8a86967b 0x2d061668082967f) (w 0x2d0e06f80e90be1 0xc6a5a2c5f10c91 0x2b42c94b4783aa 0x2d2e17388ce9693))) (q (q (w 0xaec5a6c34506f5 0x2d461738312969f 0x2d4e3d384ab0df5 0x22aa5aac3a1088d) (w 0xd44034b578b2e 0x6a448d4b598882 0x2d6e2cd82f49237 0x166c5aec1f705e9)) (q (w 0x7bc15b824a96bf 0x2d8e23b87ca96c3 0x166c22080dd05e9 0x2b2c454807696cb) (w 0xd42204b6789ea 0x14ec5b3443f887e 0x22d656588b496d3 0x1bd25b5c38d088d)))) (q (q (q (w 0x2d7a5b6c4a5095a 0x1d0439d8b6f81da 0x13242ed4b718e02 0x2486176892096e7) (w 0x12c45b1c41b16c5 0x2a542b1865096eb 0x144a5bbc5cb0b9a 0x10e428c4b798a9e)) (q (w 0x259437f44398b56 0xd0c4ec493d927a 0x12bc20e8a5a96f7 0x165c2cd8aa696fb) (w 0x2e0624b844696ff 0x106c5c1c4c908a9 0x2e1e19d86f0970b 0x21c25c4c7a70e4a))) (q (q (w 0x251253dc4c314f6 0x130c43885d7152e 0xad41254a978096 0x36424a4b8b83de) (w 0x2e3e2dc87b2971b 0x2de25c8c38d07a1 0x82c28b4b7983ca 0xe345c04b9389ea)) (q (w 0x2e56175867c9703 0x2e5e3d084b30de1 0x26625b7cb6f0f51 0x12c22c4b998fa6) (w 0x3b44984b9b808e 0x2d6c27a88f6973b 0x10fc06e88070b62 0x238435f84af1022))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc23a841b11a2 0x2dfc3e348f78b6a 0x1ecc20d847511ee 0x1ea247bc7bb0b6a) (w 0x1c5c47b8b5b973a 0x11dc1dc8b8491ef 0x16cc3db88f710c2 0x246c24486f4973f)) (q (w 0xba41758993074e 0x1eac02c841b0b62 0x13d43b487890e7e 0x4d44d685b70b6a) (w 0x7dc59289ca8913 0x12243da87690f12 0x16cc3db4489973e 0x21ea244c7110912))) (q (q (w 0x165c29c84f50ffa 0x2e7e06e89289237 0x11125d0c2e70b61 0xbac32983a70206) (w 0x2e8e39b86ed05d2 0x27c417881e71379 0x3a406f817f1456 0x106c5d0875505e6)) (q (w 0x1edc39f87ab09ea 0x16cc2cb859b0ed2 0x1ed25d2c5b70b6a 0x12242cb87b91156) (w 0x2a6a244c711174a 0x2e743d04a9b842a 0x412244c489174b 0x2dd437c4ba781a2)))) (q (q (q (w 0x1bc45cb8b988df3 0x1ffc097804706de 0x11ec26183b912d6 0xa4c0ae412f90e2) (w 0x4ec0f382490082 0xbcc51582f10306 0xb044fb89c706fe 0x5762db85b30b36)) (q (w 0x137c06881790209 0x12bc4088457087e 0x5e6261841b08ea 0xf32250c65d0941) (w 0x39437484b116d6 0x1d8402c88c701ba 0x115c1d783b90212 0x1db420d84750ffe))) (q (q (w 0x16d43b384c30b66 0x2dac5ce876496d7 0x219e173886696d7 0x122447b815d16d5) (w 0x1f0c52787b082bb 0x4f41bf47c38f4e 0x1bcc19d87271716 0x4bc0bc87a4827b)) (q (w 0xb0451b87c3027a 0x117c2da85b3026a 0x5e43c3412f88e2 0x4d409787850f1e) (w 0x4be23984710b6a 0x246c09ecb570f59 0x16d42d9879f0f5e 0x1e9437c87bc8f87))))) (q (q (q (q (w 0x1f0c5ab8a371206 0x4bc238845f0b66 0x1be647b848902ba 0x13d42588ba30b61) (w 0x2d5c51b878b0dda 0x1e143c3878d0836 0x122447b812f0df2 0x11c42db85b50b66)) (q (w 0x1d82097c15d08e6 0x1db43b38765149e 0x117c2388473025e 0x16cc24488f702ba) (w 0x106c5bf412f8b6a 0x11d409a81790e2a 0x122447b85b50e1e 0x2e74386415d825e))) (q (q (w 0x2dca097c12f02ba 0x4bc3d5873f06be 0x5763dd85b70b6a 0x11d42d88b591511) (w 0x274a244c4af0836 0x16d43d985390772 0x1cba37cc8d109ea 0x1e4402c833716c2)) (q (w 0x276237cc7c70df2 0x1e364b0876d86be 0x1e963a28a1d0f61 0x286c24a80d902d5) (w 0x1d0c27a84a50842 0x21c41af836306b2 0x16cc19c878d0986 0x16d43d287bd8b6e)))) (q (q (q (w 0x2d9237cc6f90b6e 0x1f0e257841b08ea 0x1f0c3d480ed05e9 0x1f042da81f70f66) (w 0x57437c859b0f8e 0x11ec27147c3825e 0x1fb40518737081a 0x1d0439d86930bce)) (q (w 0x21c41af836306c2 0x4d43c684c302f2 0x16d42db87a50b6e 0x57409786f90f86) (w 0x110c24b8b9e8bcf 0xba433683a7087e 0x106c23a85b105d6 0x1ecc46884f511c2))) (q (q (w 0x8e405144438b6a 0x2d6a37cc8bb081a 0x1e362f3815d0886 0x21c41b087ed10a9) (w 0x1e9620d84751736 0x27641af89610e76 0x5743c68b9d0b6e 0x10141e7478d825e)) (q (w 0x1e444d7805909b6 0x12f444e83af0772 0x1ecc468813508ea 0x2dbc3e047c38b6a) (w 0x128c3e148f78f1a 0x27643e1c15d11ee 0x11d45b848f782ba 0x1a4c26187ed09be)))))) (q (q (q (q (q (w 0xd7c1b085b712c2 0x5743e1878d11ee 0x128c39d478d825e 0x16dc21a89d906be) (w 0x5742f387c30f1a 0x5722f3c12f06ee 0x16dc380835f13b2 0x4be09785e70e2e)) (q (w 0x16c20aec2eb15a1 0x132422e45e78846 0x1e361c688a688bb 0x1f0e21384a916a5) (w 0x23de119815d14d1 0x274e1b482e7062d 0x16c2527c3f50791 0x29a451e8ad182ba))) (q (q (w 0x2d4e119853b09ea 0x7f45acc33b0e51 0x1bd41788b530f6a 0x1cfc3dc82f301ca) (w 0x106c2db812f0b36 0x2d4e2d988610f6e 0x13d445088f70b61 0xeec5344b5b8a76)) (q (w 0x2d6c3da491b9236 0x106c5a985971156 0x16dc39f812f10c2 0x2bfa5a9c5b30f6e) (w 0x2ba40ae4b658aee 0x2ba62d682330a6a 0x166c1788b790b95 0x16d43d74b6b8b2e)))) (q (q (q (w 0x2d4c5d247af8b66 0x2dbe4af87a896a7 0x13e400b8a3914b5 0x106c244843f16b6) (w 0x2d4c09784af08ea 0x28e62da87b30d7e 0x96252dc59b16de 0x27645a94b71809a)) (q (w 0x2de619d872696eb 0xbcc07286f30f92 0x4d42cd81790ece 0x2dd41a185b516a6) (w 0x166c4af879e9717 0x271429a4b998b6a 0x271623d853d0772 0x1bc43e4833b0e49))) (q (q (w 0x166c3b282f301ca 0x2b2c47b85e6973f 0x14ec27a8517041a 0x257c5cf45e78466) (w 0x296c5ba83431716 0x22ac3e04a5b8b36 0x2dbc5a984430b2e 0x110e52d859b0f8e)) (q (w 0x1ec448d88ab0f59 0x1bea48dc5b50b2e 0x11d406e80e51026 0x2d4c2cd82f30836) (w 0x2dbe20d8b5a9027 0x11d420d8b7f1025 0x4bc1198b531236 0x222c299481394b6))))) (q (q (q (q (w 0xc1c179491b8a6e 0x11c45114307826a 0xc1e5ab83069447 0x1e125bac95f0f4d) (w 0xdfa5c5c59b12be 0xf341e4813b0b12 0x7942a7851b071a 0x2e2c17982f11642)) (q (w 0x4bc29d8a230b36 0x4bc1198a69075e 0x130c4e28b75060e 0x8cc5a9859b1732) (w 0x257c3b24307825e 0x296c2218813060e 0x35c34343078b36 0x1d0206bc41b1142))) (q (q (w 0x14b406b84439156 0x20142cb822d0a56 0x258426184750ffe 0x5406b452b8b6e) (w 0x110c29d84f516ce 0x1d143ff83b90a56 0x130c0bc8475100a 0x4bc2cb85b712c2)) (q (w 0xc1c470813516a6 0x110e4af873a81af 0x166c18380d70b6e 0x234453d87ae81af) (w 0x16cc2db874316a6 0x131c57940d781ae 0xd7c3258315061e 0x20945b443078466)))) (q (q (q (w 0x2342295c23311c6 0x2e743d488e11472 0x14b445587c68a5b 0x23443d9852b0f82) (w 0x4d42cb86bf11c2 0x14ae2da80d7025e 0x1e94183c30712c1 0x35c2958b53026a)) (q (w 0x130c3258443025e 0x4bc09a859b060e 0x35c5a9852b0b6e 0x1ebc50e8742825f) (w 0x16cc2db852b025e 0x1b5c06bcb5301ae 0xa6c0198258825f 0xc1e0338ad302a6))) (q (q (w 0x532221c53b1151 0xc4c5748a930536 0x14ae0338233062a 0x1d04296cb570e89) (w 0x1e9603780a28b13 0x141a030c06102ad 0x7dc1c985078b32 0x1bda409c7a10f12)) (q (w 0x38c51848258aba 0x166c17982f10046 0xd0c2bb898a9153 0x83403f8038943b) (w 0x214611588509463 0x28e6577894512a1 0x17262e48a950c9d 0x172252dc59b05e1))))))) (q (q (q (q (q (q (w 0x15c428c45c98b2e 0x2a4e210845694f7 0x116a579c4c308fa 0x49c23e84c3152e) (w 0x2c862bf891a952f 0x8cc51c80a30b5a 0x2d9e159837a96a7 0x4944d94b758696)) (q (w 0x21b24d9c15102ae 0x82c426486d88f2 0x284607e8a10909b 0x1fd45c5c4a5162d) (w 0x216609388589733 0x14625cec40507a1 0x28a5cfc3a7041e 0x22ec4ca806f054e))) (q (q (w 0x21f24cac4f50a72 0x2e8e1c185db0176 0x1cba5d2c2331301 0x3c43f886fd0676) (w 0x166c24487a905e6 0x16d43d986bf11c2 0xe9c44a44898f76 0x106c25e8456912b)) (q (w 0x2c642e44ba9824e 0x1ea45d5c2f301c6 0x12243e38a5b1752 0x1af42cd84f50f76) (w 0x16d43d9879d0f02 0x122647080d70dbe 0x3740a7804d122d 0x1ecc470812716be)))) (q (q (q (w 0x2d7e06b86df0b6a 0x1dc416084890f82 0x2ea611983148913 0x12245d6c47d0f75) (w 0x23840938ba90e2e 0x35c36f85b50f66 0x2ebe0ae83128913 0x1c5c1198ad3123e)) (q (w 0x2ec64e38770923f 0x2b4c5d7cbaf14d1 0x49c5d887170466 0x1b7c2da87b311c2) (w 0x1226244834301ae 0x247c3e082c116bd 0x1ecc47081270912 0x1dc406b86df0b6a))) (q (q (w 0x1ecc06b86df175a 0x14ac5d744898b6a 0x269c189452b8466 0x49c3ac80f902ba) (w 0x247e2da87b311c2 0x227e1ae889f1309 0x1cbc19b80830f8d 0x554026837716c2)) (q (w 0x2b4c0a8891f0f52 0x23842da87b3024e 0x1e405d80d70dbe 0x9040aa86bf132a) (w 0x49c56987bb113e 0x1b7c2da87b30912 0x1f0203cc8e101ae 0x3742cd807916ba))))) (q (q (q (q (w 0x16d43d9812702a2 0x1e606b86df11c2 0x1c5c5d4806d06b5 0x49c35f815500f2) (w 0x1b7c24485b50f66 0x1ecc5d688e101ae 0x1e606b86df0b6a 0x134c220843f123d)) (q (w 0x2384093841b08ae 0x1ea21adc5b50f66 0x1bf42cd835b12de 0x1b7c03c87bb0382) (w 0x8e441b407981ae 0x2eb403c435b8fe6 0x35c36f85b50f66 0x5e45bf86dc80f3))) (q (q (w 0x1b5420d8079025e 0x35c36980d70b6a 0xc4c29785d68913 0x1b1c22b845b0b5e) (w 0x1e409784c30b6e 0x14be06b85b50daa 0xf9c05180650d55 0x22ec37c8239046e)) (q (w 0x4ac02383b90a72 0x15c1e74065825a 0x18741db81af0162 0x2b34096c1830c8a) (w 0xbcc4fa89c71152 0x14bc03286cf08da 0x1a0436685b30b36 0x16dc36385b50daa)))) (q (q (q (w 0x1224213812f01ae 0xc3a032c0d70d96 0x1b241b482e71536 0x1b1c36580791122) (w 0x9044b980d70b6e 0x19606b80650db2 0x225427a8ad10eb1 0x1942db873f0836)) (q (w 0x224a11bc8610f42 0xa4c58d44898842 0x271c45489eb0492 0x68406e814f009a) (w 0x166c16089f505e6 0x1ac4297c5b70b66 0x218403281270ef6 0x125c2f44237846e))) (q (q (w 0x16dc11b873e8bd3 0x7dc52d42378ed2 0xdfa11bc2370f6a 0x15c456f88550342) (w 0x8dc03c87d70b6a 0x1fa63f487ac8df3 0x1be62da859b0df2 0xcec37980f11261)) (q (w 0x16d452d81ef0e4e 0x1be62da86f90f3e 0x2e6241bc4c31525 0x175c2bf8837008e) (w 0x19403c86f90986 0xbac3ef46f9846e 0x107444a85b105d2 0x258403c84f5097e)))))) (q (q (q (q (q (w 0x4f62da813d0b6a 0x1ab43efcbab14b5 0x4f43cf87790f2a 0x16d43d885b50b36) (w 0x20de1a189c6827b 0x115c22d85af1082 0x1e409e84c3024e 0x5ac251849488b7)) (q (w 0x1a1c49085b114ba 0x106c4028895024a 0x13d403c89550986 0xedc1e641258b6e) (w 0x17340268649085a 0x37407181570be2 0x11b437282f30382 0x1cdc092873b12de))) (q (q (w 0x296c0fa81e71206 0x116c34887350e8a 0x16d42d985970b36 0x19437c8237027a) (w 0x14bc3d141258b6e 0x296c0fb86b50efa 0x130c09384570836 0x4942c48079027a)) (q (w 0x8dc03285b70df2 0x130c0938a92824b 0x8dc09287670e66 0x1e42db85b500ca) (w 0x271c454812c80cb 0x1e1c4fa82f301e2 0x218424184870f3e 0x1d9c36a86ad0ef2)))) (q (q (q (w 0x16d42d980d70b36 0x2212092c06508be 0x14641db81af071a 0x22a42b886450c3a) (w 0x1dec35887290f12 0x271c0c187a101e2 0x16d42d980d713ea 0xbc40f287f105e6)) (q (w 0x4bc23c847f0b36 0x13d4092806508be 0x11e423f8812825b 0x4b406b86d70f6a) (w 0x1ee2096c12500ca 0x1e5c3bd86b10fbe 0x166c09784790f42 0x1da4096812500ca))) (q (q (w 0x1b2c41b8870825b 0x194092812d08fa 0x145a032c07901ae 0x41c0f28965006a) (w 0x14a406e847905ea 0x5340aa85ad05d6 0x2ec0938311062a 0xce43f9838305aa)) (q (w 0xd7c41d8af5066e 0x19405982410b36 0x1b5c430873f00f2 0x57205dc5b701ae) (w 0x49c23c875915a6 0x1cb419a86fa820f 0x7bc07e8668824b 0x37447882f50682))))) (q (q (q (q (w 0x2e8c2ed814d099a 0xd6c17582390706 0x21641888a81062a 0x166c1af8af5024e) (w 0x35c36b806500f2 0x1cfc2da80bb0f56 0x21c43f440bb8b6e 0x1ef42da859b06be)) (q (w 0x4b603280bb00f2 0x11f40e584a509bd 0x4b44b086c70986 0x1e405d85b701ae) (w 0x1db405d412d80ca 0x1cea09ec06500f2 0x72c437843510aa 0x2584363874508fa))) (q (q (w 0x2ec1bb85b701ae 0x4f4096806500f2 0x15840fe850480cb 0x110c4c687ad0e4e) (w 0x48c2d6867b16a6 0x2bd4187865f023e 0x8cc03c85991752 0x2ee2da80650e1e)) (q (w 0x212c096c1e51121 0x1c4209ec0730a7a 0x218409380651752 0x1943884237825e) (w 0x8cc22188f685ab 0x2a1432642f58b5a 0xd6e09384790eb2 0x141c4c681fd0e51)))) (q (q (q (w 0x1ed40058393128a 0x1e43d087891326 0x224c17a835b0466 0x238c18985af05d2) (w 0x49c11b82d50466 0x226a097c12f10c2 0x11fc1dc82378992 0xd6e43e85da85ab)) (q (w 0x4be2db812f0e7d 0x35c2da80bb0da9 0xf34442805a8177 0x1c3c0938af2876f) (w 0x1e42da80d70d86 0x2df222dc12f00ca 0x4f41dd8a690906 0x1b5405d836909fe))) (q (q (w 0x16d422d823301ae 0x1bca266c079025e 0x141c07881fd16f2 0x13343cf839305e6) (w 0x29a43d687870b36 0xda427f813d0776 0x1b5405d812f00f2 0x16d422d823301ae)) (q (w 0x13345ab87b0899b 0x4f41dd8a690f5a 0x8cc05d836909fe 0x16d406b86d508b6) (w 0xea205dc079025e 0x27140bc85e70886 0x4f611984f50986 0x22142e485f900b5)))))))) (q (q (q (q (q (q (q (w 0x3cc2e6842d079a 0x2dbc369846d05e6 0x29a41d7813d0dba 0x1b4403285970b36) (w 0x130c4e286cf0d9a 0x8cc09780bb00f2 0x1b0209ec0d708b6 0x7f456686c50676)) (q (w 0xda4364889105e6 0x1e42cd817910e2 0x5e606b812f0176 0x1b640bc8b570db9) (w 0x252209ec0d7027a 0x130c09e812708fa 0x1e422d82330176 0x2dac3a240bb825e))) (q (q (w 0x14ec49987f51716 0x1c04097869309ea 0x258406b86c700ca 0x1962db80bb00f2) (w 0x11f420d8ac90a59 0x35c36382d5025e 0x1943a0807912c2 0x2c5a09ec0bb0b6e)) (q (w 0x3c43fa86e50966 0x16242eb82f30afe 0x166c032813d0e76 0x1b1c09784c30d26) (w 0x2ec03c896101ae 0x2a5c3db40658b6e 0x1ebc46886db0e86 0x35c2d985b700ca)))) (q (q (q (w 0x1e620e8b1280cb 0x2ee07b80fd0cf9 0x35e07b80fd0cf5 0xbc205dc0ff0175) (w 0x24d4356412f963e 0x2b0a09ec03f0086 0x2c64097417985c2 0x6940d585ee85ab)) (q (w 0x116e02f87568753 0x1e92266c2b506fd 0x10c22844ff808a 0xec43764507807e) (w 0x14b605484b68a53 0x14be57a88570629 0x5322c4c0dd1555 0x1f820dec06d037a))) (q (q (w 0x6cc0a6459783f6 0x6ce03380fd037a 0x16662f2862b0445 0x28a2cdc22f04b1) (w 0x80c12c82c7059e 0x1064064844e8b93 0x18762ae85ce8bcf 0x19162d7815d11b5)) (q (w 0x13b215fc2bf0bdd 0x1b6e16f868787ee 0x20d216ac17905a9 0x201c08f81550182) (w 0xf9c1f283a5002e 0x1be6039853f10a2 0x244a3a1c3b10f09 0x14fc1f2476d81fe))))) (q (q (q (q (w 0x212a3d2c0730742 0x1ebe119853b1596 0x1ef641181010c99 0xbe23efc20f1421) (w 0xe4c39047e983fa 0x2c425b47f58e56 0x204e5a283b4900b 0xbfe01f804105fd)) (q (w 0x1f92411c9ff00b9 0xbb42d847e585de 0x105e0718416906f 0xbca41dc0f314c1) (w 0x2b04097484181c6 0x2a22425c6030bde 0x14ec28b485193ae 0x216620e8a6490af))) (q (q (w 0xafa430c1a51095 0x1f8a15fc37f05aa 0xdf44cd80af0512 0xae41bf47e386f6) (w 0x21f6080881e8573 0x8c4ce80c90fc5 0x22160f289528fc7 0xe143bb88cb0d99)) (q (w 0x26a417848938712 0x210617088409137 0xbca1cdc6410735 0x17f432d489f9406) (w 0x22a614985228cb7 0x22ee211812b08ad 0x2cf2465c1ad0c05 0x25f2230c41508c2)))) (q (q (q (w 0x2c40d748d188fa 0x238615d8a7c91b7 0x36a47bc06d02ad 0x227a094c12902be) (w 0x9c4d4415f952a 0x240e02c8248913f 0x244e1c2838b0a05 0x285248fc9eb13c9)) (q (w 0x61425b4931834e 0xb1415988609293 0x29b2430c37b06fa 0x254e4d48aa31262) (w 0x232a4aac2db12bd 0xf429648cb834e 0x259608489348a5b 0x10ca4a9c2df12a5))) (q (q (w 0x84c2d38953004e 0x254e076847105e6 0x102a4b9c1ab06fd 0x26162c6859307e6) (w 0x10434482c10491 0xb84179403d807a 0x269e0368258932b 0x266a426c4f51099)) (q (w 0x1944ce499b80ca 0x27160e38b00933b 0x2c0a4ebc53b1725 0x121454149e58b72) (w 0x11862dc84609407 0x4a242bc4f510ad 0x13d4221412985d6 0x241e23f89068887)))))) (q (q (q (q (q (w 0x1722031c0631461 0x2c0d945c98026 0x7c612081f08367 0x2c2a2a6c5c30a99) (w 0x2bbc5954a118b72 0x14ae29d852a942b 0x13aa183c00b060d 0xff440244eb8716)) (q (w 0xa8617482a0900b 0x1532483c53d120d 0xb9c50a454d8aaa 0xdec0578948942b) (w 0xcc4371494986fa 0x14ec4264a318666 0x296e4028594909b 0x10e02180410a49))) (q (q (w 0x1822a4c3f90a91 0xdc00b40618202 0x20fc43e8a52806f 0xa8243ec3a10a7e) (w 0x5a150c1e304da 0x23d252ec43f01f6 0x29742204a659566 0x2c6406f899094bb)) (q (w 0x2992540caa514fb 0x13bc2904a658226 0x2d605a817c9507 0x1252542c3f90ca1) (w 0xa45294187830e 0xf7c05e80750056 0x42a014c3a107ca 0xc041818221043e)))) (q (q (q (w 0x4400586aa8057 0x140c1fc842e80eb 0x10be0f582f087bf 0xbe2355c7e11352) (w 0x2a5e0798a9383f6 0x14442894a9b8d56 0x8a611481e28a23 0x2cea44fc89f0425)) (q (w 0x124c2d84aab8932 0x202e40585d89567 0x1632560c56d0b9d 0x8403e4ac3852e) (w 0x2b02010c27b04f2 0x1ab440a407d8932 0x15dc4c442798ef2 0x123e24785b09583))) (q (q (w 0x2052564c5b513d1 0x1e52514ca871452 0x9e24f4c3ff13d2 0x16fc51442798f2a) (w 0x2204013815e9453 0x57e49484990426 0x4f2568c1831651 0x27a2577c4650892)) (q (w 0x11c40af4b018802 0x1dec3cb80ed02bf 0x57a581cb7b0d62 0x3b43c0879d0d7a) (w 0xd0c5b9415f9606 0xa0e04082829607 0x1602585c1ad14d9 0x211c39f4b178546))))) (q (q (q (q (w 0x2c6e1a28744908f 0xa2c5688a570fa1 0x227c25047d185ba 0x1ee2250c8810862) (w 0x227e1a1815f13b2 0xd0c43889550e7d 0xbcc3e8837e94af 0x1e5c35887d181da)) (q (w 0x295c17d834310e2 0xd0c4ec87aa94af 0xccc3aa4a5794ae 0x275417982dd163f) (w 0x227c2388a5701da 0x2b2244fc34313b2 0x11943e883ff0802 0x227c4aa806515de))) (q (q (w 0x23ec44984a094af 0x2bbc52b81a905e6 0x4d444f841508ca 0x3b4032815f084e) (w 0xb6c07382f288cb 0x57c3e383330dfa 0x11943a383450eba 0x227e3f3875c8943)) (q (w 0x57c3e386fd0666 0x1f420afc46501da 0x1e7435e815f0352 0x119423884a105f6) (w 0x11963e4871a82bf 0x12ea250c369061d 0xb0410047d1831a 0x9c28089270c46)))) (q (q (q (w 0x220444985cb0576 0xb7c170821313ba 0x11c44af837b0b42 0x57c213813501da) (w 0x132e26585da94af 0xacc1be81a712a5 0x1e6c35c815f06f6 0xdca4a9ca570efe)) (q (w 0x16f45324a578326 0xb6c16e87308b7b 0x279c0af846494cb 0x11964a983330676) (w 0xaec577ca310dcd 0x57c179837b05ba 0x11964a9846501da 0xdf24a9c7dd0e7d))) (q (q (w 0x17620afc1a902be 0x2ca605189450afe 0x22aa0afc15f08c9 0x14742c044658b42) (w 0x8bc1b783168b03 0x2b160ff8ac49657 0x7ac08781fb1545 0x7541344b3b821e)) (q (w 0x28a41fd827b04fa 0x2adc2b285cf0b96 0x9f624b8b6284d3 0x1aaa514c1d30bc1) (w 0x2d164d482f301be 0x73a5a9c5750a35 0x11d443741cf8182 0xa0e104828290df))))))) (q (q (q (q (q (q (w 0x24425abc1d50fc1 0x23a457b4b5d8992 0xb9c57bc36906ca 0x2d861a38b6696bf) (w 0x8cc47485ad0a69 0x21c41a187c896cf 0x232c319826896d7 0xdfc0d387c90696)) (q (w 0xddc39d8add116e 0x1c943bb86a90f26 0x234a134c15f0f4e 0x2d14591834b1262) (w 0x26aa319c2f301d2 0x15b4328480b9016 0x170442189c90b96 0x29142e749ab956e))) (q (q (w 0x2b742b285911012 0x1d441b485d90aee 0x1ddc3c983771356 0x9a40af8725156e) (w 0x2cea134c15f0f4e 0x1f241bf834d035a 0x6440e7480996ea 0x106c22b886f09b6)) (q (w 0x1f4a0c8c4750986 0x64443885d70552 0x15942e7849710de 0x11d4261841b1736) (w 0x21ba0c8c13506ee 0xdf437181a10962 0x6460c88a4911be 0xd2c0e7c2ad06f5)))) (q (q (q (w 0x21be25d844c8fa7 0x28d42e54a458b3e 0x18243338a45146b 0xd1447a46078c0e) (w 0xe242274a4585c6 0x10042284a49870e 0x22ca303c60707fe 0x29243e9860705b6)) (q (w 0x2a92303c11308d6 0x2022459cb4503f6 0x1ab456f87950ef2 0x69c0d6860706ee) (w 0x2b0c456460791a6 0x2c2c3e481a71356 0x1ce415d856511a6 0x57c30387350d22))) (q (q (w 0x2c2c551460792c2 0x43c1a5834d03a6 0xbcc0748b23060a 0x1c6439382db0226) (w 0x181c346871f0e46 0x646134819112c2 0xb6c5b586330f61 0x1dfc35c872d0e8a)) (q (w 0x16a20c8c1910f36 0x22cc4984269819a 0xdf43bd87970c0f 0x181a17fc7d305fe) (w 0x234c3bd87970d62 0x64439482ff0696 0xae60d682b885ff 0x1cfa303c34d141d))))) (q (q (q (q (w 0x23ca0c8c19105fe 0x7243dd42ff8b6a 0x20262e08b3e8c67 0x23ce20e84ab0929) (w 0x25865378ab70e55 0x5a4d5c2311641 0x1722507c04500ce 0x157433a4ac38456)) (q (w 0x1c7450289da9643 0xf8e1f1851893b7 0x2a1a59dc2dd0fdd 0x2cfe1bd837d034a) (w 0x20122bcc5791505 0x2a0e2c685950af6 0x1b125a2c1830a59 0x28742284b6b865e))) (q (q (w 0x16f608985bd0ff2 0x111a50ec5c10b51 0x9125b7c103074e 0xba41504b7983de) (w 0x15ec10d85268543 0x104c49183128437 0x8c55149238b5e 0x4140dc816a96f7)) (q (w 0x12fc42a891101a6 0x15cc198833b113e 0x1f2c21f80dd0fae 0x4162578481083a) (w 0x246a0dcc2bb0b29 0x266a108c21103b6 0x41442c489f842a 0x81432641058902)))) (q (q (q (w 0x21f429f87a51142 0x2df653282f08c9b 0x2ce440a8a8712e5 0xd3459f4b7f952a) (w 0x2e4e5ba8b3916fe 0x46242ac1c510a9 0x46618283010316 0x1162288c54f0a21)) (q (w 0x2c12090c4230242 0x13243dd4459841a 0x22762108455113a 0x1f655b807d0c9d) (w 0x1d6441987bd02a5 0x1ef60398479024e 0x172a419c4f51199 0x17044218a6f150a))) (q (q (w 0x2a1616e895f119b 0x2c16039853d04bd 0x2b225ccc5650ce9 0x21043ec4ac988c6) (w 0x265606f89949737 0x243a5d1c1ef1731 0x151c2d4490f8742 0x16cc1d885bc9757)) (q (w 0x112c08688128b7b 0x158c404410d889a 0x204e16e85c10b96 0x14b22b5c1f30ad5) (w 0x91412581830526 0x60c3014bad86f6 0x17941bd837f16ea 0x2ebe08781eb03f6)))))) (q (q (q (q (q (w 0x159454a8a470b9d 0xe8425a8ad8948f 0x2e6c2148baa9763 0xb742e683f900ca) (w 0x5c42a44bab8fce 0xdf42e585cd019e 0x16dc181831f02fe 0x5c62e0834505c6)) (q (w 0x47c17581bd1471 0x8ac4d38a38863f 0x29dc3db454985d2 0xadc02747b78f8a) (w 0x1f160748a92809f 0x11024d3c2dd0645 0xd6a549c41b08f2 0x121443e435b90ba))) (q (q (w 0x250e23f894290fb 0xbe25d9c6ab00f9 0x2ed60798881004e 0x29ea3d2c4850f49) (w 0x2a2c4534a7b8416 0x10ec21e81569517 0x7f42b0885e8877 0x20e43f9443d8fde)) (q (w 0x217e03981271286 0x1f624a1c0dd10b1 0xbcc17c82df03fe 0x3942ab8569132a) (w 0x15a616a864e8aaf 0x4ba47dc49b11f5 0x165e0bc83a90b2e 0x15a654a8b390ad1)))) (q (q (q (w 0x20125dbc49b14e5 0x16342ca8183052e 0x2eee5d6837e9773 0xbcc07980e31765) (w 0xbc40f68baa977b 0xb7453a85cb01e6 0x79c5d54bbf8b82 0x2f062e088910b96)) (q (w 0xbc25d9c8411765 0x5525e0cbc103ea 0x1140238483112e 0x24bc4e986be9787) (w 0x27c04c8049008e 0x264a497c6930142 0x11c008880f08ea 0x2f1602580130016))) (q (q (w 0x11c18a835f0d7d 0x234235fc6930092 0x1a0c33686b30986 0x19f435f867f02be) (w 0x4c0058011178a 0x532359c6930096 0xbcc33b80dd0382 0x2c0238011176e)) (q (w 0x24bc16e80450026 0xc541a18bc291a3 0x1a4c02388d11042 0x1aec35986af0092) (w 0x264c04c80a1013e 0x2346009800b0022 0x11c1be85890fcd 0xec5194589808a))))) (q (q (q (q (w 0x1482519c69f0d4e 0xec432889050a8a 0x2c1c48787b70d46 0x1a9c01d8a850d6e) (w 0x2084349804b0d3e 0x16d404c80a1013e 0x24bc4e4867707f2 0x264c00580110026)) (q (w 0x265434580dd01d2 0x57c16e8a3305e6 0x4400585cd0b96 0x1704357801300ea) (w 0x1acc35d88d1125e 0x1a8c35f869a8d47 0x1ace1af8af48d47 0xcec34582190d1d))) (q (q (w 0x6a40f2867704b2 0xdf444880750556 0xc541a1858906f6 0x1a4c0248045008e) (w 0x2c33f86a3125e 0x19b2024c0130022 0x2c00880490d66 0x264a024c6930026)) (q (w 0x162600980110016 0x203a345c0dd05e5 0x20b2025c04b008e 0x3a4530448d891a) (w 0x72c586867e8d27 0x120c06e814f0342 0x444e4868305e6 0x114009800b008e)))) (q (q (q (w 0x1a8e02482db0b12 0x1ace022804710d1 0x291434d88550cd9 0x12c35786b300ea) (w 0x206c35186770092 0x162400580110026 0xd0c4ec866c8097 0x11d403a86af1646)) (q (w 0x4c02485890906 0x1f9a03ac00b0022 0x206c03a804b01ba 0x12e009800b0022) (w 0x1a0a03ac93f0091 0x1140238955029a 0x2c025867d0092 0x16240e280130022))) (q (q (w 0x6041be407580ea 0x1a8e3f1899d0303 0xec1a288910fce 0x1242db869f0d4e) (w 0x4c00580111036 0x1d44ab86768d5f 0x12c33e86af0d36 0x124009800b0022)) (q (w 0x1a0c241882a8097 0x11c07880e51042 0x28404f8099008a 0x120c359404581ba) (w 0x1141958676808f 0x162402482db05e6 0x1a6c00580110026 0x10242c940458096)))))))))) (q (w 0x120c24689b680eb 0x255c41080e50d06 0x19b404c80a1013e 0x4c33b82f301ba) (w 0x12416d800b0022 0x48d8b12 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14942159955973048942596),(7,8560320691077555454115),(16,663568504858214719061443706896),(20,574473397201542202150809305240),(21,19608202219155280939571775580621897732),(24,71333892167156816453861509),(27,887299847174111366),(30,11274821639),(33,64878099054599),(34,1105984),(35,8301994186211859792007),(36,1105974),(37,1523847),(39,24741763293189),(45,9740061028098951421956),(46,9740205143287027277828),(47,102261359853597),(48,7969952794534355280005),(49,69218235057809073017856133),(50,119),(53,8449545644995675234437),(58,60478038867985),(59,70125076996477583451422852),(60,999920077851025565),(62,14610384303065865404461),(65,6494033124650616791104),(69,5704548381),(75,14351918195407746891782),(83,55531041792029),(89,140203236270255),(90,66496823744058005491163273),(93,729669461565677652),(105,122060555853971),(106,77076917049169904617586839),(107,7895936133009253769302),(130,139103322153161),(131,7933059319033064849561),(133,1582191373794443236556237485244420),(134,1315882817539224526187935760129796420176756740),(135,450596),(139,10256632915856673923090),(140,688330328327437770552456183826),(141,10256777044239291965458),(142,64382199801014222205427859),(144,972895730300821651),(146,1135013217291304988),(148,7748456757111532191891),(150,1351739),(151,1787965338365960198),(152,963857191877664914),(153,534854781218009700555769921681),(158,963835197349601287),(174,109413689352324),(175,5704785945),(179,1026913082406707240),(180,842262201163104388),(184,4612037335486569078839),(187,66498890031626623264768036),(188,237587),(191,549474892626935839),(192,35738288906263),(195,8191345276105998401687),(200,9408974484765070073881),(202,10805829785),(203,35667112104275345483808790),(205,100617260679327),(217,6420228132309881241733),(220,59378997141549),(222,6235706646178032681105),(231,35738289037357),(244,59380406231075),(248,990908478737547305),(264,589329282578656984473451929763),(265,5704548377),(267,1582191373794258791633498526580740),(268,35738289020969),(269,531481385576554537),(273,10846928735012546469922),(274,10847144907794660253730),(275,10847144912193109418018),(276,68310876637340193592213667),(283,140202229817542),(285,819750800968704162),(286,1035923583082487970),(287,1035927981531652258),(289,27491079364647),(308,4501537032620585689107),(316,64681442446477639754694672),(318,1031442526463664221),(321,71333117390393272435875973),(332,102266461061291),(333,105015240040582),(335,11544125607),(336,628941851350155384352299843747),(338,17114194087),(348,35737148006417),(351,1582191376816757817121856574169094),(362,1787965338701504518),(378,1040457420286353577),(382,292180448849484069200078495783),(383,463924643527991334),(387,65289041676625739242455173),(390,6778331156),(399,77075773269958246540673171),(424,119686534117683002794442758),(429,9408807857626306183302),(434,102816619552937),(435,842273747578904726),(438,1148522920890466438),(458,55531914469381),(461,14647093138680357363716),(462,11953940561512800755716),(463,11953940565911115702276),(468,119686534126683053747314694),(473,179226167279687),(474,179227241021511),(475,653658939804252231110171492356),(477,14362935495),(478,15436677319),(479,15436792007),(495,30528992903471335689789508),(497,71335072956957909446852756),(503,1824016128436437058),(513,884815),(517,1513254010118275088),(523,48384216432659),(535,3355811875),(536,396363501956341780),(538,121504424173632),(539,8560320693827207323812),(540,8707894648615906992292),(541,8154420255612885737608),(542,827437),(543,990910679573217413),(545,1040457419346722949),(556,8560320680630114459781),(557,125356808290333),(558,1148536115768516755),(560,463922444504834121),(562,8389435443),(567,3136275277845557878804),(580,1040449724912951449),(582,1278087),(583,15168430258),(592,1148520721599053990),(603,193132549993065123368197554182),(605,23488880670),(613,17114316959),(614,35737148137504),(615,163418362162067680691423854596),(616,3691356201),(629,30529029751918534737313796),(630,207996898847158477818741964804),(633,14905446649199623692322),(638,12027736547205984059400),(639,905319193217540233),(643,531476438982516743),(648,8560320698774942449773),(650,8707903660212067082409),(660,7379400247656378327068),(661,69823915515782244624154758),(662,23575750731575332442406921),(663,7010586999660775391376),(676,77075773301490041740353689),(677,105565599039508),(678,481941791554625581),(680,1783485382601064514),(683,309517956776523187315886202886),(684,58830650449961),(687,14499595752232551202852),(692,4612037335484958220294),(693,68726255099945),(700,64878367531078),(702,1648378493627318318),(704,16040444007),(706,4095668125106314985540),(708,1835143),(715,1582191376816757835137354796605446),(716,1338772745269375909803418336673796),(717,6752301060730723270792),(733,56631425949743),(734,77072821426076394918961177),(740,6383334649110935617672),(752,2028404381750012634529708617285636),(753,1751958534398509122),(754,14499438098204019703812),(755,4353827965996116385811),(756,995403825450491986),(757,14794586003383372529668),(758,1806001729926955074),(759,14610172612439680614406),(760,15089733908562725355524),(761,123158255886519),(764,3252489),(765,3318025),(766,3350793),(768,15053020601789300105250),(769,14462598659850004201478),(770,1769972932907991106),(771,35737819144217),(772,15089787958356128956422),(773,1703885825068828578298268649308164),(774,3252501),(776,3252503),(777,3219739),(780,3350811),(782,8389435484),(786,3219749),(787,3252517),(790,3252519),(792,3350823),(793,139648782508177),(797,3350847),(798,89070240825411),(800,3252549),(802,7969961814379738636420),(803,3252551),(805,140202632290487),(806,4645231413423842996449994754637958),(807,1783483731790102594),(808,32039965692530637859733532),(809,900808995714924616),(810,68912682878179236649353232),(813,2760969),(815,104465886945443),(820,774708206148550700),(822,139648849559684),(823,1026909785281298532),(826,8389492772),(827,729668911339962396),(829,963859390498111574),(830,954852191243370580),(831,864780198695960640),(835,269896318663066720822047588356),(837,1220658),(841,55528692850693),(843,8389435437),(849,2393517471826700008973039489425414),(853,14647012056841010069508),(877,269896318663066730167896424452),(887,68725450121275),(892,567041827403446286853348728966),(929,7822320263809011974215),(940,968391031162069145),(950,9335025395928627650713),(966,139102516314181),(978,8449568162993812086937),(983,8523427186985137225864),(987,1884262),(990,7933059328928938008729),(993,121510330073116),(994,3020103685),(996,4362584109),(997,8449599696438547857609),(998,8449617713036147703897),(999,123159665246297),(1000,23488880663),(1001,35737819275309),(1002,8389492795),(1003,139104060448981),(1004,262466865186185459019685085188),(1005,864796144299327633),(1006,450580),(1007,69218235075823471862808709),(1008,14647012050793696116740),(1009,19607695129204326473507139497977094150),(1010,15168135315),(1011,483348),(1012,6778363924),(1013,887291046114533458),(1014,1013416030708703366),(1015,6778404909),(1016,3355811881),(1017,869290396399902854),(1018,8412616112100734443564),(1019,70126147164364328548991108),(1020,4058747615362071183382),(1021,990910679572750483),(1022,15905824890),(1023,999917878962200774),(1024,117661167190105),(1025,15168348338),(1026,24482445096286304323436550),(1027,100617327526020),(1028,2535494342074613157980039253737478),(1029,77076031605454366693408922),(1030,1071983720276500646),(1031,972895731307823254),(1032,1139534415213011092),(1033,37781809852305974095208454),(1034,262466865186185465617560240134),(1035,125908175700131),(1036,1026909235994984512),(1038,7859114700806403817619),(1039,567045152502920110435027959940),(1040,954858789118541908),(1041,653654103178505948025053118473),(1042,1026906485336940572),(1043,68726725189661),(1044,454911396825079828),(1046,120960776315028),(1047,869292046204256390),(1048,8560158545546373832840),(1049,1062976521021759652),(1050,824256599149428880),(1051,124258908332195),(1052,869295345141883030),(1053,55531041865733),(1054,3691282452),(1055,8560320698775009566884),(1056,696339),(1057,8389361723),(1058,842270998262923327),(1059,1008908583326720063),(1060,8523368657784919367830),(1061,250087464424306700605670424582),(1062,1139537714687090857),(1063,1062977070912282820),(1064,68916889258322026468884680),(1065,102816350781572),(1067,1040457421158686884),(1068,139102718173332),(1069,1044931881915932808),(1070,1148524020670529670),(1071,64987179264699294119305350),(1072,30528254934618199046725638),(1073,1022438076189417620),(1074,842273747377660054),(1075,140200283398294),(1077,9335025397028340605076),(1078,1139528917520195737),(1079,105785363044246049708556310),(1080,140202833797310),(1081,3959717908),(1082,140202833535135),(1083,549474892626976794),(1084,120960373481631),(1085,8707908163813708046537),(1086,69218862391229365362040966),(1087,8389361715),(1088,48384216432660),(1089,783714856385847430),(1090,1044961020785565733),(1091,4353854988144777797654),(1092,860289793879400594),(1093,128107467563177),(1094,1724168240717330734747493656076294),(1095,59380540940324),(1096,483364),(1097,116558433812547),(1098,8449581680390569140357),(1099,10805059646),(1100,69822587350213885338714246),(1101,1787965338365771780),(1102,14497276102),(1103,11207688247),(1104,8560320698775009304709),(1105,124259244089522),(1106,1040457422299799716),(1107,139102516707476),(1108,4353927053985890951215),(1109,8389607525),(1110,193137688850243785514731831302),(1111,869299193029795985),(1112,68726725320740),(1113,1787965338969907206),(1114,8523427183136846692498),(1115,8389091373),(1116,56629010030633),(1117,999917878961954963),(1118,968374537145335961),(1119,9371423412789482602512),(1120,3959791657),(1121,8560320698774203957381),(1122,6778478633),(1123,328785314464317460),(1124,53198971810228306418278551),(1125,118477608307068424572575750),(1126,37782658483605305121267740),(1127,968378385771675801),(1129,4362444832),(1130,3726638666390345908244),(1131,56631627194404),(1132,486444290798067748),(1133,10625689396170474094616),(1134,486445391383535689),(1135,35738288889881),(1136,60479918055469),(1137,118209782268051),(1138,463906499706937385),(1139,50583374045204),(1140,1040435979809603753),(1141,887257510003130376),(1142,531485236082286662),(1143,68726255534148),(1144,869292046472691846),(1145,122060086157466),(1146,391847256133091353),(1147,7969754636150751002769),(1148,91812442480648),(1149,562998337637425172),(1150,37782658456577108273766406),(1151,55529028526100),(1152,563000536862466068),(1153,328789163828887577),(1154,31133492661725849324666884),(1155,8523364146487770816665),(1156,423386199433338905),(1157,972894630655189140),(1158,972864940955304072),(1160,139103120826522),(1161,7248584771),(1162,64874877337622),(1163,55528558764040),(1164,1837526927318548546),(1165,8781690634858845773990),(1166,7859218299540953260168),(1167,88859811120687052333850632),(1168,127007687401635),(1169,63777589240665081897476166),(1170,9408839341584025010214),(1171,14351864145614343290884),(1172,8389361684),(1173,8560194570494699421841),(1174,1040434329870999715),(1176,119686534126683053747281926),(1177,9408884439714182324393),(1178,4353827965997123420182),(1179,563000536862466116),(1180,62870636635070971071570060),(1181,8389304349),(1182,125355869667365),(1183,1220663),(1184,531485236082286630),(1185,139102718173205),(1186,1148522920622030982),(1187,57732960187655974944956552),(1188,235232183916060715549525737478),(1189,855784545655709849),(1190,954853841182040210),(1191,1148541614467588283),(1192,57430728741759516167766150),(1193,15033876500),(1194,5704704025),(1195,5704704029),(1196,774704903519395884),(1197,50583374045252),(1198,6778445865),(1199,5704663065),(1200,125355869315179),(1201,1134996176338190460),(1202,5571448183400665096262),(1203,752184158818066482),(1204,972865490711117847),(1205,8523395679932774949014),(1206,68725181227028),(1207,5704663069),(1208,16039673904),(1209,35737349365777),(1210,5704736797),(1211,7969898756287098986644),(1212,68725181227033),(1213,106115691372688),(1214,8191327264457341984921),(1215,8449410519962276364451),(1216,58337423101966889293914246),(1217,53501203269633363779174548),(1218,1513269952768245776),(1219,117657945448533),(1220,1148548761762881719),(1221,140203706007647),(1222,779215655408902277),(1223,4353823444802960932889),(1224,1787965338701430790),(1225,123156175143044),(1226,204819),(1227,1393944955634461136174751586080719697363386372),(1228,631417430230437543553942159494),(1229,4161200166),(1230,4161200150),(1231,1026913084486492188),(1232,990909029164671124),(1233,14610384315710249123869),(1234,62870636635070970534658181),(1235,67074169061402),(1236,1787965339372404740),(1237,9408879933364970578089),(1238,123158725328985),(1239,139651399745625),(1240,123159664853081),(1241,534855083154316699033710788742),(1242,6899906537418279641241),(1244,534840575527900425226289602610),(1245,309517955927918916181304786950),(1246,67701543152012896275398660),(1247,564568359457298929049158156292),(1248,454889953663721480),(1249,486445391383207977),(1250,7121204404911619604625),(1251,4362584105),(1252,3959660569),(1253,328789163828871193),(1254,16980344941),(1255,896264709727658052),(1256,70126220964783244494577712),(1257,1148520721598955670),(1258,1008892082800304153),(1259,1040457421158719657),(1261,7084324383576845262873),(1262,48380189507591),(1263,855784546461073431),(1264,140194980831277),(1265,792726454156722215),(1266,463926292795432998),(1267,5704736793),(1268,7895737939986670592079),(1269,26391030816776),(1270,67078128689202),(1271,1744450650320982405170890815881220),(1272,35738087710761),(1273,35738087579673),(1274,4362412064),(1275,647216),(1276,48380659310599),(1277,328785315336847385),(1278,1771072098454263242773),(1279,26391030841349),(1280,3246919713490326421521),(1281,959382182840967301),(1282,105564659392553),(1283,51682885672982),(1284,9408852908468738793632),(1285,35737148039193),(1286,1148524020133937302),(1287,761197407736316041),(1288,4058747615362071207958),(1289,1135023666813403260),(1290,842273746974982288),(1291,140200484675759),(1292,19607695129203419520865495694713159684),(1293,15168364722),(1294,4612217497064990793778),(1295,1062976521022021796),(1296,100063477383175),(1297,116561655046169),(1298,3246955758233149841433),(1299,11879170156),(1300,2028404381750012643538557139468292),(1301,35736879570961),(1302,8264618768366909505552),(1303,262469585527588075253608267780),(1304,139100770631708),(1306,15053106181175859757101),(1307,35736879603737),(1308,9408663734191557648528),(1309,6778445869),(1310,8560320691625230835845),(1311,3136275277845490769940),(1312,13503494099596355174446),(1313,15052993565896005427204),(1315,37782031267278602954448924),(1316,531473140380360726),(1317,9408370958979327320134),(1318,1022435876964696212),(1319,3431490758462818295878),(1320,7969817686545936883848),(1321,70126147119328882098208916),(1322,1764762774112797123438590556241924),(1323,7084410014100092207265),(1324,262473816583466763872196771846),(1325,267409557292726604991842942982),(1326,66498890031626627358892166),(1327,1135009372893569078),(1329,7859258841836089974932),(1330,12483739699),(1331,990910679572963476),(1332,1040457421292904614),(1333,531481387455619119),(1334,4362338321),(1335,8389484645),(1336,16980476117),(1337,50583374045213),(1338,55531042054164),(1339,17114644705),(1340,328787514561429529),(1341,9335083949869669654697),(1342,14647012054643262038022),(1343,11990680904179520684036),(1344,1787965338701471750),(1345,267426180096533282437833359366),(1346,37782658456577109817262105),(1347,309508586679029926510362607622),(1348,990910679707459780),(1349,9335011849388772073570),(1350,990910679573217301),(1351,3800425643785501351944),(1352,54429986775078),(1353,990910129816936596),(1354,1024107),(1355,5704622085),(1356,55528558764070),(1357,14647097636780614238214),(1358,65289410742128095838478472),(1359,819747494782410789),(1360,7248584740),(1361,1582191371073917402551153833590788),(1362,1787965338365927430),(1363,7969952822020266737714),(1364,68726725320772),(1365,8389304397),(1366,8117540287062857719961),(1367,8389492787),(1368,35667112104275346490728470),(1369,15168061595),(1370,26307452958),(1371,8389484589),(1372,3355762723),(1373,3691225113),(1374,4362313745),(1375,454911396825079837),(1376,1148539963321016431),(1377,6752287546632903573640),(1378,14647169694374115295238),(1379,6778552356),(1380,51682885673030),(1381,8523427179288354660498),(1382,116558433329173),(1383,1044928033423917201),(1384,396351403905458196),(1385,972865490711134341),(1386,127005875265686),(1387,396356901530705925),(1388,8117526769666905841817),(1389,106115422937254),(1390,954868685662224433),(1391,963875884916981809),(1392,131398887931952),(1393,1031434827398979717),(1394,8560081978854747472005),(1395,1044930232648343685),(1396,8560329682332482404521),(1397,1148518522240229545),(1398,70124781871093701105991844),(1399,1139496471524376604),(1400,17114579007),(1401,1148541614467260566),(1403,1148520721599053993),(1404,59380540940333),(1405,6913040429),(1406,76471642095248349860167700),(1407,140203705983159),(1408,963835197349601359),(1409,17114521663),(1410,8523301078498788278425),(1411,1040457421293019305),(1412,60480387555345),(1413,4362280977),(1415,8449581680390569533588),(1416,463926292661215268),(1417,999920077649698973),(1418,1148548759414038623),(1419,16040902827),(1420,14647012054643261980678),(1421,9297978736455878959163),(1422,2068969203979851894350259825983492),(1423,139103254585402),(1424,8389435428),(1425,47832917008409),(1426,123156577132593),(1427,995412078767349824),(1428,9408879909721712230534),(1429,9408663734191960432790),(1430,4353679326865300561939),(1431,463897153052680200),(1432,3020234772),(1433,824256599484997779),(1434,262466865186185462869250949126),(1435,531458844850053158),(1436,8389238813),(1437,6778478637),(1438,35667112131297494145056841),(1439,309508586679029926511235014662),(1440,58337054131051667529572416),(1441,15089733908563195240454),(1442,23576377979422282990419977),(1443,2287662005008273268762),(1444,60476360892425),(1445,968378386040152217),(1446,35738087776304),(1447,35738087776301),(1448,102816619479190),(1449,9298203974170400096420),(1450,8449599696438547783828),(1451,119988322760644801400455172),(1452,139103254585388),(1453,8523427203480563409065),(1454,1148557007630540954),(1455,140200283398313),(1456,4362559535),(1457,1031445275377049801),(1458,140200283398255),(1459,8560329690579557867689),(1460,69823915592343439161884818),(1461,842259452181970968),(1462,16980353052),(1463,8449599696438547423365),(1464,792726454291169289),(1465,17114521790),(1466,4362526767),(1467,4612235503766650503196),(1468,26391299301414),(1469,12961311711838438203660238713279086598),(1470,12483739684),(1471,309508586310090530989908664326),(1472,972894627433259077),(1473,1148536666665402566),(1474,1148536666665427142),(1475,1139527265567801372),(1476,954831296360972316),(1477,9408979012007083901081),(1478,999920077649633427),(1479,139652338999399),(1480,887257510472917000),(1481,37781809852305973625200646),(1482,7822243744401822089300),(1483,1139532215987372060),(1484,8388976676),(1485,262468980880201814505112518660),(1486,941300705531559944),(1487,8707894651364685750405),(1488,124258908332215),(1489,8388976681),(1490,69822587350213336656715910),(1491,702645114888167556),(1492,1040435979809530006),(1493,20771662158007577133782763191480139780),(1494,193138292944160159062615621656),(1495,1582191376817089890047526757859334),(1496,9335083942723179487385),(1497,37782068160766750171906052),(1498,5906276357),(1499,68725315903517),(1500,32643321635539201055457286),(1501,23576451775410175666782232),(1502,37782068160766750507769862),(1503,309515538334588151549605142534),(1504,309510702373001225107788865542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ecc34180471041 0x1a9c01d86bb0322 0x28404f80990d3e 0xccc024868f05f6) (w 0x374011866d065e 0x11424682f305e2 0x442c482db0096 0x2e02480130016)) (q (w 0xef2008c51d0a85 0x14742a040138a3a 0x11628e83be8077 0x1eda023c4f50f6d) (w 0x14d43db40498a62 0x26629987b68097 0x8fa04fc5370f6d 0x147411e40a18a3a))) (q (q (w 0x8fe29c87b6847b 0x1eda1dec53d0f6d 0x8cc3db43bf8a76 0x123627c87b68467) (w 0x1eda27ac57f0f6d 0x8b43db43b98772 0x8c611887b6845b 0x1eda11cc2390f6d)) (q (w 0x22943db44f99092 0x145628a87b68a63 0x1eda299c9330f6d 0x287c3db453593a2) (w 0x14e644c87b68a6f 0x1eda29dc84f0f6d 0x2b2c3db40b38166 0x150653487b68a7b)))) (q (q (q (w 0x1eda2a1c92d0f6d 0x24843db457f96d2 0x1a0e45a87b68b13 0x1eda347c96b0f6d) (w 0x110c3db469b9236 0x14ae29587b68887 0x1eda34fc9070f6d 0x2d6c3db46a793ae)) (q (w 0x1ace5d487b68d5f 0x1eda35bcae90f6d 0x20343db42f585ea 0x122624487b68d77) (w 0x1eda35fcba50f6d 0x1ebc3db480d95aa 0x206e42b87b68f5f 0x1eda410c84d0f6d))) (q (q (w 0x23a43db482b960e 0x21365b387b69093 0x1eda427cb290f6d 0x20cc3db4855960a) (w 0x84610887b69067 0x2c5a3dbc9ab0f6d 0x147453b48578a3a 0x5e00580168a3b)) (q (w 0x265a434c2330095 0x173c178869303da 0x29bc4ca869710fe 0x226601f89ee8d27) (w 0x27cc5bd8347039d 0xb7417881eb05e6 0x22962e08a34839f 0x1aaa0e7c2b9039d))))) (q (q (q (q (w 0x1f744d181fb01c2 0x2c05142b9821e 0x207e005881e8147 0x25423f6c00b0fd9) (w 0x2c42e48b58016 0xdb6005836c90bb 0xa6a468c00b1289 0x2c429429b8016)) (q (w 0x23a600588f090a7 0x14e20b4c00b02d1 0x2c4cc45398016 0x201e005880691e3) (w 0x20ba483c00b1301 0x2c295482f8016 0x243e00589b28a57 0x1afa3f9c00b0fe5))) (q (q (w 0x2c37c46bf8016 0x246e0058a5c8df3 0x1932427c00b109d 0x2c01b464d8016) (w 0x220e0058882806f 0x21f21adc00b06b5 0x2c42f487d8016 0x217e16989388017)) (q (w 0x8a6176826f0451 0x9be15f82d50751 0x1bd2176c3310ea9 0x1d543f380f10676) (w 0x1f8a490c7a10662 0x1f9c17641818302 0x1f8e2bd88a885db 0x1f9c17988ad0b4a)))) (q (q (q (w 0x60c07889570356 0x19415d837f0f92 0x22a419986f49153 0x24b635887a10f2e) (w 0x224407981eb0fb1 0x159c49687550fce 0x60c4548a830aaa 0xaec3e4884106fe)) (q (w 0x1dec3cb89210e52 0x15563d0815f0d62 0x6cc490c1230145 0x1cfc42386a2925b) (w 0x194358877b0f2e 0x24be11988548d47 0x24ce1bf81ef1759 0x1c444248333108d))) (q (q (w 0xd0c3cb816d1266 0x1c4249cc7c90576 0x255c598873f1092 0x57c49c86f501e2) (w 0x165249cc7c90686 0x249c2a7861b11b6 0x3c40f281eb1066 0xbcc178871101e6)) (q (w 0x60c49c82d90fe2 0x1dec3e4837f1082 0x236e15d815f0d62 0x2de244fc343113d) (w 0x195c4c24939856e 0xcb444887548caf 0x1ca24a8c7b9128b 0x1ee44a881ef066e)))))) (q (q (q (q (q (w 0x25ae4bd838292a3 0x52412c81e505ed 0xbde3f98839045e 0x3c417b85f30705) (w 0xb7419c86f50f42 0x1cfa17bc32d0eaa 0xce437a82f712ae 0xd8c26542f78f42)) (q (w 0x1c4417b882f0f76 0xbde3dc86d712a2 0x17ce16e832d0ea9 0xbdc3d087b912be) (w 0x7bc176872885ef 0x1ca2176c7b905f2 0x1bd416e833b0fe2 0x1bd458f87a101e2))) (q (q (w 0x1ee43d082ed01e2 0x1ca42aa88da85db 0x1ee22aac7a10676 0x1ee42aa85730676) (w 0x3c437a82f70ed2 0x12b42e942f78f42 0x1e8407886f5095b 0x1d5217bc7b905ee)) (q (w 0x254c16c82dd15ee 0xbb438882f705e6 0xaec2c642ed8f76 0x2bfc39482f78aee) (w 0x1f7439f87bb0662 0x2a2a2aac7e70eaa 0x1ca42b887b509d2 0x155406e87bb13c2)))) (q (q (q (w 0xa4413b45558a9e 0x6ac0ba85e50c06 0xb8419986f501de 0xbe4178875505be) (w 0x1ac43bd87971122 0x42450841758306 0x15ec43387ab0f9e 0x1e5c39f88ad1696)) (q (w 0x1d543c483430d62 0x1f740708bae8523 0x3844de48db8576 0xa443f3834712a3) (w 0x6ac36b887d11b6 0x1ac43bd87970352 0x2a8c25b42918306 0x236e358877b0f2e))) (q (q (w 0x1e243d587cf151d 0x2c436b8bb110da 0xd1c46d81ad0152 0xa4437a83330eaa) (w 0x5d40f281fb03d6 0x1f243da837f0306 0x26fa0bac43d0576 0x6941be4291868e)) (q (w 0x2d1c4de47cf8692 0xdec1be82b302de 0x21b63e78023157a 0x15dc0e981d90a45) (w 0xd1c2ec89bd11b7 0x8c070886d0686 0xb743f388910f76 0x21b60328abd0eaa))))) (q (q (q (q (w 0xcc439481750f75 0x12d42e9417590da 0xaec198872890db 0x6943e7837f0eaa) (w 0x155443686f502ea 0x1ca44f087ba82eb 0x1556538854f0662 0x2af43e7829105e1)) (q (w 0x1f9c43080e101de 0x1ac43bd87970f6a 0x7ac4a8429185ba 0xbc43f3834703f6) (w 0xb7455e87c90f9e 0x1d5414888210e52 0xbda148c1750aaa 0x20cc35d87290a9e))) (q (q (w 0x10f45ac42f79042 0x1a8c11982f70f6a 0xb7417887e703ca 0x5d414886f50eaa) (w 0x1ee414886f50666 0x29ac1bd417585da 0x1943e7884b068e 0x6c4de429189d2)) (q (w 0x60c16f82e10152 0x24e417c824b0526 0x7bc3e484cd0fe2 0x1bd44f8826e85ef) (w 0x1e5c198833b0eaa 0xdfc0c186b10ef6 0x2c9417b8729138e 0x5d63dc81750e22)))) (q (q (q (w 0x9be3de80130eb1 0x1da217bc3390de9 0x15563dc8175066e 0x1a8e24682e90b61) (w 0x19323acc7f302a9 0x25ec45a464d890a 0x1abc20f868290db 0x22242ed46838466)) (q (w 0x1da2264c4c916ba 0x222639481ef128a 0x229c06e85f305e5 0x17cc3b448b58742) (w 0x143440385b08be7 0xbcc06e88a7074e 0xbda4a2c573083a 0xbde36b87dd01ca))) (q (q (w 0x217642e84cb0145 0x2cc04487f310be 0x217e3b487bb0672 0xf242f384070fb1) (w 0x1eac42f83b10af2 0x229c549838d074e 0x7ec0f587dd01ba 0x1ac43bd879705e2)) (q (w 0x103c3c484a900ca 0x15cc45a85f305ee 0x1da444487110e52 0x1eec19684c8881f) (w 0x117c3e6876d0ff6 0x251439f82f7081e 0x15cc20e84a90be6 0x155425485d30ed2))))))) (q (q (q (q (q (q (w 0x5d63dc82ed02ea 0x482176c0470b61 0x123440141218772 0x294c21b844485ef) (w 0x2e8c388440f8742 0x173a21bc1750e52 0xae413d802107f6 0x89404682af051e)) (q (w 0x24493862f0bfe 0x1e5c3bd86b10192 0x7ac17981750aca 0x43c12082db03f6) (w 0x165415e802a8043 0x2ecc2e783f10c16 0xae42df80c90fb2 0xc0c2b285cb05e6))) (q (q (w 0x266c10f806505b6 0x10dc010810f03f6 0x1dec35883031336 0x5d439480650f2e) (w 0x20141bf402185b6 0x17645c985770b22 0x5d43cb877b0d62 0xaec1a6834b0f76)) (q (w 0x5d409a85650686 0x1bd419587548057 0x1da42e582b90b82 0x1e5c3bd86b10056) (w 0x5d439485650042 0x17142ba88328057 0x1a5c3da8ba30e22 0xf22157c1750e52)))) (q (q (q (w 0x1eac5b18789135a 0x63c182851f08a6 0xd4c24b858b0316 0x16ec2e783f507e2) (w 0x16fc3dd87d90322 0x172c452859d0b3e 0x1e842f88637055e 0x22cc0f281fb03d6)) (q (w 0x1ed4087895f132a 0x1e5c3bd86b10d2e 0xb6c17d80650b8a 0x5d439485650042) (w 0x1da2010c02b0dae 0x193c19583f10372 0x173c3ea86f50eaa 0x159445989a3156e))) (q (q (w 0x1ca43cb877b0d62 0x1282015c6d702ea 0x22bc3b442af85ce 0xb9c1b489e11472) (w 0x15942e585c10eaa 0x1ca40ba8ba30e22 0x1eec010873f0056 0xae2e088aa8043)) (q (w 0x287215ec1c711ed 0x14fc461435385c6 0x10de42b85de87f7 0xe6a229c22d10a9) (w 0x2ce44d180270936 0x167428185050b9e 0x155c2e5439b8b96 0x126e07282f30b42))))) (q (q (q (q (w 0x24a44d8827d1359 0x9f60ba81350282 0xdf424e818b150d 0x1ed413e892906fe) (w 0x1ac43bd87970936 0x5d44ea86f501ca 0x28b213ec15f0f42 0x27cc3ea83470ac6)) (q (w 0x1e5c3bd86b11026 0x126e0ba8a951616 0x1d5224ec1d5134d 0x8424d84c9865e) (w 0xfd4276427d84fa 0x167428189950d26 0x2c842e581ff03da 0x8224dc55d02be))) (q (q (w 0x22ac0ba4555865e 0x16461758b328aaf 0x2332096c12d0ea9 0xa9405045f3977e) (w 0x16b427b87bb1472 0x1b4050c8330a26 0x2cda12dc25b04c6 0xa963aa873f108e)) (q (w 0x14644c988570061 0x23442d682eb0bb2 0x1eec2a480211472 0x5fc1a38a2c8063) (w 0xc405282dd1026 0x1dec3588215054a 0xfe42a7812d0f2e 0x1ed454a85cd0b96)))) (q (q (q (w 0x1b5c3aa85c10aae 0xa962d9817504fa 0x1cfc42382e31011 0xa9412c806d0062) (w 0x1dec358825b077e 0xfe42a7812d0f2e 0x155c3da85cd0b96 0x9f436b87550b82)) (q (w 0x94c050403182ea 0x1cfc1a18123062a 0x1b5c3aa8b4d06f6 0x28c155812d04fa) (w 0xc401082cf058e 0x172c2a785570f6a 0xc60ba87550b82 0xc0a050c11f10cd))) (q (q (w 0x19408782f30302 0x2b1433a412d85b6 0x2d7c39f41818aba 0x1dec35886f51726) (w 0x1eec0ba80310f2e 0xc60108031065e 0xc43b483350041 0x1da4194802084b7)) (q (w 0x127410040318062 0x22443f380ef02e6 0x173432786270b82 0x172c2ae85630aa6) (w 0x8413a87970ef6 0xc43aa85c10482 0xc60ba825b0dea 0x1fcc11788c91071)))))) (q (q (q (q (q (w 0x96e036896a82e7 0x9f616782c70145 0xa96078896d02e9 0x1ac424ec2dd1781) (w 0xc438887970ef6 0x1e822abc1750f42 0x155c26442a5854a 0x8615286f50042)) (q (w 0x264458c80f31135 0x2aac54a8b34854b 0x1bd2264c841021e 0x1ac42aa85578ad2) (w 0x1c440ba87970ef6 0x1ac42ab45558062 0xc438887970ef6 0x109c5bb403182ea))) (q (q (w 0xc401085c102da 0x15543aa877b0f2e 0xebc025402182ea 0x15740fb86748063) (w 0xe84242881e82eb 0x155e2338b3c8aab 0x8022ffc8750041 0x18de3ee82f10046)) (q (w 0x1476010851d0f39 0xf3a33aca7f073d 0x27da349c47300b2 0x1ce416d83050486) (w 0x130c22b8109024e 0x90e03287950836 0x11b401087930f3a 0x1a4c368845f08ce)))) (q (q (q (w 0x19d2358c3fd07fe 0x106417881f703ce 0x120c121844b0b4e 0xffc213879d0042) (w 0x1dd41f486a50802 0x267439c424380ca 0xd0c5798109024e 0x2c04010879d10e2)) (q (w 0xf2402982430f26 0x1a4c36886b1079e 0x14e1ff83fd00ca 0xe341c985150f31) (w 0xffc1fe846d0792 0xf3e10588328487 0x20441e484670f29 0x1f9c44880dd0a02))) (q (q (w 0x15743cd83310e9e 0x90c3c983cf0f32 0x27dc2a782bb0e46 0x14741ff83fd0806) (w 0x90e01080530e16 0x157439183370f35 0x1f5c3cd43fd8ac2 0x1e641e787230aca)) (q (w 0x1c2c28e840307fa 0x90c3b1802100a6 0xff42a7840287fb 0x1e744a7874e87fb) (w 0x19407689e90fce 0x90c3b180210802 0x112e1fe879308da 0x100c5a085650e45))))) (q (q (q (q (w 0xff43c980530e16 0x8422586d10396 0x2c02029c2430ec6 0x72c23680651716) (w 0xff43c9844b0da2 0x84029879b0f3a 0x12a029c2430ec6 0x1294010404b8772)) (q (w 0x1e4c08280208487 0x2c02082c0530f06 0x12944788a0908be 0x1943ce80b30fda) (w 0x14c3c18021020a 0x120401043fd8a3a 0x7160e280208897 0x82240c4af0041))) (q (q (w 0x12cc01044838906 0x70e0e18020894b 0x820e0c1c10041 0x130c01044af8962) (w 0x12ce25f80208963 0x8225fc4c10041 0x131401044c1898e 0x131626980208987)) (q (w 0x82206c40d0041 0x135401044c789b2 0x121e243802089a7 0x8223dc47b0041) (w 0x11d4010447d88fa 0x135626b802088eb 0x820e5c1cb0041 0x129c01044a38946)))) (q (q (q (w 0x12f625e8020894f 0x820ddc1bb0041 0x73401041b5836a 0x7260e48020839b) (w 0x8226bc4e50041 0x137c01044d989b6 0x137e270802089b7 0x8226ec4dd0041)) (q (w 0x12045cb402189c6 0x1e6255807889c3 0x202a090c47f0241 0x16e459e44ab86d2) (w 0x1396020859889c7 0x2d02280c5b90aad 0x11a42de459986ee 0xe6e2ae839a8b7b))) (q (q (w 0xffe20083ff1591 0x25f2200c3b91705 0x11fc44e46758962 0xffc36882790772) (w 0xff43b1810502be 0xfa404a8093011e 0xb044e5410587da 0x11fe029878287fb)) (q (w 0x1602082c51d020a 0x30426c46938552 0x11c43d40c189b6 0x157432a86a5847e) (w 0x254049808f0a9e 0x4143cd83ed07d2 0x100c02987830a3a 0x41620d885080a7)))))))) (q (q (q (q (q (q (q (w 0x14e02983ff0f25 0x9e41dc847b046d 0x25404983e900a6 0x11fc3ce83ed011e) (w 0x23e23d845480a7 0x82029c51d00a5 0x1be2049c40d039a 0x57c38e4095890e)) (q (w 0x23e418942378d8a 0x50c0a38109015e 0x10341f0405580aa 0x1bc44af86c0815f) (w 0x1d4407886e684f3 0xfb6566827887d3 0x1aea1ffc1a109ad 0x238c1dd44038466))) (q (q (w 0x136a22ac82b0466 0xb741f4447f8396 0x22b21f4c2f105f2 0x14c085451d80a6) (w 0x195602989048217 0x17ba358c0531375 0x14c32745ef80a6 0x85e02982168c9f)) (q (w 0x180a04bc053012d 0x14c304460380a6 0x1b4602989188c13 0x17b2302c0530c09) (w 0x14c2f145ed80a6 0xfbe02983ee8bc7 0x19422afc0530abd 0x14c40a465180a6)))) (q (q (q (w 0x1bd60298a188daf 0x29521a8c05306a1 0x14c517470b80a6 0x1c8e0298aa28e23) (w 0x23f2394c053150d 0x14c52c473980a6 0x12de02984b68e7f 0x13aa1d4c0530751)) (q (w 0x14c15f44eb80a6 0x1d3e029884a857f 0x2522296c0530a59 0x14c498475580a6) (w 0x1da602988ca8ec7 0x1f623bac05310c1 0x14c59f477b80a6 0x1e260298b7e8f07))) (q (q (w 0x2a123c9c0531689 0x14c2a8479580a6 0x1f6029807c8aa3 0x2eea3cbc0531735) (w 0x14c15c479980a6 0x1e6e0298a468573 0x22920e7c053039d 0x14c5d5479d80a6)) (q (w 0x5c602981708f43 0x2e4a2cbc0530b2d 0x14c45447ab80a6 0x1ee602989328f6b) (w 0x2ef2148c0530521 0x14c1cd47bb80a6 0x126e029849a8737 0x4b22f9c0530be5))))) (q (q (q (q (w 0x14c24e412d80a6 0x132602984c8893b 0x122029c0530ad1 0x1f842f745698aee) (w 0x1e6c14b87888f9b 0xdfc0c185650b1a 0x1f66320864e8faf 0x4243d98b8f1561)) (q (w 0x1f2a3f6c311119e 0x2b62404c41d0946 0x25fa405c3a1095e 0x13cc13448118456) (w 0x26444d483ef0ef6 0x972134c0650c9e 0x73405144f380e2 0x1f543a848138376))) (q (q (w 0x1e241a38782902b 0x6844fa47898f9e 0x211e3ea87a6903f 0x28a425c2430ba5) (w 0x1f5c1bd41c38386 0x1e2454a865090a3 0x1ddc3ea884307f2 0x1c923c4c7510d52)) (q (w 0x174c2a7857113c2 0x1ddc1488b8690af 0x1c943c487a70d52 0x217e3a8889103fa) (w 0x1c9442f8abd170d 0x1e243d3889103fa 0x138442b485f8ea2 0xd1c3e648578f4e)))) (q (q (q (w 0x17623e6c7c903d6 0xd1c30185e511b6 0x19435487770686 0xea45ab831a90c3) (w 0xdec1be82b302de 0x2af4430416f8046 0x215c07087cf02de 0x8c3c4885f0f46)) (q (w 0x1ddc17988910f52 0x1e263a882dd0d52 0x148242bc3450259 0x47c3d7485f8762) (w 0x8c3f0452b8a56 0x265414381d50ec6 0xdec1be88910fce 0x17ba3d7c2dd063a))) (q (q (w 0x2186562876314da 0x210c438c5630ca1 0x21ee54a88758faa 0x1ddc4e481cf1712) (w 0x1ddc09648898d52 0x2e5451c489b8d52 0x152412c806d00ce 0x79444d873b0466)) (q (w 0x226e1bd88910556 0x213c4c68b3b0e49 0xbd4091867d0f46 0x2124359865f05d6) (w 0xd0c1a2873b0466 0x213e44486d31136 0x22262f782d5096d 0x16a244dc6a90eee)))))) (q (q (q (q (q (w 0x2a5406686310c02 0x2e24305891f0b82 0x1ddc44d8abd0152 0x27c43f3837f0d52) (w 0xd2416e87f1169a 0x79c0fa82c106f6 0x1c3403288c51122 0x6b4391489b909e)) (q (w 0xd240fa81e71136 0xdfc4f8837b1122 0x1ea4427870d0582 0x1d4435487770f12) (w 0xba4175866c8f13 0x226e0fe8ac6909f 0x227607e80f70cd9 0xbe2452c8411535))) (q (q (w 0x21b2454c027004a 0x4a4051486d909e 0x4a608f80f7037a 0x1dc2456cb4f0ee1) (w 0x2432459c6fd0f56 0x161446e48b58906 0xec427483930a42 0x230e1a288de8b0b)) (q (w 0x165c1d885e70c15 0x1ecc1dd84671056 0x1e4403287810d7a 0x232408388ce9193) (w 0x7940fd81eb10fa 0x22441a183470dbe 0xdfc0d0837b039e 0x109c3c086bd0fce)))) (q (q (q (w 0x74c17f41078576 0x1e4430185e503b2 0x9bc43e83470f66 0x2af407086df02de) (w 0x8c37e89c90f9e 0x208410588910676 0xb743f381070e5e 0x23aa083c7810d7a)) (q (w 0x111c23383b1009a 0x9bc24187b302ae 0x39436f887d0f22 0x120406e83330dfa) (w 0x18e43f18354809b 0xb7c17081fb0bd6 0x1af417982f90b4a 0x1b7a0b7c0650f02))) (q (q (w 0x1bf433680e5023a 0x1341998205041a 0x60c0d0884902de 0xaec3e4837f0686) (w 0x1d7417383310e5e 0x217a026c2fb020e 0x172c083c5470a8a 0x14f4576411d8b7e)) (q (w 0x66c20f829d04fa 0x100c1df868305ea 0x20fa0b7c2330d5e 0x1cfc276429d8a7e) (w 0x173c41380e107ea 0x16742df82f30a06 0x7fc276c5cb0b42 0x151e2ae8b2103da))))) (q (q (q (q (w 0x19448a45eb8d7a 0x1a0e2be858e8c73 0xc1241fc23315b5 0x12bc556485f93c6) (w 0xe341c987a90906 0x2326023851290fb 0x1f2a1fdc20d07f5 0xb2c3f948cb890a)) (q (w 0x1b245b586c08597 0x236e2438976919b 0x1fee24184810ff5 0x18e2471c7e10751) (w 0x1a3c10a88eb8212 0x8b4025468f8096 0x157427648f1891a 0xafe1d482be89db))) (q (q (w 0x120c465841109b1 0x232e20684d689b3 0x860e4840d0041 0x12c401088d116e5) (w 0x23e60e480a291ef 0x23f625983690bb5 0x1f2482c2750679 0x107c00b407d914a)) (q (w 0x7fc0f684ec914b 0x11429544ed8e72 0x1ce603987bd0f4a 0x5bc11583b11245) (w 0x7240ca80a28f4b 0x202622588088f7b 0x245610683a707c5 0x103a48cc2050539)))) (q (q (q (w 0x11d45c2440f8a7e 0x24c613a85729247 0x55a499c4bd08ad 0x96a05ec411017a) (w 0x252612c894582e6 0x253e35f81cb0705 0xd7c2c1495192f6 0x274119869b129e)) (q (w 0x5a4a7c5ad12a2 0x253c093814d0066 0x25440e382eb05d2 0x1f1c2ae8504929f) (w 0x1d5c45b872a92a7 0x14ac41f89530f7e 0x139c2b984c70ba6 0x55c29582330d36))) (q (q (w 0x8244d28583038e 0x1afc00b8033005e 0x25440e3809d03ca 0x21241af8313023e) (w 0xbe119894f117a 0x80c24685830421 0x212445e835f005e 0x2742958233129e)) (q (w 0x1adc29c402f92a2 0x1afc017806d04ae 0xbe11986bf1292 0x71e4a28251120d) (w 0x1cba108c2d310d9 0xd428b87c115f6 0xb342d6802f0422 0x48c0a6890704a6))))))) (q (q (q (q (q (q (w 0x6de41781b7038e 0x20ba108c05f0dcd 0x20bc1ae81b70996 0x946243803a836f) (w 0x94e3d3810112c5 0x9640b983090705 0x5a0dbc1c7036e 0x16cc0cb4257922a)) (q (w 0x20ba169c4670762 0xd7c457430994a2 0xe0a263c1b71472 0xb2c0b943098612) (w 0xc2c45780a282e7 0x241c4a442cb8246 0x132c11782ca8997 0x1cc24381548597))) (q (q (w 0x6342bd88be8ae7 0x138c2bc85270862 0xec420a85b905a6 0x29406e82150f22) (w 0x55422f831112f6 0x6dc26384cb029a 0xb2c2b981c7005e 0x55424187a902e6)) (q (w 0x71c0b984c70596 0x131c23e87b2836f 0x5cc16581c702aa 0x40433d4173836e) (w 0x25ec18a41b781f2 0x71e0b9824f00da 0xc22127c2050075 0x1fcc0a642cb92f6)))) (q (q (q (w 0x20e43ac44c79072 0x15ee01d802e8997 0x160e08f80f9098d 0x15ee0b982050af5) (w 0xea35fc48302ad 0xbc0b98759841a 0x21b42bd801690db 0x28343d4457b8b06)) (q (w 0x19f22c1c2eb023e 0x1d640b9802f049e 0x5cc017857b0b06 0xcc0e588da849f) (w 0x77c51c87a88af7 0x47c1f0867d081a 0x1140e58573090e 0x5cc127800b0af6))) (q (q (w 0x14fc2bd83ad005e 0x135a0efc173049e 0x12141ed81cb0876 0x72c20682ca8877) (w 0x2c022848507c2 0x93c0ef843b005e 0x98418588ae8017 0x29440efc82f0146)) (q (w 0x120c41887f30996 0xb2e1ae894a849f 0x5cc0ed890710b5 0x131c09181de83b7) (w 0x2c41881730066 0x10ee126838283bf 0x93c0ef85830cf9 0x10ea005c00b03b6))))) (q (q (q (q (w 0x76e0b9822f0fe6 0x3740f288730eb9 0x5cc0ed835706be 0xc2c1c141db898e) (w 0x8bc12687f303b6 0x83412841db82e6 0x9840178173002e 0x77e0ed82cb105e)) (q (w 0x20bc1308251005d 0x5cc10281db0596 0x9342c881de849b 0x2ac432941df83b6) (w 0x98401785b30a7e 0x4240ed82cb105e 0x118c0b98033023e 0x10344b5424d8016))) (q (q (w 0x19bc588865307c2 0x79401b867b049a 0x76c165882f0016 0x132c08f802f008a) (w 0x77c0e581570066 0x5ec465403382e6 0x72c0ab830912f6 0x47c0058427129a)) (q (w 0x77c0e581570996 0xcc102803b02e6 0x20bc1308173005e 0x132a005c1db0596) (w 0x2e005812708fa 0x9540e3814904b5 0x532005c1730016 0x19c572402f8392)))) (q (q (q (w 0x1bb44ba874c8067 0x1e140a4c1b310ce 0x1b6a0b9c26f024e 0x1fbc44d888f0196) (w 0x1e3a065c1fd0fd2 0x9fc4218087096a 0x26843a68519092e 0x2e451c8a150b5a)) (q (w 0x1e4408083a70072 0x21e12f803b04b2 0x28e425082cf0531 0x21c32982e912fe) (w 0x1e4412c825f0076 0x2b9c21e8720810f 0x1afa05cc03b0f16 0x2e41d38039016e))) (q (q (w 0x22d405140b78202 0x8ac3298101016e 0x1c82043c087045e 0x834104878b0196) (w 0x1c8205bc6a10032 0x80c05cc78b11ae 0x2dc32980cb840a 0xba451c40b783ca)) (q (w 0x19c036865302f7 0x109c05b80868367 0x32a043c7910366 0x82405c40b783ca) (w 0x79405b8653041a 0x2e657d8720816f 0x2e413e81230291 0x1e2c12f8263045e)))))) (q (q (q (q (q (w 0x1e143c881b30076 0xcfa05cc0b7010e 0x15c42c087df1312 0xc2c21b82830a1e) (w 0x9f425c898d15ce 0x48c3c38a070146 0x6cc0a481730212 0x1e1400580b90f22)) (q (w 0xb1c2cd40b9810e 0x12944e68a828197 0x1bb41bf878f0306 0xaec3da87c900fa) (w 0x1e143b986a1026a 0x6cc06580b88293 0x1c8205cc0b70f22 0x2c3b080b90292))) (q (q (w 0xa644bf4087810e 0x97c25082cf0076 0xba411585491472 0x6cc05b80870ca6) (w 0xc7c37640878f22 0x1d343f380dd01e2 0x54a05bc7910142 0x2dc3c280f90906)) (q (w 0x1e4205bc087023e 0xbac05b806d1472 0x225c0a64087810e 0x8443ab40b78686) (w 0x2e606e80f70fce 0x47c17580b70621 0xb7c5da85e0816f 0xbe4179846d0293)))) (q (q (q (w 0x13ec34a874b0ea2 0x37407c80b90fce 0x31c12080a1016e 0x178205bc27500da) (w 0xbcc5da8a7505be 0x1ea437e808b8116 0x37407c80f708be 0x1e04319814d02aa)) (q (w 0x90413a80b70d7a 0x2de036811f018e 0x3dc3d487b50df9 0x1af4319814d01f2) (w 0xab42cb40b98e5e 0x1c6c373837d06f6 0xb7c16e80430e96 0x3dc2d982f30b4a))) (q (q (w 0xc44017834301ba 0x1b405b80b90142 0xbe08f82eb010e 0x11b43e483430fd9) (w 0x1e743e3804d0f52 0x1f0401181eb0be2 0x21c59d87e71122 0x28e43c086bd018e)) (q (w 0x28a021c2eb005e 0x1d74026c86506ce 0xbc51c811f0086 0x11b4045404385d6) (w 0x3e407b87a90dfa 0x1e0435e80c701ba 0x136175804c8117 0xbfc4f284f10bc1))))) (q (q (q (q (w 0x6641428374816f 0x8540e9831509ca 0x9bc40e87b3016e 0x90407880ef0f52) (w 0xbac063800b05f6 0x2e63c086bd023e 0x22f4211822f0251 0x161430540f785d6)) (q (w 0x119c05b81d30bc2 0x8c37e80f70f66 0x1d743f388910172 0x1e04021808b009a) (w 0x47c0178a390d7a 0x4d412080c705d6 0x2ae2017c0870b66 0x113c14a84e50b4e))) (q (q (w 0x3bc2d981970ff2 0x113c2d3841905e6 0x16cc1d884671492 0x28c0658ade8087) (w 0x55c0d081c906fe 0x5ec33d404d8016 0x132045c06700da 0x148a05cc08b0906)) (q (w 0x1d4c250821516ca 0x16cc16c85a505ba 0x120c48680b881ef 0x1e7c17881e50116) (w 0xbc17980dd01e2 0x11f433a40b981ee 0x2e600980b901ef 0x16c419784930955)))) (q (q (q (w 0x1ec2094c2e70a16 0x2b9c393833300fa 0x1e7c3bc86ad0252 0xb9c51c8063074e) (w 0xda432f867b01ae 0x1d9a094c7b30142 0x5363d9800b0172 0x1ae57180c300d5)) (q (w 0x19ec09486f3029a 0x28e4424865f008a 0x1ecc17383690142 0x4a605c86f28187) (w 0x1d9c0db83a700c6 0xeec41587b30016 0x234c0c187c882e7 0x1ab416787270f9a))) (q (q (w 0x176a0bdc0a50ef2 0x5ec4d284d3128e 0x2c3b3841705e2 0x83403380190f66) (w 0x220c061875305ba 0x534379807f013a 0x117c1dd882b0f3e 0x18c0de8157071a)) (q (w 0x534379888301ae 0xeec415809d02e6 0x285c12c406380ce 0x2e4379892d045e) (w 0xeec415800b0ece 0x1ecc468820d00ce 0xbc33d406380c6 0x2c3b3806300ff))))))))) (q (q (q (q (q (q (q (q (w 0x9ca031c3bb1056 0x2bac0cd897f0b92 0xba411582050116 0x30c3d98063002a) (w 0x14ac022809480c7 0x18e031809580e6 0x2e6022848707c9 0x10f439340c380e6)) (q (w 0x35e1198261059e 0x1cc03187ad0186 0x1adc10482d68187 0x2c119853310aa) (w 0x19ec05c8a390b5a 0x30c51c82eb05d2 0x1eb205cc7b300e6 0x4a2061c06315f6))) (q (q (w 0x1c9c01982c7125a 0x1d9c468884d0186 0x2e41dd87b30016 0xce17582e90cf6) (w 0x2b9c39380c310d1 0xbac174867b0066 0xce05c83bb0b5a 0x1b403180d70f59)) (q (w 0x1fa2061c7b31472 0x23743cf40d781ba 0x35c0e481570906 0x1c9c03687870ac2) (w 0x18c3d98a390f5a 0x2b9c03f40d78186 0x1b406180d71586 0x2e40198a390136)))) (q (q (q (w 0xce3d9800b0ece 0x13203fc1c902a9 0xbc406e81e5121a 0x103451c82d905e6) (w 0x222c3d9848707c2 0x1d9c019803b00e6 0x13603180338016 0x66c4c68ac30cf5)) (q (w 0x1ecc2c8808b1472 0x28c09186b28173 0x1edc33d898d11a2 0x164405c85ad05d2) (w 0x1363d9804d0466 0xb9c061cb3b0ea5 0x1a6c2bb88e081af 0x35c25080c28253))) (q (q (w 0x1eb43d982330187 0xcc026872700c6 0x25cc148403380c6 0x1de43568291058a) (w 0x18c3d6800b0ece 0x1ec2026c2330ea6 0xe34026833111de 0x1c9c11984e90066)) (q (w 0xea026c0630f5a 0x24b40ab8ae707ba 0x8cc02686f31106 0xcc01a80cb00c6) (w 0x13639387b30116 0x263413e88d11295 0xdc00b804d04b2 0x1c9c01987b30116))))) (q (q (q (q (w 0xeac48e83ac809b 0xbac51c806d001a 0xcc03187b3009a 0xe342b08502809b) (w 0x1eb411984e9009a 0x134061803300c6 0xce03187ad0f66 0x2c3b3848d0251)) (q (w 0x2e439380630f5a 0x13601982e90456 0xba405c8afb0e4d 0x1eb402680330456) (w 0x8bc47c403380c6 0x14ba026c3070326 0x115c56984c30392 0x233c2d7847d0c8a))) (q (q (w 0x2b4a031c033024e 0x11f40318127009a 0x1b403f404d8066 0x67c009897c80ff) (w 0x1fc41a80a30ae6 0x191445e822f0466 0xcc093847d009a 0x1684190403380c6)) (q (w 0x18e143804d8636 0x22e1d3820d0071 0x10c405cc6051569 0x35e31886d08187) (w 0x21e01982d3010d 0x16b418a87b71241 0xcc2248a3911a2 0x201c51c41298466)))) (q (q (q (w 0x25920a6c06d00ce 0x7240578155075e 0x21620b9c0a309fe 0x90c26f417b8906) (w 0x2a7403041938966 0x24aa0cbc4850746 0x67e1ae897b105e 0x6ce1c181c50681)) (q (w 0x6de21f8ba70881 0x136a06ac0d510cd 0x71e0e08483095e 0x138c30281111569) (w 0x44623483b1089e 0x20b20dbc1b708ad 0x87431c41c9895e 0x77e2ae8aa883b7))) (q (q (w 0xa72108c4a10e5d 0xef4478424d89ee 0x1c7c346849a849f 0x95625985da84a3) (w 0x180a12dc3430e5e 0x56c30981ad0566 0x7541be837b009a 0x37c4f988910bc2)) (q (w 0x1a3417980e501d2 0x96c38d82dd0e3e 0x133c03142618e3a 0xdf41bd81ad0e46) (w 0xbcc06f80e911be 0x7b412d89f305ba 0x1c7c34682611122 0x28e2031c71b0e3a)))))) (q (q (q (q (q (w 0x16bc2488157016a 0x3fc3b681c70382 0x1cbc2418481067a 0xd1c3a740b58d8a) (w 0x96e51480b6838f 0x18c05a42618bce 0xac38d40b58dfe 0xbc4011826084df)) (q (w 0x119c41582f30762 0x1cac39c87210776 0x112405a872d04de 0x1a3403186c50066) (w 0xb7437f80650e3e 0x3cc12d40638e36 0x20ac17887e71082 0x1c7c34687210776))) (q (q (w 0xcc224871b05ba 0x18c39286ff046e 0x112439580950e56 0x1c9437f82370066) (w 0xe5c1ef40b580c6 0x17c42d485c30da2 0x7b4497884109d2 0x1c7c34682f103ca)) (q (w 0xb7420a883b00ca 0x96e11b803308c6 0xdfc5038185035d 0x2940de82ab0212) (w 0x8cc094814d04b2 0x16140f286e30c3e 0xbc406e80f1158a 0x1c843fa8433082e)))) (q (q (q (w 0x105405a84fb04b6 0x57c397803308c6 0xb740318725046e 0x19438f868d0e36) (w 0x842031c6ff0e3a 0x61617380b58466 0x6144f282150421 0x1bfc019806305ce)) (q (w 0x12e45608522830b 0x19a40cb8725140e 0x219c32f82150212 0x2841b484a11472) (w 0x1cc03182e700ca 0x11427481850e42 0x61637f80330892 0xb7c17088a90d0d))) (q (q (w 0x65e1788ac71542 0xb9c05a81850e5d 0x2b3a05ac6ff00c6 0x8cc2c88a150a7a) (w 0xb9c1084185877e 0x1ac04341bd80c6 0x28e443386690212 0x61402282e70142)) (q (w 0x112403180b50e56 0x6f411582150066 0x2622035c72f0dfe 0x4c4415819d0b02) (w 0x8a44e9841b0776 0x8141158ba1053a 0x160200ac01509ee 0x113c4c481091656))))) (q (q (q (q (w 0x20ac1d885010972 0x1c9c39088010776 0x16ac209841b053a 0x1c9439782e700ca) (w 0x1bfc031806b046e 0x139416f8ab8810f 0x16042918285132a 0x6457f80650aee)) (q (w 0x1b1417d871f0cd2 0x1abc5d084e7002a 0x1cbc03582370e4a 0xc9a05ac6ff00c6) (w 0x2d4a006c00d02d2 0x39429f83a11462 0x169c1d882f30e42 0x11ac032844d08a2))) (q (q (w 0x6741518b14833b 0x274c084812b0e4e 0x2d4006829f04e2 0x1b1417380870d5e) (w 0x1c94397801506d2 0x1bfc031806b046e 0x9c41518afe810f 0x21c1068017001a)) (q (w 0x1bfc3978369002a 0x8dc392806305ce 0x13dc48d400d80d6 0x21e20d84750b62) (w 0x148429282950445 0x1b8c1cd872c816b 0x11cc38f84af0902 0x12f458981b68257)))) (q (q (q (w 0x11ac393841b0256 0x1c94362806308be 0x34395806b046e 0xa5c146837a8257) (w 0x1b14128871c833b 0xf04006872b00d6 0xdfc0d48a30836f 0x2ac38541bd8566)) (q (w 0xdfc16f81ff1132 0xbe40a0814715a2 0x6a40bc88df05e6 0xccc38f86e301ca) (w 0x6dc39681bd837a 0x1b14031871d05f6 0x4ac006872b00d6 0x83623a8a88836f))) (q (q (w 0x4ac03182fb0379 0x1b14006872b0e3a 0x2504119406380d6 0x1cfc281412b842a) (w 0x2c842ae859d03da 0x1cb453789951156 0x1cac0db872100c6 0x1a3403586c5001a)) (q (w 0x2a4149851c801b 0x2a644fa89c70306 0x1a344628a05122e 0x18e006871d05f6) (w 0x249c2fe899500b9 0xf141ce863f0c86 0x16342c981e707ee 0x22a41498297048a))))))) (q (q (q (q (q (q (w 0x186c09d81ae80d7 0x17bc04b82d51322 0x2a44e3818300d6 0x3843c9406b93ea) (w 0x1f9c2f78b190276 0x271c0c189f11122 0x1c7400689f50152 0x2a4a04bc68d0e3e)) (q (w 0x179c3928727095e 0x2c6437180dd1082 0x1c7c34682d51322 0x113c39341b780ca) (w 0xb9c5d088a30826 0x3c444041bd808e 0x183c08b81bd0e4a 0x187c0d781790bca))) (q (q (w 0xf1c1e18527036e 0x1c7c031806b0e56 0xa5c2c989ff0e36 0x1474149824503ce) (w 0x60c17d868d012e 0x28144e389f50152 0x1b14006871d00ca 0xe84526851880d7)) (q (w 0xbcc39280dd090a 0x17dc2f282e11082 0x1b14035872100ba 0x27fc031872b0e3e) (w 0xa4c12281e703ca 0x147414b858d0a9e 0x60c17d868d012e 0x28144e389f50152)))) (q (q (q (w 0x195a035c71d001a 0x1ac4ca80590bca 0xa5c12289ff03ce 0x1a3404b851d0526) (w 0x60c50282fb0e3e 0x1c744fa80a9138e 0x119c547406b801a 0x15dc39383bb013e)) (q (w 0x120c2c98a9310c6 0x12dc1e080b1095e 0x1c9406e80e10dc6 0x1a34170884105e6) (w 0xa4c10a89f50306 0x271c502806b0492 0x25e362871d001a 0x147c28d838d0795))) (q (q (w 0x2a0c00885930a9e 0x180c1d482270162 0x25c2f287e10c56 0xbec38f868d0782) (w 0x60c031872b0482 0x92414989eb13ea 0x92c0fa81e5138e 0x3438e8a0500d6)) (q (w 0x1cb424e83548023 0x21042f284ad0c6a 0x1b8c2a7880b0e4a 0x1a3405881ab0b2a) (w 0x271c4fa81830e3e 0x1b1400887211112 0x1cac17d871f0d1a 0x27ac4fa818300c6))))) (q (q (q (q (w 0x7d44e382490526 0x1c74502806b0496 0x28ac3914011801a 0xa4c0fa801100c7) (w 0x1ac124824b13d6 0x1a344fa89c70306 0x1c740068a050e3e 0x462318726801b)) (q (w 0x79406e849707c5 0x1ae44887e71086 0x193a04bc68b0889 0x1c9a08bc2d5152a) (w 0x12cc32541798762 0x205a006c00d036f 0x29f444841bd85d2 0xfdc1f983d08423))) (q (q (w 0x8cc1de819e844f 0x36006872e833f 0x1bc0b987eb02ad 0x1be20a8487013a) (w 0x27600687dd0e31 0x1cc2b9896704bd 0x1ac42e541738a7e 0xb8c2e08b4d02fe)) (q (w 0x8de1728b2c8453 0x91e00d8023048d 0x1322128c5bf0c9d 0x3438c871f0d1a) (w 0x97e52d837e84b7 0xcac38e872916ea 0x62c2e085c70e36 0x7644cd86390b52)))) (q (q (q (w 0xbc454a877b03a6 0xb6c2db871f0d1a 0x3cc076800d0e32 0x10a407886e301c6) (w 0xefa0c5c499013a 0x146c1ce811905fe 0x1cac0e986410c22 0x153c2ae877b0c9e)) (q (w 0x16742df8aab071a 0x7942e689370b9e 0x96c37f818b05e2 0xb6c2db871f0d1a) (w 0x38c079800d0e32 0xe7204ec09d01da 0x10a42d4418b8fb2 0x18e4149822484b7))) (q (q (w 0xb6c08988f50b7a 0x9be25184da84c3 0x9c6006893f0e31 0x106c25e80c109b1) (w 0x1c9c36284a3020a 0xf0422f846708e6 0x14342b4858a8183 0x1102082c54f0a1e)) (q (w 0x9c6138841d0906 0x23d205ec0bd09ad 0x9fe006871915e2 0x1b1427b85b105b2) (w 0xb8c13f428384e2 0x125414181690e36 0x11d4393841d0966 0x1c6413886c5105a)))))) (q (q (q (q (q (w 0x1c6449f83a7001a 0x2aec5184169801a 0x5a60b4872e84ff 0x25a141c4f7106d) (w 0x3438c828585b6 0x1c720b4c169083a 0x2724371833910ae 0x9c4362871f0d1a)) (q (w 0x1aa143c00d0e32 0x1c6a146c5c10ffa 0x9c4362828704fe 0x12ea13fc00d0e32) (w 0x23d4143c44d031e 0x181439386630226 0x140c1c68391041a 0x172c2d0859d0b3e))) (q (q (w 0x1cac060871f12c2 0x9c436285b702d2 0x9fc396800d0e32 0x1cb40b4872b0aba) (w 0x12bc138416984fe 0x1c7c346885684ff 0x19a214ac00d0e32 0x112c3e54299874e)) (q (w 0x2dd41a6874e853b 0x9c214fc775157a 0x9c655d86c50952 0xccc371800d0e32) (w 0xa8e39282950e36 0x922156c9571461 0xd3418142c79046 0x8841a58a9085cb)))) (q (q (q (w 0xab415142218b76 0x3438c82950e36 0x1084008809c8547 0x12cc03c8b130e4a) (w 0x1eac371872f094e 0x3438c871f0d1a 0xa8c39682950e36 0x86010836c8023)) (q (w 0x1e620d84750881 0x1c7419c82710dc5 0x9c600687190022 0x1b8a0b4c1690e41) (w 0x1f7436280e5095e 0xeda14ac00d0e32 0x1b8c08b8b7302f2 0xe7c14a813504fe))) (q (q (w 0x193c1ac85fd0c82 0x1c6c2ae85630da2 0x5a424b88430b9e 0x4438e871f0d1a) (w 0x1f74011872f084e 0x30454a82db05e2 0x1cb400687190e42 0xbbc14c40c184e2)) (q (w 0x10e42d885190b12 0x153c2ae872b008e 0x125c42185cf0e36 0xb6c17881e502d2) (w 0x9c4396800d0e32 0x44c0ed40c18182 0x121439386ff0d8a 0x2d545b1840f022f))))) (q (q (q (q (w 0x5a600687190a62 0x1dec13f80df0d89 0x77c0f686e307ea 0x125c0b4872b0736) (w 0x3041e0871f0d1a 0xbc401181e501ba 0x1c6454a82db05e6 0x11dc08b4169801a)) (q (w 0x146428d8a4d0a7e 0x157439583a10a62 0x7940b485cf0a9e 0xb6c17980dd05e2) (w 0x45e060800d0e32 0x173a0b4c1e505e1 0x3742ae81df1702 0x42442f41798fba))) (q (q (w 0x1cc4868153105e 0xbc424281e5127a 0x1f7406e80e50d8a 0x3438c82db0b6e) (w 0x1cb419c86e30182 0x54e008871d022e 0xe843ee80dd114d 0x1c6408b872d02a6)) (q (w 0x1b12060c0c1001a 0x117c23884b108fe 0x4438e8435013a 0x1c7208bc0c10e4a) (w 0x2564008c0110672 0x30439281170e5a 0x45e397800d0e32 0x1c9400689570e31)))) (q (q (q (w 0x44371400d8182 0x118c04e872d001a 0x30439281170e4e 0x106c23a8932801b) (w 0x27623a886a8023 0x4e4060c711089d 0x45e1e483cd080e 0x269c18e8189099d)) (q (w 0x4e616e82670b86 0x20ac39982610ee1 0x1e3409c81170762 0x18ac04e87670776) (w 0xbcc4ca80dd0bca 0x1dac17881eb03f6 0x11cc4608b3b0e0a 0x1d7c34c83c102da))) (q (q (w 0x194199874905ba 0x5ea04ec00d0672 0xce404e86cb01fe 0x54e19c8764813b) (w 0x37457e409d813a 0xccc3a482dd02da 0x5ee22588590672 0xce40bd88090ed5)) (q (w 0x2740a983390ec2 0x120c55d86ca813b 0x15c404e86e9105a 0x214c2d84153884e) (w 0x109c04e833d02f7 0x15c401a850d083a 0x174414285d102a6 0x70a01aca71083a)))))))) (q (q (q (q (q (q (w 0xa4c1114153836a 0x6d625e87fe8313 0x70e19483370eb5 0x32111c9c908b5) (w 0x1bdc130c3371676 0x170445586f684cf 0x32133c2670df6 0xa9c2c04271866e)) (q (w 0x8601085da84ff 0x174a142c3310019 0x3214ac2431262 0x292c23042998652) (w 0x15fa151c5b90762 0x177a183c4550466 0x1eac12f430986da 0x97e3e985650576))) (q (q (w 0xc2e10c82b50fad 0x16742cf82fd05fd 0xbf61d884670b6e 0x153217ac2f51091) (w 0x82c006431b89de 0x1b540af879e8417 0xc7e20e8b0e863b 0x15d2103c2070019)) (q (w 0x16cc476432184ea 0xfdc012818a8653 0x173c49b89010b7e 0xa3c02640258b9a) (w 0x932026c34f1336 0x107c45283bb0a7a 0x63405c418b8836 0x17742028ae0849b)))) (q (q (q (w 0x1f240d0834309be 0x71a147c2bb11a6 0x2af43ba81c78f9e 0xcc436c86c10d92) (w 0xa3c00685710676 0x90c2e9854f0966 0x1b2c36f86810d9a 0xcdc21e800c8663)) (q (w 0xec41128924867b 0x17dc31583b7009a 0x1b3c400838d02b2 0x229c48885e50daa) (w 0x3843618079081e 0x7ec0f580dd159a 0xbcc46086c703ca 0x1b64259864b1122))) (q (q (w 0x3416e86df067a 0xcb419b86c10d92 0x19434086cd0672 0xbd20acc2430662) (w 0x12cc589419f833e 0xcc625e84da85eb 0x35415381e10479 0x92206ac2af15fe)) (q (w 0x56436e41e18a5a 0x91c11b860a866f 0x91e5878012846f 0xcfe23c841b101e) (w 0x15521a7c1f51079 0x2d221abc5ab1406 0x196c16342c38586 0x164c2b183c30816))))) (q (q (q (q (w 0x55a161c2c30b1a 0x5a0aac15501a2 0xcbc00642c7874e 0x7b43cb8650865f) (w 0x22c435e88a907ea 0x29bc0ef839b0b9e 0xcc382435d8aba 0x166400643678e66)) (q (w 0x2e21bac7bb06db 0x115a0c7c755031e 0x39c473439788ea 0x15b4355825081cf) (w 0xcd619a800c8737 0x32168c2d10019 0x83c00642cf859e 0x80e101800c841f))) (q (q (w 0x32104c2090019 0x15c400642818502 0xd0613a8340873b 0xb5a139c27504e5) (w 0xb3400642d784ea 0xcee19d800c859b 0x32136c26d0019 0x9d40444085810a)) (q (w 0xb26164800c8113 0x32135c26b0019 0x20c00640818102 0xe7e4da800c8107) (w 0x321d1c8e90019 0x263400643ab95ce 0xef62e4800c875b 0x6421e1c8210019)))) (q (q (q (w 0xa84006419184ea 0xf1e561800c8543 0x321eec27513b5 0x150c00643df94f6) (w 0xf8e28a800c87c3 0x321f2c6a70019 0x9f400643cf879e 0xfde13a8adc84fb)) (q (w 0x32205cb9f0019 0x70c00640cb8196 0x6ce13a81b2801b 0x235204ec2750139) (w 0x1b1a075c39901d6 0x70e399873b02be 0x9d6367815f0f09 0xe6636e815f0f4d))) (q (q (w 0x1d72172c11505c9 0x1f9c0f784178532 0xcb43ae441985f2 0x972214c9c90843) (w 0x2e7221ac205045a 0x11d410684d7071a 0x76427585e0841b 0xaa615487bc886f)) (q (w 0x10e6133832d0dcd 0xe3c1e880a500b5 0x64c3bd84050822 0x72c0b986ed08da) (w 0x4e40f2895f0b66 0x109c13c88c10dc2 0x210454b89270bea 0x9c416e82f103d6)))))) (q (q (q (q (q (w 0x1bf434286eb0872 0x1b8202dc32d0dce 0x109c13c88c10016 0x16c372413985ba) (w 0xcb437382710272 0x5ce18c834080b7 0xdb43d081e70dc1 0x170437586850faa)) (q (w 0x5cc3f380f31122 0x109c16e82790396 0x1b9a0b9c05b0df6 0x1f40b9838f8532) (w 0x16c37d86eb0d0a 0x5ce50386f280b7 0x1f741e8c65504b5 0x16cc5da82db1082))) (q (q (w 0x10e62e384990d0a 0x281c25c827f0bbd 0x219c46781090de6 0xda40af86c1055e) (w 0x16c37482e70dfa 0xf4213fc4390dca 0xb7417980e301e6 0x1b9c157c4990b66)) (q (w 0x9fe34285c704fe 0xbfc08c80330dc9 0x2c6430881d30dc2 0xbc401282510ef6) (w 0x154c07985a10b3a 0x21042e6855d0ac6 0x1bac342827f1252 0x1ba40af86c10b66)))) (q (q (q (w 0x2c643cc402580b6 0x84376427f8582 0x1bf422f84b108da 0x1b0401284630de6) (w 0x8602d86e902be 0x9401086ef0dcd 0x12642df80b88043 0x24d42e785cb031a)) (q (w 0x1bac376852908c2 0x9623180210b66 0xf9c20287290b29 0x11424380730a7e) (w 0x46408a8449004a 0x16cc0af86c10c72 0x74c37086f70c22 0x2c6417980f30402))) (q (q (w 0x12641288ac50c4e 0x1bac03e88410b9e 0x172c2d082f10d0a 0x2e602d86e90042) (w 0x1ef4012809b00dd 0xb9c1b280331472 0x2c6437080b90dca 0x94417982f10856)) (q (w 0x172c37384990b42 0x1bf442087d50b9e 0x16cc37586850042 0x16c374815f0d82) (w 0x13bc44680c28043 0xa8c49a818d09e2 0x1bb4012c5290a02 0x1bf42d986eb0d0a))))) (q (q (q (q (w 0x1b94019841508c6 0x16c374815f0d82 0x32c0f283e88173 0x1bc051411586ca) (w 0x10f408a87bd14a2 0x121c03986f90dee 0x112423180450172 0x57c36085b30066)) (q (w 0x16c37484270dca 0x2e61b7825480df 0x103405785e909ad 0x207c05c80a309fe) (w 0x1bcc0228463082a 0x57c360848711ee 0x16c37486fd0bfe 0x1bcc20a8024808b))) (q (q (w 0x1bb4009846d01ee 0x1a1403786e1008a 0x57c36085b30dd6 0x16c37486fd0dca) (w 0x79c16f82f0804b 0x1be1588b2e808b 0x239437384d10509 0x16c37480250dc2)) (q (w 0x266a057c0210df6 0xa1410f86e7068a 0x13ec37586850bc2 0x8412186fa8173) (w 0x153c259828e81ef 0x2e407b85d3022b 0x90401086fb0dfa 0x3cc0878841015e)))) (q (w 0x16c37480250fba 0x215c15686e6815f 0x8437d86eb0d0a 0x1bdc3f7805b0dd2) (w 0x8601282db015e 0x29425c835b02e5 0xc0c1a183510bb6 0x9601080b30d0a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14942159955973048942596),(5,106115154387097),(6,106111194054700),(7,8560320691077555454115),(8,14430150806),(9,13423403111),(10,631418638897872126866049228952),(11,10872832132),(16,85768819875868),(18,539049642260023496782911508356264525791254),(20,574473397201542202150809305240),(21,8389435451),(23,60453043250254895962185793),(24,1044959369504800839),(25,100616656592982),(26,9335083942722574745655),(27,108312969625746),(29,128108407095399),(30,11274821639),(33,31133049917337989007253526),(34,335907),(35,15369789542),(36,1071984269831225446),(37,8560307181928007909478),(38,32439284391962),(39,24741763293189),(41,562986240056729606),(42,55314923684598834218041361),(46,9740205143287027277828),(47,102261359853597),(48,7969952794534355280005),(49,1338799979950277059137416846163972),(50,119),(53,8707894644216718925883),(55,463906498901516296),(58,60478038867985),(59,70125076996477583451422852),(60,120960709206164),(62,562996687095046150),(63,972870438513459345),(64,79724056453164),(65,6493974558611322961964),(66,86321126219820),(67,8449599695888791781533),(68,85771370397741),(69,69218862247102630803341445),(71,999917328870744262),(73,999917878022512785),(74,8449572666592432824473),(75,990909030104334386),(76,1071984269830963302),(78,1139497023025184813),(79,1071980969417031782),(80,1148520721598849171),(81,11678236816),(83,55531041792029),(89,140200685985894),(90,727944410211952903635519995938),(91,140210792006660130358445704752050779242500),(93,729669461565677652),(94,8117540279913616187540),(96,19608263091149240057420008985509019652),(97,262472003563726273747127353364),(101,6752296553832225243180),(105,122060555853971),(106,77076917049169904483369063),(107,162185079259202),(115,414379000178384921),(117,3726638666388198334469),(130,8744788124117867741264),(131,4353922552585622577225),(133,163424709612943488351884935172),(134,1315882817539224526187935760129796420176756740),(135,450596),(136,2393586807652275568526536762474521),(138,1148548211871850541),(139,1315888261060153947289112592607671775483969540),(140,688330328327437770552456183826),(141,10256777044239291965458),(142,4612217502014202634313),(144,968384431072108646),(146,1135013217291304988),(148,9408663729242681507942),(149,6752269531131862171749),(150,297273313695555590),(151,1787965338365960198),(152,963857191877664914),(153,534854781218009700555769921681),(156,58337423007345110449233948),(158,963835197349601287),(164,16617135009826325594599259620545544198),(166,1148518521636069513),(169,11678261405),(170,972865490711109768),(172,16979787800),(174,109413689352324),(175,5704785945),(179,1026913082406707240),(180,1351730),(183,8449568158045003128934),(184,562986241667588151),(186,8389435433),(187,66498890031626623264768036),(188,972894625889820727),(189,124258908332164),(191,549474892626935839),(192,14647277800008571830278),(194,8449451059505949515878),(195,8191345276105998401687),(196,10846969271807239315490),(197,567040921078020953258503209062),(199,2150170649566567122845589875916806),(200,9408974484757889261593),(201,140204712788128),(202,10805829785),(203,454909746684919814),(205,100617260679327),(206,7449616431),(207,8449514115399230496870),(217,9298028312343784849453),(218,118761685950662),(219,17114341559),(220,59378997141549),(221,12953329823),(222,125908175741091),(224,10805813401),(225,954868686333870134),(226,12953329821),(227,250083837610030945707311104006),(228,118761551274132),(229,12953329817),(230,12953329809),(231,2435262984144053018630),(237,56628540153878),(239,8389435460),(240,118856147931126243599803711512),(244,59380406231075),(248,990908478737547305),(257,92919806844972),(259,125905155678252),(260,92919806599212),(261,125905424130092),(262,66498853138110987182350344),(263,125905155432492),(264,14647012064539135123462),(265,5704548377),(267,163424709428498565612926271492),(268,35738289020969),(269,531481385576554537),(272,56629211357231),(273,125356808052761),(274,10847144907794660253730),(275,490940743062986760),(276,4611983291740882132998),(278,92919941062758),(280,96218610196582),(281,100616656707686),(283,160627235419413916009601701230018098798598),(284,100617059360870),(285,819750800968704162),(286,783718705347706983),(287,128108474212454),(289,2072797),(291,69218973125759545484935271),(294,477433792404406295),(295,968384432145981542),(296,1783494180170465346),(297,76168304069934186304077908),(298,2089150),(299,584376917663399179345076584594),(301,36876591371251481760382997),(303,309504959495693162408935882758),(304,139101173751867),(307,1026926828382019612),(308,20272877123707948102758297208228986884),(309,96218744381484),(310,102815814148140),(311,122060287942816),(312,16980123692),(313,102266259726381),(314,954873082366459969),(316,954848893110468636),(318,97318121750572),(319,982944340866876972213024735238),(320,15906152492),(321,125908175773859),(322,16980074540),(323,105785363044246049708826646),(326,1031441425810563131),(328,255046175904996590158860124166),(330,16980410413),(332,12953542700),(333,12819243169),(334,1031445275242807497),(335,3726539576202555006982),(336,628941851350155380503874920492),(338,14647097636780345802758),(340,131404458631321),(343,37783433332433041454751750),(348,37782916656944897969070086),(350,7969862727489610219665),(351,980468460788328736808591663110),(353,309518257901038324818494291977),(355,1031441425877975186),(356,106114751782956),(357,869295344537821337),(358,106114751733804),(359,97318121644076),(360,106114751537196),(361,463918595274227734),(362,1787965338701504518),(363,864788446912315437),(370,4353823450300854714399),(374,125908175700070),(378,1148538865352925341),(379,117109935071334),(382,4538362960727824130103),(383,463924643527991334),(387,8449509606301105324134),(388,1148548761762881680),(389,37782031213234857468829702),(390,6778331156),(397,58830784782381),(398,963886878691082305),(399,1031443076219478164),(400,16913375277),(404,60480052568134),(407,12550643756),(408,120960776331424),(410,12953296940),(411,10201563160),(413,16979828780),(414,16980123749),(415,69218936232240058696106087),(416,138550948626477),(423,30239321391109),(425,4612217497064990793783),(427,1031449123533430937),(430,1143983031607427138),(434,102816619552937),(435,7084238822330750910504),(438,7121204408758232064044),(442,477895938183556604467844890630),(455,869280493882146844),(458,55531914469381),(459,999917329072144534),(460,1135023664531472449),(461,309522188311985688956211609604),(462,139104127590444),(463,6899906535218853650476),(465,106114751643692),(468,14610114065644726231046),(469,1044928032014377004),(470,761199606222594092),(473,179226167279687),(474,179227241021511),(475,653658939804252231110171492356),(476,118210990497894),(477,14362935495),(478,6235747184072773926956),(479,128108473950310),(481,1139536611148349484),(483,6752269528935523483692),(487,1062975417483051052),(494,7083878522264658190361),(495,9335083949869669621804),(496,842266049990410284),(497,8707894634869057962028),(498,1031432078149599276),(500,116560716070948),(502,954848893110468629),(503,222658218786882),(507,954868679756357677),(509,1031448572972048517),(510,328798509677707289),(511,120960776273953),(512,9408812373322977845350),(513,1071982617677865062),(517,8707894651364685422636),(518,14027399313),(519,69219120699707185345888404),(523,139650929213484),(524,139650929074196),(528,139654956851258),(532,1144053406525267993),(535,3355811875),(536,396363501956341780),(538,70126146939160705197211750),(539,2008146737596386267056757635334148),(542,827437),(543,990910679573217413),(545,1031417234541551718),(549,14564368585),(553,7416352316139158839398),(556,8560320680630114459781),(558,1148536115768516755),(560,463922444504834121),(562,8389435443),(567,3136275277845557878804),(570,14564384981),(573,14564384969),(574,14564384921),(576,16980353237),(577,14564368537),(579,14564270233),(580,968384433085423718),(583,15168430258),(589,37782658429555512455667718),(590,4612068860683557871622),(593,1810645),(595,1810589),(598,16980476061),(599,14832803997),(600,17114587351),(601,2089183),(603,13903864545800483934175238),(606,1827031),(607,1826975),(608,17114587295),(610,14967087265),(612,4612068860683289436166),(614,35737148137504),(616,3691356201),(618,14967054497),(621,122060556402848),(622,999920078052524192),(623,122060556337312),(624,139103052660764),(626,163424407381515613989675089924),(630,563005483187937286),(633,70125113921492577663877265),(634,140203772993638),(636,7969961829224621981798),(638,12027736547205984059400),(640,463922444504809545),(643,531476438982516743),(648,8560320698774942449773),(654,19042721724462630468452358),(660,7379400247656378327068),(661,8449433037409784758374),(663,7010586999660775391376),(664,1031441426146426982),(665,9408884436961980653670),(666,70126146605849796980318256),(667,1062975419631042662),(668,7121267469050499432550),(669,1062977070777794662),(670,8449369985366539518054),(672,1031433177661751398),(675,68726254968838),(676,77075773301490041740353689),(677,105565599039508),(680,217710617993282),(683,4353895523839958990921),(684,58830650449961),(687,1769970184598601764),(693,68726255099945),(697,905316444572688534),(700,64878367531078),(702,1648378493627318318),(704,16040444007),(706,35667112162822691536674889),(708,115461271609446),(712,100616455266451),(752,2028404381750012634529708617285636),(753,213862125764674),(754,14499438098204019703812),(755,4353827965996116385811),(757,139646366162973),(758,220459195531330),(759,1783450743219552262),(760,15089733908562725355524),(761,37782658434059111680409606),(764,3252489),(765,3318025),(767,17114259615),(768,15053020601789300105250),(769,1765436344710070278),(770,216061149020226),(771,35737819144217),(772,1841997538375368710),(773,1703885825068828578298268649308164),(774,3252501),(776,3252503),(780,3350811),(782,8389435484),(786,3219749),(787,3252517),(790,3252519),(795,88255274428408141913063458),(796,3691298838),(797,3350847),(798,89070240825411),(803,3252551),(806,69219342060636069860417682),(807,217710416461890),(808,3911128624576359579676),(809,900808995714924616),(815,104465886945443),(822,139648849559684),(823,1026909785281298532),(827,729668911339962396),(830,954852191243370580),(831,864780198695960640),(833,110620697468896131712155694),(837,1220658),(839,574472490728551938559107186743),(841,16040583271),(843,8389435437),(847,7933005282983690838118),(849,115461003173990),(850,1062975420436652134),(853,14647012056841010069508),(855,8449568167940607778918),(856,37782953550438543214755846),(857,855784545856962662),(861,1071982616738316390),(872,224307486228546),(875,32039338422149743168847878),(890,2393487760056462351299445629517828),(901,215421515808933400127878594564),(904,32039744327097051387052036),(913,163421989087109483268233281540),(916,37781736065329678384349190),(924,8449568162992805453977),(929,7822320263809011974215),(945,14610114065644726198278),(948,14462540113055049785350),(954,3726539576203024769030),(957,32039338422143145293692932),(961,37781736065329679256756230),(964,116560715481153),(969,2324496937014083649545),(970,4612140918277595693081),(971,32039670508590061599113220),(972,2398292924906760011800),(973,4612064357083192336412),(978,311734043075031256577747230766725855895625),(981,4611983291740613484550),(983,36874672761231984088522758),(988,2398292927106118811672),(989,4612068860682953924614),(990,11678261401),(993,121510330073116),(994,3020103685),(996,4362584109),(1000,23488880663),(1001,35737819275309),(1002,8389492795),(1005,864796144299327633),(1006,450580),(1008,14647012050793696116740),(1009,531481387455733807),(1010,15168135315),(1011,483348),(1012,6778363924),(1016,3355811881),(1019,70126147164364328548991108),(1021,139102516355219),(1024,117661167190105),(1025,15168348338),(1026,24482445096286304323436550),(1027,12282388612),(1028,15369674953),(1030,100616253915238),(1032,69217755483002701450870947),(1033,12953436321),(1034,954865383973421140),(1036,1026909235994984512),(1037,1031432078150107238),(1042,1026906485336940572),(1043,68726725189661),(1044,454911396825079828),(1045,1031433178601300070),(1046,120960776315028),(1047,106114751733918),(1049,1062975417483559014),(1052,869295345141883030),(1053,55531041865733),(1055,869297544702009446),(1056,696339),(1057,8389361723),(1058,842270998262923327),(1059,1135023661578354747),(1060,855784546461098086),(1061,2072812),(1063,139650259116164),(1064,37782031213234857670189062),(1065,12550824068),(1067,297273313494228998),(1068,139102718173332),(1070,140200685977744),(1072,2048686797700746218857144997003270),(1073,1022438076189417620),(1075,140200283398294),(1079,105785363044246049708556310),(1080,37782953730597923821469724),(1082,4612163446171807211548),(1083,549474892626976794),(1084,120960373481631),(1085,562996137339346972),(1086,9371653138705367507013),(1087,8389361715),(1089,95668317429913),(1090,1044961020785565733),(1091,4353854988144777797654),(1094,1724168240717330734747493656076294),(1095,59380540940324),(1096,483364),(1097,116558433812547),(1098,8449581680390569140357),(1102,1144003376331301013),(1103,12819161143),(1104,8560320698775009304709),(1106,117112149655684),(1107,139102516707476),(1109,8389607525),(1110,1144019862428246061),(1113,76773873797883522837831686),(1115,8389091373),(1116,56629010030633),(1117,999917878961954963),(1120,3959791657),(1121,292766415063326745),(1122,6778478633),(1123,328785314464317460),(1124,1062977070777532518),(1126,684579032150540312),(1129,4362444832),(1132,486444290798067748),(1133,905316444572688532),(1135,35738288889881),(1136,60479918055469),(1137,1338799979950018800216235059494916),(1141,10133889062),(1145,122060086157466),(1146,391847256133091353),(1149,562998337637425172),(1150,17114292407),(1151,55529028526100),(1153,328789163828887577),(1154,105565599793197),(1156,423386199433338905),(1157,972894630655189140),(1159,65289927142860925175013524),(1160,139103120826522),(1161,7248584771),(1162,71335072956957907634782341),(1163,55528558764040),(1164,8449626716386238996643),(1166,7859218299540953260168),(1167,88859811120687052333850632),(1168,824254399589310608),(1169,140202162692294),(1171,14351864145614343290884),(1172,8389361684),(1174,55314776475501594624000133),(1175,7416415369282788204646),(1176,15906668589),(1178,4353827965997123420182),(1180,3020234790),(1181,8389304349),(1183,1220663),(1185,139102718173205),(1194,5704704025),(1195,5704704029),(1197,50583374045252),(1198,6778445865),(1199,5704663065),(1201,1134996176338190460),(1202,5571448183400665096262),(1204,972865490711117847),(1207,5704663069),(1208,16039673904),(1212,68725181227033),(1215,8449410519962276364451),(1217,53501203269633363779174548),(1218,1513269952768245776),(1219,117657945448533),(1220,1148548761762881719),(1221,140203706007647),(1223,4353823444802960932889),(1224,1787965338701430790),(1226,204819),(1229,4161200166),(1230,4161200150),(1231,1026913084486492188),(1234,62870636635070970534658181),(1235,67074169061402),(1236,1787965339372404740),(1239,139651399745625),(1244,534840575527900425226289602610),(1248,454889953663721480),(1249,486445391383207977),(1250,7121204404911619604625),(1251,4362584105),(1252,3959660569),(1255,896264709727658052),(1262,48380189507591),(1263,855784546461073431),(1267,5704736793),(1270,67078128689202),(1272,35738087710761),(1273,35738087579673),(1274,4362412064),(1276,48380659310599),(1277,328785315336847385),(1278,1771072098454263242773),(1280,3246919713490326421521),(1283,51682885672982),(1285,35737148039193),(1287,761197407736316041),(1289,1135023666813403260),(1293,15168364722),(1296,100063477383175),(1297,116561655046169),(1298,3246955758233149841433),(1299,11879170156),(1300,2028404381750012643538557139468292),(1301,35736879570961),(1307,35736879603737),(1308,9408663734191557648528),(1309,6778445869),(1310,8560320691625230835845),(1311,3136275277845490769940),(1312,13503494099596355174446),(1313,15052993565896005427204),(1316,531473140380360726),(1319,3431490758462818295878),(1320,7969817686545936883848),(1323,7084410014100092207265),(1325,267409557292726604991842942982),(1327,1135009372893569078),(1329,7859258841836089974932),(1330,12483739699),(1331,990910679572963476),(1335,8389484645),(1336,16980476117),(1337,50583374045213),(1340,328787514561429529),(1344,1787965338701471750),(1345,267426180096533282437833359366),(1349,9335011849388772073570),(1350,990910679573217301),(1354,1024107),(1355,5704622085),(1356,55528558764070),(1359,819747494782410789),(1360,7248584740),(1362,1787965338365927430),(1363,7969952822020266737714),(1365,8389304397),(1367,8389492787),(1369,15168061595),(1371,8389484589),(1373,3691225113),(1374,4362313745),(1375,454911396825079837),(1378,14647169694374115295238),(1379,6778552356),(1380,51682885673030),(1382,116558433329173),(1384,396351403905458196),(1387,396356901530705925),(1399,1139496471524376604),(1404,59380540940333),(1409,17114521663),(1412,60480387555345),(1413,4362280977),(1420,14647012054643261980678),(1421,9297978736455878959163),(1422,2068969203979851894350259825983492),(1424,8389435428),(1425,47832917008409),(1427,995412078767349824),(1432,3020234772),(1436,8389238813),(1441,15089733908563195240454),(1448,102816619479190),(1456,4362559535),(1462,16980353052),(1463,8449599696438547423365),(1464,792726454291169289),(1465,17114521790),(1466,4362526767),(1470,12483739684),(1478,999920077649633427),(1480,887257510472917000),(1484,8388976676),(1488,124258908332215),(1489,8388976681),(1498,5906276357),(1499,68725315903517),(1500,32643321635539201055457286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e0a682cf04b1 0x132057c2331472 0xc04112809102b6 0x13616e8065068a) (w 0x1b94119805b0251 0x2430a862f009a 0x1b840f281ed158a 0x231441d88911082)) (q (w 0x24140af86c10dfa 0x8437586850dd2 0x1b9c13086e705ba 0x4244e2885c809b) (w 0x37405987e1004a 0x2a5c37e86e103d6 0xbc413c82f31082 0x9c409c86e509a2))) (q (q (w 0x8421386eb0d0a 0x9637382dd00ca 0x215c4f88793123d 0x18bc4fa82c1138e) (w 0x210407981e70012 0xf0c37087e71122 0x94374890502be 0x1bac342804d0dee)) (q (w 0x1ba2004c6e70042 0x1360048025865a 0x16e51d82850011 0x29425985770611) (w 0xd341bf85ef1612 0x153c3e482bb16ea 0x7940f588330fc2 0xbc44208a970dfa)))) (q (q (q (w 0xb6c02d86f70786 0x1bac34286e1009a 0xa1426880090042 0x1ee4142404d8012) (w 0x1b040c286e10582 0x134372800902be 0x10f4142404d8042 0x94004804d0dee)) (q (w 0x10dc12d40098012 0x1f9c16e88430046 0x109c37383e90b82 0x1a14375807d00ca) (w 0x2437d8aab1082 0xdfc0588592804b 0x266c1a687290dae 0x2dd431b857d03a6))) (q (q (w 0x61437282db021e 0x1f401086e1004a 0x1bdc1f786790c4e 0x2a54555864f0302) (w 0x1bec37588410d0a 0x2a54327827f0012 0x1bac34288411556 0x9609a80090df6)) (q (w 0x2aac54a82a50c9d 0x13041d1404d9082 0xd640e580830bb6 0x1a145d1849d0dce) (w 0x1ba400486fb0dd6 0x1f41b6405b804a 0x1ba402d86e10396 0x1bec3758685004a))))) (q (q (q (q (w 0xe8c04140258012 0x1b9441f86e11746 0x130440986f31212 0x176c0598b730972) (w 0x57c37483590042 0x1bec07687e70dce 0x1bf401286c10012 0x93c09080168013)) (q (w 0x2342be8b088043 0x60c3108679035e 0xdec1bf85ed07de 0x159415d8aab152a) (w 0xefc19088c8804b 0x20e15d885080b7 0xbda048c4e100f1 0x1a1442b86e505d2))) (q (q (w 0x2e600486f10dd6 0x24378841d0b11 0x2e637480b90dce 0x6c170813b0c15) (w 0x2cc43f884cd0496 0x2ee44fa40f783de 0x102c2a782c1138e 0x1a1430580c70cee)) (q (w 0x79c00486f10dd6 0x486120899f03ea 0x18ac0468057123d 0x187c0c185e5035e) (w 0xbcc4c8837f05c2 0x1bac34289c70fba 0x79c05c81210dd2 0x14c4376804703ea)))) (q (q (q (w 0x267c00486f10582 0x15e37481e50482 0x42410b8b510dc9 0x1f9c4638a010dce) (w 0x48610a84730dd6 0x27d458c82930ec5 0x92409080df138e 0x1bac342805700b2)) (q (w 0xb0429886ed03ea 0x9044cf80090de2 0x1b9a02bc6e903ca 0x1bec45287d502f6) (w 0xf3c1e188a10a9e 0x243788047077e 0xfd432841218172 0x4ee0ef81398b9e))) (q (q (w 0x24375855d14de 0x5ce14286fa829b 0x27cc0bdcb6110c1 0x1bf40578159132a) (w 0x53437d81730dce 0x1b840f286eb0d0a 0x1b8437481210dee 0x53437b40af80ae)) (q (w 0x15c37081218242 0x5cc42b86e6829b 0x1ba43758685029a 0x2bba057c0af0dca) (w 0x1ba434286eb10ae 0x5ac2598910829b 0x1bf400486f10bfe 0x53437282e705d6)))))) (q (q (q (q (q (w 0x48437d40af815e 0x15e02b86e1015e 0x153c2d8840b1149 0xbc416c85a10b96) (w 0x1bc402382850df6 0x224437380b90012 0x15c59040af80ae 0x1b9c0b980af0dee)) (q (w 0xbb202bc0571122 0xb6400486f1083a 0x10f437b40af85e2 0xa5c2f740af815e) (w 0x16542c681830162 0x1f8415d87c906fe 0x153c4508677018e 0x1bdc41983bf008e))) (q (q (w 0x7ec0f581fd0dc2 0x15c05781e503de 0x1bc437586850172 0x1bf202bc6e90012) (w 0x153c2ca84050326 0x2e602280f6815f 0x1bec0578a710de1 0x1bac004868510a2)) (q (w 0x1ba415d837f0342 0x2e615a80b8815f 0x3de32883f1149d 0x1bac29482fd0b9a) (w 0x1bca090c6ed0012 0x1bc422f812108ea 0x4820a6c0570012 0x110420d86f308ce)))) (q (q (q (w 0x1bc420786ed029a 0x1bec54a820b0012 0x215c373812d050a 0x1ba405786850dd6) (w 0x1407a412180ae 0x183431381ad0402 0x1ac412886d706fe 0x125c2e685cf0ac6)) (q (w 0xd340118a950242 0x4b4179810f0df6 0x88442b86e7050a 0x15c00486eb0d0a) (w 0x90405786e909f6 0x1174379400585b6 0x31c2f081d305fe 0x6f42d8867709ce))) (q (q (w 0x1bb427d86eb0d0a 0x1bc41d388070026 0x24378841d0012 0x153c3ea40f58482) (w 0x82c1ef85190df6 0x111414687c28243 0x2437881210b56 0xe8407a4121815e)) (q (w 0x224401186fd0242 0x15c00486f10fce 0x3d600286e5015e 0x24a4090c8710b95) (w 0x168400486eb152a 0x204045414d85e6 0x28451c806d0cee 0xb9c00486f1073e))))) (q (q (q (q (w 0xbfc0e9877a8103 0x173c2ce82f10ac6 0x14a407b85cd10fe 0x248c0a686f301d2) (w 0x1a14376801308e6 0x2a5400486f10dd6 0x2043608809132a 0x3d437386fd02e6)) (q (w 0x2bc00486f100ae 0x5ca002c0050dca 0x28ac0854081815e 0xd2c0f381f5046e) (w 0x43c10e812d03b6 0x1b82045c5b30fba 0x3d63748005138e 0x2a0c31d85630da1))) (q (q (w 0x2a54160808d06aa 0xb0c037410b8306 0x147414b82930436 0x60c16085b30216) (w 0x4d406a406f93ea 0x1b8404586e500de 0x1bac00486e900ae 0x248a037c3190d0a)) (q (w 0x1bc20d8475048e 0x1bc404080f50dfa 0x1be0048057000a 0x18a040c127067d) (w 0x7d40f389f113e6 0x119c22740639122 0x3562d986ed0a52 0x1bcc06a8485063d)))) (q (q (q (w 0x182c04080c9019a 0x79c0fa80630d82 0x1bc37387e71122 0x1bac342808b0dca) (w 0x1b8400486f100ae 0x2e82002c6e9000a 0x1f9c373806f883a 0x20606e80090de2)) (q (w 0x1f0a066c0d110cd 0x442068c4971252 0x1bcc37683f9023a 0x169c23a844b0b96) (w 0x1bec17989290b42 0x1b040688285087e 0x1b9c06686770202 0x2042d584f70fce))) (q (q (w 0x1bc402b85b30dd6 0x1406e80af0012 0x24fc00240818dfa 0xbca002c0810dca) (w 0x5cc00286f708ca 0x20606e87e70dce 0x1bec538854f1515 0x15c27480090de2)) (q (w 0x20604080050dee 0x2be04080051049 0x1bac05781390a05 0x29bc02b84e90012) (w 0x20600286f70102 0x20400285610ded 0x1bdc02b808115f2 0x16c3704005800a))))))) (q (q (q (q (q (q (w 0x15e17881e50fe2 0x15c14c887b0dcd 0x2437586e505b6 0x140db80050b8a) (w 0x14a407b40578dfa 0x111c207845f0dda 0x1fc406e81e50dc2 0x168424b82f305e2)) (q (w 0x1bcc2b285cb0b9e 0xd0455b835916e6 0x171400486f10dd6 0x16e00286fd00ae) (w 0x16c14c828d0dcd 0x16e00486f1000a 0x179c12886ab0531 0x24a41f9801b0dce))) (q (q (w 0xf3442185cf0b9a 0x47423380f70792 0x4c49186f30a52 0x16c1c683a10dda) (w 0x1bc437586850dfa 0x15c03280050012 0x15e32888428037 0x1202dc4751175)) (q (w 0x20600d86fb04e2 0x6c37d832d0009 0xe344e78104815f 0x10144098192819b) (w 0x117c37e80b3019a 0x1bb4419881b10b2 0x1b8417980dd081e 0xbc40f280811182)))) (q (q (q (w 0x1405786e705ba 0x1bec00486f10952 0x45c30540b38036 0x119c45385e7071a) (w 0x1a1404886f30a52 0x7ac0fd80650dd6 0xbcc06e840f0dda 0xbc40f288c10dc2)) (q (w 0x204059831b05ba 0x1bc425480af0dce 0x2600d86fb0012 0x140048267071d) (w 0x1600486f7087a 0x1d72004c8c500bd 0x714002401b865e 0x24619d80048103))) (q (q (w 0x2be3c086bd00a5 0xa4c3ae89390509 0x271c4fa83a913e2 0x1f1c3c086bd05aa) (w 0x230421040b3815e 0x1f1c059877104e2 0x158c32740af815e 0xa643ae87d50422)) (q (w 0x1e0435e8ba3152a 0x34624181c88167 0x13206ac41901ba 0x1ea207ac7810d7a) (w 0x2cc36f80f501aa 0xcac3ae40d5800a 0x1dc2085c8c101eb 0x1f1c085811784e2))))) (q (q (q (q (w 0x2bc002877101aa 0xccc448875c81ab 0x2bc002810b83de 0x49c5d187c6824f) (w 0x4e61608798824f 0x3540a6c13503ee 0xcec3e34173815e 0x271c0c184b68303)) (q (w 0xcbc3ae89f106fe 0x4d400286bd014a 0x9ac4bf41938582 0x1c442d441ad846a) (w 0xc5c10a81e0837b 0x4d40d680a30246 0x271c0c183430326 0x7944f882c106fe))) (q (q (w 0x12740c041939122 0x64c33680c70c16 0x22443f381f503ce 0x4d400287810d7a) (w 0x31e002801b109e 0x1aa0c0c04d0f51 0x1f543d4854f074e 0x1d743c086bd093a)) (q (w 0xcec3e380c7065e 0x49c0b987c1000a 0x1ae06a80af0e8e 0x1e0435e80630035) (w 0x1f1a093c005018f 0x49c0f7810b1732 0x1406a806b0dbe 0x394002406b815e)))) (q (q (q (w 0x5440368920815f 0x1e4206ac7bd02ae 0x142f981c111b6 0x42e3c086bd0bd6) (w 0x25601984490129 0x110401787a504ad 0x172c3d4854f0906 0x20ac2e68497055e)) (q (w 0x1af43c883bb08ce 0x1704019844900ca 0x2c3b8810b0f82 0x1ac38b87c70e8e) (w 0x7044b78004805f 0xbc39c88db0f52 0x1f1c16e810b0f82 0xbe3a3806b0e2e))) (q (q (w 0x121c085c36501a9 0x1d743a3806b0e2e 0x12093c0dd005e 0x120c0854151895e) (w 0x24d4555824c8217 0x47408587a908c2 0x1d743c081850762 0x1e4423380dd005e)) (q (w 0x1c5c3e38033024e 0xbe032874700d6 0x17ac002887d03bd 0x49c3c8802f0f82) (w 0xcbc002402f8f8e 0x49e2f587e90217 0xec408e80d70169 0xfe409387c1030a)))))) (q (q (q (q (q (w 0xb7c16e85cb0eba 0xbcc49485a10b4a 0x1f1c03287810f22 0x1d1c03587170066) (w 0x2543a3402f805e 0x35e0358717005e 0x22743d4807d078d 0x70446d8a5101fe)) (q (w 0x35c3e085eb000a 0x1af4017848700e6 0x1ac38b87470f02 0x7f420b402f8f8e) (w 0x17ac59087710f2a 0x35e3c086bd0936 0x1f1c19a88b701e9 0x16ac48c88a481eb))) (q (q (w 0x1ea42578a3d053a 0x14fc07a877102be 0x1b7c1e080d70f82 0x1ac38b87c7005e) (w 0x172c44282f881eb 0xbcc3d485a10742 0x3d400280e512f2 0xf0406b87c10a7e)) (q (w 0xbc36f87c70e2e 0x44408d40f580d6 0x153c1e781a30286 0x172c0fd8ad700a2) (w 0x16842d386111352 0x2ce417982f90c9e 0x1c5c3c086bd01ca 0x26bc54a89950f22)))) (q (q (q (w 0x1b7c3e3806501ea 0x83208ec06b005e 0x1ecc56b80510342 0xfe42b281110bc2) (w 0x16842d382df0b96 0x1e0435e82f31252 0x1f1c0328a95132a 0xe6c00d4051895e)) (q (w 0x3dc2e685cf1086 0x3a403c87b30762 0x26543c086bd01ba 0x6e00284af084e) (w 0x1e4400d805105f1 0x1f1c07a89af152a 0x13ec035802f0dbe 0x21a00dc11d000a))) (q (q (w 0x20ac45083bb109e 0x12bc00d8047077e 0x3d403587170e8e 0x84a00dc11d000a) (w 0x1ea403e895f0292 0x1e0435e84fb0036 0x3d44d7899500d6 0x6e3e3802f0dbe)) (q (w 0x77c56283910c9d 0x2a5400d87c11642 0x1b7c07a8791132a 0x1e0435e87c7005e) (w 0x1f040fe833a8037 0xa2c385811a805f 0x237c1bf814115a2 0x10a43b881a91616))))) (q (q (q (q (w 0x1794307801b01ca 0x2443c086bd132a 0x7fc0fe81ed0036 0x13a405a40518f82) (w 0x1ecc1d981b50772 0x11cc23589af0f52 0x18ac028845f08e2 0x26542f885e50c92)) (q (w 0x4d403287810d7a 0x1f0403581ff03da 0xbe017800480a3 0xb74043c2850eb9) (w 0x3d600d82f1087a 0x3d207bc3330009 0xa1400d411183fa 0x14407a411b8222))) (q (q (w 0xa8450740518f82 0x354431822f0196 0x2c24084830ff6 0x1ea4078809081eb) (w 0x224406e81e501ea 0x1b7c08d875d0fce 0x1c5c3a3811100a2 0x1463e0801b00d6)) (q (w 0x1416f842f0675 0x63406180f1111a 0xec428089350af2 0x6c03287810d7a) (w 0xcc2318415026a 0x30e3a3806b0e2e 0x14406180950f21 0x30e3a3806b0e2e)))) (q (q (q (w 0x6e4469840507fd 0x29c42a7839d01eb 0x30c3d484810906 0x2c3b880510036) (w 0x30e3a3806b0e2e 0x2542c8853d0fed 0x8cc1df816f0886 0x144061800b008e)) (q (w 0x1ae3a3806b0e2e 0x234c3ae81a901ed 0x1ea4538839d039e 0x30e3c086bd02be) (w 0xcb400289c90eb9 0x6c06187710672 0x6e03586df00a2 0x11c35788a10315))) (q (q (w 0x14641583bf0466 0x173c4218565082d 0x30e4ab800480d7 0x43a088c01b0672) (w 0xce4456411b83ca 0x30c00d83330eba 0x1ea4425839d0036 0x120c34588588187)) (q (w 0x30e00d82db0186 0x1d7414f8a3b0215 0x1e0435e811d90ae 0x24c413841278036) (w 0x49c3b88a710293 0x1dc2093c0c30f82 0x47409387a90222 0x1f0400d87810d7a)))))))) (q (q (q (q (q (q (q (w 0x72c45940c38186 0x6c3c086bd0382 0x298a088c0c30f8e 0xe8432680f9083e) (w 0x841d2869e81f3 0xbcc06e81568043 0x476088801b05b6 0x19e41bf80b11481)) (q (w 0xfbc39486d7016e 0x2a545558b7503a6 0x43c3b885e105ca 0xdd403e80f301c6) (w 0xbcc3c887a90f66 0x1af4243848308fa 0x6c16d80650f02 0x44427d80c30f8e))) (q (q (w 0x97c19740b18482 0x1eac3ae834d000a 0x1e0435e8857025a 0x125c05e41278036) (w 0x374093877100d6 0x2c408e807305e6 0x4d400d82db0222 0xd72035c0c30f8e)) (q (w 0x17ac0ef800510fa 0x1f1c3c0806b0f82 0x344002406b8186 0x3743c086bd00a6) (w 0x1ac38b801b0fba 0x1c5c3c086bd0302 0x215c04340b180d6 0x45c00d87810d7a)))) (q (q (q (w 0x6c26880b10f8e 0xcc2035c06b0e2e 0xd2c39140878486 0x2745918b0b069a) (w 0x39403c80050f66 0x1f7401181eb01ba 0xb6c3c086bd05e2 0x120403586df0036)) (q (w 0x167c143409d8f52 0x1ecc59181130b96 0x12bc2078079135e 0x3943f080050cca) (w 0x79401181eb01ba 0x1c5c17887dd132a 0x2743e38ba30aca 0xb6c03287810d7a))) (q (q (w 0x1ea403586df0036 0x31c0598770813b 0x44c31c81d30bc2 0x1425780790f66) (w 0x265401180dd01ca 0x1e0435e82f10fba 0x1ac36f801b05b6 0x2c63e0809d0f52)) (q (w 0xa143b888c30eb9 0x1f1c19d800504e2 0x1b7c00d809d0162 0xb6c4af87c100d6) (w 0x27603586df0036 0x2c623d84bd0d1d 0x1dea059cabb0009 0xe442df81ed01be))))) (q (q (q (q (w 0x172c59082f3004e 0x1f1c06b855d03be 0x6c16d87810d7a 0x9e03586df013a) (w 0x1ac36f80e5005d 0xbc404e802709f6 0x6e00d82db05e6 0x12013c3350009)) (q (w 0x554099402f81fe 0x704002406b80da 0x2f6433801a813b 0x6a061c8b70e05) (w 0x34619280c784aa 0x6a06bc4b30035 0x2c9c3b740ff8bb6 0x1a6403e87648223))) (q (q (w 0x1b3403e41178ebe 0x1d9a08ec6dd0d02 0x1e243b24127863a 0x5be13a87608267) (w 0x5ce382815f0e19 0x6065328a9f05e1 0x6163de847d121d 0x1dba0c5c7dd0e75)) (q (w 0x54403c418d8732 0x26a20c9c0dd01ca 0x2a94179813f003a 0x194432781a901ca) (w 0x64c179401d88e2 0x68e11c8098827f 0x10fc32984bd00b5 0x2004511841b08be)))) (q (q (q (w 0x4c351405b826a 0x106c02d801b1246 0x4e09a88011446 0x106c2588187072d) (w 0x4d400988011446 0x4e51184a30036 0x55c29c802d1215 0x1202dc10100c2)) (q (w 0x83c28b4061894e 0x6b61b4801a830f 0x17ba0dac5c10ead 0x240c4c241b98526) (w 0x19643b1819d0526 0x271c4fa803d1502 0x70658582410582 0x4ea0e2ca490ef1))) (q (q (w 0x29bc0b6815f0aba 0x4ee23282f3015e 0x4ee09d838503bd 0x1942e082dd13d9) (w 0x724197874a8393 0x14431680b483c3 0x127c0c8865d05f6 0x2e8c2e787070036)) (q (w 0x17140b681e10aca 0xfac1c58007070e 0x4ec3be815f0eee 0x189430140b580ca) (w 0xbe4568828b0402 0x28dc46f837f11a6 0x2d400281a901ca 0xc34e813b1616)))))) (q (q (q (q (q (w 0x20240094003800e 0x1df400180b588e6 0xe0af87770276 0x41c1d881d30181) (w 0x4ec3d140c185a6 0x1e9c1428788820f 0x2672083c1070323 0xf1c33e41e18212)) (q (w 0x164404d806d075a 0x1d4204dc2330252 0x1aa442b829f0216 0x7f639d81298eee) (w 0x1b4c3d1801b0136 0x284099409b820e 0x7f60fe83770036 0xeac4d283db0075))) (q (q (w 0xe44968883059e 0x19c10480850196 0x9f201cc67d0176 0xba411585490336) (w 0xa143a8403b8406 0x13b43d38abd0522 0xe400287770d52 0x6c094873b0076)) (q (w 0x41c369809b03fa 0xa4c54c40398f46 0x6ac0d287750a3a 0xc640fb810f06fe) (w 0x4cc16087770d52 0xe438683770f46 0xcec0ba87a68077 0xe4386803b000a)))) (q (q (q (w 0x1aa442840398f46 0xee3d382bb0eee 0xe601c843d0f45 0x82c1f280cd1065) (w 0x972033c5350576 0x1fdc016854f144e 0x11c10583e51066 0x2c0c3e4402d877e)) (q (w 0x20ac2bb83bb005a 0xe400d84030466 0x3a40f58722805b 0x62c1788b750c0e) (w 0x1cec3bb86a905b6 0x1eac32885ce810b 0x20cc3d3854f152a 0x1024042820b0786))) (q (q (w 0xe43bb86a9080e 0x19c3c2802d0e76 0x1e142398039077e 0x1d440688a1a80cf) (w 0x11f404387a70452 0xb439d87770d52 0x14cc03386d30f7a 0x6c01c83bf008e)) (q (w 0x173c203865080cf 0x153c08287ab152a 0xf0c1f288330f4e 0x1cec3bb86a90416) (w 0xe403383bb005a 0x14442c6402d8f0a 0x1242bb802d07ee 0x11c1df80670776))))) (q (q (q (q (w 0x6e2016c3770072 0x91455e81a505aa 0xdfc1fe87b90432 0x1ddc35482c103de) (w 0xcbc43a87508093 0x14c0028a950092 0x1c343c286a90eee 0x1e140248191005a)) (q (w 0x4ca016c02d0e1a 0x19f421285b105de 0x11c1fd8377045a 0x1372024c02d0072) (w 0xf4c21a82d7017e 0x145c1f083d507ae 0x1094245853d0cfa 0x1e2442985b1091e))) (q (q (w 0xfec11f853306ee 0x1242a0802d008e 0x1cea024c01b0072 0x262404c85df113e) (w 0x77442287c880cf 0x14dc29d8037040e 0x19c2bb858d0a9e 0xb411f848f1566)) (q (w 0x1f94024870d0582 0xde00d8039008e 0x214c3f883a5030d 0x8fc023803705b2) (w 0x1243868039005a 0x153c1ce8846806f 0x230444881e50a6e 0x124386802d0072)))) (q (q (q (w 0xb401b8750805b 0xde15a87b8805b 0x12600d88fd0f11 0x32458c82bf0115) (w 0x76c3ee834d0696 0x1ddc35488b9021e 0x1c34024873b005a 0x3dc07088e28093)) (q (w 0xdfc087802303d6 0x1cec1fb8b750fba 0x1aa41bb88fd050a 0x19e00d87890eee) (w 0x1eac085403b8076 0x1e243bb86a90076 0x1e2201dc0670f4e 0x2543a14085865e))) (q (q (w 0x7641f685250066 0x26a410082f303a6 0x16cc27d87770d52 0xdfa043c6270482) (w 0x148c3f187690b0e 0x16842d286d30b96 0x19f40c482f30142 0x21c00c800101de)) (q (w 0x193c302862d025e 0x2140028b390f06 0x9043c485b30072 0x6c01d873b0092) (w 0x2a5435487770106 0x603387a7005a 0x82c173826d1021 0x1ddc35480830002))))))) (q (q (q (q (q (q (w 0x19c3d380490072 0x63c4803b0e76 0x1a4200cc3450601 0xb601f80410c72) (w 0x258a01cc1b70035 0x56201dc10301f6 0x88a01fc00102be 0x10619d8005050a)) (q (w 0x12a40ac85d3073a 0x19e2d0813e8093 0x674272860710c1 0x7fc1948525132a) (w 0x19444781f703da 0x13a409d86b90efe 0x2b143b1837e810b 0x26540cb819d0b0e))) (q (q (w 0x10041d780850652 0x1ae43d8841b1246 0x216213813b0efe 0x158c0c9801d1251) (w 0x12c41cb81090aa6 0x19c2e5401d8836 0x1df435a87ad003a 0x11ac00980850f7e)) (q (w 0x4c404845f08e6 0x2ac28e401d88e6 0xb6c0a38ad113ba 0x237c179828b05ba) (w 0x122033c1a901ca 0x1260af8001026a 0x4024801d0035 0xdfc15d806702be)))) (q (q (q (w 0x1ad4041401d8352 0x5ec44840678efa 0x1ae417980df13e6 0xb74024813b0efe) (w 0x216197875a8107 0x12400e80050106 0x186433040838276 0x754191849f02b6)) (q (w 0x1f5407485e107f2 0x1f9c03188911086 0x1d5c2e082dd13e6 0x1df43df8995065e) (w 0x57c02480830d6a 0x73c041c01d000a 0x1d5a043c77d0d6a 0x21443df408b8666))) (q (q (w 0x74002815f0116 0xaec043877d0d6a 0x20e041843d0106 0x21e0af8001016a) (w 0x125c25780af1251 0x107417a801a8117 0x25c0b182c6812b 0x168404bc4b311e6)) (q (w 0x26620e85cb0036 0x194443f80970035 0x107454a80990ac6 0x22c001808302da) (w 0x21fa04bc15f0002 0x26654a85a10242 0x1a542f082bb0f35 0xbcc17880e9012a))))) (q (q (q (q (w 0x2a540e088750132 0x20c27d809703a2 0x404589950006 0xe00e800502be) (w 0x263c05b882b0e89 0xbc43d883bb03a6 0x17bc39189a9027e 0x1e3c3bf899500ca)) (q (w 0x256072810a8117 0xc1a48ad10eb6 0x147204bc049010e 0x27e4585832f0166) (w 0x1d6c04b837f0566 0x21c46980490006 0x22e207808a8133 0x1406e80e9095e))) (q (q (w 0x82c04c89c90fce 0x2c2c001815f0002 0x1241bf82b313f2 0x21c46980970106) (w 0xc46980490e2a 0x374074808a812f 0x69c58587e7068e 0x25c0d48005095e)) (q (w 0x82c35c815f0002 0x20c00180490e2a 0x140018049010a 0x20ca045c0970352) (w 0x7ec2a785670182 0x1ec13b827b03ca 0xc9c0be810904ca 0xa740b0878f01b6)))) (q (q (q (w 0x1ae403288a5002e 0x12bc42980790f62 0x6c00a874480f7 0x409a872316ea) (w 0x1ae4585808302be 0x560e880030efe 0x155c2bb898b0035 0xefc209878f0b1a)) (q (w 0x1ec4222844b0a9e 0xe9c5b78915147a 0x5401d807b00f2 0x1dfc38a81cf0eb6) (w 0xd0c00180830d72 0x12bc1bc81a70342 0x404b81a9000a 0x19404587c502be))) (q (q (w 0x4542564015810e 0x6c0af8001095e 0x6a4002808b002a 0x21bc3d84015812e) (w 0x1ebc09f81370b3e 0xcbc3ad82dd0fce 0x1ae43bf86090cd6 0x1402482b3034e)) (q (w 0x237c3e4837b06fa 0x2c2c001815f0002 0x21201dc08700ca 0xc3bf80630172) (w 0x28dc0028241007a 0xe0af803b002a 0xcec59881ef13f9 0x28dc4fa80050006)))))) (q (q (q (q (q (w 0xe01d80150582 0x28a200ac1530009 0xeea00cc019116e 0xee019882b0892) (w 0x6418180cf10ed 0x17041a282db00ca 0x1261ab80f88033 0x4a031c0010ec9)) (q (w 0x9c4092401388e6 0x1ee07888fa80f3 0xc1a041c00307b9 0xe2c21b40858076) (w 0xde0018036810f 0x432045c5b90b09 0x175400d40978a0e 0x26e1af801a8133))) (q (q (w 0x6a050c3590035 0xdc400d40ab89ea 0x2ce1b7801a815f 0x6a05ac3610035) (w 0xdac00d40b786c6 0x2ee2ee801a8173 0x6a05fc5d90035 0x58c002401b8bae)) (q (w 0x3260b280048183 0x12066c3390009 0x6fc00240cf8656 0x1607e800481a3) (w 0x22206dc16d02d5 0x5b4482408982da 0x6c34980fe81bf 0x28c13e84f281c3)))) (q (q (q (w 0x31620680c481d3 0x16034800502ad 0xbc407982df0ef5 0x2024031406985f2) (w 0x3e620e817681df 0x3ee0178151088d 0x20b207ec1ad017d 0x54441641038946)) (q (w 0x38606b80e0820b 0x153c2b2820b0a25 0x2e40d6823a820f 0x2a542b182688173) (w 0x1a64142876f0b96 0xb743a485a10ebe 0x7bc0fa81e705e6 0x250c086c2f903ee))) (q (q (w 0x14c08241158906 0x1a6424181150ede 0x41608680dd0ebe 0x1d2208ac1ef0121) (w 0x45417882dd01ee 0x18c078804d0ede 0x1d7c34c810d020a 0x4360fb8aa0820b)) (q (w 0x18c3b383b90051 0x4c238846b047e 0x290a014c6cb08be 0x169c2f884330862) (w 0x3b4109895f03ea 0xf040778115932a 0x114365875f0d32 0x153c086876b0052))))) (q (q (q (q (w 0x1b2a077c241020a 0x4863b081050106 0x14c3a480c90929 0x10743ea80d70946) (w 0x1a64090839d0ede 0x153c086876b0ebe 0x2e418840c981de 0x1d24084880d0626)) (q (w 0x279c0a182d90e66 0x18c076895f12aa 0x3bc3b080590192 0x4343b580290d96) (w 0x2e612081050a9e 0xa140d8807b0edd 0x187c2378a3f00aa 0x7bc16c87330e92))) (q (q (w 0x25544f38991022a 0x3b4022821312be 0x1b2c3af869900c6 0x904082802909f6) (w 0x20343f2867e80ab 0x50c3ee81090e66 0x11c2058095008e 0x2a5430081bc80f7)) (q (w 0x1d9c1c684fd080e 0x2d0c0c985190c92 0x22443f381e503ea 0x13ec3af86990b82) (w 0x1d2416e8045008e 0x164032812100f6 0xa402a86a50ec2 0x41436582410172)))) (q (q (q (w 0x326048876e812b 0x1ec3a489c9012a 0x1a943b080590242 0x414365802900aa) (w 0x2c72014c0b90482 0x245c4fd83950512 0x257402285a505c2 0x1d7c34c82f100b2)) (q (w 0x1dac0fb81050d96 0x109c0cb40458052 0x84c03140558d32 0x1dac0fb804500aa) (w 0xa608286cb0052 0x48c528829b0629 0x121403983bd04b2 0x26c07f40458456))) (q (q (w 0x1ee03f852e80ab 0x25605b80b50145 0x11b4367406d80da 0x12f400d40a39446) (w 0x2e60af8000816b 0x1d12014c0290e09 0xb7416d875b107e 0xbcc06e89b881df)) (q (w 0x18e2082c2db0b6e 0xfec00b410d8226 0x23ac27c41158846 0x11c1168115042a) (w 0x1efc23d82330e8a 0x43608686dc8243 0x121c1198745042a 0x8c43de8104824b))))))))) (q (q (q (q (q (q (q (q (w 0x43409282330e8a 0x8cc3a281210f62 0x43638a878f042a 0xc3b780ef05e1) (w 0x24d2077c53103ca 0x67c3a281130062 0x11ac07787a7031a 0x12c3d885b50dba)) (q (w 0x11c38a878f0a7e 0xebc4b2814e8063 0x2742a080ef81ba 0x118c24389570fba) (w 0x1cc29587a70e8a 0x1ec42da80310092 0x14fc023810d0096 0xc638a878f0f7e))) (q (q (w 0xbca024c09b0705 0x14e43d380f105b2 0x12c241805a8097 0xba417589630396) (w 0xb643f8404b8a72 0x1e429c800b0e2a 0x1644e0404b8096 0x4361a180c680b7)) (q (w 0x3fa090cb1b0eb5 0x2cc1874125897a 0x4be0d683108253 0x212a099c4bf01fd) (w 0x35c26d41378292 0x1f9c14287568277 0x212209fc09101e2 0x65406d41438b02)))) (q (q (q (w 0x35c24a814789b6 0x120c3fd8285083a 0x4fc3d181498902 0x4dc3b580030db2) (w 0x296a09bc2950122 0xdfc1a5813f869a 0x31a0a9c003025a 0x3cc3f34157835a)) (q (w 0xd144e3810f0032 0x586013876a8033 0x1efc3be86b50031 0xbc20b1c001026e) (w 0x3cc0718499010e 0x10542d482f30b9a 0x19435a87130066 0xc36c81370f7e))) (q (q (w 0x17040b18741093a 0x4085875705ba 0x4dc3df877d0d6a 0x120c09d400182c2) (w 0x274000816382a2 0x60b080030db2 0x43be86b500f9 0x5863d181370f7e)) (q (w 0x19a068c0d102c5 0x1dac09b87bf084e 0x346000816101a2 0x445b80cf0ead) (w 0x4dc3df80030ed6 0x15b42ad80568003 0x436c40578faa 0x4cc417400181a2))))) (q (q (q (q (w 0x4ce04d80d18706 0x43be86b500a5 0x58638981370f7e 0x43be86b50f55) (w 0x2520b1c1370f7e 0x20642418383057a 0x39407886d90f46 0x1dac0b0800101ba)) (q (w 0x1dac0b082cd0fba 0x159415c416382c6 0x1efc3be86b502cb 0x1d040b18001026e) (w 0xb9c0da8aa682c7 0x4dc3df82d90b5e 0xc44084804282d7 0x2ce43c183431092))) (q (q (w 0x904000877d0d6a 0xc36c803305f6 0x5ac09b87bf0f16 0xcc5db87a30906) (w 0x1efc00080030db2 0x10e0b18161026e 0x1b6400082990445 0x584021876b0016)) (q (w 0x2abc179416b82c6 0x5ac09b87bf0aca 0x1dac00586d901ca 0x58c0b080010086) (w 0x80c104866e8087 0x19bc08080d482d7 0x121c0b580450196 0xcc5db87a3123a)))) (q (q (q (w 0x1cc09b87bf0002 0x58c0b080030db2 0x2edc03340438086 0x400186d90066) (w 0x58402181370f7e 0x12f4098400182c6 0x20e418782eb00aa 0x2c0dd8813045e)) (q (w 0x12fc02a400b8136 0x2e00581328087 0x5840b180010ed6 0x11603084da8003) (w 0x1e5a030c1750001 0x173c2e584990b7e 0x19e59081ed03fe 0x1840b386890e0e))) (q (q (w 0xe340ef40cb8002 0x32c031848301f6 0x24438a40cb8002 0x40604e813a81f7) (w 0x4065814d0191 0x2064c0cb01f6 0x35c00d40cb887a 0x3ee470801b8aee)) (q (w 0x25a064c0cb0191 0x25e2da888f03d2 0x4c604880610edd 0x4c40fb80030271) (w 0x4c6000843d0002 0x1c1406480030d85 0x1a6402940c98262 0xaa407f41318ebe)))))) (q (q (q (q (q (w 0x2d625e80b509b6 0x120c01484e901f1 0x7dc12180a700c6 0xc3207cc1310ede) (w 0x1dbc07c815901ca 0x2b434140f98262 0x17dc339805d011a 0x1564284801f0abe)) (q (w 0x7cc46c89c30496 0x90c05a401f8ac2 0x3e4064405d88fa 0x29c03140ad8002) (w 0x2d6086837a814f 0x29e00080a70191 0x2a641bf82930751 0xb043bf877505aa))) (q (q (w 0x153c00d858c81f3 0xb0401e80f914e2 0x2b403080a70192 0xac364401b8002) (w 0x2b60868774814f 0x1c1434487070192 0x1d2200dc0010036 0x42ae87d50216)) (q (w 0x299c11781288193 0x151c00040f981aa 0x242064c0c90d32 0x3243b7810d92ae) (w 0xa04070892e8253 0x125c1c987610ba6 0x10542318a730866 0x3c4094873306ce)))) (q (q (q (w 0x400d82410122 0x1b2a094c0c90ede 0x1dbc03181290082 0x1fec0a340418192) (w 0x1b2a094c4810906 0x35c48881290446 0x1dbc0208091050a 0x1a5c00040418192)) (q (w 0x1dba094c0410193 0x1060208129052a 0x1ef2080cb6d0201 0x4242b9807b0166) (w 0x121c25c84bf089a 0x2b14128407b8066 0x2ce55088ab1556 0x1574489802d00cd))) (q (q (w 0x210448980b280cf 0x20144b880be8167 0xd342f782c506fe 0x38c56283430696) (w 0x57c179810f025a 0x2fe16d877f0d72 0x2fc3bf86b9053d 0x2ca05fc0670e8a)) (q (w 0x16d409e80b38aba 0x1aca094c03308c6 0x96426f814b0132 0x162c06a82ab080a) (w 0x27c2bb80ab0b1a 0x1544119850309ce 0x37424b81e5158a 0x22c414895b158e))))) (q (q (q (q (w 0x1ae41dd878f0726 0xcc23188410efe 0x5541e389628117 0x121c039800514a2) (w 0x22e04e808b013a 0x1e3c1a1807b01fd 0x16d420a8abf0eea 0xcc231877f0d72)) (q (w 0x18c05f81290116 0x57c033833680f7 0x277c503406780c6 0x3fc2bb84b90256) (w 0x1b240d682e701fa 0x16d40af855d0faa 0x1ec19b831d00ce 0x1872033c06302be))) (q (q (w 0x209c04e84db092e 0x18c2ae84bd08fa 0x274022407b80ce 0x1ae425e847d053e) (w 0x112401987450efe 0x6c020806700f6 0x1a0405940338002 0x57c000833702be)) (q (w 0x32c019804100c6 0x116086873c8067 0x19e39b8abf0121 0x19c24380ad0201) (w 0xb4022810d0e6a 0x18c019815f02b2 0x56402e80010082 0xcc020806302be)))) (q (q (q (w 0x6b40a180fc808b 0xbcc02f82d906ca 0x11404880f10fce 0x6c01980630002) (w 0x2019c033052a 0x116019848302f2 0xbec096810b0241 0x1043bf86b900bb)) (q (w 0x11435c877f053e 0x421e80410002 0x125c3458446808b 0x22ac30e838d0b42) (w 0xcc241800103be 0xbc0a880f880cf 0x47c129402f8906 0xd94173812f01aa))) (q (q (w 0xd0c32f81c70eb6 0x1dfc35c8775157a 0x109c0338745005e 0x11401984830002) (w 0x29a00dc0410036 0x1a042a388cd0632 0x400d86dd087a 0x24200dc0410006)) (q (w 0x740ac402f81f6 0x120c07a401d8292 0x282c0ac40458902 0x153c017801d008a) (w 0x104019801b14e2 0x76013801b8002 0x72c02480430745 0xce01c8744805f))))))) (q (q (q (q (q (q (w 0x22020c6890a8d 0x35c13740098532 0x2022c4830087 0x10400e801b0012) (w 0x1ec2004c01d0002 0x3c447f4041824a 0x12402287a68093 0x1c5419b81cb003a)) (q (w 0x7600d80010012 0x72024c7d50d91 0x7c3d340678192 0x400e82b70efe) (w 0x72c02280670e2a 0x7603383370036 0x7e380802f0d85 0xb2c11e82e90621))) (q (q (w 0xe8c164804b0246 0x72c04d838305a2 0x7c03083370e8a 0x200fc01d0036) (w 0x1c0200fc01f0ad6 0x7400d801f0072 0x7600d801d0066 0x7e22f80930025)) (q (w 0x2600086970011 0x3ac08480110f4d 0x1ec437a830303f2 0x29400f82e311ea) (w 0xd0c05080950eb6 0x4607f85b70efe 0x7401389c90019 0x25a006c0090036)))) (q (q (q (w 0x13c02d85050b46 0x11ac0f982b70ac2 0x1dfc25c84bd0f62 0x7400487150002) (w 0x443a2400d801a 0x2400680550e2a 0x2600d8001003a 0x40c06980db0929)) (q (w 0x9a006c4a3083a 0xac02f40118d2e 0x734241806a803b 0x6c0088000803f) (w 0x28400e80008023 0x4606380110036 0x1e200ec43d004d 0x1e9a015c7451476))) (q (q (w 0xcdc00f802f92ae 0x7e3a287b11646 0xce23e81e100fd 0xcc022c2230db9) (w 0x2841a18745003e 0x24008802b012a 0x11200fc0010036 0x9c14c83830396)) (q (w 0x6c0048011059a 0x72c068402b803e 0x1e9c2098a8c8067 0x1354443844d0282) (w 0x20bc1c181a1098a 0x11623584b9097e 0x125c07384a30f4d 0x15842c7840509be))))) (q (q (q (q (w 0x2ec2bb83830556 0x12e2db8113008a 0x223c0f28b710289 0xe0405582a70ac2) (w 0x2ec02581a11026 0x16dc2358113008a 0x7401986dd0082 0x443a2801f0056)) (q (w 0x2c000801b0012 0x6a004c01b0012 0x60008009067a 0x9a004c0030d8d) (w 0x13ec000400b9576 0x6e40480008023 0xb34131806d0705 0x7600083bf0416))) (q (q (w 0x21200fc30b0d85 0x2015c001033e 0x442b740338a36 0x11600882008083) (w 0x2025c2050001 0x3c000404f9142 0x15629e8000801f 0x202dc8950001)) (q (w 0x206c000405f88b2 0x19e298800080c3 0x2035c23f0001 0x14dc000406d8a82) (w 0x11e023800080f3 0x203dc8330001 0x1aec000407f9056 0x24e1df80008117)))) (q (q (q (w 0x204bc3fb0001 0xd400040998a56 0x26e1768000806b 0x204fc2830001) (w 0x102c0004085810a 0x2961f180008143 0x2053c3c30001 0x82c00040ad873a)) (q (w 0x14602880008167 0x6201dc03b0001 0x4401840198022 0x8601080008023) (w 0x2018c1150001 0x7bc53c4001820e 0x1ee190807a8177 0x2dc05fc0d901b5))) (q (q (w 0x35c42980ff092a 0x13c20e88030946 0x1b0a064c0470126 0x1f74072868100a6) (w 0x1252065c0270192 0x107406b80170182 0x24c0278077045a 0x3060a88067008e)) (q (w 0x2332068c0030051 0x30406886cb02e2 0x2e3400b40c18196 0x107440184a301ae) (w 0x24c0278077045a 0x1eaa03bc067008e 0x1dc01480030d02 0x30a03bc0cb0182)))))) (q (q (q (q (q (w 0x306067810f03de 0x15945d186890571 0x30603b807b0182 0xa400184d10d85) (w 0x1de03b80c100f6 0x9c06480530e01 0x30600487330d22 0x30403d8ba30e01)) (q (w 0x394067407780ee 0x1ccc0f282f916fa 0x1dc08d80090d8e 0x1f9431e40098b8a) (w 0x1c1c04983e1009e 0xd4c3a583cd00b2 0x11c03387730026 0xe2c1c28389070e))) (q (q (w 0x1cd4366811b0b6e 0x1ec383404f8012 0x19c3b98013144a 0x1b341c283870b8a) (w 0x1cd408d804f0012 0xd439940098012 0xc005876e8027 0x2e00486dd0e8a)) (q (w 0x2ec38a816900f5 0xb6c00d878f0016 0x2600486dd0e8a 0x3fc4888199017d) (w 0xcb406680d71006 0x240ac80030026 0x2e01c8009808e 0xa4009c0510011)))) (q (q (q (w 0xa2005c0030016 0x201c401401b80a2 0xd600480470142 0xd42a7806f0091) (w 0x2c36e8009008e 0xac5d186c2806b 0x1b2c009801e8057 0x1b7434080350056)) (q (w 0x2e00484270016 0x2400180390ebd 0x6a005c00b0d9a 0x2c0ac80030072) (w 0x16c00b40038012 0x2620e87e5013e 0x22a005c4d10e29 0x3404e40138462))) (q (q (w 0x10c06b8009032a 0xe00180470906 0x42004c0ab0025 0x12c229400d8482) (w 0x1cc0aa8005002e 0x1d42002c081090e 0xc009c77700ae 0x1b3434087ba8037)) (q (w 0x299400d801f92be 0x1400680cf004e 0xc404740058782 0x3602384bd0772) (w 0x42c00dc95f0239 0xc03181c305b6 0x9408481c48057 0x4d417980dd029e))))) (q (q (q (q (w 0x1ab43bc807c804b 0x5416d802508c6 0x1a4439a807c8063 0x19408b8031006b) (w 0x42c008800300c6 0xac24380730042 0xae00483c10482 0x1b3434080190d91)) (q (w 0xc031895f0d96 0xc0e1818d0063 0x21c448404394ca 0x126407980e306a6) (w 0x170420a85cd05e6 0x12634c87490ece 0x1ab43bc80190ea5 0xbcc077806c809f))) (q (q (w 0x1240278463020a 0x12600180630482 0x12642d4808716f9 0xbcc2e680f301c6) (w 0x1a4452f873d082a 0xc03182410092 0x13c39e404994ca 0x12408b802508c6)) (q (w 0x121c03980210022 0x18c0158a650086 0xf040048015000a 0x16120800300ca) (w 0x284c067801f0025 0x33c001802714ca 0x1d2c34a807c8023 0x4e2b28815116e)))) (q (q (q (w 0xd0c08489830365 0x1b410a8301060a 0xbcc06e81850776 0x9c53280130e8a) (w 0xc03280cf0022 0x460048015000a 0xb6c0c6810b0061 0xb6c00d80030386)) (q (w 0xc00880630386 0xed456481188027 0x1e5c323861103a6 0x2a540c780230c9e) (w 0x43c42087dd1556 0x1d200ac2db16ea 0x19cc39486d70afa 0x2a540968605069a))) (q (q (w 0xedc2fd86288037 0xe1c0038385008a 0x7e5ba801a800f 0x1d242e080010b95) (w 0x1d343b980188003 0x210a00cc7370d42 0x7c3988a5f04b6 0x28845558007010e)) (q (w 0xbc4179802301c6 0x2994000801908da 0x90403280470216 0xc09a80630126) (w 0x1d1402e876e8003 0x600086b90efe 0x1a64003c2db0f75 0x1f2200cc7330ebe)))))))) (q (q (q (q (q (w 0x234c51087d3027e 0xd415d856505b6 0x6600180630032 0x153c4028b910065) (w 0x7941a5834d0f26 0x234c087812d02a6 0x1dbc3c7846d0576 0x6435c877f0e8a)) (q (w 0x18c00981350002 0x19404980050022 0x3cc1a740018006 0x465d1870c800b) (w 0x1c1c34480070e01 0x2e8c0018011000f 0x445d180068027 0x2e0058744800f))) (q (q (w 0x40018027000e 0x1a2400a8700800f 0x1940b987050e0e 0x4600183c100c6) (w 0x18c4c388930099 0x118c4b48a48802b 0x1324179877901ba 0x5404e848705b6)) (q (w 0xc03180470162 0x1cd4026401580d6 0x4401680150033 0x46001806300ca) (w 0x54c0f2854f00f1 0x1dbc38a82c1021e 0x4435c877f0e8a 0x2dd4555801a8023)))) (q (q (q (w 0x1c1438387010e12 0xf2a00ac00300c6 0xe143b98793100a 0x27d45ba834d070e) (w 0xa40af89c70992 0x5400c800300c6 0x560018063005a 0x89c33885450081)) (q (w 0x1e4c40289270b26 0x79c1a5834d01c6 0xbcc002837f02a6 0xb04087812d08da) (w 0x1e3c38a82db02be 0x1ae43bf87450ede 0xc0318011002a 0x14009800a800b))) (q (q (w 0x1c32000c001000e 0x163bb86a900a6 0x204c00e8acd0fb9 0x59400180630012) (w 0x1e00187770d52 0x1a005c54f0149 0x24ec39d400792ae 0xba003c0070006)) (q (w 0x1c008c7450006 0xc00240078002 0x1c02009c957000b 0x4c3488735009a) (w 0x40038011000a 0x16025800e8003 0x312003c24f0019 0x3604b808900e2))))) (q (q (q (q (w 0x5c2128b8d0135 0x1412180d700be 0x2dc04a882f001a 0x24c0048813018e) (w 0x3341388003008e 0xc3f8870c800b 0x255c1388a65000a 0x141968181019a)) (q (w 0x18a002c00104e2 0x3607b800312ae 0x3439982bb0169 0x12c030400d814e) (w 0x104404b83d9002e 0x21e426f84db084a 0x1f6c52b84bf0486 0x2400680c706e6))) (q (q (w 0x2cc43804009808e 0x18c006c0f112ae 0x3407b400f8006 0x240018063050a) (w 0x46056884a801b 0x35c243809d09b5 0x3c5b68029007e 0xc00280090022)) (q (w 0x27426f400f8002 0x2db4014803f01ae 0x3c20880df0006 0x3406387db0022) (w 0x600080050012 0x2ac0d140058072 0x25c0ae4009808e 0xc5c05780e8801b)))) (q (q (w 0x1f408480b3001a 0x261c09e89351126 0x1fc00383af024e 0x19403180470466) (w 0x1e001806b0012 0x132007c1730d85 0xa40af803d0d9a 0x6340008007001e)) (w 0x1e001800500c6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491046),(1,1744998),(2,1581158),(3,138551955226726),(4,127555631177830),(5,882798443012866092),(6,8338833654255508152489),(7,954868685394346024),(8,2072620),(11,10872832132),(20,105564391391296),(27,35737148137500),(29,900820542130692198),(30,11274821639),(31,139102449238081),(34,10773096719422698307588),(35,1859686),(38,562996687095013382),(42,761199607564877926),(48,107763482263654),(49,14228652116),(50,119),(52,32039670508590061733429254),(53,15638012006),(62,562996687095046150),(63,108863933456486),(65,864731263649783833),(66,109963445084262),(72,16978903068),(75,124258304204933),(76,824251650810118246),(77,14094319718),(81,954873082366599253),(92,14227611673),(94,12550856854),(112,103),(123,16980074524),(133,12549718044),(136,1135028616360886336),(142,1134990674685698072),(156,292756518183600152),(171,1532087),(172,16979787800),(183,954873085051469896),(191,549474892626935839),(198,1135023667216056444),(228,8389156923),(248,990908478737547305),(265,5704548377),(281,100616656707686),(313,102266259726381),(362,1787965338701504518),(474,179227241021511),(475,653658939804252231110171492356),(580,968384433085423718),(654,19042721724462630468452358),(677,105565599039508),(753,213862125764674),(754,14499438098204019703812),(758,220459195531330),(764,3252489),(803,3252551),(807,217710416461890),(957,32039338422143145293692932),(996,4362584109),(1000,23488880663),(1011,483348),(1056,696339),(1097,116558433812547),(1123,328785314464317460),(1167,88859811120687052333850632),(1178,4353827965997123420182),(1181,8389304349),(1218,1513269952768245776),(1235,67074169061402),(1236,1787965339372404740),(1251,4362584105),(1252,3959660569),(1262,48380189507591),(1354,1024107),(1365,8389304397),(1380,51682885673030),(1420,14647012054643261980678),(1432,3020234772),(1462,16980353052),(1489,8388976681),(1498,5906276357),(1500,32643321635539201055457286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x277403e810b0a95 0xc03180b901da 0xe3400585ce8027 0x17e417983b7085a) (w 0x1a4327877b03ae 0x2aac54a8841176a 0xebc009811d0d02 0x5bc449824100fe)) (q (w 0xc03180a3031a 0x7c408480bc8017 0x2e40768111118e 0x1a04026401380c6) (w 0x224c005800f0026 0x4003816f0146 0xc0028063031a 0x14031818d1276))) (q (q (w 0x1cc04c40078006 0x1f4449a400b8076 0x199c32383b51592 0x2a5455585ed0c9e) (w 0x3e383870f08c6 0x7243a58ba30215 0x1224007803d009a 0x3e032800b0782)) (q (w 0x17040bf815b134d 0x26a40ea810b0e06 0x188c30b8bb5008a 0x17b4327806908da) (w 0x210438387090bc6 0x724085874a8027 0x1f2009c013009a 0x2aac00980370e0e)))) (q (q (q (w 0x2c007803d152a 0x234054891e801f 0x179430f862b035e 0x271c42081831632) (w 0x4e41bf81f503ce 0x1ae43bf87150582 0x4d417d8029001e 0x2c001800500c6)) (q (w 0x10ca007c001000e 0x2614124846d078a 0x196414b82930b26 0x6944e382d50a3a) (w 0xbcc1bf85a70356 0x1dfc38a82c10fce 0x3c4014893b0d72 0x14031800b001e))) (q (q (w 0x417d8003000e 0x5c02a81e2800f 0x34139809b084a 0xa4119807f012e) (w 0x1ac048800901ee 0x260038001008e 0x24404180850e09 0x564001800902de)) (q (w 0x182004c001000e 0xe34014821303ca 0xb9c04d84130866 0x3b400489c90e92) (w 0x564002806308e2 0xc0038001007e 0x3c459887028013 0x3e0088006801b))))) (q (q (w 0xdfc3e4803d1771 0x174c2a780290576 0x2c09a800716da 0x3c00280010012) (w 0x1f9c0ab800c800f 0x18c007800701e2 0xc004800b000a 0xe10002)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h48 h52 h56 h58 h60 h63 h64 h92 h94 h109 h120 h122 h123 h125 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z887,(R u37 (R u7 Z1973 7) 37),Z3382⟩,⟨Z285,(R u94 Z1120 94),Z2260,Z3895⟩,⟨Z481,(R (R Z1363 u28 28) u155 155),Z2560,Z3982⟩,⟨(R u7 Z710 7),(R u94 Z1646 94),(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z4101 u63 63)⟩⟩,⟨⟨(R u1 Z41 1),Z935,(R u121 (R u109 Z2102 109) 121),Z3472⟩,⟨(R u71 Z328 71),(R u71 Z1169 71),(R (R Z2353 u45 45) u48 48),Z3915⟩,⟨Z523,(R (R Z1471 u30 30) u157 157),(R (R Z2615 u52 52) u179 179),Z4005⟩,⟨Z758,Z1752,(R u57 Z2925 57),(R Z4133 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z970,(R Z2166 u122 122),Z3635⟩,⟨(R u71 Z369 71),(R u56 Z1200 56),(R u109 Z2412 109),Z3939⟩,⟨(R (R Z569 u28 28) u140 140),(R u94 (R Z1551 u90 90) 94),(R (R Z2694 u120 120) u124 124),Z4044⟩,⟨Z797,Z1818,(R u57 Z3112 57),(R Z4157 u63 63)⟩⟩,⟨⟨Z178,(R Z1021 u92 92),Z2225,Z3749⟩,⟨(R u26 Z446 26),(R u57 (R u26 Z1245 26) 57),(R Z2485 u128 128),Z3960⟩,⟨Z631,Z1588,(R u56 Z2766 56),Z4067⟩,⟨(R u65 Z849 65),Z1866,Z3317,(R u65 Z849 65)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z902,(R u56 Z2030 56),Z3390⟩,⟨(R (R Z298 u69 69) u102 102),(R u7 Z1135 7),(R Z2274 u124 124),Z3899⟩,⟨Z493,Z1378,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3987⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1677 1) 37),(R u56 Z2875 56),(R Z4107 u48 48)⟩⟩,⟨⟨(R u65 Z63 65),Z944,Z2124,Z3495⟩,⟨(R u7 Z339 7),(R u71 Z1175 71),(R u109 Z2361 109),Z3921⟩,⟨Z531,(R u94 Z1528 94),Z2627,(R Z4010 u48 48)⟩,⟨Z770,(R (R Z1760 u97 97) u102 102),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4139 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z995 u28 28) u52 52) u148 148),Z2170,Z3651⟩,⟨(R u1 Z389 1),Z1210,(R u109 Z2420 109),Z3944⟩,⟨Z577,Z1556,(R u37 Z2710 37),Z4050⟩,⟨Z802,(R (R Z1839 u52 52) u164 164),(R (R (R Z3179 u58 58) u64 64) u190 190),Z802⟩⟩,⟨⟨Z182,(R Z1049 u5 5),Z2232,Z3756⟩,⟨(R u26 Z454 26),(R u121 Z1276 121),(R u57 Z2490 57),Z3965⟩,⟨(R u109 Z644 109),Z1592,Z2770,(R Z4072 u48 48)⟩,⟨Z868,(R u37 Z1873 37),Z3322,Z868⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z912 u90 90),(R (R (R Z2060 u102 102) u103 103) u120 120),Z3425⟩,⟨(R u7 Z314 7),(R u7 Z1143 7),(R u109 (R u101 Z2317 101) 109),Z3905⟩,⟨Z500,(R (R Z1390 u92 92) u123 123),(R Z2588 u122 122),(R Z3992 u48 48)⟩,⟨(R u71 Z736 71),Z1724,(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z4113 u63 63)⟩⟩,⟨⟨(R u65 Z68 65),Z950,(R (R Z2140 u58 58) u170 170),Z3506⟩,⟨(R u7 Z343 7),Z1187,Z2368,(R Z3925 u48 48)⟩,⟨Z541,(R u94 Z1535 94),(R Z2641 u123 123),Z4034⟩,⟨(R Z782 u48 48),Z1773,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4145⟩⟩,⟨⟨Z156,Z1002,(R Z2195 u171 171),Z3666⟩,⟨(R u65 Z415 65),Z1222,Z2463,Z3949⟩,⟨(R Z595 u92 92),Z1565,(R u56 Z2754 56),Z4056⟩,⟨Z811,(R (R Z1844 u52 52) u164 164),(R u94 Z3204 94),Z811⟩⟩,⟨⟨Z186,(R (R Z1072 u69 69) u117 117),(R u60 Z2239 60),Z3810⟩,⟨(R u26 Z459 26),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z2503 57),Z3971⟩,⟨Z656,Z1598,Z2797,(R Z4078 u63 63)⟩,⟨Z876,(R u37 Z1907 37),Z3327,Z876⟩⟩⟩,⟨⟨⟨Z35,Z922,(R u57 Z2080 57),Z3449⟩,⟨(R u71 Z319 71),(R u71 Z1158 71),Z2346,Z3909⟩,⟨Z515,Z1447,(R Z2592 u122 122),Z4000⟩,⟨(R u71 Z745 71),Z1732,(R u57 Z2920 57),Z4120⟩⟩,⟨⟨Z87,Z961,Z2148,Z3610⟩,⟨(R u71 Z363 71),Z1196,Z2382,Z3935⟩,⟨Z548,(R u94 Z1542 94),Z2676,Z4039⟩,⟨Z791,Z1799,(R u57 Z3013 57),(R Z4151 u48 48)⟩⟩,⟨⟨Z161,(R Z1017 u92 92),(R Z2220 u123 123),Z3691⟩,⟨(R u65 Z430 65),Z1235,Z2472,Z3954⟩,⟨Z599,Z1583,Z2760,Z4060⟩,⟨(R u1 Z821 1),Z1855,(R (R (R Z3259 u123 123) u125 125) u128 128),(R u1 Z821 1)⟩⟩,⟨⟨Z190,(R (R Z1098 u30 30) u150 150),Z2253,Z3824⟩,⟨Z470,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u121 Z2529 121),Z3975⟩,⟨(R u94 Z690 94),Z1614,(R u56 Z2807 56),Z4087⟩,⟨Z880,(R u37 Z1913 37),Z3353,Z880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z891,(R u37 (R u7 Z1974 7) 37),Z3384⟩,⟨Z287,Z1125,Z2262,Z3896⟩,⟨Z484,(R (R Z1364 u28 28) u155 155),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3983⟩,⟨(R u7 Z713 7),(R (R Z1657 u92 92) u128 128),(R (R (R Z2856 u103 103) u117 117) u120 120),Z4103⟩⟩,⟨⟨(R u1 Z43 1),Z938,(R u121 Z2106 121),Z3488⟩,⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R u71 Z1171 71),(R u109 Z2356 109),Z3916⟩,⟨Z525,(R (R Z1472 u30 30) u157 157),(R (R Z2616 u52 52) u179 179),Z4006⟩,⟨Z759,Z1753,(R u57 Z2926 57),Z4134⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z971,(R Z2167 u122 122),Z3641⟩,⟨(R u71 Z370 71),(R u56 Z1201 56),Z2414,Z3940⟩,⟨(R (R Z570 u28 28) u140 140),Z1553,(R (R Z2698 u120 120) u124 124),Z4045⟩,⟨Z799,Z1825,(R u57 Z3123 57),Z4160⟩⟩,⟨⟨Z179,(R Z1022 u92 92),(R u60 Z2226 60),Z3752⟩,⟨(R u26 Z450 26),(R u57 Z1248 57),(R Z2486 u128 128),Z3961⟩,⟨(R u109 Z632 109),Z1589,(R u56 Z2767 56),Z4068⟩,⟨Z859,Z1867,Z3318,Z859⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z903,(R Z2033 u48 48),Z3412⟩,⟨(R u7 Z304 7),(R u7 Z1137 7),(R u109 (R u101 Z2307 101) 109),Z3900⟩,⟨Z496,Z1384,Z2570,Z3988⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1678 1) 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4108⟩⟩,⟨⟨(R u65 Z64 65),Z945,Z2130,Z3500⟩,⟨(R u7 Z340 7),Z1182,(R u109 Z2362 109),Z3922⟩,⟨Z535,(R u94 Z1529 94),Z2630,Z4011⟩,⟨Z772,(R (R Z1761 u97 97) u102 102),(R u121 Z2942 121),(R Z4140 u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z996 u28 28) u52 52) u148 148),(R Z2191 u171 171),Z3661⟩,⟨(R u1 Z395 1),Z1213,(R u109 Z2424 109),Z3945⟩,⟨Z581,Z1558,(R u37 Z2719 37),Z4051⟩,⟨Z803,(R (R Z1841 u52 52) u164 164),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z803⟩⟩,⟨⟨Z183,Z1050,(R u60 Z2233 60),Z3757⟩,⟨Z455,(R u121 Z1277 121),(R u57 Z2493 57),Z3966⟩,⟨(R Z646 u69 69),Z1594,Z2771,Z4073⟩,⟨(R u26 Z869 26),(R u37 Z1874 37),Z3323,(R u26 Z869 26)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z916 u90 90),Z2064,Z3443⟩,⟨(R u7 Z315 7),(R u7 Z1146 7),(R u109 (R u101 Z2320 101) 109),Z3906⟩,⟨Z503,(R (R Z1391 u92 92) u123 123),(R Z2589 u122 122),Z3993⟩,⟨(R u71 Z739 71),Z1726,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4114⟩⟩,⟨⟨(R u65 Z69 65),Z952,(R (R Z2141 u58 58) u170 170),Z3519⟩,⟨(R u7 Z344 7),(R u56 Z1191 56),Z2371,(R Z3926 u48 48)⟩,⟨Z545,(R u94 Z1536 94),(R Z2642 u123 123),Z4035⟩,⟨Z785,Z1787,(R u60 (R u57 Z3001 57) 60),(R Z4146 u63 63)⟩⟩,⟨⟨Z157,Z1003,(R Z2196 u171 171),Z3668⟩,⟨(R u65 Z418 65),Z1225,Z2465,Z3951⟩,⟨(R Z596 u92 92),(R Z1577 u63 63),(R u56 Z2755 56),Z4057⟩,⟨(R u1 Z814 1),Z1845,(R (R (R Z3205 u122 122) u125 125) u128 128),(R u1 Z814 1)⟩⟩,⟨⟨Z187,(R (R Z1073 u69 69) u117 117),(R u60 Z2243 60),Z3820⟩,⟨(R u26 Z460 26),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2511,Z3972⟩,⟨Z659,Z1600,(R (R (R Z2802 u102 102) u117 117) u120 120),Z4079⟩,⟨Z877,(R u37 Z1908 37),Z3328,Z877⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z924,(R u121 Z2093 121),Z3469⟩,⟨(R u71 Z320 71),(R u71 Z1163 71),Z2348,Z3910⟩,⟨Z519,(R (R Z1468 u30 30) u157 157),(R Z2593 u122 122),Z4001⟩,⟨(R u71 Z748 71),Z1734,(R u57 Z2922 57),Z4128⟩⟩,⟨⟨Z88,Z964,Z2154,Z3612⟩,⟨(R u71 Z366 71),(R u56 Z1197 56),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3936⟩,⟨Z557,(R u94 Z1546 94),Z2677,Z4041⟩,⟨Z794,(R (R Z1813 u97 97) u103 103),(R u57 Z3014 57),(R (R Z4152 u48 48) u63 63)⟩⟩,⟨⟨Z162,(R Z1018 u92 92),(R Z2221 u123 123),Z3696⟩,⟨Z436,(R u57 (R u26 Z1239 26) 57),(R Z2482 u128 128),Z3955⟩,⟨(R (R Z621 u5 5) u45 45),Z1584,Z2762,Z4063⟩,⟨(R u65 Z840 65),Z1856,(R (R (R Z3260 u123 123) u125 125) u128 128),(R u65 Z840 65)⟩⟩,⟨⟨Z247,(R (R Z1100 u30 30) u150 150),Z2254,Z3854⟩,⟨Z473,Z1341,Z2541,Z3978⟩,⟨(R u94 Z697 94),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u56 Z2813 56),(R Z4089 u48 48)⟩,⟨(R u26 Z881 26),(R u37 Z1914 37),Z3357,(R u26 Z881 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z894,Z2011,Z3385⟩,⟨Z290,Z1129,Z2264,Z3897⟩,⟨(R Z487 u90 90),(R (R Z1365 u28 28) u155 155),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3984⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1666 1) 37),(R u56 Z2862 56),Z4105⟩⟩,⟨⟨(R u1 Z44 1),Z940,(R u121 (R u109 Z2109 109) 121),Z3489⟩,⟨Z334,(R u71 Z1172 71),(R u109 Z2358 109),Z3917⟩,⟨Z526,(R u94 Z1474 94),(R (R Z2618 u52 52) u179 179),Z4008⟩,⟨Z761,Z1754,(R u57 Z2927 57),Z4135⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z992 u28 28) u52 52) u148 148),(R Z2168 u122 122),Z3644⟩,⟨Z386,(R u56 Z1202 56),Z2415,Z3941⟩,⟨(R (R Z571 u28 28) u140 140),Z1554,(R u37 Z2703 37),Z4048⟩,⟨Z800,Z1831,Z3158,(R Z4161 u63 63)⟩⟩,⟨⟨Z180,Z1023,Z2227,Z3753⟩,⟨(R u26 Z452 26),(R u57 Z1251 57),(R Z2487 u128 128),Z3963⟩,⟨(R u109 Z635 109),Z1590,(R u56 Z2768 56),Z4070⟩,⟨Z864,Z1868,Z3319,Z864⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z906,Z2055,Z3415⟩,⟨(R u7 Z305 7),(R u7 Z1139 7),(R u109 (R u101 Z2311 101) 109),Z3901⟩,⟨Z497,(R Z1388 u92 92),Z2573,Z3990⟩,⟨(R u7 Z723 7),Z1712,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4109⟩⟩,⟨⟨(R u65 Z65 65),Z947,Z2135,Z3501⟩,⟨(R u7 Z341 7),Z1184,(R u109 Z2365 109),Z3923⟩,⟨Z538,(R u94 Z1530 94),Z2636,Z4015⟩,⟨Z775,(R (R Z1763 u97 97) u102 102),(R u121 Z2943 121),Z4141⟩⟩,⟨⟨Z141,Z997,(R Z2193 u171 171),Z3663⟩,⟨(R u1 Z396 1),Z1219,Z2427,Z3946⟩,⟨(R Z593 u92 92),Z1559,(R Z2722 u181 181),Z4053⟩,⟨Z804,(R (R Z1842 u52 52) u164 164),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z804⟩⟩,⟨⟨Z184,Z1054,(R u60 Z2237 60),Z3773⟩,⟨(R u26 Z456 26),(R u121 Z1279 121),(R u57 Z2497 57),Z3968⟩,⟨Z652,Z1595,Z2773,Z4074⟩,⟨(R u26 Z873 26),(R u37 Z1880 37),Z3324,(R u26 Z873 26)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z917,(R u57 Z2067 57),Z3445⟩,⟨(R u7 Z316 7),(R u7 Z1148 7),(R (R u109 Z2325 109) u125 125),Z3907⟩,⟨Z512,(R (R Z1392 u92 92) u123 123),Z2590,Z3997⟩,⟨(R u71 Z740 71),Z1728,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4116⟩⟩,⟨⟨(R u65 Z70 65),Z954,(R (R Z2143 u58 58) u170 170),Z3608⟩,⟨(R u71 Z361 71),Z1193,Z2374,Z3927⟩,⟨Z546,(R u94 Z1540 94),(R Z2644 u123 123),Z4036⟩,⟨Z788,Z1788,(R u60 (R u57 Z3002 57) 60),(R Z4147 u48 48)⟩⟩,⟨⟨Z158,Z1008,(R Z2217 u123 123),Z3670⟩,⟨(R u65 Z424 65),(R Z1231 u120 120),Z2466,Z3952⟩,⟨(R Z597 u92 92),(R Z1579 u63 63),(R u56 Z2757 56),(R Z4058 u48 48)⟩,⟨(R u1 Z817 1),Z1846,Z3257,(R u1 Z817 1)⟩⟩,⟨⟨Z188,Z1076,Z2250,Z3821⟩,⟨Z462,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u121 Z2516 121),(R Z3973 u48 48)⟩,⟨Z663,Z1603,(R (R (R Z2803 u102 102) u117 117) u120 120),Z4081⟩,⟨(R u26 Z878 26),(R u37 Z1910 37),Z3351,(R u26 Z878 26)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z926,(R u121 (R u109 Z2096 109) 121),Z3470⟩,⟨(R u71 Z321 71),(R u71 Z1165 71),Z2349,Z3911⟩,⟨Z520,(R (R Z1469 u30 30) u157 157),Z2594,Z4002⟩,⟨(R u71 Z749 71),Z1735,(R u57 Z2923 57),(R Z4130 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z966,Z2161,Z3613⟩,⟨(R u71 Z367 71),(R u56 Z1198 56),(R u109 Z2409 109),(R Z3937 u63 63)⟩,⟨Z564,(R u94 (R Z1547 u90 90) 94),Z2683,Z4042⟩,⟨Z795,(R (R Z1814 u97 97) u103 103),(R u57 Z3015 57),Z4153⟩⟩,⟨⟨Z163,Z1019,(R Z2222 u123 123),Z3745⟩,⟨Z440,(R u57 (R u26 Z1242 26) 57),Z2483,Z3958⟩,⟨(R (R Z625 u5 5) u45 45),Z1585,(R u56 Z2764 56),(R Z4064 u63 63)⟩,⟨(R u65 Z843 65),Z1858,(R (R Z3262 u123 123) u128 128),(R u65 Z843 65)⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1102 u30 30) u150 150),Z2256,Z3866⟩,⟨Z477,Z1358,Z2547,(R Z3979 u63 63)⟩,⟨Z700,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2832 u63 63),Z4091⟩,⟨(R u26 Z882 26),(R u37 (R u7 Z1962 7) 37),Z3359,(R u26 Z882 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z897,(R u56 Z2023 56),Z3386⟩,⟨(R (R Z297 u69 69) u102 102),(R u7 Z1132 7),Z2267,Z3898⟩,⟨(R Z491 u90 90),(R (R Z1366 u28 28) u155 155),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3985⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1672 1) 37),(R u56 Z2863 56),Z4106⟩⟩,⟨⟨(R u1 Z45 1),Z943,Z2117,Z3491⟩,⟨(R u7 Z337 7),(R u71 Z1174 71),(R u109 Z2359 109),Z3919⟩,⟨Z529,(R Z1499 u125 125),(R (R Z2619 u52 52) u179 179),Z4009⟩,⟨Z764,Z1758,(R u57 Z2928 57),Z4138⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z994 u28 28) u52 52) u148 148),(R Z2169 u122 122),Z3645⟩,⟨Z387,Z1209,Z2418,Z3943⟩,⟨(R (R Z572 u28 28) u140 140),Z1555,(R u37 Z2706 37),(R Z4049 u63 63)⟩,⟨Z801,Z1836,Z3166,(R Z4167 u63 63)⟩⟩,⟨⟨Z181,Z1032,(R u60 Z2231 60),Z3754⟩,⟨Z453,(R u121 Z1274 121),Z2488,Z3964⟩,⟨Z637,Z1591,(R u56 Z2769 56),Z4071⟩,⟨(R u26 Z866 26),Z1869,Z3321,(R u26 Z866 26)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z909,(R (R (R Z2058 u102 102) u103 103) u120 120),Z3424⟩,⟨(R u7 Z306 7),(R u7 Z1141 7),(R u109 (R u101 Z2313 101) 109),Z3902⟩,⟨Z499,(R (R Z1389 u92 92) u123 123),Z2579,Z3991⟩,⟨(R u7 Z725 7),Z1723,(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4112⟩⟩,⟨⟨(R u65 Z67 65),Z948,(R (R Z2138 u58 58) u170 170),Z3505⟩,⟨(R u7 Z342 7),(R u56 Z1186 56),Z2367,Z3924⟩,⟨Z540,(R u94 Z1534 94),Z2639,(R Z4016 u63 63)⟩,⟨(R Z780 u48 48),Z1765,(R u121 Z2944 121),Z4142⟩⟩,⟨⟨Z155,Z999,(R Z2194 u171 171),Z3665⟩,⟨(R u1 Z398 1),Z1220,Z2462,Z3948⟩,⟨Z594,Z1564,Z2753,Z4054⟩,⟨Z805,(R (R Z1843 u52 52) u164 164),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z805⟩⟩,⟨⟨Z185,Z1060,Z2238,Z3774⟩,⟨(R u26 Z457 26),(R u121 Z1280 121),(R u57 Z2499 57),Z3969⟩,⟨Z653,Z1597,Z2778,Z4077⟩,⟨(R u26 Z875 26),(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3325,(R u26 Z875 26)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z919,(R u57 Z2074 57),Z3446⟩,⟨(R u7 (R Z317 u5 5) 7),(R u7 Z1149 7),Z2329,Z3908⟩,⟨Z514,(R Z1393 u123 123),(R Z2591 u122 122),(R Z3998 u63 63)⟩,⟨(R u71 Z742 71),Z1729,(R u57 Z2919 57),(R Z4118 u48 48)⟩⟩,⟨⟨(R u65 Z71 65),Z958,Z2145,Z3609⟩,⟨(R u71 Z362 71),(R u56 Z1195 56),(R Z2381 u102 102),Z3928⟩,⟨Z547,(R u94 Z1541 94),(R Z2646 u123 123),Z4038⟩,⟨Z790,Z1791,(R u60 (R u57 Z3003 57) 60),(R Z4148 u48 48)⟩⟩,⟨⟨Z160,Z1012,(R Z2219 u123 123),Z3690⟩,⟨(R u65 Z427 65),(R Z1232 u120 120),Z2468,(R Z3953 u48 48)⟩,⟨(R Z598 u92 92),Z1580,Z2758,Z4059⟩,⟨(R u1 Z819 1),Z1848,(R (R (R Z3258 u123 123) u125 125) u128 128),(R u1 Z819 1)⟩⟩,⟨⟨Z189,(R (R Z1097 u30 30) u150 150),Z2251,Z3823⟩,⟨Z467,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u121 Z2523 121),Z3974⟩,⟨(R (R Z673 u30 30) u142 142),Z1606,Z2806,Z4085⟩,⟨(R u26 Z879 26),(R u37 Z1911 37),Z3352,(R u26 Z879 26)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z932,(R u121 Z2100 121),Z3471⟩,⟨(R u71 Z327 71),(R u71 Z1167 71),(R (R Z2351 u45 45) u48 48),Z3913⟩,⟨Z522,(R (R Z1470 u30 30) u157 157),Z2613,Z4003⟩,⟨(R u71 Z751 71),Z1737,(R u57 Z2924 57),Z4132⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z969,(R Z2164 u122 122),Z3632⟩,⟨(R u71 Z368 71),Z1199,(R u109 Z2411 109),(R Z3938 u63 63)⟩,⟨(R (R Z567 u28 28) u140 140),(R u94 (R Z1549 u90 90) 94),Z2689,(R Z4043 u48 48)⟩,⟨Z796,(R (R Z1817 u97 97) u103 103),(R u57 Z3110 57),Z4156⟩⟩,⟨⟨Z164,(R Z1020 u92 92),Z2223,Z3746⟩,⟨(R u26 Z443 26),(R u57 (R u26 Z1244 26) 57),(R Z2484 u128 128),(R Z3959 u63 63)⟩,⟨Z626,Z1586,(R u56 Z2765 56),Z4065⟩,⟨(R u65 Z845 65),Z1865,(R (R Z3263 u123 123) u125 125),(R u65 Z845 65)⟩⟩,⟨⟨Z284,Z1118,Z2258,Z3868⟩,⟨Z479,(R (R Z1362 u28 28) u155 155),Z2548,Z3980⟩,⟨(R u7 Z707 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2850,Z4099⟩,⟨(R u26 Z884 26),(R u37 (R u7 Z1971 7) 37),Z3372,(R u26 Z884 26)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
