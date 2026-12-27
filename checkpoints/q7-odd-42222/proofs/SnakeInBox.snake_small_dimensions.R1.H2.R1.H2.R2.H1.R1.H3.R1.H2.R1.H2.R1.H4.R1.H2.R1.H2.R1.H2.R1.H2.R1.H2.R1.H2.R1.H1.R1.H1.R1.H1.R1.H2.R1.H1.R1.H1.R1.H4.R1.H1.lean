import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 109962706092076) (lf 548869) (lf 548869)) (lf 6644080675) (lf 680003) (lf 7315693645)) (node (node (lf 9887797121270329483268) (lf 13423370312) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26391030824968) (lf 7315529805) (lf 139104060407996)) (node (lf 117108525670547) (lf 4362477613) (lf 531476438915268630) (lf 3227975)) (node (lf 414348759850500116) (lf 549471593488007194) (lf 123709823844512) (lf 15436144742))) (node (node (node (lf 1409359877) (lf 12080242740) (lf 1409359877) (lf 1409359877)) (lf 24741763391493) (lf 125907571875973) (lf 138554371571884)) (node (node (lf 1187975) (lf 13422420040) (lf 1187975) (lf 1187975)) (lf 1417261) (lf 8707854109071898083468) (lf 3211529)) (node (lf 10256524826167014998022) (lf 3557187619) (lf 1008925627771322520) (lf 3277151)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 59930162520133) (lf 14228324376))) (node (node (node (lf 1105927) (lf 14362787926) (lf 1105927) (lf 1105927)) (lf 99517413531813) (lf 44535120453641) (lf 7248412720)) (node (node (lf 14026940557) (lf 2080847) (lf 14026940557) (lf 14026940557)) (lf 8707709976289488486540) (lf 123709085556937) (lf 3211543)) (node (lf 18143619751945) (lf 3557179428) (lf 68725718491165) (lf 10469212167)) (node (lf 18144022470681) (lf 1564735) (lf 1892455) (lf 10469629980))) (node (node (node (lf 40134926082057) (lf 126456320278586) (lf 40134926082057) (lf 40134926082057)) (lf 96218610196643) (lf 630851) (lf 974935)) (node (node (lf 10403111059) (lf 17047486560) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 119311307530389) (lf 3162411)) (node (lf 102815008792731) (lf 12953510041) (lf 139103053717661) (lf 1105987)) (node (lf 123705863954589) (lf 140200551833775) (lf 128108608659625) (lf 109962437656616)))) (node (node (node (node (lf 1106053) (lf 117659287601196) (lf 1106053) (lf 1106053)) (lf 15235063971) (lf 1728707) (lf 7315497005)) (node (node (lf 95118293049477) (lf 1736899) (lf 95118293049477) (lf 95118293049477)) (lf 15637749925) (lf 5167947789) (lf 2089150)) (node (lf 117108257235077) (lf 4362477585) (lf 118761685827734) (lf 3260747)) (node (lf 88521223397517) (lf 102816351084699) (lf 1859683) (lf 2080903))) (node (node (node (lf 2483200005) (lf 123157382692916) (lf 2483200005) (lf 2483200005)) (lf 55528088969221) (lf 8412634141899923931268) (lf 7449927727)) (node (node (lf 1433735) (lf 125357748158536) (lf 1433735) (lf 1433735)) (lf 486415151055323172) (lf 909391) (lf 3244301)) (node (lf 100615985504407) (lf 12282405043) (lf 6241869851) (lf 3309923)) (node (lf 4228112411) (lf 106115557138605) (lf 59380406698020) (lf 126454038577176))) (node (node (node (lf 581639) (lf 16912924796) (lf 581639) (lf 581639)) (lf 125906229469349) (lf 40136872591368) (lf 1007715)) (node (node (lf 14027071633) (lf 15302557796) (lf 14027071633) (lf 14027071633)) (lf 3288719403) (lf 6107619411) (lf 3244315)) (node (lf 17593863946248) (lf 3557064724) (lf 139103322218715) (lf 11543085063)) (node (lf 53330676293663) (lf 106115691405495) (lf 531485236082262054) (lf 123155772080156))) (node (node (node (lf 84122371432581) (lf 13087801408) (lf 84122371432581) (lf 84122371432581)) (lf 127005875314855) (lf 876623) (lf 8389615675)) (node (node (lf 15944596496403) (lf 138553901154406) (lf 15944596496403) (lf 15944596496403)) (lf 16040583343) (lf 121510599237829) (lf 3178801)) (node (lf 120409073885339) (lf 12148088985) (lf 52232909938719) (lf 647175)) (node (lf 106113677893785) (lf 35738356162593) (lf 128108407095464) (lf 117659019165736)))) (node (node (node (node (lf 1204359) (lf 138550008840236) (lf 1204359) (lf 1204359)) (lf 15235113123) (lf 55530236715013) (lf 68726792233005)) (node (node (lf 253969) (lf 15033983072) (lf 253969) (lf 253969)) (lf 10994736874783114616866) (lf 15906513101) (lf 3195139)) (node (lf 117110136348821) (lf 106114751783081) (lf 119311441764505) (lf 3211601)) (node (lf 103914654638229) (lf 846779546229620890) (lf 7181492323) (lf 98966247473176))) (node (node (node (lf 11074084997) (lf 12483739706) (lf 11074084997) (lf 11074084997)) (lf 88253503491431971867082756) (lf 98531217821735768159698950) (lf 131407076245678)) (node (node (lf 1140957193) (lf 1736783) (lf 1140957193) (lf 1140957193)) (lf 130304007577771) (lf 1712209) (lf 3211535)) (node (lf 118209782145171) (lf 12550856883) (lf 120960977617050) (lf 3285391)) (node (lf 6375858207) (lf 139101174472877) (lf 125909316706469) (lf 94568469331996))) (node (node (node (lf 1630343) (lf 13087752250) (lf 1630343) (lf 1630343)) (lf 125905692565637) (lf 119310502125765) (lf 811059)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 14698586323) (lf 3244321)) (node (lf 10268876937) (lf 846776247694688404) (lf 123709890928845) (lf 1490951)) (node (lf 53330676293661) (lf 140200686117047) (lf 131407143526567) (lf 17046929436))) (node (node (node (lf 110512261111941) (lf 14228652096) (lf 110512261111941) (lf 110512261111941)) (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 68727732019293)) (node (lf 29139004497941) (lf 3288719405) (lf 990910679573217428) (lf 3326271)) (node (lf 837756402579759250) (lf 100067639099544) (lf 53332690051153) (lf 1736839)) (node (lf 123708011454621) (lf 4362469408) (lf 1941613) (lf 138549740404776)))) (node (node (node (node (lf 1597603) (lf 105565196386356) (lf 1597603) (lf 1597603)) (lf 55528088969251) (lf 117111747322053) (lf 139104127393965)) (node (node (lf 385055) (lf 16912449603) (lf 385055) (lf 385055)) (lf 102816082649251) (lf 13758931085) (lf 3293443)) (node (lf 1237015) (lf 106114751733905) (lf 123709622493385) (lf 3244381)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 15369789603) (lf 10201096216))) (node (node (node (lf 11074183301) (lf 13423263816) (lf 11074183301) (lf 11074183301)) (lf 125905424130211) (lf 8486466157489704943750) (lf 7382859856)) (node (node (lf 5435957257) (lf 15301640271) (lf 5435957257) (lf 5435957257)) (lf 130303739125901) (lf 6510223433) (lf 3326223)) (node (lf 1253401) (lf 12550824083) (lf 68725718605853) (lf 3187075)) (node (lf 10671579287) (lf 139100905971869) (lf 1062977070778040484) (lf 105563585773596))) (node (node (node (lf 40134925950981) (lf 14228602938) (lf 40134925950981) (lf 40134925950981)) (lf 1368103) (lf 8560262138234951729288) (lf 1859763)) (node (node (lf 3422740499) (lf 17047404630) (lf 3422740499) (lf 3422740499)) (lf 7449600047) (lf 14698569875) (lf 3211559)) (node (lf 50031738724379) (lf 12953510069) (lf 123709890863261) (lf 12885426183)) (node (lf 53330676293649) (lf 105015911309471) (lf 1044962122311188646) (lf 102265856147496))) (node (node (node (lf 7379382255801213173892) (lf 126456722931776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786647049) (lf 119860593524930) (lf 8389492828)) (node (lf 10182836929063844724740) (lf 35737416605737) (lf 1761367) (lf 3227973)) (node (lf 18143888236565) (lf 279255615845777434) (lf 53332622934048) (lf 15033491552)) (node (lf 8265006124671624741008) (lf 869299194305052832) (lf 68726792478821) (lf 102266124582956))))) (node (node (node (node (node (lf 286739) (lf 11543371820) (lf 286739) (lf 286739)) (lf 11208532131) (lf 811075) (lf 7315693613)) (node (node (lf 95117487743109) (lf 647235) (lf 95117487743109) (lf 95117487743109)) (lf 11342766245) (lf 5436448781) (lf 139104060407996)) (node (lf 117110136283283) (lf 35737416572945) (lf 118761685926086) (lf 3342663)) (node (lf 414348759850500108) (lf 4501284809600976371738) (lf 123709823778976) (lf 16912449543))) (node (node (node (lf 2483101701) (lf 13893009460) (lf 2483101701) (lf 2483101701)) (lf 55528357437477) (lf 125908377247941) (lf 1957999)) (node (node (lf 1302673) (lf 14228717640) (lf 1302673) (lf 1302673)) (lf 26941055131685) (lf 663631) (lf 3227913)) (node (lf 10256777031044682629126) (lf 3557187603) (lf 1794139) (lf 3318163)) (node (lf 1302559) (lf 103916399599773) (lf 59930162520101) (lf 117657945423896))) (node (node (node (lf 73735) (lf 15033876576) (lf 73735) (lf 73735)) (lf 95119098552453) (lf 44535120437257) (lf 1007735)) (node (node (lf 10805715081) (lf 2080975) (lf 10805715081) (lf 10805715081)) (lf 8707709974640019669132) (lf 114912724066449) (lf 3227927)) (node (lf 144128933447761928) (lf 3557179412) (lf 12839366271999406604316) (lf 10470088732)) (node (lf 35736342749213) (lf 35738356244527) (lf 61029808365607) (lf 13892812828))) (node (node (node (lf 79790579942186610048679940) (lf 138550948364346) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127004935774371) (lf 745549) (lf 7986798679)) (node (node (lf 12013756563) (lf 126459138850916) (lf 12013756563) (lf 12013756563)) (lf 16040452267) (lf 121510330785989) (lf 3195179)) (node (lf 120407194837147) (lf 12282306713) (lf 139103053652125) (lf 1597575)) (node (lf 123705863954585) (lf 140200551833759) (lf 128108608430249) (lf 11274936360)))) (node (node (node (node (lf 1204357) (lf 123156845821996) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 1859779) (lf 68726792429645)) (node (node (lf 112710479093893) (lf 14362001475) (lf 112710479093893) (lf 112710479093893)) (lf 8560081976655523119240) (lf 7315628109) (lf 17114710206)) (node (lf 117110136316053) (lf 91880723694654925561987088) (lf 118211594469526) (lf 3293515)) (node (lf 103914654638235) (lf 855787295844221098) (lf 6913040483) (lf 85772107743256))) (node (node (node (lf 4630683653) (lf 125356405981236) (lf 4630683653) (lf 4630683653)) (lf 29140078338053) (lf 1630279) (lf 13503516619794991923246)) (node (node (lf 1433759) (lf 126457259802696) (lf 1433759) (lf 1433759)) (lf 486415151055273996) (lf 1712335) (lf 3260685)) (node (lf 118208171548823) (lf 12550840499) (lf 6376087579) (lf 3342691)) (node (lf 6375596059) (lf 106115557138589) (lf 55531914428452) (lf 138548666662936))) (node (node (node (lf 1122439) (lf 2080950) (lf 1122439) (lf 1122439)) (lf 125905424130181) (lf 43985364631560) (lf 1007699)) (node (node (lf 14027202705) (lf 15436775526) (lf 14027202705) (lf 14027202705)) (lf 3288719399) (lf 5839151123) (lf 3277083)) (node (lf 17593863929864) (lf 12685058213) (lf 139103053766869) (lf 11543830572)) (node (lf 35736342732825) (lf 106115691405487) (lf 531481387455791142) (lf 125354795368476))) (node (node (node (lf 92918464454789) (lf 109964048269376) (lf 92918464454789) (lf 92918464454789)) (lf 100617059360931) (lf 745539) (lf 8255266875)) (node (node (lf 29138736029715) (lf 17047535718) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715651750) (lf 119311307415701) (lf 3162431)) (node (lf 102815008776339) (lf 12953395353) (lf 12913153249393756454942) (lf 1105999)) (node (lf 123705863938201) (lf 4362584112) (lf 7449976939) (lf 123156577386536)))) (node (node (node (node (lf 1335431) (lf 17047060524) (lf 1335431) (lf 1335431)) (lf 8338730055520019054755) (lf 11953832472922519257092) (lf 139104127590605)) (node (node (lf 385041) (lf 15301640259) (lf 385041) (lf 385041)) (lf 96218878664867) (lf 14027432077) (lf 3227907)) (node (lf 117110136283269) (lf 106114751766697) (lf 123709622509769) (lf 3244369)) (node (lf 121506840682637) (lf 855786745484361882) (lf 6913024035) (lf 12215058456))) (node (node (node (lf 13221568645) (lf 12886392896) (lf 13221568645) (lf 13221568645)) (lf 88255274378863047984037892) (lf 127008023060679) (lf 139654017433774)) (node (node (lf 3288473613) (lf 1736911) (lf 3288473613) (lf 3288473613)) (lf 103915460059301) (lf 53331750395977) (lf 3244303)) (node (lf 6715326495144419672198) (lf 12282388643) (lf 1810525) (lf 3309935)) (node (lf 10805829787) (lf 139101174472861) (lf 130307766132933) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 109963645616186) (lf 1122313) (lf 1122313)) (lf 125906229436549) (lf 128107668906121) (lf 679987)) (node (node (lf 1812111379) (lf 125358687682646) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 14295916691) (lf 3178789)) (node (lf 14563942553) (lf 12819292327) (lf 139103322218709) (lf 1491079)) (node (lf 35736342700049) (lf 140200686117039) (lf 131407143297191) (lf 94569274638376))) (node (node (node (lf 110512261177481) (lf 117660629778496) (lf 110512261177481) (lf 110512261177481)) (lf 8486285992611741450374) (lf 1679555) (lf 68727664902236)) (node (lf 29138736029701) (lf 35737416622121) (lf 972894631594852500) (lf 3350935)) (node (lf 981871590655615122) (lf 105565331456152) (lf 53332689952801) (lf 14362001415)) (node (lf 123705863905425) (lf 12953575613) (lf 7315742821) (lf 17047027752)))) (node (node (node (node (lf 873787397950718084) (lf 12080144436) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078338083) (lf 125907840344261) (lf 138554371768524)) (node (node (lf 647199) (lf 16913031292) (lf 647199) (lf 647199)) (lf 95669055742114) (lf 15906611405) (lf 3326211)) (node (lf 17044108140563) (lf 864788446912512144) (lf 123709622493337) (lf 3277149)) (node (lf 8117414157133615939732) (lf 139101174472891) (lf 15504007331) (lf 13087473688))) (node (node (node (lf 13221666949) (lf 1491023) (lf 13221666949) (lf 13221666949)) (lf 99517413499043) (lf 1646665) (lf 7382859824)) (node (node (lf 5436088337) (lf 15435874383) (lf 5436088337) (lf 5436088337)) (lf 130303739076749) (lf 53331750363153) (lf 3178773)) (node (lf 18143619768341) (lf 6863008549520194945170) (lf 68725987057741) (lf 3219847)) (node (lf 12819095707) (lf 139100905906333) (lf 1044961022799544484) (lf 10469531676))) (node (node (node (lf 22541666230281) (lf 117660227125306) (lf 22541666230281) (lf 22541666230281)) (lf 56628003282983) (lf 8560262142083443769480) (lf 1728691)) (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 8043744303020015894674) (lf 3227943)) (node (lf 10404368998033204142098) (lf 12282405033) (lf 139103322218653) (lf 12886007872)) (node (lf 87046200935750735069642768) (lf 140200551866551) (lf 1071984270166769830) (lf 105564391079976))) (node (node (node (lf 7379454317793297612932) (lf 138551351017536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 26391030841380) (lf 1679437) (lf 16980476124)) (node (lf 86321931657363) (lf 26941055115281) (lf 531476438915366982) (lf 3293509)) (node (lf 18143888187405) (lf 549473243359494186) (lf 53332622835744) (lf 15301640199)) (node (lf 1335331) (lf 1597507) (lf 59930565189677) (lf 105564659515436))))) (node (node (node (node (node (lf 548899) (lf 13892943916) (lf 548899) (lf 548899)) (lf 11476967587) (lf 1614019) (lf 8389501005)) (node (node (lf 95118293082253) (lf 1597519) (lf 95118293082253) (lf 95118293082253)) (lf 15637749927) (lf 6241755205) (lf 2089198)) (node (lf 86321931657349) (lf 4362477609) (lf 118761685926038) (lf 3195211)) (node (lf 414348759850450956) (lf 105016045559987) (lf 123709555343520) (lf 16912539772))) (node (node (node (lf 4630585349) (lf 14228553780) (lf 4630585349) (lf 4630585349)) (lf 29139809902597) (lf 117111747289221) (lf 7449960551)) (node (node (lf 1433745) (lf 117661166649416) (lf 1433745) (lf 1433745)) (lf 59926403964965) (lf 647239) (lf 3326217)) (node (lf 87421443301523) (lf 3959840803) (lf 6376104027) (lf 3342687)) (node (lf 2214846491) (lf 139100906021037) (lf 59930162274341) (lf 123155503644696))) (node (node (node (lf 188423) (lf 15302312036) (lf 188423) (lf 188423)) (lf 125905692598437) (lf 43985364631620) (lf 974947)) (node (node (lf 14026940553) (lf 14363033686) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488437388) (lf 941365585509941392) (lf 3277079)) (node (lf 17593863946260) (lf 29140413874196) (lf 12839492372788972978204) (lf 11274616839)) (node (lf 35736342749209) (lf 35738356244511) (lf 61029808136231) (lf 14228357148))) (node (node (node (lf 79791760533807327459983364) (lf 17047175226) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 100617059377319) (lf 876621) (lf 8389615723)) (node (node (lf 7748434236364146507923) (lf 138553766936676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226791) (lf 121510330785941) (lf 3244331)) (node (lf 102814874558611) (lf 12953493673) (lf 53332690034775) (lf 13422362631)) (node (lf 123708011454623) (lf 9371810785588751483038) (lf 128108474212521) (lf 13892911144)))) (node (node (node (node (lf 1335429) (lf 125355869110316) (lf 1335429) (lf 1335429)) (lf 12013854883) (lf 1613893) (lf 68726792429613)) (node (node (lf 112711552966797) (lf 14362894422) (lf 112711552966797) (lf 112711552966797)) (lf 32438747504683) (lf 14027432133) (lf 17114710206)) (node (lf 99516339626117) (lf 97318524526761) (lf 123709622509781) (lf 3342667)) (node (lf 121506840682651) (lf 855787295844221082) (lf 7181475939) (lf 92369177608216))) (node (node (node (lf 4630814725) (lf 138550545711156) (lf 4630814725) (lf 4630814725)) (lf 55528894341157) (lf 56630687899719) (lf 140203773452463)) (node (node (lf 927837191354318982) (lf 138551887888456) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318390292645) (lf 1695943) (lf 3326221)) (node (lf 118209782161559) (lf 12148170915) (lf 14832853147) (lf 3211631)) (node (lf 4228112407) (lf 139101174472885) (lf 59380406452260) (lf 17046896664))) (node (node (node (lf 1237127) (lf 105565599039546) (lf 1237127) (lf 1237127)) (lf 99517413499013) (lf 43985364615176) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 16913170556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228259887) (lf 12470404365078690807826) (lf 3326235)) (node (lf 88520954929301) (lf 12685058197) (lf 121510733455517) (lf 12080021511)) (node (lf 53328528777241) (lf 106115691405471) (lf 531485236082032678) (lf 126454307012636))) (node (node (node (lf 110510650499205) (lf 12885549120) (lf 110510650499205) (lf 110510650499205)) (lf 127005875298467) (lf 876611) (lf 8255135803)) (node (node (lf 29139004465171) (lf 17047715964) (lf 29139004465171) (lf 29139004465171)) (lf 1450033) (lf 121510330671253) (lf 3244351)) (node (lf 120409073901723) (lf 105565331554472) (lf 12913148743045081579550) (lf 1695879)) (node (lf 106113677893777) (lf 4362584096) (lf 7315742819) (lf 125355600674856)))) (node (node (node (node (lf 1335443) (lf 12215287860) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 97926681079912863791333380) (lf 139104127590573)) (node (node (lf 647185) (lf 15302418532) (lf 647185) (lf 647185)) (lf 102816082665643) (lf 14832738501) (lf 3252619)) (node (lf 6641530511650192507012) (lf 97318390276241) (lf 123709622509721) (lf 3342673)) (node (lf 121508719763613) (lf 106115557187765) (lf 106993846205060452603936802) (lf 102264782405656))) (node (node (node (lf 11074117765) (lf 1491011) (lf 11074117765) (lf 11074117765)) (lf 95119098552483) (lf 7896134315035445444742) (lf 7449976881)) (node (node (lf 2214731785) (lf 14362001487) (lf 2214731785) (lf 2214731785)) (lf 95119232770189) (lf 5436448841) (lf 3260687)) (node (lf 7895918115861830975622) (lf 12282388627) (lf 68725987057755) (lf 3342703)) (node (lf 10805829783) (lf 103915996946589) (lf 130307497435301) (lf 12215091228))) (node (node (node (lf 22541666164741) (lf 12482895930) (lf 22541666164741) (lf 22541666164741)) (lf 6641602578041397330052) (lf 8560262142083443769540) (lf 549504032302579762)) (node (node (lf 5570207763) (lf 126458199326806) (lf 5570207763) (lf 5570207763)) (lf 4228243495) (lf 14698602707) (lf 3195173)) (node (lf 7969714099905612644488) (lf 12819292311) (lf 123709890928797) (lf 12482723847)) (node (lf 53328528744465) (lf 140200686117023) (lf 1071984270166999238) (lf 98967321215016))) (node (node (node (lf 110512261243017) (lf 123158187999296) (lf 110512261243017) (lf 110512261243017)) (lf 8486322024707362447494) (lf 1794253) (lf 8389607532)) (node (lf 29139004465157) (lf 3288719401) (lf 990909030104334484) (lf 3178821)) (node (lf 981886983952621714) (lf 105565197238424) (lf 53332555735073) (lf 14362402902)) (node (lf 123708011454617) (lf 12953575585) (lf 8389501035) (lf 98967589650476)))) (node (node (node (node (lf 1089541) (lf 13087703092) (lf 1089541) (lf 1089541)) (lf 55528894275619) (lf 125908377215173) (lf 138554371768492)) (node (node (lf 647215) (lf 2080835) (lf 647215) (lf 647215)) (lf 102266259734699) (lf 14832738445) (lf 3350935)) (node (lf 47830433718291) (lf 1466419) (lf 119311307448473) (lf 3342685)) (node (lf 8117414157133615939724) (lf 103916399665325) (lf 1035953273856082082) (lf 109961363914776))) (node (node (node (lf 13221798021) (lf 1695926) (lf 13221798021) (lf 13221798021)) (lf 125905692565667) (lf 44535120453701) (lf 60480387940400)) (node (node (lf 5436219409) (lf 16912449615) (lf 5436219409) (lf 5436219409)) (lf 6936768500368374268044) (lf 6510223377) (lf 3277077)) (node (lf 13745439023113) (lf 1482805) (lf 53332555702301) (lf 10200743943)) (node (lf 12819095703) (lf 9298023808194401632412) (lf 1062975421309026468) (lf 13087506460))) (node (node (node (lf 40133852274697) (lf 123157785346106) (lf 40133852274697) (lf 40133852274697)) (lf 10846892702916925472774) (lf 8560262142083443753096) (lf 15168323762)) (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 121510599237843) (lf 3309863)) (node (lf 10404369013426501148690) (lf 12282405017) (lf 139103053717709) (lf 548871)) (node (lf 88521357631641) (lf 140200551866543) (lf 1071983720075411622) (lf 11274838056))) (node (node (node (lf 7379454317793767399558) (lf 17047224384) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 22542538801160) (lf 5436448837) (lf 16980476092)) (node (lf 117108257235091) (lf 3288703017) (lf 531476438915366934) (lf 3342661)) (node (lf 51129505521685) (lf 549473243359494170) (lf 53332488618016) (lf 15301927012)) (node (lf 2617548835) (lf 565315) (lf 68726792478765) (lf 11543273516))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228488236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12013838499) (lf 1630403) (lf 8389500973)) (node (node (lf 112710479126669) (lf 1736771) (lf 112710479126669) (lf 112710479126669)) (lf 11342749833) (lf 7315497029) (lf 17114710206)) (node (lf 117108525703317) (lf 3288670225) (lf 972895731106496662) (lf 3244363)) (node (lf 88521223397525) (lf 105015911211163) (lf 1013430876934635680) (lf 2080775))) (node (node (node (lf 1409392645) (lf 117659824472116) (lf 1409392645) (lf 1409392645)) (lf 55528894308389) (lf 125908377182341) (lf 7449960495)) (node (node (lf 1302663) (lf 123158724870216) (lf 1302663) (lf 1302663)) (lf 216197523944275980) (lf 778319) (lf 3195149)) (node (lf 100615582834835) (lf 3959840787) (lf 6241869907) (lf 3228003)) (node (lf 4228128799) (lf 139100906021021) (lf 59380406698052) (lf 125354526933016))) (node (node (node (lf 319495) (lf 15436529766) (lf 319495) (lf 319495)) (lf 99517145063557) (lf 360328107062231048) (lf 974899)) (node (node (lf 11879587985) (lf 15034122336) (lf 11879587985) (lf 11879587985)) (lf 1433647) (lf 1728595) (lf 3195163)) (node (lf 13745371906056) (lf 29140413874196) (lf 123709890978005) (lf 11275395112)) (node (lf 53328528793625) (lf 1432179320012783646) (lf 531485236082262086) (lf 117658213859356))) (node (node (node (lf 79791760605864921497911300) (lf 12885450816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005338443943) (lf 745551) (lf 8389615707)) (node (node (lf 1220629) (lf 17047519332) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 117112149942421) (lf 3309867)) (node (lf 120407060603027) (lf 12953493657) (lf 53332690001951) (lf 13422878792)) (node (lf 88521223381137) (lf 1581121) (lf 128108541313192) (lf 14228455464)))) (node (node (node (node (lf 1597573) (lf 126455380754476) (lf 1597573) (lf 1597573)) (lf 15235080355) (lf 55530505183301) (lf 59930162339885)) (node (node (lf 918828891648401540) (lf 15033172035) (lf 918828891648401540) (lf 918828891648401540)) (lf 58827831877675) (lf 14832771277) (lf 3162371)) (node (lf 117108525670533) (lf 106114751783085) (lf 119311441764553) (lf 3178833)) (node (lf 103914386186381) (lf 855787295844155546) (lf 6778806307) (lf 94568200896536))) (node (node (node (lf 10000343173) (lf 17047126068) (lf 10000343173) (lf 10000343173)) (lf 55528894275589) (lf 98531217785703672605851654) (lf 139654017630414)) (node (node (lf 1187857) (lf 17047289928) (lf 1187857) (lf 1187857)) (lf 97318390292621) (lf 1958095) (lf 3162383)) (node (lf 100615985488019) (lf 12148170899) (lf 14698569883) (lf 3244399)) (node (lf 6375596055) (lf 106115557073053) (lf 130307497681093) (lf 92369446043676))) (node (node (node (lf 1368199) (lf 12482797626) (lf 1368199) (lf 1368199)) (lf 125906229502117) (lf 114912455614661) (lf 811091)) (node (node (lf 1204243) (lf 2080980) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 14430150867) (lf 3178785)) (node (lf 14563877015) (lf 12148056213) (lf 139103053766813) (lf 12080701492)) (node (lf 35736342732817) (lf 140200686117051) (lf 131407277777123) (lf 138548935098396))) (node (node (node (lf 110511187370117) (lf 13893107776) (lf 110511187370117) (lf 110511187370117)) (lf 127005875364007) (lf 876635) (lf 2072701)) (node (lf 15944596496389) (lf 35737416622125) (lf 990910679573217476) (lf 3277119)) (node (lf 120409073868947) (lf 105565331554456) (lf 1843297) (lf 1736711)) (node (lf 123705863938193) (lf 35738289045536) (lf 7181459499) (lf 126455112319016)))) (node (node (node (node (lf 1597587) (lf 102266661453876) (lf 1597587) (lf 1597587)) (lf 29139809902627) (lf 11953940561512599404548) (lf 130307497500845)) (node (node (lf 253959) (lf 15435874371) (lf 253959) (lf 253959)) (lf 102815948431523) (lf 15906480325) (lf 3285391)) (node (lf 7822230218758660702340) (lf 106114751766673) (lf 119311441666201) (lf 3342675)) (node (lf 6936696433977169445004) (lf 106115557187757) (lf 15504023779) (lf 105563317338136))) (node (node (node (lf 13221601413) (lf 1597622) (lf 13221601413) (lf 13221601413)) (lf 99517145063587) (lf 8486430125394151096454) (lf 7315529777)) (node (node (lf 3288473609) (lf 15033172047) (lf 3288473609) (lf 3288473609)) (lf 130303739125925) (lf 6510223437) (lf 3293455)) (node (lf 7896026205551489900678) (lf 12550824099) (lf 53332555816989) (lf 3252619)) (node (lf 12819112095) (lf 139100905971885) (lf 1062977070778040516) (lf 102265050841116))) (node (node (node (lf 40133852209157) (lf 13893058618) (lf 40133852209157) (lf 40133852209157)) (lf 8412490009117514285188) (lf 8560226109437932765320) (lf 1859795)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 14430134419) (lf 3227941)) (node (lf 1269787) (lf 855784546461073558) (lf 139103322218701) (lf 12483354682)) (node (lf 53330676293657) (lf 105015911309487) (lf 1071984270166999206) (lf 12215189544))) (node (node (node (lf 6198790635083801870468) (lf 125357211287616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1384489) (lf 1794243) (lf 8389607516)) (node (lf 10182728842672787832836) (lf 4362477615) (lf 990910679573102740) (lf 3195205)) (node (lf 1286173) (lf 1531963) (lf 53332622934096) (lf 15033171975)) (node (lf 123708011454609) (lf 12953460897) (lf 7315742765) (lf 12215222316)))) (node (node (node (node (lf 872488965) (lf 109963242962996) (lf 872488965) (lf 872488965)) (lf 29140078370853) (lf 117111478853765) (lf 130307430383788)) (node (node (lf 9961593105864873607174) (lf 2080963) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102266259726498) (lf 15906480269) (lf 3178761)) (node (lf 47830836387863) (lf 3959857203) (lf 1008925627905540248) (lf 3211615)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 1876069) (lf 10201194520))) (node (node (node (lf 7231862348606289805445) (lf 1736886) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229436579) (lf 40136939708425) (lf 7382630448)) (node (node (lf 10805715085) (lf 16913129596) (lf 10805715085) (lf 10805715085)) (lf 8707709976289488486564) (lf 101553310987325458780586000) (lf 3326229)) (node (lf 18143619768329) (lf 29140480991253) (lf 68725987057693) (lf 10201653272)) (node (lf 1318945) (lf 9298023808193998979228) (lf 1062977070777794724) (lf 109961632350236))) (node (node (node (lf 40134926016521) (lf 125356808634426) (lf 40134926016521) (lf 40134926016521)) (lf 10847144907794593103878) (lf 647245) (lf 974951)) (node (node (lf 12013707411) (lf 138553498501216) (lf 12013707411) (lf 12013707411)) (lf 11745452199) (lf 119311307530437) (lf 3326247)) (node (lf 87421711769747) (lf 12953510057) (lf 121510330736797) (lf 1597447)) (node (lf 106113677910173) (lf 140200551866527) (lf 128108608659657) (lf 13087604776))) (node (node (node (lf 24740957921293) (lf 13422362691) (lf 24740957921293) (lf 24740957921293)) (lf 26391030841352) (lf 6241787981) (lf 16980345020)) (node (lf 99516339626131) (lf 35737416605713) (lf 531472590289027094) (lf 3211591)) (node (lf 144131132739452940) (lf 549473243359428634) (lf 123709823844560) (lf 15435874311)) (node (lf 2885984291) (lf 581699) (lf 8389501029) (lf 13087637548))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ba477c30107d5 0x15942bc48f1883a 0x14f42be48f38a6e 0x784056453d896e) (w 0x1ce437448f583de 0x19a433a46e98d5e 0x23e61d6867c91ef 0x1c1a47dc5530cf5)) (q (w 0x1c23886930e6e 0x152c2ae847891fb 0x240626a850a91ff 0x1a4a481c31f0681) (w 0x1a5600386938d2a 0x27c348873b0d61 0x136432e4905800e 0x24260eb83ec920f))) (q (q (w 0xb141608205053d 0x243618f83429217 0x142a487c2270681 0x7dc0564911899e) (w 0x8b41a0491383ca 0x245e10f8340922b 0x1ae248cc53f0af1 0x1c0c34ec09f0d3a)) (q (w 0x246e08883508d73 0x19c35787390d3d 0x7cc056491d813e 0x3f426984f083e7) (w 0x24861e88688923f 0x140a491c5f10ce9 0x15843414925899e 0x24a62678504924f)))) (q (q (q (w 0x4ca495c1cb07e1 0x175a496c1b901c2 0x141a497c5970bc2 0x154c2784931899e) (w 0x24d61e086889267 0x19fa49bc5610cfd 0x155427848ff91fe 0x24ee2cc865c9273)) (q (w 0x24f632b84df0b75 0x11c4358873b0e09 0x82432e493f813e 0xd9c1b487da9283) (w 0x25161d6867e9287 0x214642887570035 0x6a4a3c4d301c9 0x22cc056494981fa))) (q (q (w 0x222400d494b8ee2 0x253630a86829113 0x19f2371c73b0dc5 0x1cec363494f8c2a) (w 0x16644a484f28d8f 0xec433e49498cae 0x134427849518c2a 0x25561e7868892a7)) (q (w 0x2b2188c3110159 0x2b24abc2db036e 0x101c22c43cd879a 0x16aa4acc01b080a) (w 0x10742dd495b8b16 0x174e2e9868c92bb 0x141a4afc6690ced 0x1a2447049618866))))) (q (q (q (q (w 0x125c24a867a92c7 0x259e2cb85ba92cb 0xd424b4c6150b71 0x25b61db896b8476) (w 0x2b24b7c5970b6d 0xf54056497185c2 0x23fc3e7497387a6 0x25d61d9867e91ff)) (q (w 0x195c27849778ac2 0x25ee1dc867e92f3 0x19e24bec55b0cfd 0xe9c33f497f8c1a) (w 0x2b24c1c5611303 0x6dc4b84985861a 0xf324b8c38d0722 0x133c27843cd8796))) (q (q (w 0x262608389878ac2 0x258a4c5c2970721 0xe2a0dbc1e3036e 0xe741c6496387ae) (w 0x1c163828470931b 0x1a0a4c7c165128d 0x10742db49918be2 0x258e14a89629327)) (q (w 0x26560b083d90719 0x19da4cbc963015a 0x17c416049998c9a 0x267614b838a9337) (w 0x267e0f481eb10e9 0x18cc17482e30715 0xc2425e86409343 0x269639d86909347)))) (q (q (q (w 0x25824d3c58b0b51 0xb7405649a9825a 0x42427942dd818e 0x26b626884ee9357) (w 0x16ea4d7c4d50a05 0x19724d8c24b084e 0x177c2dd49b3899e 0x13d24dac597083a)) (q (w 0x1ce435d49b789a2 0x1aee00380f70d1e 0x1bba4dcc5ff0ce9 0x27c1e386b50e62) (w 0xcc41e4838c9377 0x26de2a589b6937b 0x26fe2d486490ce9 0x165c21985df0bb1))) (q (q (w 0x270e25c844a9383 0x245a0f9c1e303e5 0x10842dd49c5863e 0x27260dc8174938f) (w 0x1c224e5c08d0589 0x1a5e38d84710d2e 0x16f2110c2210501 0x17842dc47098846)) (q (w 0x27360ba819a8e37 0x52a4e7c65f11d5 0x274e0e689d180c2 0x16a24eac30507e1) (w 0x27224ebc58b0c06 0x72c1f649c981c2 0x276e383847093b3 0x16f24eec4b90af9)))))) (q (q (q (q (q (w 0x93c1a849df8932 0x278e0e883f093c3 0xfc24f2c08d0585 0xc044f149e785f2) (w 0x1ac6358809e93d3 0x27a4f5c30107e1 0x169a185c30b0dd2 0xc3c05646e98bfe)) (q (w 0x10b42e549ed862e 0x27c60f683cc93df 0x26ea4f9c4b90899 0x164c47e49f584b6) (w 0x1d422c49f78b22 0x27ee2ff867893f3 0x11e24fec0f10295 0xd5a4ffc55f0a9a))) (q (q (w 0x230c4ff4a018782 0x19a44dc49ff913e 0x281630686749407 0x112a503c29b0725) (w 0x146427b44bb8976 0x152c2984a098aaa 0x283607883429417 0xd42507c2270501)) (q (w 0x11c2508c32b073a 0x14fc33b470d8e1a 0x133c28f4a138cd2 0x158450ac4f509ee) (w 0x286618289e2942f 0x1a8a50dc59b0cb9 0x1cdc37c46a38e6e 0x1ce434780068df3)))) (q (q (q (w 0x2140f381a0943b 0x13242b284fa943f 0x288e14b82129443 0x289611a82970579) (w 0x1a22513c1190a09 0x26641a14a2987b6 0x28b63ab80ac9457 0x175a517c6470685)) (q (w 0x1902518c2670c5a 0x181c33c4a338972 0xf841f180ac946b 0xc4618c8310946f) (w 0x1f5a18cc9210f2d 0x28ee1a48a39843e 0x65a4b3c24512cd 0x19844204a3d810a))) (q (q (w 0x2906296838c947f 0x20c2521c5f10ce5 0x1cc435a4a4592be 0xf3c46183cc8d6b) (w 0x1b5639d86d4948f 0x1d8e3b1876d08f1 0x1db635787390d9d 0x10f62bb843d09f5)) (q (w 0x1a323b6c76d013d 0xf3c3454a498c46 0x836106865c9497 0x265e1d18331132d) (w 0x1e9a526c53312bd 0x28b2527c78d044e 0x1a244324a2d90ae 0x134027835694a3))))) (q (q (q (q (w 0x126c24e82c094a7 0x1c34986c8893b 0x5941c6469382b6 0x295e18a80ac94ab) (w 0x29662d486510689 0x1b4a2e9c5d306ad 0x1c119868f0e72 0x296e486884c8d1f)) (q (w 0x84a52ec6510b51 0x31c4ab4a5f8b32 0x29860a880cc92af 0x165438387370e4d) (w 0x1a44003470788e2 0xc8411286948d23 0x26943604a638646 0x1ad404f49a5800e))) (q (q (w 0x27e621989f88d6b 0x24b2532c58b0b91 0xb8c14d492d809a 0x1ee025807a94cf) (w 0x10d221bc407086d 0x101c21c4435880e 0x1676205859c8873 0x18ba319c4af0c65)) (q (w 0x1014214462f895e 0x136e20484da8853 0x18c2138c04f04e1 0x13c1394631895e) (w 0x9d6027827484e7 0x4ca09bc04d026d 0x13409a4133809a 0x12ae25584c4826b)))) (q (q (q (w 0x1e203ec04b00f9 0x12c03b40798096 0xb7625782dc80ef 0x48a262c3db0d19) (w 0x128c25f4123808a 0x10be024842e897f 0x18a218c0490861 0x10c03240638086)) (q (w 0x19e021806680cb 0x105a209c3fd0825 0x129c2b5441787fa 0x15b6253856c8ad7) (w 0x1052315c4a90c55 0x100c2ca441587fa 0x133620084cc8b2b 0x972090c0450241))) (q (q (w 0x11c12f425d808e 0x25b6196896c84bf 0x282a4b1c33112c5 0xf8c3444a0b89a2) (w 0x2476021891c94d3 0x26824a4c40b1291 0x100c4fb49a1895e 0x23fe3de88fe93ef)) (q (w 0x1a34dc69b000d 0x1acc04f40078d32 0x1abe357809e8d33 0x11c204fc6b7013d) (w 0x1c5c26644718e16 0x1ace3958594899b 0x165235bc7270b29 0x1ce437045958e52))))))) (q (q (q (q (q (q (w 0x1bae39c86ea8dc3 0x1a9a357c7390d5d 0x1cec37b46a78e76 0x1a4639d86908def) (w 0x1c02382c73b0e09 0x1cdc36147018e6e 0x1b5e39b86d68d87 0x1ada36dc7370db5)) (q (w 0x1cc435546b78e6e 0x1bee39186fa8d57 0x27a003c723000d 0x1c8c238409f8e46) (w 0x1a9637986a488e3 0x1afa356c6f30d59 0x1bcc36646bf8de6 0x1b7e37986de8d9b))) (q (q (w 0x1a6a378c6f30de1 0x102c00d469b8de6 0x1016202801a8817 0x6a239c4730035) (w 0xfec00d44098812 0x101e203801a87f7 0x6a23bc4770035 0x221400d46f38ebe)) (q (w 0x1c5e440801a8e17 0x6a391c7ff0035 0x227c00d47278fbe 0x1cae44a801a8e53) (w 0x6a398c7bd0035 0x207400d4737911a 0x1cee434801a8e73 0x6a3afc8370035)))) (q (q (q (w 0x226c00d479b8f36 0x6e448801a8f7b 0x11e200bc01708f1 0x6423c400f801e) (w 0x10be1ff842e8033 0x10ba218c3ff0861 0x1294218442f894a 0x10de25684368863)) (q (w 0x10e221ac4ad0869 0x1d841fd4439895a 0x101e028840687f7 0x1c2a23cc0410de5) (w 0x1d9c38b44ad8ed6 0x1c2e3a587228de7 0x1ca238bc7470e4d 0x1df439547238f12))) (q (q (w 0x1ca63a187308e4f 0x2222395c7750e6d 0x1d3c39c47318ee2 0x1ce63ad873a8e6f) (w 0x1e6a39dc7530ebd 0x1e143de473f8e7e 0x6e3bc801a8e87 0x1ce23afc7c311fd)) (q (w 0x3c4378297002e 0x182c119477190de 0x287434a86d313b6 0x1ef620284f48f37) (w 0x1cc23efc65b066e 0x5bc23b47ff802e 0x1ebc11387ca82df 0x20de32d84f4903b))))) (q (q (q (q (w 0x14e42a0866513b5 0xe3a434c6790cea 0x22061e680ad02c2 0x134c092816b01c9) (w 0x17fc3f641258672 0x221619c894682d7 0x2202444c58f0ca9 0x22361cb830f062e)) (q (w 0xe2a448c06b0199 0xe3a44ac33107b6 0x13d21ecc16107b2 0x1a5244dc49b092e) (w 0xfa44fc3210646 0x11da15cc2b9056e 0xe4a47fc339066e 0xb12535c33107b6))) (q (q (w 0x29b6213803d0c36 0x29be1fd84ad1209 0x29c617b85f5127d 0x223c45b87771209) (w 0x29d646d821d14e7 0x29de29f81d10301 0x10c253cc3010c81 0x190235cc4a50d72)) (q (w 0x88c4d34a7b85fa 0x1ffe00c87fe94fb 0x1ca253fc0611385 0x2142540c019002e) (w 0xfaa541c019002e 0x17c43204a8585f2 0x2a2632b8502950f 0x2a2e00b80190e15)))) (q (q (q (w 0x2a3600386e70521 0x135426b80190811 0x2a3e284850500a2 0xfaa548c4b7127d) (w 0xf045284a93860a 0x2a5617e863a94a3 0x6400b800f0e71 0x5c0078736952f)) (q (w 0x3c5454a998032 0xbec03f82aa9517 0xbee344881280ff 0x52a54dc0610501) (w 0x2a0a02dc05b03aa 0x162c2e54a83801e 0x1a64380842e953b 0x2a862158444953f))) (q (q (w 0x18ca551c6230c75 0x2a962ea85d905ce 0x6400780170e75 0x72c3e4483d907a) (w 0x188c3424aa783ae 0x2aae11185a89553 0x184c411c8231531 0x2a8e55186869533)) (q (w 0x2ab60228043028d 0x2a5a540c00f1501 0x4641ab486f90de 0x1a244674a9784b2) (w 0xf045244aaf8782 0x2ac61f5863b1493 0x16a23ffc00f0ffd 0x177c2db4ab38b12)))))) (q (q (q (q (q (w 0x16342d4441b8836 0xc0455845b78be6 0x6400b87169563 0x18044ed4ab5801e) (w 0x1f963f28ab48c03 0x2ad620084030ca9 0xfaa4d2c9a50245 0xfb255bc2f30786)) (q (w 0x2aee0e28ab9878a 0x12e413f82d70c7d 0x15ea55ec2f500c2 0x197255fc4a3094e) (w 0xfba560c4090816 0x1ccc3154ac3860a 0xedc1dc87b0958b 0xf140e28ac2958f))) (q (q (w 0x128c254863e9593 0xd4419483729597 0x2b3e39a862a959b 0x2b4602280430291) (w 0x276a569c06104f9 0x1a4434a86b10c4e 0x9ec011827e95ab 0x8ec4e5801895af)) (q (w 0x2b6e0e883ec95b3 0x16a256ec1ad0289 0x89c52c42198432 0xbf418287fa94b3) (w 0x2b860eb83f095bf 0x22cc3ff4ae3860a 0x28c18d8ad88fff 0x4340ba87310156)))) (q (q (q (w 0x2340d0819d01fe 0x240a07fc7ff1166 0x72c4f548b3844e 0x21c440387c515b3) (w 0x2b961d683b70772 0x19ec30a89c5100d 0x20fa573c8b31192 0x2b9c4124ae99242)) (q (w 0x21643d0867f15ca 0x3c00b874295cb 0x212245fc8bf0032 0x1cb43154ae786b2) (w 0x2bb654b827e95d7 0x9fa313c6270c75 0x7f413f4aef84be 0x22401f4af18502))) (q (q (w 0x2bd62cc85bc95e7 0x233257bc1d30d31 0x1541104ae595ca 0x2be626a865c8443) (w 0x1f9a57dc9210fad 0x1dec49f4ae595ca 0x24fa57ec8b91126 0x2bfe40187490ffa)) (q (w 0x201c29183b501fd 0x181c30285f50e0a 0x2adc33a86b10be2 0x24ac1f887c503a6) (w 0xc141f386691592 0x3fe45888870ede 0x2b262cb85df0b71 0x18e210cc58f0431))))) (q (q (q (q (w 0x15da580c4a30952 0x19ca581c4a3094e 0x1a5c2a14b058c0a 0x2c1e10086548d2f) (w 0x18ea584c0610891 0xed44054b0b85da 0x74c1f84b0d8f92 0x24fa588c303161f)) (q (w 0x212a589c777111e 0x85c3484b1586b2 0x2c5a58cc6b1162f 0xd0435880eb01e6) (w 0x2adc55d8b11121a 0xb441484b1b863e 0x276c294838106fa 0x122c00386950dce))) (q (q (w 0x19d407580f3042e 0x2714486834112be 0x24fa373c31f0cd2 0x9b42eb4b1d85b2) (w 0x1b8c35845d78b36 0x1d043dd893e8dc7 0x276c2c78694963f 0x189e17a86269643)) (q (w 0x2c8e197832d0e75 0xdf2592c58d0b4d 0xb3c13d41a5834a 0xc944444b2785ae) (w 0x2b9407f8870864b 0x22261ac883e81ff 0x6941f640ff81fe 0xd643c941a5878a)))) (q (q (q (w 0x3fe07f87a09653 0x19a437385f50ce9 0x209445888870ede 0x3fe3d080ff15ca) (w 0x2162373c58d1555 0x22dc58940ff81fe 0x1364197865c9627 0x2cb6182892a9657)) (q (w 0x2cbe09884d712c1 0x1754138c2e704e1 0xeac3db4b318bb2 0x2cd632b84f29667) (w 0x16ea59bc51b1249 0x1a8259cc41d166a 0x241259dc4130dee 0x1a62482c11f023a))) (q (q (w 0x10122b4c9db0ad2 0x24c259ec333066a 0x132c47e4b3f825a 0x17ec3734b418992) (w 0x154077814a8bf7 0x2d0e2a385808dcf 0x13c45a2c03b0851 0x4ca5a4c4ef168f)) (q (w 0x23cc4ed4133836a 0x289e51381449697 0xa6a58cc2251631 0xce452a4b4d8416) (w 0x267619b899c94ab 0x2d325a7c22f0689 0xb9c3434b4d85be 0x20c4334884885cf)))))))) (q (q (q (q (q (q (q (w 0x2d4e28e84f296a3 0x13c25aac4d11505 0x16c432e4b578cb6 0x2d662cb85d88b63) (w 0x187a541c8571505 0x2d6e33f867b076e 0x18c25aec42d10b5 0x2d7e344868505d2)) (q (w 0x1a245b0c3e10c61 0x126c33f4b638d0a 0x2d9e33e861f16cb 0x18ea5b4c54b0cfd) (w 0x12e431f4b6b8c06 0x2dbe34d86fc96db 0x274a5b8c227134d 0x12f45484b7381e2))) (q (q (w 0x2dd620f89aa9523 0x112a5bbc54b09e1 0x133c2774b7980a6 0x2df6208889e96f7) (w 0x15ea300c5f30c01 0x154c2c04b7f8972 0xccc13683569703 0x8f412888509707)) (q (w 0x2e1e20685a6970b 0x1aea5c4c5671375 0x19243394b8b8056 0x2e3e2998676971b) (w 0x4825c8c42d0895 0x39c5134b9381a2 0x2e165c287f8972b 0xd0a48cc1cd1231)))) (q (q (q (w 0x19d2531c34914c6 0x29c449f8b978cca 0x17d45cb4b9985ee 0x2e6e314863e972f) (w 0x8545cec0e70691 0x2e7e20e89b509ee 0x16b25d0c22704f5 0x17fc2d44ba3844e)) (q (w 0x2e9e2fc89da974b 0x2dc25d4cb8d0b4d 0x29741a04b718bfe 0x227c07583429757) (w 0x2eb635886990d22 0xd045d7c0f3113d 0x14cc2784bb18692 0x19242d34bb381ce))) (q (q (w 0xc0c0ec83f0976b 0x2ee62ff85ac976f 0x19d4245853513b5 0x199c33b4bbb8cee) (w 0x19e25dfc535177b 0x41c27b4bc18a6a 0x2f1632686749787 0x169a5e3c1111271)) (q (w 0x2ecc33b4bc98b12 0x14ec3824bcb8686 0x1c7c2b54bcd8a6a 0xc243028a708e3f) (w 0x1fe4306885e94e3 0x19942fe8674979f 0x2f4e0fe834097a3 0x19d20b1c1630a61))))) (q (q (q (q (w 0x9420b4bb5976a 0x2dc05c864097ab 0x7b40ef80ac97af 0xd0c076869097b3) (w 0x1944100822f17b7 0x2f7631b85a70b5a 0x1ac25efc21d0d29 0x2f7605e840d17ba)) (q (w 0x2f861a086510b55 0x2f740e18a5107d9 0x29463aa884f10aa 0xd0c07680f50d29) (w 0xd0a2c7c6510b1e 0x227c5ed4bdd81da 0x29425edc21d045e 0x168c5da4a5185ee))) (q (q (w 0x19d42d086510682 0xb6431545a18c92 0x13dc52883eb0c76 0x12e442e85530a36) (w 0x39c397858d0b16 0x1d542c783410b46 0x21640788795109e 0x168443186510686)) (q (w 0x215e42b8b5494a3 0x21740e884b71695 0x216c42b84f10aa6 0x117422d84190866) (w 0x214c28e85e300ea 0x21643ca87d914a2 0xd0407380f1044e 0x213c42a858f0686)))) (q (q (q (w 0x21842c686510eaa 0x12c42d088630b16 0x1904167862a88bb 0xd0439785a30c72) (w 0x19443aa884f0b1e 0x117622e858b0b1a 0x20c22c7c651121d 0x133c42c45a186c6)) (q (w 0x215e2d087948e5f 0x5141f681191401 0x9a42d087950396 0x28061a1831d1062) (w 0x280407888570fb1 0x280611387d910c2 0x294616782cb0b91 0x1a6434a889f17b9))) (q (q (w 0xfb40e181cf14a2 0x18d42d34b4b8cbe 0x614294815c96ab 0x2440e780b302fe) (w 0x61429489da8123 0x2040e1862502fe 0x2d5420780910d62 0x1b2436e825d0b92)) (q (w 0x227c00386910d52 0x8b411383430646 0x2ce528822f043a 0x21742e58b3716b9) (w 0x2d2c0d88b7f04ba 0x213c42a86b10386 0x8bc10e82270eaa 0x117432f8a5110b2)))))) (q (q (q (q (q (w 0x1cbc28884f282bb 0x1034216817f90b6 0x2f405b844d0896 0x1a443ca86dd02ba) (w 0x39c07680f1000e 0x1d5442788550166 0x197c117821d08ba 0x1b6c34c400790b2)) (q (w 0x172c16c825d0167 0x2cfc42d842d0b8e 0x73c3ca851b1062 0xfc41f581c30396) (w 0x217432f875510aa 0x10dc42c800713c6 0x89c10e8a010b82 0x1e429845d0eae))) (q (q (w 0x14cc2a9899910c5 0x1e540aec51b09ee 0x39c078840d10b2 0x21741a083490b56) (w 0x1aa6003845d13c6 0x15e405e81b10d31 0x276a397c2cd0afa 0xfb439785370b6e)) (q (w 0x21540ae885d03a2 0x21643ca8755109e 0x3d4206840f0d2a 0xc8419180e701e2) (w 0x213c1a083490b56 0x1c429845d0eaa 0x10340ae40078d52 0x16a4243841282bb)))) (q (q (q (w 0x3d450e86f50b56 0xd041a483210646 0x11743aa884f0d53 0xfc23abc0070876) (w 0x2cde0e78a018612 0x50a59fcb4b07d5 0x2440338bad035a 0x294434886c90d42)) (q (w 0xd0c1f88323113e 0x16843ca80f10396 0x213c42a865f167e 0x1c21d845d0eaa) (w 0x89c3ec822f043a 0x14c0a140918eae 0x9a41ab828b0232 0x178c10a831d1062))) (q (q (w 0xbb41e080f1000e 0x21840e583ed07e2 0x1d5c11387d90122 0x1f6442b80f10686) (w 0xd22003c757044e 0xd02048c7d9044e 0x104a0a1c53f1332 0x1aa222eca1d0dea)) (q (w 0x10ec3aa884f0b1e 0x146c5c045a1844e 0x159421e46a983ea 0x276c29b817f087b) (w 0x19f41d887f90bf6 0x17c4206840f0d2a 0xc8419180e701ea 0x16a42d586470ca6))))) (q (q (q (q (w 0x1aa442e83410692 0x21343aa884f10aa 0x214c42c8227000e 0x5720bfc58f0b42) (w 0xd041a485ab01ce 0x218c0a1858f10ba 0x1f64113885902fe 0x1e5407880908287)) (q (w 0x2f141a040918286 0x576116860d0287 0x19d429c8541174d 0x193419089990d2a) (w 0xd241a080ed01ea 0x14e629c8bbc82ff 0x159629f80f11455 0x168609685110a11))) (q (q (w 0x1c426835f1061 0x163459040078122 0x1aa61168baa8123 0x1b2633285f90ce9) (w 0x89c19180eb0689 0x215e1da891a8eaf 0x3c3b1833b1581 0x28e43fb4b21802e)) (q (w 0x5c00781149473 0x136406e8530967f 0x2c8600c8b209697 0x1cac203804d1201) (w 0x127c4ef490188ee 0xb84172821293bf 0xb963e18a8085c3 0x17623e1c32b1319)))) (q (q (q (w 0x165c1258239080e 0x295e16d8a56931b 0x24ca540c333080d 0x15c0a549338a1a) (w 0x147427b4b5581e6 0x6e409a4b5d820e 0x2e0619787388373 0x21225d3c5ff134d)) (q (w 0x24843e84bbd9242 0xccc19a873897c7 0x21e4180880e97cb 0x21c41808806901f) (w 0x21cc180880897cf 0x18f6311863c97d3 0x6e25f5ca670d19 0x195c27a41b981c2))) (q (q (w 0x2fbe4d8810f17db 0x13cc27884950851 0x2fc62998678892b 0x2fce2af854d001d) (w 0x18e25f7c42717de 0x2d843424aa99552 0x2fd61db867c96c3 0x2fde207841111f9)) (q (w 0x67a5fcc6c91775 0x142a5fdc3a302ca 0x275a5fec4d70262 0x36c20549d7845a) (w 0x2ffe27784f10076 0x111221ac0510869 0x17845ac4c01881a 0x43c080873696b3))))))) (q (q (q (q (q (q (w 0x30162ae88229807 0x301e19983350e6d 0x2d62604c5f1170d 0x6340b94c0b84d2) (w 0xadc1c680cd0942 0xf401882b3055a 0x1c8a156c0830016 0xade4618019002e)) (q (w 0x3036208822f0b55 0x303e2a385510031 0x2c5a608c5f10cf1 0x2c5e1a1834101ea) (w 0x13ca609c4b90889 0x31403b4c15883a 0x305e01086ba80ef 0xada60cc20b04e5))) (q (q (w 0x1a6215bc8c3001e 0xfac1f883c303b2 0x2240b287229837 0x30761d181a10336) (w 0x10e221bc051086d 0x3f4092443980a2 0x20164028a8a824b 0x106a35cc0490d71)) (q (w 0xce43ef441b8b2e 0x2a2e18f8a0c8fbf 0x26325cdc2f51735 0x145c4d4498d8bc2) (w 0xe661cc88809353 0x2d02440c7c1163d 0xff422e4b1f8802 0x2d0632b8bfe88bb)))) (q (q (q (w 0x15a223cc47914dd 0x1144824569894e 0x29be2518a90920b 0x2fda548c4a71711) (w 0xdc5364b8987fa 0x1cbe55f872e94db 0x2b5221ec4c90879 0xc245cc4ad58952)) (q (w 0x24ce26789329733 0x18c2536c42514d9 0x152c33d4bf7814a 0x107428e8b3497ff) (w 0x5a42984c1f9326 0x308e0b4819e9843 0x1252612c3a30719 0x288a5f9c4f117e6))) (q (q (w 0x288e19b859b046a 0x309e11d824d0e85 0x16023b6c76d03b5 0x1a943814c298a2a) (w 0x89410b86949857 0xd045d78bf8985b 0x14d449f4baf8692 0x30c629d8678985f)) (q (w 0x1b140914c338c16 0x89c3cd4c358d6a 0x30e60b4838c986f 0x20e261dc2950579) (w 0x2241624c3d80c2 0x310611f8350987f 0xe041a082a50ce9 0x93c42b42a5863e))))) (q (q (q (q (w 0x311601b88369887 0xe3a623c427106d 0xf3c1c54c498796 0x262a626c84b1897) (w 0x262e1d1816911fe 0x227a627c3bb1299 0x157441e4c5181ea 0x2fc0474c538a96)) (q (w 0x12ea047c19b033e 0x190c33a44bb80be 0x2d965b2867c98ab 0x13ca62bc0f10691) (w 0x13ba62cc41f021e 0x267262dc4190abe 0x157c00c4c5d8746 0x318630b801898bf))) (q (q (w 0x62631c23b10ad 0x262c00c4c658c32 0x62633c013001a 0xe8c5128c69811a) (w 0x31ae009800d1316 0x4c006898b18d1 0xe8c62f819c98d3 0x317e009800d1316)) (q (w 0x1c22636c3050fd5 0x1f52384c23d0c2e 0x31841614c6f860a 0xf244254c71847a) (w 0x31d6549887c98e7 0x20ca63bc7f30782 0x31dc1ed87d71586 0x31ac4f881bf0782)))) (q (q (q (w 0x239a4f8c01312ae 0x31ae33986490b52 0x31ac47289a711d1 0xdc40838a1f0a66) (w 0x24dc1e48c4b079a 0x31d43f94c6b8746 0x31e6549883298ef 0xf0463b83db0fae)) (q (w 0x157c2504c6b98d6 0x16ac20680190943 0x32c2ff88e90b16 0xb040dd82db015a) (w 0x31a44f88c5f0be2 0x4c006898b052e 0x2a4c43b40cb8746 0xf0406587ed05b7))) (q (q (w 0x31c42f882c1111a 0x344c5829718d2 0x31c463583a30026 0x4c006898b052e) (w 0x318c63483a3126e 0x89c16d40cb866e 0x20bc1ed881485b7 0x1f6a16dc3c105b6)) (q (w 0x22341e082db07d6 0x32c10a82bd05da 0x344c5829718e2 0x318c63483a30026) (w 0x295c51240cb866e 0x27c462f81bb0196 0x32e63483a30026 0x4c51283151309)))))) (q (q (q (q (q (w 0xe8c065899c85b7 0x1fcc44a87d68197 0x288a4c2c3a3052e 0x110c22e49f184c6) (w 0x157c0d04a23804a 0x317e6258c7294af 0x317c63a889518f1 0xe8c14b8c5d0782)) (q (w 0x32c4f88985066e 0x23b444a88488197 0x262c2b18018930b 0xe8c3408013001a) (w 0x317e1d18297130a 0x2612635c3c11339 0x6724c2c3a3052e 0x31944c24c738936))) (q (q (w 0x34009898b18be 0x317e1e08c78930b 0xcdc50d4c758716 0x32c00a84db18f3) (w 0x136e009800d1316 0x4c5ec83cb1339 0x29841e64c7b8746 0xe8c6264a6187f2)) (q (w 0x682626c337052e 0xd8400c8117093a 0xaf411d8c7b189a 0x262c1d18015111a) (w 0x31a414b8013001a 0x26842ee4c4d8196 0x9b444a84db0866 0xe8c14b83370b36)))) (q (q (q (w 0x17a44d085d689b7 0x262c6348c7109b6 0x22544f88013001a 0x136e19b82970746) (w 0x136c63a89f10fae 0xcdc1d18297189a 0x9d444a87f289b7 0xa5c19b821305c2)) (q (w 0x9d410a8ba684eb 0x267213ac7ed0fde 0x9d2170c3a318be 0xa5c51282bd0412) (w 0x175e17087d684eb 0xb6c161816118e5 0x9d44ab85d7046a 0x31a463882e118ba))) (q (q (w 0x4c006898b052e 0x8d663389850746 0x3340d08151022d 0x54175839917b2) (w 0x124424e80cb001a 0x8ec1018c670582 0x31a4009888d057a 0x45a0a8c2970746)) (q (w 0xf340f681a114c2 0x124411d862f02a2 0x312c16082bd093a 0xcdc00a8235111a) (w 0x4c006829718d2 0x8d663380cb0746 0x18bc63b83c902a1 0x8d41ec82db112a))))) (q (q (q (q (w 0x31ac1d18c69052e 0x8d626d81518746 0x230a13ac4b90c71 0x30fa16dc4af0d0a) (w 0x76434e42e18486 0xe6617c8ae085d7 0x9fa1e4c24f1421 0x87c1a443cd84b6)) (q (w 0x12be0e689fc87b3 0x94c26dc4d30811 0xeec34145d7847e 0x2ce059825e8c5f) (w 0x19d2461cc510691 0xb4454649858c0e 0x18142a086789317 0x27f63028c309343))) (q (q (w 0x13ea512c53514e1 0x14a45cc4a61885a 0xdf41f581a50cee 0x3ac079869a94e3) (w 0x30c634d8702974f 0x280261fc1ff06f1 0x2e431f4c4b83b2 0x31361dd89368173)) (q (w 0x19f2628c1d713d5 0xe943414c5d874a 0x10cc287892498bf 0x152c2ae82e498cf) (w 0x153445f4c698ac2 0x31ae46687cf0abe 0x31c646986151011 0x26e2639c41d09ed)))) (q (q (q (w 0xec59e4c758c86 0x7bc0d04c7789e2 0x31f63018aaa98f7 0x191c63fc2270689) (w 0x87c17e82809903 0x321628788f09907 0x191c27880e70689 0x32264c885a6990f)) (q (w 0x13bc27889651689 0x13bc01d84f0968b 0x3c3b18ac09917 0x323616d8a41002e) (w 0x323e087842509ed 0xaf424e80390341 0x89c5d2449d811a 0x6842968174974b))) (q (q (w 0x243c473452d832e 0x23d2648c647129e 0xb6c05648f585b6 0x265e16d8996815b) (w 0x244a4b8c2db12e1 0xb6c0f9491385b6 0x25ce16d897283e7 0x255a51bc2db146d)) (q (w 0xb6c00c495785b6 0x223616d888c8033 0x27b2547c2db151d 0xb6c00b49ed85b6) (w 0x3e16d800e802f 0x2fba5ecc2db17b1 0xb6c5904bef85b6 0x2cfe16d8b3e9643))))))))) (q (q (q (q (q (q (q (q (w 0x303a065c2db0195 0xb6c6304c0f85b6 0x319616d8c6498c3 0x2fca188c2db0621) (w 0xb6c0a84bf385b6 0x8d616d823482a3 0x324216dc4cf1909 0x17c42dc4c918762)) (q (w 0x32560d88b7e9927 0x325e2be85250ad9 0x326632b84e30b79 0x22ac3e680f113a1) (w 0x1cae00c872a9937 0x327632186471795 0x327e00b81670a61 0x21ba650c5531689))) (q (q (w 0xeec4a74ca38aba 0x233440387c5194b 0x1a145fb8a36994f 0xe325fbc0510d12) (w 0x8546494ca98372 0x32ae1668bac9927 0x2eb264fc423193d 0x6b40a44cad992a)) (q (w 0x325664a83ec995f 0x19fc658c54f0ffd 0x32d61dd8cb396ca 0x32de470855b0fa1) (w 0x32e6463855b0f89 0x210a65dc647121d 0x1442834cbd9242 0xcf41ba4507809a)))) (q (q (q (w 0x234a660c139197f 0x158459f4cc3921e 0x107464284f30aba 0x140a662c50f099e) (w 0x28cc40045038a1e 0x331e341894d0be2 0x13d2664c3bb1321 0x264a665c34301ce)) (q (w 0x190c2ef85971246 0x14cc0738a2a999b 0x33466428ccf89e6 0x13d2669c3310cb9) (w 0xcd43798427021e 0x335641c87bf0666 0x1da66bc0190de5 0x10cc22c845518b2))) (q (q (w 0x133c20e85df0a1e 0x33664dc88da98b3 0x2ebe5d78bdf17f1 0x1f14658c5631961) (w 0x11c16a80b299b7 0x64408a4cdd84fe 0x322c33f858101b6 0x14342a989330a0a)) (q (w 0x13042bf4191899e 0x24ce63a88d28983 0x323a66fc4cf1939 0x185c2df4c8f8abe) (w 0x15844a64ce18846 0x33962a582b699c7 0x1f42673c67f16ca 0x22bc03084af12ee))))) (q (q (q (q (w 0x236447089cf18ce 0x19145d244af8cc2 0x43c2998a14974b 0x1c8c674c95f084e) (w 0xcc419a833310ca 0x239c2cb8c590cba 0x4e44e7884b174a 0x1f4433088d9099e)) (q (w 0x330425788ed0aca 0x71c35c44af91c2 0x19ca02dc05b13a2 0x33ae20b8533090e) (w 0x16c07380f309ea 0x10c420686ff0dee 0x12e455e8a7f089a 0x184330865f0c86))) (q (q (w 0x12be25788ce99db 0x43c677cc6b09e9 0xcd41998743084e 0x235c2cb84cf0cba) (w 0x5dc4bb884911d2 0xb92678c6610cbe 0x184c07380f1136e 0x177c10a8993068a)) (q (w 0x10743238597136a 0x3c40e68a2699e7 0x23543e684cf0a1e 0x289e330865f19e6) (w 0x133c642854b1989 0x4e419e8a2711a2 0x2dcc4524a278cc2 0x3c43d84b738f8e)))) (q (q (q (w 0x19ec30a8343122e 0x334c4294c858c8e 0x3c44e98a8b1072 0x326a662c59705ca) (w 0x152c66287cd039a 0x2dcc2678c850aba 0x19ea5b9c6610cbe 0x326e2ae8c858c26)) (q (w 0x330465e8a2716e5 0x289c50687ce944f 0x12bc660864719e2 0x2dce0788c80944f) (w 0x319c33087c711a6 0x211a662ccc112ee 0x197c6628cf19242 0x32ec3e54cc59982))) (q (q (w 0x32044e988a899e7 0x25dc6628cf301e2 0x3c463f49d39982 0x25dc4e987c911b6) (w 0x33ba4e9ccc10c8e 0x320407385ab081a 0x198446b84cf0c8a 0x31fe0bb88e5044e)) (q (w 0x31fc64080f10f9d 0x12bc51389d311ca 0x2af402d8a7e93a7 0x214c2678cd280b7) (w 0x16e486805b114a 0x1bfc27b86f719d5 0x29fc2268431081a 0x229428f80610972)))))) (q (q (q (q (q (w 0x214a513c1390c86 0x19746698cd5149a 0x3cc51384cf19da 0x198432f805b01ce) (w 0x133c676405b8b3e 0x333402d8a3f1072 0x274c0bb859f0b2e 0x22ac2878c9c944f)) (q (w 0x289c46a84cf19da 0x274c2cf86610cbe 0x5c00c8404944f 0x109c2118763157b) (w 0x2174674801a98ff 0x197466983350666 0x210c2cb84cf18b2 0x4e451388dd11a2))) (q (q (w 0x289e4e986610cbe 0x1ed42cb8ccd00b5 0x16e32f85650f9a 0x3c4669890d10b9) (w 0x210c3e48597099e 0x289c02d88dd11a2 0x16e4e986610cbe 0x2e943308c6711a5)) (q (w 0x289c67688a8944f 0x19845d288d3099e 0x238a513c9d300b6 0x274c32f8a27174a) (w 0x274c3218cd900b6 0xc422b405b80b6 0x108420d84910b76 0x135426b84090ffe)))) (q (q (q (w 0x13c21985df0b2e 0x2ba466044579382 0x95202dc4af00b6 0x10142dd44af801e) (w 0x3c00c801a93a7 0xecc4be4a27802e 0x197463b8b7a92fb 0x2e962a984cf0a1a)) (q (w 0x23642ef84331549 0x2a964e785970cc2 0x1846488c831025 0x2a964768aa5115e) (w 0x1cae00780170e55 0x321262cc921147d 0x38c0b84c778aae 0x152426a8af90a62))) (q (q (w 0xf3c4238597107a 0x316434483d107aa 0x2ef432f897d18ee 0x1434643497d954a) (w 0x23644678553099e 0x23b44738661044e 0x25f6660805b12fa 0xcf462c819115d1)) (q (w 0x33044be8bbd0272 0x333c645497d80b6 0xcd41998723084e 0x212c267850d0cba) (w 0x198446c89cf0b2e 0x25f602d897d119e 0x16045a185511641 0xf441e783d31226))))) (q (q (q (q (w 0x133c28685070d12 0xf4451f883f154b 0x16c4be833d0d12 0x7c42c3497d9982) (w 0x3c427b87d1091a 0x143415b8c8101ce 0x112a574c66111b2 0x22bc030857f0962)) (q (w 0x2ba44d7842b0866 0x198446c89cf0a1a 0x15545b987d095d3 0x330447388cf15d2) (w 0x1a244bec97d00b6 0x1604286883e95d3 0xf4c51f87531226 0x16c4be8ae907a2))) (q (q (w 0x101c49249139982 0x1434607800f002e 0x28fc41f85470aa2 0x25f4489868907a2) (w 0x330202dccc100b6 0x16e02d87f315f6 0x2a02489c4310889 0x2a0632e897d866a)) (q (w 0x198446c84cf1362 0x212c13485e116b2 0x2ba64e7859700b6 0x233a26bc4d70cb9) (w 0xeec4094ae995d2 0xd04078822d0fa2 0x339257dc6470686 0x14cc4ee4b738aba)))) (q (q (q (w 0x319c4578afb0cfe 0x75c33088d9139e 0x238457488e710fa 0x143c62d4afb91da) (w 0x26e457d4bbd899e 0x233c57488e70c86 0x2bee1af805a95d3 0x7e2574c84b15d2)) (q (w 0x66c0cf81b5017e 0x316e10a8902981f 0x32062af854d002d 0x264c4db86130e55) (w 0x26da641c597083a 0x169c3958c85881a 0xeec34185f10c32 0x320c46989eb1012))) (q (q (w 0x39c07887c70ac2 0x16c32285e3145e 0x75c330865f11aa 0xeec2068c889907) (w 0x3c45f48a150f8e 0xd0c1f8853301ce 0x22945ac89dd11a6 0x9a40eb8c83086a)) (q (w 0x28fc46888d511ae 0x16c09c86450c8e 0x31aa641c6610cbe 0x25f45ac4c8798d2) (w 0xcc41ab497d84d2 0x12142224c8987b6 0x31fc6438a149923 0x28bc57c80e701e2))))))) (q (q (q (q (q (q (w 0x165c4e089b112fa 0x16c13481390bc2 0x28bc0788c8695f3 0x25842ec859b1682) (w 0x143c21985e30a0e 0x258602d8269099e 0x15ec45486370b4d 0x24725a0c64516fe)) (q (w 0x48c292814913ba 0x1ad439086c50ada 0x19841848b410362 0xb340eb8abf15a2) (w 0x285448ec40d0adb 0x2d0602d82770272 0x15842be84b90f7d 0x2d060eb8b410a66))) (q (q (w 0x22b4184821d1959 0x75c55f889911ca 0xd045688b41059a 0x3cc07880eb07da) (w 0x25841a183f101ce 0x25860eb864715f2 0x2534206856d07d9 0x28543da856d8776)) (q (w 0x3cc07880eb0fee 0xfc44f5853301ce 0x319c41c89dd0686 0x191c0eb89611092) (w 0x258602d82770272 0x2a0257cc55d144d 0x17842cb8b5917de 0x33244054a8184d2)))) (q (q (q (w 0x2a0446d822d0b4e 0xd042b08a17081a 0xd0c07380f10f92 0x258442188df18ce) (w 0x16c09c86450c8e 0x261c3e64961899e 0x143c1a180e701e2 0x285250bc65f0c8e)) (q (w 0x14cc40787cd0ada 0x39c07980f101d6 0x22ac51789dd07e2 0x23a446e81d7142e) (w 0x9dc09c8c8312c2 0x19722b6c65f00b6 0x17842cb89b112fa 0x12e43818912901f))) (q (q (w 0x874206886b0d36 0x261c1a084f50a1e 0x3c407587b90ac2 0x191c1a180e701e6) (w 0x21dc43a875910ce 0x21cc267887b101e 0x197c43c88330cc2 0x2d622b6c56d00b6)) (q (w 0x13d24b0cccd086a 0x234a228c4f108a2 0x9a44b0c9611372 0x198402d8643147e) (w 0x133c407497d8ada 0x13d2540c05b142f 0xfb433b8533123a 0xfc407380f301d6))))) (q (q (q (q (w 0x191c0eb8a810686 0x319c26782770c86 0x203c46d491d80b6 0x15b4321891d1372) (w 0x247602d897d099e 0x14ec29a8c951731 0x20e44bec9dd07e2 0x75c4dc8845199a)) (q (w 0x210c3a888351076 0x24762b68643123a 0x133c287841d19a1 0x2a044be88aa9503) (w 0x1dfc32189b911c6 0x197c46a88bb112e 0x247446e81d70cc2 0x21da3bfc56d0cbe))) (q (q (w 0x20cc267880f18ea 0x15b43bf887910e6 0x15b602d865f0cc2 0x1ed23bfcae91242) (w 0x1dfc4248977141a 0x19d23bfc56d0c8e 0x190c32383411926 0x22ae2f08597112f)) (q (w 0x22ac45dc9b91089 0x16c321877f15f6 0x198446a477f8ada 0x33c42b648d58cbe) (w 0x15b63bf865f15d2 0x32cc3e280f1145d 0x3c43e283bb0ada 0x21c462888070686)))) (q (q (q (w 0x20fa3bfc56d0c8e 0x188c13a491d8ada 0x27044dc88c884eb 0xbb45bc828a92fb) (w 0x12e440383f1048a 0x17845ac842b18a2 0x3cc0758baf1192 0x1dbc4be88a3145e)) (q (w 0x233446288b1110e 0x9a43bf887103ae 0x19842b6805b0c86 0x197c2b688cb123a) (w 0x2ba4490856d118e 0x2d122b6c56d107e 0x203c2cd8405165e 0x133c5d28b7b1916))) (q (q (w 0x15b402d85530a1a 0x233c33088d90f12 0x23bc1dd88088eff 0x19fc1a180f10f8e) (w 0x191c0c8855310e6 0x19842b68139067a 0x231248ec6890782 0x2a242ec497d8cc2)) (q (w 0x144e28985e30866 0x55c40383bb0335 0x1f141be88ef03de 0xd0c07380f11972) (w 0x191c4a5885910e2 0x24742b6856f0c86 0xf041f183db07c2 0x235a3bfc77f0d12)))))) (q (q (q (q (q (w 0x2476330864312c2 0x39c07889390f9d 0x191c1a184cf0a1a 0x14342678c9d0ada) (w 0x16c134856d123a 0x31d4464491d8efe 0x50431b83f09273 0x16fc2068449088a)) (q (w 0xd0462a82150be2 0x178432388a30686 0x9a45ac842b00b6 0x144c466893900b6) (w 0x16c134856d12fa 0x144e3bf891d10e2 0xcf41b7c13906dd 0x2d8c4e745138a26))) (q (q (w 0x144e289865f108e 0x16c3bfc35f1095 0xcf4552405b8a26 0x144c02d856d18b2) (w 0x144c02d8921107e 0x144e07d873880b7 0x2db22b6cc751091 0xb64617491d860a)) (q (w 0x25862688c7e9273 0xd024bec26d0bb1 0x18542de4a2f8c8e 0x18f6258863c9503) (w 0x4b428a8bf70a11 0x2a962b08bc29513 0x23ec33d8bff15f1 0x5c00c872695d3)))) (q (q (q (w 0x79c0564afb801e 0x2d0617b83ea965f 0x26225a2c0170e7d 0x9144b44b638a22) (w 0x2bce0828af292d3 0x1e4a554c5f11551 0x12c42264b799242 0xa7e14f82c0974b)) (q (w 0x2ebe21382510b79 0x24a24d5c4271355 0x23644678929825a 0x212c02d87ad0cc2) (w 0x2fde28888ce9787 0x1eb433088d91786 0x9dc65f4bc380b6 0x2a944f187c6985f))) (q (q (w 0x331a552c661083a 0x87c2b088090776 0x2a944f18a2f0f8e 0x2a96182866111a2) (w 0x22945498a4916d9 0xc1455288d7199a 0x19845e188d1185e 0x1ed2524c661118a)) (q (w 0x24a442189891432 0x2a9464e8848954b 0x2a966178929099e 0x26a44e0826d08ad) (w 0x14c35c89c288af 0x2a4c5b6815505b2 0x39c0df81c903b2 0x228c182834307e2))))) (q (q (q (q (w 0x198432f864708ae 0x2a94463883f025a 0x21c222bcc2f1492 0x26a643988331252) (w 0x115e617866108ae 0x3372059c0470165 0x14c5498acb15e2 0x7240ec80e702aa)) (q (w 0xc144ea8343037e 0x2706096865f0c8e 0x115c33086471985 0x2a9648788449493) (w 0x2a944e08cbb11b5 0x292422b8c2f0c8e 0x270465d88769383 0x6fc1f8445788ae))) (q (q (w 0x18543958be91686 0x115c47d866118ee 0x231433086471986 0x3c54749c18cc2) (w 0x1440f98c290aae 0x1356282850909aa 0x30a42a485571079 0x1354026812d03e6)) (q (w 0x2f0c4e086850c5a 0x16f222bc457185e 0x135663f872b0c2e 0x197419983351201) (w 0x165c26a84d11356 0x28bc10a821f1012 0x19844998661147e 0x198446b8661118a)))) (q (q (q (w 0x1cae1e08a9289ab 0x1414284865b0ba6 0xdb45e184d5025a 0x30bc22b8277067a) (w 0x115e3308c2f1352 0x1f1c26ac5610c5d 0x87c4f1880918e2 0x167c4628a2f060a)) (q (w 0x330c330887311a2 0x2472284c6610c8e 0x181454986771272 0x19d40e481d90bea) (w 0x147445285d393aa 0x1e8c22b8643118a 0x222c45a877300b6 0x21cc28488d711a2))) (q (q (w 0x146c46245098cc2 0x198402d87a30a12 0x278c3c5450988ae 0x253418283bb0c5f) (w 0x2b242de852109d2 0x245c10a878f0c2a 0x16c32387a50682 0x1112274c59708ae)) (q (w 0x16f416c840d0d72 0x312c30a84b9123a 0x69c46388071146 0x198432f89d51526) (w 0x191c1a08215122e 0x115c27485110a2e 0x2322274c5970a12 0x30bc2888341044e)))))))) (q (q (q (q (q (q (q (w 0x13a428484570c8e 0x2e5c0e48b1c89d3 0x27545498c4b123a 0x228a290c5350a76) (w 0x22c4443876f0ba6 0x145c32188c7119a 0x142422b8c2f0a22 0x158c43744e989d2)) (q (w 0x21c22e9c7b90a9e 0x16c27487970a22 0x1a22274c50908ae 0x1454395c7970e56) (w 0x16c22b850909d2 0x645a244579786 0x21c0d044e9801e 0x2f0c4908456810f))) (q (q (w 0xd044a88a388a13 0x2a9422b82770c8e 0x13d222bc6470a12 0x1cfc0738427171e) (w 0x197419a83330686 0x1e8c3218647099e 0x165c02d87930cc2 0x190c4dc87a70f42)) (q (w 0x16c22b88a38f56 0x23162888928914b 0x20fc51f851119bd 0x115c45285091092) (w 0x14262a4883c88af 0x11342188c2b00c5 0x157427448a5888a 0x103427a89b71203)))) (q (q (q (w 0x39c6258c0d114a 0x1e743d383430972 0x191c2678c67101e 0x19843d1865f0c8a) (w 0x16c22b878d0f4a 0x16c18c805b0f42 0xd8c3f446459786 0x19143308457114b)) (q (w 0x231646287e69267 0x1914499845706c6 0x12344d7883c8c8b 0x1d42f189f908b6) (w 0x277222dc5170866 0x1ed40e883431766 0x20fc28884cf1312 0x16c3c98a3f0c8e))) (q (q (w 0x1e4c22d88391086 0x28fc22b87d700b6 0xdac41945178c8a 0x1e4c22b87d70a2e) (w 0x1e8a28bc64500b6 0x115c330805b114a 0x16c462878c8c8b 0x228a323c64508ae)) (q (w 0x191c1b1851700b6 0x1f5c45588489147 0x2296451851708ae 0x145e45185170ad9) (w 0x228c28b88a51089 0x191450b87a08a2f 0x1e82451c05b0c8e 0x145c322833d0322))))) (q (q (q (q (w 0x26e43d5419180b6 0x190c45187a70322 0x646323836300b6 0x142663b85091851) (w 0x7cc28488971091 0x1d4c2cb85e11462 0x1e4c22b87d70a2e 0x6445e18a3f00b6)) (q (w 0x133c650856c83e7 0x1f5c22d85170a2a 0x28fc02d879308ae 0x20fc0c881f3108a) (w 0x243443041918322 0x13cc4a480e719a6 0x26ac2838437083a 0x235428884cf0b42))) (q (q (w 0x644423805b0f52 0x26243e641f38cbe 0x238c63a89e311d2 0xc14465851103e6) (w 0x1fbc02d87a911aa 0x64443c81910cbe 0x1ea442383630cbe 0x248432f819100b6)) (q (w 0x64432f8847139e 0x7cc54488dc83e7 0x23544e787a9108e 0x16e02d865f0322) (w 0x64608181131581 0xd5a0f9c59b12f9 0x2b21ebc26f07ae 0x263a22bc3d7132a)))) (q (q (q (w 0x3082093c331024e 0x414398445b89a2 0x2714432450781f6 0x20bc3f988130a13) (w 0x141a28ac3bb074e 0x24dc4674507820e 0x54c60e45158a2a 0x26ea28bc1070196)) (q (w 0x9ec0e481d905aa 0xbe410f89e707d6 0x233c4ff85171026 0x1fcc1bb87871182) (w 0x14844af4517905e 0x1fcc45788ed10ca 0x145c3c3889d1182 0x5c20545158a2a))) (q (q (w 0x19743b1800f0032 0x13762a5855d09ba 0x1fcc28bca190fa1 0x230c1a045158a2a) (w 0x15b62528a9e8a43 0x2e4c09080d90685 0x145428e88ce81b3 0x19161d2894c8a2b)) (q (w 0x1482323c32317b9 0x73c34c47a9985a 0x145447047cd8386 0x89410b86ba8a2b) (w 0x194c26583430682 0x145628a887c8fdf 0x16341e186e30521 0x1b8e32a837d0702)))))) (q (q (q (q (q (w 0x217a28ac3630a29 0xd7428a4847800e 0xe2c16f82728a2b 0x82c1c5427386ae) (w 0x185457a420b86ae 0x59451e80ac90c3 0x12428048978022 0x10b43df48a3808a)) (q (w 0x82e1058272914b 0x9ec0e481d913e9 0x2714542821f13ce 0x2d43b6427385f2) (w 0xb7e16f8c189157 0x1ef2461c1dd165d 0x13f442d47bd8812 0x1a4436c825c918b))) (q (q (w 0x23560fe85ca9197 0x13fa46ec9f70d76 0x82a471c4cb01a2 0xc0c34c420b8662) (w 0x23a663487c48607 0xc841918043182d 0x87c48b82810692 0x107c01f493385f2)) (q (w 0x25f6243845c9273 0x13f23d4c6470f51 0x152c6514989835a 0x10742f28458931f) (w 0x94457949a980ea 0x72455c44218842 0x257c43088ec935f 0x5460a8823d10ca)))) (q (q (q (w 0x84c2ee82930c65 0x165c199826d047a 0x21863c489968c67 0x21924e0cab71631) (w 0x171431f49cf9302 0x8d41ec881293eb 0x2b24fcc90d10ca 0x7740f386b5058e)) (q (w 0x46406c81550d8a 0x1fbc27d84ff0ace 0x145409c8177020e 0x23044678789113a) (w 0x140206cc8e10f0e 0x1a642b386c5835a 0xfc41f687a905e6 0x12ec06c87d103a2))) (q (q (w 0x10dc2d088d9085a 0x230444e8787115e 0x21f447088eb119e 0x134c0a8840881b3) (w 0x5465ae84f30a66 0x41c3c4841d0842 0xc841918b8a8843 0x89c4ad83410692)) (q (w 0x5dc2108a1791ce 0x233c44e85150272 0x230447582731026 0x36443e88e10f0e) (w 0x36643e88e10a2e 0x34401588dd0681 0x1fbc515899909fe 0x313427b88ed0a66))))) (q (q (q (q (w 0x145409c8177020e 0x9cc40988cf113a 0x21f451087871182 0x1b12210c40d11c2) (w 0xbcc39786990ae2 0x7441f883ed0f52 0x112c25984210fa2 0x1e1c21684bb0892)) (q (w 0x21f447088c1113a 0x1e2420e81508843 0x4e40bb8a17020e 0x204c467889d0a2a) (w 0x1e1c46088eb04e6 0x1bc28b887d11c2 0x3640298421115e 0x1454475892911b2))) (q (q (w 0x21f447087f3119e 0x19742718a1e80df 0xcc443083a30b7a 0xd042f88865042a) (w 0x41c4cc867912be 0x13c421384da81b3 0x23b406c853309ee 0x24cc4098c4d0c66)) (q (w 0x1e2444e81390b2e 0x366083817710fa 0x54619083230d75 0x163c1a08349181a) (w 0x10d406c88e7044e 0x22743c38139115e 0x36628a88cf02ee 0x15842f8867911d9)))) (q (q (q (w 0x177c5cf8c1f0a66 0xac4be4273820e 0x16ac2d483210646 0x89c2c783410692) (w 0x36421d827311ce 0x233c3c385151252 0x9ce50c88e081b3 0x1bc13980d90fa1)) (q (w 0x1be41787f310fa 0x1ba06ccbcd0d61 0x3172037c36306ba 0xcac32e42738c2a) (w 0x12ce5428b0c8843 0x9c225dc0bb0ed9 0x80e2ec85d50406 0x10ba138c48b0b59))) (q (q (w 0x414289442f9862 0xde01b842889b7 0x2be2175c1c905d5 0x9341a844e38a96) (w 0x145656b80648a27 0x5ca28bc339120d 0xcdc32e45718376 0xe2c2b883908c67)) (q (w 0x1a0c30c82e48ae3 0x1b161d284d118d2 0x134c2048c8f001d 0xd02065c0cb09a2) (w 0x30ea3f7c89f0436 0x90c1454861861a 0x180c25c8a7891bb 0x1a645ed8520920f))))))) (q (q (q (q (q (q (w 0x2d1c5bd45218d62 0x24ce2f085ba9253 0x148250bc4d116ed 0x1ea41814a1f8386) (w 0x1864340430387e2 0x31fa517c5631443 0x4244a44a31942e 0x28f61dc89369473)) (q (w 0x10744da85d709e5 0x1be037884a8baf 0x13a2138c48504e1 0x104a51fc5630a9e) (w 0x1a9438a4a498df2 0x2a2630986828e2b 0x1722547c61910dd 0x158c5444a9f85aa))) (q (q (w 0x2a260228c348ac7 0x2a96424835b0fe1 0x39404684d9002d 0x13660b28c0f17f6) (w 0xe4a55cc1d30d61 0x14bc1c84ac981ba 0x102a210c4210ae2 0xc045b542098412)) (q (w 0x4bc0af80e495e7 0x66c042897081cb 0x57e14a831a825f 0x169a18dc06104fd) (w 0x11e257cc3fd0806 0x2bc45774479801e 0x2bde0e28af695df 0x2c365fd808d002d)))) (q (q (q (w 0x335a58cc24d1421 0x187a58ec017001e 0x1b6c12e4b2f8542 0xc2417b8a1e968b) (w 0x2ae250fc3eb07da 0x185c4114ab9838a 0x22ae02188aa968f 0xfc254bca970291)) (q (w 0x120425f4b77839e 0x9fa5c5c63b0c7e 0x10c0238745060a 0x2e4e1918342971f) (w 0x2c8a4b4c59712d1 0x126401b4b238652 0x12661968c62806f 0x138a1ebc33107ad))) (q (q (w 0x166438444e38aa6 0x259e2f089668e13 0x49a5bac51d16e9 0xcc44ca41278202) (w 0x15b6024856c932b 0x28ba499c5971265 0xcd40724a2f8776 0x3fe13b80fe81cb)) (q (w 0x225a5cfc2351839 0x100c04848978746 0x12ee25184ba8123 0x108222bc33108ad) (w 0x28c15644218656 0xa9633482a4855b 0xab2210c3a10841 0xe943d842ad88ea))))) (q (q (q (q (w 0x17844b44bb3874e 0x2f0e1b4881492d3 0x2f3600780191581 0x16725edc2411421) (w 0x16ac44942118422 0xd5a5eec3fd0806 0x1b7c39a4be984d2 0x44c081873e97f7)) (q (w 0x305e292893e981f 0x1a0a26ccc8109b1 0x43c39f4c1998ca 0x30e42744c1d8202) (w 0x6260fc3310746 0x13dc08484090e12 0x1012610c4d118fe 0x28e459c4c29807a))) (q (q (w 0x28e620e85e512ba 0x30ae29284c909f5 0x13bc64581010809 0x404087801a9863) (w 0x30ee08781a0986b 0x298a618cc3109e1 0x2ec462acc2d01d6 0x16462c885c698b3)) (q (w 0x246a259c4b306a1 0x2bb40a34c63873e 0x18442fe870c95db 0x310e1948c428bfb) (w 0x31fa631c32b18c5 0x8541a44c658a46 0x35e06b814498cf 0x31c61cf839d0f61)))) (q (q (q (w 0x31c43d983a30fe9 0x82c4ca813498e3 0x138c33f420b89a6 0x320e120837298ef) (w 0x323e113858f0b55 0x324e00880090e7d 0xd223f7c7ef0d29 0x4bc0cf4c958456)) (q (w 0xb0e04482c2825f 0x522130c2610425 0xd6c4224c9d84f2 0x328e2ff89be9943) (w 0x131217dc7c305f5 0x94c1a847c394ce 0x199c32a4cad821a 0x43608685129967))) (q (q (w 0x23d40568559010d 0x1fb2043c2990032 0x2b72289c7d3140a 0x75c55f4add834e) (w 0x330610a8a9a9977 0x9ea661c9d50fd5 0x5c5e64cc58446 0x33260e98a00998f)) (q (w 0x331a4a7c3b7129d 0xb8c3184cc78ec6 0x33365178cc685c7 0x4fe09f813b15d9) (w 0x180c559cab30cb9 0x320e641835095db 0x333e4b2861312dd 0x84a668c35b0e8d)))))) (q (q (q (q (q (w 0xc7c4184cd5853a 0x33661ad884299af 0x19344dc4cdd9052 0x18c62e0863099bf) (w 0x2fe0cf80bf0335 0x16f25f5c20517d5 0xf841ab4ce598c2 0x214056426584ca)) (q (w 0x8bc5ef490b9216 0x2616334898497bf 0x33a61a180eb0fdd 0x33a2675c47f0d2d) (w 0x199c5dd4ce9913e 0x302c5b04ced93b6 0x29545e64b618d12 0xcc41ed85631872))) (q (q (w 0x15345134cef874e 0x304c43f4cf18abe 0x1f92609c3ff07fa 0x31fc2de4cf38a96) (w 0x1c6038893899eb 0x2b2249cc1ff0d29 0x102c4e94ac98672 0x331a4e9c24517de)) (q (w 0x29b401f4cf789a2 0x1c2536c3a30112 0x308a038c2430112 0xce426c4c238a9a) (w 0xf0c5a044d98746 0x1a241ed883e9683 0x33ee2ae8b2099f3 0x23ba67ec67b17fe)))) (q (q (q (w 0x33fe40386890782 0x19d429486110d2d 0x19a4152895f1516 0x269c3c042a597a2) (w 0x1c9c3de85db0c1a 0xa241418a67080e 0x8dc123838b14aa 0x15541cf82150492)) (q (w 0x176e195811118c6 0x13f23c0c2ef07d5 0x192c333856b8ad6 0x132429284fc94cf) (w 0x299c33b86750bfa 0x17f635a869d0e42 0xf042ed8b510ce9 0x72c3da860711de))) (q (q (w 0x176e67f87f713d6 0x10061ff840109fd 0x17f425284a70a01 0x33a41158bb08a03) (w 0x26ec16c863a8bfb 0x332447781c5054a 0x2054180860713d6 0x15bc41a87511076)) (q (w 0x25c2152c5db0fee 0xa9442445db817e 0x1c8606a8654854b 0xa943fb8c511085) (w 0x133c2868bc6854b 0x32be0d38cae94cf 0x29c24f7c66113dd 0x13440ba4a718cd2))))) (q (q (q (q (w 0x16c42144ce989a6 0xd2c0d045b188ea 0x5c3b1840499ff 0x1fea680c4f50a62) (w 0x10646804d0393aa 0x13c427a851f083e 0xd74088818b032a 0x2fc0b38404832b)) (q (w 0x331c0b181f90142 0x341627a803d0832 0x1534683c55f198d 0xd7408883591a0a) (w 0x65619481951236 0x4440ca851f17e5 0x394202419586ba 0x183447b40e5814e))) (q (q (w 0x1fec426887717e7 0x157c0074d0590f6 0xf447a8a150a9a 0xf841ae81110012) (w 0x15342af80189a13 0x95c00988f5142a 0xf841ae835b0222 0x251c5604d0b9a12)) (q (w 0x7e450a80a1031a 0xd7408883590652 0x1264684835507c6 0xfb43ad4d0b9a16) (w 0x6fc1ac8d0b11ea 0x95a685c3e10782 0x4400a8957053e 0x157c24b819f02ea)))) (q (q (q (w 0x342c01b842908ea 0xd2c1ad81111a12 0xa7e1f183e107b6 0x26d411f8253080d) (w 0x13442a6853087c7 0x15341948d069a13 0x342e1118aa49a0f 0x2a94686c3990f55)) (q (w 0x19a45e74d0f86ba 0x1fc25e7c6770cf2 0x2f3c46f88111a1a 0x235c50288089a1b) (w 0x2816321866111a6 0x234440483990f45 0x13f42528c169a23 0xd5c08c84ff0802))) (q (q (w 0xf040d3825905aa 0x2d4138827b0086 0x279c111828107d6 0x2adc57f404385f2) (w 0x2aec588853b0a6a 0x1e3c40588110ff2 0x1e9c1cc88da8803 0x3444200804315ff)) (q (w 0x1fc433485128087 0x2f444064c178fb2 0x343c4084d118d92 0x34340218d1111be) (w 0x10e6828a05182e 0xd641948c6310ae 0x10a502c35d06b6 0x10e1ae835b0652)))))))))) (q (q (q (q (w 0x10c1ed8beb0715 0x2732021c34b0652 0x2840538c8903f2 0x434560804d009e) (w 0x28141a580430932 0x44426384d309a2 0xd7468383590652 0x1c9c50188508087)) (q (w 0xca46638167184e 0x66c0d082b5112a 0x126442b83b5032a 0x43668381110652) (w 0x6c39f83990e15 0x34040b38cc6832b 0xca46828c17032a 0x107c20c810d06b6))) (q (q (w 0x44427a84f10a3e 0xd641ae80431a0e 0xbe40eb878e832b 0x305c1f583ed0966) (w 0x83c1ab8d050782 0x544a081350cba 0xd6c1948177032a 0x147c20f8419021a)) (q (w 0x341c08884f509e2 0x6561ac835d0086 0x95a0b1c163198d 0x58c0ca8c631282) (w 0x147c20f8419021a 0x44402184f509e2 0xd741ad8d070652 0x294c01e82088087)))) (q (q (q (w 0xf6c6318cd314aa 0x44427a8329073e 0x31c485410d9a0e 0xa7c0fc8a53014a) (w 0x4441a58cff04ae 0xd6c68383590652 0x2b8440540c786ba 0x88c57f41638f1e)) (q (w 0x1fc20b1c27b02c6 0x58c60b419597e6 0x8261118a9a82c7 0x21dc3ed879710d6) (w 0x58e0b1820f8ff6 0x1e3c3e981d71a05 0x58c6828c6d0602 0x1ef4098835704b2))) (w 0xd6c1ac832914a6 0x133c278850f06ba 0x1318222 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,837725059920863261),(7,14631403653),(11,14631403667),(12,14631403683),(13,1008895386771816544),(27,125357748953229),(33,5172638439628012613031413601968285),(45,974901),(49,9740061028098951421956),(50,9740205143287027277828),(51,9740205152083120300036),(55,1144037463540572278),(56,64382716264812289597800581),(59,941344691298836612),(60,900803498022609028),(61,900812294652502148),(62,900812294652559497),(63,3984699404446899347473),(67,37388959412266333352462608167037206662),(71,544755279439118144216222564484),(72,250093812170447533423001124868),(79,14942214005766452543494),(86,95668115996806),(89,30830486299435568262791184),(92,60476360892425),(95,8117414155484147122321),(99,1563322068677944908568339459048903819042916136335256420484),(101,65289853522527713026613382),(107,144130033160716307),(108,20771337609745775615846075549136060422),(114,519994362848713737483528077444),(127,8117522257818525302825),(134,77076880259266748523913373),(144,1252017190694215698),(145,1252047977422446610),(146,959369535638675603),(147,7859155249146438557843),(151,4462595634781988683334969405374598),(152,188589616151297329930539862503728745022550889131647108),(153,819743653069250706),(154,963857191877664914),(155,963870386419859607),(159,470472529851948959311327338519),(161,68726724927524),(168,163424105334474099626738761732),(174,68726255165485),(175,58035339221018021035573392),(177,343042513397940826542449994875709709221926),(181,1026913082406707240),(183,8080516166485946712196),(191,309515538076279680325013184518),(200,7859128224800230776966),(202,9297915673416309252136),(210,549474892626935839),(219,88521357598816),(220,117658147291287),(249,1044962120432017571),(257,70126220951332925597876389),(260,3726571092053426774041),(261,313095338736826346591202296193208705851544),(262,124258908168355),(263,564561111289438572622289305648),(264,126459139874987),(268,59380406231075),(272,216197523877076997),(282,102815948365981),(302,1324083581899038754),(303,1324114368627269666),(304,68310876637340193592213667),(306,9408663734191960432790),(312,55531578957860),(313,139103590375597),(314,131398888071241),(335,42373767282456736103698732991225536669),(338,77078318979195461024882713),(342,34564086254850300066267488124841107589),(347,17047437516),(348,71636086715060426458071173),(353,71333560112251041129668741),(365,1031445275377049801),(366,1076457628526428294),(367,126455314186407),(368,71333560125763489614766213),(369,16040902827),(370,119860458913820),(371,140200484659367),(373,123616244075262640916799494),(381,855786745685557292),(385,12961311758884995842554548889969729542),(389,1582186420220897410657437207363590),(392,869292046204256390),(396,1148518520494489624),(397,328789163828887577),(402,4501537034272000925731),(439,105565331554329),(460,436884901003075609),(484,1031427131153162388),(486,463897153052680200),(491,1040434330542137494),(492,29140078370836),(497,69823915650907828718575762),(509,89070240825411),(512,41875225587541752003337408999963590697),(514,887298196832829572),(515,109412279795844),(516,950348591616016516),(517,1022406185653944452),(521,1459208065542299652),(522,11953940561512800755716),(523,1459221259950268420),(525,1062976521022054601),(528,76472896861219259547877522),(532,1026932878649892996),(535,252561531298705554139634515972),(536,179227241136199),(538,14362935495),(539,15436677319),(540,15436792007),(542,35666890761363059643064389),(552,8117526774615044055188),(555,571985124563274103195517976710),(557,990912328840470685),(558,22972247214591635689095172),(568,14942340130748496445506),(569,923326993851793540),(571,986377388634980484),(572,36225600897834802695527964326586613764),(586,68916741670855888258367620),(588,959366238043398301),(590,507612242114560930430376452229),(592,71334482607099957166186636),(597,114912656949392),(598,89070240825423),(599,65893984251321865720864930),(605,237708969987889299084955287558),(607,12396644407632368042000),(608,1013430876934611145),(610,140203705983159),(614,1837518131762454546),(618,1139540462392418461),(619,124259243802771),(620,4543787171710048949956116472823955),(621,7084279393766033498176),(622,1139532216323973298),(625,139103053717600),(628,119860458881048),(640,170160791520733802707181978511431855898630),(641,968391031967523014),(643,89070979195029),(644,1144016563490627625),(649,8412490009114829602856),(650,653654103178505948025053118473),(651,124259512311955),(656,2048716508564178817836828718137350),(662,465521675725584822268471689356),(668,8389353501),(670,53331481591837),(689,1139536613564973213),(690,563003283292266521),(692,8032096675049588280127517135863814),(693,866593694353625057942997024790),(694,3763460089245669244944),(696,65893393987040003075834002),(711,55531981414441),(712,531485236350738502),(714,14905446649199623692322),(718,126459139874978),(720,968391031162069145),(728,66196437157240144643006596),(731,7181475876),(745,1139532214645030940),(747,571997517122971441599870042246),(749,4462595634781988629291773876928646),(765,58830650449961),(766,14647012061240868675590),(768,14610312254268725903426),(787,59380808933417),(789,1648378493627318318),(791,5756068751471416836120),(792,16040444007),(793,124258908332195),(798,131405666156592),(802,1139536614571597997),(803,3557007379),(839,2028404381750012634529708617285636),(840,14499438098204019703812),(841,1825580282690812405835944039596036),(842,14647012050793696116740),(843,262472305979671133941301526556),(844,14610172612439680614406),(845,15089733908562725355524),(846,15089787958356128956422),(849,3252489),(850,3350793),(851,3219725),(852,59380406329389),(853,3285261),(854,3350797),(855,14351918195407746891782),(856,14462598659850004201478),(857,15053020601789300105250),(858,14794640053176776130566),(859,14647192232167689969698),(860,3763523139640452431888),(861,163418362088262686699541282820),(863,3350805),(865,3252503),(866,76472417353963032892637212),(867,3219739),(868,8389484645),(870,3350811),(874,3219749),(875,3252517),(877,3252519),(879,3350823),(880,3186987),(881,91302017975112093395134719649205896043386088930279430),(883,184665178854596613),(884,68726255534148),(885,3187007),(888,3350847),(889,900808995714924616),(891,3219781),(892,3252549),(893,3318085),(896,3252551),(898,14499618272979467206722),(899,2150187987981889633573664434176034),(900,1031441426414936227),(901,774708206148550700),(902,15053020595190753755202),(906,2760969),(907,756693807639068712),(909,8707903660214080315556),(911,1765463836863447070),(912,4501537032620585689107),(913,139648849559684),(915,1026909785281298532),(916,729668911339962396),(917,1148523468296626200),(919,119687235224564391571881990),(920,116559105376388),(923,810737003167514676),(924,864780198695960640),(925,100066430959748),(927,729666712316706840),(929,1134996176338190460),(939,454892702174224403),(943,959370085192925212),(945,14631403655),(950,1947304454500553425822304321011718),(952,65893984305373307922112576),(959,17047232681),(960,35738289037357),(973,11419197076555677939049360733958707010131013451780),(980,14647012061240600272902),(990,66498779121444518171295876),(993,9408681751339047674018),(998,119686534126683053747314694),(1007,66498779234051551420006532),(1010,119860459012136),(1015,119988322805685195720671236),(1023,14631469260),(1026,119860459044908),(1031,8523427203480563409065),(1038,8412471988114417819676),(1041,119860459110452),(1051,990909029164671124),(1054,14631403702),(1059,1026922973514604573),(1064,837758600931737658),(1067,7859128224800969097373),(1072,56826413392396192471875724),(1076,14610384315710249123869),(1079,119860459208768),(1088,386269332112014665571836854288),(1090,7859155233203050152083),(1092,14228660405),(1094,58337570675921678262050950),(1096,62870636635070970534658181),(1098,1148521271623344298),(1099,463042169349179571497212215443),(1101,1067470223769706644),(1103,14647012061241271173124),(1105,64877494984711),(1106,7379400247656378327068),(1109,237708063293524588113074257929),(1113,55529297059881),(1117,125356540403834),(1119,138553096503420),(1121,783714856385847430),(1122,64684394069654519379607574),(1125,163421989308510949497330778116),(1130,4353895526037841027107),(1134,70124191570778093303955589),(1137,531472589483319315),(1140,139103053250588),(1143,4362584109),(1144,8449599696438547857609),(1145,436899197472735261),(1146,1013405584475791494),(1147,8389492795),(1148,139104060186805),(1149,139104060448981),(1150,2150158270771006118228631549427716),(1151,986391134744920196),(1152,9335047916675744858136),(1153,3959857188),(1154,1764762774112797123438590556241924),(1155,454916893577846829),(1156,53330676531225),(1158,3959857172),(1159,55528894382121),(1160,118211795796118),(1161,12027736550504988745796),(1162,55528894382125),(1163,29140413947945),(1164,563003286043729945),(1165,7859159751647963676829),(1166,495449290224181289),(1167,990910679572750483),(1168,17114341559),(1169,15905824890),(1170,118761685950662),(1171,1139540462392541341),(1172,564567156804174040833103331528),(1173,35737349365785),(1174,100065961246871),(1175,1071983720276500646),(1176,972895731307823254),(1177,1040457421158686884),(1178,2089023),(1179,139102516641949),(1180,119988322760644801400455172),(1181,125908175700131),(1182,8560320693827207323812),(1183,2150158270771006118235229424582662),(1185,99516070494248),(1186,139102986444981),(1187,7859114700806403817619),(1188,567045152502920110435027959940),(1189,116559910781072),(1190,1139536614571606189),(1191,139103590326445),(1192,139103590424749),(1193,990912329042010260),(1194,17114341563),(1195,105015240040582),(1196,574469467638996418572978274436),(1197,56631627382820),(1198,8560320698775009566884),(1199,8389361723),(1200,125908377297093),(1201,846779546565206189),(1202,16980222149),(1203,1040457421158719657),(1204,1139537714687090857),(1205,6936791021115491508372),(1206,1139510223138218132),(1207,1062977070912282820),(1208,56826413405900393277423750),(1209,1148524020670529670),(1210,139102986444957),(1211,139102516682909),(1212,1022438076189417620),(1213,139102986346653),(1214,32945885226412326380421124),(1215,68726255484973),(1216,139102986395805),(1217,139102516633757),(1218,8389091373),(1219,9335025397028340605076),(1220,4353854987594686259231),(1221,2150098845114467901217068145491972),(1222,8523427179288354660498),(1223,1139532216055365696),(1224,139102986403949),(1225,8707908163813708046537),(1226,846779546565075101),(1227,6899906537417474179206),(1228,8389361715),(1229,6936768500368374071405),(1230,855787295844180131),(1231,725165861937872960),(1232,8389238813),(1233,59380137992209),(1234,212945635287622766310694371332),(1235,59380540940324),(1236,69218973125754597615673497),(1237,8449581680390569140357),(1238,990912329042010308),(1239,53330676506655),(1240,8560320698775009304709),(1241,124259244089522),(1242,1040457422299799716),(1243,1139531116543770772),(1244,8389607525),(1245,23576378033472625478598662),(1246,869298094726373530),(1247,68726725320740),(1248,106179065928800743338298495913529268371462),(1249,53331213467656),(1250,32439150157865),(1251,8560320698774203957381),(1252,119859250946199),(1253,71334187369106840803901597),(1255,1144053408338255930),(1256,328785314934104084),(1257,4706086068966863471647581159964806),(1258,4362412064),(1259,56631627259949),(1260,35738288889881),(1261,14610298737421724516418),(1262,53332488560672),(1263,1031448573240443021),(1264,8449455562006669402260),(1265,53330676416541),(1266,71334187369105191335133341),(1267,35737148137504),(1268,53330676391965),(1269,4362444832),(1270,869292046472691846),(1271,463924643527991334),(1272,1040434329870999715),(1273,53331213451272),(1274,463914746849394727),(1275,255045572327589054522597621764),(1276,9371680162498933497876),(1277,8389435484),(1278,8389402701),(1279,139652809531549),(1280,4362338321),(1281,8389435451),(1283,57430876315714855898464410),(1284,8301994210404001357972),(1285,139102919499930),(1286,29140413816857),(1287,454892702644117512),(1288,842272647731773588),(1289,68725986779165),(1290,67707963425188350933532820),(1291,1139531116745236628),(1292,53330676359197),(1293,127007687327907),(1294,14351864145614343290884),(1295,250087464424392286592387227654),(1296,1139531665762648237),(1297,24483552063062511833915398),(1298,20771398456974586570857357837525565446),(1299,123159933714528),(1300,17114292407),(1301,68725651185684),(1302,837765198806908986),(1303,139101979648157),(1304,9335083944373252563092),(1305,59380138057776),(1306,8389361709),(1307,1148522920622030982),(1308,567041827846181647724343140486),(1309,819747494715301908),(1310,139102516584605),(1311,1139532212296941592),(1312,8154447273364238590130),(1313,130300517498972),(1314,102266796220508),(1315,869299743993495686),(1316,1787970838340345860),(1317,140203706032315),(1318,14832083003),(1319,8412471985915394564120),(1320,531481387455619119),(1321,104465887019143),(1322,855787295844049043),(1323,64382863906313925882445964),(1324,486444288650321940),(1325,864793387331919892),(1326,59380406312996),(1327,8449410519962276364451),(1328,4353895523839958990921),(1329,14647012061240600199174),(1330,531485236082286630),(1331,1013428127954018461),(1332,17114259615),(1333,1148520721598988442),(1334,41875002483513201614377615823303934085),(1335,262472608100405034160608231430),(1336,2535494342074613157980039253737478),(1337,554626153516774707917492453380),(1338,37887541377321827859103476480848560132),(1339,4612122903327317114900),(1340,59378997141549),(1341,59378996977705),(1342,486445391383207977),(1343,436889300727308313),(1344,9335083949869669654692),(1345,119860459159610),(1346,35738289020969),(1347,15905456176),(1348,25994783020972103023345680),(1349,32439150026777),(1350,2150098839976533167854894152990724),(1351,9335119974268373672000),(1352,240189082819596848264240037894),(1353,4362584105),(1354,60480387653673),(1355,57430728741688039790813192),(1356,9335119980317432512564),(1357,328789163828871193),(1358,531481387657117734),(1359,4353927053985890951215),(1360,109406776270916),(1361,140200484110384),(1362,138550612820008),(1363,1008892082800304153),(1364,17114701904),(1365,486444291670253609),(1366,1677885447),(1367,1736767),(1368,140194980831277),(1369,945853785531260964),(1370,67078128689202),(1371,35738087710761),(1372,118477608307068424572575750),(1373,35738087579673),(1374,981896882174345348),(1375,6510207008),(1376,801729803912790148),(1377,35738288988192),(1378,1819515279467397166),(1379,1139514621720625180),(1380,855786744947318931),(1381,647216),(1382,58035376132517817715196052),(1383,1837529677976879150),(1384,2147688455),(1385,328785315336847385),(1386,18444864046566870888793636277804122116),(1387,26391030841349),(1388,35737148039193),(1389,53330676531229),(1390,34636696854548),(1391,105564659392553),(1392,53330676416537),(1393,53330676359193),(1394,8117522257819062173820),(1395,138551418593404),(1396,139104060350560),(1397,1765472083938951214),(1398,945853785061040164),(1399,10847144908894574551048),(1400,26391030816776),(1401,60479918055469),(1402,1062975419295498403),(1403,119686534126683053747281926),(1404,7248584771),(1405,125358956970084),(1406,564532698138107373520033136656),(1408,884815),(1409,6510313551),(1410,68727664771149),(1411,4501537023824492797987),(1412,328801260268757017),(1413,11879170156),(1414,66498963701488990584733843),(1415,35737349333009),(1416,35736879570961),(1417,554629177676250378731163729936),(1418,17047232693),(1419,973040820109912611788609961990),(1420,842272647731642501),(1421,193138595802885435365712404486),(1422,119860459274312),(1423,262469585527588075253608267780),(1424,981896881436541108),(1425,12148170884),(1426,59380809375812),(1427,61026049794084),(1428,106115020029976),(1429,124259512262803),(1430,35736879603737),(1431,130307430383661),(1432,70126220951332925597876386),(1433,7121294495048188510236),(1434,1022435876964696212),(1435,4362313745),(1436,70126147119328882098208916),(1437,1193495687527440388),(1438,887309743919513732),(1439,8043699249427864813717),(1440,4362559535),(1441,1013430327178862752),(1442,1787954343518199842),(1443,8744788135111843749940),(1444,68916889258320926755881160),(1445,120960977117331),(1446,11544125607),(1447,454892702778163205),(1448,138550948839547),(1449,7859258841836089974932),(1450,328791912003870725),(1451,990910679572963476),(1452,1040457421292904614),(1453,1139536064815923381),(1454,8117526769666905841817),(1455,2089190),(1456,1148543812349911209),(1457,1139528917520195737),(1458,16980222140),(1459,139103523274924),(1460,139102919499964),(1461,60479917916205),(1462,60479649685552),(1463,11990680904179520684036),(1464,563006585048571945),(1465,139654957080789),(1466,959382182840967301),(1467,35737349365777),(1468,140200685797400),(1469,990910679707459780),(1470,982954919263072627079889969158),(1471,53332622778400),(1472,7084364974254185283648),(1473,1040435979809480854),(1474,8449446546009173213228),(1475,108309143920738),(1476,2150185509078721673959301611405318),(1477,12396707466273219805200),(1478,68726725304412),(1479,11274821639),(1480,463918595744276488),(1481,3556933651),(1482,7969961829221131354137),(1483,1024107),(1484,2535524053240387856300673834663942),(1485,56630217924649),(1486,9999654948),(1487,76774906955189633609343124),(1488,454892702644117542),(1489,486444289657053225),(1490,114903864606728),(1491,123615100264523036400721926),(1492,563009333827960900),(1493,59380406329380),(1494,12961311729172318836749695477174288388),(1495,8707894651364685750405),(1496,14647012061240264695814),(1497,1139514622123278364),(1498,68726725320772),(1499,53330676359185),(1500,68726255288356),(1501,119688268377364150849486914),(1502,968391031631978653),(1503,8389402715),(1504,68726725288027),(1505,100066900779060),(1506,8389492787),(1507,8302007727800892956829),(1508,124801818337348),(1509,65289853517990025115377714),(1510,981896880899375238),(1511,1026922981165604956),(1512,8389484589),(1513,29140413898787),(1514,1459221259950268425),(1515,7247896585),(1516,869290396399935622),(1517,842272647731814548),(1518,15301369892),(1519,119989614136321549866778630),(1520,55529901039652),(1521,106115154280476),(1522,864791745782644800),(1523,116561118855217),(1524,8523251546600273944726),(1526,1022438075987951764),(1527,8560320691625230835845),(1528,14832083052),(1530,139104060088493),(1531,139652541112473),(1532,119688268377361402070417474),(1533,3006759),(1534,118210789040275),(1535,139104060399829),(1536,108307264643142),(1537,7859123712404174839860),(1538,9335047916675745087540),(1539,824257699868868660),(1540,130305349165154),(1541,1040457421293019305),(1542,454917443333562373),(1543,7859128216003466666008),(1544,15905824860),(1545,13422567491),(1546,8449581680390569533588),(1548,9335043413074439938211),(1549,980477830443131674390876635142),(1550,7859042644861767557144),(1551,505136966904773384462115471384),(1552,4645216558143371616924891262107782),(1553,66196547783655892404306060),(1554,7010605019008093888666),(1556,887299847174111366),(1557,531475889428029510),(1558,119988322805682997972582406),(1559,105563317248041),(1560,66498890031626627358892166),(1561,68726255525965),(1562,8265100700813488201824),(1563,93546062451159088094922321490890741448934485527674884),(1564,8080529691580627828893),(1565,66498779238544706290942085),(1566,900819983783895049),(1567,2287662005008273268762),(1568,8449455562006669320340),(1569,8449568153097066619037),(1570,8117526757569056579717),(1571,8449599694786998206597),(1572,7121289991997915218074),(1573,6510092305),(1574,139102516519069),(1575,1139536614571483293),(1576,53330676391961),(1577,139103053717686),(1578,119988322805682997972639750),(1579,29139474292761),(1580,14647012061240600240134),(1581,11073445941),(1582,139104060137645),(1583,1139540462862295213),(1584,1067479020399337635),(1585,959369537115160733),(1586,125908377182299),(1587,11073396756),(1588,139103053717532),(1589,138553297174556),(1590,1008898681950707761),(1591,810740296265924657),(1592,851283137400242204),(1593,8449599696438547783828),(1594,8389582949),(1595,139102516641888),(1596,127007687401635),(1597,68010194767478374821666956),(1598,55531914240041),(1599,125908712857797),(1600,121510330343571),(1601,475425801314538005363451691156),(1602,1139531116543377477),(1603,121510330073116),(1604,1148520721598955670),(1605,990910679573217413),(1606,66800678661077631243796642),(1607,55529901039657),(1608,418878750978547782),(1609,89070643503128),(1610,29140078198789),(1611,105784588312519601408966686),(1612,8707894648615906992292),(1613,139103590588621),(1614,1807965587151371051030),(1615,69219120699712135027204243),(1616,125356473655396),(1617,8389435428),(1618,139103590260893),(1619,1031440871222247452),(1620,64684541958910216705867927),(1621,106179065888221067641339624942728562917380),(1622,8449455562006669271173),(1623,34636696854536),(1624,139103053709469),(1625,4612217497065594961970),(1626,139102449410205),(1627,1144053408404865052),(1628,1139532215987470364),(1629,53331616079897),(1630,140202766508128),(1631,105564391800885),(1632,743134073912107033),(1633,1008898681950707744),(1634,454889953663721510),(1635,14631403698),(1636,4362280977),(1637,8117526774614707314738),(1638,1139530564438958237),(1639,1139538264577581261),(1640,100617461751848),(1641,124258908332215),(1642,559605119375428575655932231843),(1643,102266795630643),(1644,123157450399840),(1645,139103053709340),(1646,123156644495412),(1647,8389435443),(1648,8560320691627646886052),(1649,9335083942722307203229),(1650,69219342083151319486726307),(1651,139654957015228),(1652,959382731590189211),(1653,262472305979671135590703185948),(1654,119688268305301607734149186),(1655,77078356084361038207885446),(1656,1008927826861334624),(1657,9335047913926361940008),(1658,8707894651365021622436),(1659,117112149999794),(1660,17114497211),(1661,76472712533407704160846004),(1662,9335115467919564652724),(1666,9298185939430254411840),(1667,995412627919642781),(1668,120410818715802),(1669,9297974232858667360293),(1670,5111731788484843942166220147228737),(1672,125355869315179)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xad63c789091015 0x2a143c689090fd5 0xbb406642b5856a 0x83c51b89470316) (w 0xd5415a875b0e72 0xd4442b81310782 0x39444d848d018e 0xd64194842900f6)) (q (w 0x143c01b835d06b6 0x341c08884f509e2 0x1ee02184cf021a 0x31e68289350569) (w 0x4c63f681950fb1 0x1f4c6868d110801 0x215c063418b9022 0xd64194807b007a))) (q (q (w 0x44427a835d06b6 0x10c267810d1a0e 0xd5c4e4819880f7 0x58c1f88259037e) (w 0x62c15a83c105f2 0x34140c581311a0a 0x3424c842908ea 0x143c01b810d00f6)) (q (w 0x10c26784f509e2 0x341c1ac83290222 0x21da021c35d06b6 0x1ee43d884d1406) (w 0x106428c8cf7178d 0x198428040c79412 0x224c46981d3027e 0xf1430687a70ef6)))) (q (q (q (w 0x2adc1f586750782 0x19a428982f907e2 0x15bc1ae835b0652 0x18344df413194ce) (w 0x1f640b1c223027f 0x4c61ad813110be 0x282420686030b59 0x342c17c8a9b115a)) (q (w 0x4c447287f10f56 0xd741ad811100f6 0x200203dc3590086 0x16ac20684111412) (w 0x1b8c48286510452 0x1494294832509fa 0x2adc55d8b110992 0x19d42fc860b0d2e))) (q (q (w 0x1fe43308669179e 0x1ff4401880d0fa6 0x1e3c3fd88110e92 0x4440bb807b1012) (w 0x15bc1ae835b06b2 0x66a03dc04314ce 0x29c5298175053e 0x44426984d11582)) (q (w 0xd5a098cd070652 0xa7c00880ad05ce 0x6840dc817503de 0x16c401b80e5033e) (w 0xca4088813109ea 0x31c533835d1a0e 0x126442b83b5049a 0x10c194811100f6))))) (q (q (q (q (w 0x115c01a8c7a80f7 0x82c04381b90f7a 0x265461c810d14a6 0x318c1c5838d14aa) (w 0x299c03d839f07b6 0x341c19481110086 0x102201ac35d06b6 0x32b45298043847e)) (q (w 0xf6c6318a55021a 0xfa03dc329073e 0x33a40c780a300fa 0xfc0f7807c810f) (w 0x277c00740c78332 0xd6c5048087018e 0x32b4268807b06ba 0x94c68381110652))) (q (q (w 0xfa043c657084e 0x147c2298cc713be 0x13dc04384270b76 0x1344560842704a6) (w 0x44432b84cf09a6 0x21e1ae8d070652 0x13d42138c9f0809 0x21e6838111010e)) (q (w 0x1c2c063c3c11509 0x246688a530eb6 0x310c19480870022 0x3352043c359006a) (w 0x1ec19483e106a6 0x21c11f85991886 0x25ea01ac689006a 0x21e01a807b9a0e)))) (q (q (q (w 0x26ea021c2530085 0x15f455f81b1017a 0xb345688a131232 0x3960eb853f15c2) (w 0x1bbc33b8669078d 0x6c455f8ad10d6a 0x1362086c1d70af2 0x40439c41318202)) (q (w 0xbf46624175821e 0x63e4c7867e8317 0x20620cac5ff0285 0x82e073834f18ce) (w 0x3222107c3db1065 0x16f214fca6b05be 0xa5462442b597da 0x245216fc3a317b2))) (q (q (w 0x18942c842e7863e 0x19e429d89da864b 0x152c480434b97a2 0x190431484ba86a7) (w 0x69c45543558c76 0x114e11a878e8803 0x1c4a22bc5c116bd 0x17e433944b38df2)) (q (w 0xbd449f44c98cca 0xe7c3dc4501860e 0x164606e838c8a27 0x21322d5c32d12d5) (w 0x87c13d45b19206 0x215e30b886e8ddf 0x96e314825b0b99 0x3c442683a70f71)))))) (q (q (q (q (q (w 0x234e1a08349063e 0x1b72480c0291759 0x1b7612f84130df6 0x183c15584890b59) (w 0x122650b8cc68557 0x5c202840909dd 0x183e3b18019001e 0x2d2c08a81e302e1)) (q (w 0xe946268b431416 0x23ec33f861f076e 0x13444788c8b08ea 0x183a0f1c5530a32) (w 0x11d62a985190982 0x1f6c43c8a7d10ed 0x78e0f184748983 0x16f223aca8f0ff5))) (q (q (w 0x209a30fc41d18ce 0x122237dc05b0cc2 0x13c427b865b0832 0x78e28c855303c6) (w 0x26a44d88239080d 0x2af2203ca390bca 0xd0220cc41f0832 0x36c099476399ae)) (q (w 0xf743444133829a 0x24fc5cc8b76829b 0x209e5cb85391342 0x21e62ff82270285) (w 0x23fa485c0e70685 0x5a40cf812f0112 0x250629f8a349233 0x1ce238dc5970e35)))) (q (q (q (w 0x8d400b87710586 0x251e29386548587 0x19d424586970b46 0xc7c02d895f0d92) (w 0xe8c3fd496b8cd2 0x21c24e4c1430c1a 0x59439c49cd8aaa 0x8d40d0819b0112)) (q (w 0x1dc444a836c940b 0x21c4037855f0a9a 0xcf413b8a05139a 0x28d611a84db00b6) (w 0x7ac461814d00dd 0x1fec4e4875b146a 0x21ec02d85b102ba 0xb2c12f48c3844e))) (q (q (w 0x1b640308a9b04fa 0x269c2d6869108ba 0x219c13885ff0432 0x89c00e87570eb2) (w 0xb2e5c685a884fb 0x16a4324827d0ce5 0x176a13ec2270bfe 0x176e3ef873902ca)) (q (w 0x8d44e4875b04fa 0x89c438815d0ff6 0xb2c4ab899a84fb 0x157c2a68771071e) (w 0x9f42998193031a 0x21c40ba89c90eb6 0x5743fd8235044e 0x9f62ff82ca8327))))) (q (q (q (q (w 0x5d40c98a050a66 0x8d4461879710e2 0x5742d887fb1392 0x28120c9c22710f6) (w 0x8d426d87578746 0x1dc6303814289b7 0x27342d884db0ff6 0x230e2b7899f10f6)) (q (w 0x13dc291842310dd 0x39c43886970a36 0x18142fa890d0cee 0x136c42686690cea) (w 0x267c461821f0ff6 0x5dc43688670f2e 0x27342b7819310ee 0x3ac5c944db90f6))) (q (q (w 0x8d40ba87569187 0xe044c5837c8eaf 0x19d430286970a52 0x19a418f8b971186) (w 0x1d5c426895792be 0x1d6443688670ff6 0x262e438887b02ee 0x16f24cdc21f0ee1)) (q (w 0x13d432b84d110ae 0xe8c4b18832933f 0x21b44338957109a 0x23d43fd81770eb2) (w 0x15bc3ad899b1316 0x23d626d887b139a 0xd024c5c41d1411 0xd224e4c2170642)))) (q (q (q (w 0x272447a822501e6 0x83c34444db89b6 0x1fea107c84d10fa 0x195247ac87b1336) (w 0x23f426689cd8bda 0x14443cb88c30d36 0x219c27c84cf09e2 0x133602d875910da)) (q (w 0x4e428f89611795 0x17b43834961883a 0x3544718655085a 0x133443989610d76) (w 0x14d44cf841d10d6 0x19d407385330a76 0x257c10a8225042e 0x16c418f8669121a))) (q (q (w 0x1d644368867109a 0x21dc43a805b10f6 0x153442b82c2899b 0x176a161c3a30abe) (w 0xb0c3ab899f084e 0x8d40ba83a30eb6 0x136409388328587 0x5d416182510e72)) (q (w 0x21dc0bb84cd046a 0x23d426d819310e2 0x5d63348922824f 0x2064419808710f9) (w 0x20ca093c871024e 0x474217419386ba 0x83a161c4fd09f6 0x2f7c5d8420f938a))))))) (q (q (q (q (q (q (w 0x19d43028a70885f 0x22aa266c31f0cd2 0x9ec14081a705aa 0x339420444d987d6) (w 0x2bd226dc65709a6 0x15d467545b198c2 0x19d433c86410cce 0x3a2edc607172e)) (q (w 0x2d72383c427136e 0x6723abc41d0ac2 0x30ea42bc3a305be 0x2d7c47548ab8112) (w 0x23d60728ada91d7 0x136a491c40d0b59 0x10a226dc4d109ce 0x2ed24b0c4f51136))) (q (q (w 0xc4066499f8c1a 0x88617e82208063 0x1cd2502ca3109ed 0x8c6554a098d4a) (w 0xfb41f881ad016e 0xd240eb81450296 0x2702518c3430642 0x3cc64a49c1976e)) (q (w 0x28de18f8380946b 0x294e267851109e1 0xb7c14a81890581 0x32040cd42c197b2) (w 0x29ae1cd867e94cf 0x16da55ec18705bd 0x14744d44aff97be 0xa8e15186409353)))) (q (q (q (w 0x24fa540c2451501 0x27745bf85350362 0x257a1f4c2f707d2 0x3661e283c301b2) (w 0x19e429d870515d5 0xd1a575cbc1172e 0xd1e20b802b005a 0x195423882010b29)) (q (w 0x240c29d8535172e 0x16c18f895f0cd2 0x2d7e5c389b69687 0x2bfe34c8aff127d) (w 0x13c432d89650911 0x12f418386408913 0x8b43018a5c96ef 0x1ea44ed4a5d922a))) (q (q (w 0x2e3629c8b971342 0x19040d382d90975 0x13641f844bb8c76 0x2f3e5fd862a978f) (w 0x1e22035c06b11b9 0x13c0268a2d1912 0x1d4c05480a70142 0x144026891091bb)) (q (w 0x1e261e887889223 0x2400889110e61 0xd8c3a349118026 0x2adc1818728945b) (w 0x5540df81eb034a 0x134008834301ce 0x1dac02080130012 0x19a418f804b0ec2))))) (q (q (q (q (w 0x1d3c4a58a2d0a36 0x1e1446e875306ba 0x12e05080a9014e 0x2adc49f80d51399) (w 0x1dac0208bb71382 0x6941a1805b0ec2 0x122c29a8a2d063e 0x6c48186750cee)) (q (w 0x4c00480110096 0xd743a788dd0cd2 0x2c6a025c7850ea6 0x27363b0876b0082) (w 0x1a5c4fb85eb0b8d 0x23ac3b3842d1856 0x25ac3be8c0b1316 0x1d843b580410ade))) (q (q (w 0x29c4a5875300a2 0x122c33080a10152 0x4c46e8a8b0e52 0x2b823b3c0090022) (w 0x3cc3b3801b144a 0x230c481874701ce 0x10418f89cd0686 0x19d455d87610ed6)) (q (w 0x324c00880090cee 0x237433487750026 0xd44ec87288ecf 0x2c8c1ab83c107ca) (w 0x324c4a587670e9e 0x13400883e70096 0x28402780130012 0xddc3a980a9014e)))) (q (q (q (w 0xd6488878511ba 0xd5a025c3590ea5 0x1d4c027804d0f12 0x255a1f2c0350eb6) (w 0x13d420e851f0ade 0x89c10b85330efa 0x240c4e286771796 0x39c07880f31296)) (q (w 0xd843a38c930686 0x1dac020801306be 0x2a405380a10ec2 0x237418f86690ea6) (w 0x1d3c48883e50cb6 0x1e1401a875b0096 0x1ca41e08ada806b 0xdd4591807b06ae))) (q (q (w 0xd43a9804f009a 0x4c00480110e72 0xd74459874e8143 0x9dc46e87530142) (w 0x7441e28302814f 0x1c2c652872915b6 0xd743a78ab7138a 0x10400980090022)) (q (w 0x23743a987610ed6 0x29c3be80a1006a 0x24008873904ee 0xbfc5d640a18026) (w 0x240c3a583c30436 0x1ca46268abb07da 0x75c07880f307e2 0x1d3c649831f0686)))))) (q (q (q (q (q (w 0x2843a38cd106c6 0x1d4c3b0876b0082 0x2439c803511ba 0x4439880130022) (w 0x1df2020c0130012 0x240c3a5822d16c2 0xd0c0788729189a 0xd8c3a78c93063e)) (q (w 0x23743a9874719a2 0x24008872300a2 0x2762028c0350026 0x1ec1ab87290782) (w 0x13464983751646 0x14413b8753009e 0x2400880350e72 0x1854385404d8026))) (q (q (w 0xc7c45989170efa 0x144026835d0e9e 0x1de446e875311f6 0x2400880350082) (w 0x2400887310026 0x25dc39840418026 0x4c0048011006a 0x283439440358082)) (q (w 0xc7c1b08c93006a 0x44020804b0e9e 0x23743a980130012 0x460798b4e8013) (w 0x4e4d3802d0b4d 0x179a01ac4930955 0x170421b40418b82 0x1362e084388097)))) (q (q (q (w 0x1672027c59711d5 0x174447540518b82 0x2862e788ea80f7 0x23aa053c5d511d5) (w 0x177447540a98bb2 0x10de2ef88ea87cb 0x23aa21cc5e311d5 0x9a447544938bc2)) (q (w 0x165e2cd88ea84d3 0x23aa2cdc62d11d5 0x9b447544338866 0x98e13188ea84db) (w 0x23aa133c26711d5 0x26d4475426f84de 0x173e50d88ea8b3b 0x23aa20dc41b11d5))) (q (q (w 0x2e0c47545d19662 0x17664b788ea8bab 0x23aa2eec98d11d5 0x27c447545df96b2) (w 0x178e63c88ea8bc3 0x23aa0f9c1f311d5 0x203c47545e792ce 0x1d1e49788ea8c5b)) (q (w 0x23aa1ebc3d711d5 0x24cc47542038406 0x175e2eb88ea8e97 0x23aa3a7c96911d5) (w 0x2fa447547539816 0x1d8666788ea8eb7 0x13021f1c3e311d5 0x170414f44c18b82))))) (q (q (q (q (w 0x1c6e38d88ea853f 0x842171c5c105c5 0x321c3de42118b82 0x170600480e701e2) (w 0x10242058cd30e75 0x21423b5c0090ecf 0x1cc42e0876b121a 0x183a2e0c7370cde)) (q (w 0x1dd62b7851b09c6 0x1cda08bcb23022d 0x1de618e81111216 0x45c3bc8b230229) (w 0x1de60048bcc822f 0x45e00481171581 0x242e08b231581 0x11dc3b38a828b83))) (q (q (w 0x30da3b3c00908e6 0xd040088667043a 0x5744cc86770cf2 0x45a008c6c91186) (w 0x14cc39887bd0272 0x257c3b341178012 0x17043a14117822e 0x141c3de4117822e)) (q (w 0x141e0048729190e 0x147429989dd0de5 0x39c2e0c4f30f7a 0x10143b58851121a) (w 0x19bc28381d10812 0x45c39f87750036 0x1bce004847708e6 0x1bcc39b810b0b81)))) (q (q (q (w 0x141c0e88409080a 0x1cfc3ba801b0cde 0x2423b8473022e 0x1bce02289a48b83) (w 0x1e02250c4250941 0xd0c55d89010786 0x1cc618f83410436 0x1cc639882ff161d)) (q (w 0xcc30e89ed14d9 0x240878427007a 0x2b600480ac8067 0x291a30ec0091291) (w 0x244cb47678012 0x1dd600489708ed7 0x25ca16ec00905b9 0x24239477d8012))) (q (q (w 0x1e06004888c88e7 0x2562204c0090811 0x2423b47858012 0x102e004840a88ef) (w 0x1f7a202c0090809 0x244f647898012 0x203e00488fe8fbf 0x2b020b7c00902dd)) (q (w 0x2459e488d8012 0x23ae0048bd891bb 0x642188c0090621 0x243de41918012) (w 0x175e00485d68f7b 0x3082065c0090195 0x2451c48ff8012 0x24be0048c309223)))))))) (q (q (q (q (q (q (q (w 0x274a097c009025d 0x2467749338012 0x101e00484069293 0x10624a5c0091851) (w 0x2416f44198012 0x2466004891885bf 0x215a021c0090085 0x2426d48578012)) (q (w 0xb0600482c089b7 0x269a004c0091579 0x8d42b84959845a 0x9822b8c015052e) (w 0x2382130c3370532 0x1f3214cc875197a 0x31da4b3c3030f52 0x18c42624969874a))) (q (q (w 0x25be1b1884292d7 0x1faa4b8c629153d 0xbf4377497386c6 0x1c463888b8a8ddf) (w 0x23823b3c7670719 0x21744bbc8431452 0x162c5af498b921a 0x185430c88db144e)) (q (w 0x39c4708ab11016 0x334a4c5c5f11316 0xa9a108c8950422 0x5ec34886b105a2) (w 0x25243e480f5039e 0x217419083231086 0x22dc48183490682 0x5ee0d38777111e)))) (q (q (q (w 0x1e92153c0ed14e5 0x25be0e582d192de 0x223c45b8bad0ed9 0x2e44468498d8eee) (w 0x1e943ab8b63114e 0x26340e980b50176 0x249c1d3885d0786 0x8ac10d896f0f92)) (q (w 0x236c1f881a702f6 0x5ee52e830111de 0xfb24b7c3c314e9 0x29ca4c6c3c50386) (w 0xfb417b8179187e 0x26340148b3707d6 0x7f410085c8932f 0x1a1c53989a58c46))) (q (q (w 0x3b44cb83c10786 0x243448188e10052 0x16c59b885d063e 0x1bc55387a4932f) (w 0x202c180817b07e2 0xf9c0bb899718ba 0x158433d417b80b6 0xc0462e880a932f)) (q (w 0x70c4c683f110ba 0x262c4cb87c902f6 0x1e94558806e82f7 0x202c18083f1154e) (w 0x16c57485f112d2 0x2b2037c17707ce 0x166c0b682b100d6 0x1a341c6838b00f6))))) (q (q (q (q (w 0xd02158c0a10cba 0x3d459b898d12de 0x236c4868a1f01da 0xc7c3bb888f116e) (w 0x8ac10d82a692df 0x26341a0890d0786 0x202c18f8b3711de 0x1bc42e896f0e9e)) (q (w 0xc0431d406f82f6 0x1d1c40585f10c46 0x2a2153c74f0e36 0x1146228840d1792) (w 0x236c52e8c4d1015 0x8544218269054e 0x1f2442e831f0682 0x1f244c1817b00de))) (q (q (w 0x1be46388df00de 0x14841e18a5107d5 0x5ee2c5805b131a 0x29ca153c3a7124d) (w 0xc8419180b50042 0xd2414082d5034e 0x23bc4f389170dde 0x25a442e4747843e)) (q (w 0x2adc4b3496f863e 0x317c627885d0f92 0x1ddc44788b709c6 0xd0411388db0c2a) (w 0x2a4c1f881a712de 0x1fac63687471016 0x1be46388df00de 0x19723a3c0e7136d)))) (q (q (q (w 0x101a4b3c5970666 0x1bc14c44078a3a 0x25be55389ea80df 0x231a4c5c06f19b9) (w 0x1bc4148997810e 0x262c4f387ea936b 0x210c47089b5154e 0x262c1ae87a49317)) (q (w 0x262e03788291086 0x210a4dac35d1051 0x13c32e49cd86ba 0x27b632b85bc93a7) (w 0x237c40583b718ed 0x1972037c06f1052 0x1bc46348df8b12 0xeb463b406f9316))) (q (q (w 0x27c61508b669317 0xd6442149f7875a 0x1be0378298941b 0xa661f181030bad) (w 0x1f7c157816110ad 0x24f427a42af8f02 0x13ca3c0c41d1672 0x1343c284cf01fa)) (q (w 0x24444d482390496 0x21d2026c41d00ea 0x276c1af847f14f2 0x2f4433a86790cce) (w 0x181c4cd87eb0bfa 0x202c45b888f0eee 0x1d63d2884300de 0x202c037899b12e5)))))) (q (q (q (q (q (w 0x26d403ac0751086 0x9b410945fd9086 0x21a40168a488f0b 0x19242d385a91342) (w 0xd7c42149118cea 0x283443a493d90ea 0x23844cb884292e7 0x26a604388e0932f)) (q (w 0x1f2403a89971051 0xd644b78874932f 0x1d441485fd0f4a 0x210c405899702ee) (w 0x104c25984be80eb 0x6b45cc44b388fa 0xfc41f685390a82 0x223c45b81451456))) (q (q (w 0x336441480f10eee 0x17f60378aa70f92 0x23dc1e186051625 0x223c3bb84cd1576) (w 0x1bc5cb8cc9116e 0x14a40ff8a369017 0x257c40583c31202 0x24342668abb1206)) (q (w 0x22dc44787770cd2 0x2852266c06f1992 0x30d400d842719e2 0x133442e82350262) (w 0x231c09c83e700ea 0x33c461a84f48037 0x17942dd86570b32 0x4c603a8245083a)))) (q (q (q (w 0x6c4148c431085 0x17f446380750262 0x199c5c486e88037 0x2e5c4dc821d0c92) (w 0x336441481951186 0x1bc45b8777114e 0x1172098c01b11b6 0x169c4618011090a)) (q (w 0x19d4117821d0c92 0x3374008c5ff032a 0x223c3bb81310876 0x6c46d806f116e) (w 0x19341a1401b85a2 0x1dd40cd41318cea 0x6c49e40bf817e 0xb460b28a668037))) (q (q (w 0x171c4ed82d71689 0xc962c58325153a 0xc3618a830d0159 0x133642e895511c1) (w 0x27343d28aa71985 0x1ddc3e48b8d1052 0x6c3f588b7111e 0x26a446345fd80de)) (q (w 0x1dd620e80408dd3 0x1b942de85b90d6e 0x28dc32a82910b12 0x181434b85290a4e) (w 0x19d410a82170be2 0xa844818b970cee 0x236c02d817700ea 0x231c334831f1372))))) (q (q (q (q (w 0x1ba44148a930786 0x22dc3f588430bfa 0x25dc42e801b111e 0x13f446845fd80de) (w 0x149406880d514a6 0x1e9435d85330d2e 0x17d45c6867712ae 0xa410b86750c0a)) (q (w 0x1ddc486890301ce 0x1d415088b7111e 0x6c3f5866900b6 0x21d426688c700de) (w 0x20dc1c5401b8bfa 0x23ac1608033052a 0xce15788ab03be 0x25ca037c1131631))) (q (q (w 0x6e00d88290bfa 0x20dc2de85331485 0x5fa03ac659084e 0x147430e44cd844e) (w 0x21e447645fd883a 0x8d4065892e8c3b 0x19660b48c248197 0x1a8c35bc067195d)) (q (w 0x33b41f48b9901e6 0x2b441f889091462 0x14d429d81d7157e 0x18dc2be43e99896) (w 0x75c1f883e90cf2 0x129425485c68dcb 0x1dde66988548dd3 0x23023d2c17d0685)))) (q (q (q (w 0x193c374445788ae 0x2dbc20b46e989f6 0x1fae030844a8f93 0x133c282812d1075) (w 0x64256480b916a 0x15742a580fd0212 0x133c2888b7b09e6 0x13dc08387c09053)) (q (w 0x22f42bb85330a7e 0x129c25185111052 0x1f0408384f49053 0x15dc55f85330f4a) (w 0x131c32984a70946 0x129441488b509f6 0x1f223d2c05b094e 0x132c1a08227042e))) (q (q (w 0x146c40584fb0ca6 0x129c25287a50036 0x1034441845f0ed2 0xc1456544cb80b6) (w 0x16426588b08ed3 0x1fac3cf844b088a 0x22f202cc4a50946 0x14cc2f885ff0cf6)) (q (w 0x12a425185770c72 0x17c458044cb894e 0x22e424985d90f4b 0x1643f184570996) (w 0x132e25284a31802 0x11123e4c2450e35 0x317c42a89030b4a 0x22e42ff88bd0aa6))))))) (q (q (q (q (q (q (w 0xc0440188b10f92 0x128c5808acb0be2 0x1643f18457094a 0x1a022d2c4cb0036) (w 0x200c45e83b10aa6 0x22f22a9c6030bfe 0x1f24401860711f6 0x115c58085531172)) (q (w 0x132c00d80590fc6 0x22c43d285a510da 0x22840f188b080b3 0x32ec3cf41e380b2) (w 0x21b400d83630997 0x78e41d835f03c6 0x6400b800f0959 0x154e2998b02895b))) (q (q (w 0x20ea20dc6130835 0x134401c825512ce 0x264c25689b70c2a 0x13c20d859d083a) (w 0x1644508457067a 0x163c2d4425583c6 0x1f8c113867b0be2 0x152c25645a583c6)) (q (w 0x169645c85a50aba 0x10dc2d2425584aa 0x164450845704aa 0x78c3b487e284ab) (w 0x95612a88b083c7 0x6a28cc5190035 0x146c00d41f183e2 0x156e2ad801a8a37)))) (q (q (q (w 0x6a0f7c1ef0035 0x155400d41eb83d6 0x155e2ab801a8aab 0x6a2acc5590035) (w 0x143400d45518aa2 0x7d60fa801a8a1b 0x6a2a3c5470035 0x79400d45498a92)) (q (w 0x7860f0801a83cb 0x6a0fbc1f70035 0x15fc00d45878b0e 0x16062c0801a8aff) (w 0x6a2c1c5830035 0x15bc28f401b8b0a 0x7e62b781f88a3f 0x29822b7c4e31971))) (q (q (w 0x147402645858cc6 0x11e02388ca809b 0x12b22d2c5ff1221 0x20844a285570a92) (w 0x154c33f468184aa 0x95441083ad0d02 0x1474265851884ab 0x154e20c84f28997)) (q (w 0x1a0612a8cbb10d9 0x200c12a8ad910d9 0x31dc51e83b71102 0x26c04a879f0d02) (w 0x11a4233845f013a 0x14cc2bb84e28d03 0x128c27d84c709e2 0x132c08584a7094a))))) (q (q (q (q (w 0x154a3b4c25510da 0x19843b44553899e 0x42c50b8553116a 0x95443684cb0d02) (w 0x78c41044cb9162 0x78e12a886d0996 0x2a6a12ac7a50cf9 0xc0456544cb860a)) (q (w 0xeb443683b71006 0x228402c882104aa 0x129437441e383c6 0x18c212ac663094e) (w 0x3242bf455385d2 0x151c25646638b02 0x2b433184ad8aa2 0x1a2434281bd05d2))) (q (q (w 0x6f628684cf0a0a 0x2302174c4330a05 0x12b427741bd837a 0x10dc0278992895b) (w 0x17c42ff8afd0a07 0x117c04e809b012a 0x78c45e846908ce 0x2c0402c88a108ae)) (q (w 0x94c08580768d03 0x175c22c84550492 0x146414c841d0b3a 0x22f42ff8b0080ef) (w 0x6a14cc8b903c6 0x1a2c3be81f70182 0xea415f82c505c6 0x181c1768803049e)))) (q (q (q (w 0x128c31c8acb0be2 0x20840f188bd0952 0x1da00dc2990d02 0x10342564077886e) (w 0x228427d8445098e 0x1294251801b00ee 0x19843408821094e 0x23040de8299116a)) (q (w 0x1f8c12a87c88037 0x17c430383051006 0x6c43686391596 0xa6445a84a90946) (w 0x6e0f188bd037a 0x18441d87530fc5 0x228421a82550896 0x6c28d85190f3e))) (q (q (w 0x128c0de88b50532 0x133c494401b894a 0x107422288a0837b 0x95625284a3081a) (w 0x131c26784fb1169 0x14fc3e0811109ea 0x129425185770a66 0x78c45e801b094e)) (q (w 0x2c0c00d425584aa 0x20ec263877688ab 0xb6c45a84fb1206 0x129c25284550a66) (w 0x115c2ce8215009e 0x95441080591142 0x14fc58140598532 0x21c44081e3117a)))))) (q (q (q (q (q (w 0x16c41088c11076 0x27404d809500b2 0x6c234846708be 0xbc431f401b9162) (w 0xd6c3c940598c52 0x26e47b8794812b 0x197204ec35b1065 0x6425741e38a5e)) (q (w 0xa662ae84f484ab 0x26ea16dc1bf0b0d 0x6c43442f18036 0x115e00d879a88ab) (w 0x276a22cc01b0d31 0x6c357445f8036 0x27e00d809e88cf 0x1ad2234c01b0d61))) (q (q (w 0x6c34e44a38036 0x129e00d870c894b 0x11c2254c01b0e09 0x6c34b44718036) (w 0x12be00d893e895b 0x2c7a297c01b1209 0x6c5d645778036 0x1a0600d8bba8baf)) (q (w 0x5fa34bc01b1731 0x6c5c4417f8036 0x1a7600d8bf88d33 0xc2a357c01b1835) (w 0x6c3b6430b8036 0x1ad600d87cc8d63 0xbaa371c01b0dc5 0x6c04842eb8036)))) (q (q (q (w 0xc0e00d83028123 0x1482374c01b1511 0x6c57b45218036 0x1c3600d8ab88e0b) (w 0x23f23b4c01b143d 0x6c538476d8036 0x1df600d88268eef 0x1402200c01b0801)) (q (w 0x6c30045018036 0xd2e00d834a8c03 0x28c2059c01b0165 0x6c4e0479b8036) (w 0x36600d80d88f3f 0x176a3d2c01b178d 0x6c57f45db8036 0x1cc600d87308f83))) (q (q (w 0x2baa3e6c01b1685 0x6c26c47e38036 0x5ee00d817a89b3 0x422d2c01b0b49) (w 0x6c19240118036 0x133600d84cc864b 0x29a00dc01b19d9 0x10343a347eb8c46)) (q (w 0x202e64d8cc69007 0x7e00f84830101 0x104a410c90d1049 0xb643be48278dee) (w 0x69c303863b0bb6 0x42c2d5482987e2 0x210e59d80669077 0x104c42ac6f908bd))))) (q (q (q (q (w 0xba626782e890bb 0x1972434c563002d 0x151c478486d8652 0x15545ae487589a2) (w 0x5a405f4883883a 0x223e2b7867e817f 0x1c82450c0c30159 0x1656238876d0b2a)) (q (w 0x16c22f8a63113e 0x195406a83428e43 0x16c5ef85a30646 0x1ce039828a914f) (w 0x7960f281f70159 0x2162458ccf9119d 0x21b245ac8b111ee 0x21c245bc5a90b12))) (q (q (w 0xd743d08359165a 0x1f1441f835b0fce 0x22d44668cb51173 0x22f61ad883e916b) (w 0x27540df835d01fd 0x216433486770a66 0x22c441f88bd0fce 0x22c61e1877c81ff)) (q (w 0x22f64ea8a93034e 0x20fc1ac80ff10e1 0x3fc5fa88cc81ff 0x12ca07fc8b50be2) (w 0x19045eb80250886 0x88c17e82810b5a 0x10ac1f244b38c06 0x155c3ff48c184b2)))) (q (q (q (w 0x16241f247ff8a92 0xd7457087a0918f 0x2f9c57048cb907e 0xda43d0836510e2) (w 0x176c1f848d181fe 0x222446588708bb7 0x201c46887e705fa 0x15bc4bd48cb81fe)) (q (w 0x2f9c2ed48d182ee 0x5dc443888910e2 0x234446680ff100e 0x2b207fc8cb1172) (w 0x20a41f548b983de 0x122c55787769197 0xc7c44388f712be 0x21643b780ff104a))) (q (q (w 0x1854558880691a3 0x1f1246dc67b0be2 0x221c0bd88e1996a 0x201c46888cd0ede) (w 0x209442c8903045a 0x2cdc470417b81fe 0x240c116880702f6 0x3fc41288d1119a)) (q (w 0x336c46d417b90b2 0x269434348db919a 0xf0c234869111c3 0x16c3b788870782) (w 0xde247dc0ff104a 0xbdc0bc86b51272 0x5e601483eb07da 0x26340bc8b3711f5))))))))) (q (q (q (q (q (q (q (q (w 0x5ec46488db01da 0x240c467802911a2 0xc7c3b788870686 0x5e607f882510b2) (w 0x1a520bdc42d0b8d 0xb240ff87050052 0xfb4481890d1186 0x234618f837b07d6)) (q (w 0xbdc3828bdf1191 0xfb44ec88ef194e 0x221c468866907d6 0x209446189030ede) (w 0x280422c48db81fe 0x236a47dcbdf0e0a 0xd8c41f48db926a 0x1ac246dc8db0f42))) (q (q (w 0x1ea406a8ca70f9a 0x1dbc4438459185a 0x1f3646480ff104a 0x35436f86b30ca9) (w 0x1aec5778669172e 0x1f3459b80b5194e 0x20841f8876f110e 0xf1418f8917156e)) (q (w 0x85c112830507d6 0x16c45988c91206 0x3fc41288db0fce 0x1acc0e985d68d67) (w 0x240c1e28225042e 0xc141f88ab707d6 0x5e446788db0fce 0x2164412876f110e)))) (q (q (q (w 0xcd439140ff81fe 0xac1a441798666 0xd6c42546b3805a 0x17b42f5817a8dbf) (w 0x17b6332867502f7 0x11723e6c5e512b9 0x19e407684850d32 0x199433383430b4e)) (q (w 0x208633a864d0c92 0x17fc0ca821d045e 0x236e52a872290b3 0x233a47ec9ff119d) (w 0x1c8c15b86190066 0x23ac0b281690796 0xe5c5cf82df0582 0xce47e82af046a))) (q (q (w 0xa5424880cd0159 0xe424e802f058a 0x6740b281610e46 0x1d9a017c235011a) (w 0x215c0428089101e 0x2401782b702d2 0xe5c47e82af0066 0xbe2c58c7c8013)) (q (w 0x6a019c32f09ad 0x17e41a08be116fa 0xeb4426401b8286 0x13c2dc42af8742) (w 0xb7e06f85908583 0x21321e5c1130e0d 0xe54289449d9666 0x49c3dc4395893a))))) (q (q (q (q (w 0x1e2c2298c1c824f 0x138c48f44538f2a 0x146c2c0449d8a36 0x272c062815e89af) (w 0x3c30b84a113ca 0x109c044803f1846 0xbbc22c40c58746 0xf6c61c415f85fe)) (q (w 0x1a540af86ae85df 0x57e48189af0436 0x111217fc4d30811 0xad2240c4870902) (w 0x1f32250c24b084e 0x17943c045138472 0x1e0628689248b23 0x17e400d88a70d01))) (q (q (w 0x6e33b853b0cea 0xbc23a3c7470691 0x1c3db485795ba 0x128625087bc91d7) (w 0xdfa480c921119d 0xb241bcc3790c9a 0xdfe254871e8593 0x248a482c4970d05)) (q (w 0x13c4364911842a 0x24a621a83e4924b 0x160a49ccac70f9d 0x78c298493d8a92) (w 0x21d459f8b38927f 0x255e2f2851919c2 0x204a4b7c54b1359 0x47c38f4973926a)))) (q (q (q (w 0x30ac27f85850952 0x43c239411f885a 0xd743fa471f8202 0x72c4ea87d292ef) (w 0x1fd4043881292f7 0x25ec3d84993900e 0x1fec4bb878f1326 0x1f323fac7f506b6)) (q (w 0xd3433f49778b32 0x16641a6896092f7 0x16bc27a400d801a 0x2ba4006819100a2) (w 0xca432e84e318ee 0x1ff43a48010801b 0x74c17b846880a3 0xde4336815b0d8e))) (q (q (w 0x7fc46883ed07d6 0x3ac55d89030d1e 0x1d241a180f101e6 0x25cc3fc831f0ffa) (w 0xb220c8c7f50ff6 0xfac0e985d70d26 0x2764468866d07da 0xc7c1a180eb01e6)) (q (w 0x8744b981d39576 0x1ff43a481911206 0x6463fa87f90ff6 0x1e3a164c3c30a41) (w 0xd8c3e946c786c6 0x1f4c0c886c692c3 0xc8c359897c8323 0xd045f08bab0642)))))) (q (q (q (q (q (w 0x10d44b587528d8f 0x334c3e68261099e 0x18c2130c5990472 0x13fc262811904ca) (w 0x200421a8753085a 0x131c26787cd1012 0xcc43fa805b0cae 0x1f4c0c888071026)) (q (w 0x11c1908bd284cb 0x172416380479186 0x131402d86230c62 0x1e3c3fe870b003a) (w 0x18b4669858904c2 0x6444098961100e 0xefa163c7f50fa6 0x59463f88050532))) (q (q (w 0xe2c1c98ac902de 0xb1c14cc7c30016 0xcc43fa833d04ca 0x201c409826107b6) (w 0xa62132c7d30322 0x994125811709a6 0xcf440983db04c2 0x64419887d30fea)) (q (w 0x92e4b088070f1e 0x4d40dc80ab140d 0x19742cc892e8157 0x9720dcc4cf0a1a) (w 0x9962e385cb05ae 0xa6616c82cf07d5 0x25843c780510fe9 0x14621d824b101a)))) (q (q (q (w 0x72c0eb8bb3111d 0x14ba163c2f707e2 0xc8411786f3016e 0x5140a58add07e2) (w 0x191c4ec83430692 0x1ff43d880f10396 0xfb435086b685af 0x8bc10e81c50d22)) (q (w 0x230c5d58cc911f6 0x2ef409a8c88877f 0xbbc44a8805169a 0x265440983db14aa) (w 0x204416382d7074e 0xcc43fa87fb00a2 0x2584403878f0322 0x2dea028c24b101a))) (q (q (w 0x260c16b42ef8a1a 0x1fec4038191058e 0x1e3c3fa824b101a 0x2994134419192c2) (w 0x1a642d342c784b2 0x17fc3248667043a 0x1b2446189b9032a 0x14440081911022)) (q (w 0x25843c7824b101a 0xbc2028c7f50e92 0x69c05a819185aa 0x283c5d089d51526) (w 0x1fd43a488b315be 0x192125c0510ff6 0x1bf450e86a51186 0x121c22184150dea))))) (q (q (q (q (w 0x9ec31d863f042e 0xb5e35982d505b2 0x10fc519848117a9 0x1b3c0a081db00ca) (w 0x1be435187a914c6 0x1acc16b845908ce 0x275405a8a93034e 0x10b42d0880885af)) (q (w 0x17ac222862b0856 0x201c48e8a330972 0x1cd43c780650802 0x30b40a080ed0d46) (w 0x243422c84a5044a 0x2a4c0d38ab71206 0x2b7c16b89d5016a 0x1fec3fa80510496))) (q (q (w 0x294a16bc7490ffa 0x238c40388090aaa 0x298c61687b101ce 0x16c3fe87490f52) (w 0x131c27f88088803 0x13c1988cd31366 0x1a443608121100e 0x100436881db0c8e)) (q (w 0x203448e84410b9a 0x2b5c3fc87fd0496 0x9ec10b82d90c7e 0x1d2416b82f105aa) (w 0x2a4c4ea80b5034e 0x1443fd805b15be 0x16f2200c78f0fea 0x39c28e841d166a)))) (q (q (q (w 0x1a441918343100e 0x100440080650d42 0x92c40687fd0f1e 0x9ec10b821515ae) (w 0xb6431d85f105aa 0x69c3a482d705e2 0x2b7c54989d5016a 0x10063fa87fb00a2)) (q (w 0x2b8c03086910e21 0x2b5c10b84011186 0xbc416a82d904f6 0x2b7c3fe874905ae) (w 0x275405a8a93034e 0xb5e02887f50ff6 0x202421a8b9107c9 0x18fc52989790c46))) (q (q (w 0x76405d85550a36 0x171448e43e58876 0xf9405986b11386 0x201c07380ed0f62) (w 0x69c3a483230686 0xb5412c8af113aa 0x2a4c56f82d704fe 0x1e3c3fd87f500a2)) (q (w 0x16fc20684468167 0x10431f85f10b8a 0x97c0ec80bb06aa 0x1a5436c84690d6a) (w 0x1d2421d80b30d22 0x92c40682770ffa 0xb5457889d5034e 0x89410a8a9304fe))))))) (q (q (q (q (q (q (w 0x1fec56f82d70502 0x201a020c7f500a2 0x7640e787b11106 0x304464c40b393aa) (w 0x31cc27988110a66 0x201c20e87570a3a 0x1ea453187b101ce 0x10440080b308b2)) (q (w 0x20343fe87490f1e 0xb544ea81a70496 0xa0410a8a9304fe 0x1443fd8adf05ae) (w 0x2c442eb40418fea 0xb5411280410167 0xb5c13f828115e2 0x1d244ea8a93034e))) (q (q (w 0x1fec0288adf0ffa 0x14cc15a40418fea 0x24344af821501ce 0x248402040519206) (w 0x1ea45cb845e8083 0x17c4028424b8a72 0x92a15ac6690cea 0x230c546424b9342)) (q (w 0xf96199893a85af 0x204a200cc551205 0x199c22f40418082 0x18aa223c665082b) (w 0x12062d38b250b16 0x16cc2d787eb0c71 0x18842de44878be2 0x166431944c5809e)))) (q (q (q (w 0x18e4167830a898f 0x162c5c38cca8617 0x16be08584f68b43 0x104c01580250295) (w 0x145628a827e8b8b 0x21d22e3c6231615 0x143427845cb8a32 0x17fc5da45cd899e)) (q (w 0x1a664f68cca8c67 0x1412020c0410fed 0x16b2350c4cf0a1a 0x6420446a5845a) (w 0x1c1c4db84f510d2 0x24b428544098ac2 0x246c19687bc8a17 0x23c63f85b502ce))) (q (q (w 0x158c08883cb0812 0x1d2a047c9270ac2 0x238c216871b090e 0x854014821b0d76) (w 0x1d6425c83430682 0x245c3ed805b10ce 0xf2c48a88768797 0x4e45b18873086a)) (q (w 0xf2e18f843b02ee 0x2aa4222842d0e35 0x147c27b840d10fa 0x39c25c843b10e6) (w 0x182415183788813 0x14942a281b10356 0x1644ee857b0bae 0x1134218805d0282))))) (q (q (q (q (w 0x133c665840d088a 0x1bfc38c840909f2 0x85410d86910d2a 0xd0c1a080f301d6) (w 0xb9c3ed88770972 0x19bc1e58797138a 0x219c3ac856102ee 0x20641d3884d063e)) (q (w 0x261a02cc3b30772 0x15dc27f405d8a1a 0x111422484b5027a 0x26dc23d886e827b) (w 0x1a4a0d5c40d068e 0x19ac51b837b0352 0xa3e18f846f051e 0x4f421687531065))) (q (q (w 0x21cc21a81ab051e 0x39c5d386fd00ba 0x86c11583431186 0xb9c3ed88770682) (w 0x1d6421d8177138a 0xe9c426831f10ce 0xecc1dc881900b6 0x176020893700b2)) (q (w 0x285c1738c7f10ed 0x146c2b0810709ee 0x206402c805d0f2e 0xe9c1dc83b3109a) (w 0x20fa02cc041126e 0x32c44ba405d9202 0x17c451941ab90e2 0x16602c81aa851f)))) (q (q (q (w 0xfe2151c4b70db9 0x29f43ea43798b8e 0xf2e49b81aa86f7 0x1642204c23912ed) (w 0xb9c4698877042a 0xc7c48b87db0f2e 0x158e073890c85cf 0xb9c5ae840d0d49)) (q (w 0x21341dc88190ac2 0x19ec2f883a70766 0x20641d3884d0ac6 0xb9e1d985610772) (w 0x107430989b710dd 0x158c33d82e710ee 0x21341dc88190ac2 0x2062173c3a70766))) (q (q (w 0xb9c43545b594ba 0x1640d583cb0766 0x10c67a41ab8082 0xb9e32b84d309a2) (w 0x22e21e5c80f0cb9 0x8ac1a045c783c2 0xd2c33a87ef0c9a 0x156e2ad8c4e8697)) (q (w 0x1e343d78b630fcd 0x992304c7f10fd2 0x76423442658db6 0x14942bd46938392) (w 0x2f0c3c946a58afa 0x1ade54588468d67 0x1ca367cc690cfd 0x2f8c3da46dd8872)))))) (q (q (q (q (q (w 0xec61d880408de7 0xe2a37fc8e90cfd 0x3174020470787ba 0x129a385c5f10c06) (w 0x1c4604086ad8d5a 0x18ea3a4cc030f65 0xe5c02047578902 0x1e3e2ff8a32872f)) (q (w 0x2c12227c44f0afd 0xbe441447b18a76 0x146441247c3950a 0x159e2b389888f9b) (w 0x1023e9cc3d0fad 0x2ad406c4245848a 0x102a3f4c05b0cd2 0x126c3bc47eb8b2e))) (q (q (w 0x31cc32d84d309a2 0x8f40204779982a 0xcee06f833a847b 0x22ac39381011619) (w 0x1c9a3fac2350aaa 0x20523fbc10f0202 0xb3c31c47f986c6 0x17fc25c8a33059f)) (q (w 0xb3e16786408ff7 0x1ff643e8c510f59 0x18be1808c510c5d 0x7c241852b0d59) (w 0x6042bc857d0162 0x7e0e6814b030a 0xbfc21a85dd12ed 0x102058c4cf09a6)))) (q (q (q (w 0x14644784181929a 0x120e51f8ae4830b 0x14ae54980950f19 0xd6c3c683590e55) (w 0x15e602d87910f5a 0x17761298437138d 0x16f4127c24f0081 0x13a2356c5f10c0e)) (q (w 0x19fc395c5490aae 0x1a2a402c3b71003 0x6fc1e085830c7a 0x18f618089eb11de) (w 0x1da4164c98d0591 0x1e9c3c58795166e 0x10430a83bb074a 0x19ec33f85f10c7a))) (q (q (w 0x1eb439e87990e56 0x2de43d6463d8f2e 0x201431ec7910c7a 0xeb447787968d17) (w 0x1a2c020863d1002 0x18f63d686890782 0xddc1ad866f0905 0x120e3c587ad010e)) (q (w 0x231a345ca2f183d 0x1e740178aab0866 0x28cc3d381350c46 0x26444a48c890c76) (w 0x1a2c0208a3f169a 0x1e5444a899514aa 0xee429583c10906 0xc143d6863d0f16))))) (q (q (q (q (w 0xc144f1835b0f1a 0x10ce31e835b0f1a 0xfb417983c50605 0x1cf43cc878d07e2) (w 0x1d3a241c63d03a2 0x14843d3868f11c2 0x1eb439e87990612 0x240c0af804104ee)) (q (w 0xb341e280f501da 0xfc41f683430782 0x1cf43cc81d10906 0x1e4418f863d0af2) (w 0xa3c3ce44838866 0x1e3406785910942 0x2714180815f0f4e 0x85439e8799045a))) (q (q (w 0xc7c1a189030052 0x169c32486e282bf 0x1aec20680d501a6 0x1e9c274821d136e) (w 0x13541dd8ce30be2 0x312c0af8041145e 0xd0c4d789030052 0xc7c31e873d0f32)) (q (w 0x57e3c58c1d0ac2 0x1e740318b910ea5 0x25dc351842b0ae6 0xfc435784ff09fa) (w 0x271418087a30f1a 0x313c1f28041099e 0x34406a8215135e 0x57c0fd80290d76)))) (q (q (q (w 0xc7c1a187990e7a 0x1e2c2b089031896 0x10cc3c885790906 0x16844b3428f8c7a) (w 0x135466685f109a2 0xa3c3d38a5d0082 0x1e2c2b0815f0666 0x1e4418f85790906)) (q (w 0xbdc22c428f8866 0x120e62589af0d5e 0x1ca147c28f0f41 0xd4c3224073842a) (w 0x1e841f883010082 0xa3c3ca863d03a2 0x13544a4878a89ab 0x135614787950f5a))) (q (q (w 0x78c3c682110561 0x2864268868d02de 0x317c510878b09d2 0x26743d083530d16) (w 0x297402083a5071a 0xf6c19884d50f4e 0x10cc3c8828f0f2a 0x1eb418c863d0f5a)) (q (w 0xa3e3018a7a8423 0x102158c2fd16d5 0xedc020431992a2 0x104405b806286a7) (w 0x1a8c21884450896 0x18e431f86010e02 0x112e10887928867 0x310226ac2fd0081)))))))) (q (q (q (q (q (q (q (w 0x3054025452b865a 0x144426789310af3 0x185426a863a8b23 0x325c2bd44d58be2) (w 0x16c62d880408b43 0x17f632b8b750bf9 0x2e2065c5550195 0x1c5428a40b9860e)) (q (w 0x18fc3028441097e 0x16f205cc0b90c76 0x152454744418ef2 0xede1db8bf50cfe) (w 0x10225fc4270809 0xd8c3ed40cb8196 0x1014279468b9066 0xaf615e80408d1b))) (q (q (w 0x3da026c5e50099 0x322c20240f78d7e 0x1afe2678b7b123e 0x1afa14ac2950081) (w 0x22c52b46bf8a22 0x1fbc223408b821e 0x115c41046118c22 0x1c564a7804088af)) (q (w 0x1021d4c3a90081 0xe8c02043b5876a 0xebe1d780408747 0x10218bc3170081) (w 0xc5402042418482 0xace1598040862b 0x102128c2510081 0x8ec020424d849a)))) (q (q (q (w 0x90e12180408477 0x1021cec39d0081 0x185402043a5874a 0xef615083bc8c2b) (w 0x102162c2c50081 0x186402042bf857e 0x185e30b80408c33 0xa72046c08d0081)) (q (w 0xa8414d429d8542 0x95e15082568537 0x102189c3130081 0xa5c02043bb8776) (w 0x2260448040852f 0x188215dc2bb0081 0xc3c02046218542 0xa4e1498040861f))) (q (q (w 0x102041c0830081 0x1dac0204085810a 0x1dae4b680408e57 0x1023cec9630081) (w 0x1f7c02047a39422 0xae615c80408fbf 0x102400c2a115bd 0xab402047098e12)) (q (w 0x20164ce8040855b 0x102403cb9f0081 0x278402044998932 0xf261e480409013) (w 0x10211ac2350081 0x3294020480d989a 0x204e67080409023 0x102410c8970081))))) (q (q (q (q (w 0x1d3c02046c58d8a 0x20a662f80408e9f 0x102139c2730081 0x23fc02046458c8a) (w 0xb861708040908f 0x102434cc430081 0x24cc020412f825e 0x2186430804090eb)) (q (w 0x102441ca6d0081 0xa8468248979906 0x16ae2d580409173 0x102152c2a10549) (w 0x246402048c79832 0x2386540804091a7 0x102455c8ab0081 0x136c02045e18bc2))) (q (q (w 0x1ae035804089b7 0x1022f3c5e70081 0xa8412a47c98f92 0xc36186804084ab) (w 0x10232cc6590081 0x1bc02045718ae2 0x23fe4b4804080df 0x10241dc83b0081)) (q (w 0x2c3402040c5818a 0x1c603880409203 0x10245ac8b50081 0x28840204915975e) (w 0x2600480409233 0x23a48dcbdb0081 0x255c020408f8542 0x156e2ad8040924f)))) (q (q (q (w 0x162262c2a10989 0xa840d540598542 0x24b65a380408357 0x102055c2a10155) (w 0xedc02042a18fea 0x125c24d84ee8083 0x8ee11d894a876f 0xbfa05fc0bf1201)) (q (w 0x45c39f4497849a 0x15342af8afa8feb 0x3c3fa492f8f96 0x125c1a84933802e) (w 0x15c417f44978b56 0x3a49bc39d00de 0x139446349498a96 0xd4c67348c789a2))) (q (q (w 0x20dc24b84f4929b 0x25461ae884a929f 0x255e12786150b79 0x25861ce83a91099) (w 0x24ca0d5c1ab1019 0x17bc51b49338032 0x17be18f805b0caa 0x111a420c3631081)) (q (w 0x10bc34ec69d1866 0xe8c61c8932885f 0x10be461842e92c7 0x2f443f786110d01) (w 0x3a40a2434b8696 0x40c40440e9823a 0x10345d2411d865e 0x1fbe28682ef0b0e)))))) (q (q (q (q (q (w 0x40441789f90e45 0x25a6073810f0222 0x1a3a2d8c23d0b61 0x1ed24b5c2010122) (w 0xbcc1e6496d86c6 0xb342b38468879b 0x25ce3a083f107da 0x2b24bacab708d1)) (q (w 0x5b40b7830d00d6 0x5b604f8ac480d7 0x40c0898117181d 0x2edc25741138216) (w 0x104c2404977977e 0x18ac3e584650bd6 0x1543df8b8b00ee 0x1ccc3878aef00c2))) (q (q (w 0x27c23386f70db6 0x2b84588870d0e0a 0x1ed41e2835d0f16 0x1d044ea83eb156e) (w 0x1f1202ac3050f8a 0x1543db44658ebe 0xe7423244818f72 0xa5c3c244658902)) (q (w 0x40c08983730fd6 0x1bc195834f0216 0x9f41388a22869f 0x17fc32082191772) (w 0x11941e487cb04e3 0x8543948281019e 0x1bc1a787a30b56 0x9dc1828481073a)))) (q (q (q (w 0xd3e3dc87c50e82 0x1ebc232c35b0f69 0x12021a7c34f0903 0x23a44bd405580aa) (w 0x1d0446545eb8f9e 0x108237bc3010f76 0xcb42f58351040a 0x1f3c1d080150b2e)) (q (w 0xd3c02a87b70dee 0xa8c2d642058f72 0x12cc4838b270432 0x1f2c5798603051e) (w 0x85413d801d04a6 0xbfc4e9428f8602 0x1f143d7828f04ae 0xbfc57687ca84af))) (q (q (w 0x85412b82470492 0x814195811306a2 0x1edc37b87cf0742 0x1f143dc834f00aa) (w 0xd8c534813480ab 0x178a09ac7b51912 0x543e28135099e 0x175a00ac7d104c6)) (q (w 0x2aec66481d30786 0x1d043da83630f16 0x243401481fb0f76 0x1ecc00a87b71206) (w 0xb9200ac7b900aa 0xccc2e7813589a2 0x1f2c4e287090f6a 0x178a0e9c7c51166))))) (q (q (q (q (w 0x1f3a102c7c50d8a 0x8f43e582051946 0x1543d981d30f6e 0x81610a80150f5e) (w 0x8419181410d75 0xf6448b89e704af 0x1d0410a8281040a 0x7ec02a87b30f76)) (q (w 0x1ee400a87af060a 0x279c12b8280840b 0x95e10f83d9122e 0xa5c109826d0f69) (w 0xcdc182820504ae 0x543d781d30f6e 0x1eec3a081fb0b2e 0x563dc80550f66))) (q (q (w 0x2a4c4ea8a330975 0x1ca448a85f1060a 0x1eec3a086bb019e 0x207411282170f8a) (w 0x17c57741d384ee 0x1a440ed86d90126 0xc8c3688681034e 0xd0c53183f10c9a)) (q (w 0x1d043e78a93172e 0x1ee402a87b30f76 0x74c48687b704e6 0x13c1128217002a) (w 0x1f14182859d0f7e 0x1543d98277103a 0xdd202fc7b9042a 0x9dc02f81d38272)))) (q (q (q (w 0xf2c3db405f80aa 0x1f3c17282ff11ee 0x1d3c4d888130be2 0x1f1402784930f92) (w 0x25cc21941db802a 0x312c34987e30972 0x12a442e88c30ff6 0x199c242876d095a)) (q (w 0x1b2431986790c96 0x1eec3a085ff1372 0xe943af420580b6 0xa8e3e2828f8f9e) (w 0x2aec1a7cb4111f5 0x1edc1b1815f1186 0x1d0410287cf0546 0x1ebc02d87c50f76))) (q (q (w 0x76c3e5822f043a 0x543dc80550f66 0x1ed402f87af042a 0x57e1d286fe80bf) (w 0x76e46183630f15 0x17c432e891505fd 0xd0418e864d0cea 0x1f1402782730f9e)) (q (w 0x17c48187b7002a 0x652102c0550f66 0x1f2c02a87b300be 0x240c3db82a3040a) (w 0x17e02a87b300be 0x1f144e984d11015 0x1dc43e78341063a 0x29743e542058f66))))))) (q (q (q (q (w 0x1162102c7b3040a 0x18ec0d380bb05b2 0xc0447783f10c82 0x26c439480cf0d2a) (w 0x1c6c249804f0be2 0x86c11687af0f96 0x81410a821f0456 0x1543d9801500be)) (q (w 0x1ee43e287bb0e82 0x148c537893c802b 0xb9431486250962 0x17c4309863b0c82) (w 0x95a02ac7bb0e82 0x1efc02687af1392 0x1ebc4e282f0809b 0x543a0862912da))) (q (q (w 0x23bc18083f1034e 0x17e3dc8c4b0c5e 0x1eec3a084b90099 0x18bc18080150f8a) (w 0x17c31f404d8f72 0x2ba43dc8301009a 0x6fc0d387cf00aa 0xc0447783f11196)) (q (w 0x1f1400a87bb0e82 0x343da404d8f72 0x326c17284d10b96 0x1343d980150f8a) (w 0x12b423f8c90801b 0xc0446540559856 0x3437b87ce80bf 0xe643c5400d8f72)))) (q (q (w 0x341ad87af06ba 0x1ed402687b30f72 0x1f3c6438644801b 0x2ff43e3404d8f8a) (w 0x33c34781fd13de 0xf9432e87290b12 0x1efc2cf87bb0e82 0x1f1421388dd0096)) (w 0x9dc3e28423026a 0x26b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,837725059920863261),(4,1144020420774830124),(6,1031429878253461532),(7,14631403653),(8,37782658429555511650361350),(9,486445391383642117),(10,105563586084892),(11,14631403667),(12,14631403683),(13,309521885785522507104397991942),(15,262472608174124444365267083284),(23,56631627194409),(24,62870636617056572025176197),(25,124259243827347),(26,114912388055181),(27,125357748953229),(32,9334917291937733541932),(33,1031440325292630162),(35,19949231585700770304172036),(37,13423403111),(38,8449451044659521749020),(39,15369789542),(40,71335072925423361440833589),(42,2393586805536876767646168889442332),(44,1139497022286987309),(45,974901),(46,1736897),(47,562986241667473414),(49,9740061028098951421956),(50,9740205143287027277828),(51,9740205152083120300036),(53,4706061302308096830037340319866924),(55,959369537114906668),(56,64382716246791293414449196),(57,70125113921492577663721509),(58,567040919897271695007047196794),(59,8449568162992670687328),(60,900803498022609028),(61,131406874599526),(62,900812294652559497),(63,3984699404446899347473),(65,79724056453164),(66,86321394720812),(67,1148535015250239645),(68,86321126219820),(69,7859236316688711655557),(70,112710479093804),(71,76473007658781141145722925),(72,30529029805961730265759748),(74,99517144956952),(77,837753101964115992),(78,105565264355392),(79,1823983139865886726),(80,131407277744230),(83,1071984269831225446),(84,1044959371652808806),(85,4340906128920235752770040612667437),(86,11678236816),(88,567040921078020953258503209062),(89,10967449453085341633995995119328739332),(92,2535573576281940911258775819845641),(95,544750443698973219149466198060),(98,38053472008014293234169472767124086828),(99,105007722897449),(101,7969952809378030288940),(107,144130033160716307),(108,2535563673063673692252786527436806),(114,4612122903329598840857),(116,391830761713639443),(123,15089562766279528562692),(127,14228602945),(134,309514329666964401658307747856),(137,117110136389781),(139,89070240825369),(142,8449568155845845475372),(143,160630891546953006664429045676600384307225),(144,1252017190694215698),(145,1252047977422446610),(146,959369535638675603),(147,1135012663508934684),(151,544750443698973219149868859436),(152,68726724927508),(153,100066363891861),(154,311731882795562084485902985046261642788868),(155,963870386419859607),(158,160630891222377500812170536141057136050180),(159,68726255099940),(161,68726724927524),(166,17114292399),(168,163424105334474099626738761732),(174,68726255165485),(175,1139513520531275804),(177,68726255099945),(181,1026913082406707240),(182,33551602663442038795665414),(183,986391133604241540),(186,15905824827),(188,139650259116164),(189,4353922552585622577225),(191,37782658402526765919739910),(192,1139536614571606060),(194,8449599694789079015520),(197,55528357437478),(199,1139527816599535680),(200,2324550983508281131014),(201,105565264224320),(202,68726255165476),(210,549474892626935839),(213,139102516387904),(219,88521357598816),(220,69219120708720982274318432),(222,68916889258322026468835528),(233,105565197238297),(237,6752269525080185470995),(240,88521357631584),(241,124259512238235),(242,106114550341728),(245,88521223381088),(247,88521223315552),(248,106113677893728),(249,1044943977483362406),(250,106113677860960),(251,106113677795424),(252,7084274890716094791777),(257,70126036357782601903415398),(260,3726571092053426774041),(261,105564190449728),(262,124258908168355),(263,864726316384362537),(264,139100503080984),(268,59380406231075),(272,24741763293189),(282,102815277228076),(285,887308643468460076),(286,125905155678252),(288,99517145063468),(289,92919806599212),(290,125905424130092),(293,4611983285142604193798),(294,99516876365868),(295,125906229436460),(296,125905155432492),(298,8043699249428670226477),(301,531481385576554537),(302,1324083581899038754),(303,1324114368627269666),(304,77077470568587906111578275),(305,92919941062758),(306,119990241492277983430639650),(307,96218610196582),(308,100616656707686),(310,100616522457190),(311,100617059360870),(312,309515536969362436564698865670),(313,139103590375468),(314,131398888071241),(318,68726255484964),(327,7859155234300816097308),(329,96218744381484),(330,102816082649132),(331,102815814148140),(332,7449616431),(333,95668988559405),(334,102266259726381),(335,77075920906967278381351015),(336,37887419972582981590807752223134318636),(338,77078318979193804777955353),(339,1139540462392533149),(341,454905896783683620),(342,34564086254850300066258477625709207596),(343,1139514621720789050),(344,60479917891625),(345,103915325792300),(346,8449568160240133169205),(347,17047437516),(348,71636086706040582014279724),(349,130303202009132),(350,6936768498718703976492),(351,8707709976289287110700),(352,1062977070777532518),(353,160630226750391141527820944769468277506052),(354,8707709976288884260908),(355,6752269531131862171749),(356,2048686797701373507247487576047622),(357,563009333827960868),(359,7248412719),(360,64382236712511820130320531),(363,17613609714419524760906453405908647940),(365,990910679236739105),(366,131403519107230),(367,855787295843983507),(368,71333560125761289786007596),(369,16040419431),(370,119860458913820),(371,1062975420436734133),(372,118211795820646),(373,15089873537195483340806),(375,990910129817288800),(376,2324550987356571828230),(381,855786745685557292),(383,117112149655684),(385,1338799982066081742430052236369926),(389,2190698326945287159563953180377094),(390,97318121750572),(391,106114751782956),(392,106114751733918),(393,106114751733804),(394,97318121644076),(395,106114751537196),(396,139103590424620),(397,328789163828887577),(402,2393579379407687599877118268604450),(413,6863008549520194945173),(419,11953940561512599298098),(421,2535541388027346317029143402823684),(423,16782842246768442624118817665614757894),(425,139100905971756),(426,2190755281858463900940390925271046),(439,105565331554329),(444,8818412966427470594156),(445,54407860475112470654386221),(447,32040076422541273087885342),(458,851279839670779932),(459,106115557187628),(460,436884901003075609),(462,103916399665196),(465,103916399468588),(466,139100906020908),(468,106115557138476),(471,106115556941868),(472,139101174472748),(474,103915996815404),(475,1067471873238515917),(477,139100905775148),(478,9298023808194401501229),(479,17946626644749648434348060606965424134),(484,1031427131152957484),(486,463906498901516296),(491,842273747377504358),(492,29140078370836),(497,69218862391245859177250918),(500,2535563673064669820937465579765785),(509,89070240825411),(512,119988322832711193075064838),(514,108312768168068),(515,69219342060636069860417682),(516,1031441426146468003),(517,124805442584708),(521,1459208065542299652),(522,14610384323958465462338),(523,1459221259950268420),(524,119861063262405),(525,1139536613565079654),(532,1026932878649892996),(535,37782658542145502334623750),(536,179227241136199),(538,14362935495),(539,128108474212454),(540,128106594902118),(542,35666890761363059643064389),(544,567044850271465209529399279764),(547,1783494180170465346),(549,16979787800),(551,8117540280465989607520),(552,315818594593188220430613350886127610675301),(553,64380908375745644525223960),(554,1783494179163750429),(555,93545788363835249141962977085623016771090316376719364),(556,1783450743219552262),(557,990912328840470685),(558,22972247214591635689095172),(559,1783483732595408962),(562,99517144989724),(563,1751925545827958790),(564,1765436344710070278),(568,1824016129241743426),(569,112710814679172),(570,9335119974268372779052),(571,120407396073604),(572,36225600897834802695527964326586613764),(576,99516271624220),(577,1783478783115223046),(579,8744788124117867741264),(580,9335043411976606228628),(585,128108473950310),(586,68916741670855888258367620),(587,64383085267254356678443052),(588,959366237372260396),(590,1139527813981954144),(592,584376917663399179345076584594),(593,1805968741356404742),(594,1841997538375368710),(595,1837526928123854914),(596,1769972933713297474),(597,114912656949392),(598,32040076413534073833144348),(599,262470491963644309505084358662),(601,55531780022313),(607,1031441425877975186),(608,68915856024422285364953133),(610,76170776163349484110921773),(611,125908175773859),(612,68726658211932),(613,328798509677707289),(614,37782658402526766255284230),(618,1139541013221457961),(619,990909026748538976),(620,237704134358433848958984093720),(621,69218862436262611849871404),(622,1139532216323973298),(625,139103053717600),(628,119860458881048),(640,262470491963644311155090112518),(641,1062975420436652134),(643,64381277328689901643726876),(644,1144016563490627625),(645,7933045816480721232024),(646,119311441764448),(649,8449626716386238996643),(650,79791760641907464358526992),(651,124259512311955),(652,119311307448416),(653,119311307055200),(655,977398780306587745),(656,250083837167232510801697964038),(661,1031427680908894356),(662,465521675725584822268471689356),(663,215421515808933400127878594564),(668,8389353501),(670,53331481591837),(675,121510733455456),(676,139103053766752),(680,121510330736736),(681,16040583271),(682,121510330343520),(683,139103053652064),(684,121509793472608),(685,1139536610342993964),(689,9999704117),(690,563003283292266521),(691,4353868498393568370719),(692,8032096675049588280127517135863814),(693,866593694353625057942997024790),(694,3763460089245669244944),(695,139103052759068),(696,8043627195683594068012),(699,32039744327097051387052036),(700,69218973125759545484935271),(703,120960776274016),(704,120960775880800),(705,120960239009888),(706,463922444504809545),(707,990910679237263456),(711,55531981414441),(712,69218936232240058696106087),(714,11145265872911521317956426186954280307859061260292),(715,15235047526),(717,140203772993638),(718,1031441426146426982),(720,12913157748044910034974),(722,563005483590893597),(725,846776246687924268),(727,8117540287062857916569),(728,1031444174589943852),(730,864790091280154669),(731,7181475876),(736,9335011857087903858753),(738,11953832472922518978585),(739,95668317429856),(741,1031444725486919776),(742,990910129816895584),(743,115460667629670),(744,70126036357782601903390822),(745,1139532214645030940),(746,855784545454309478),(747,1338770269389075937576639440928772),(748,1062977070777794662),(749,4611983291740143853596),(750,8449626709787826757734),(751,1031433177661751398),(752,842266049990410284),(755,1031432078149599276),(758,4612217502014202634313),(759,4501487484229195833370),(765,58830650449961),(766,1031449123533430937),(768,1783485382601162818),(772,6198664502401887862808),(775,990911779286196428),(776,2535605766651786799972926737137668),(778,139104127590444),(779,130307497500716),(780,139104127393836),(782,1144052850595635241),(783,71335072983979507545710612),(784,138554371571757),(787,59380808933417),(789,1648378493627318318),(790,8449568167940607778918),(792,16040444007),(793,8389435460),(798,139098422247448),(802,1139536614571597868),(803,3557007379),(812,8080529691030267863084),(817,120960775757920),(832,14610384323408709820482),(837,105563384447016),(838,65289853518010367826083972),(839,2028404381750012634529708617285636),(840,14499438098204019703812),(841,14462684238689358585862),(842,14647012050793696116740),(843,309512213456488770397886726150),(844,584376917663399194188616998962),(845,15089733908562725355524),(846,1783494178694242370),(848,118211795402848),(849,3252489),(850,53332421509152),(851,3219725),(852,59380406329389),(853,3285261),(854,8449626707039047622765),(855,119687235102965002542497798),(856,237698391407338813264566026246),(857,100066899951640),(858,14610114065644726231046),(859,1026922973178863641),(860,3763523139640452431888),(861,163418362088262686699541282820),(863,990910129817010329),(865,3252503),(867,454903148340084742),(868,8389484645),(870,3350811),(871,139102516641820),(874,3219749),(875,3252517),(877,3252519),(878,60755016450748669288915046),(879,17047134377),(880,3186987),(881,11145265866102550199587098358930813932249874038790),(882,309517049934530480010655236121),(883,184665178854596613),(884,3173047162755119988752),(885,3187007),(887,29140078370854),(888,3350847),(889,12953288732),(892,3252549),(893,14362771575),(896,3252551),(898,14610114065644726198278),(899,9408686257138100986026),(900,1031441426414854188),(901,139100771164261),(904,262470491963644308404633182212),(906,139103590326316),(907,756693807639068712),(909,1062975417483559014),(911,959379431444684949),(912,1360489753783627899612408929181094353632804868),(913,139648849559684),(915,1026909785281298532),(916,729668911339962396),(917,842273746169495596),(919,119687235224564391571881990),(920,19949674366112481717460998),(923,810737003167514676),(924,864780198695960640),(925,100066430959748),(927,729666712316706840),(929,1134996176338190460),(931,9335038906726569386020),(932,7859123712403637174300),(933,1031432078150107238),(935,1139536611148349484),(937,1031433178601300070),(939,13503503106245048795182),(941,7010587004609315913830),(943,959370085192925212),(944,1139538264443166822),(945,102266795630628),(947,7121289991998116413584),(948,30527812208255180518694918),(949,1139510222467006508),(950,262470491963644302907209203716),(952,68723033874468),(954,8597214179774529077351),(955,309507981847180732473360662534),(956,8744788134014546944148),(958,37781367125934157930405894),(959,17047232681),(960,118211795796064),(964,8117526761969183522948),(967,563005485268672560),(973,29318886388635601662541830),(974,846779546565206060),(975,16118228248875984687684932382610309126),(977,842272647127662636),(978,29016617963676006952960024),(980,14647012061240600272902),(984,68727664812109),(990,8117526748223207784580),(992,16783329051835726748712216444658647046),(993,4611983291739942494214),(996,1062975417483051052),(998,977391632138371124),(1001,900819992306720777),(1007,106114751643692),(1009,37783027526586366589157422),(1010,119860459012136),(1012,20771337609737312581674929585867849734),(1015,66498853138110987719221256),(1018,89070643593348),(1019,8412674653403164614756),(1020,98967389151284),(1022,1144019868669714477),(1023,139103053709408),(1024,105556404969513),(1025,1139531116542730261),(1026,855787295844098092),(1027,76774906955182486582362156),(1028,8449455562006669197356),(1030,139102516387884),(1031,120409074065540),(1032,139103590129708),(1033,8560320691627646812204),(1040,463042168869555217831149330476),(1041,119860459110452),(1043,1769956439830863876),(1044,1139540462862295084),(1051,990909029164671124),(1053,7859159751646956953644),(1054,14631403702),(1056,117659086823510),(1057,22972247214594934089785348),(1059,567043036882735793080309530668),(1064,837758600931737658),(1066,1463728159052103746),(1067,19042721688422287906308102),(1068,563005482315522054),(1070,32039854976034099578814468),(1072,56826413392393993112879148),(1076,8449568153097066487852),(1078,124258908299445),(1079,119860459208768),(1082,574473397090663557881719308332),(1084,68726255165481),(1088,386269332112014665571836854288),(1089,41875002483513201282304692350532755500),(1090,7859155233203050152083),(1092,14228660405),(1094,97867407704196),(1095,139100838166556),(1096,62870636635070970534658181),(1098,1148521271623344298),(1099,475425801314538005362042372140),(1101,1067470223769706644),(1103,14647012061241271173124),(1104,95668317438089),(1105,64877494984711),(1106,7379400247656378327068),(1107,982961267451935292378220634118),(1109,66498779238544706290884652),(1112,309504959495729198902536282118),(1113,55529297059881),(1114,116560380133420),(1115,7748456769202871377956),(1116,9298185939430253527085),(1117,125356540403834),(1118,37781367125941305494183942),(1119,138553096503420),(1120,1071980962973802535),(1121,3556974611),(1122,64684394069654519379607574),(1123,76472417353963581977305132),(1128,302077319260012413655057637382),(1129,66499000599488434212601900),(1130,4353895526037841027107),(1133,76773800155056507379228804),(1134,108314177724548),(1135,14094319715),(1136,9335083949869669621804),(1137,531472589483319315),(1141,837755299376349237),(1143,4362584109),(1144,8449599696438547857609),(1145,436899197472735261),(1146,563003284097572889),(1147,8389492795),(1148,139104060186805),(1149,16782842246766628977134978689918976006),(1150,17047462045),(1151,1139527816263237676),(1152,66498963701480193887723564),(1153,3959857188),(1154,1139531665762721980),(1155,454916893577846829),(1156,53330676531225),(1157,9999654962),(1158,3959857172),(1159,55528894382121),(1160,108312969183333),(1161,12027736550504988745796),(1162,8707894651364685422636),(1163,29140413947945),(1164,1139531665762648108),(1165,842272647463206956),(1166,495449290224181289),(1167,990910679572750483),(1168,17114341559),(1169,108309143920676),(1170,1031439775671165030),(1171,38053472030295098358015479712184008748),(1172,8781668110262699606118),(1173,35737349365785),(1174,8744788135111842758700),(1175,1026942225370349596),(1176,972895731307823254),(1177,14631403672),(1178,2089023),(1179,65894316432335028151009324),(1180,6973684497164993396764),(1181,125908175700131),(1183,1017934476763349170),(1184,68725986664477),(1185,99516070494248),(1186,139102986444981),(1187,4501537032623471943730),(1188,1139532216055464069),(1189,108312969625746),(1190,1144053407868690476),(1191,66498779274588898083373100),(1192,17047134361),(1193,990912329042010260),(1194,17114341563),(1195,9335083949869669720108),(1196,486445391383273517),(1197,56631627382820),(1198,8560320698775009566884),(1199,8389361723),(1200,851279839670779948),(1201,61662227405365094930120748),(1202,16980222149),(1203,115461003173990),(1204,1144031413877776425),(1205,16451022052889497448417853603343024132),(1207,1139531116745236676),(1208,531481387455733807),(1210,118477128664698161379540998),(1211,20771337609740637238386352007225262086),(1215,68726255484973),(1216,139102986395805),(1218,8389091373),(1221,1139527816666587232),(1222,35738087579677),(1223,1139532216055365696),(1228,8389361715),(1229,68723033874473),(1231,68726255288365),(1232,8389238813),(1233,59380137992209),(1235,59380540940324),(1237,8449581680390569140357),(1239,53330676506655),(1240,8560320698775009304709),(1241,124259244089522),(1243,1139531116543770772),(1244,8389607525),(1246,869298094726373530),(1247,68726725320740),(1250,32439150157865),(1252,3557105699),(1255,1144053408338255930),(1256,328785314934104084),(1257,125908175700070),(1258,4362412064),(1259,56631627259949),(1260,35738288889881),(1262,53332488560672),(1263,1031448573240443021),(1265,53330676416541),(1268,53330676391965),(1269,4362444832),(1271,463924643527991334),(1272,139103523274797),(1273,53331213451272),(1274,463914746849394727),(1275,1139536063003795501),(1277,8389435484),(1278,8389402701),(1281,8389435451),(1282,9335083946572477276308),(1284,3006729),(1285,139102919499930),(1289,68725986779165),(1291,1139531116745236628),(1292,53330676359197),(1294,14351864145614343290884),(1300,17114292407),(1301,68725651185684),(1305,59380138057776),(1306,29140078239749),(1309,819747494715301908),(1312,8154447273364238590130),(1314,102266796220508),(1317,140203706032315),(1318,14832083003),(1319,8412471985915394564120),(1321,990910129816936596),(1322,855787295844049043),(1324,486444288650321940),(1325,864793387331919892),(1326,6778429485),(1327,8449410519962276364451),(1329,14647012061240600199174),(1333,139102986444987),(1335,262472608100405034160608231430),(1339,4612122903327317114900),(1340,59378997141549),(1342,486445391383207977),(1343,436889300727308313),(1345,119860459159610),(1347,15905456176),(1352,240189082819596848264240037894),(1353,4362584105),(1354,60480387653673),(1355,57430728741688039790813192),(1356,9335119980317432512564),(1357,328789163828871193),(1360,109406776270916),(1361,140200484110384),(1362,138550612820008),(1365,486444291670253609),(1366,1677885447),(1369,945853785531260964),(1370,67078128689202),(1371,35738087710761),(1373,35738087579673),(1377,35738288988192),(1379,1139514621720625180),(1380,855786744947318931),(1382,58035376132517817715196052),(1383,1837529677976879150),(1384,2147688455),(1385,328785315336847385),(1386,18444864046566870888793636277804122116),(1388,35737148039193),(1389,53330676531229),(1390,34636696854548),(1392,53330676416537),(1393,53330676359193),(1395,138551418593404),(1396,139104060350560),(1399,10847144908894574551048),(1400,26391030816776),(1401,60479918055469),(1402,1062975419295498403),(1404,7248584771),(1405,125358956970084),(1411,4501537023824492797987),(1412,328801260268757017),(1416,35736879570961),(1418,17047232693),(1419,973040820109912611788609961990),(1422,119860459274312),(1424,981896881436541108),(1425,12148170884),(1426,59380809375812),(1427,61026049794084),(1428,106115020029976),(1429,124259512262803),(1430,35736879603737),(1431,130307430383661),(1434,1022435876964696212),(1435,4362313745),(1444,68916889258320926755881160),(1445,120960977117331),(1448,138550948839547),(1449,7859258841836089974932),(1450,328791912003870725),(1451,990910679572963476),(1453,1139536064815923381),(1458,16980222140),(1460,139102919499964),(1462,60479649685552),(1464,563006585048571945),(1465,139654957080789),(1467,59380137795601),(1469,990910679707459780),(1471,53332622778400),(1472,7084364974254185283648),(1474,8449446546009173213228),(1477,12396707466273219805200),(1479,11274821639),(1480,463918595744276488),(1481,3556933651),(1482,7969961829221131354137),(1483,1024107),(1485,56630217924649),(1486,9999654948),(1489,486444289657053225),(1492,563009333827960900),(1493,59380406329380),(1496,14647012061240264695814),(1499,53330676359185),(1500,68726255288356),(1503,8389402715),(1504,68726725288027),(1505,100066900779060),(1506,8389492787),(1511,1328622920084013102),(1512,8389484589),(1515,7247896585),(1518,15301369892),(1519,119989614136321549866778630),(1520,55529901039652),(1522,864791745782644800),(1527,8560320691625230835845),(1528,14832083052),(1531,139652541112473),(1535,139104060399829),(1538,9335047916675745087540),(1539,824257699868868660),(1540,130305349165154),(1542,454917443333562373),(1545,13422567491),(1546,8449581680390569533588),(1553,66196547783655892404306060),(1558,119988322805682997972582406),(1559,105563317248041),(1561,68726255525965),(1564,8080529691580627828893),(1570,8117526757569056579717),(1571,8449599694786998206597),(1573,6510092305),(1576,53330676391961),(1577,139103053717686),(1579,29139474292761),(1580,14647012061240600240134),(1581,11073445941),(1585,959369537115160733),(1586,125908377182299),(1588,139103053717532),(1589,138553297174556),(1591,810740296265924657),(1592,851283137400242204),(1593,8449599696438547783828),(1594,8389582949),(1595,139102516641888),(1599,125908712857797),(1600,121510330343571),(1602,1139531116543377477),(1603,121510330073116),(1604,1148520721598955670),(1605,990910679573217413),(1606,66800678661077631243796642),(1607,55529901039657),(1612,8707894648615906992292),(1614,1807965587151371051030),(1616,125356473655396),(1620,64684541958910216705867927),(1623,34636696854536),(1625,4612217497065594961970),(1627,1144053408404865052),(1631,105564391800885),(1632,743134073912107033),(1635,14631403698),(1636,4362280977),(1637,8117526774614707314738),(1641,124258908332215),(1643,102266795630643),(1647,8389435443),(1651,139654957015228),(1652,959382731590189211),(1657,9335047913926361940008),(1658,8707894651365021622436),(1661,76472712533407704160846004),(1662,9335115467919564652724),(1668,120410818715802)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23842de81750f9d 0xad46434175848a 0x1f140ba865709ea 0x5d623287b3001a) (w 0xa40ba841d0269 0x543e2890d1206 0x1ed423287b3001a 0x14942c287c6826b)) (q (w 0x14cc30284ad0b9a 0x1eec5cb8a2b0cea 0xd0c329864d0f8a 0x27bc0fe876c82eb) (w 0x192433383410c0a 0x15433b89990cf2 0x5d43e380f3114a 0x1d043df804b0f02))) (q (q (w 0x2e5c32f87c50f76 0x1e2c37289271186 0x1edc0268b9706c6 0x1f1400a87bb026a) (w 0x3412282770f72 0x4d63da84650f66 0x1eba026c00d0099 0x5d63dc81351526)) (q (w 0x227c2bb8cb3094d 0x1bc411286050b86 0x18fc578827f0dda 0x2d41e384d906aa) (w 0xc140498c4b0176 0x19da049c1a7172e 0xf3432480b90aea 0x25c416c82d504b6)))) (q (q (q (w 0x197c04982f11736 0x74c4ea81a7060a 0x543d7833d0f8e 0xddc3a087bb0f72) (w 0x14342bc87808127 0x16244b882f11896 0x69c04984cf19a6 0xddc026817513aa)) (q (w 0x1ebc3da87c50cbe 0x1d043dc8015026a 0x24e0968590809b 0x85c55b8abb0165) (w 0x1452059c903044a 0x13f4216857313ea 0x275418286b111c6 0x1a8c06a80d10cbe))) (q (q (w 0x229427f40b988b2 0x1474220412d8cbe 0x1f1c096841d0bfa 0x1aec04980d101aa) (w 0x85c11280b30f16 0x1edc4868903042a 0x1eec3a087b5009a 0x4d43d787c5002a)) (q (w 0x1ba40a4404d8f72 0x33c03081d702f6 0x102c3df85431102 0x31fc213841d0a46) (w 0x197c32b859909ea 0x2aec58884a50e3a 0x2adc3a0835d0f16 0x19a433b848b0a66))))) (q (q (q (q (w 0xca41a8893911ee 0x1ee41e487b70f6a 0x93c00a81350f5e 0x3402687b30f8a) (w 0x16f43ba85b88127 0x24e447b85f10126 0x1edc3da832906a2 0x1343d9824f0792)) (q (w 0x343e28015026a 0xca426d865c809b 0x211c08a4093849e 0x334c26984e509c2) (w 0x24c3d9890d0f6e 0x24e07387c5122a 0x12c49889ef0f8d 0x16fc20e84eb0f7e))) (q (q (w 0x322414f8259050a 0x37416f80db0566 0x36e1ed87c51592 0x3762998a2b190d) (w 0x1efc24585ed023d 0x143428c86750f8e 0x28ac3cd864d0ca6 0x20a464587cf0686)) (q (w 0x1ca4084878b01ba 0x1ecc48687b701b6 0x162432b85990226 0x197c3dd87410126) (w 0x343dc87c5002a 0x24e3e8804d01ce 0x1ed206dc32d1275 0x131c3db40938126)))) (q (q (q (w 0x17c4026811311ee 0x1f1430b82e509a2 0x3404986150f9e 0x37409887b281bb) (w 0x24c2f886150f9e 0x36006804d01ce 0x343e58cdf0685 0x24343db828f009b)) (q (w 0x1a52049c7c501ce 0x1ebc014821d03b6 0x22cc48689030906 0x1f2c3dd87410f6e) (w 0x1ee43d987b5001a 0xb9206ec7cf02be 0x17c430c85a7190a 0x1f143e780dd15d2))) (q (q (w 0x343e580150b16 0x1f1a06ec7b30126 0x10342c284f70a1a 0x195419f895b0d8e) (w 0x19dc29985250a4e 0x197c3e287410cce 0x343e580150b16 0x17fc3e54115809a)) (q (w 0x12b2098c0dd001a 0x169c33c8135890a 0x162c3dd81150262 0x3743648093002a) (w 0x45600687cb0f66 0x10ec288812d0f8d 0x217432580d109ee 0x169c33a8bdf081a)))))) (q (q (q (q (q (w 0x1eec3a085a90026 0x13400a858b0f8a 0x4e00687cb0d92 0x19c400d88a70d8d) (w 0x2efc34e85330026 0x1f2c217878b1866 0x27ec3a087bb001a 0x1ecc04980dd022a)) (q (w 0x1d7a009c00d0f96 0x4c3e2866f158e 0x1f4444a87b48037 0x1edc3d18113052e) (w 0x544d388f7042a 0x6c3e7800d0f96 0x1f2c2ff80130f8a 0x13600d87cf001a))) (q (q (w 0x1eda049c4d1126d 0x1f3c026839d1406 0x343e580130036 0x3430187ca8027) (w 0x12043d9401b8026 0x4c00d895914fa 0x3600687cb002a 0xd2a009c4d30085)) (q (w 0x52200ac8c3146a 0x3194256401b835e 0xad447b895f0c0a 0x2a84243404d972e) (w 0x1bcc00640d1881a 0x3764598006801b 0x1c3ec8365102d 0x8645e7825e822b)))) (q (q (q (w 0x88c0c58b270bf6 0x269c31d812d8c06 0x4c6111860305fa 0xa02047c3b9011d) (w 0x1fd410a80cf04e2 0x219424c8c6300de 0x17fc59688f7001a 0xc143c3894d11da)) (q (w 0x25443d686df0fe6 0x57e36f87f30262 0x233a0bac5571231 0x2ee20afc8e702be) (w 0x320bdc215081a 0x2c5443e418b83e2 0x2dcc467415f82be 0x2b6400641db928a))) (q (q (w 0x76c43e88cf011e 0x25443d6815f0e2a 0x233c3e18868811f 0x1e1c425835910fa) (w 0x23c476815f113a 0x23e00686df0fe6 0x212c1ae8b2d0f59 0x1fcc0478b1510fa)) (q (w 0x1e1c125408f8dbe 0x57e047882f113a 0x76e0af831911d9 0xe945208175056d) (w 0x219437783310c8a 0xf0435a8ab705aa 0x1ea450c8a9313aa 0x23c417889d0f0e))))) (q (q (q (q (w 0x1eb20f8c15f11da 0xf64078820586c2 0x76e047882f03b6 0x76e0ed81f110f9) (w 0x89c06e870b1755 0x57c47681db11ce 0x57e047882f1096 0x19a420086810099)) (q (w 0x2e5c00488e710ca 0x1e1c467899b10f2 0x34047882f113a 0x6ac4674009840a) (w 0x21f400488ed001a 0x642004c84b02be 0x2edc13d89030392 0x1e1c1f884d91526))) (q (q (w 0x23c417821f0272 0x1360af800905f2 0x23c417880d0c39 0x1340af88cf001a) (w 0xfc21388ce8323 0x6ae042825100d2 0x2a4c61681a708b1 0x21944818ab707e2)) (q (w 0x22743c380cf1042 0x76e047882f060a 0x69c5cb80d90d61 0xeec1f88a9311da) (w 0x8d4432852d156e 0x2140d581db0e46 0x2bc05280a303ce 0x4e4006889d0f0e)))) (q (q (q (w 0xa4c52f40a5860a 0x2e43cf41ab84d6 0x240c54981a70d62 0x15dc32a40b9956e) (w 0x18142fa85c30cd2 0xd5413f863f11da 0x2edc05a80bb0ab6 0x3444e87870172)) (q (w 0xc141f88a93034e 0x85c112890d063e 0x23c417805b1206 0x14c5fb8154816b) (w 0x23641ab825904fe 0x2b409485d5016a 0xf0405281390356 0x240c10a83051526))) (q (q (w 0x1aea029c08f105e 0x85c0298723019e 0x1e1c481890d044a 0x20bc0bc8139113a) (w 0x8d446d4053811e 0xf0402988650746 0x233a029c00d1526 0x2961288277018a)) (q (w 0x233c2f8842700a1 0x2194047882f11ee 0x233c0838053014a 0xfc40df881111da) (w 0x239c006830507ce 0x57c425804d0322 0x6fc403404d8012 0x1e1c05983f110ca))))))) (q (q (q (q (q (q (w 0x25a447e8305113a 0x34467808f105e 0x158445989ce80a3 0x57c467800d0c3a) (w 0x30e2029c08f105e 0xe9c3098933018e 0x233c2848331054e 0x23b2052c08f105e)) (q (w 0x14c47380a50ee2 0x1343d68051043e 0x20bc0af800d0012 0x32004c84b011e) (w 0x1554006404d81e2 0x1fcc1b1884a80a3 0x1e1c00840538012 0x46047882f113a))) (q (q (w 0x296004877f0fe5 0x61432b851305fd 0x1794467855517de 0x1eb421d801111ce) (w 0x243f988ed00a6 0x2e610a8c56816b 0x233c05c805f124d 0x23c417889d0f0e)) (q (w 0x1eb421d801111ce 0xd7c43e4011801a 0x212c05a80110173 0x2402988ed0fe6) (w 0x51c08f81228023 0x15c2f887c90382 0x227c33a822b16aa 0x117c32686530d86)))) (q (q (q (w 0x26841a18a2b0692 0x22743c380f10a72 0x2e5c46188af0fe6 0x23c417805b0022) (w 0x2402987ad11da 0x15c0df87ee816b 0x47c34788d916aa 0xc8433a848b0c0e)) (q (w 0xd0c515864d0ca6 0x2e5c461889d0f0e 0x23b4047882f00b6 0x7bc40340578aaa) (w 0x257c30888650e56 0x10b402a86770cf2 0x39c07985cd11b2 0x230c02d889d0f0e))) (q (q (w 0x342aa808f105e 0x15402b834880ab 0x445cb88af1096 0x1eb4476808f105e) (w 0x342cf800900a6 0x5e40dc4055816a 0x124c3a989b1086a 0x212c2aa8055009e)) (q (w 0x3400880090fe6 0x105202ac8cf016a 0x18cc4dc8bdf081e 0x2e5c02a88e7032a) (w 0x1eb400888af1186 0x22743c388ed00a6 0x2032008c08f105e 0x239c047882f045a))))) (q (q (q (q (w 0xb34297812280ab 0x27641f8814515ba 0x1dfc43e81cb1992 0x1b0400487f301e2) (w 0x23c41788c30d22 0x233a02bc89d0f0e 0x4402b800d00aa 0x20bc473822f043a)) (q (w 0x20a44324055811e 0x233c18f85f109c6 0x441a08bab14ba 0x260202bc08f105e) (w 0x15a05ac00d196e 0x1eb202ac8e700aa 0x212c02a805786c6 0xb6a02ac0090fe6))) (q (q (w 0x72c05a40bb8962 0x185439889eb10ca 0x22743c388cf15d2 0x212c05c808f105e) (w 0x1eb402a80110fe6 0x2c2008c00900a6 0x9a4027862d1362 0x204202ac7530926)) (q (w 0x14c008835f0ffa 0x2c642580090fe6 0x3c41af879b10f9 0x22743c380b1001a) (w 0x1fcc425808f105e 0x14c3d680110012 0x341d286b68163 0x20bc3fe880d19ce)))) (q (q (q (w 0x443d688cf011e 0x14e05280b100a6 0xb340868b9707d1 0x75c4848cc907e2) (w 0x23b40088009113a 0x20bc052887d00a6 0x1fcc4258057011e 0x8d400640098012)) (q (w 0x3f42698b528023 0x32029c41d080e 0x2f5c0a54057901a 0xebc006408f83aa) (w 0x2c60878882814b 0x3205ac1070019 0x11d433e40b983d6 0x1f5a062c67f0a92))) (q (q (w 0x41e3c680c786ba 0x1f6c08fc3590fad 0x3404387d68247 0x22c2094c0090fce) (w 0x1f7409487f1078a 0x276408341558e8a 0x1e320aac12902aa 0x1f5c0afcad906ba)) (q (w 0x556094815506a6 0x1f641ce815f0251 0x36c202412982aa 0x48c09487d682ab) (w 0x57e2a487e48253 0xdcc3f380870019 0x48c3c683e711ea 0x320405f40878fe2)))))) (q (q (q (q (q (w 0x21e0438008817f 0xb42088c1110019 0x5ec1a841238202 0x49c3ed4179929e) (w 0x311c44d8b2e830b 0x69e34380088323 0x183a0d5c6890011 0x4da0dcc4e30a36)) (q (w 0x4ce0da81330b9a 0x173209bc75b06e9 0x6d607380f100a2 0xd0a0e0c59311a9) (w 0x12342bf41db836a 0x220f5c55109de 0x166c00441f1926a 0x2ba430981b8840b))) (q (q (w 0x8ae2a6800c8437 0x32116c4d110d9 0x8fc4ae42578a9e 0x684006425b8b32) (w 0x9c61ed800884d7 0x3213dcaa30011 0x151c27842819872 0x125a142c4d10a36)) (q (w 0x125a147c4f116ae 0x292c00442938cb6 0xa8e4aa8008853f 0x16607880590019) (w 0x2342153c30d05c1 0xace334877b1126 0x56c3658cc90945 0x23dc24584ac856b)))) (q (q (q (w 0x7fc15a8380856f 0xf0c1e2831f0006 0x1a3c075890c8007 0x224c02f40038006) (w 0x3cc1a142b58ef6 0xad400182d1863e 0x5dc334877b1126 0xb5a16dc2b31206)) (q (w 0xb4432a83810402 0x224c33b85290a4e 0xc7c334805b0ef6 0x240c15a83c308de) (w 0xe8c15042b38566 0xfc40df81cb001a 0x148c1828ae31336 0xb46159885f1192))) (q (q (w 0x24040f082a70e4d 0x8d41d187f70542 0x2efc29c8533001a 0x19d42f886070cee) (w 0x217c3f686670a46 0xa8646482b305a2 0xa6416a831b1715 0x2e3c62c87130e0a)) (q (w 0x9dc1828a9313aa 0xf9c65f42a79992 0x1b8436942b38272 0x3cc0ff82330522) (w 0x240c48683810786 0x19dc294846f063e 0x26e415386750c0e 0xa462358bbf0cce))))) (q (q (q (q (w 0x1b4c04b86eb078d 0xd0410082330d1e 0xf1a168c05b0caa 0x25e3758a1d012e) (w 0x1dbc45181b50ee5 0x172448941b580b6 0x13f403386350c6e 0x6b4657870307e2)) (q (w 0x6d42eb869b038a 0x25c34f86f5082e 0xb443288321008e 0x230c02d8cc901e6) (w 0x11c5568856808f 0x14942938cc908c6 0xa9c33a86070cee 0x11ac5df86671372))) (q (q (w 0x17243e440478522 0xacc023829905aa 0x181c1a186510be2 0x199c4dc82a10cea) (w 0x17242b6409780b6 0x113436d84fb04ba 0x18d431b87050dd2 0x71404b83eb05ee)) (q (w 0x8c016814b028e 0x2ab432883210d1e 0x149c66483430692 0x181c46186770a4a) (w 0x16c4dc82a70cea 0x8e2358bbf0cce 0x175c5d8889f160d 0xfb417b81c50e0a)))) (q (q (q (w 0x149c664846b07d6 0x149401181b501e6 0x2efc333805b0cee 0x164c3478340812f) (w 0xb543e485c90ca2 0x25c15980470532 0xa9c01180f3036a 0x230c33a85f10c0e)) (q (w 0x26e415086770a4a 0x199c235805b177e 0x168c4a384ac8047 0x1b2433b86750c16) (w 0x12b42428632808f 0x11c33385ff0cf2 0x16c36481770682 0x11e66f8343009a))) (q (q (w 0x11c04bc3fd0c65 0x75c568842e808f 0x1fa2023c097008e 0x25e236875d063e) (w 0x21d20a3c5e51825 0x8d41d1814714aa 0x31443ee8097109e 0xf040068cc913aa)) (q (w 0x224c48480e503ae 0xfea04bc887008e 0x39611a83a31156 0x16c334831f1569) (w 0xe8c09180e4828f 0xd0c31b8bc481cb 0x6fc222813d07e2 0x1434072887f1116)))))))) (q (q (q (q (q (q (q (w 0x1d741ff80cb0a32 0x11b41fe80050002 0x155402d8147109e 0x152065c887012e) (w 0x150c152871904ca 0x266c33c87dd0012 0x19bc0bb80cb0c0e 0x1184201800507fe)) (q (w 0x11c449888708d6 0x11a204bc05b012e 0x2b7416682330daa 0x27641f889eb0692) (w 0x340e580f1165a 0x1d740238cc9012e 0x22000c0050002 0x26bc4bb40058d0a))) (q (q (w 0x182c2fc8097956e 0x5441a040cb91ee 0x30cc38840e58692 0x1c1a091c5390d92) (w 0x17143ab413d852a 0x119c04f86f50e66 0x5461cf800c813f 0x3fa0dac3a30019)) (q (w 0x3fe41f80091452 0x22119c3a7111d 0xd8c424425d9452 0xa46490800884cb) (w 0xa6607a80ed0ed9 0xa8608781010e85 0x22b205fc339017d 0xa5445042b38996)))) (q (q (q (w 0xb4604482bd0162 0xe1c45f82ad0161 0x1d0c0448c230712 0x2c611a82a1017e) (w 0x2b409ec13d0011 0x4040878476855b 0x246216ac23511a6 0x157433d42d78aba)) (q (w 0x15a16fc9330c32 0x23fc47542e18396 0x2dfc1df42e5901a 0x23ec55d81b105ca) (w 0xfb41f88ad105ee 0x230c5d58af9044e 0xb842a5867b0be2 0x59c038847685cb))) (q (q (w 0x168427c85310a3e 0x19ac0fd872514de 0x240c00185d7094a 0xeec16a885f1576) (w 0x3cc0788a17001a 0x1344291879b01ce 0x1fb4664877b1126 0xbdc172861513aa)) (q (w 0x152c33d83ed07e2 0xe22582e105be 0x203400688ff0d6d 0x112c33d86150006) (w 0x24ca001c2df0a96 0xc7c42b40718c2e 0x33244ec834305ee 0xb7e0e580f107e2))))) (q (q (q (q (w 0x2b7455680b705e1 0xd0c166831f0296 0x2de0e580f113b2 0xb8607f81390005) (w 0x2de0e580b707e1 0x32406180b10715 0x2340b081a103f2 0x39c6358963025e)) (q (w 0x21243cd83a30662 0x4e41f3889910c6 0x75c568800d01fe 0x2aec1a789028163) (w 0x22643c1834301d6 0x32618f82e1008e 0x3ae455814d0b8d 0xb5415089010e86))) (q (q (w 0x32443183a3046a 0x2dc00680ff0aaa 0x326023800905c2 0xbb417080470161) (w 0x75c1f883ed0782 0x4be23d89328163 0x1cbc05e86a50a8a 0x8745ef85d70e32)) (q (w 0x4e405889af1206 0xfc41f682cd1186 0x22643cd80f303ae 0x2c617080470f06) (w 0x230c4d788fb1205 0x75c1f883ed059a 0x2f602387831132 0x2f443183a311a5)))) (q (q (q (w 0x1e6c07380b10a9a 0x11c3c188990192 0xb8405b800d01fe 0x308c6228726808f) (w 0xe8c11a8a550cb2 0x2cc16d40b18a9a 0x224c5df80b7001a 0xb8402388e50ef6)) (q (w 0x67c0d982d0817b 0xb1457d849b0116 0x1fb2045c0890746 0x22c12180c995c6) (w 0x8d452a80b10e4e 0x39c05e885f0746 0xfc41e082ed0f36 0x3407f81d71212))) (q (q (w 0x11c449877b016e 0x3ac393408b85c2 0xe8c11a87f7017e 0x1c72058c0ff0aaa) (w 0x14a42a1815b0d9a 0x1a3c24581ff0702 0x240c4af88f701e6 0xc7c55d890d0166)) (q (w 0x230c058885f0cd2 0x1dec44988e50116 0x3400482e1008e 0x1dec3988047816e) (w 0xad4023408b9126 0x2c411988e48163 0x22c42f80b7001a 0x11c52e804718a2)))))) (q (q (q (q (q (w 0x15540268a2a808f 0x17c45e2404d8a66 0x195c073861f0686 0x11c28c88f118e6) (w 0x16f2045c0ff009a 0x1012058c65709ce 0x19742cc8c7f1696 0xc740588c8b09de)) (q (w 0x19d42f88349042a 0x13402383430c9a 0x108c58e40b181fe 0x11c05884f712a6) (w 0x2c604580ff009a 0x2ce32b84df0b79 0x166463f816f0a61 0x13427a865d084e))) (q (q (w 0x22c4868853063a 0x19d42f880b10166 0xd2410a83430c9a 0x1db205ec0ff008e) (w 0x2d2c23b801d0bea 0x13446180010a46 0x28ac24583210eca 0x2f42758af50116)) (q (w 0x19d42f880ff0162 0x85402383430c9a 0xb7c00640eb8692 0x2bd40758b1d0e3e) (w 0x17c405880bd09d6 0xd2432682150cea 0x1d9407f80470686 0x257c42940b18116)))) (q (q (q (w 0x181c25084ad1202 0x2f600685f10c0a 0x2f433c812f0959 0x3c4073804d0272) (w 0xa9c3f08b970046 0x402380ff0162 0x98415240bd8116 0x2447b8853046a)) (q (w 0x3fc0fd876d0c0a 0x257a075c7650cde 0x116c429812f856e 0xa9c3f080eb017a) (w 0x3cc0068023172e 0x402380b101e2 0x22c07f804d1186 0x332c0b384be8117))) (q (q (w 0x19d432680b19a12 0x266405840bd89a2 0x2e5c05e8605095a 0x11c0bb84d10a46) (w 0x2c607f804d0002 0x266433a86050959 0x176a05ecb970c9a 0x1d5434780eb8602)) (q (w 0xd0c1a080f308b6 0x2e5c153812f017a 0x167c29180b103f6 0x1344618001008e) (w 0x2c605b800d01fe 0x10c2075c00101d5 0x1c044b8864b09fa 0x25ac257837f0cee))))) (q (q (q (q (w 0x12425a84ad08be 0x50409d8449089a 0x230c1f883eb038a 0x3cc1538b971992) (w 0x1c434c840d0686 0x13409c80b101d6 0xd0410a804701fe 0x22c05b8023017a)) (q (w 0x1a5a0a6c05b0002 0x11242268049096a 0x1c6a0a0c1c50282 0x24043ec885b13de) (w 0x7ec0fe8201080a 0x5340a08ad10d1e 0x1c434c840d084e 0xd04079821501d6))) (q (q (w 0x4bc1a181db1216 0x8c5cb82a7017a 0x4023859f0272 0x3407f804d1186) (w 0x8e058808b016e 0x2e5c57183e90219 0x242457082cd1992 0x2422000c0010046)) (q (w 0x188c0d3402383e2 0x22ac05f87bc808f 0x13611a83a30542 0x192c336856b11ad) (w 0x243446881db0276 0x1c940268863063e 0x15543c18899094a 0xb8417b81bf038a)))) (q (q (q (w 0x23bc1f583ed001a 0x332400080ff13b2 0x60f8802300b6 0x18ec25c86071159) (w 0x17f402940238c7e 0x19fc63b87fe809b 0x22e28d85ae80a7 0x24a2058c6a91031)) (q (w 0x21c205bc04f00ee 0x30401a40bd81fe 0x24e1958092806b 0x177205fc5f11169) (w 0xcdc2b840c1809e 0x96012884281d7 0x2172079c6b30fad 0x134c423410d87fa))) (q (q (w 0x4ee33585ee825f 0xb0a0a0c9af0d5d 0xf44004414d9146 0x6861e7800882b7) (w 0x220e2c3e10011 0xf5400441db87a6 0x7f61ef800883f3 0x32004c3dd0011)) (q (w 0x59c006416582ca 0x6260c4800c82cf 0x320b0c1610019 0x5a4006418d831a) (w 0x7fe2af800c82d3 0x32046c08d0019 0x3ec00641018202 0x8061d5800c81f7))))))) (q (q (q (q (q (q (w 0x32119c3b30019 0xe9c00642358772 0x7a60f4800c84c3 0x320f3c1e70019) (w 0x61c00641ed83da 0x43e087800c830f 0x32082c1050019 0x21400640898112)) (q (w 0x77e0ef800c810b 0x320eec1dd0019 0x7bc00642a18ab2 0x7860f0800c83df) (w 0x32152c3bb0019 0x66c00642a7876a 0x67e0cf800c8337 0x320ccc1990019))) (q (q (w 0x65c006419d833a 0x5c60bb8170801b 0xef20b9c17702e5 0x2ad42ca417782ee) (w 0xad63118004832f 0x78405642b78c72 0x115a161c5810cc6 0x5fc2668647043a)) (q (w 0x1ce2168c6c902ba 0x6aa07dc10501f6 0x69a002c0050aa6 0x11ca082c6230782) (w 0x10344b742d582ca 0xb6e2f884751746 0x6f626783b70379 0x69a023c0470c71)))) (q (q (q (w 0x5a41c842df84e2 0x3ae0da829701d6 0x9c416f82e30715 0x2d402884f6852f) (w 0xb8e115895285c3 0x16e2172c54712a5 0xbc62f88607048a 0x19d45cb86050e41)) (q (w 0x14cc292864510f6 0xc6e43b88670eb2 0x191430a8c9913a5 0xc84515887a8643) (w 0xc7443b80bd0636 0xd0c18f884d0c9a 0x2f405a826a8637 0x2e40da80850a66))) (q (q (w 0x2e5c12586810cee 0x2f21a5c8670eb2 0x2b41a5887b0642 0x46409083d70346) (w 0x1a44360831b09fa 0x194c18f8323109a 0x298c1a1831d0c9a 0x87c112821710ee)) (q (w 0x1d641a48215044e 0x48609c805b10ce 0x21dc10f827314b5 0x2d45294273844e) (w 0x28ac05e85330637 0x1d64139887b0496 0xd24090887310ce 0x4bc43b41219066))))) (q (q (q (q (w 0x21ba139c227043e 0x285c27184f712ca 0xc8628d812101ce 0x92c17082e318fd) (w 0xc8443d887910ee 0x39c43387590a36 0x92c09343218242 0xd2e433875910f6)) (q (w 0x484073898f1409 0x10f4439434f8696 0x180459a89b30a66 0x103441983311052) (w 0xb6c06e8bab0d8e 0x21dc1138c8f14ba 0x219c3ac87a9069e 0xd2c02d812101ce))) (q (q (w 0x31cc43542db8642 0x2f84010887713e6 0x13dc139840d01ca 0x1d6416d8c6909e2) (w 0x484073813910ce 0x27ca139c3210696 0x60216dc02b0042 0x89c10f8877054a)) (q (w 0x219c3ac8c6901ca 0x274c5f288328303 0x185402780b3122a 0x854113821f10ee) (w 0x2db4593825e8167 0x2eaa10fc8010dde 0x20a443b825f8be2 0x213426e821f0c8a)))) (q (q (q (w 0x2cc1a08903063a 0x60407686910db2 0x14744e4886b05b6 0x1d64190834b04e6) (w 0x2f4090813910ce 0x2d402884f08167 0x2cc61741218a36 0xec48284288303)) (q (w 0x67201dc037033e 0x165c106421f810a 0x7e40ed80ac841b 0x6060c087da83b7) (w 0x1d143ee85210fd9 0xb6e01b826a84e7 0x44a190c40d12b5 0x144147434f900a))) (q (q (w 0xc821aac111054e 0xc8656684f3042a 0x8de196823706a1 0x21121a7c34f1235) (w 0x11f408643758662 0xd0c32885a686ff 0xe1e1af88488703 0xe321c8c51111ad)) (q (w 0x28c0b9439f82ca 0x4b415841738726 0x1b426180cc825b 0x43c643826a80db) (w 0x26f40b28743119a 0x3ae042833101d6 0x126c24780310589 0x188416040318106)))))) (q (q (q (q (q (w 0xb0603089f28107 0xdf21c9c55d1291 0x31c40ab88170cd2 0xdc1358199133e) (w 0x20dc41587cd081a 0x6fc0288c471916 0x27641f68909021e 0xf9c05e865b063a)) (q (w 0x441681f10002 0xce419b8736837f 0x6fc603881486fb 0x64457441bf8002) (w 0xcd419985c1021e 0x314440a892b09c6 0xf9c05e865b0602 0x20da0c8c001037e))) (q (q (w 0x16821d0c10f083e 0x207c28f84b909f2 0xe9e0f889d88747 0xf9c0df80bd18d2) (w 0xebe2098b248757 0xeac33f83a70549 0x2d6a0c8c1bf0322 0x44c41b8425188e)) (q (w 0xcbc3fa83e7017a 0x6fe09c8191065a 0x212441886691175 0x1fd40898c470652) (w 0x2f409c832d065e 0x6fc0c8832b07ce 0x21245a88676837f 0x64429983290656)))) (q (q (q (w 0xf9c05e8393037e 0xcb419787f5037e 0xd3a0c8c1390322 0xd7442441bf873a) (w 0xd3e0ad81a6865b 0x2b21c9c4d11045 0x5841c643ab810a 0x95c57d43b3836a)) (q (w 0x67a12bc67f16ca 0x44446443b582ce 0xee61ae8844876f 0x1fb20fec1fd0765) (w 0xece1ae87a7165a 0xd5428c84cb1151 0xd4410a87a70fda 0xecc15383b70652))) (q (q (w 0x1e9c064835d1192 0x106424a40c986ba 0x22140a782e309e6 0x2112005c00b02ca) (w 0x1b3a064cca10192 0xece46488e5046a 0x1fb4449877b0f85 0xece1d980c91942)) (q (w 0x1e9c0e589eb0191 0x69a064c3b30772 0xa4442242dd85ba 0x32414888768767) (w 0x58405640c9908a 0x22439343b78ece 0x7fc046826a8773 0x253c28c82da8777))))) (q (q (q (q (w 0xb6e088835500a2 0x95a1dec1db0355 0xad45b64257854a 0xf1e1b18844877f) (w 0xf2e2c081b702e1 0x186457d84d10a62 0x127463b8ae9074a 0x1e9c46484e30a36)) (q (w 0x21dc064882b0002 0x1fb21e6c2570766 0x43d38a19078e 0x95c1d98877079a) (w 0x211212bc0c91056 0xd8c3f643c784ba 0x95c00087a7122e 0x20ac1e3885f063e))) (q (q (w 0xecc43b88450192 0xc3c1ba83b684af 0x2940d083f9062e 0xdd643b818b10ee) (w 0x76c042856304d5 0x144064882b014a 0x62c1ba885f1192 0x146401a43b390ee)) (q (w 0x39c13585830586 0xecc1fc830f0686 0x217c18f88c900a2 0x21dc052818b06ea) (w 0xee201ac0c91056 0x6d40cd826b02ca 0xc3e07f80348587 0xc3c1bac05109ad)))) (q (q (q (w 0xd400087a70172 0x1c9a01ac0c91056 0x24bc1618101021e 0xf415e42c39192) (w 0x6240c38727106e 0x4f41c78339031a 0x77c3ef80ad052a 0x68440282c303da)) (q (w 0xf64648877014a 0xeec135822b15f5 0x158c4648877014a 0xf442f81db010a) (w 0x6ac43b80c91056 0xf40f683bc807b 0x252c15e403d90ee 0x6340c48187106e))) (q (q (w 0xa5409e838f0672 0x441614187900a 0x2416e8186831b 0x6340f381dd015a) (w 0x20ac00087a7036a 0x2601e80c901fe 0xfc42fa81d901b1 0x1fb41828a930cea)) (q (w 0x224c3bd884506c6 0xf400087a7006a 0x217c33480c91056 0x2612b88e50012) (w 0xdd201ac331052d 0x266c3f6403d83d2 0x95c47280c91056 0xd8c3d340098012))))))))) (q (q (q (q (q (q (q (q (w 0xa4443b818d8002 0x2114064882b0012 0x224c3bd824a8013 0x324415825711ca) (w 0x20aa004c7ed0012 0x211400480c9031a 0x3241af88768193 0x21e4004c8450012)) (q (w 0x4f41d5826a8193 0x59439b418d83fa 0x103431941dd8022 0x2405e851b05c2) (w 0xb0e06387d484af 0xb762b782a50cfd 0x8d433f430f8fe2 0xeae15280c486eb))) (q (q (w 0xc143d243b390f6 0xecc09c8227076f 0x20b21d9c00904ae 0xecc12b82dd065a) (w 0xece1528c7685bb 0xb7612b82dd061d 0xb8215ac2b515e5 0x2f4301851b1246)) (q (w 0xb8600482dd0446 0x15bc1ba8a5d0fa9 0x95c16e82e10fe2 0x5ec56642578012) (w 0x1440bdc111129e 0x32440c82a7017a 0x2b2064c2570012 0x32443d4187830e)))) (q (q (q (w 0xa9463b80bc8193 0xa9c0bd40c98192 0x7720bdc8790f22 0x7bc10f826b021e) (w 0x4f40fe80ad010a 0x17fc47b8817036a 0x64443c821f80a2 0x714137835685bb)) (q (w 0x2b40cf895b01c2 0x103401b82150476 0x2b3428c81e103de 0xa3c1b982db129e) (w 0x64416e82a70222 0x32405e805102f6 0xeda0bdc00904ae 0x1eaa0e2c2270002))) (q (q (w 0x85415941e18c7a 0x4441478acd0a32 0x2f4028882d054e 0xecc0bd81c503c2) (w 0x2412b80c9017a 0x4265881e8193 0x2425980c882f7 0xecc0bc8aa48193)) (q (w 0x4440c881290012 0x43ea87e700a2 0x3243ed82570f1a 0x78663b87f0838b) (w 0xd4410a81c5027e 0x1f9c3ea81290222 0x1f6c3c680010322 0x32600482570192))))) (q (q (q (q (w 0x206443387590495 0x2f412f8ae8827f 0x4fc43d8819044e 0x240648193027f) (w 0x95e4fd8008838b 0x1ce412fc2711009 0x1bc0bc810306e6 0x23dc42689610656)) (q (w 0x17fc05e813f0966 0x3240e282570a66 0x122404541038012 0x2f4271851b0216) (w 0x53437c8568838b 0x864146864f0826 0x2aac2fd85ad0556 0x82403f82a90442))) (q (q (w 0x1d6443984c10cc2 0x24301822310ce 0xbbc22781bc80ff 0x18f403f87810a1a) (w 0x138c63b82af038a 0x10440080bd15d2 0x32409f810310f6 0x7c41f5407f8012)) (q (w 0x19e203fc07f060a 0x18ea081c5410c16 0x280c3ca4105820a 0x18c403d8356827f) (w 0x201408b865d01c2 0x1bc04982fb027a 0xca413882df073a 0xb4404587d481c3)))) (q (q (q (w 0x103420886670a66 0x169431989b90cf2 0x22e3a287dd0bfe 0x1b243b682991725) (w 0x5fc10e822f0a72 0x22c05e41178206 0x22e004807f0192 0x4a40ba815f0cfd)) (q (w 0x1f540f88768829b 0x32404587f1029a 0x1fc3ed87450fba 0x280c3ec408b8012) (w 0x2400087d501c2 0x22c3c687e706e6 0x4a40f0807f0fb6 0x1e3400087e70faa))) (q (q (w 0x22e03f87db0116 0x1f6c3a287dd00bd 0x27c2064c08b00fe 0x1fc452e87d50252) (w 0x22c004807f0192 0x22e13b868a80ff 0x90c3c4839f0e71 0x32600881b50416)) (q (w 0x7bc39c810f04d5 0xe340568165010a 0x1e74138833103fa 0x20cc00881b500a2) (w 0x242ff88f7109a 0x216400440e1817a 0x27407088190eb2 0x22c03f40e180fe)))))) (q (q (q (q (q (w 0x1adc1d280c48117 0x206404587970756 0x106070887b0082 0x138c28d849d0795) (w 0x180c1ad80b08117 0x2403f80411066 0x1d6442c88188083 0x6d40fe82ac8163)) (q (w 0xd8c52e8bc2818b 0x5361b487f881c3 0x225a0afc1ef04d5 0x282a0bac2a70222) (w 0x1fa045c1b90116 0x242c27b417f86d2 0x27ec206864d0a66 0x240dcc6331372))) (q (q (w 0x1fe413280bd0a36 0x57a0bfc07f02fe 0xcc40da80c5010a 0x57e028879508a6) (w 0x21640af8377027d 0xd6c3c8413f8e7a 0x1e4c52e813f02bf 0x1fc05e817f0f56)) (q (w 0x5fc3c9815f0012 0xff42d2413f80fe 0x4d44cf415f8c66 0x199c4bf8bd115f2) (w 0x5d209ac60d0cea 0x1fc10f817586b6 0x409c8009017a 0x5fe020813f0322)))) (q (q (q (w 0x4d60bf81350011 0x8c431c81c10c55 0x1b5c3998443087e 0x11c4016815f195e) (w 0x31d43be8455137e 0x206c2ff89a10c66 0xb3429c86c90e9a 0x72c00083f113b2)) (q (w 0x6b4462415f84ee 0xbbc23481bf0362 0xff425483c115a2 0x40c1f68533081a) (w 0xbdc18489fb0c66 0x192c33386690cca 0x72c4dc83f10c86 0x4d40e589eb02be))) (q (q (w 0x4fc00480bd00fe 0x2a9441641038082 0x9dc09f80010206 0xa92081c04100fe) (w 0x22a09acc77056a 0x22e574861911fe 0x4fe04583a70c79 0x4fc0708ad90c79)) (q (w 0x10405e8103026a 0x1f5a020c00900fe 0xa44424407f8522 0x4d60f283f88207) (w 0x143435081330b01 0x4fe176827a8267 0x1f520afc0dd102d 0x2941fc417f82ba))))) (q (q (q (q (w 0x2d444dc418b8316 0x6b600480410546 0x57c1cb879d0269 0xd6409f818b11ee) (w 0x1042ff81ad02b6 0x1fc02041358012 0x56c418407f826a 0x69c30688f70342)) (q (w 0x10400482b10c46 0xd640bf413580fe 0x2403f81350fae 0x10414888490082) (w 0x2d2c0b8853080ff 0x4d62a384d105ca 0x183447b815d102d 0x57e25882b6827f))) (q (q (w 0xa84143861b0589 0x57c0428583019a 0x7dc18880090bfe 0x1fc0fc81db014a) (w 0xd9409f40cd8082 0x1fc0d08009019a 0x280c08a40cd8082 0x68403f800904ee)) (q (w 0x205a03fc0cd0082 0x1fc0d54007800e 0x14a03fc0410206 0x6ac020807f07e6) (w 0x14e1a587da8083 0x2c203fc1e70189 0x21ec3cb883306ba 0x3da058c009030a)))) (q (q (q (w 0xac1fe84a70a7e 0x2f845df83231332 0x17e4305890f0692 0x208a066c2270286) (w 0x1fc1c683bb02d2 0x2d4198827118e2 0x60c013812281ef 0xbcc25781a914ee)) (q (w 0x13241f88bb71866 0x14fc0e88adb0a72 0x3dc06588168207 0x206c3a681630206) (w 0x3de0208009019a 0xdb407b80cd0f21 0x2c405e80410012 0x1bc195888c819b))) (q (q (w 0x1af207bc39d1076 0x11ec07c80810d56 0x29dc0c18017004e 0xf0417d815702de) (w 0x74405680af15b6 0x33c00581250a7e 0xe7441d813d01ee 0xcf4020806f0126)) (q (w 0x20da005c32b0216 0x16b4165840d0a66 0xdc0a9826a804f 0xa4c14784f50a3a) (w 0x291201bc2a70216 0x240b180370a66 0x2be29f89fa80df 0x240b1800b00de))))))) (q (q (q (q (q (q (w 0x33405880bd0082 0x33a40cc400b8f26 0xd74005406f89ea 0x59417d40f7819a) (w 0x32c3ca40f984e2 0xd4412687f501f2 0x40c15381110b56 0x3dc3cc873d02c6)) (q (w 0x24066800b0652 0x2e05880bd0082 0x14cc2b3839109ed 0x2b6c179872f0606) (w 0x39c20681d113c6 0x2f840728653113e 0x1b1c606890f0692 0x20b402d82270b1e))) (q (q (w 0x22643c180410012 0x2c3d5832d0f56 0x1f92005c0b1017a 0x2d4198807f0776) (w 0xcc40da8281036a 0x229c47b40b184e2 0x32e33489030d3a 0x2c2066c7450fba)) (q (w 0x1f5c06687d902ba 0x2f43ea81170faa 0x243c687450fba 0x31c020800b0fe2) (w 0xdca005c00b0f1a 0x614509884d04ba 0x2c600581390082 0x14ec2c688550b89)))) (q (q (q (w 0x2f0416585ad0b52 0x13241bf8ba8818f 0x2b0a066cbc10afa 0x17fc0eb8305020a) (w 0x2c05880410012 0x18454b8ad28163 0x21ec571804081ef 0x1f52058c0b10016)) (q (w 0x2c43ed8001010e 0x2e020800b0272 0x174c03fc07f0319 0x2c6152801101f6) (w 0x2c207cc8b31031 0x20cc07c884d0662 0x2c00481930f2e 0x83c40c40b18f2e))) (q (q (w 0x2c63cb80b10326 0x2f40c783a501b9 0x1e5a07cc0091032 0x2c400580f90326) (w 0x180c53e80b28163 0x1e5c05881931032 0x9c414040b18012 0x3e600187908167)) (q (w 0x2c402b8a190081 0x24ca058c00b017a 0x2b3415d823b076a 0x44401b894f0d06) (w 0xde1a982d718d2 0x2c600481310161 0x3ee5d1880314b1 0x4444a789111599))))) (q (q (q (q (w 0x17c423a80fb1032 0x3ee1528c690d06 0x117456680e713a1 0x8642d485a7042a) (w 0x2444c786830be2 0x1b9c3ac88f301d2 0x2460e681390a7a 0xba42878b950641)) (q (w 0x73409c89dd10d6 0xc1c35c40e9899e 0x52432082cf035e 0x18425c8a7f16fe) (w 0x40e43982e910d6 0x39c28789d110d5 0x8542068acd12de 0x40c2c589a70b4e))) (q (q (w 0x14cc34185f108ea 0xd4c048887301d2 0x2f407d81cd03a6 0x10400481390016) (w 0x2c40208ae30162 0x1f92048c0090262 0x3fc3ed40b18c32 0x69437140e98122)) (q (w 0xcfc324864f0fb2 0xe042d3815702d2 0x87428e840d0076 0x2eac62582e3136e) (w 0x1f5434185f10162 0xdc63480b50cc2 0x1d143378609054a 0xee00487db0f1a)))) (q (q (q (w 0x237c0848c090571 0x13440b780690d06 0xe341c580ad191a 0x1e7412f82d70fca) (w 0x68c3ec83a50662 0xbdc18482730592 0xfb41f887d70782 0x74400487450fba)) (q (w 0x3a401d82c30082 0x1f6c020878d0016 0x2974161403b8122 0x244004803b0f1a) (w 0x10fc32f83248077 0x52c0fd8597004a 0x169c56680e70226 0x22dc46f865d042a))) (q (q (w 0x2c44d1852309a2 0xdcc0eb87dd0be2 0x4a40c881390fce 0x1a63ed80010faa) (w 0x14f40348cf30d05 0x75c004803705ae 0x1f543f381290016 0x1f6c020803b0002)) (q (w 0x31443ed400b8122 0x104048803b0016 0xde25c82b68017 0xee13b868b0f2d) (w 0x219c3ac80cb1099 0x2e041a8406990f6 0x17fc01b4091846e 0x1902058c0410012)))))) (q (q (q (q (q (w 0x12dc0ea81c70616 0x1324016810d019a 0x17fc5e08ba90596 0xb1c18a86dc81d3) (w 0x32431180c50c62 0x9c416f83310f3a 0x21ac07485331066 0x159403481b50162)) (q (w 0x1d6413b881900b6 0x21ec005803b017a 0x2c04e80410012 0x1f8c5c8884080d3) (w 0x312c17b863900c6 0x4343518a330972 0x8bc33284470a22 0x6e429d853507fa))) (q (q (w 0x27ec31981950cea 0x5342ff827701fe 0x43413a82de8163 0x199429d87930f2a) (w 0x27ec47b822f0cce 0x17fc0a186330cea 0x32404a87908193 0x10400580090162)) (q (w 0xd8c3d5409580d2 0x254424800b012a 0x9a421c8072812b 0xdc318881f018e) (w 0x4f4186836f05be 0x205c0da81fd018a 0x23d40ba881b11ee 0x409c800b0bfe)))) (q (q (q (w 0x25405e81d70322 0x1ce03480410012 0x20b400582771549 0x25403980690002) (w 0xee01d800a80d3 0x4da01ac3a50069 0x46435b833104e2 0xd6c40c80f1028a)) (q (w 0x2d22039c1cd1066 0xa940c740958a3e 0x32622884f48163 0x2c603480b10179) (w 0xec09c800b00e6 0xd435b40738082 0x2c4419835b1032 0x1a4005803b00e6))) (q (q (w 0x67c044880e806b 0x1e2201dc16900fe 0x2d401d807f001e 0x2542858a0a8077) (w 0x331a025c0410096 0x3fa039c9b7106e 0xd403482a50d9e 0x3c198888c80ff)) (q (w 0x2562a58c53002e 0x1db437e8b7f075d 0x2c657c869b1522 0x23cc05883630ea1) (w 0x8bc10e86470a7a 0x1afc2f888411756 0x1c40280950d06 0x11e204ac2d70782))))) (q (q (q (q (w 0x13fa058c019002e 0x1f0432780450092 0x210429e85a715f2 0x1a0c529840d0be2) (w 0x2c4291854b136e 0x39c07a80ed043a 0x25448683c51206 0xbdc1f680ff05ae)) (q (w 0x16c0e883f10612 0x20d416440458ff2 0xe9400383630ea2 0xfc41f68309008a) (w 0x1161b481d10ff2 0xa5c050807b00d5 0xe3449981e305be 0x12613888050f3a))) (q (q (w 0x7c0c180ef0101 0x7e253853702b2 0x104c4b7843b0745 0x16dc499840d005a) (w 0x1c9400f85f3164a 0x11a425286f90d4e 0xfc459b82cd08b2 0x1240038adb131a)) (q (w 0x64440d874d05ae 0xc0e8853d01f2 0x12e4023404981fe 0x2c942db802d0826) (w 0x1be4353801f0be6 0xf1422c8469094a 0xfb400382f70782 0x1241d283f1166e)))) (q (q (q (w 0x1d3440d88150a7a 0x74407f800301f2 0x942d34003808a 0x1a0c21d85f1011e) (w 0x314c025814b0a7a 0x231c00c88df0b9e 0x6441a880e70226 0xd4c3c9883f05ae)) (q (w 0x114001835b0482 0x104004807f03a2 0xd4034800b04ee 0x24070800a8007) (w 0xbfc55940078006 0xd4411b8215048e 0x23dc45c83950656 0x57440c80bd0222))) (q (q (w 0xc301800b10f6 0x31443c8401f8012 0x27ac0eb8792805b 0x7c52e802d06b6) (w 0xc0058041000e 0x440a40078012 0xb8c20c401f8f26 0x147427b80b50a3a)) (q (w 0x2d452e8907103e 0xc00480ff18d2 0x2c1b48041000e 0x242da8002805b) (w 0xb60058369005a 0x843ab8a0900cd 0x27c6578add004a 0x12dc1f78af305b2)))))))) (q (q (q (q (q (w 0x75c53c84b9097a 0x297418087910e9a 0xc00582770c06 0x86020802d0012) (w 0x269c17f80c91071 0x91c14482830972 0x6441a88a79042a 0x4441ad823701e6)) (q (w 0x8d430180bd18d2 0x9dc0208021067a 0x2400380030016 0x8652e8008800f) (w 0x27400540258006 0x1c005c0251032 0x1c4f48002800f 0xdac001c00b0082))) (q (q (w 0x180c4eb837a800f 0x250a003c0070012 0x29f4003800307ce 0x2052003c0090c06) (w 0x963ea800b86be 0xbc001800913ae 0xc4fb802d8012 0x1161b28086806b)) (q (w 0xc003802d006a 0x1e004802f0082 0x31a016c379053d 0xa017c2cb0aea) (w 0x2e01087d50016 0x2a54311834f1029 0x24001800b0c06 0xc1b2800b8042)))) (q (q (q (w 0x2e001800b023e 0x2400580070259 0x2e1c387f0800f 0xa010c2a301b9) (w 0xa44629403580ba 0x1c00183b10cfe 0xc01a800b008f 0x3140f680ea8017)) (q (w 0x29418e831f10c6 0x2c11388490682 0x11c41680070006 0x20b2024c009006a) (w 0x11c024800b0042 0x2e0018009006a 0xd644a28c53017d 0x86001800711f2))) (q (q (w 0x2c0108ae70005 0x684052802c8017 0x7a40b588f70fb2 0x2c003800306d6) (w 0x39c48684528043 0x77c0f68186805b 0x13a201ac1a1014a 0xaf2023c38d02d2)) (q (w 0x854044800d0712 0x11c19c80270e7e 0x442ff80350776 0xb406587950342) (w 0x1e6439e878d0626 0x2401087a10f22 0x2c0018007014a 0x10400480af0082))))) (q (q (q (q (w 0x18ac31c40218016 0x104c51984b905ea 0xd1439686f90056 0x14ec32884a908be) (w 0x16dc5ee85a91782 0x17fc5dc827d16e2 0x2c0108041044e 0xc1b088150012)) (q (w 0x3f408487368057 0x1e84229826a805b 0x2140f684730062 0x3140238165062e) (w 0x1e540088331137a 0x45c0ad80a51206 0x1e6439e8a4f06e2 0x1c001802b0f22))) (q (q (w 0x84004800b04ee 0x36087800c8043 0x20c2015c10f0775 0x22400640319406) (w 0x440b0873b107e 0xafc046861a801b 0x34056829510c2 0x31419c8bab042a)) (q (w 0xc4c2ff80a50cde 0x24001800b0062 0x224416a400d800e 0x186c24d8491033a) (w 0x440068085058a 0x19bc1b883130062 0x65410a80a50272 0x2c0108003000e)))) (q (q (w 0xac38b400d8012 0x26f405981650fca 0x1f643f380110662 0x280c052800d06be) (w 0x2c0048003000e 0xa540c4838e801b 0x4e41b8803110c2 0x1f9a015c195042a)) (q (w 0xac1af87d9006a 0x7b41fa83f7015a 0x280c052800d03be 0x2400180070042) (w 0x2c00488790016 0x8400580410aca 0x1b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4362510361),(1,1867968),(2,103),(3,1867821),(4,1867876),(5,1867900),(6,15302295605),(7,14631403653),(8,102815276302364),(9,1031441426817654949),(10,309514329593181923465471664134),(11,14631403667),(12,14631403683),(13,427859558866821128),(15,100067638968385),(16,15302295576),(17,9298059793554737594413),(18,106114952101928),(19,64381904495458863148736548),(22,7859123712403906404404),(23,2535568626033900423583627601018905),(25,124259243827347),(27,7248552009),(29,544758000112580161577215688732),(30,959372833770438684),(32,1867872),(33,1031440325292630162),(34,9298028307393700175912),(38,1031441426146467993),(39,15369789542),(40,121510329843740),(41,1135012670488444981),(42,1031441424938508390),(43,139102515462172),(44,76467251603519573124653077),(45,974901),(47,562986241667473414),(49,9740061028098951421956),(50,9740205143287027277828),(54,61964864639088881522802821),(55,4462657534504331135840563554779164),(56,1067479020399165484),(57,9335043410326734798996),(58,567040919897271695007047196794),(59,8449568162992670687328),(60,900803498022609028),(62,900812294652559497),(65,76170886956408315099004973),(66,79724055724060),(67,9297974257051346149416),(69,9335011852136745369629),(72,475425801277590466322244862016),(73,959382731657486380),(75,2535563673064042631638959857672198),(77,837753101964115992),(82,106115556016156),(83,1071984269831225446),(84,1044959371652808806),(85,4340906128920235752770040612667437),(86,11678236816),(89,8080520683831348838428),(90,117108257234972),(91,589328677599179778157496287328),(92,88520954478620),(93,990910671720423457),(94,1736896),(96,1031434827734229094),(98,842270996517191708),(99,2535568626033900383047930406502425),(102,309517654545153866348049465348),(104,8744788123561736405065),(107,144130033160716307),(108,2535563673063673692252786527436806),(109,125908175724707),(114,19949231540658175953911812),(123,470472529852061549302212984857),(128,117107988783132),(131,99517076930584),(134,3911115109379162546180),(136,117110136283164),(137,117110136389781),(142,8449568155845845475372),(144,959382179619274780),(147,1135012663508934684),(151,69219120713224584116248620),(153,8117535783462290784352),(154,66196658576709775656747037),(157,481930244065239066),(160,14610258191279907536902),(163,68723973513269),(168,103916399665180),(170,8449554649994765680772),(173,12953575607),(179,120406926319644),(182,33551602663442038795665414),(184,837756402512576541),(185,539799288004741512511148400669),(187,9298023808194400591901),(188,4462657532086295110229862300557356),(189,7379508313153626996761),(192,864783494277496885),(200,12013019161),(203,1360506088001894692133352805952626029389463556),(205,8117414157133414563868),(208,12953575611),(213,190),(218,103916398542876),(219,88521357598816),(238,56523923592980962855976988),(239,106113677910044),(245,972894631594926176),(246,106113677795356),(249,1044943977483362406),(250,106113677860960),(252,12953575583),(255,121510330736668),(256,106115557138460),(257,70126036357782601903415398),(258,16040452198),(262,115459929432166),(264,139100503080984),(268,59380406231075),(269,9335083945472763830368),(277,121510733455388),(278,1017933926604660917),(281,139101174472732),(286,125905155678252),(290,125905424130092),(293,4611983285142604193798),(295,125906229436460),(296,125905155432492),(298,8043699249428670226477),(301,8560320691627378516131),(302,1532087),(304,139100906020892),(305,92919941062758),(307,96218610196582),(310,100616522457190),(312,12819325111),(318,68726255484964),(322,986405426651365472),(328,1581239),(333,95668988559405),(334,102266259726381),(337,1581243),(339,103915995889692),(352,436889300593090585),(359,7248412719),(367,15973441719),(371,1062975420436734133),(373,15089873537195483340806),(375,990910129817288800),(376,8560320698772056154221),(383,117112149655684),(393,106114751733804),(395,106114751537196),(396,139103590424620),(397,990910129816936476),(413,6863008549520194945173),(419,11953940561512599298098),(423,15973490871),(425,139100905971756),(426,7969952806075401338908),(442,139102986346524),(446,842272098378350644),(457,959382732798328884),(459,106115557187628),(460,436884901003075609),(464,8117526769665764794396),(468,106115557138476),(479,6510157872),(484,1031427131152957484),(491,842273747377504358),(497,69218862391245859177250918),(514,108312768168068),(516,1031441426146468003),(525,1139536613565079654),(538,14362935495),(539,128108474212454),(556,1783450743219552262),(558,22972247214591635689095172),(564,1765436344710070278),(571,120407396073604),(585,128108473950310),(596,1769972933713297474),(597,114912656949392),(599,262470491963644309505084358662),(610,76170776163349484110921773),(611,125908175773859),(612,68726658211932),(613,328798509677707289),(618,1139541013221457961),(625,139103053717600),(628,119860458881048),(640,262470491963644311155090112518),(641,1062975420436652134),(643,64381277328689901643726876),(651,124259512311955),(653,119311307055200),(655,977398780306587745),(661,1031427680908894356),(670,53331481591837),(675,121510733455456),(680,121510330736736),(704,120960775880800),(707,990910679237263456),(718,1031441426146426982),(728,1031444174589943852),(731,7181475876),(741,1031444725486919776),(742,990910129816895584),(744,70126036357782601903390822),(746,855784545454309478),(748,1062977070777794662),(751,1031433177661751398),(752,842266049990410284),(755,1031432078149599276),(775,990911779286196428),(778,139104127590444),(779,130307497500716),(784,138554371571757),(787,59380808933417),(789,1648378493627318318),(798,139098422247448),(838,65289853518010367826083972),(839,2028404381750012634529708617285636),(841,14462684238689358585862),(849,3252489),(854,8449626707039047622765),(860,3763523139640452431888),(877,3252519),(883,184665178854596613),(892,3252549),(893,14362771575),(900,1031441426414854188),(907,756693807639068712),(909,1062975417483559014),(923,810737003167514676),(924,864780198695960640),(925,100066430959748),(931,9335038906726569386020),(932,7859123712403637174300),(933,1031432078150107238),(935,1139536611148349484),(939,13503503106245048795182),(944,1139538264443166822),(945,102266795630628),(949,1139510222467006508),(950,262470491963644302907209203716),(955,309507981847180732473360662534),(956,8744788134014546944148),(967,563005485268672560),(977,842272647127662636),(984,68727664812109),(990,8117526748223207784580),(993,4611983291739942494214),(996,1062975417483051052),(1001,900819992306720777),(1010,119860459012136),(1026,855787295844098092),(1028,8449455562006669197356),(1031,120409074065540),(1033,8560320691627646812204),(1041,119860459110452),(1043,1769956439830863876),(1051,990909029164671124),(1054,14631403702),(1064,837758600931737658),(1078,124258908299445),(1092,14228660405),(1118,37781367125941305494183942),(1120,1071980962973802535),(1134,108314177724548),(1146,563003284097572889),(1147,8389492795),(1148,139104060186805),(1153,3959857188),(1158,3959857172),(1162,8707894651364685422636),(1163,29140413947945),(1166,495449290224181289),(1167,990910679572750483),(1170,1031439775671165030),(1173,35737349365785),(1174,8744788135111842758700),(1177,14631403672),(1183,1017934476763349170),(1184,68725986664477),(1191,66498779274588898083373100),(1195,9335083949869669720108),(1199,8389361723),(1203,115461003173990),(1207,1139531116745236676),(1210,118477128664698161379540998),(1218,8389091373),(1221,1139527816666587232),(1223,1139532216055365696),(1229,68723033874473),(1237,8449581680390569140357),(1240,8560320698775009304709),(1241,124259244089522),(1243,1139531116543770772),(1246,869298094726373530),(1250,32439150157865),(1256,328785314934104084),(1257,125908175700070),(1258,4362412064),(1262,53332488560672),(1263,1031448573240443021),(1265,53330676416541),(1268,53330676391965),(1278,8389402701),(1285,139102919499930),(1292,53330676359197),(1305,59380138057776),(1309,819747494715301908),(1318,14832083003),(1333,139102986444987),(1340,59378997141549),(1343,436889300727308313),(1345,119860459159610),(1347,15905456176),(1353,4362584105),(1356,9335119980317432512564),(1357,328789163828871193),(1371,35738087710761),(1382,58035376132517817715196052),(1383,1837529677976879150),(1386,18444864046566870888793636277804122116),(1388,35737148039193),(1389,53330676531229),(1393,53330676359193),(1396,139104060350560),(1399,10847144908894574551048),(1412,328801260268757017),(1419,973040820109912611788609961990),(1422,119860459274312),(1424,981896881436541108),(1425,12148170884),(1426,59380809375812),(1428,106115020029976),(1429,124259512262803),(1435,4362313745),(1448,138550948839547),(1458,16980222140),(1460,139102919499964),(1462,60479649685552),(1467,59380137795601),(1469,990910679707459780),(1474,8449446546009173213228),(1479,11274821639),(1483,1024107),(1486,9999654948),(1503,8389402715),(1504,68726725288027),(1528,14832083052),(1535,139104060399829),(1538,9335047916675745087540),(1546,8449581680390569533588),(1558,119988322805682997972582406),(1571,8449599694786998206597),(1573,6510092305),(1577,139103053717686),(1581,11073445941),(1588,139103053717532),(1591,810740296265924657),(1595,139102516641888),(1599,125908712857797),(1605,990910679573217413),(1614,1807965587151371051030),(1620,64684541958910216705867927),(1632,743134073912107033),(1635,14631403698),(1637,8117526774614707314738),(1641,124258908332215),(1643,102266795630643),(1658,8707894651365021622436),(1661,76472712533407704160846004),(1662,9335115467919564652724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x16dc0ea82cf095d 0x17fc5e080c7005e 0xc00680248057 0x11a44138b24804b) (w 0x15d4167802f895e 0x34c06b403183aa 0xb4c16c83270706 0xbd4313863b0eda)) (q (w 0xac1148031005e 0x1ec45bb8bc10432 0xae2ff86690ce6 0x19042bd82790035) (w 0x32743ab401b838e 0x1db4086872d0236 0x8a404c82190952 0x195428786fa805f))) (q (q (w 0x51407380d509ee 0x103422e83270236 0x8a4017858d164a 0x14cc01581c7018e) (w 0x86433487b10ce6 0x1b2015c5ff1782 0x77418b808503da 0x2cc4de80c51046)) (q (w 0x207c01588170662 0x1d3440d8825014a 0x147c645402b902a 0x29c39b84f90cae) (w 0x189406786b903e6 0x206c3a6850115aa 0x9a017c6230856 0x6c4e880f701ce)))) (q (q (q (w 0x6e25c85ff038e 0x140401785330991 0x104416786390036 0x1e3c53f840f0bd2) (w 0xac21d82c10972 0x209440a815b16ee 0x9413b82191782 0x2400380030bfe)) (q (w 0x8409c881b0e9a 0x36020800b001a 0x1b9c2ff89dd0199 0x14fc0e680250037) (w 0x2c0208021001a 0xd9c594400d8012 0x102010c00d0006 0x34005866f008a))) (q (q (w 0x9601081390006 0x4440ff8425129d 0x9c29981788057 0x2222013c5ff04fa) (w 0xdc41c402f8222 0x2c8c33985330742 0x8543d1835116a2 0xbc1ac883f004e)) (q (w 0x341d4866f0bfe 0x240058003000e 0x73400d40038082 0x8401280030a7e) (w 0xe00480410016 0x1d22003c22b1505 0x167c00140098222 0x179c25c80d08017))))) (q (q (q (q (w 0xc3ea881f0f92 0x140c03b892c801b 0x205a00dc0030b96 0x124c17888f70546) (w 0x86001804f0faa 0x20a012c3650fad 0x124c12485bb0846 0x9e3eb8003009e)) (q (w 0x26ca010c0250041 0x96001804f0656 0x47440480750e75 0xbe001852b049e) (w 0x2144623802b000d 0x20241e4811d0a56 0x19ca003c0030222 0x1ef420285330d5a))) (q (q (w 0x2024003866900ea 0x444295824f023a 0x4c32e40078006 0x20c4001832b06a2) (w 0x8040278007130a 0x20e2009c0030222 0x27744a0824f0b3a 0xae00181cd0a7e)) (q (w 0x39c22680bb13a1 0x14cc017840d09d6 0x23dc4af83a90d5a 0x1f4c4188b51130a) (w 0xac03b82a31072 0x9dc02788150026 0xa72009c0030042 0xa9c0034021840a)))) (q (q (q (w 0x4441538acc800f 0xd42015c003049e 0x26c412480910322 0xac001804f0926) (w 0xbe0888139054e 0xe640934031804e 0xc413b8372806b 0x277443540318272)) (q (w 0x10647a81cd0a7e 0x24cc2688b2b02a9 0x124c4d885e71026 0x116001824f009e) (w 0x4e4022813906e5 0x20cc17c892a808b 0x20540188045004e 0x230413f40138026))) (q (q (w 0x8c0308a7f0c46 0xc17e804f115a 0x151c268893e8047 0x4e0098848804f) (w 0x147411e802d0ef1 0xb600185030b3a 0xc6001804f19e9 0x11619580930cb9)) (q (w 0x205400983670f25 0x1263e1878c808f 0x1f5c18289e3000d 0x22f441840079066) (w 0xd5441987510fae 0x13c1e480070a36 0x11c3c983690216 0x1e00188150026)))))) (q (q (q (q (q (w 0x20cc3a887c30fad 0x11c3c9800706d2 0x1e4248013102a 0x13d2009c4d119a5) (w 0x8f4268822b0012 0x1074281859d125a 0xa4400340098006 0x24571800c808f)) (q (w 0x2640c879111ea 0x1f540bd821519e9 0x6c01380710f92 0x1e440c8804f0012) (w 0x1f52004c0031032 0x1d3400487c300aa 0x25a004c0031032 0x28cc40b86050bea))) (q (q (w 0x1d3448e862305be 0x208a006c819105a 0x134c48a87370e12 0xcc4009865d125a) (w 0x48200dc003009e 0x205c45e8a4d025e 0x31bc006851b0036 0x1f543a6802d103e)) (q (w 0x2064416800906c6 0x1f0c0018007008e 0x206400483630faa 0x1c3a6882d008e) (w 0x3620e80028013 0xa00dc2490005 0x109c001402d8b7a 0x17621180028097)))) (q (q (q (w 0xa033c6130005 0x8fc00140698c2e 0x1b6129800280d7 0xa038c2390005) (w 0x16ec00140758b66 0x1ee4d8800280ef 0xa03fca990005 0x277c0014081970a)) (q (w 0x21638480028107 0xa044cc7f0005 0x4bc001408d9356 0x2461f18002811f) (w 0xa021c0430005 0x16c400140938e96 0x25e2ce8002812b 0xa04cc4370005))) (q (q (w 0x2c1a3409d8bbe 0x2863b08002813f 0xa053c5d90005 0x1c6c001404f809e) (w 0x2c62498002815f 0x65a059c41b0005 0x2c34740bb8016 0x2fe17380028017)) (q (w 0xa062c5030005 0x102400140c793a6 0x32e26280028193 0xa066c4c70005) (w 0x179c00140c18182 0x35e60a8002819f 0xa06ec23d0005 0x245400140e19026))))) (q (q (q (q (w 0x3ae3e4800281d3 0xa077c3190005 0x93c00140f18e9e 0x3de30a800281e7) (w 0xa07cc4d50005 0x94400140fb848a 0x3fe4ab800281fb 0xa06dc0db0005)) (q (w 0x154001404d809a 0x40e08e800280ab 0xa082c52b0005 0x96c00140d181a2) (w 0x2de05b8002821b 0xa087cc470005 0x249400141158436 0xe1788002822f))) (q (q (w 0x30408cc2ff022d 0x21e1ad80868237 0x46e04c810d0235 0x134c021411d8082) (w 0x4440a8886d159a 0x1a4016411f809e 0x9c091c0891266 0x13c079802f023a)) (q (w 0x10401a402f8652 0x1ba01ac11b010e 0xfc03e80c30146 0x20c06540418096) (w 0x14408d835b0082 0x10c025804f0222 0x47c08b84d305fe 0x5cc03e404186b6)))) (q (q (q (w 0x127c1eb803f0536 0xbfc02589330156 0x9c443684d3017e 0xd6c1a88177004a) (w 0x13c19480270236 0x1b408c40258082 0x44c0178035004a 0xac45e8794804b)) (q (w 0x1cf43cb805f008a 0xd6c0278025020e 0xae027822c804b 0x17340a88021016d) (w 0x860888051020a 0x84082825d02ed 0x84c0158123006a 0x9b4194804f00d6))) (q (q (w 0x9c465485d4805f 0x2dc1a68205053a 0x64044855105de 0x13c03582130056) (w 0xd4017832904da 0x13c015806b0246 0x1cf402f8796805f 0xac0358123005e)) (q (w 0x961ae8025009e 0xbe1ae80f30245 0x96402080210425 0x2b6410a827f0046) (w 0x22b43d58a9b00c2 0xd6c01787f1060a 0x21ec194802b0236 0x11c012835d009e))))))) (q (q (q (q (q (q (w 0x1012003c0070012 0x174310400981b6 0x2b4133828a8043 0x66c0ef81ed00f2) (w 0x1ec052822b02ce 0x2c40448313009e 0x1da011c101019e 0x1da012c0af01a2)) (q (w 0x8403b402b8112 0x86058804f015e 0x146c0908051011d 0xd604484f6805f) (w 0xdc407580d1019d 0x25c41c833d0972 0x565df8014807f 0x5401f80fb06e1))) (q (q (w 0x1c19e87510f26 0x2a41318404802b 0x2c403d80cf0046 0x1440998371086a) (w 0x5c2011c097009e 0x14c40fc803f81c6 0x9c2a3880f0356 0x2c403d802b09a2)) (q (w 0x26143ec4041809e 0x10412587d6808b 0x7c41987510046 0x266c3eb4023867a) (w 0x1c01180210083 0xa8c3b14015802a 0x5400f8833042a 0x20d43378007067a)))) (q (q (q (w 0x1e44160881e802b 0x13b43b5401f8faa 0xd4c0818683080a 0x2a1c016402181ee) (w 0x1f5420682fd0972 0x92011c01f103e 0x2122012c0b1009e 0x8407f4015802a)) (q (w 0x2054010c0f701d2 0x3bc4194047809e 0xcea023c0470002 0x31c01c820706fa) (w 0x3403f84d1136e 0x24201cc097018a 0xbfc10180c7065e 0xe4060810d0036))) (q (q (w 0xe60278099012e 0x1fa00bcbff002d 0x28400b80d1136e 0xbfc39b80c701be) (w 0x2c403d802500e2 0xbf46604017809e 0x12e400b87d50046 0xe4023804f103e)) (q (w 0x13445958008802f 0x1ec00d80930112 0x2c72004c04f0162 0x2d945b485f1006e) (w 0x241b983ad11f2 0x31a004c039002e 0x85417f8341063a 0x2c403d80970192))))) (q (q (q (q (w 0x16441c4017809e 0x12e4012401b8002 0x6c1a48839042a 0x1d1c12a4017802e) (w 0x3404b80b3042a 0x6c51d4023867a 0x11c00480170046 0x38c50540098f26)) (q (w 0x5c4119401788ee 0xe140dd80e31032 0x9c0d58a0b0322 0x6e5748c7700fe) (w 0x262c1ba8ad91065 0x3dc271804f0036 0x6ec01f402395d2 0x2c8401381ab1416))) (q (q (w 0x44198a6b0466 0x2ba40338023067a 0x24271863d18ee 0x202004c04f002a) (w 0x2374198802d18b6 0xcd40634015866a 0x3a401082ff0e6e 0x259a011c04f01ee)) (q (w 0x8401180850726 0x8540164023809e 0x9e05f8116804b 0x8b406381911031) (w 0x6201bc93309a2 0x6626882ff010a 0x2200ac0150cba 0x154004403f8522)))) (q (q (q (w 0x401f8181008f 0x1540c0403f800e 0x13c074801480b3 0x4c04d40158012) (w 0x542f8806909d2 0x1eac0038009009e 0x266c3c64015807e 0x11c024405d86be)) (q (w 0x1cf400a805d0f2e 0x1c004803f0f56 0xd6c58487dc802b 0xff41ff811b10fe) (w 0x41488866807f 0x1e64004803f1036 0x31440f4015802a 0xbf43118b6d01f2))) (q (q (w 0x1541ac87d5069e 0x94265403f8046 0x7c3ea8819081a 0x13c0628027103e) (w 0x54108803f00aa 0x19c01b401f8012 0x844027803f003e 0x331a00fc009002a)) (q (w 0xca4116803780ce 0x7c027801b15d2 0x6e00480150422 0x6c000829100b1) (w 0x600480150422 0x35a004c81b000d 0x37407e82ff173a 0x428e8097042a)))))) (q (q (q (q (q (w 0x20d400340158012 0x6e1b58000800f 0x1f5a00fc04f0ba1 0x145c23b403f8036) (w 0x11e02780e90062 0x19e4299853f0075 0xd0201dc5f100d2 0xbfc10a865d063a)) (q (w 0x201401d80e9008e 0x402781a1072e 0x27f45a880ba808f 0xd0c1128217172e) (w 0x2efc0238cd70ec6 0xfe01f805b0ea2 0xa1448182150061 0xd0c33a80e70be2))) (q (q (w 0x335c00087d90cd2 0x1262a38580808f 0x1d441258147109d 0xfc01e82a3008e) (w 0x101201ec0010036 0x33c2f0802b0a2e 0x13c058807b01f6 0xd040448024807f)) (q (w 0xbfc32e831d101e 0x6d4008803b01d2 0x1f5a008c001009e 0xfc02980111432) (w 0x23dc4184011807a 0xe02780b10006 0x960a380d90eed 0x312c5cb89fd1062)))) (q (q (q (w 0x335c00180530ea2 0xe003803d0022 0x28c0d984ab0b0d 0x13442a381350a62) (w 0xfc070802b005e 0x13c02680b101f6 0x11da008c0010a36 0x134428b80cd011a)) (q (w 0xbfc0f5883c8057 0xac0748089012a 0xee02780010a36 0x17c40348bf10c1d) (w 0x146c027802b0076 0x213c125403b8002 0x293402887d9007b 0xd0c0738285006a))) (q (q (w 0x443a8803b19ae 0x1c00080030a36 0xd9c00440039092 0x6c02040078002) (w 0x1e4248003000e 0x20ca008c99b0089 0xc3a8883500be 0xa44001c849000e)) (q (w 0x3a4034800e800f 0xcc4009865d0032 0xb643494013809e 0x2a4c4ea84a9123a) (w 0x663ec884f10a6 0x2efc00c831f0049 0x312c5c78b9713fa 0x240098181002a))))) (q (q (q (q (w 0xc000835d00aa 0x18ac48e4015800e 0x34c06a80650276 0x30b4014873515de) (w 0x240c17586a30db6 0xfc40ec8ab70282 0x1fc44318305121a 0x4e400a87831132)) (q (w 0x2400380130302 0xc02a800106ba 0x660178000802b 0x963ec87550079) (w 0x14cc0fd891f0f79 0x19dc1a0800b01d2 0x39c07680f50be2 0x1f743a2890d0cea))) (q (q (w 0xc7c000851b009e 0x5f44af400b8cd2 0x2c182890d07e2 0x2c5c4ba400b804a) (w 0xfc407681cf0386 0x218c182890d063e 0x2c3c188990fe2 0x5400c80090302)) (q (w 0x154000835d0026 0x22003c0070006 0x26001800106ba 0x218a005c25d0005) (w 0x2c00887f1138a 0xc003800900aa 0x602003c0ef0007 0x15c40a87d71432)))) (q (q (q (w 0x22c027802101e2 0xc02b8001000e 0x27c031844c8013 0x3d429e86f90d46) (w 0xc7c48684b908b2 0x1f643f083c3078a 0x4c0e88a1915b6 0x4e459b8b8f0116)) (q (w 0x3dc06280570002 0x8c003805901e2 0xefa003c0030012 0x207c1b587d505fa) (w 0xc1b380070072 0x245c3f240098002 0x14441cd802b16ca 0x13c4d9831d0002))) (q (q (w 0x6c00380030012 0x2e67e80028013 0xc6c50581f902e1 0x2c842a581ab123e) (w 0xd9c004800b00ce 0x2600180010a22 0x3012008cc5314d5 0x19042f8867b17fe)) (q (w 0x207c3ea84b905fa 0x6c00180070072 0x2cc4b782548027 0x4006851d012e) (w 0x7a006c0070006 0x332c03a80a9041a 0x19c59084d10a96 0x335c00684350016)))))))) (q (q (q (q (q (w 0x6c008804f0026 0x41b380030012 0x7d402481148013 0xc00080090a36) (w 0x141409581708013 0xac18d891f1416 0x2e26785110a96 0xce428389e90e71)) (q (w 0x2dea008c66f066e 0x1c0088cfb0112 0x133c04689b30012 0xc027800b0a22) (w 0x36c346400b8002 0x234005810b0066 0x40278511099e 0x4026800c8017))) (q (q (w 0xbfc00b80c6801b 0x3421a809d04c6 0x13c058807b0016 0x4459040138006) (w 0x4c04480a700ce 0x27413182ff018e 0x402780b100f6 0x340058435000e)) (q (w 0x43a005c0090006 0xdc34140118212 0x17dc16c816c8027 0x20e425c8a330c7e) (w 0x2e3c1f883eb0392 0x2441983011896 0x2e00680070016 0x31c06d810f08ed)))) (q (q (q (w 0x13c268854b1656 0xc200ac0010216 0x1cc269804300ce 0x54044810b09ea) (w 0x27a44c740158002 0xc005801518d2 0x2e2004c009000e 0x12401581b7026a)) (q (w 0x13c004851b022a 0x11da004c0030002 0x259c06383350022 0x2e00084d10a96) (w 0x4e0098089106d 0x5638b89170e6d 0x206440f891d0fa9 0xbac2fb8ace802f))) (q (q (w 0x2a4c4ea82d914f2 0x207c3ea80170972 0xd200bc8190e9a 0x6600085d5029e) (w 0x8540728903109d 0xbfc00e804b005a 0x13c06380370032 0x2d400982610272)) (q (w 0x141a009c00b0002 0x4c19983350022 0x7441f58b8f0782 0x5c02c830107e2) (w 0x154001866f0002 0x240038291001a 0x15740058cc6801b 0x3c00a40118006))))) (q (q (w 0x4418e8333066a 0x154003800d0aba 0x1e00180090016 0x2c1948037004d) (w 0x1c08a400d8006 0x4004800b001a 0xa4441f80018006 0x28001017a)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h27 h28 h30 h42 h44 h52 h56 h58 h60 h63 h64 h92 h111 h117 h120 h122 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4005,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u1 Z821 1),(R u37 (R u1 Z1677 1) 37),(R u56 Z2765 56)⟩,⟨⟨(R Z270 u5 5),Z4080,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u37 Z1908 37),(R (R Z3208 u125 125) u128 128)⟩,⟨Z473,(R u56 Z1197 56),(R (R Z2195 u44 44) u171 171),Z3645⟩,⟨(R (R Z675 u30 30) u142 142),(R (R Z1472 u30 30) u157 157),(R (R Z2484 u111 111) u128 128),Z3930⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4023,(R u1 Z37 1),(R u1 Z37 1)⟩,Z876,Z1754,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u71 Z319 71),Z4103,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1076,Z1957,Z3352⟩,⟨(R Z514 u27 27),(R u57 Z1244 57),(R Z2275 u124 124),Z3754⟩,⟨Z704,Z1533,Z2547,(R Z3951 u42 42)⟩⟩,⟨⟨⟨Z88,(R Z4042 u27 27),Z88,Z88⟩,Z901,Z1825,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z364 71),(R Z4130 u63 63),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1126,Z2048,Z3424⟩,⟨Z557,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2349,Z3897⟩,⟨Z759,Z1553,Z2594,Z3969⟩⟩,⟨⟨⟨Z161,Z4060,Z161,Z161⟩,Z944,(R u37 Z1874 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u65 Z424 65),(R Z4152 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1169 71),Z2147,Z3517⟩,⟨Z628,(R u92 Z1426 92),Z2374,Z3913⟩,⟨Z788,Z1597,Z2677,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4009,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z847 65),(R u101 (R u65 Z1703 65) 101),(R u56 Z2769 56)⟩,⟨⟨Z290,(R Z4086 u42 42),Z290,Z290⟩,(R u92 Z1011 92),(R u37 Z1912 37),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨Z481,(R u56 Z1202 56),(R (R Z2221 u111 111) u123 123),Z3666⟩,⟨Z680,Z1490,Z2488,(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4027,(R u1 Z43 1),(R u1 Z43 1)⟩,Z880,Z1761,(R u56 Z2813 56)⟩,⟨⟨(R u71 Z328 71),Z4108,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1098 u30 30) u150 150),(R u37 (R u7 Z1974 7) 37),Z3375⟩,⟨Z525,(R u121 Z1265 121),(R u37 Z2285 37),Z3773⟩,⟨(R u7 Z719 7),Z1537,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4048 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z905,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z369 71),(R Z4134 u42 42),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1132 7),(R u57 Z2076 57),Z3445⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2358,Z3901⟩,⟨Z768,Z1580,(R (R Z2616 u52 52) u179 179),Z3973⟩⟩,⟨⟨⟨Z178,Z4066,Z178,Z178⟩,Z952,(R u37 Z1880 37),(R u57 Z3112 57)⟩,⟨⟨Z441,Z4160,Z441,Z441⟩,(R u71 Z1175 71),Z2154,Z3545⟩,⟨Z635,(R u92 Z1434 92),Z2395,Z3917⟩,⟨Z796,Z1614,(R (R Z2699 u120 120) u124 124),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z856 65),Z1728,Z2773⟩,⟨⟨(R u7 Z304 7),Z4090,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1046 u5 5),(R u101 Z1934 101),Z3319⟩,⟨Z485,Z1213,Z2253,Z3690⟩,⟨Z690,(R Z1498 u125 125),(R u57 Z2499 57),Z3942⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4034 u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,Z885,Z1791,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u7 Z335 7),(R Z4114 u42 42),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1106,Z2011,Z3384⟩,⟨Z535,(R u121 Z1274 121),(R (R Z2325 u111 111) u125 125),Z3823⟩,⟨(R u7 Z725 7),Z1541,Z2577,Z3961⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4052,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z909,Z1846,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z389 1),Z4140,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1143 7),(R u121 Z2096 121),Z3471⟩,⟨(R u92 Z586 92),(R Z1339 u122 122),Z2366,(R Z3905 u27 27)⟩,⟨Z774,Z1586,Z2633,(R Z3979 u63 63)⟩⟩,⟨⟨⟨Z183,(R Z4070 u42 42),Z183,Z183⟩,Z964,(R u37 (R Z1888 u5 5) 37),Z3166⟩,⟨Z452,(R u56 Z1186 56),(R Z2166 u122 122),Z3612⟩,⟨(R Z646 u69 69),(R (R u92 Z1444 92) u124 124),Z2437,(R Z3922 u42 42)⟩,⟨Z800,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2753,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4019,(R u65 Z33 65),(R u65 Z33 65)⟩,Z868,Z1749,Z2799⟩,⟨⟨(R u7 Z314 7),Z4099,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1060,(R u101 Z1938 101),Z3325⟩,⟨Z493,Z1225,Z2260,Z3745⟩,⟨Z700,Z1529,(R u121 Z2523 121),Z3946⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4038 u27 27),(R u65 Z69 65),(R u65 Z69 65)⟩,Z894,Z1817,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z341 7),Z4120,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1112,(R u56 Z2028 56),Z3390⟩,⟨Z546,(R u121 Z1280 121),Z2339,Z3866⟩,⟨(R u71 Z742 71),Z1545,(R Z2589 u122 122),Z3965⟩⟩,⟨⟨⟨Z157,(R Z4056 u42 42),Z157,Z157⟩,Z917,Z1868,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z401 1),(R Z4146 u63 63),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1149 7),(R u121 Z2109 121),Z3500⟩,⟨Z609,(R u92 Z1421 92),Z2370,Z3909⟩,⟨Z778,Z1591,(R Z2644 u123 123),Z3983⟩⟩,⟨⟨⟨Z189,Z4074,Z189,Z189⟩,Z982,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z464 u42 42),Z1193,Z2170,Z3635⟩,⟨Z653,(R (R Z1468 u30 30) u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3926⟩,⟨Z809,(R Z1656 u128 128),Z2758,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4006,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z840 65),(R u37 (R u1 Z1678 1) 37),(R u56 Z2766 56)⟩,⟨⟨Z285,Z4081,Z285,Z285⟩,(R u92 Z998 92),(R u37 Z1909 37),(R (R Z3209 u122 122) u125 125)⟩,⟨Z476,Z1199,(R (R Z2217 u111 111) u123 123),Z3651⟩,⟨(R (R Z676 u30 30) u142 142),(R Z1473 u157 157),(R (R Z2485 u111 111) u128 128),Z3935⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4024,(R u1 Z38 1),(R u1 Z38 1)⟩,Z877,Z1755,Z2806⟩,⟨⟨(R u71 Z320 71),(R Z4105 u42 42),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1077,(R u37 (R u7 Z1962 7) 37),Z3353⟩,⟨(R Z519 u27 27),(R u57 Z1245 57),Z2276,Z3756⟩,⟨Z705,Z1534,Z2548,Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4043 u27 27),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z902,Z1831,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z365 71),(R Z4131 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1127,Z2050,Z3425⟩,⟨(R (R Z567 u28 28) u140 140),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2351 u42 42),Z3898⟩,⟨Z761,Z1555,Z2607,Z3970⟩⟩,⟨⟨⟨Z162,Z4063,Z162,Z162⟩,Z947,(R u37 Z1875 37),(R u57 Z3013 57)⟩,⟨⟨(R u65 Z430 65),Z4153,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1171 71),Z2148,Z3519⟩,⟨Z629,(R u92 Z1428 92),Z2375,Z3914⟩,⟨Z791,Z1598,Z2683,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),(R u101 (R u65 Z1704 65) 101),Z2770⟩,⟨⟨Z291,Z4087,Z291,Z291⟩,Z1019,(R u37 Z1913 37),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨Z482,Z1203,(R (R Z2222 u111 111) u123 123),Z3668⟩,⟨Z681,(R Z1495 u125 125),(R u57 Z2490 57),Z3939⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4028,(R u1 Z44 1),(R u1 Z44 1)⟩,Z881,Z1765,(R Z2832 u63 63)⟩,⟨⟨(R u71 Z330 71),Z4109,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1102 u30 30) u150 150),(R u101 (R u71 Z1988 71) 101),Z3376⟩,⟨Z526,(R u121 Z1268 121),(R u37 Z2291 37),Z3774⟩,⟨(R u7 Z720 7),Z1538,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4049 u27 27) u63 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z906,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z370 71),(R Z4135 u42 42),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1135 7),(R u57 Z2080 57),Z3446⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u92 Z1325 92),Z2361,Z3902⟩,⟨Z770,Z1581,(R (R Z2618 u52 52) u179 179),Z3974⟩⟩,⟨⟨⟨Z179,Z4067,Z179,Z179⟩,Z954,(R u37 Z1882 37),(R u57 Z3123 57)⟩,⟨⟨Z443,(R Z4161 u63 63),Z443,Z443⟩,Z1177,Z2158,Z3606⟩,⟨Z637,(R u92 Z1437 92),(R Z2406 u63 63),Z3919⟩,⟨Z797,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u37 Z2703 37),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4016 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,Z859,(R Z1734 u42 42),Z2796⟩,⟨⟨(R u7 Z305 7),Z4091,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1050,(R u101 Z1935 101),Z3321⟩,⟨Z486,Z1219,Z2254,Z3691⟩,⟨Z693,(R Z1499 u125 125),(R u57 Z2503 57),(R Z3943 u27 27)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4035 u27 27),(R u65 Z65 65),(R u65 Z65 65)⟩,Z887,Z1799,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u7 Z337 7),(R Z4115 u42 42),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1107,Z2022,Z3385⟩,⟨Z540,(R u121 Z1276 121),Z2329,Z3824⟩,⟨(R u71 Z733 71),Z1542,Z2579,Z3962⟩⟩,⟨⟨⟨Z141,Z4053,Z141,Z141⟩,Z910,Z1864,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z392 1),Z4141,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1145 7),(R u121 Z2100 121),Z3488⟩,⟨(R u92 Z591 92),(R u92 Z1372 92),Z2367,(R Z3906 u27 27)⟩,⟨Z775,Z1588,Z2639,Z3980⟩⟩,⟨⟨⟨Z186,Z4071,Z186,Z186⟩,Z966,(R u101 Z1890 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z454,Z1187,(R Z2167 u122 122),Z3613⟩,⟨(R Z647 u69 69),(R (R u92 Z1445 92) u124 124),Z2444,Z3923⟩,⟨Z802,(R u92 Z1633 92),(R u56 Z2754 56),(R Z3998 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4020,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z869,Z1750,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u7 Z315 7),Z4100,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1072 u69 69) u117 117),(R u101 Z1939 101),Z3327⟩,⟨Z494,(R Z1233 u120 120),Z2262,Z3746⟩,⟨Z701,Z1530,(R u121 Z2529 121),Z3947⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4039 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,Z895,Z1818,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z343 7),Z4122,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1121,Z2029,Z3412⟩,⟨Z547,Z1282,Z2343,Z3868⟩,⟨(R u71 Z745 71),Z1546,(R Z2591 u122 122),Z3966⟩⟩,⟨⟨⟨Z158,Z4057,Z158,Z158⟩,Z924,Z1869,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z415 65),Z4147,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1163 71),Z2112,Z3501⟩,⟨(R Z621 u5 5),(R u92 Z1422 92),Z2371,Z3910⟩,⟨Z780,Z1592,(R Z2645 u123 123),Z3984⟩⟩,⟨⟨⟨Z191,Z4077,Z191,Z191⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z1905,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z467,Z1194,(R (R Z2191 u44 44) u171 171),Z3639⟩,⟨Z663,(R (R Z1469 u30 30) u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3927⟩,⟨Z811,Z1659,Z2760,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4007,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u65 Z843 65),(R u101 (R u65 Z1692 65) 101),(R u56 Z2767 56)⟩,⟨⟨Z287,Z4083,Z287,Z287⟩,(R u92 Z1005 92),(R u37 Z1910 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨Z477,(R u56 Z1200 56),(R (R Z2219 u111 111) u123 123),Z3663⟩,⟨(R (R Z678 u30 30) u142 142),Z1474,(R (R Z2486 u111 111) u128 128),Z3936⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4025 u42 42),(R u1 Z39 1),(R u1 Z39 1)⟩,Z878,Z1756,(R u56 Z2807 56)⟩,⟨⟨(R u71 Z321 71),Z4106,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1083,(R u37 (R u7 Z1971 7) 37),Z3359⟩,⟨Z520,(R u57 Z1253 57),(R u37 Z2278 37),Z3757⟩,⟨(R u7 Z707 7),Z1535,Z2560,Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4044 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z903,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z367 71),(R Z4132 u42 42),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1128,(R Z2060 u120 120),Z3427⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2354 u42 42),Z3899⟩,⟨Z764,Z1556,Z2613,(R Z3971 u42 42)⟩⟩,⟨⟨⟨Z163,(R Z4064 u63 63),Z163,Z163⟩,Z948,(R u37 Z1876 37),(R u57 Z3110 57)⟩,⟨⟨Z436,Z4156,Z436,Z436⟩,(R u71 Z1172 71),Z2150,Z3521⟩,⟨Z631,(R u92 Z1431 92),Z2383,Z3915⟩,⟨Z794,Z1603,Z2689,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4011,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z851 65),Z1712,Z2771⟩,⟨⟨Z293,Z4088,Z293,Z293⟩,Z1025,(R u101 Z1932 101),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨Z483,Z1209,Z2250,Z3670⟩,⟨Z682,(R Z1496 u125 125),(R u57 Z2493 57),Z3940⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4032,(R u1 Z45 1),(R u1 Z45 1)⟩,Z882,Z1773,Z2850⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4112,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1103,(R u101 (R u71 Z1997 71) 101),Z3380⟩,⟨Z529,(R u121 Z1270 121),(R u101 Z2311 101),Z3820⟩,⟨(R u7 Z722 7),Z1539,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3959 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4050,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z907,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z2925 57)⟩,⟨⟨Z386,(R Z4138 u42 42),Z386,Z386⟩,(R u7 Z1137 7),(R Z2086 u42 42),Z3449⟩,⟨Z573,(R u92 Z1326 92),Z2362,Z3903⟩,⟨Z771,Z1582,(R (R Z2619 u52 52) u179 179),Z3975⟩⟩,⟨⟨⟨Z180,Z4068,Z180,Z180⟩,Z958,(R u37 Z1883 37),(R u57 Z3124 57)⟩,⟨⟨Z446,(R Z4167 u63 63),Z446,Z446⟩,Z1182,Z2161,Z3609⟩,⟨Z641,(R (R u92 Z1442 92) u124 124),(R Z2408 u63 63),Z3920⟩,⟨Z798,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u37 Z2706 37),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4017 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,Z864,Z1735,Z2797⟩,⟨⟨(R u7 Z306 7),Z4092,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1051,(R u101 Z1936 101),Z3322⟩,⟨Z487,Z1220,Z2256,Z3696⟩,⟨Z694,Z1527,Z2511,Z3944⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4036 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,Z891,Z1813,(R u56 Z2863 56)⟩,⟨⟨(R u7 Z339 7),Z4116,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1108,(R u56 Z2023 56),Z3386⟩,⟨Z541,(R u121 Z1277 121),Z2332,Z3825⟩,⟨(R u71 Z736 71),Z1543,Z2586,(R Z3963 u27 27)⟩⟩,⟨⟨⟨Z155,Z4054,Z155,Z155⟩,Z911,Z1865,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u1 Z396 1),Z4142,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1146 7),(R u121 Z2102 121),Z3489⟩,⟨Z594,(R u92 Z1373 92),Z2368,Z3907⟩,⟨Z776,Z1589,(R Z2641 u123 123),Z3981⟩⟩,⟨⟨⟨Z187,Z4072,Z187,Z187⟩,Z968,(R u101 Z1891 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z457,(R u56 Z1189 56),(R Z2168 u122 122),Z3632⟩,⟨(R Z651 u69 69),(R (R u92 Z1446 92) u124 124),Z2450,Z3924⟩,⟨Z803,(R u92 Z1638 92),(R u56 Z2755 56),Z3999⟩⟩⟩,⟨⟨⟨⟨Z35,Z4021,Z35,Z35⟩,Z873,Z1752,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨(R u7 Z316 7),(R Z4101 u63 63),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1073 u69 69) u117 117),(R u101 Z1940 101),Z3328⟩,⟨Z497,Z1235,Z2264,Z3749⟩,⟨Z702,Z1531,(R Z2537 u117 117),Z3948⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4040 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,Z897,Z1819,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z344 7),Z4128,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1123,(R u56 Z2031 56),Z3417⟩,⟨Z548,Z1288,Z2344,Z3895⟩,⟨(R u71 Z748 71),Z1550,(R Z2592 u122 122),Z3967⟩⟩,⟨⟨⟨Z159,Z4058,Z159,Z159⟩,(R Z938 u27 27),Z1870,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z418 65),Z4148,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1165 71),Z2144,Z3505⟩,⟨(R Z625 u5 5),(R u92 Z1423 92),Z2372,Z3911⟩,⟨Z785,Z1594,(R Z2646 u123 123),Z3985⟩⟩,⟨⟨⟨Z192,(R Z4078 u63 63),Z192,Z192⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 Z1906 37),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z470,(R u56 Z1195 56),(R (R Z2193 u44 44) u171 171),Z3641⟩,⟨Z665,(R (R Z1470 u30 30) u157 157),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3928⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),Z2762,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4008 u42 42),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z845 65),(R u101 (R u65 Z1698 65) 101),(R u56 Z2768 56)⟩,⟨⟨Z288,(R Z4085 u42 42),Z288,Z288⟩,(R u92 Z1010 92),(R u37 Z1911 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z479,(R u56 Z1201 56),(R Z2220 u123 123),Z3665⟩,⟨Z679,Z1487,(R Z2487 u128 128),(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4026,(R u1 Z40 1),(R u1 Z40 1)⟩,Z879,Z1758,(R u56 Z2810 56)⟩,⟨⟨(R u71 Z327 71),Z4107,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1097 u30 30) u150 150),(R u37 (R u7 Z1973 7) 37),Z3373⟩,⟨Z522,(R u57 Z1254 57),(R u37 Z2281 37),Z3769⟩,⟨(R u7 Z713 7),Z1536,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4045 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z904,(R (R Z1841 u52 52) u164 164),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z368 71),(R Z4133 u42 42),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1129,Z2064,Z3443⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1313 u30 30) u58 58) u154 154),Z2356,Z3900⟩,⟨Z765,(R (R Z1579 u27 27) u63 63),(R (R Z2615 u52 52) u179 179),Z3972⟩⟩,⟨⟨⟨Z164,Z4065,Z164,Z164⟩,Z950,(R u37 Z1879 37),(R u57 Z3111 57)⟩,⟨⟨Z440,(R Z4157 u63 63),Z440,Z440⟩,(R u71 Z1174 71),Z2152,Z3524⟩,⟨Z632,(R u92 Z1432 92),Z2389,Z3916⟩,⟨Z795,Z1606,(R (R Z2698 u120 120) u124 124),(R Z3990 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4012,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z853 65),Z1724,Z2772⟩,⟨⟨(R Z296 u69 69),Z4089,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1032,(R u101 Z1933 101),Z3317⟩,⟨Z484,Z1210,Z2251,Z3689⟩,⟨Z686,(R Z1497 u125 125),(R u57 Z2497 57),Z3941⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4033 u63 63),(R u65 Z63 65),(R u65 Z63 65)⟩,Z884,Z1788,(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z334,(R Z4113 u63 63),Z334,Z334⟩,Z1105,(R u101 (R u71 Z2000 71) 101),Z3382⟩,⟨Z531,(R u121 Z1271 121),(R u101 Z2320 101),Z3821⟩,⟨(R u7 Z723 7),Z1540,Z2573,Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4051,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z908,Z1845,(R u57 Z2926 57)⟩,⟨⟨Z387,(R (R Z4139 u42 42) u63 63),Z387,Z387⟩,(R u7 Z1139 7),(R u121 Z2093 121),Z3469⟩,⟨(R u92 Z582 92),(R u92 Z1328 92),Z2365,Z3904⟩,⟨Z772,Z1583,Z2621,Z3978⟩⟩,⟨⟨⟨Z182,Z4069,Z182,Z182⟩,Z961,(R u37 Z1885 37),Z3158⟩,⟨Z451,Z1184,(R Z2164 u122 122),Z3610⟩,⟨Z644,(R (R u92 Z1443 92) u124 124),Z2435,(R Z3921 u42 42)⟩,⟨Z799,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2719 37),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4018,(R u65 Z32 65),(R u65 Z32 65)⟩,Z866,(R Z1737 u42 42),Z2798⟩,⟨⟨(R u7 Z311 7),Z4093,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1054,(R u101 Z1937 101),Z3324⟩,⟨Z490,Z1222,Z2258,Z3706⟩,⟨Z699,Z1528,(R u121 Z2516 121),Z3945⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4037 u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,Z892,Z1814,(R u56 Z2875 56)⟩,⟨⟨(R u7 Z340 7),Z4118,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1109,(R u56 Z2025 56),Z3388⟩,⟨Z544,(R u121 Z1279 121),Z2333,Z3854⟩,⟨(R u71 Z739 71),Z1544,(R Z2588 u122 122),Z3964⟩⟩,⟨⟨⟨Z156,Z4055,Z156,Z156⟩,Z913,Z1867,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z398 1),Z4145,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1148 7),(R u121 Z2106 121),Z3491⟩,⟨Z599,(R Z1393 u123 123),Z2369,Z3908⟩,⟨Z777,Z1590,(R Z2642 u123 123),(R Z3982 u27 27)⟩⟩,⟨⟨⟨Z188,Z4073,Z188,Z188⟩,Z970,(R u101 Z1898 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z462 u42 42),(R u56 Z1191 56),(R Z2169 u122 122),Z3633⟩,⟨Z652,Z1447,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3925⟩,⟨Z804,(R u92 Z1649 92),(R u56 Z2757 56),(R Z4000 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4022,(R u1 Z36 1),(R u1 Z36 1)⟩,Z875,Z1753,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4102 u63 63),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1075 u69 69) u117 117),(R u101 Z1941 101),Z3351⟩,⟨Z500,(R u57 Z1242 57),(R Z2274 u124 124),Z3752⟩,⟨Z703,Z1532,Z2541,Z3949⟩⟩,⟨⟨⟨Z87,(R (R Z4041 u27 27) u42 42),Z87,Z87⟩,Z899,Z1822,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z362 71),Z4129,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1124,Z2033,Z3420⟩,⟨Z551,Z1296,Z2345,Z3896⟩,⟨Z758,Z1552,(R Z2593 u122 122),Z3968⟩⟩,⟨⟨⟨Z160,Z4059,Z160,Z160⟩,(R Z943 u27 27),(R u37 Z1873 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u65 Z421 65),Z4151,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1167 71),Z2145,Z3506⟩,⟨Z626,(R u92 Z1425 92),Z2373,Z3912⟩,⟨Z787,Z1595,Z2676,Z3986⟩⟩,⟨⟨⟨Z261,Z4079,Z261,Z261⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 Z1907 37),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z472,Z1196,(R (R Z2194 u44 44) u171 171),Z3644⟩,⟨(R (R Z673 u30 30) u142 142),(R (R Z1471 u30 30) u157 157),(R (R Z2482 u111 111) u128 128),Z3929⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1672 1) 37),(R u56 Z2764 56),Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
