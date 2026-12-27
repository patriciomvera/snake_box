import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3959857203) (lf 531485236082262086) (lf 126455917625396)) (node (lf 12013756563) (lf 105015911309487) (lf 1859795) (lf 123158724870216)) (node (lf 2214846487) (lf 14027432133) (lf 3195205) (lf 2214846487)) (node (lf 127005875364007) (lf 9150593986187843141784) (lf 136349643374616) (lf 127005875364007))) (node (node (lf 1237127) (lf 12148162724) (lf 136904835899561) (lf 136351656640566)) (node (lf 12147990677) (lf 565315) (lf 8389615723) (lf 2080975)) (node (lf 35736342700049) (lf 62128917192777) (lf 3285391) (lf 35736342700049)) (node (lf 10994520702001000833058) (lf 15101304989) (lf 15302099044) (lf 10994520702001000833058))) (node (node (lf 112711552966797) (lf 104465886920854) (lf 68727060930637) (lf 17047175226)) (node (lf 7896026205551489900678) (lf 1026932878649893058) (lf 17114710206) (lf 136354743648356)) (node (lf 123705863905425) (lf 14698569875) (lf 12885426183) (lf 123705863905425)) (node (lf 4228243495) (lf 53332622835744) (lf 123156577386536) (lf 4228243495))) (node (node (lf 10805715085) (lf 4362510381) (lf 131407076245678) (lf 647235)) (node (lf 120407194837147) (lf 8560262142083443769540) (lf 3293455) (lf 120407194837147)) (node (lf 99517413531813) (lf 972895731106496662) (lf 16644104312) (lf 99517413531813)) (node (lf 62126769446957) (lf 59380406698052) (lf 126455380754476) (lf 62126769446957)))) (node (node (node (lf 1409359877) (lf 3691405331) (lf 128108608643239) (lf 17047126068)) (node (lf 29138736029701) (lf 140200551866527) (lf 8121147479) (lf 136352864600136)) (node (lf 6375596055) (lf 13758931085) (lf 3227975) (lf 6375596055)) (node (lf 1384489) (lf 1810525) (lf 11544002604) (lf 1384489))) (node (node (lf 22541666164741) (lf 12148048020) (lf 1049465172316979368) (lf 12482797626)) (node (lf 47830836387863) (lf 1614019) (lf 8389615709) (lf 14362214486)) (node (lf 88521357631641) (lf 101553310987325458780586000) (lf 3219847) (lf 88521357631641)) (node (lf 3288703013) (lf 16980353229) (lf 16912711804) (lf 3288703013))) (node (node (lf 647199) (lf 4228341787) (lf 139104127590605) (lf 12885549120)) (node (lf 17593863946260) (lf 98531217821735768159698950) (lf 3252619) (lf 136354877866086)) (node (lf 8265006124671624741008) (lf 120960776290452) (lf 1597575) (lf 8265006124671624741008)) (node (lf 12819243183) (lf 123709823778976) (lf 138549740404776) (lf 12819243183))) (node (node (lf 11879587985) (lf 1564735) (lf 62129789599792) (lf 15033983072)) (node (lf 837756402579759250) (lf 647245) (lf 3178785) (lf 837756402579759250)) (node (lf 125355869667493) (lf 14564384969) (lf 10470227992) (lf 125355869667493)) (node (lf 91880723694654925561987088) (lf 130307497681093) (lf 17047060524) (lf 91880723694654925561987088)))) (node (node (node (lf 4630683653) (lf 12550856883) (lf 1071984270166999206) (lf 13087719478)) (node (lf 99516071190675) (lf 35738289045536) (lf 7986667575) (lf 15301640271)) (node (lf 12819112095) (lf 778319) (lf 3342667) (lf 12819112095)) (node (lf 26391030824968) (lf 15101305051) (lf 12886179904) (lf 26391030824968))) (node (node (lf 40134926016521) (lf 531458844581576726) (lf 62129722712165) (lf 13893058618)) (node (lf 118207768879251) (lf 1613893) (lf 2072796) (lf 125359358771296)) (node (lf 123708011454623) (lf 1008921229322190992) (lf 11275395112) (lf 123708011454623)) (node (lf 97318390243469) (lf 9298167940976811278492) (lf 100066832859176) (lf 97318390243469))) (node (node (lf 1302663) (lf 104466155389082) (lf 130307430383788) (lf 125357211287616)) (node (lf 88520954929301) (lf 1646665) (lf 3350935) (lf 16912449648)) (node (lf 55528088969251) (lf 1761367) (lf 1695879) (lf 55528088969251)) (node (lf 16040452267) (lf 6913040483) (lf 102266124582956) (lf 16040452267))) (node (node (lf 5570207763) (lf 106115691405487) (lf 974899) (lf 1597552)) (node (lf 121506572230805) (lf 1679555) (lf 3195179) (lf 121506572230805)) (node (lf 56628540153895) (lf 136903762043033) (lf 102264782405656) (lf 56628540153895)) (node (lf 106114751783081) (lf 1062977070778040516) (lf 12080144436) (lf 106114751783081)))) (node (node (node (lf 188423) (lf 1482805) (lf 128108608659625) (lf 117659958689846)) (node (lf 12147925139) (lf 106115624206496) (lf 2040024) (lf 16644694136)) (node (lf 855771900802187414) (lf 1958095) (lf 3244383) (lf 855771900802187414)) (node (lf 8560081976655523119240) (lf 14832853149) (lf 1278031) (lf 8560081976655523119240))) (node (node (lf 110512261177481) (lf 855784546461073558) (lf 68726792478765) (lf 126456320278586)) (node (lf 118209782145171) (lf 11953940561512599404548) (lf 2089198) (lf 138553498501216)) (node (lf 106113677893777) (lf 1761491) (lf 12214255623) (lf 106113677893777)) (node (lf 1062946280693858444) (lf 1843297) (lf 109962437656616) (lf 1062946280693858444))) (node (node (lf 3288473609) (lf 8389140539) (lf 62129856929839) (lf 138551351017536)) (node (lf 972861642219094152) (lf 40136872591368) (lf 3162383) (lf 17047715964)) (node (lf 55528894308389) (lf 531472590289027094) (lf 15301927012) (lf 55528894308389)) (node (lf 62125695688749) (lf 6913024035) (lf 11543371820) (lf 62125695688749))) (node (node (lf 12013707411) (lf 106115691372703) (lf 811091) (lf 16913031292)) (node (lf 990879889489084556) (lf 5436448837) (lf 3244351) (lf 990879889489084556)) (node (lf 88859811120685952352403462) (lf 16711885001) (lf 10201194520) (lf 88859811120685952352403462)) (node (lf 106114751733905) (lf 1062977070777794724) (lf 13893009460) (lf 106114751733905))))) (node (node (node (node (lf 1204359) (lf 3557187603) (lf 531485236082262054) (lf 12080513076)) (node (lf 7748434236364146507923) (lf 105015911309471) (lf 1728691) (lf 125357748158536)) (node (lf 4228128799) (lf 14027432077) (lf 3227973) (lf 4228128799)) (node (lf 819750800968704134) (lf 6376104027) (lf 138548666662936) (lf 819750800968704134))) (node (node (lf 1368199) (lf 12148162708) (lf 128108474212521) (lf 138550679928886)) (node (lf 1237015) (lf 581699) (lf 8389615707) (lf 123159664394326)) (node (lf 53328528744465) (lf 53331750363153) (lf 3342703) (lf 53328528744465)) (node (lf 102816082665643) (lf 139103322218701) (lf 15436316774) (lf 102816082665643))) (node (node (lf 112161729937549) (lf 855784546461073558) (lf 68727060930605) (lf 12885450816)) (node (lf 7896026205551422750854) (lf 1630279) (lf 3162371) (lf 138553766936676)) (node (lf 123708011454617) (lf 14564352197) (lf 12886007872) (lf 123708011454617)) (node (lf 7449468967) (lf 53332488618016) (lf 126455112319016) (lf 7449468967))) (node (node (lf 14026940557) (lf 8389140533) (lf 62129789829200) (lf 1597519)) (node (lf 102814874558611) (lf 8560226109437932765320) (lf 3326223) (lf 102814874558611)) (node (lf 125905692598437) (lf 118761685827734) (lf 16912449543) (lf 125905692598437)) (node (lf 62125695672337) (lf 59380406698020) (lf 11543642156) (lf 62125695672337)))) (node (node (node (lf 2483101701) (lf 12282405043) (lf 131407277777095) (lf 102266795671606)) (node (lf 1243006692703223812) (lf 140200551833775) (lf 8121147447) (lf 138551887888456)) (node (lf 6375858207) (lf 15906611405) (lf 3342663) (lf 6375858207)) (node (lf 26391030841380) (lf 68725987057755) (lf 12080873524) (lf 26391030841380))) (node (node (lf 40134925950981) (lf 1499191) (lf 1117020815994978472) (lf 13087752250)) (node (lf 47832447000599) (lf 1630403) (lf 68727664902236) (lf 136353804124246)) (node (lf 106113677910173) (lf 123709085556937) (lf 10201653272) (lf 106113677910173)) (node (lf 7315267629) (lf 14832738461) (lf 2080924) (lf 7315267629))) (node (node (lf 647215) (lf 4501284809600976371738) (lf 139104127590573) (lf 13893107776)) (node (lf 13745371906056) (lf 127008023060679) (lf 3260675) (lf 138553901154406)) (node (lf 2617548835) (lf 118761350267028) (lf 13422878792) (lf 2617548835)) (node (lf 16040468655) (lf 123709555343520) (lf 17047027752) (lf 16040468655))) (node (node (lf 14027071633) (lf 35738356244535) (lf 62129655382064) (lf 15301640259)) (node (lf 981886983952621714) (lf 745551) (lf 3211559) (lf 981886983952621714)) (node (lf 1368103) (lf 16711885015) (lf 92369177608216) (lf 1368103)) (node (lf 91882494649641645491191824) (lf 130307766132933) (lf 100067638165556) (lf 91882494649641645491191824)))) (node (node (node (lf 4630814725) (lf 12282388627) (lf 1044962122311188646) (lf 109963377180726)) (node (lf 10268876947) (lf 106115624206496) (lf 2039929) (lf 917583)) (node (lf 10671579287) (lf 909391) (lf 3244369) (lf 10671579287)) (node (lf 97318121824421) (lf 139103322218715) (lf 1278019) (lf 97318121824421))) (node (node (lf 40134926082057) (lf 531454995955236886) (lf 68727060930667) (lf 117660227125306)) (node (lf 100615985504407) (lf 55530505183301) (lf 16980476124) (lf 126458870415456)) (node (lf 88521223381137) (lf 1728595) (lf 11543830572) (lf 88521223381137)) (node (lf 130304007577765) (lf 53332690034775) (lf 102265856147496) (lf 130304007577765))) (node (node (lf 1433735) (lf 102816283967642) (lf 138554371571884) (lf 126456722931776)) (node (lf 720660063086346376) (lf 40136939708425) (lf 3178761) (lf 2080880)) (node (lf 55528357404707) (lf 65427317907479) (lf 14362402902) (lf 55528357404707)) (node (lf 16040452263) (lf 7181475939) (lf 105564659515436) (lf 16040452263))) (node (node (lf 3025491222364862709779) (lf 106115691405471) (lf 1007715) (lf 16643981379)) (node (lf 720662262378037388) (lf 1794253) (lf 3178801) (lf 720662262378037388)) (node (lf 56628540137507) (lf 15101272265) (lf 105563317338136) (lf 56628540137507)) (node (lf 106114751766697) (lf 1062977070778040484) (lf 13087703092) (lf 106114751766697)))) (node (node (node (lf 319495) (lf 3557072917) (lf 136904835915977) (lf 123157516910646)) (node (lf 99516339658901) (lf 106115624206496) (lf 16712007896) (lf 16912449615)) (node (lf 1318945) (lf 1712209) (lf 3318163) (lf 1318945)) (node (lf 1044928033423917192) (lf 139103053766813) (lf 1695900) (lf 1044928033423917192))) (node (node (lf 110512261243017) (lf 104465887019174) (lf 68727060930661) (lf 12483166266)) (node (lf 118209782210711) (lf 13758963909) (lf 17114710206) (lf 17047486560)) (node (lf 123705863938193) (lf 1794259) (lf 12214919222) (lf 123705863938193)) (node (lf 3288719399) (lf 53332690051105) (lf 11274936360) (lf 3288719399))) (node (node (lf 5435957257) (lf 3959857197) (lf 62129856897071) (lf 17047224384)) (node (lf 972865490711117960) (lf 43985364631560) (lf 3211535) (lf 972865490711117960)) (node (lf 55528894341157) (lf 531476438915268630) (lf 15436144742) (lf 55528894341157)) (node (lf 62125695688745) (lf 15504023779) (lf 13892943916) (lf 62125695688745))) (node (node (lf 14161191059) (lf 140200686117047) (lf 811059) (lf 2080963)) (node (lf 990878240020267148) (lf 6241755205) (lf 3277119) (lf 990878240020267148)) (node (lf 100617059377319) (lf 14564270233) (lf 117657945423896) (lf 100617059377319)) (node (lf 797232803100295312) (lf 1892455) (lf 117659824472116) (lf 797232803100295312))))) (node (node (node (node (lf 1597587) (lf 3959873587) (lf 531481387455791142) (lf 136351522422836)) (node (lf 1220629) (lf 140200551866551) (lf 15168323762) (lf 126457259802696)) (node (lf 6375612447) (lf 14832738501) (lf 3342661) (lf 6375612447)) (node (lf 1035923583082487942) (lf 14832853147) (lf 17046896664) (lf 1035923583082487942))) (node (node (lf 1630343) (lf 99517749035156) (lf 136904835670185) (lf 17047142454)) (node (lf 30238247673875) (lf 680003) (lf 8389615675) (lf 125358687682646)) (node (lf 53330676293657) (lf 62127843385361) (lf 3252619) (lf 53330676293657)) (node (lf 11678351531) (lf 123709890863261) (lf 1278064) (lf 11678351531))) (node (node (lf 647185) (lf 1531963) (lf 68726792429613) (lf 13087801408)) (node (lf 1253401) (lf 56630687899719) (lf 3195139) (lf 17047519332)) (node (lf 123708011454609) (lf 14832836757) (lf 1597447) (lf 123708011454609)) (node (lf 7449600047) (lf 123709823844560) (lf 11275206696) (lf 7449600047))) (node (node (lf 11879456905) (lf 8389140525) (lf 62129789829168) (lf 14362001475)) (node (lf 120407060603027) (lf 8560262138234951729288) (lf 3178773) (lf 120407060603027)) (node (lf 125906229469349) (lf 118211594469526) (lf 16912539772) (lf 125906229469349)) (node (lf 62126769446953) (lf 55531914428452) (lf 136350985551916) (lf 62126769446953)))) (node (node (node (lf 4630585349) (lf 12550840499) (lf 131407277777063) (lf 105565330604086)) (node (lf 1243022085866012676) (lf 1581121) (lf 7986798679) (lf 17047289928)) (node (lf 10805829787) (lf 663631) (lf 3195211) (lf 10805829787)) (node (lf 22542538801160) (lf 68725987057741) (lf 12215091254) (lf 22542538801160))) (node (node (lf 22541666230281) (lf 279253416822489110) (lf 4501501009324950700074) (lf 109963645616186)) (node (lf 47832446984211) (lf 1728707) (lf 16980476124) (lf 138552827412566)) (node (lf 106113677910169) (lf 123709085524113) (lf 1277959) (lf 106113677910169)) (node (lf 7315234853) (lf 16980353181) (lf 94569274638376) (lf 7315234853))) (node (node (lf 9961593105864873607174) (lf 104466155454634) (lf 130307497500845) (lf 117660629778496)) (node (lf 17593863946248) (lf 7896134315035445444742) (lf 3293443) (lf 17047535718)) (node (lf 1351717) (lf 120960373522580) (lf 647175) (lf 1351717)) (node (lf 11745452199) (lf 1013430876934635680) (lf 98967589650476) (lf 11745452199))) (node (node (lf 1543675923) (lf 11732417495893935505438) (lf 1007735) (lf 15302418532)) (node (lf 88521223397525) (lf 876623) (lf 3309863) (lf 88521223397525)) (node (lf 30239321546787) (lf 14564384921) (lf 98966247473176) (lf 30239321546787)) (node (lf 97318524526761) (lf 128108474179749) (lf 102266661453876) (lf 97318524526761)))) (node (node (node (lf 1105927) (lf 12550824083) (lf 136904835916005) (lf 12214460470)) (node (lf 99516339626131) (lf 12953567408) (lf 16712007896) (lf 1695856)) (node (lf 12819095707) (lf 1712335) (lf 3195229) (lf 12819095707)) (node (lf 792726454291169416) (lf 123709890977949) (lf 1597596) (lf 792726454291169416))) (node (node (lf 79791760605864921497911300) (lf 531458844581478422) (lf 68726792478821) (lf 123157785346106)) (node (lf 118208171548823) (lf 55530236715013) (lf 16980476124) (lf 15033303136)) (node (lf 106113677893785) (lf 6107619411) (lf 12080021511) (lf 106113677893785)) (node (lf 792728653582860428) (lf 53332690001951) (lf 105564391079976) (lf 792728653582860428))) (node (node (lf 927837191354318982) (lf 4362559541) (lf 1957999) (lf 12885819456)) (node (lf 7969714099905612644488) (lf 44535120437257) (lf 3211529) (lf 138555109113976)) (node (lf 29140078370853) (lf 531476438915366982) (lf 15033491552) (lf 29140078370853)) (node (lf 16040583343) (lf 6778806307) (lf 13087637548) (lf 16040583343))) (node (node (lf 10134659219) (lf 140200686117051) (lf 1007699) (lf 16644595832)) (node (lf 8117288054694580748428) (lf 1794243) (lf 3211569) (lf 8117288054694580748428)) (node (lf 56628540203047) (lf 16711950553) (lf 10201096216) (lf 56628540203047)) (node (lf 97318390276241) (lf 1044961022799544484) (lf 109963242962996) (lf 97318390276241)))) (node (node (node (lf 581639) (lf 29140413874196) (lf 136904835915945) (lf 126456051843126)) (node (lf 10537345173) (lf 12953452704) (lf 16712007896) (lf 16913129596)) (node (lf 35736342749209) (lf 53331750395977) (lf 3162479) (lf 35736342749209)) (node (lf 1044931881915941000) (lf 15101305037) (lf 14362574934) (lf 1044931881915941000))) (node (node (lf 756688309946753158) (lf 104465887019158) (lf 62129722662989) (lf 136351925076026)) (node (lf 6715326495144419672198) (lf 15369576645) (lf 2089150) (lf 126459138850916)) (node (lf 123708011454621) (lf 1728659) (lf 12482723847) (lf 123708011454621)) (node (lf 4228259887) (lf 53332555735073) (lf 13892911144) (lf 4228259887))) (node (node (lf 5436088337) (lf 8389091381) (lf 13503516619794991923246) (lf 13422362691)) (node (lf 1269787) (lf 43985364615176) (lf 3244303) (lf 1269787)) (node (lf 55528357404677) (lf 118761685926086) (lf 917511) (lf 55528357404677)) (node (lf 35737416605737) (lf 126459139875010) (lf 117659287601196) (lf 35737416605737))) (node (node (lf 10403111059) (lf 140200686117039) (lf 679987) (lf 13422420040)) (node (lf 990879889489035404) (lf 7315497029) (lf 3350935) (lf 990879889489035404)) (node (lf 127005338443943) (lf 16711884953) (lf 126454038577176) (lf 127005338443943)) (node (lf 1466419) (lf 56631493189671) (lf 123157382692916) (lf 1466419))))) (node (node (node (node (lf 13020315782) (lf 3691405347) (lf 531485236082032678) (lf 138550545711156)) (node (lf 29138736029715) (lf 140200551866543) (lf 8121147495) (lf 13422690376)) (node (lf 4228112407) (lf 15906480325) (lf 3211591) (lf 4228112407)) (node (lf 1035927981531652230) (lf 120960977617050) (lf 11275567144) (lf 1035927981531652230))) (node (node (lf 1122313) (lf 99517749035156) (lf 1117020816129425608) (lf 105565599039546)) (node (lf 30238650343447) (lf 811075) (lf 2072701) (lf 126458199326806)) (node (lf 10625612834976808763408) (lf 62128917192721) (lf 3187075) (lf 10625612834976808763408)) (node (lf 1417261) (lf 139103322218653) (lf 16644276344) (lf 1417261))) (node (node (lf 385055) (lf 4228341803) (lf 68726792233005) (lf 109964048269376)) (node (lf 18143619768329) (lf 98531217785703672605851654) (lf 3227907) (lf 15435956326)) (node (lf 8265006124671624773776) (lf 120960776290500) (lf 1105987) (lf 8265006124671624773776)) (node (lf 11879702695) (lf 123709823844512) (lf 136350717116456) (lf 11879702695))) (node (node (lf 14026940553) (lf 8389042221) (lf 508967238280806448) (lf 14362894422)) (node (lf 120409073885339) (lf 8560262142083443769480) (lf 3277077) (lf 120409073885339)) (node (lf 125906229502117) (lf 15101272279) (lf 2080903) (lf 125906229502117)) (node (lf 62125695639569) (lf 59380406452260) (lf 138550008840236) (lf 62125695639569)))) (node (node (node (lf 2483200005) (lf 12148170899) (lf 1071984270166999238) (lf 12214362166)) (node (lf 86321931657363) (lf 4362592289) (lf 7986798647) (lf 14362001487)) (node (lf 10805829783) (lf 647239) (lf 3244363) (lf 10805829783)) (node (lf 26391030841352) (lf 1567320846287716428) (lf 12483526714) (lf 26391030841352))) (node (node (lf 40133852274697) (lf 531458844581576742) (lf 1941613) (lf 12482895930)) (node (lf 100615582834835) (lf 1859779) (lf 2072812) (lf 17047404630)) (node (lf 123705863954585) (lf 941365585509941392) (lf 1278087) (lf 123705863954585)) (node (lf 130303739125925) (lf 139103053652125) (lf 98967321215016) (lf 130303739125925))) (node (node (lf 1187975) (lf 104466155454618) (lf 139104127393965) (lf 123158187999296)) (node (lf 17593863929864) (lf 8486430125394151096454) (lf 3326211) (lf 16643981424)) (node (lf 29139809902627) (lf 120960776175764) (lf 1105999) (lf 29139809902627)) (node (lf 12819226795) (lf 1859683) (lf 100067101294636) (lf 12819226795))) (node (node (lf 3422724115) (lf 106115691405495) (lf 974947) (lf 917571)) (node (lf 86322065875085) (lf 12175328519692063703106) (lf 3326247) (lf 86322065875085)) (node (lf 30239724216359) (lf 123709622509769) (lf 100065759117336) (lf 30239724216359)) (node (lf 106114751783085) (lf 130307497435301) (lf 105565196386356) (lf 106114751783085)))) (node (node (node (lf 73735) (lf 837769598330101906) (lf 128108608659657) (lf 13893025846)) (node (lf 10537312403) (lf 12953567392) (lf 2040040) (lf 16643981391)) (node (lf 12819095703) (lf 1695943) (lf 3211615) (lf 12819095703)) (node (lf 1044931881915957412) (lf 16980353243) (lf 13423050824) (lf 1044931881915957412))) (node (node (lf 92919001391241) (lf 105015642742935) (lf 59930565189677) (lf 125356808634426)) (node (lf 118209782161559) (lf 11953832472922519257092) (lf 16980476124) (lf 136354475212896)) (node (lf 123705863938201) (lf 5839151123) (lf 12080701492) (lf 123705863938201)) (node (lf 1062946280693907620) (lf 12913148743045081579550) (lf 13087604776) (lf 1062946280693907620))) (node (node (lf 2214731785) (lf 4362559533) (lf 62129856929895) (lf 136352327729216)) (node (lf 972865490711134356) (lf 43985364631620) (lf 3326217) (lf 17047683192)) (node (lf 55528357437477) (lf 531476438915366934) (lf 15301640199) (lf 55528357437477)) (node (lf 1450033) (lf 7181492323) (lf 109962706092076) (lf 1450033))) (node (node (lf 10403094675) (lf 106115691372719) (lf 1007667) (lf 16912449603)) (node (lf 990879889489084564) (lf 119860593524930) (lf 3309873) (lf 990879889489084564)) (node (lf 88859811084653856798556166) (lf 15101272217) (lf 13087473688) (lf 88859811084653856798556166)) (node (lf 106114751766673) (lf 1062975421309026468) (lf 12080242740) (lf 106114751766673)))) (node (node (node (lf 1122439) (lf 99517816152213) (lf 128108608430249) (lf 12214730806)) (node (lf 12147957909) (lf 1597507) (lf 16712007896) (lf 2080847)) (node (lf 53328528793625) (lf 62128917192781) (lf 3211631) (lf 53328528793625)) (node (lf 1400875) (lf 16980386013) (lf 15033663584) (lf 1400875))) (node (node (lf 95118293082253) (lf 100617260679318) (lf 62129722662957) (lf 138550948364346)) (node (lf 7895918115861830975622) (lf 15369609413) (lf 17114710206) (lf 15301738596)) (node (lf 106113677861009) (lf 14430134419) (lf 12483354682) (lf 106113677861009)) (node (lf 7449485359) (lf 53332622934096) (lf 117659019165736) (lf 7449485359))) (node (node (lf 5436219409) (lf 8389091373) (lf 140203773452463) (lf 13423370312)) (node (lf 102815008792731) (lf 114912455614661) (lf 3260687) (lf 102815008792731)) (node (lf 55528894275589) (lf 118761685926038) (lf 1106032) (lf 55528894275589)) (node (lf 62125695672361) (lf 1876069) (lf 123156845821996) (lf 62125695672361))) (node (node (lf 12013723795) (lf 140200686117023) (lf 549504032302579762) (lf 117661166649416)) (node (lf 1302559) (lf 7315628109) (lf 3178821) (lf 1302559)) (node (lf 127005875314855) (lf 136903761928345) (lf 10201464856) (lf 127005875314855)) (node (lf 3691421747) (lf 61029808136231) (lf 125356405981236) (lf 3691421747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8c236dc2bd068d 0x100a36ec35708fa 0xbda36fc17508b6 0xd62370c39b075e) (w 0xa62371c4910156 0x149c27946e5827a 0xe7c25644f389b2 0x131c292850e8dcf)) (q (w 0xbda374c00105de 0x131a375c3970752 0x136a263c0010992 0x402684c50a52) (w 0x1bb61a084848993 0x88a377c37d0931 0xce41b246f1810a 0x4c40a280548de7))) (q (q (w 0x13426884e28deb 0x8ca271c50b09a3 0x1bde247840308f6 0x134a37cc0a1044d) (w 0x13401a84d90a4e 0x1bf60a6819c8df7 0x1bfe049833d0691 0xd72380c27b0979)) (q (w 0x10bc25747038672 0x1c1e19c835e8e0b 0x1c2610780990445 0x125a24dc37d0935) (w 0xe7c1a4470b882a 0x1c3e13484bc8e1b 0x12c2388c3ad0961 0xe841a446eb8dd6)))) (q (q (q (w 0x136c294850c8e27 0x12c238ac04d05de 0xdac24c4717868a 0x127e210849e8e33) (w 0x18ae315853f000d 0x12d238dc33d0105 0x14a4278471d8896 0x1c7e22584ae89e3)) (q (w 0x1c862f181f30ca9 0x1c8e0f981610329 0x1c9610780910445 0x352393c3890965) (w 0xcec1a447298286 0x1cb613a84bc8e57 0xb9a397c1f100a9 0x152398c315062e))) (q (q (w 0x9020e4c1c90222 0x9cc02a473384ee 0x1cd60ff822e84e7 0x87239bc27b0975) (w 0xaec198473983fe 0x1aea173c2e705ca 0xc142564331897a 0x10bc39344ad860e)) (q (w 0x1cee1ed83f48e4f 0x12242e182cb0b7d 0xf6c1f845c3890e 0x73e0e780548e7b) (w 0x1cfe13082630bcd 0x1523a0c2630b05 0xa5c3a1c27d04fe 0x98412a85d08e8b))))) (q (q (q (q (w 0x1bae37585a88e8f 0x34a3a4c3a70961 0xa1411e474b826a 0x94c08881ce8e9b) (w 0x7c414a41cf849e 0x9ce13882728e9f 0x2741d683390691 0x4bc08883308ea3)) (q (w 0x4be12b863e8223 0xbba140c2810499 0xb2c1b243318a1a 0x1d4e21784b48a1b) (w 0xd323aac2bd07e1 0x68c14047578712 0x37c141824e8503 0x1b02141c28100aa))) (q (q (w 0x11aa3acc60502b2 0xf441f1475b864e 0x1a40e580548ebb 0x1d7e16587028397) (w 0xfd23b0c3390909 0x1d8e1ed82bd082e 0x13923b2c33b0699 0x404584c30a4e)) (q (w 0x139603480548117 0x1d9e26f852109f5 0x93a110c20d0441 0x1d923b4c21104de) (w 0x5c40c54765872e 0xb2c20b84128ed7 0xc8416d476d87b6 0x1dc623983e28edf)))) (q (q (q (w 0xfca3b9c0330195 0x121c36643f38832 0x1dde01980ce8eeb 0xf8a3bcc3710931) (w 0x3223bdc3d1087e 0x143c177477d824a 0x1dfe24586248a1f 0xf0a3c0c0b9047d)) (q (w 0xc8416e47838642 0x1e1e0b382268f0b 0x88a3c4c41b0929 0x27c111478b8142) (w 0x136e26d804c8f1b 0x13ce0f484f30099 0x1e3e0fb81ef00a9 0x8c23c8c2c50809))) (q (q (w 0x1b123c9c0ab0922 0x5ac0c7479582b2 0x29c05284c88f2f 0x1e6e0a681948f33) (w 0x1e7636c82630cb5 0x1a841d5839905ed 0x1b84258479f8cf6 0x1b8633d86a10b56)) (q (w 0xd22191c32305b5 0x7fc11947a1875a 0x1e961bc84988f47 0x89a3d3c1590321) (w 0x144417747a9841a 0x14460bf824085df 0xd341a783390701 0x32a3d6c3ad0f57)))))) (q (q (q (q (q (w 0x149428147af8156 0x149c26180008a07 0xfc09980fc8987 0xcd41d983548f63) (w 0x1ed614284bc8f67 0x11aa3dbc53f00a9 0x1d0c25e47b98642 0x1cbe0fc872e8f77)) (q (w 0x1523dec7010ae5 0x1cea3dfc27904ee 0x9d414c473b82c6 0x122424586188f83) (w 0xe161c2824e8c33 0x13226fc52109bd 0x79c3b3c26d0ece 0x97431a47c383b6))) (q (q (w 0x9d435082728f8b 0x1f2616583628f8f 0x15262a4855105ed 0x163a2a8c25d0c81) (w 0x58c1fc47cb84ba 0x136429384e887f3 0x154a093c04d024e 0x1cb42d544e986c6)) (q (w 0x1f3e12e862c8f9b 0xa0a3e8c275097d 0x56435f42838422 0x1f5612e863a8fa7) (w 0x1efa3dbc6310f6d 0x1f5e13d85670d42 0x8e601080230471 0x7223ecc0e3049d)))) (q (q (q (w 0x131400041c980d2 0x137e26f804c898b 0xb3a201c3d10805 0xaac16642cf8556) (w 0xf7615783dc859b 0x61a160c2a90581 0x8c0c141878046 0x118618c84608307)) (q (w 0x3020c2c0230309 0x8405e40c18042 0x30e01080c2817b 0xcba05fc021017d) (w 0x7c01e4315862a 0x72e18c81ca807b 0xca2197c2850981 0x741634329861a))) (q (q (w 0xb2600e82c8858f 0xada01ac0170069 0xa8415c42b78542 0xede18883b68573) (w 0x5da22ec31308b9 0x6c0bc41778036 0xa06108828082f3 0x8f236fc48f0dbd)) (q (w 0x5c37d47db8422 0x1bae2ca86ea8df7 0x1f0a3ccc0190f31 0x133c00047c383ca) (w 0x132e2658000899f 0x132000c4cd0001 0x136402644cd89ba 0x136270804c89b3))))) (q (q (q (q (w 0x136226ec5270a39 0x14a428044d98a4e 0x1406294851489c3 0xcc2262c5290989) (w 0x149428443318a52 0x132e29084ca8a13 0x132000c51b0001 0x13f426b404d8a36)) (q (w 0x13be27e84ee89af 0x1a267c4fd099d 0xaa400342af855e 0xbc617880068553) (w 0x1a156c2ad000d 0xaac003429f853e 0xbd617a80068557 0x1a27ec545000d))) (q (q (w 0x197c00345158cc6 0x14762ea80068a37 0x1a290c5b7000d 0x19b400345258cf6) (w 0x14a62ca80068a4f 0x1a2a2c667000d 0x191400345958be6 0x175630880068b6f)) (q (w 0x1a2f9c675000d 0x19e400345778aee 0x191633480068c23 0xbda003c671000d) (w 0xa8c1634005800a 0xb2615182c8858f 0xb22163c30f058d 0xc5c16742c9861e)))) (q (q (q (w 0xb3618b82cc859f 0xaaa14fc547053d 0x5427e42ab804a 0xc5e2a7851485ef) (w 0x147227ec54b0a35 0x14c429045158a66 0x14762b385248a37 0x14a2290c5590a4d)) (q (w 0x154c2a245258a5e 0x14a629b85948a4f 0x1752297c5430b6d 0x15842f945458a76) (w 0x15de29585768b2b 0x19122dbc5650c21 0x157c00345558aaa 0x17562cd86ea800f))) (q (q (w 0x17ce32580050a5d 0x120c308c2a90699 0x192e0ff82308c8b 0x197e2c381590b41) (w 0x1c6a331c4830699 0xa141264667842a 0x85417a46698422 0x19c60f9829a8cdb)) (q (w 0x19d614f83170991 0x30e089807d0185 0x95e2c482570b1d 0x11aa33cc42f07c5) (w 0x138c164467b83c2 0x142ca44e3861e 0x1c6e38787928dd7 0x14923b7c0330edd))))))) (q (q (q (q (q (q (w 0x1431547dd800a 0x1f86217846a8fbf 0x1c523f1c0050a29 0x25411147e5863e) (w 0xcc3c247e7841e 0x1fae12a863e8fd3 0x14a23f6c0950b29 0x56410e47ef800a)) (q (w 0x1fce01981908fe3 0x1fd60168123019d 0x1d1614e81f70e89 0x10123fbc0950b6d) (w 0x142416347f987a2 0xb0c16b47fb899a 0x1ffe04a852e8ffb 0x1512400c32108d1))) (q (q (w 0x12e230bc617000a 0x55c1f1480388aa 0x17e62fc87ee900b 0xf8a3d3c0330f4d) (w 0x28c12147ef8ea6 0xa5c13c878e900f 0xf3c1f14809853a 0x10c41e983e29017)) (q (w 0x188438086d6901b 0x204612a8658901f 0x82c11187f70b51 0x204e002851a8fef) (w 0x204a21ec43d0a1d 0xa9c23f45bd8b7a 0x4240644813854a 0x70c2344815823a)))) (q (q (q (w 0x76c0198321031e 0xab41578484902f 0xa460f282909033 0x206e186831308d1) (w 0x183a40ec20b0445 0x632409c813040a 0x59c358481f8066 0x116428748218bbe)) (q (w 0x116626284c709b6 0xf8a411c0950c55 0x122c2f5415182a2 0x1a540028006904b) (w 0x142db4695889e 0x52c0c7469d8d3a 0x1c042d848278322 0x155c38a48298916))) (q (q (w 0x5422abc6910cd6 0xc4c231415187aa 0x83c2a2466b861a 0xc3418883be9057) (w 0x20be22084aa905b 0x20c62cf80950aa9 0x20ce0ed816f031d 0x20d608f80a70199)) (q (w 0x1a41bc1d708c9 0x17ba41cc227041e 0x209a41dc25904ba 0x13426284f703d6) (w 0x83c315404d89b6 0x14b42c9871483d7 0x101623c840489ef 0x11a2296c3d307c1))))) (q (q (q (q (w 0x6fc0c5459388ba 0xf4c40248278386 0x17d420d8600907b 0x82c3ff8222907f) (w 0x210610582248fff 0x210e2c487e70a29 0x8a410781670a29 0x59c42148458446)) (q (w 0x103c0e98182908f 0x111440241838826 0x208c107822283a7 0x98c2f6858f0c56) (w 0xadc27084d49047 0x81c10484c49093 0x55c0ef876a9097 0x213e10982a8909b))) (q (q (w 0x20f2428c20b047d 0x43c05e483d886e 0x8860b0822090a7 0x1f6242ac36b0e05) (w 0x215e2db87d9842a 0x6920afc15f0439 0x1ffc2c841a5839a 0x181a0e6c6271076)) (q (w 0x208a3fbc7f704aa 0x9642f647ff84b2 0xd2a42cc2631047 0xfbc25a485b86f6) (w 0xe7c25843ef869a 0x217e0b2822890bb 0x104a430c4830691 0x18c43ef486387b6)))) (q (q (q (w 0x219e0f287f290cb 0x1e62434c421092d 0xdd424c486b8dbe 0x12e40ea846090db) (w 0xebc3ef486f897a 0x163c25886310736 0x21c638086408fbf 0x4e4439c1f90539)) (q (w 0x12e413e846090eb 0xb1416b4877897a 0x7943dc48798642 0xc2e18584b090f7) (w 0x1e2243ec4af08a2 0x10fc232478986f2 0x2206267850490ff 0x1f92441c41d092d))) (q (q (w 0xe5c1a447e5864e 0x221e23c8400910b 0xd1a444c09b0445 0x10c421e488b8672) (w 0x10f619083c08863 0x189a446c78f0529 0x11cc255487190e2 0x223e16282da88e7)) (q (w 0x62a0d0c1a10859 0x1ffc438489182b2 0xf82438c7df0c7e 0x1efc446447388e6) (w 0x1c52446c1390256 0x15c2449c3b50766 0x212c11948958dde 0x226623e8358912f)))))) (q (q (q (q (q (w 0x212c26d489b8466 0x2f408b84bc913b 0x2f61ae8363067e 0x123c05582c51135) (w 0xcfc1b58632867f 0x21c4305889502e2 0x18ca19fc62d0932 0x115437b489f8e32)) (q (w 0x1e9419f48a1897e 0xcc37880ca867f 0x18e444a87890c5a 0x7fc2f681fd067e) (w 0x225405588710c16 0x1bc644f88710c16 0x13260b7816d0991 0x3323c4c1230199))) (q (q (w 0x1e4a451c0ab0066 0x47c190846b0f86 0x1f7c31f843b1146 0x106c31684150c6e) (w 0x125c19f86390c76 0x21c430586f1113e 0xcfe44a862f0a7a 0xcfe19f886d0c69)) (q (w 0x19043a188750b1d 0x16cc318853f052a 0x7e43dd453d867e 0x18c429f853d0c82) (w 0x189a19fc33f0b66 0x1f7c31f833f0ffe 0x10162028354867f 0x14f602d80570781)))) (q (q (q (w 0x11aa29fc00d0571 0x1c6a318c05900b6 0x4ac02a46f183fe 0x5641f347bb8272) (w 0x21c60b581988fbf 0x130e26184ff056d 0xf8a44ac0b30481 0x21c10e489f88f6)) (q (w 0xe1a101c1590406 0x1392451c34100ee 0x1124375410d821a 0x166c3ee44e58d32) (w 0xf6c15584128b37 0x1e0610987808fbb 0x1960cb80650335 0xd3a0cdc3670e19))) (q (q (w 0x2fa386c09d06f6 0x4943bb40bf8226 0x229621d875c8227 0x14ba453c26f0529) (w 0x10ec23248a98426 0x1f603e80be9157 0x2fe12e825f0b99 0x2fc303825b0bcd)) (q (w 0x84011823e817f 0xd2418282c0915b 0x38c33348af8696 0x22c619e82ac8ccf) (w 0xa7414a827d0f75 0xacc15a86e89167 0x22d607180fa8dd3 0xa5414b81f10f75))))) (q (q (q (q (w 0x1dee0ad877a916f 0x218a166c0250599 0x21d43df48638832 0x84411d47bf916e) (w 0x5fc43148b984de 0x221e44383589177 0xc5245ec3390d55 0x1f9c28e43018602)) (q (w 0x1a84002851c917f 0x230e15e834a9183 0x227201ec0670079 0x147244ec02d0052) (w 0x231e07b88c581c6 0xb3a31ec33f0c79 0x8340f542cf804a 0x1a6634c86ea83d7))) (q (q (w 0x138a2edc5db0fc5 0x9643fb44e3803a 0x7363ff81cc8dd7 0x1f72322c2150c89) (w 0x166427b47dd8832 0x130e15084c289ef 0xb9a3f1c48d110d 0xbdc33a42e78e62)) (q (w 0x132600d84c88ceb 0x224a36ec4910db9 0xc343f247318622 0x1ba615086e88fcb) (w 0x116200bc0171139 0xce40cd44598626 0x1fde01783228337 0xe1a016c02d0f11)))) (q (q (q (w 0x9ac3c9478981ce 0xe841b983cc84d7 0x20161e88804910f 0x942449c0e7049d) (w 0x1f9c2a2425184e2 0x1314275817884e3 0xf9c0a881db056a 0xcc3f9818d0eba)) (q (w 0x12d42248616856b 0x13ae44f821c8893 0x22761cb83a90c2d 0xc8a464c20d0445) (w 0xc2c25743238062 0x232e21d83e68617 0x3c61a380f10695 0x23362e482630b69))) (q (q (w 0x193a467c1ff0f25 0x79435a48d184c6 0x7942d748d38b82 0x98c32948d58c06) (w 0x1b3c21d86d491af 0x1f4c30146c18d82 0x98c30647d38b8a 0x236e22a880091b3)) (q (w 0x1dac31148dd8972 0x11ec237822e91bf 0x23860b5818a845f 0x63a455c4551155) (w 0x11c4116418f8066 0x564300422d846a 0x41c06442358d7a 0x21d413988b691c7)))))))) (q (q (q (q (q (q (q (w 0xc6425c86a084e7 0x82405282328633 0x1a86050881c814b 0x1ea243ac1710459) (w 0x2bc11f48b782ce 0x2396106878a847f 0x2072473c1250879 0xb141aa48e9813e)) (q (w 0x19c609a867091d7 0x1b54476c7110b4d 0x98c36a48ef84c6 0x23ce1b4870291e3) (w 0xea42cd48f58596 0x1a722cdc3ad072e 0x23de2d483ab0732 0x23e62d383ad0da9))) (q (q (w 0x112e352844b0bb9 0x188a47dc2bd069d 0x1c742f248fd913a 0xe4c34c48ff84c2) (w 0x872480c4b10746 0x11c43f8490388e2 0x11bc21d83e28fe3 0xda436d490582b2)) (q (w 0xd24042821c8db7 0x47c026490788e2 0xb02026c02d019a 0x1a62256c347095a) (w 0x1eb2484c3970752 0xac41a7490b8562 0xc640028818921b 0x12c41c2830b121f)))) (q (q (q (w 0x8e424982550c7a 0x124c12a863d0422 0xc2c1cd88c09223 0x17cc1cd85909227) (w 0x206248ac30b0962 0xe1400288198a92 0x98c2c843858632 0x73440849178b52)) (q (w 0x174a0e6c4930c7a 0x204639f865904ce 0x246631184910d59 0x246e2c684910b39) (w 0x24762f482670db1 0x247e12e872d0c79 0x1e72489c9130961 0x124432649218dc2))) (q (q (w 0x248e48c82630c1a 0x1b2a46cc8d90c45 0xe6c2ed48d791ae 0xe4c46045db8b12) (w 0xc6402a49258746 0xa0e18c828280ab 0x1bd20e7c319039d 0xc643a146f58632)) (q (w 0x72618c81c88e87 0x123c7c3190f1d 0xc6440440058632 0x1d1618c87449013) (w 0x22323ddc3190f75 0xc643df488d8632 0x43618c810c8f7f 0x1cba459c3191165))))) (q (q (q (q (w 0xc64139472f8632 0xc6619c86da84e7 0xe0c1db49278742 0x8542aa49298786) (w 0x24b624686ca9257 0x24be2ee848d0bc1 0x2062496c92d0d59 0x12342d14819800a)) (q (w 0x1c4436149318b3a 0xd3a499c1590cbe 0x1c141f149358712 0x193424686528e0b) (w 0x8f403e824e926f 0x1f8425a4939850a 0xcc1a980cc8fc3 0x1f4204876086a7))) (q (q (w 0x1f6c127823b030a 0x174c10882850502 0x129c1318267039a 0xb0c3b786d2839b) (w 0x21415889348813 0x1f6e085843c8ec3 0x1aba083c1070199 0x1b4c473835306d6)) (q (w 0xd4e09285cb0d1a 0xa1411d840d0975 0x103612a863d0422 0x107420d83530926) (w 0x246a1a9c499092e 0xdac20dc9230e22 0xd4e1a98499051a 0x235a473c39b0b79)))) (q (q (q (w 0x98c38886ad091a 0x12641b58931051a 0xa14488435386a6 0x175438886b89223) (w 0x1aea49ac86d1237 0x98c49a4925924a 0x5641f1435386a6 0xe5c2d085bd08de)) (q (w 0xc2c2588711085e 0x24143624935895e 0x107436c85cb0da6 0x246249dc70b092e) (w 0x73248cc6590e02 0x248a0e6c4970e02 0x97431e81cd0e5a 0x24d4062893b1232))) (q (q (w 0x1074385849906d6 0x736249849706a6 0xe1610882850709 0x12641b587111261) (w 0x22344044919839a 0x247424785ab0c4a 0x18962b3865b0d9a 0x1c6449b891f1259)) (q (w 0xd4c48c86250926 0x98c49641cd839a 0x84012836086a7 0x1abc3af877486c3) (w 0x18960e686d70912 0x334051840906c5 0x1abc312868d0066 0x4940e686d70912)))))) (q (q (q (q (q (w 0x1aba204c65b0d76 0x73436b848906d2 0xb6416186f28c4b 0x1e7405187ad0562) (w 0x44c06680850b56 0x1024312868d0066 0x196c06286bb024a 0x73436b84890d5e)) (q (w 0x240c1ed87948813 0x222c042884f090a 0x1dfc2b3839f0336 0x1abc1b383390eea) (w 0x1e740e686d70912 0x1a620cdc5cb0812 0x1794483844f0676 0x73413088f9096a))) (q (q (w 0x224c34c4409894e 0x18f42278211050a 0x98412a84b50bca 0x129c0e685a711f2) (w 0x1aac24886258c42 0x112a3cac1cd0cae 0x105c1ed875504c2 0xeb43f7444b87be)) (q (w 0x112c35281590b3a 0x121c24486a70c9a 0x1b6a225c46f0f2a 0x10223cac3391212) (w 0x86432b87950eb2 0x66c2258369039a 0x66c47a844a8813 0x1e561d685a28eb3)))) (q (q (q (w 0x241a3f7c3390db6 0x1d643f782350f2a 0xce41b48409090e 0x8d60cd82190896) (w 0x16fa1aec36906b9 0x171c24485c311e6 0x23fa11ac1cd046a 0x1f82204c4a711f2)) (q (w 0x23e436781e50642 0x73432b86b70d12 0x86c089444b894e 0x19fc35481e50fe6) (w 0x10bc3dc85d68b87 0x165a2ebc4b50e3a 0x175c1c483ad0f06 0x175e09281e504c2))) (q (q (w 0x175c30f8213000d 0x170c19c84850916 0x1a261ed844b0912 0x183419c88a90909) (w 0x122c24486890c9a 0x18d2344c3db0896 0xce4242821104aa 0x1a24327861b0d46)) (q (w 0x112c245848907b6 0x165c042890a8d13 0x1a0c0ac87f107ca 0x1ade06281cd08de) (w 0xf92367c21b10cd 0x1afc3e985a51216 0x1adc08980850d9e 0x3140e6821908de))))) (q (q (q (q (w 0xa1412a862c8227 0xeb43a946b78c26 0x1fc40438591056a 0x5642a086430916) (w 0x44c32886470caa 0xad611a86890896 0x1a040ac88d30fe5 0x1a2415a86b10c9e)) (q (w 0x102432b42b5846a 0x175c3634409839a 0x102424386530d66 0x1892204c2b5046a) (w 0x73432b86c9091e 0x194c08986b28897 0xad4204844b090e 0x16ca089c2350336))) (q (q (w 0x1e242de42b584aa 0x12d42d685b3089e 0xe242c3826104aa 0xce42e281250f06) (w 0x17042dc84890b7e 0x8d408985b50b8e 0x23c432b4113839a 0x102608981cd046b)) (q (w 0x113419c83850db5 0x1cfc46c86ad0c7e 0x105c3aa826304aa 0x122424388d707b6) (w 0x84424243858916 0x95446c863f0897 0x170c19c85b984c6 0xe14245848907b6)))) (q (q (q (w 0xb821c2c48711ae 0xda416582e5007a 0x189a2e0c2bd082e 0xce422585c39076) (w 0x194c326860d07b6 0x66c10c83850cb2 0xe162458489090e 0x44c1c288d10d71)) (q (w 0xa1442b43858812 0x98c12a88d90c7e 0x66c2ebc48b122e 0x1952204c4090226) (w 0x19440ac83e30876 0x11bc1c284090cb2 0x98c2e443858226 0x44c1c288cc8813))) (q (q (w 0xebc1cd86988227 0x18960e68900870b 0x73432b88f10226 0x1ab449385a88d03) (w 0x1b3e388859c8d13 0x1f243b682370179 0x1b3c1b784bd0596 0x1a9c49385a2817b)) (q (w 0x19e205ec689017a 0x11bc35286e71266 0xdbe1b7875e846f 0x46c2d1831b110d) (w 0x1154148836f08d2 0x8dc25e84b904d2 0x66c06280bd0bae 0x79424484870226))))))) (q (q (q (q (q (q (w 0xf6c2dc40bd8d02 0x121c36586ad0672 0x175211bc48b0912 0x8de11b836f8e22) (w 0x175e36187a70d15 0x1adc3f987110cbd 0x2f411b85d7097a 0x1a040f2848b0336)) (q (w 0x122435440bd84c6 0x44c42e86d0846f 0xb6205ec263017a 0x2142c883a1121a) (w 0x28c32380330ee6 0x1c0c1af82c30596 0x121c329833906ce 0x1d3216cc4890c9a))) (q (q (w 0x2f416c45d78422 0xad205ec6810226 0x16d425e8113850a 0x2f40cd848b0b62) (w 0x73447640bd8d02 0xad60d786688337 0x18f413a87d90b29 0x1b5c16cc25d0b4e)) (q (w 0x73405e819b0daa 0x13941cd85a68cbf 0x1c72272c4b1095e 0x8442a84669875a) (w 0x241436283db090a 0x1abc19c87750efe 0x197c37086d90912 0x84440345518da6)))) (q (q (q (w 0x1ddc08f84e28cf3 0xbf425546818fea 0xd3417ec2b90712 0x138434080850112) (w 0xb7416482b10a0e 0x11b419088170ede 0x1a260198489090e 0x16da35bc8f70699)) (q (w 0xf6c19c84850426 0x1c4431186cb0d5a 0x17542458489090e 0x1c0430e46c58cbe) (w 0x24cc38285a08d9f 0x1ada36dc71108de 0x21435bc3e50562 0x1ab419c846f0fe2))) (q (q (w 0x1b6c36181590912 0x1772362c65f0d8a 0x99c3aa8633056a 0x1d8c20b861904ba) (w 0xad61ed84890b82 0x170640b86810edd 0x19fc31683390895 0xbf22e0c25d0b82)) (q (w 0xac4283834f09c2 0xc843b782dd0592 0x11b433f83810066 0x112c3e742dd818a) (w 0x22416e83390d12 0x121c0e685c1010a 0x1a2216ec3df0912 0xb7430c86130672))))) (q (q (q (q (w 0x122c06283db056a 0x197c36283df0aa2 0x9743b48638856b 0x1a1415e836901e2) (w 0x187435383390d12 0x122424380bd056a 0x197c36283df0916 0x187c10887d481e3)) (q (w 0xf6c3548339090a 0xad632f848b0912 0xafc2a480050551 0x3c415a86c685bb) (w 0x3c6362865f090e 0xf6c19c844b0f89 0x3c435986a30c36 0x197c2458489090e))) (q (q (w 0x112c3e540f18d8a 0x168c2c6833907b6 0x122c24484870b3a 0x3c6362865f01e2) (w 0x241424488f50d49 0x1a2434142b58cbe 0x24143528339056a 0x197c36280f10912)) (q (w 0x18ec33c804c856b 0x63412e816b0376 0xcc04480870322 0x19bc34382670fe2) (w 0x1afc3e9855d0d26 0x2f4146821904f6 0xad411b88f50c3e 0x1b1407885510916)))) (q (q (q (w 0x2414363404d8cbe 0x197c243804d0d7a 0x1ad2026c0f10d8a 0x1b1402686b1120a) (w 0x142aa404d81e2 0x636002852681e3 0x188211bc7010c31 0x18f215ac4910e02)) (q (w 0x154217ec27504ba 0xd9c1e34369897a 0x1bd424886ab07bf 0x15760e685610c42) (w 0x186429d86f507bd 0x9ec13e855d0916 0x2f4026855106d2 0x14155870286d3))) (q (q (w 0x18641c8839d06ce 0xda448f84bd04f6 0x2f402686c50aa2 0x172c41480bc809b) (w 0x1360e6804d0b8e 0x1b4a05ec2130555 0x1a3425883890f06 0x1224357877511ea)) (q (w 0x73436b865b024a 0x196c13186d90d76 0xf7e1cd84b086d3 0xda42a8c7bf0b55) (w 0x1b5c2b3877f009a 0x1f41214369839a 0x1f61428211049e 0x5222aec2550c7a)))))) (q (q (q (q (q (w 0x3dc07d810f00c2 0x18840bf855c8293 0x13406286ab0922 0x15760e6865706d2) (w 0x12d422787890d31 0x169c47c85e50c7a 0x170636a826104aa 0x73432b855d0672)) (q (w 0x123445e85c08abb 0x195c2ae81cd0d92 0x73432b8263039a 0x17061cc80048abb) (w 0x1f431945cb8756 0x1864353817f04aa 0x121c1b4804d018a 0x112a03ec55d0912))) (q (q (w 0x187431c87ef07ba 0xce424584870d96 0x166c47b461384aa 0x184e47a86128c37) (w 0x2f60bf80bd10c5 0x182c47e866d0891 0x16e424280bd0a76 0x322224c25507b6)) (q (w 0x18ec1428211100e 0xa1410882428c3f 0xe3c17d82d68487 0xd9428b82c30a02) (w 0x10f440a8383076e 0x90c31683210f06 0x5fc30f80c90146 0x1e2430b4365824a)))) (q (q (q (w 0x23f42e784b5089e 0xce4311860b0b1a 0x8e43c4890e8707 0xa1410884b5060e) (w 0x168431b83ad0f5a 0x165c1c487828473 0xf9415887ad0f56 0x18fa11cc46f0472)) (q (w 0x1a5211cc2390f6a 0x18ec1d684b50f12 0x8e436885a50bc6 0x11241b280850436) (w 0x122402681cd018a 0x98412a83830672 0x1f430981250916 0xf7211cc3690aba))) (q (q (w 0x18e41d6844b0e3a 0xc1e36585a30bc2 0x93c22780e701e1 0xeb41428211096a) (w 0x1ae42ea85df0c6a 0x9541c183070472 0x122c243836904c2 0x1f603e83390aba)) (q (w 0x1212078c3a901e1 0x164205ec3db017a 0x67c0da4239875a 0x9a431380ef0496) (w 0xcbc06e811501d2 0x17cc1c388a30982 0x6a43d585d3089e 0x75c1588455029a))))) (q (q (q (q (w 0x11ac1f0846307c6 0xc8411c84b5085e 0x11b423888f50c8e 0x2f432880c508de) (w 0x1834244864d0672 0x193c24386530916 0x15741b48659039a 0x1f432a807d009a)) (q (w 0xcba06ec26300fb 0x974231862708aa 0x183432a843b0642 0x2f4328864f0916) (w 0x183419c88f50c8e 0x1f406e86530c9a 0x157424384890916 0x1aaa03ec369009a))) (q (q (w 0xda411b81cd056a 0xb6436a40bd80fa 0x1f41b481cd0336 0xda4380807c81bb) (w 0x3be44e84b081d3 0x122c074819b8c46 0x86c1f140e981ba 0x18dc08d843b0192)) (q (w 0x11bc12e82930c76 0x8405d87dd0e5e 0x9043c088b90146 0x2ee026817f04f6) (w 0x182c13a87d90a89 0x2ec08dc58d04ba 0x2f403e836901d2 0x1b2205dc0dd0916)))) (q (q (q (w 0x1a9a05ec6ab091a 0x2f605e84870912 0xda403e848b0d9d 0x1f605d80dd090e) (w 0x18f42f281f30f81 0x18aa05dc25d04ce 0x98c3f540dd84aa 0x3a42e1865881d3)) (q (w 0x67e46280f881d3 0x1904141813b007e 0x9542d589250bd2 0xee42b3865b04c2) (w 0x86e12a858e836b 0xa143a482378b22 0x6d603e81b5097a 0x1ed4074c21901d1))) (q (q (w 0x16320dac1b50f3a 0x189424582418e92 0x8d2125c1b500fa 0x6d412588d90916) (w 0x4f42d341b5839a 0x13448086d50176 0x6d403e81cd0dae 0x1dfc2b385508177)) (q (w 0x73605d81b5009a 0x1b9211ac7010481 0x173c2c6827503e6 0x188c12e82670c16) (w 0x122c0268701046a 0x6d403e81cd0176 0x1f63d88282809b 0x17a432081330505))))))))) (q (q (q (q (q (q (q (q (w 0x6d63a085728177 0x12c4185839b1031 0x9542b485710422 0x8d6047852e839b) (w 0x90620e8425059d 0xdc405b8363093a 0x6d602681b48497 0x732141c1e51001)) (q (w 0x103449042b5809a 0x241432c42d9892e 0x16d43288655122a 0xb6624b841505b2) (w 0x6d215ac7790569 0x1de42b943078ef2 0x15ec246857c865f 0x98438f892e86cb))) (q (q (w 0x126424b837f0852 0x24dc1a9804d06ca 0xd4a15ac2b506a7 0xd4c19782b5060e) (w 0xcfa15ac04d05b2 0x98c49682551222 0x160a16cc883126e 0x1342b98263039a)) (q (w 0x248415a82d90496 0x179403e863c8497 0xad62b0826104aa 0xe1415a808f0b29) (w 0x23c402685810b4e 0x15ea125c24b0cae 0x1342b784910e32 0xb664738586856b)))) (q (q (q (w 0x92c15a87790835 0xad600285208497 0xc1e2b784910af5 0x36c05a803700a9) (w 0x142bb40b581ae 0x92c4778656865f 0x24243af84ac8497 0x1bbc2c2433f8672)) (q (w 0x1c041834353809a 0x1bbc38c804d06a6 0x4b402a43078496 0xc1c36b412d827e) (w 0xd96125870106a7 0xd4a1b4c30709c9 0xdb419f4353897a 0xd9431084910d56))) (q (q (w 0x134183858106d2 0x1b5417e8352867f 0xc1c12586d7067e 0x1b24247880e85fb) (w 0x92e125830705fa 0x16aa17ec0b70e0d 0x1342c2851d011e 0x122435780b701ae)) (q (w 0x92c3bf804d0b0a 0x161424486af06da 0x2ea047c24b009a 0x1dfc2d5826104aa) (w 0x23c2b3804d0b0a 0x1cca05dc24b0cb6 0x23c05d812d0302 0x159c24486af016e))))) (q (q (q (q (w 0x92c3bf804d0b0a 0x2ee12a8570811f 0x15bc2b981cd0369 0x606026824b0916) (w 0x1ab42ce86690bb9 0x92c244826304c2 0x1d44108821a836b 0x9542dc84850706)) (q (w 0x122c19c826304c2 0x6d41ed81810496 0x73617e860c836b 0x122c24481b50c9a) (w 0x149a0dac1810496 0x95431982850fb2 0x122417ec6190b3a 0x90a183c24b011e))) (q (q (w 0x168410d889102d6 0x60405b81e50ea2 0x1d442d2421b811e 0x9541c181810436) (w 0x6d4125848b04c2 0x1f20dac4a7060e 0x20442b2809d11ee 0x98c46c891701d2)) (q (w 0x604125848b036a 0x193424581cc80fb 0x1f40c0824b0912 0x122417e864c80fb) (w 0x15da0c0c08f0496 0x15bc2b885d70172 0x122c0478181009a 0x1f41b682550496)))) (q (q (q (w 0xdb42b940b98302 0x2e40c0807d009a 0x2e614280ba80fb 0x92c245870101dd) (w 0x1f205dc08f00fa 0x15da0c0c08f0e02 0x6d62b885690fb2 0x1f4047848b0235)) (q (w 0x122c0c086230496 0x6d203ec0bb0496 0x23c05c804d04aa 0x23c02687bd009a) (w 0x144405785268173 0x92c244807d0b7e 0xa1412a86328177 0x92c244864d0176))) (q (q (w 0x146a05dc0b9011e 0x9542c385b30fb2 0x2dc03e85110b6a 0x23a05cc0b90176) (w 0x1f42da807d0226 0xa1406e407d8172 0x5fc3c0852f011e 0x1c0405d80b900fa)) (q (w 0x1d442c6407d811e 0x122c2b7861906da 0x2e603e824b009a 0x92c245807d11b2) (w 0x2e408d86228177 0x122c03e808f0176 0x954329407d8496 0x1dd405b85d70c72)))))) (q (q (q (q (q (w 0x1342be848b0c3a 0x121c03e8493017a 0x18743ba87010496 0x92c03e84870916) (w 0x1f619d8788809b 0x23e42c80e90c0d 0x173205cc4090b5d 0x2ee39f860704ca)) (q (w 0x22a05ec30f0ff5 0x741ad406d80da 0xab4308408b8032 0x44e1e881d281bb) (w 0x214208dc33306a9 0x2743d0418182d6 0x36600f80d8836b 0xec15e842305c9))) (q (q (w 0x74e45888ae839b 0x13f2057c0af0301 0x8342424181800a 0x92e17f83e68437) (w 0xbf600c801b0459 0x100a078c39701e1 0x26c46442ff82e2 0xcfe3f28468860f)) (q (w 0x1bb2036c16d00d9 0x9642e84353842a 0xb1420243658bce 0xdc6049852e86d3) (w 0x1ffa138c2710b19 0x1c242db437f9192 0x22121c2c37f0707 0x244112438f8676)))) (q (q (q (w 0x113c2594091841e 0x147c2c94225875e 0xaf4458834a875f 0xf7604f837e876f) (w 0xd2125c2fb0495 0x33217dc4c509aa 0x113c2f944058a7a 0x58410785148813)) (q (w 0x146a206c2290446 0x5a20dc587012a 0x1fb42d3441d82de 0x1041a080048853) (w 0x38c0a488b50106 0x48609084da8107 0x52628d81610a29 0xd061ca83a50009))) (q (q (w 0x22d407b803f039d 0xd0600180e30682 0x5221cac41b0f51 0x83420d83950682) (w 0x22d402080048683 0x106e0d38450874b 0x15208ec11d0241 0x212c118412183da)) (q (w 0x1126105882a887b 0x3c2184c3090581 0xa3404740f1873e 0x11460268734811f) (w 0x1cea236c04d0c95 0x7405e446f8832 0x2f602687a2803b 0xbfa1b4c48d06d1))))) (q (q (q (q (w 0x13bc29142ff891e 0x20e2e5808288e3 0x123e0b080a10451 0x12761a380970551) (w 0xdd445883a10e26 0x22643c944ad8a6e 0x135604b85548967 0x12ca24ec49d0691)) (q (w 0xf5c20044b38156 0x111c21c82ee89cb 0x111e10686f88873 0x2322280c2050f25) (w 0x7842e245118e2e 0x3c607884b08a2f 0x1a29ec0030aed 0xb2c2fd45518e4a))) (q (q (w 0x994097455d8c02 0x5241ca412f86ca 0xe5612c863c86cb 0x238a2bdc7d90a51) (w 0x55c0c5457d8206 0x7460e884608b03 0x12122c2c2251031 0x1244259458d9016)) (q (w 0x11861fd84608923 0x16b21bfc42906fd 0x12aa1a0c5870682 0x20fc24b44298ee2) (w 0x3ec03080f68967 0x1624130858a80c3 0x25604a851c8b27 0x4bc2cbc8e50175)))) (q (q (q (w 0x16862d3859d8e22 0x16742d482650b11 0x125412088548b47 0x144424c424186d6) (w 0x16842ce82570b26 0xdfc36a42578b46 0x125616e83f686ff 0x1960328121032d)) (q (w 0x1b541bf82630c09 0x84449c412191da 0x181c24785a886ff 0x1446055877c891f) (w 0x14442fe84ad0b15 0x8842f582410bf6 0x123c3ff812104ae 0x199c294448f84ae))) (q (q (w 0x162c2bd82890182 0x95c06282210482 0x88624780850242 0x88404780850709) (w 0x3141bf4221891e 0xdfc375863c86ff 0x88609082210e32 0x25c1bfc2630b6d)) (q (w 0x7c02782e6870b 0x170415582a905cf 0xc161a58349060a 0xcf415682ab05cd) (w 0x15940e942e7860a 0x74c21282e683a7 0x127c436838504c6 0x20a0e9c2210242))))))) (q (q (q (q (q (q (w 0xe141bf8083842a 0xa3406281d306ea 0x245c110812104ae 0xa340748221051a) (w 0xd0404141d38442 0x161c0d380a106ca 0x74c12b828d018a 0x522041c1d30172)) (q (w 0x20c1ca40b98e12 0x8a2041c1d30b92 0x162c0b084990e2e 0x1bc40c641498e22) (w 0xc2c2588397113a 0x20c12b81490482 0x1ed411b41d38242 0xa34388814903a6))) (q (q (w 0x486090808304ae 0x48418582d90961 0x81413540838106 0x52603081ce8243) (w 0x8ea083c103020d 0x12243c841d38416 0x426084846c8443 0x36a120c28f024d)) (q (w 0x189a12bc09f06ee 0x4bc32c85d304be 0xa3e0ee851684d7 0xb6605086630445) (w 0x1d2a097c167025d 0xaa42978021003e 0xc1c050812f0e12 0xb641a180a107de)))) (q (q (q (w 0x3ec09480ea825f 0xc1c050870901fa 0x4bc18482c105e6 0x10ac20940eb85b2) (w 0x284075822881f7 0x36601080d881d7 0x3ac1a486ff055a 0x99442140eb8142)) (q (w 0x1bc23f412f8706 0x334004808d00e2 0x2643d4406f8192 0x23604b852e80e3) (w 0x222a16cc1df0b01 0x7043b342e786ce 0x13fc26e845c85e7 0x2642974305856e))) (q (q (w 0x6bc11c84b4860f 0x25c48b823704a6 0x17bc297807700f2 0x24544084077860e) (w 0x1de18385ef00ee 0xfe203cc44d0009 0x68c12841af8842 0x115c27242378f76)) (q (w 0x94622385688473 0x94e171831b08d1 0x144a171c3fb10dd 0x10d425543078a06) (w 0x76c38a431b8942 0x1f9c297434183ce 0x8cc0e280168687 0x5e0b8887505fe))))) (q (q (q (q (w 0x62a17fc4a508fd 0x1f2c2d4436582aa 0xaac0e6437f8b16 0x14dc1318564839b) (w 0x1d442943838a86 0x4fc3e3407581a2 0xb6a068c29d052a 0x136c18e84c50056)) (q (w 0xfca09fc3230e2a 0x38c297432387b6 0x38c0a4438581ee 0xe120a4c6450a5e) (w 0xe1211ac0e9046a 0xe642f94385811a 0x5241c243958756 0x3a40468543072a))) (q (q (w 0x714056813e811b 0xf641eb822f0466 0x1ecc20383b508f6 0x5c416283690442) (w 0xd0c2f740ad8912 0x8dc07c408d811a 0x52643786cc827f 0x1cba110c2b107cd)) (q (w 0x8be14e829704f2 0x74283816f112d 0x41436e401d858e 0x29e05380c90afa) (w 0x13441c6811f0785 0x79c28f85230662 0xd0e231846b08ba 0x11041988341075d)))) (q (q (q (w 0x12aa1a1c7e50686 0x148a1b4c4a30716 0x3b411b438589ae 0xc9c0f3846a81db) (w 0xe2e238845c83cf 0x34414b81f90f8d 0x1edc121856681a3 0x14402780230042)) (q (w 0x22b2121c53b00a6 0x1bca1cac53b0892 0x14da1d7c0250042 0x90c2b2839504ba) (w 0xf66380851c87af 0xfbe06981350a49 0x894258839b0a91 0x89412d8532844b))) (q (q (w 0xf5c12183950a6e 0x1522112c0030a4a 0x362121c3a9072e 0x120c2c240d9813e) (w 0x9840da838f0a2a 0x35409a852f0706 0x7c0108003013a 0x6d600185250a6e)) (q (w 0xe3e1d583990a91 0xd8a0dac0d90369 0x118a1b1c0250042 0xc29243958876) (w 0xd242418222872f 0xea60018525071e 0x14dc28e86f10449 0xc0da853d0752)))))) (q (q (q (q (q (w 0x57e044815e8753 0x3240668009098d 0x1d9c136812309f2 0xf5e2a3854f002a) (w 0x9401083a909d1 0x92419b80728753 0x2c09287670cea 0x3240e0814b00ae)) (q (w 0x29c46782330196 0x1ce41b185530156 0x153c00a853703fe 0x6d429e80030aaa) (w 0x15e04282250916 0x15c00180a10a49 0xa408340578752 0xb40b684cd099e))) (q (q (w 0x8942a3854f002a 0x1ce284850b0382 0x52c2ac843107c5 0x1cc298817710c6) (w 0x142c28484ef0abe 0x151c2a7855b058e 0xc2aa80250046 0x1012039c1c105a2)) (q (w 0x2417d414b8246 0x151c00a857d020e 0x14dc42f855882db 0x3439c81b587ca) (w 0x2e11280090016 0x22400780110369 0x5b433a800b0196 0x5c40b985310296)))) (q (q (q (w 0x1554168835b00e6 0xcd419b84790006 0x1e4c05582330382 0x3e112848b08fa) (w 0x157c0b884330685 0x14dc28a87230a62 0x1594255825d0872 0x150c13685250e22)) (q (w 0x7c2a381250776 0x134400182250046 0x70400a84df09f6 0x132401a40738a9e) (w 0x1cc06480cd0012 0x153c00a84d909a6 0x2260e082250a8e 0x1154065c4690abd))) (q (q (w 0x33402c805b0982 0x3c1da80890246 0xcd43c9823304d2 0x2ac23e8475066e) (w 0xc2aa851d05a2 0x892007c2250916 0x9a4001851d1142 0x164129855e8113)) (q (w 0x14c400584230df6 0x7041ff83fd02e2 0x7c2a782bd0112 0xd5c1da82d1004a) (w 0xc2aa800f0dc6 0x124c02b83510702 0x14f4112848b0156 0x16402d80ca8113))))) (q (q (q (q (w 0x153c0e083ff0df6 0x139c037405985a2 0x132c1eb811d00b7 0x824102884b038a) (w 0x1bdc23b81ff040e 0x14c400580590466 0x2242ac801707a2 0x1b8c2a3854f002a)) (q (w 0xe040078357076a 0x2ac249805706a2 0x1554112848b0a7a 0xbe415b40178006) (w 0x10c400583e108c6 0x218c2098559079e 0x8c2a3854f083e 0x7202cc2d1004a))) (q (q (w 0x164298802d0052 0x130427084550abe 0x156c16385070a12 0x151c00a8269002e) (w 0xed4371851d05a2 0xe0400783570766 0x2ac249805706a2 0x1554112848b0a7a)) (q (w 0x153c20e40178006 0x157a00ec2250a8e 0x141c28484e100b2 0x70c0ba855b058e) (w 0x16a014c2d1044a 0x2c33a84cb0246 0x82400e85310052 0x8b423b847b040e)))) (q (q (q (w 0x5400b8793119e 0xecc1da86e30a8e 0xd441c0800f06ae 0x14f4055849300ae) (w 0xc2aa82250916 0x14dc47287b68017 0x1e4c4678017840a 0x8940298051009e)) (q (w 0x13c0ff8016803b 0x5e112805300a2 0x70403984a50ecd 0x5400e80170466) (w 0x894055848b0a9e 0x159409183b3076a 0xc29281250e22 0x3c1ab800b019a))) (q (q (w 0x15c1a883810156 0x122c2aa853d0926 0xbca005c003044a 0x233c2b2823304ba) (w 0x28429b871103fe 0x3242928123024a 0x2ac0058085014e 0xc2aa854f002a)) (q (w 0x2e112848b0a7a 0x2e00583af0aa5 0xfba007c2430961 0x2c04f801f0042) (w 0x10bc43d40178006 0x159430d84b50abe 0x76001852f04b2 0x14c400e81eb0445)))))))) (q (q (q (q (q (q (q (w 0x27c02b837b0a96 0x5c00185550016 0x3ac1d6812e803b 0x34c114814702c2) (w 0x27c00b852f003a 0x13c00f80210006 0x2c02b837b00a2 0x2143cd8738802f)) (q (w 0x113c2a482c10eca 0x19ec0eb85150e3a 0x10bc2af832108d6 0x8c00f8243096a) (w 0x15c1bd854b0aaa 0xc29780170a6e 0x5c1c1800b044a 0x10bc0ac880a803b))) (q (q (w 0x1c7425b855901f6 0x14541c182630c36 0x14c405682610ab6 0x151c2a78015003a) (w 0x155424980250046 0xdb42a9837b0a96 0x14bc00b853700ae 0x5600582250006)) (q (w 0x3f403e80410a91 0x145404e8135071e 0x97413385250f6e 0xc0298051009e) (w 0x5400b85370016 0x5638885248017 0x2e005800f0ac9 0xd8200bc3030629)))) (q (q (q (w 0x76005833906ce 0x144027872d0f6d 0x50c12b402180a6 0x8c38d853c8047) (w 0x894102801f0016 0x159c010801d0aa6 0x1e2c292401f8a86 0x154c09081eb0006)) (q (w 0x7600f8225003a 0x14ac005837701b1 0x1d242b2401d803a 0x2c001862b04ba) (w 0xc292801d0a6e 0x7e2b385430e5a 0xe5c14687490705 0x2e005801d003e))) (q (q (w 0x7600584990ac1 0x89405581250199 0x2c041851c803f 0xcc00f40218006) (w 0x7e001852f0042 0xb3a010c70b0291 0xfec213402387f6 0x13e1ed81488053)) (q (w 0x522028c40f0291 0x10440a440538826 0x1661fd818680af 0x52202dc3fb0309) (w 0x107c0a4406f882e 0x1f620c814880e7 0x522044c4150291 0x5fc0a440a78816))))) (q (q (q (q (w 0x32622f8148815b 0x522065c2cb0291 0x1d8c0a440d382fa 0x3ae0c1814881b3) (w 0x52207dc8830291 0xfec43b411d8e7a 0x4be3ee81488243 0x5220a3c8630291)) (q (w 0x11bc0a4414b8a1a 0x5d61fd893682db 0x5220bec8bb0291 0xfec0e841498646) (w 0x60e005856082ff 0x760c183750039 0x12bc217880308cd 0x215400f8526830b))) (q (q (w 0x14940f588890aee 0x60c012838304b2 0x129c001801d0aaa 0x140431e401d851a) (w 0x15dc25e826904ea 0x74297851d0dde 0x2c112800f0b6e 0xc1d785270306)) (q (w 0x2c3d284fc8017 0x1192001c1830006 0x86c432400b83be 0xab415782f105ea) (w 0x98c294400f8006 0x96400a85b7001e 0x3c00a85b6801f 0x186c04e80dc801f)))) (q (q (q (w 0xb9a00ac0030a4a 0x1cb432a401d873e 0xc02a401f8c76 0x15600187c6804b) (w 0x72a0c1c003039d 0xc3a141878006 0x72600181c8836b 0xab20e5c00305e1)) (q (w 0xc17a41cf8006 0x81e00182a883a3 0x1e3a104c0030c89 0xc336421b8006) (w 0x8b60018808844b 0x432121c0030e89 0xc459410d8006 0x94e001872e8493))) (q (q (w 0x2d212bc00304e5 0xc09640b58006 0x37600180dc825b 0xeda136c0031161) (w 0xc24e42738006 0x19600180648553 0x4fa11bc003046d 0xc076413f8006)) (q (w 0x34600180d081db 0xd32001c003045d 0x2ac04283570666 0xe4014422f8e72) (w 0x1b4a156c197032a 0x1a4012401f803e 0x1a614b81c7021e 0x71e14687210491)))))) (q (q (q (q (q (w 0x1192059c0b30049 0xd920d6c1ad0352 0x15412742af83be 0x7361bd81cc80ab) (w 0x1da414b81f10219 0x1212086c8a704de 0x69c43e41f1879e 0x20e0c4808284df)) (q (w 0xb06155809904e5 0x177a163c78b0b3d 0x14a165c91b04ce 0x24c1a5405382d6) (w 0xb9e1bd8272859f 0xca2178c20505fd 0xbce17c82b7060e 0x17f42aa820f058d))) (q (q (w 0x84c11f42c78596 0x1840c180f6847f 0x155407185cb00c3 0x7b401241839256) (w 0x13540c141ed83ea 0x246c12e859f0c6a 0xd3415888ca8307 0xcf404c814d1042)) (q (w 0xb1c0d3891b00e2 0x1c62aa81830bfa 0x2084165c43b0851 0x246c0d387a9029a) (w 0x60c2fe80710712 0x60c2fe8831058e 0x60c41885fc80e3 0x60c2fe822905eb)))) (q (q (q (w 0xcf43ab84aa85f7 0x232c2aa843b0562 0xbd417d814d1042 0x17f40388635094a) (w 0xb1c0d3891b0306 0xe341e140718d6a 0x9b41544183863a 0xc3c18984008553)) (q (w 0xbd6225862e858f 0xb1a171c2e30d3d 0xb6a163c35508f2 0x2ac1ad42fb8066) (w 0x1a4c1ca869085ff 0xc0e189830d0842 0xa6215cc8810571 0x75c0f286490286))) (q (q (w 0x11b413486931036 0xd7c05180b70c2a 0xd1a05bc68f0672 0x741cf868f0236) (w 0x76188830f06ee 0xdb41a58093062d 0x2741a6411b8672 0xc341df83890b32)) (q (w 0x1a3c1aa83330622 0x134188830f0236 0x21439486488237 0xae2183c21d04c6) (w 0x28c1838159029e 0xd6c34d847d066e 0xddc05b801d06aa 0xc44187811b00e2))))) (q (q (q (q (w 0xac433082e90a9a 0x1c9c1df401d809a 0xc4c186869308c6 0xac00e40b78622) (w 0x15e416d82d7004e 0x76187830d05f6 0x10bc21d84b70d35 0x1a4c1df84630712)) (q (w 0xae1888313061a 0x46e217866b0d25 0xac348807d023a 0xae00e85bb05c6) (w 0xc3401582b105ad 0x58c0a4402b861e 0x10ec373869a823b 0x7842ec811d0d22))) (q (q (w 0xb8c335881b085e 0xac038801d0b76 0x1cb4317401d8d26 0x1b9c34d869f04ba) (w 0x74324802b00e2 0x1418b401d8236 0x46e1b980708057 0x1c209ec13d00e1)) (q (w 0xddc038414f86ea 0xae61d3807083c3 0x1c209dc13b00e1 0xe840384137826e) (w 0xc561958070860f 0x1c218bc3a300e1 0xcb4038431d873a 0xca61b380708647)))) (q (q (q (w 0x1c20a1c14300e1 0xe4c038432b8722 0x4c60988070865b 0x1c20a2c14500e1) (w 0xf3403841418282 0xd0e1e28070866f 0x1c21abc3c700e1 0xf2c03843618792)) (q (w 0xd8e1dc838080e3 0xdfa1b2c3b90761 0x12344754367848a 0x906081824086e7) (w 0x12c418b832d0055 0xc3c16340b7816e 0x1182163c48d0622 0x1ac1a1437583aa))) (q (q (w 0xcac015406b86ae 0x94035802b863a 0x12f425c811703aa 0x1ae194833906be) (w 0x1a7a065c0cb06b9 0xac1a3406b80d6 0xc4c18683948057 0x75605b869b022f)) (q (w 0xd0e037804f0ea9 0x114217843b0aae 0xbac174804b0092 0xb8c05b869b05da) (w 0xd1e335801d0cfa 0xb840b2809f0079 0xaf406c827305ca 0x126201ec11b0582))))))) (q (q (q (q (q (q (w 0x45c34942c1829e 0x45e34880b70d36 0x6d40a2806300e1 0x6dc0dc817f097e) (w 0x110c0eb85d902ce 0xc34231881b085e 0x1a4c05b869b0626 0x1a4c08b83470bee)) (q (w 0xf6037803c80e3 0xb5c19982b10055 0x1c401e867d06aa 0x17dc188830f061a) (w 0x1a5c3478489068e 0x1a4c03581170582 0xb1c08e402b8d3e 0x110c0f285d90b76))) (q (q (w 0x1924231881b085e 0x1a3c189830d0056 0x1a6c349806b022e 0x5f42dd402b816e) (w 0xb6c05580330c2a 0x19f416682c706b6 0xac0f0811b0af2 0x45c16086970912)) (q (w 0xc3c186806b0d1e 0xb5c33e402b8622 0xc3c18682b1057a 0xce41aa868e80d7) (w 0x1664050834d0666 0xc3c18683bf0712 0x1ae035802b0622 0xbd2015c82d0055)))) (q (q (q (w 0xd5412e86150666 0x1a3c3868579045e 0xac1c483190b32 0x2dc34d8311061e) (w 0x3640a682bd009e 0x17dc00e867d05c6 0x754348401d80d6 0x13da00ec693003a)) (q (w 0x122c2fb86150d42 0x124022801d009a 0xbb417582e90096 0x743d28696803b) (w 0x7437786968057 0xc0c17d85ba808b 0x2dc34d830f061a 0xac33e801d0d2e))) (q (q (w 0x1a5c24b80450af2 0x594048401d803a 0x116c0ec84688057 0x12612c8570808b) (w 0x814025c2690f25 0x1c6055823280d7 0x1f0a048c01d0f31 0x7428740b7803a)) (q (w 0x59e00e84da822f 0xbba0bec01d09a1 0x74198417f803a 0x6de00e8714836b) (w 0x1d9a0dcc01d10d5 0x7437441d5803a 0x8be00e84f283b3 0x902093c01d024d))))) (q (q (q (q (w 0x741a04233803a 0x14622a8050803b 0xd2120c2710bd5 0x140c08b42c79092) (w 0x32a170c2b7022f 0x82c24240cb8672 0x186073806085c7 0x1d720ccc0390331)) (q (w 0xb5417942e5888a 0xf9c2358631001a 0x10fc0ab81df0322 0xc7c006830485ab) (w 0x209c41e83e70642 0xb5423584650322 0xba60ef8157087e 0x22fc2d542eb909a))) (q (q (w 0x224027805685db 0x231c462823685df 0x1040cf42378f3e 0xfc1128054833f) (w 0x67c46080e7027e 0x16ac3cf823701da 0x129c12e891d0c82 0x39e05688b880ab)) (q (w 0x161a076c7090a49 0x164209fc5b311ca 0x7841ab408d811a 0x89613186d0833f) (w 0x89411bc7110b49 0x5040888024844b 0x50610984848223 0x36a109c3290e05)))) (q (q (q (w 0x19e1a7830100ce 0xa13cc2791129 0xf62001c17b025a 0x882001c003047e) (w 0x2bc0c5417b829a 0x62e12d863c815f 0x176a110c2b90961 0x76211fc4b10616)) (q (w 0x5443ef880d06d2 0x17320ecc43b0406 0x2b215cc7471086 0x8ba179c16b0806) (w 0x1a414a405f80be 0x119402f846280d3 0x14b41e8845c80bf 0x14423142f587c2))) (q (q (w 0x14621783eb07d2 0xd32033c067066d 0x6fc11742fb84da 0x9b41a4422f88c6) (w 0xc0e3ec85148603 0x33a15cc2450571 0x33e15b8011001a 0x162215bc455106d)) (q (w 0x8fc15c85d10b2e 0xce419483488573 0x174c13a8302860b 0x162405f85d10572) (w 0x8fe42185e9047e 0xd7a05cc0b90451 0xd8215cc3390652 0xadc14c430380c6)))))) (q (q (q (q (q (w 0xc3640285ae856f 0x6da0f1c1e30eb5 0xdcc1ad83350152 0x17406641b7858a) (w 0x12c2017c02f05b6 0x1cc0cc405d8b36 0xa7413f8252861f 0x9f43a74311852e)) (q (w 0xfd2188c311025a 0xa1c1264313840e 0xbd617a8464850f 0x17d430188d511b9) (w 0x20c24c814f06f2 0x63a041c4930bde 0x20c39b85eb02e2 0x5c43cb82ee82e3))) (q (q (w 0x5c630188db0066 0x181a0c7c43b0f71 0xc840c2c18f030a 0x5c60b885ff0c06) (w 0x16bc43481850bfd 0x5c6301832102e2 0x922090c1210105 0x20c2c5817103ae)) (q (w 0x20c09084b28107 0x8fa041c499029e 0x1bbc2b641218486 0x8fa041c6090106) (w 0xe344174171845a 0xac41c48472830b 0x17ba0c7c34b0692 0x40436e422d84ca)))) (q (q (q (w 0x110c2324105820a 0x8a40d880f285df 0x45412185ab012a 0x25614e82970436) (w 0x4560e484bd05d9 0x72c0e883650581 0xd1424c41b18e12 0x6c4124851c8393)) (q (w 0x25604a8709022a 0x149a08ac163047d 0x12620b1c223041e 0xcfa0b1c1630e2e) (w 0xb5a00ec433003a 0x118a0d8c2db0a7e 0xfda0dfc46b037e 0x72e2178443108e))) (q (q (w 0x12c41968317065d 0x6660a681988487 0xcba124c1df10fd 0xe6c2b442d78616) (w 0xf0216bc2d70962 0xcf400342db9252 0xaa618382a8862f 0x12bc258832d0811)) (q (w 0xcb639285b68633 0x15625380550f39 0x1142084c10b0211 0x8fa085c1c3038a) (w 0x1c2400341a38346 0xcbe1128602838b 0x99c36843318caa 0xc0c00b83608667))))) (q (q (q (q (w 0xc0e12c863a802f 0x1c44368825f038d 0x71c12b863a838f 0x95e0e28602838f) (w 0x1b4c0e38655044a 0x15442bf41c78b4a 0x7de0fb823e844b 0x8fa0b0c161047d)) (q (w 0x113c11f41f583ea 0xcfe226823e866b 0x7ea020c041047d 0x69c02141fb834e) (w 0x5a60d381688087 0x8fa0f9c1f3047d 0x69c22941b38366 0x7be0f7823e8683))) (q (q (w 0x8fa01fc03f047d 0x86c11f42818502 0x6960d381a48437 0x8fa1a2c787047d) (w 0x69c4084347916e 0x2ee0d380ba8693 0x9aa032c065047d 0x1e411f426b834e)) (q (w 0x6be0d7823e80f3 0x8fa0b6c16d047d 0x7b411f411d823a 0xd561d2823e83db) (w 0x8fa05fc1a7017d 0xc6411f4095812a 0x8fe338823e834f 0x372030c06106a9)))) (q (q (q (w 0x3a10fc20f043e 0x9b424243198132 0x16002800e86ab 0x3b21aec709001d) (w 0x1c2410340a18142 0x16421afc0a105f6 0xd7c1ae852f0b96 0x58c025829486c3)) (q (w 0x8a438c81b303fa 0x12bc16b822301de 0x1bbc40e8361012a 0x12e1af81c906be) (w 0xd1204ac1c70b89 0x12aa04cc20f0132 0x3be10e87df0ec2 0x4b413b81ef0529))) (q (q (w 0x1ec0e7416382e2 0x1ee027881d05c6 0x52a090c1430241 0xdbc48b414b8672) (w 0x1644076858b04c6 0x6ce136844a82e3 0xd9a0b8c7cd02e1 0x129c0b8858f01da)) (q (w 0x1ff402840ed8baa 0x6f422840518562 0x42e08584650376 0x20f40a8838b02f1) (w 0x10fc0ab82d9104e 0x4f609e80ec82e3 0x1ee20bcc3190445 0x6f60ef81bb8886)))))))))) (q (q (q (q (w 0x182448980550db1 0x2ca02ac0ed05da 0x44406d80d7006e 0x36e18380ec8167) (w 0x734049833d10b5 0x2740764111857a 0x73615489168393 0x3b200ec4410039)) (q (w 0x1c2428d4137826e 0x1862e58060839f 0x9de158814d1195 0x181a154c04d1049) (w 0x12ec02a422d845a 0xb6625e805485af 0x191c32c81bd0ca9 0x9d4133823e85c7))) (q (q (w 0x5402a82630a5e 0x8fe10682150a52 0x11a423181db0039 0x4241d984c108aa) (w 0x9d40038321077e 0xe241b6852700aa 0x37400a834b09fa 0x81c241809d10b6)) (q (w 0x8442a282f7053e 0x8fc28d820d0a52 0x98c00a4007842a 0x83429480070a5e) (w 0x8842db4007842a 0x14a4396852f04c6 0x15410a8007041a 0x560418604800f)))) (q (q (q (w 0x761e9843707c5 0x43c03a83050181 0x20e387805480eb 0x3b204ec0c900a9) (w 0xe6c07640c18732 0x42612f863c8193 0x15207ec0fd01d9 0x48402a410f850a)) (q (w 0x3ce07980ec8243 0x1520edc7d100a9 0xc4402a42218e5a 0xa1625c8054847f) (w 0x1520d1c1a3050d 0x85429442878f6a 0x6c05e853885db 0x99c36a40198032))) (q (q (w 0xbde38080548037 0x82c0e980690479 0x216400380ec80d3 0x25e04b85b6800f) (w 0x1a2a030c21500c1 0x1842db41d390ce 0x3a41318261012e 0x152030c0ed051a)) (q (w 0x68e01280978346 0x12bc19a83df0009 0x16030826101da 0xb5a030c32b0d39) (w 0x986232823d88aa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(1,106115154387097),(2,532533),(3,810746349486055489),(5,508967238280519721),(7,1196097),(10,12080578612),(11,990901879922860128),(12,12214247431),(13,1135043453592707117),(14,58830650449956),(15,7516717114),(16,16711983206),(17,13423403111),(18,11678236816),(20,1117020815994978407),(21,1031423831812808851),(22,436871705521209361),(23,328801257382920209),(26,9740205152083120300036),(30,1031434827733975136),(31,86321394720812),(32,112710479093804),(33,112159850864685),(34,508963388110790701),(36,837753101963763736),(37,16711589932),(38,974901),(39,15369789542),(40,71637304308223793420697673),(41,1044959371652284455),(42,254),(43,1071984269830963302),(44,100067236438119),(45,95668787273831),(46,253),(47,2292184664664640061592714541776902),(48,1135028615823458400),(50,8560050449808729817132),(51,66498889973052343808327776),(52,106115624263861),(53,860235361543446553),(54,1338775219638260244997492724252676),(55,128108474212454),(56,4353823444802960932889),(57,128106594902118),(58,8117387136085271961696),(59,105564190449728),(60,1067479020399124524),(61,125906363785318),(62,128108473950310),(65,63),(68,136904835899494),(69,64877494984711),(70,16913006656),(71,138550948823105),(72,163424709612943488351884935172),(74,917544),(75,102816284008492),(76,125906229289004),(78,16040452198),(80,1482901),(82,531454995149824019),(83,131407277514854),(86,100616656707686),(87,55315034657855527914381348),(89,65288746551240207293907040),(90,65289927142860925175013524),(91,34154478955102280763031558),(92,99515734786088),(93,138550545227821),(94,30240126844950),(95,138550545178669),(96,1810651),(97,117659959255191),(100,16980353243),(101,14430052454),(103,11953832472922518978585),(104,869297543762411673),(105,96218610196582),(108,125907571605606),(109,1810528),(110,14765162642),(115,869297544702009446),(116,138551351525429),(117,8560307172580884021350),(118,156),(119,4381309996274804606500144928858148),(120,2072672),(121,87971266199692),(125,16711491686),(126,120957017686156),(130,391847256132952095),(131,34636696854536),(132,102262970974253),(133,508966135212187695),(134,106115422937257),(135,12819325111),(136,125907571646617),(137,563006585048506409),(138,125905424130092),(139,1463728159052103746),(141,14564270176),(142,1062975417483051052),(144,106113140523052),(147,19344510362924130062434310),(150,106114550341785),(151,1031417234541658214),(152,106113677910112),(155,10805780576),(157,88521223315552),(158,12953329760),(159,99517077078056),(160,124258908299411),(161,106113677860960),(162,106113677795424),(163,1031433177661751398),(164,1062975417483559014),(165,118210990096486),(167,16711884896),(168,59380406231075),(175,454892702778204165),(176,99517145063468),(177,106115154255916),(179,1765436344710070278),(180,125355601207341),(182,1031432078149599276),(184,34156250040720328659148841),(186,963875881360351296),(187,10847144907794660253730),(188,12148162625),(189,108312969183333),(190,1841997538375368710),(191,1837526928123854914),(192,119860459274312),(193,563003284903239712),(194,563017031214702669),(195,131403519107230),(197,102262634881069),(198,119861130395734),(199,7969939277136524050533),(204,70125113921492577663721509),(205,12214829110),(207,120957017727072),(208,49516217569339215357416406451875053602),(209,842270997457535020),(210,11476983853),(211,1139516265283977260),(214,62129789313061),(215,9187541524126652244012),(216,11953940563712092479558),(217,15168135351),(218,1769972933713297474),(219,1315888263552598450917190089326914755518136326),(220,18777434771307309832073100795773583364),(221,4612194978516494057517),(222,4612194978516494032937),(223,62129655382063),(226,1482864),(227,1384560),(228,1253525),(229,69219341984063878125723757),(230,1135025866238853173),(231,12148080680),(232,1794194),(233,623982230666113862782635245593),(234,19345137664821423367127046),(236,20771479596517730233115709727635087366),(237,15973490875),(240,14563876960),(241,508966138030694417),(243,508966138030661649),(245,12148170810),(246,97318121750572),(247,106114751782956),(248,14094319715),(249,106114751733804),(250,97318121644076),(251,106114751537196),(253,797232802831663149),(257,454892702174224403),(259,1613970),(260,120958829879444),(265,14430027872),(269,106114751643692),(271,120958427226277),(272,1581243),(274,12147621912),(278,1135012671293653037),(279,18777536138788881991925838679640244230),(281,2324496937013815148550),(282,623988277804180849720545509429),(283,2072688),(284,531486885618180166),(286,1556591),(287,12953395353),(288,12214255668),(289,139098422247448),(292,508967237810757673),(293,55531578957860),(296,842272647127695384),(297,106114751733918),(299,917556),(304,104461188825136),(309,138551351525421),(310,211),(311,16980410413),(312,12215296054),(313,125908578541716),(315,887299844690813029),(316,869295344537821337),(320,102816619552812),(321,4169459609948582846505),(322,238),(323,1532087),(327,92363339210797),(328,508942496181854240),(335,1196099),(340,100067638714487),(341,1630354),(342,614087174751281763766183796839),(343,508935897971236902),(346,125358956970084),(347,8818412966425591160940),(348,14429634656),(352,2039904),(355,22972247214594934089785348),(356,179227241136199),(357,563012082607030308),(358,14362935495),(359,972892981387534483),(362,508962289672888361),(363,1949886),(364,190),(365,12913157748044910034974),(366,15369715909),(368,32039854976034099578814468),(369,76169706198095580891553833),(370,563006585048506404),(371,125907571515540),(372,508962839764246569),(373,508962286921424937),(374,102816418258996),(375,563012083210649645),(376,4612217497064990793783),(377,6752269531131862171749),(378,110620881945343517501292590),(379,1581239),(381,14765555860),(382,4161200135),(383,4353854987593880887321),(384,14765719700),(385,102262970908737),(386,120960708673632),(388,125357748953229),(389,2072781),(390,54407860475112470654386221),(391,60755016450748669288915046),(393,1044961022799282322),(394,114912724066400),(395,1728624),(397,68726658211932),(398,14832738400),(401,114912455172192),(404,14564384864),(405,14832853088),(406,138550613057660),(407,12080513089),(408,12886376560),(409,138545981726765),(411,990910679237263456),(415,130307497500716),(416,138554371571757),(417,129757741654118),(419,1031427131152957484),(420,138551350435885),(425,124259512311955),(426,1851570),(427,120960775880800),(430,1482817),(433,9150562459340244189281),(436,68726725288027),(440,105563385143360),(442,16040583271),(450,3006729),(458,563012083211083856),(494,99516070993985),(513,531485236082286630),(518,99517144924204),(525,130307430383661),(532,563009333827960868),(542,973056536625236998775969464324),(552,34088551882790),(556,153826074712310752356334116195437035700228),(560,16040444007),(566,34088551882774),(569,563009333827960900),(584,391851654649405465),(586,1062975421309206692),(589,16712007833),(609,22972247214591635689095172),(625,3763523139640452431888),(629,486444288650280980),(632,3219755),(644,3252551),(653,11275485224),(656,15302017124),(660,12080791604),(663,12886097984),(686,7416487432919978786868),(710,945853785531260964),(714,16644194424),(717,2072797),(731,16912629884),(734,119860459012136),(764,119860459110452),(779,119860459126838),(781,1810556),(789,12483444794),(846,138553096503420),(859,76170074934833517368721444),(864,1135043460841013357),(879,508963389318815791),(881,391858252256043033),(894,1044931881915711525),(900,1482899),(917,120960977666196),(920,2150175607069896720337866078683142),(924,30240126828564),(942,59380540940324),(949,463901001410486308),(951,4169401049959085973529),(952,67627213692964),(957,508963389520125997),(961,508960090381426720),(962,508960089106317320),(966,12148162713),(969,391847256133091353),(983,391843405828882440),(1003,106115691372688),(1005,4169401049958616137759),(1009,495452589698629654),(1012,4169401049958951755801),(1019,436889300727177233),(1020,531481387657117734),(1024,508967237542551600),(1033,819722210310119483),(1038,12282405012),(1039,328785315336847385),(1041,837768495126552628),(1049,508936997617082376),(1050,436879402505281544),(1052,99516809379952),(1056,100617461989524),(1058,125906229297196),(1059,125906229436460),(1062,4169428086949006385193),(1071,125906229469332),(1072,120960776036500),(1074,119860459159610),(1080,8560081976655388672039),(1081,106114214789265),(1084,4169428084752130842692),(1095,463918595744276488),(1101,4353823453049633685526),(1103,59380406312996),(1106,563012082741321764),(1109,1076429038002413616),(1121,1031443076018151572),(1124,12550840468),(1125,563012082606833700),(1135,76169041809067450147610660),(1136,91812442480676),(1140,12282405017),(1149,1031445275444060308),(1162,16980115520),(1163,138551351279669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xb3a030c31d00c1 0x34163426384da 0xa8615082e0801b 0x41211ac235122d) (w 0xbf421e41058206 0x22e04581b6858f 0x152077c15901dd 0x9d402a41b784f6)) (q (w 0x9ee145805484eb 0x15213ec27d00a9 0xa2402a427f84fe 0x38e07180ec80ab) (w 0x3b2072c0e501d9 0x38407640df81be 0xa261d580ec81c3 0x3b2020c04101d9))) (q (q (w 0x4d4076409b8136 0x4ce09980ec826b 0x3b209cc13901d9 0x4ac076403f807e) (w 0x4a609480ec8257 0x3b209dc13b01d9 0x3d407640f781ee 0x3b607c80ec81eb)) (q (w 0x118c07cc4550509 0xa141ba82d88517 0x69e0d38658850b 0xb3e22a826905ad) (w 0x1cc2170c23d08c5 0x190c2a08239030a 0x5d448a8659029e 0xde432382c50caa)))) (q (q (q (w 0xd6c23a836b0c9a 0xb143fb817506b2 0xde4323836b0c9a 0x8e60a7837d0ae6) (w 0x195411c845b0fc5 0x19341bc8647058a 0x10bc0d7423986d6 0xac42da8045037e)) (q (w 0xdf42b988790ede 0xb1432a814f0642 0xdac32683790c8e 0x196422d83950ca2) (w 0x19540a78321122a 0x22a022c3790c8e 0x115c16287f70e62 0x10ec1f084630566))) (q (q (w 0xb5a045c32107a2 0x60c0d841af821e 0x223c0be80c70a0a 0x2a4022808b0fee) (w 0x15cc32185410472 0xc8448a865906fa 0xb1432a8175029e 0xdac32683790c8e)) (q (w 0x22e07d85b4808b 0x3aa054c04501f5 0xb34027833d0282 0x114044836b06f2) (w 0x762054c0a90a5e 0x19440a7854102b2 0x195448a86590152 0xdf42b983790c8e))))) (q (q (q (q (w 0x54171804a8153 0x53c1bc84930152 0x1264022808b122a 0x13c40d081b4808b) (w 0x100c0f4817309ea 0x11941e8804d0216 0x9741338463064e 0x22e21d818506d2)) (q (w 0x2a60e480db069d 0x17a063c0c10e55 0x243c240fb88aa 0x32c32640118022) (w 0x3b601f80ec8197 0x227c0a680a1044d 0x1b520a0c43b0f26 0x9f401241098212))) (q (q (w 0xc2407e417384fe 0x28406d830082eb 0x68617c82a08307 0x188a0d8c1750151) (w 0x8040ff863f01ce 0x766071824e81cf 0x181a0f4c0050cb1 0x27416b4201800a)) (q (w 0xa6c04e81fa8473 0x1f5c001816305ae 0xbb44114003826a 0x166c04ec0050c0e) (w 0x3a04ec09d0962 0x182a007c09d041e 0x16da04ec62304be 0x26c1144163841e)))) (q (q (q (w 0x17ac17f856c83f7 0x9f601f8024841f 0xad206fc0df049d 0x326258830b0192) (w 0x148202ac05501bd 0x28411140df8e12 0x9340d2823a8447 0x51443941a5821e)) (q (w 0x4e4012423b82e6 0x1a60db8068849b 0x3f2038c48b00e1 0x92020c2890082) (w 0x46c0ba424f8472 0x2840c180db05f6 0x5a60b4822882eb 0xace09e821b0539))) (q (q (w 0x17fa15ac1b7052d 0x1942162c0df000a 0x17fa162c2c50442 0x32436180df04ba) (w 0x53c06d83568193 0xb14064863681bf 0x7840e481b08193 0xb7c19b414f81b6)) (q (w 0x4f413a82968363 0xb2c1c48234858b 0x32432a8159094e 0x17ba16fc5b5026e) (w 0x5d616f813702ea 0x15404b827d01f9 0xcac18e85f884fb 0x14a216fc175000a)))))) (q (q (q (q (q (w 0x3dc04782e381c6 0x14253813705be 0x7840c181c902ea 0x116022865682eb) (w 0x69a16fc0050029 0x181a17cc175000a 0xbe40f0818301e2 0x3c42e442f982ea)) (q (w 0xbfe16a86d085fb 0x3c406482f902ea 0x5ea0bac17505fa 0x12c11482fb0d82) (w 0xb7c06480db0142 0x207a025c0f1008a 0x130c166842b00a6 0x3bc0af83290236))) (q (q (w 0xf8c12583cf08f6 0x12a410188cb02a2 0x124c0ac82cb0eba 0x8a2029c0c90876) (w 0x36c05082fb04ee 0x12c32a80530bde 0x5d42b985410192 0x3b2025c0f10cb2)) (q (w 0x154012813b05c6 0x36c12c85ed012e 0x3c0bc800f000a 0x160a076c04b00a7) (w 0x5340e940ef8486 0x28418082290236 0x3bc06d86d10c0e 0x12c07880ed000a)))) (q (q (q (w 0xb5432a404b82ea 0xbfa076c0c90096 0x324025826501e2 0xd742d7404b81da) (w 0x12c076c5b5000a 0x4ee16784648097 0x8d20a8c20d02f1 0x56606d84a7026e)) (q (w 0x9c08380fb05ad 0x3ee1348189032a 0x824083c1d90a5d 0xc940ea407780ee) (w 0x75c0f6846b01fe 0x9a40b5807701f6 0x41a07dc79300e2 0x1920bac10f0422))) (q (q (w 0x1dc16b80ff014e 0x2f413481d502d6 0x8c051802f08da 0x150410982b90586) (w 0x189c0ba860d01b6 0x3ec326402385a2 0x36c02285410046 0x5d4306810b03fe)) (q (w 0x46c0e640238c4e 0x10ec12e80230c8e 0x19542b985ef094e 0x17bc064804b02b2) (w 0x7f404187928047 0x89c2b9864d0c1a 0x2840f083291082 0x12c01181610306))))) (q (q (q (q (w 0x4dc0a74023834e 0x4dc0d880a8805f 0x193410981e101b6 0x18c19b4083805e) (w 0xaec06180f50086 0x4dc0e480a901aa 0xd4401d81e101b6 0x12c011802f0106)) (q (w 0x2cc13d82d8805f 0x12c0f0802f06e2 0x5041348106805f 0x9ac182820d0c9a) (w 0x15cc13385ef0142 0x196406d860d005e 0x3c432a80c90046 0x82c0d2826a805f))) (q (q (w 0xbc01182670bde 0x7ea011c0f10cb2 0x1540d1402f82c2 0x12e01782008077) (w 0x122031c0050ad9 0x20e2b6816104a2 0x14e011826500a5 0x14029835d0c0d)) (q (w 0xaca011c0f10046 0x14e16c802304fe 0x36c011813d033d 0x26e04d8168814f) (w 0x6c011813d01bd 0x3aa00dc053002a 0xb34184834d0902 0xc5402140a98856)))) (q (q (q (w 0x10e08d83370646 0x1b5402181130151 0xc1407e82c10b8e 0x36c00d80a100d2) (w 0x8c064813d00a6 0x2ce17b86228037 0xca415c807506ad 0xa640eb826080eb)) (q (w 0x18603083568187 0x97c2f640d583c2 0x8c13a82670136 0x37c12f857081bf) (w 0x2a206fc02304ea 0x3f40eb80430ed6 0x15b40508299060a 0x37c05380db04ce))) (q (q (w 0x8ac2498023027a 0x32402981570036 0x26c13385ae8087 0x10e02980430ad6) (w 0x3bc011814301a9 0x48401140438086 0x15fc45582d6814f 0x4f414c40a983ae)) (q (w 0x29c2b781b70152 0x29e02180230192 0x7bc001805b04f1 0x6dc14d81f70436) (w 0x29c07786230286 0x272001c0430046 0x10c0118275036e 0x50c14b405b8006))))))) (q (q (q (q (q (q (w 0x15b202dc05b0046 0x16c2b7826700d2 0x2cc00180430046 0x182a001c0230086) (w 0x97c13a81b705d6 0x10e124845505ae 0x324021826704ad 0x16ca021c0530046)) (q (w 0x10c011825f0442 0x28c15c404380a6 0x8143c986ad0462 0x122c13482750c7e) (w 0x10c011862305b2 0x8c17b80030036 0xa5409881868007 0x96c31f401b852e))) (q (q (w 0x8c11d80028087 0x6c16b400385b2 0xc2c20d81f68037 0x5cc0a284af053a) (w 0xe00180230036 0xea00dc0050119 0x1429440238266 0xec01f80f301c6)) (q (w 0x99401181c904ca 0x2340478063000e 0x1e3410f81fa800f 0x1c1ee808c80a7) (w 0x16c0a8804880b7 0x14a003c007011a 0x7c435b40538c36 0x160c029820080b7)))) (q (q (q (w 0x52003c08d000e 0x33a029c00506ba 0xf8c1c683d3022e 0x18e1b4842907ce) (w 0xf0c18d81a108e5 0x4ec148409d86d2 0x29e197812503ca 0x88c053843b065d)) (q (w 0x234001800f0192 0x5e432c4007800e 0x29e0028607001e 0x1e07680070cb2) (w 0x1a011c02304f9 0xbac0b8400780ba 0x2ce190828a8153 0x7241bd826d031d))) (q (q (w 0x40c0808230819f 0x3560ff810b024e 0x15cc06780b30c8d 0x33e0e386590876) (w 0x32406fc43b0165 0x8bc23540e38006 0x27418f8123023e 0x10a418d80130542)) (q (w 0x4e21d836908e6 0x19422a80ff00bd 0x9a40b5807705ae 0x15040c4879300e2) (w 0x183403980cb008a 0x128422b808a808b 0x1141e883e10542 0x18340ff810b02be))))) (q (q (q (q (w 0x191c21d83690c86 0x17bc009838d0712 0xc3a022c1890a82 0xec23082f303ea) (w 0x844140807708aa 0xe24022810f035e 0x3a407186470026 0x15040c485ef009a)) (q (w 0x32432c8007019e 0x28420640138006 0x1c0e380070026 0x72443080228027) (w 0xa2406085f8808b 0x9641bd85ed008a 0x1406f802f0bea 0xbc0028082805f))) (q (q (w 0x4c00180070192 0x160a017c007038e 0x4c003802f0096 0x1cc01c86fc805f) (w 0x10ec05985f500c6 0x53415640398be2 0x32401c88a500b2 0xe624980070006)) (q (w 0x18c05680730331 0x6bc05984610bea 0xec04b81ed0072 0x17c412c85ed00aa) (w 0x1c21d80530446 0xbc092800f000a 0x71c00980030192 0x4e00980a7000e)))) (q (q (q (w 0xbe09480e101ed 0x8e0e482090045 0xb82009c05d0025 0x9b42c640398642) (w 0x9ac1068227029a 0x196413385ef0142 0xee0648013087e 0x89c0a6826d00b5)) (q (w 0x2ec132800f0142 0x71c06480130076 0xd2003c05d000e 0x1a009c2f5070a) (w 0x237c2e44035847e 0x56c3ae84450356 0x32430182b5046e 0xee0038135006a))) (q (q (w 0xec21f877b0619 0x26a01dc0350192 0x4fa01ac03b006a 0x8840c5403b84be) (w 0xcca025c007002a 0xe3400640538ef6 0x59a02ac09d019a 0x1fe202cc1d5058e)) (q (w 0xb44169802910e2 0x20d41298055004e 0x6e402c80ff023e 0x124c003828d0dbe) (w 0xf441f08003090e 0x4342f580950192 0x17b42d7809503c6 0x5340ab815302ba)))))) (q (q (q (q (q (w 0x181c22282e504be 0x14c29a85f10ada 0xc064804b00ba 0x5ca013c035000e) (w 0xa614a829d0272 0xd60b9812b052d 0x14e01481f904a6 0x21341384055839e)) (q (w 0x9c02a81c500d2 0x8a2013c0c9000e 0x34431f40558142 0x9bc13380bf0b92) (w 0x2f202dc007026a 0x404884ed02ee 0x188c04383d50216 0x13ac0af83e303c6))) (q (q (w 0x2fc073863f021a 0x158c33b85c90b06 0xc04a8267087e 0x3240ad8027000e) (w 0x1b42000c05b04de 0x9c000826705d2 0x30a000c26f0192 0x4d412f85ed04ea)) (q (w 0x4ac126405b888a 0x115417781d70532 0x17e13a81db0472 0x19621483bd00c5) (w 0x1a62228463035a 0x6d408f81bf02cd 0x740318065030a 0x11140f183690ee2)))) (q (q (q (w 0x20d40068012803b 0x11ac18f809100b2 0x70c0528458801b 0x11ac18f800d008e) (w 0x740a9815d0352 0x78c1b4825f00d2 0x17ac1548039088a 0x97c2f68275021a)) (q (w 0x14d4146805b0ada 0x180c2d784450be2 0x9bc30380c9000e 0xe001804b0002) (w 0x3622280a90015 0x9bc30380030c06 0x600080270192 0x28c055814b0bf5))) (q (q (w 0x4e02980068007 0x9bc009803b0b91 0x71400040138002 0xbac40e819a803b) (w 0x4c00080c90142 0x4c00e800d003a 0x86a000c0270192 0x3601481f7006a)) (q (w 0x11b2000c001000e 0xada003c45100da 0x9d411c81db025a 0x7604985288027) (w 0x16c2013c0a10171 0x181a014c56b11d2 0x4fc2d74035865a 0x4050885e8073))))) (q (q (q (q (w 0x5b419080508077 0x42d785f5023a 0x26401d851a808f 0x11c15e816c8097) (w 0x9e00080270b5e 0xec2f682ed06a9 0x13c013825f0072 0x1ac2f640278002)) (q (w 0x12c11082970bf6 0x36c03a813d0482 0x17b201cc001018a 0x17c2d9404b8442) (w 0xe412f804b0076 0x10b2013c095004e 0x6140bf8455048e 0x11e40ea817d00ae))) (q (q (w 0xed40e0816b08ea 0x83c248889b06b2 0xb41b482c30aba 0x1bc001842f01d6) (w 0x3140c4804f0686 0x415485eb0a6a 0x48c28c82da8007 0xb616484e30a12)) (q (w 0xd2c01cc33d0a51 0xd443d78363010a 0x20d41588833005a 0xcc3f4876f0642) (w 0x17ac06280030bea 0x17b412f800c8007 0xa343018003058a 0x442388388007)))) (q (q (q (w 0x83418b8484805b 0x13c016825f0c76 0x18aa016c0010142 0x405083470132) (w 0xe240e584aa8067 0xcc25280dd040e 0xce00080a10132 0x1bc0a688e100ad)) (q (w 0xee000804f01b2 0x18b2025c20d06a9 0x2c22a804b0076 0x110c0ef825f037a) (w 0x4027802d0066 0x3f401e80168017 0x406d80a1027a 0xe01380030016))) (q (q (w 0x2e00080990b29 0x13c005804b0211 0xe00180150002 0x3c005c0390909) (w 0x3e000804f0bde 0x56000884700a9 0x28400a88c904d5 0x1212001c003001e)) (q (w 0x4027826d02c6 0x19a001c0030c0e 0x50c0f081c901b6 0xdec00e8272801f) (w 0x39429440158002 0x4d40e480c101ee 0x72409a80410bf2 0x40278494802f)))))))) (q (q (q (q (q (q (w 0x2c4069812e803b 0x72409a80d7016a 0x17b2013c00106da 0x180c221825f0026) (w 0x11c1984013802e 0x3e414140178312 0x17bc00b85af0662 0x5611680150bea)) (q (w 0x9642f680db0089 0x17bc116801503c2 0x4e001856d0026 0x402780330449) (w 0x97c1108570802b 0x21140004015802a 0x1e3412f81ea802f 0x5400bc09f002e))) (q (q (w 0x12200ac0130006 0x42b9804f0096 0x5940158312805b 0xae000804f00fa) (w 0xd1c04680330605 0x54016809f009e 0xb600080130006 0xce000809f05cd)) (q (w 0x13c12f804b0c4d 0x5401682650002 0xd42c140138026 0x2002001c0030026) (w 0xbdc0014013847a 0x13c108800a802b 0x542f7808f0002 0xfc4000400b8006)))) (q (q (q (w 0xb61f68000802b 0x201ac2bf0001 0xfd40004039867e 0xf616e80008077) (w 0x2022c0790001 0x23ec00040478112 0x14606c80008093 0x2029c06f0001)) (q (w 0x13c0004055828e 0x15e0a48000809f 0x202cc07d0001 0x5b400040218042) (w 0x17e461800080b7 0x2031c2730001 0x4540004065908e 0x1a603d800080cf))) (q (q (w 0x2a000c1110001 0xd02001c00300d2 0x84001400b806a 0xd601e803a8007) (w 0x72406d8049001d 0x2c01d400f83c2 0x2e02c804f00ae 0xaac022803d0029)) (q (w 0x56033804f01d6 0xee00182670019 0x129c01d801b0005 0x121410a829e8077) (w 0x1b8c31486650672 0xa94151804f05e2 0x183c2458575054e 0x196201dc03b0ce6))))) (q (q (q (q (w 0x3601d8005001a 0x3412d82210c7d 0xec00180050cb2 0x17433b400d80ba) (w 0xbdc006c03b001a 0xee0018005011a 0x17c400282f70c85 0x17401d800d00d2)) (q (w 0x19442040058042 0x17c4001400d813e 0x534057829e8043 0x27c01481dd1082) (w 0xc01086430056 0xa61158005018a 0x122c31484a51025 0x19cc30786770096))) (q (q (w 0xee02780030042 0x744040807f0231 0x12140b98025025a 0x65c19d803701a6) (w 0x19c0f98035033a 0x96002804f00b2 0xcec155809300bd 0x14c028801501d6)) (q (w 0xde002804f06f6 0x1042de80c10045 0x9742d981c9026a 0x742022c025000a) (w 0x126027801d06a6 0x41400380b70025 0x87414f87830022 0x85430b8181031a)))) (q (q (q (w 0x12141c480c103fa 0x1241368023029a 0xdb400c80c5009e 0x1e0a008c037000a) (w 0x30430b818101aa 0x10bc0f380230712 0x4e00c804d018a 0x9b4063803d0695)) (q (w 0x9d400f80130022 0x1040128037051a 0x4600281c9026a 0x12141c380e5042d) (w 0x13c432833b0182 0x140e481350082 0x864022825d0022 0x6619583568027))) (q (q (w 0x3e0028013001d 0x16c01a8353040d 0x4e027805900ce 0x3e01d800f0035) (w 0x4c2e482450021 0x46007803b03d2 0x3f401f8173049d 0x4d40e480c1005e)) (q (w 0x4d4020869d000a 0x18fc12a86590392 0xec00780050022 0x4e01c869c8023) (w 0x16da00dc22103d1 0x7400a802d04c6 0x19640a180190026 0x78400d863f04aa)))))) (q (q (q (w 0xec002800f0022 0x1400b8020801f 0x1540c9800a8023 0x4d40138293059a) (w 0x42000c0050002 0x18a005c00f04ce 0x1f6a008c00506f6 0x1a2c01881d50466)) (q (w 0x21400480070022 0x77c39c816f0322 0x42e48155055e 0x14062824504ea) (w 0xc3688563051a 0x188c00180430cee 0x6007800b0cee 0xa3c32e81bb0cdd))) (q (q (w 0x19dc32180330056 0xd2400280030042 0x182000c00f0002 0x140a181e104ce) (w 0x734000803b001e 0x1400081e10076 0x6ca001c2f70003 0x3401080e9009e)) (q (w 0x1e0018001000a 0x1c00180290001 0x614380008007 0xc00082670085) (w 0x126a000c05d000e 0xa140028001008e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h30 h44 h52 h58 h63 h64 h66 h81 h92 h106 h111 h117 h120 h122 h123 h125 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1242 57),(R (R Z2615 u52 52) u179 179),Z4029⟩,⟨(R u65 Z430 65),Z1590,(R u121 Z2942 121),Z4107⟩,⟨(R u7 Z710 7),(R u101 Z1932 101),Z3633,(R u7 Z710 7)⟩,⟨Z961,Z2274,Z3957,Z961⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2688,Z4047⟩,⟨(R u106 Z485 106),(R u37 (R u1 Z1666 1) 37),(R u57 Z3110 57),(R Z4131 u63 63)⟩,⟨Z775,Z2028,Z3823,Z775⟩,⟨(R Z1044 u5 5),(R u106 Z2368 106),(R Z3974 u14 14),(R Z1044 u5 5)⟩⟩,⟨⟨Z293,(R (R Z1392 u92 92) u123 123),Z2767,(R Z4064 u63 63)⟩,⟨Z544,(R Z1761 u66 66),(R (R (R Z3263 u111 111) u123 123) u125 125),Z4155⟩,⟨Z802,(R u121 Z2109 121),Z3909,Z802⟩,⟨(R u7 Z1146 7),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3992,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z362 71),(R u30 Z1511 30),(R (R Z2855 u117 117) u120 120),Z4081⟩,⟨Z629,Z1865,Z3388,Z629⟩,⟨Z901,(R Z2220 u123 123),Z3934,Z901⟩,⟨Z1197,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4012,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1251 57),Z2624,(R Z4033 u63 63)⟩,⟨Z454,Z1595,(R u57 Z3002 57),Z4111⟩,⟨(R u7 Z723 7),(R u101 Z1938 101),Z3645,(R u7 Z723 7)⟩,⟨Z970,Z2329,(R Z3961 u14 14),Z970⟩⟩,⟨⟨Z155,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2696 u120 120),Z4051⟩,⟨Z500,(R u101 (R u65 Z1692 65) 101),(R u30 Z3168 30),(R Z4143 u120 120)⟩,⟨Z785,Z2033,Z3868,Z785⟩,⟨(R u30 Z1087 30),(R u106 Z2372 106),(R Z3978 u14 14),(R u30 Z1087 30)⟩⟩,⟨⟨(R u7 Z315 7),(R u30 Z1450 30),Z2796,Z4068⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1791,Z3322,Z4159⟩,⟨Z809,(R (R u106 Z2166 106) u122 122),Z3914,Z809⟩,⟨(R u71 Z1163 71),(R (R Z2485 u111 111) u128 128),Z3997,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1553,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4090⟩,⟨(R Z646 u69 69),(R u37 Z1873 37),Z3469,(R Z646 u69 69)⟩,⟨(R (R Z913 u66 66) u81 81),(R u106 Z2251 106),(R Z3939 u14 14),(R (R Z913 u66 66) u81 81)⟩,⟨Z1203,Z2573,(R Z4016 u63 63),Z1203⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1274 121),(R Z2642 u123 123),Z4037⟩,⟨Z469,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z3015 57),Z4120⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1973 7) 37),Z3670,(R u71 Z739 71)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u106 Z2356 106),(R Z3965 u14 14),(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z160,(R (R Z1364 u28 28) u155 155),Z2754,Z4055⟩,⟨Z523,Z1712,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4147⟩,⟨Z794,(R Z2061 u120 120),Z3900,Z794⟩,⟨Z1114,Z2379,Z3982,Z1114⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1497 u94 94) u125 125),(R (R Z2802 u117 117) u120 120),Z4073⟩,⟨Z573,Z1818,Z3328,(R Z4163 u120 120)⟩,⟨Z868,Z2170,Z3920,Z868⟩,⟨(R u71 Z1171 71),(R u57 Z2490 57),Z4001,(R u71 Z1171 71)⟩⟩,⟨⟨(R u1 Z396 1),Z1581,(R u57 Z2922 57),(R Z4096 u120 120)⟩,⟨Z685,(R u101 Z1890 101),Z3519,Z685⟩,⟨Z926,Z2259,Z3944,Z926⟩,⟨Z1213,(R Z2588 u122 122),Z4020,Z1213⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1288,Z2677,Z4042⟩,⟨(R u106 Z476 106),(R (R Z1656 u94 94) u128 128),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4127⟩,⟨(R Z754 u111 111),(R u101 (R u71 Z2000 71) 101),Z3753,(R Z754 u111 111)⟩,⟨Z1019,(R u106 Z2362 106),(R Z3969 u14 14),Z1019⟩⟩,⟨⟨Z186,(R Z1388 u92 92),Z2762,Z4060⟩,⟨Z535,(R Z1737 u42 42),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4151⟩,⟨Z798,(R u121 (R u106 Z2093 106) 121),Z3905,Z798⟩,⟨(R Z1128 u94 94),Z2435,Z3987,(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 Z340 7),(R u30 Z1504 30),Z2810,Z4077⟩,⟨(R Z596 u92 92),(R (R (R Z1842 u44 44) u52 52) u164 164),Z3382,(R Z4167 u63 63)⟩,⟨Z879,(R (R Z2194 u44 44) u171 171),Z3928,Z879⟩,⟨Z1186,(R u57 Z2503 57),Z4006,Z1186⟩⟩,⟨⟨(R u65 Z421 65),Z1585,(R u57 Z2926 57),Z4100⟩,⟨(R Z702 u94 94),(R u37 Z1906 37),Z3609,(R Z702 u94 94)⟩,⟨Z943,(R u106 Z2263 106),Z3949,Z943⟩,⟨Z1225,(R Z2593 u122 122),Z4024,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z1245 57),(R (R Z2616 u52 52) u179 179),(R Z4030 u120 120)⟩,⟨Z436,Z1591,(R u121 Z2944 121),Z4108⟩,⟨(R u7 Z713 7),(R u101 Z1935 101),Z3635,(R u7 Z713 7)⟩,⟨(R Z964 u81 81),(R u37 Z2278 37),Z3958,(R Z964 u81 81)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2689,Z4048⟩,⟨Z493,(R u37 (R u1 Z1672 1) 37),(R u57 Z3111 57),Z4140⟩,⟨Z776,Z2029,Z3825,Z776⟩,⟨Z1051,Z2369,(R Z3975 u14 14),Z1051⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1393 u123 123),Z2768,Z4065⟩,⟨Z545,Z1765,Z3317,Z4156⟩,⟨Z803,(R u106 Z2145 106),Z3910,Z803⟩,⟨(R u7 Z1148 7),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3994,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z364 71),(R u30 Z1513 30),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4083⟩,⟨Z631,Z1867,Z3390,Z631⟩,⟨Z903,(R (R Z2221 u111 111) u123 123),Z3935,Z903⟩,⟨Z1198,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z4013 u120 120),Z1198⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1265 121),Z2626,Z4034⟩,⟨(R (R Z462 u14 14) u42 42),Z1597,(R u57 Z3003 57),Z4112⟩,⟨(R u7 Z725 7),(R u101 Z1939 101),Z3651,(R u7 Z725 7)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2332,(R Z3962 u14 14),(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z157,Z1341,(R Z2699 u120 120),Z4052⟩,⟨Z503,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4144⟩,⟨Z787,Z2048,Z3896,Z787⟩,⟨(R u30 Z1091 30),(R u106 Z2373 106),(R (R Z3979 u14 14) u63 63),(R u30 Z1091 30)⟩⟩,⟨⟨(R u7 Z316 7),(R Z1473 u157 157),Z2797,Z4069⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1799,Z3323,Z4160⟩,⟨(R u1 Z814 1),(R (R u106 Z2167 106) u122 122),Z3916,(R u1 Z814 1)⟩,⟨(R u71 Z1165 71),(R (R Z2486 u111 111) u128 128),(R Z3998 u63 63),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1554,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4091⟩,⟨(R Z651 u69 69),(R u37 Z1879 37),Z3500,(R Z651 u69 69)⟩,⟨Z917,(R u106 Z2252 106),Z3940,Z917⟩,⟨Z1206,Z2579,Z4017,Z1206⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1277 121),(R Z2644 u123 123),Z4038⟩,⟨(R u106 Z470 106),(R (R Z1653 u92 92) u94 94),Z3052,(R Z4124 u120 120)⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1974 7) 37),Z3691,(R u71 Z742 71)⟩,⟨Z997,Z2358,(R Z3966 u14 14),Z997⟩⟩,⟨⟨Z161,(R (R Z1365 u28 28) u155 155),Z2755,Z4057⟩,⟨Z525,Z1724,(R (R (R Z3208 u94 94) u125 125) u128 128),Z4148⟩,⟨Z795,Z2064,Z3902,Z795⟩,⟨Z1115,Z2383,Z3983,Z1115⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1498 u94 94) u125 125),(R (R Z2803 u117 117) u120 120),Z4074⟩,⟨(R Z593 u92 92),Z1822,Z3351,(R (R Z4164 u63 63) u120 120)⟩,⟨Z871,Z2189,Z3924,Z871⟩,⟨(R u71 Z1174 71),(R u57 Z2493 57),Z4002,(R u71 Z1174 71)⟩⟩,⟨⟨(R Z410 u137 137),Z1582,(R u57 Z2923 57),Z4097⟩,⟨(R Z699 u94 94),(R u101 Z1891 101),Z3545,(R Z699 u94 94)⟩,⟨Z932,(R u106 Z2260 106),Z3945,Z932⟩,⟨Z1219,(R Z2589 u122 122),Z4021,Z1219⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u30 Z1305 30),Z2681,Z4043⟩,⟨Z478,(R (R Z1657 u92 92) u128 128),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4128⟩,⟨Z758,Z2011,Z3756,Z758⟩,⟨(R Z1020 u92 92),Z2365,(R Z3970 u14 14),(R Z1020 u92 92)⟩⟩,⟨⟨Z187,(R (R Z1389 u92 92) u123 123),Z2764,(R Z4061 u120 120)⟩,⟨Z538,(R u106 Z1749 106),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4152 u63 63)⟩,⟨Z799,(R u121 (R u106 Z2096 106) 121),Z3906,Z799⟩,⟨(R u7 Z1135 7),Z2439,Z3988,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z341 7),(R u30 Z1505 30),Z2813,(R Z4078 u63 63)⟩,⟨(R Z598 u92 92),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3384,(R Z598 u92 92)⟩,⟨Z882,(R (R Z2195 u44 44) u171 171),Z3930,Z882⟩,⟨Z1189,(R u121 Z2516 121),Z4007,Z1189⟩⟩,⟨⟨(R u65 Z422 65),Z1586,(R u57 Z2927 57),(R Z4102 u63 63)⟩,⟨(R Z703 u94 94),(R u37 Z1910 37),Z3610,(R Z703 u94 94)⟩,⟨Z948,(R u106 Z2264 106),Z3952,Z948⟩,⟨(R Z1231 u120 120),Z2594,Z4026,(R Z1231 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z1248 57),(R (R Z2618 u52 52) u179 179),Z4031⟩,⟨Z440,Z1592,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4109⟩,⟨(R u7 Z714 7),(R u101 Z1936 101),Z3641,(R u7 Z714 7)⟩,⟨(R Z966 u81 81),(R u101 Z2311 101),(R Z3959 u63 63),(R Z966 u81 81)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1338 u92 92) u122 122),Z2693,(R Z4049 u63 63)⟩,⟨Z496,(R u37 (R u1 Z1677 1) 37),(R u57 Z3112 57),Z4141⟩,⟨Z777,Z2030,Z3854,Z777⟩,⟨(R (R (R Z1072 u69 69) u81 81) u117 117),Z2370,(R (R Z3976 u14 14) u120 120),(R (R (R Z1072 u69 69) u81 81) u117 117)⟩⟩,⟨⟨(R u7 Z306 7),Z1447,Z2771,Z4066⟩,⟨Z546,Z1773,Z3319,(R Z4157 u63 63)⟩,⟨Z804,(R u106 Z2156 106),Z3912,Z804⟩,⟨(R u7 Z1149 7),(R (R Z2482 u111 111) u128 128),(R Z3995 u120 120),(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z366 71),(R u30 Z1515 30),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4087⟩,⟨Z632,Z1868,Z3412,Z632⟩,⟨Z905,(R (R Z2222 u111 111) u123 123),Z3936,Z905⟩,⟨Z1200,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4014,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1268 121),Z2627,Z4035⟩,⟨(R (R Z465 u14 14) u42 42),Z1606,(R u57 Z3013 57),(R Z4113 u63 63)⟩,⟨(R u71 Z733 71),(R u37 (R u7 Z1962 7) 37),Z3663,(R u71 Z733 71)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2343,(R Z3963 u14 14),(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z158,(R (R Z1362 u28 28) u155 155),(R Z2722 u181 181),Z4053⟩,⟨Z509,(R u101 (R u65 Z1703 65) 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4145⟩,⟨Z790,Z2055,(R Z3897 u14 14),Z790⟩,⟨(R u30 Z1094 30),(R u106 Z2374 106),Z3980,(R u30 Z1094 30)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1495 u94 94) u125 125),Z2798,Z4071⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1813,Z3325,(R Z4161 u63 63)⟩,⟨Z864,(R (R u106 Z2168 106) u122 122),Z3917,Z864⟩,⟨(R u71 Z1167 71),(R Z2487 u128 128),Z3999,(R u71 Z1167 71)⟩⟩,⟨⟨(R u1 Z389 1),(R Z1577 u63 63),(R u57 Z2919 57),Z4092⟩,⟨Z679,(R u37 Z1880 37),Z3505,Z679⟩,⟨Z919,(R u106 Z2253 106),Z3942,Z919⟩,⟨Z1209,Z2583,Z4018,Z1209⟩⟩⟩,⟨⟨⟨Z88,(R u121 Z1280 121),Z2675,Z4039⟩,⟨Z472,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4125 u120 120)⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1988 71) 101),Z3743,(R u71 Z745 71)⟩,⟨(R Z1017 u92 92),Z2359,(R Z3967 u14 14),(R Z1017 u92 92)⟩⟩,⟨⟨Z164,(R (R Z1366 u28 28) u155 155),Z2758,Z4058⟩,⟨Z526,Z1728,(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z4149 u120 120)⟩,⟨Z796,(R u57 Z2076 57),Z3903,Z796⟩,⟨(R Z1123 u94 94),Z2389,Z3984,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u30 Z1501 30),Z2806,(R Z4075 u120 120)⟩,⟨Z594,Z1831,Z3352,Z4165⟩,⟨Z875,(R (R Z2191 u44 44) u171 171),Z3926,Z875⟩,⟨(R u71 Z1175 71),(R u57 Z2497 57),Z4004,(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z415 65),Z1583,(R u57 Z2924 57),Z4098⟩,⟨Z700,(R u101 Z1898 101),Z3546,Z700⟩,⟨Z935,(R u106 Z2261 106),Z3946,Z935⟩,⟨Z1220,(R Z2591 u122 122),Z4022,Z1220⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2682,Z4045⟩,⟨(R u106 Z479 106),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z3103 u92 92) u123 123) u128 128),Z4129⟩,⟨Z764,Z2022,Z3818,Z764⟩,⟨(R Z1022 u92 92),(R u106 Z2366 106),(R Z3972 u14 14),(R Z1022 u92 92)⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1390 u92 92) u123 123),Z2765,Z4062⟩,⟨Z540,(R u106 Z1752 106),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z4153⟩,⟨Z800,(R u121 (R u106 Z2100 106) 121),Z3907,Z800⟩,⟨(R u7 Z1137 7),Z2450,Z3989,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z343 7),(R u30 Z1507 30),(R Z2832 u63 63),Z4079⟩,⟨Z599,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3385,Z599⟩,⟨Z883,(R (R Z2217 u111 111) u123 123),(R Z3931 u120 120),Z883⟩,⟨Z1193,(R (R Z2537 u81 81) u117 117),Z4009,Z1193⟩⟩,⟨⟨(R u65 Z424 65),Z1588,(R u57 Z2928 57),Z4103⟩,⟨(R Z704 u94 94),(R u37 Z1911 37),Z3613,(R Z704 u94 94)⟩,⟨Z950,(R u106 Z2265 106),Z3955,Z950⟩,⟨Z1235,Z2610,Z4027,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R u57 Z1250 57),(R (R Z2619 u52 52) u179 179),Z4032⟩,⟨Z443,Z1594,(R u57 Z3001 57),(R Z4110 u120 120)⟩,⟨(R u7 Z722 7),(R u101 Z1937 101),Z3644,(R u7 Z722 7)⟩,⟨(R Z969 u81 81),(R (R Z2325 u111 111) u125 125),(R Z3960 u14 14),(R Z969 u81 81)⟩⟩,⟨⟨Z141,(R (R Z1339 u94 94) u122 122),(R Z2694 u120 120),Z4050⟩,⟨Z499,(R u37 (R u1 Z1678 1) 37),Z3158,Z4142⟩,⟨(R Z779 u14 14),Z2031,Z3866,(R Z779 u14 14)⟩,⟨Z1076,Z2371,(R Z3977 u14 14),Z1076⟩⟩,⟨⟨(R u7 Z314 7),(R u30 Z1449 30),Z2773,Z4067⟩,⟨Z551,Z1788,Z3321,(R Z4158 u120 120)⟩,⟨Z808,(R (R u106 Z2164 106) u122 122),Z3913,Z808⟩,⟨(R u71 Z1161 71),(R (R Z2484 u111 111) u128 128),Z3996,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z367 71),(R u30 Z1518 30),(R (R Z2882 u52 52) u184 184),Z4088⟩,⟨Z635,Z1869,Z3417,Z635⟩,⟨Z908,(R u106 Z2250 106),(R Z3938 u63 63),Z908⟩,⟨Z1201,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4015,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1271 121),(R Z2641 u123 123),Z4036⟩,⟨Z467,(R u30 Z1609 30),(R u57 Z3014 57),Z4116⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1971 7) 37),Z3665,(R u71 Z736 71)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R (R Z2354 u14 14) u42 42),(R Z3964 u14 14),(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z159,(R (R Z1363 u28 28) u155 155),Z2753,Z4054⟩,⟨Z522,(R u101 (R u65 Z1704 65) 101),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),(R Z4146 u63 63)⟩,⟨Z791,(R Z2060 u120 120),(R Z3898 u14 14),Z791⟩,⟨Z1109,Z2375,Z3981,Z1109⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1496 u94 94) u125 125),Z2799,Z4072⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1814,Z3327,(R Z4162 u120 120)⟩,⟨Z866,(R (R u106 Z2169 106) u122 122),Z3919,Z866⟩,⟨(R u71 Z1169 71),Z2488,Z4000,(R u71 Z1169 71)⟩⟩,⟨⟨(R u1 Z395 1),Z1580,(R u57 Z2920 57),(R Z4095 u120 120)⟩,⟨Z683,(R u37 (R Z1888 u5 5) 37),Z3506,Z683⟩,⟨Z922,Z2254,Z3943,Z922⟩,⟨Z1210,Z2586,Z4019,Z1210⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1282 u81 81),Z2676,Z4040⟩,⟨(R u106 Z473 106),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4126⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1997 71) 101),Z3752,(R u71 Z748 71)⟩,⟨(R Z1018 u92 92),(R u106 Z2361 106),(R Z3968 u14 14),(R Z1018 u92 92)⟩⟩,⟨⟨Z184,Z1384,Z2760,Z4059⟩,⟨Z529,(R Z1734 u42 42),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4150⟩,⟨Z797,(R u57 Z2080 57),Z3904,Z797⟩,⟨(R Z1124 u94 94),(R Z2408 u63 63),Z3986,(R Z1124 u94 94)⟩⟩,⟨⟨(R u7 Z339 7),(R u30 Z1502 30),Z2807,Z4076⟩,⟨(R Z595 u92 92),(R (R (R Z1839 u44 44) u52 52) u164 164),Z3359,(R Z4166 u63 63)⟩,⟨Z877,(R (R Z2193 u44 44) u171 171),Z3927,Z877⟩,⟨Z1182,(R u57 Z2499 57),Z4005,Z1182⟩⟩,⟨⟨(R u65 Z418 65),Z1584,(R u57 Z2925 57),Z4099⟩,⟨(R Z701 u94 94),(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3550,(R Z701 u94 94)⟩,⟨Z940,(R u106 Z2262 106),Z3947,Z940⟩,⟨Z1222,(R Z2592 u122 122),Z4023,Z1222⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1322,Z2683,(R Z4046 u120 120)⟩,⟨(R u106 Z482 106),Z1659,(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4130 u63 63)⟩,⟨Z765,Z2025,Z3820,Z765⟩,⟨Z1023,(R u106 Z2367 106),(R Z3973 u14 14),Z1023⟩⟩,⟨⟨Z287,(R (R Z1391 u92 92) u123 123),Z2766,Z4063⟩,⟨Z541,(R u106 Z1755 106),(R (R (R Z3262 u111 111) u123 123) u128 128),(R Z4154 u120 120)⟩,⟨Z801,(R u121 Z2106 121),Z3908,Z801⟩,⟨(R u7 Z1139 7),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3991,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z344 7),(R u30 Z1509 30),Z2850,Z4080⟩,⟨Z628,Z1845,Z3386,Z628⟩,⟨Z884,(R (R Z2219 u111 111) u123 123),(R Z3932 u120 120),Z884⟩,⟨Z1195,Z2541,Z4010,Z1195⟩⟩,⟨⟨(R u65 Z427 65),Z1589,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4106⟩,⟨Z705,(R u37 Z1913 37),Z3632,Z705⟩,⟨Z952,Z2269,(R Z3956 u120 120),Z952⟩,⟨(R u57 Z1239 57),Z2613,Z4028,(R u57 Z1239 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
