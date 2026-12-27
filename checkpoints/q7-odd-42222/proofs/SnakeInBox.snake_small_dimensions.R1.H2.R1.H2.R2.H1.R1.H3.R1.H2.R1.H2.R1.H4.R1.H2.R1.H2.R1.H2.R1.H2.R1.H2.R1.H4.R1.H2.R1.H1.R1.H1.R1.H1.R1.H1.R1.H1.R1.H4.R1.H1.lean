import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2296096 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 57349) (lf 57349)) (lf 26940786663433) (lf 972888033719779464) (lf 139104396091565)) (node (node (lf 5435957257) (lf 139648178307096) (lf 5435957257) (lf 5435957257)) (lf 62126769446929) (lf 14698602707) (lf 8523849851)) (node (node (lf 101715631349909) (lf 123157382692916) (lf 101715631349909) (lf 101715631349909)) (lf 136901614297269) (lf 1810525) (lf 3383707)) (node (node (lf 53330676293661) (lf 126457259802696) (lf 53330676293661) (lf 53330676293661)) (lf 106115691372703) (lf 843875) (lf 3522875))) (node (node (node (lf 1105927) (lf 12080701492) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 1053962173398220994) (lf 140203907735727)) (node (node (lf 29138736029715) (lf 136349911810076) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607889) (lf 122610110882003) (lf 17114816699)) (node (node (lf 10404369013426501148690) (lf 131953610063926) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136901614182553) (lf 123709890977949) (lf 3277079)) (node (node (lf 106113677893777) (lf 14363033684) (lf 106113677893777) (lf 106113677893777)) (lf 175926222913568) (lf 135255433986214) (lf 3211601))) (node (node (node (lf 40133852274697) (lf 1753095) (lf 40133852274697) (lf 40133852274697)) (lf 97318390292621) (lf 647239) (lf 132507124760752)) (node (node (lf 117110136316053) (lf 126455112319016) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 119311441666201) (lf 139104060407996)) (node (node (lf 121506572230797) (lf 12885450816) (lf 121506572230797) (lf 121506572230797)) (lf 9224227824150620029098) (lf 9298167940976811344028) (lf 3277089)) (node (node (lf 6644129827) (lf 136354877866086) (lf 6644129827) (lf 6644129827)) (lf 581699) (lf 991305) (lf 3408225))) (node (node (node (lf 139271) (lf 98966247473176) (lf 139271) (lf 139271)) (lf 16040452267) (lf 123709085556937) (lf 16712130775)) (node (node (lf 963857191877664902) (lf 123156845821996) (lf 963857191877664902) (lf 963857191877664902)) (lf 30239992635415) (lf 9150593986187843141784) (lf 3162371)) (node (node (lf 14966595743) (lf 1753283) (lf 14966595743) (lf 14966595743)) (lf 106115557138589) (lf 9371954918371161129118) (lf 3260721)) (node (lf 56628540153895) (lf 127008023060679) (lf 68727060930667) (lf 3539315)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (lf 10920688686960707141640) (lf 876623) (lf 1957999)) (node (node (lf 82209907429036952849055752) (lf 100066027552796) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751783081) (lf 46734814781461) (lf 8523833451)) (node (node (lf 6789122479188201341064) (lf 138550545711156) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 51133398294557) (lf 3326217)) (node (node (lf 53330676293649) (lf 139651399532616) (lf 53330676293649) (lf 53330676293649)) (lf 105015911309487) (lf 7315677221) (lf 3440961))) (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 7315497029) (lf 9372026984762365821102)) (node (node (lf 29139004497941) (lf 98967321215016) (lf 29139004497941) (lf 29139004497941)) (lf 3691421747) (lf 9076798002144061571222) (lf 1711436586065690716)) (node (node (lf 102265185861787) (lf 12482797626) (lf 102265185861787) (lf 102265185861787)) (lf 9150418326558640242840) (lf 123709890928845) (lf 3490073)) (node (node (lf 123705863905425) (lf 138552693194836) (lf 123705863905425) (lf 123705863905425)) (lf 175926222913568) (lf 991335) (lf 3424597))) (node (node (node (lf 110511187435657) (lf 15435874311) (lf 110511187435657) (lf 110511187435657)) (lf 1062952877965025420) (lf 1695943) (lf 811091)) (node (node (lf 116560313385109) (lf 139649252048936) (lf 116560313385109) (lf 116560313385109)) (lf 1387137825643986964) (lf 123709622493337) (lf 210015244730462)) (node (node (lf 121506572181645) (lf 123158187999296) (lf 121506572181645) (lf 121506572181645)) (lf 9224227823600260169882) (lf 1826911) (lf 3260711)) (node (node (lf 3557072931) (lf 139654083887216) (lf 3557072931) (lf 3557072931)) (lf 1630403) (lf 7583899689) (lf 3539297))) (node (node (node (lf 385055) (lf 10201096216) (lf 385055) (lf 385055)) (lf 8781505959783715651750) (lf 132506252353737) (lf 17114783927)) (node (node (lf 13745439023113) (lf 138550008840236) (lf 13745439023113) (lf 13745439023113)) (lf 170427993604118) (lf 8255168603) (lf 3252619)) (node (node (lf 12819095703) (lf 15436636262) (lf 12819095703) (lf 12819095703)) (lf 139101174472861) (lf 1585320401457348640) (lf 3424565)) (node (lf 88858040197222780681601030) (lf 1646665) (lf 8389533805) (lf 3424633)))) (node (node (node (node (lf 872488965) (lf 10201653272) (lf 872488965) (lf 872488965)) (lf 96768366002312) (lf 12175328519692063703106) (lf 69826438324327)) (node (node (lf 11879587985) (lf 13087506460) (lf 11879587985) (lf 11879587985)) (lf 97318390276241) (lf 12544200348022960848916) (lf 8255135803)) (node (node (lf 7969822190145161576584) (lf 12214362166) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288703129) (lf 68725987057741) (lf 3260687)) (node (node (lf 106113677910173) (lf 1753295) (lf 106113677910173) (lf 106113677910173)) (lf 140200551866527) (lf 1892455) (lf 3547567))) (node (node (node (lf 1630343) (lf 1105987) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 15906513101) (lf 62129856946225)) (node (node (lf 46732801155093) (lf 11274838056) (lf 46732801155093) (lf 46732801155093)) (lf 3959873587) (lf 123709622509781) (lf 208915598770268)) (node (node (lf 18143888236557) (lf 13893058618) (lf 18143888236557) (lf 18143888236557)) (lf 1414162721943142426) (lf 123709890863261) (lf 3277083)) (node (node (lf 8265006124671624773784) (lf 16107880560) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 7121298999747529801888) (lf 7584145481) (lf 3195229))) (node (node (node (lf 900812294115631238) (lf 16643981319) (lf 900812294115631238) (lf 900812294115631238)) (lf 3154468903) (lf 53331750395977) (lf 2023635)) (node (node (lf 84022336846697872777953286) (lf 105564659515436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103915996995733) (lf 136904298930377) (lf 140204310257855)) (node (node (lf 8117414157133615890572) (lf 138551351017536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472891) (lf 12913288357382577569822) (lf 3195179)) (node (lf 29139809902597) (lf 5704851525) (lf 7315742819) (lf 3211631))) (node (node (node (lf 1433745) (lf 13892780056) (lf 1433745) (lf 1433745)) (lf 62126769446959) (lf 8265082710607389065360) (lf 2039929)) (node (node (lf 1261025489527685128) (lf 105565196386356) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 9076653869361651925158) (lf 104576584825608357357961242) (lf 3326211)) (node (node (lf 18144022470681) (lf 16644595832) (lf 18144022470681) (lf 18144022470681)) (lf 139100905906333) (lf 123710025212065) (lf 3359031)) (node (lf 127005875314855) (lf 114912455614661) (lf 62129722466349) (lf 3187075)))) (node (node (node (node (lf 2483200005) (lf 11275395112) (lf 2483200005) (lf 2483200005)) (lf 1400875) (lf 1794255) (lf 132507192090855)) (node (node (lf 1812111379) (lf 14362574876) (lf 1812111379) (lf 1812111379)) (lf 132503030833297) (lf 990910679573217428) (lf 16980599003)) (node (node (lf 32437539397651) (lf 116560447045686) (lf 32437539397651) (lf 32437539397651)) (lf 136901614280857) (lf 68725718556701) (lf 3178773)) (node (node (lf 123708011454623) (lf 16107823216) (lf 123708011454623) (lf 123708011454623)) (lf 9371810785588751483038) (lf 131407143297191) (lf 3244363))) (node (node (node (lf 40133315338245) (lf 1105999) (lf 40133315338245) (lf 40133315338245)) (lf 26941055082509) (lf 13758931085) (lf 132507124990160)) (node (node (lf 83417800140907063963435012) (lf 13892911144) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12282405043) (lf 123709622509769) (lf 139105000063196)) (node (node (lf 10478164982626875768844) (lf 131953878499386) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 11585104749883086422042) (lf 139103053717661) (lf 3473693)) (node (node (lf 2617548835) (lf 131956428636256) (lf 2617548835) (lf 2617548835)) (lf 869299194036617376) (lf 6912811049) (lf 3277151))) (node (node (node (lf 42334217805837) (lf 17046757502) (lf 42334217805837) (lf 42334217805837)) (lf 12819243183) (lf 53331750363153) (lf 1728691)) (node (node (lf 118208171548823) (lf 11543371820) (lf 118208171548823) (lf 118208171548823)) (lf 101167217918100) (lf 9150593986187843240136) (lf 1148555360443547838)) (node (node (lf 2080595991) (lf 1695939) (lf 2080595991) (lf 2080595991)) (lf 103916399599773) (lf 140202833862815) (lf 3391789)) (node (lf 3557072901) (lf 117111747322053) (lf 16040960235) (lf 3342703))) (node (node (node (lf 927837191354318982) (lf 126454038577176) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416605713) (lf 6107603027) (lf 136905708208312)) (node (node (lf 88520954929289) (lf 12080242740) (lf 88520954929289) (lf 88520954929289)) (lf 9076653868811560468630) (lf 14832853147) (lf 3457285)) (node (node (lf 18143888220177) (lf 13422420040) (lf 18143888220177) (lf 18143888220177)) (lf 106115691405487) (lf 1013431976714764448) (lf 3522871)) (node (lf 1384489) (lf 114912455614601) (lf 139104396091627) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (lf 3288670247) (lf 972891882211819656) (lf 132507057627309)) (node (node (lf 3288604689) (lf 92369446043676) (lf 3288604689) (lf 3288604689)) (lf 91882494582086001678942224) (lf 981902380739748034) (lf 8389615723)) (node (node (lf 119307817394325) (lf 126455917625396) (lf 119307817394325) (lf 119307817394325)) (lf 106115288719529) (lf 53332555817045) (lf 3178761)) (node (node (lf 35736342700049) (lf 131954818023496) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117047) (lf 876643) (lf 3350935))) (node (node (node (lf 73735) (lf 12214255623) (lf 73735) (lf 73735)) (lf 10994736874783114616866) (lf 5436448837) (lf 140203773485287)) (node (node (lf 46730922074131) (lf 138548935098396) (lf 46730922074131) (lf 46730922074131)) (lf 8855234388183685070992) (lf 122610110881991) (lf 16846250171)) (node (node (lf 102815008792731) (lf 136351656640566) (lf 102815008792731) (lf 102815008792731)) (lf 7084382990303170461848) (lf 139103053766869) (lf 3375385)) (node (node (lf 123705863938193) (lf 126458065109076) (lf 123705863938193) (lf 123705863938193)) (lf 21475369008) (lf 1108016365720617126) (lf 3342673))) (node (node (node (lf 40134926082057) (lf 1753223) (lf 40134926082057) (lf 40134926082057)) (lf 846773498580123788) (lf 778319) (lf 132506990543024)) (node (node (lf 117110136348821) (lf 131952670539816) (lf 117110136348821) (lf 117110136348821)) (lf 1387137825643986964) (lf 136903762043033) (lf 2089087)) (node (node (lf 103914654638229) (lf 13087801408) (lf 103914654638229) (lf 103914654638229)) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 3326241)) (node (node (lf 24741763391523) (lf 138553901154406) (lf 24741763391523) (lf 24741763391523)) (lf 680003) (lf 991273) (lf 3440993))) (node (node (node (lf 253969) (lf 100065759117336) (lf 253969) (lf 253969)) (lf 12819226791) (lf 132505178579145) (lf 16712130743)) (node (node (lf 963870386419851398) (lf 126455380754476) (lf 963870386419851398) (lf 963870386419851398)) (lf 170427993702438) (lf 9150593986187708924056) (lf 3195139)) (node (node (lf 10671579287) (lf 15033172035) (lf 10671579287) (lf 10671579287)) (lf 139101174472885) (lf 1843297) (lf 3326257)) (node (lf 30239724199971) (lf 7896134315035445444742) (lf 8389501035) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 3506559) (lf 548899) (lf 548899)) (lf 101716705222793) (lf 745539) (lf 69826572574827)) (node (node (lf 10805715085) (lf 102265050841116) (lf 10805715085) (lf 10805715085)) (lf 132503030849705) (lf 1531274456545771588) (lf 8523833435)) (node (node (lf 7969714099905612644488) (lf 139650057355316) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297257) (lf 53332555767885) (lf 3162383)) (node (node (lf 87046200935750735069642768) (lf 14227767375) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105015911309471) (lf 892965) (lf 3473729))) (node (node (node (lf 1122439) (lf 12886007872) (lf 1122439) (lf 1122439)) (lf 128654538801323) (lf 7315628109) (lf 1974385)) (node (node (lf 46731190542357) (lf 100066832859176) (lf 46731190542357) (lf 46731190542357)) (lf 3959857203) (lf 9076770979996205891734) (lf 208915598884972)) (node (node (lf 119857371906203) (lf 13087752250) (lf 119857371906203) (lf 119857371906203)) (lf 9150449853405299277976) (lf 139103322218709) (lf 3522841)) (node (node (lf 123708011454617) (lf 139652204838996) (lf 123708011454617) (lf 123708011454617)) (lf 175926222913568) (lf 843849) (lf 3490133))) (node (node (node (lf 110512261177481) (lf 15436144742) (lf 110512261177481) (lf 110512261177481)) (lf 3288719403) (lf 1827023) (lf 679987)) (node (node (lf 1237015) (lf 98967589650476) (lf 1237015) (lf 1237015)) (lf 1387137825643986964) (lf 136903762026697) (lf 210015244632158)) (node (node (lf 6936696433977169445004) (lf 126456722931776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187765) (lf 69825498701915) (lf 3326247)) (node (node (lf 29140078370853) (lf 138555109113976) (lf 29140078370853) (lf 29140078370853)) (lf 1728707) (lf 8120770601) (lf 3391845))) (node (node (node (lf 9961593105864873607174) (lf 13087473688) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 123709085524113) (lf 16577781975)) (node (node (lf 18143619768329) (lf 139649520484396) (lf 18143619768329) (lf 18143619768329)) (lf 105015777091751) (lf 6376087579) (lf 3260675)) (node (node (lf 14966579351) (lf 16107044931) (lf 14966579351) (lf 14966579351)) (lf 103915996946589) (lf 1585320401457250336) (lf 3473717)) (node (lf 88859811084653856798556166) (lf 5436416069) (lf 7584194605) (lf 3449251)))) (node (node (node (node (lf 1409359877) (lf 10469212167) (lf 1409359877) (lf 1409359877)) (lf 101166412513416) (lf 1695949) (lf 69826438324271)) (node (node (lf 14027071633) (lf 109961632350236) (lf 14027071633) (lf 14027071633)) (lf 132503030833321) (lf 1531274456545656852) (lf 114248139091603012690067514)) (node (node (lf 7969822190145161560200) (lf 13087719478) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184565) (lf 68725987057693) (lf 3293455)) (node (node (lf 123705863954589) (lf 15033172047) (lf 123705863954589) (lf 123705863954589)) (lf 140200551833775) (lf 7449927719) (lf 3227975))) (node (node (node (lf 1122313) (lf 1597575) (lf 1122313) (lf 1122313)) (lf 26941055131685) (lf 14027432077) (lf 7584210993)) (node (node (lf 29139004465157) (lf 13087604776) (lf 29139004465157) (lf 29139004465157)) (lf 3691405347) (lf 119311441764553) (lf 139105067180221)) (node (node (lf 51129505521691) (lf 14362820666) (lf 51129505521691) (lf 51129505521691)) (lf 1414197357163462698) (lf 139103322218653) (lf 3326235)) (node (node (lf 8265006124671624773776) (lf 16644751480) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 869299194305118384) (lf 7584145449) (lf 3277149))) (node (node (node (lf 1155085) (lf 16644104312) (lf 1155085) (lf 1155085)) (lf 7449468971) (lf 62128917192781) (lf 2023603)) (node (node (lf 10256524826167014998022) (lf 11543273516) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103916265447573) (lf 123709622395033) (lf 140203773386943)) (node (node (lf 2214846491) (lf 13422362691) (lf 2214846491) (lf 2214846491)) (lf 103916399665325) (lf 140202833862875) (lf 3260715)) (node (lf 3557105701) (lf 46734143692805) (lf 7315742763) (lf 3260783))) (node (node (node (lf 1302663) (lf 116558433779736) (lf 1302663) (lf 1302663)) (lf 35737416605737) (lf 8855378520966094717072) (lf 3080313)) (node (node (lf 1261025489527668744) (lf 12080144436) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 9076653869361651925142) (lf 14967087323) (lf 3350935)) (node (node (lf 35736342749213) (lf 16912449603) (lf 35736342749213) (lf 35736342749213)) (lf 7084401006900703232156) (lf 123709890961617) (lf 3408183)) (node (lf 127005875364007) (lf 119310502125765) (lf 8389501005) (lf 3195259)))) (node (node (node (node (lf 4630683653) (lf 11543085063) (lf 4630683653) (lf 4630683653)) (lf 32438747504683) (lf 1794243) (lf 140203907735787)) (node (node (lf 5570207763) (lf 123155772080156) (lf 5570207763) (lf 5570207763)) (lf 106114751733905) (lf 972894631594852500) (lf 16980598971)) (node (node (lf 50031738724379) (lf 14362787894) (lf 50031738724379) (lf 50031738724379)) (lf 106115288604825) (lf 105181121531399715726917660) (lf 3195157)) (node (node (lf 88521223381137) (lf 16643981391) (lf 88521223381137) (lf 88521223381137)) (lf 9371810785588483047582) (lf 135255904018630) (lf 3260747))) (node (node (node (lf 22541666164741) (lf 1695879) (lf 22541666164741) (lf 22541666164741)) (lf 11068262641749675245580) (lf 15906611405) (lf 132507124990128)) (node (node (lf 83418980732527781374738436) (lf 116559507521576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550840499) (lf 136904298930391) (lf 139105000063164)) (node (node (lf 88521223397517) (lf 136351925076026) (lf 88521223397517) (lf 88521223397517)) (lf 105016045559963) (lf 139103053652125) (lf 3490077)) (node (node (lf 2885984291) (lf 136354475212896) (lf 2885984291) (lf 2885984291)) (lf 869298094524989600) (lf 991345) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 62128917192721) (lf 137455463973042)) (node (node (lf 118209782161559) (lf 13892943916) (lf 118209782161559) (lf 118209782161559)) (lf 103366241173652) (lf 8265118743802991411352) (lf 1148555359906676926)) (node (node (lf 6375596055) (lf 14227767363) (lf 6375596055) (lf 6375596055)) (lf 139100906021037) (lf 140202699612375) (lf 3440941)) (node (lf 1368103) (lf 112163609419970) (lf 15906726059) (lf 3482023))) (node (node (node (lf 1187857) (lf 131951596797976) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 5704933395) (lf 136905708208312)) (node (node (lf 119307817394327) (lf 13893009460) (lf 119307817394327) (lf 119307817394327)) (lf 106115288719541) (lf 14967070875) (lf 3482023)) (node (node (lf 35736342732825) (lf 116561655005256) (lf 35736342732825) (lf 35736342732825)) (lf 106115691405471) (lf 1013431976714698912) (lf 3359035)) (node (lf 26940786663461) (lf 114912455598217) (lf 132507057873069) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (lf 26940786647049) (lf 972891882211803272) (lf 139104127393965)) (node (node (lf 5436088337) (lf 94568469331996) (lf 5436088337) (lf 5436088337)) (lf 97318524526761) (lf 1744981) (lf 8389615707)) (node (node (lf 119309428007061) (lf 131953475846196) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719513) (lf 68725987057755) (lf 3211529)) (node (node (lf 53328528744465) (lf 136352864600136) (lf 53328528744465) (lf 53328528744465)) (lf 140200686117039) (lf 7181492323) (lf 3375425))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (lf 10994736881380318601250) (lf 6241787981) (lf 140203773452463)) (node (node (lf 29139004465171) (lf 139648446742556) (lf 29139004465171) (lf 29139004465171)) (lf 8855301943827497320592) (lf 9076798002144061571270) (lf 16846119099)) (node (node (lf 120407194837147) (lf 138550679928886) (lf 120407194837147) (lf 120407194837147)) (lf 9150449853405433594024) (lf 121510733455517) (lf 3408153)) (node (node (lf 123708011454621) (lf 131955623329876) (lf 123708011454621) (lf 123708011454621)) (lf 21475368992) (lf 1108016365720617126) (lf 3375445))) (node (node (node (lf 79791760605864921497911300) (lf 15033171975) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1062952877965025450) (lf 909391) (lf 1007699)) (node (node (lf 98966516727957) (lf 136350717116456) (lf 98966516727957) (lf 98966516727957)) (lf 169328347856932) (lf 123709622493385) (lf 1720444884832075870)) (node (node (lf 121506840682645) (lf 109964048269376) (lf 121506840682645) (lf 121506840682645)) (lf 9224227824150619963546) (lf 9298154428528259072156) (lf 3211559)) (node (node (lf 29139809902627) (lf 136355548954736) (lf 29139809902627) (lf 29139809902627)) (lf 811075) (lf 598057) (lf 3490145))) (node (node (node (lf 385041) (lf 102264782405656) (lf 385041) (lf 385041)) (lf 16040452263) (lf 132506252353741) (lf 17114783975)) (node (node (lf 1253401) (lf 131952938975276) (lf 1253401) (lf 1253401)) (lf 170427993702422) (lf 6376104027) (lf 3219847)) (node (node (lf 12819095707) (lf 15033983072) (lf 12819095707) (lf 12819095707)) (lf 106115557073053) (lf 53332690051105) (lf 3375413)) (node (lf 56628540137507) (lf 8486430125394151096454) (lf 7315742765) (lf 3375481)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539327) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 828759099802173576) (lf 876611) (lf 69826572574823)) (node (node (lf 10805715081) (lf 105563585773596) (lf 10805715081) (lf 10805715081)) (lf 132504104607919) (lf 1531274456545771540) (lf 8523833403)) (node (node (lf 7969822190145161576596) (lf 102266795671606) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297241) (lf 68725987057749) (lf 3211535)) (node (node (lf 87046201075363972919820304) (lf 14228774996) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200551866551) (lf 7315431461) (lf 3506497))) (node (node (node (lf 1237127) (lf 548871) (lf 1237127) (lf 1237127)) (lf 128655344107691) (lf 14027432133) (lf 7584211053)) (node (node (lf 29138736029701) (lf 102265856147496) (lf 29138736029701) (lf 29138736029701)) (lf 3557187619) (lf 9076798002144061472918) (lf 208915598884956)) (node (node (lf 119859250970779) (lf 109963645616186) (lf 119859250970779) (lf 119859250970779)) (lf 1531963) (lf 123709890928797) (lf 3195163)) (node (node (lf 123708011454609) (lf 15034138720) (lf 123708011454609) (lf 123708011454609)) (lf 106115691421881) (lf 843817) (lf 3539285))) (node (node (node (lf 110512261243017) (lf 16107044871) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 1958095) (lf 1666398938913718322)) (node (node (lf 30238247673875) (lf 100067101294636) (lf 30238247673875) (lf 30238247673875)) (lf 169328347742228) (lf 119311307448473) (lf 140204578824415)) (node (node (lf 8117414157133615939732) (lf 131954281152576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187757) (lf 69825498701855) (lf 3424553)) (node (node (lf 24741763391493) (lf 139654620758136) (lf 24741763391493) (lf 24741763391493)) (lf 1613893) (lf 1925227) (lf 3424613))) (node (node (node (lf 1187975) (lf 109961363914776) (lf 1187975) (lf 1187975)) (lf 35737416622125) (lf 132505178546321) (lf 16577781943)) (node (node (lf 1261025489527685140) (lf 100067638165556) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 105015777091735) (lf 6107586587) (lf 3285391)) (node (node (lf 14966841503) (lf 16107724912) (lf 14966841503) (lf 14966841503)) (lf 139100905971885) (lf 1585320401323032608) (lf 3506485)) (node (lf 100617059377319) (lf 44535120437257) (lf 68727060930637) (lf 3506553)))) (node (node (node (node (lf 2483101701) (lf 10470088732) (lf 2483101701) (lf 2483101701)) (lf 828759099802173576) (lf 1679555) (lf 69826438291503)) (node (node (lf 7674638256168252833928) (lf 10469629980) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 121510599237781) (lf 17114833147)) (node (node (lf 1269787) (lf 109963377180726) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 68725718556749) (lf 3326223)) (node (node (lf 106113677910169) (lf 15435874383) (lf 106113677910169) (lf 106113677910169)) (lf 140200551833759) (lf 6912794663) (lf 3490121))) (node (node (node (lf 13745036271621) (lf 13422362631) (lf 13745036271621) (lf 13745036271621)) (lf 26941055131661) (lf 14832738501) (lf 132507192107217)) (node (node (lf 46732801187861) (lf 109962437656616) (lf 46732801187861) (lf 46732801187861)) (lf 3691405331) (lf 136903762043093) (lf 139105067049149)) (node (node (lf 10477894764999764770828) (lf 123157785346106) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1414197357163462682) (lf 139103053717709) (lf 3391773)) (node (node (lf 8265006124671624741008) (lf 16913186940) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 869299194305118368) (lf 8121016393) (lf 3211615))) (node (node (node (lf 24740957921293) (lf 16912449543) (lf 24740957921293) (lf 24740957921293)) (lf 7449468967) (lf 53331750395921) (lf 2056403)) (node (node (lf 10256632915856606773254) (lf 13087637548) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 103366442524850) (lf 136904298930329) (lf 1148555360443678942)) (node (node (lf 2214846487) (lf 13423370312) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 140202833862871) (lf 3309867)) (node (lf 29140078338053) (lf 5704884293) (lf 7449960547) (lf 3285391))) (node (node (node (lf 1433735) (lf 14362542104) (lf 1433735) (lf 1433735)) (lf 26941055115281) (lf 8855446076609906966672) (lf 16712122584)) (node (node (lf 101715094462613) (lf 13087703092) (lf 101715094462613) (lf 101715094462613)) (lf 9076626847213796245654) (lf 14832853203) (lf 3416479)) (node (node (lf 35736342749209) (lf 16913031292) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401697964) (lf 123709890961569) (lf 3424567)) (node (lf 819750800968704134) (lf 110514274869385) (lf 8389500973) (lf 3219847)))) (node (node (node (node (lf 4630814725) (lf 11543830572) (lf 4630814725) (lf 4630814725)) (lf 58827026571307) (lf 1925315) (lf 140203907735783)) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 990909030104334484) (lf 17114816747)) (node (node (lf 10404224882845128286226) (lf 123157516910646) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136902151184553) (lf 123709890978005) (lf 3211543)) (node (node (lf 106113677893785) (lf 16912449615) (lf 106113677893785) (lf 106113677893785)) (lf 9371806279240076607646) (lf 135255904018598) (lf 3342667))) (node (node (node (lf 40133852209157) (lf 14227767303) (lf 40133852209157) (lf 40133852209157)) (lf 11068532859376786292772) (lf 14832738445) (lf 1085498367919390896)) (node (node (lf 99516339658901) (lf 14362673192) (lf 99516339658901) (lf 99516339658901)) (lf 12550856883) (lf 123709622509721) (lf 139104999932092)) (node (node (lf 121506840682651) (lf 138550948364346) (lf 121506840682651) (lf 121506840682651)) (lf 105015911211163) (lf 9298167940976811344076) (lf 3522845)) (node (node (lf 6644080675) (lf 138553498501216) (lf 6644080675) (lf 6644080675)) (lf 1597507) (lf 925769) (lf 3342687))) (node (node (node (lf 112711552966797) (lf 92369177608216) (lf 112711552966797) (lf 112711552966797)) (lf 11745452199) (lf 101553901283135817486237712) (lf 17114800375)) (node (node (lf 118209782210711) (lf 116559775957036) (lf 118209782210711) (lf 118209782210711)) (lf 103366442524820) (lf 9150593986187843240088) (lf 1148553160883421374)) (node (node (lf 10805829783) (lf 14228676692) (lf 10805829783) (lf 10805829783)) (lf 139100906021021) (lf 122610245099679) (lf 3457325)) (node (lf 30239321546787) (lf 116561924366530) (lf 16040943787) (lf 3359091))) (node (node (node (lf 2214731785) (lf 136349643374616) (lf 2214731785) (lf 2214731785)) (lf 35737416572945) (lf 14430150867) (lf 16711876792)) (node (node (lf 119309428007063) (lf 116560312827956) (lf 119309428007063) (lf 119309428007063)) (lf 101717107974313) (lf 14698569883) (lf 3514795)) (node (node (lf 53328528777241) (lf 14362935368) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117051) (lf 1013431976446263456) (lf 3391803)) (node (lf 22542605918217) (lf 972891882211819716) (lf 139104127639725) (lf 3441021))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (lf 3288670217) (lf 630851) (lf 1080994218401956012)) (node (node (lf 5436219409) (lf 98966515908636) (lf 5436219409) (lf 5436219409)) (lf 106114751783085) (lf 51132995624981) (lf 8389615675)) (node (node (lf 101715631349897) (lf 136351522422836) (lf 101715631349897) (lf 101715631349897)) (lf 136902151184567) (lf 68725718605909) (lf 3227913)) (node (node (lf 53330676293657) (lf 138551887888456) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117023) (lf 6913024035) (lf 3408193))) (node (node (node (lf 319495) (lf 12482723847) (lf 319495) (lf 319495)) (lf 102816082665643) (lf 6241755205) (lf 8855513644349823500462)) (node (node (lf 46732801122323) (lf 94569274638376) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 8191327264458147414166) (lf 2072701)) (node (node (lf 120409073885339) (lf 139650191573046) (lf 120409073885339) (lf 120409073885339)) (lf 9150449853405433594008) (lf 139103053766813) (lf 3424537)) (node (node (lf 106113677861009) (lf 136353669906516) (lf 106113677861009) (lf 106113677861009)) (lf 175926222913568) (lf 925799) (lf 3391829))) (node (node (node (lf 92919001391241) (lf 15033491552) (lf 92919001391241) (lf 92919001391241)) (lf 8707709976289488486540) (lf 1712335) (lf 1007667)) (node (node (lf 116558702772373) (lf 138549740404776) (lf 116558702772373) (lf 116558702772373)) (lf 169328347856916) (lf 136904298930389) (lf 210015244730478)) (node (node (lf 121508719763613) (lf 14362869824) (lf 121508719763613) (lf 121508719763613)) (lf 9224218816401005428890) (lf 9298167940976408625308) (lf 3227943)) (node (node (lf 29140078338083) (lf 138554572243056) (lf 29140078338083) (lf 29140078338083)) (lf 1614019) (lf 8121098281) (lf 3514795))) (node (node (node (lf 647185) (lf 105563317338136) (lf 647185) (lf 647185)) (lf 16040583343) (lf 123709085556881) (lf 17114783959)) (node (node (lf 18143619768341) (lf 136350985551916) (lf 18143619768341) (lf 18143619768341)) (lf 1396146124410372118) (lf 6241869851) (lf 3227907)) (node (node (lf 14966579355) (lf 15435874371) (lf 14966579355) (lf 14966579355)) (lf 139101174472877) (lf 12986944728738600452128) (lf 3391797)) (node (lf 56628540203047) (lf 8486466157489704943750) (lf 68726792478765) (lf 3408249)))) (node (node (node (node (lf 1589382) (lf 10200743943) (lf 1589382) (lf 1589382)) (lf 101166882300070) (lf 876635) (lf 69826572574767)) (node (node (lf 11879456905) (lf 10469531676) (lf 11879456905) (lf 11879456905)) (lf 106114751766697) (lf 1531270608053633044) (lf 8255266875)) (node (node (lf 7969822186296669536392) (lf 105565330604086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703145) (lf 53332555767837) (lf 3244303)) (node (node (lf 88521357631641) (lf 1753167) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866543) (lf 1603340847549022244) (lf 3522881))) (node (node (node (lf 1368199) (lf 1597447) (lf 1368199) (lf 1368199)) (lf 128655344124075) (lf 14832771277) (lf 62129856946257)) (node (node (lf 46730922074117) (lf 105564391079976) (lf 46730922074117) (lf 46730922074117)) (lf 3557187603) (lf 9076798001593970114710) (lf 1711436586065690716)) (node (node (lf 1286173) (lf 12482895930) (lf 1286173) (lf 1286173)) (lf 67623924883483) (lf 139103322218701) (lf 3244315)) (node (node (lf 7084274890716363292816) (lf 15436791910) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691389105) (lf 8121098343) (lf 3359067))) (node (node (node (lf 756688309946753158) (lf 16107233392) (lf 756688309946753158) (lf 756688309946753158)) (lf 7449485359) (lf 1712209) (lf 2056439)) (node (node (lf 30238650343447) (lf 102266124582956) (lf 30238650343447) (lf 30238650343447)) (lf 101716973740181) (lf 136903762026649) (lf 140204578824383)) (node (node (lf 8117414157133615939724) (lf 136352327729216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187741) (lf 12913153249393756454942) (lf 3522857)) (node (node (lf 3020234789) (lf 139654889193596) (lf 3020234789) (lf 3020234789)) (lf 46734412161093) (lf 7449976939) (lf 3457381))) (node (node (node (lf 1302673) (lf 10201194520) (lf 1302673) (lf 1302673)) (lf 35737416622121) (lf 132506252353681) (lf 16577650871)) (node (node (lf 1261021641035644936) (lf 102266661453876) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 7010591510958326464662) (lf 8255135771) (lf 3293443)) (node (node (lf 1318945) (lf 16643981379) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 123710025212121) (lf 3522869)) (node (lf 127005338443943) (lf 12101424440460528091144) (lf 68727060930605) (lf 3539321)))) (node (node (node (node (lf 4630585349) (lf 11274616839) (lf 4630585349) (lf 4630585349)) (lf 101166882300040) (lf 1794253) (lf 110620845065368920025317422)) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 990910679573217476) (lf 16980599019)) (node (node (lf 32437673631771) (lf 12214460470) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280873) (lf 51132995575837) (lf 3457297)) (node (node (lf 123705863954585) (lf 16107044943) (lf 123705863954585) (lf 123705863954585)) (lf 7084410014100092207262) (lf 61029808365607) (lf 3195211))) (node (node (node (lf 22541129293829) (lf 13422878792) (lf 22541129293829) (lf 22541129293829)) (lf 59926672416811) (lf 15906480325) (lf 132507192107185)) (node (node (lf 46732801122309) (lf 11274936360) (lf 46732801122309) (lf 46732801122309)) (lf 3959840803) (lf 119311441764505) (lf 139104127525053)) (node (node (lf 10478164982626875818004) (lf 126456320278586) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 11585104749883086422042) (lf 121510330736797) (lf 3440925)) (node (node (lf 8265006124671490523280) (lf 126458870415456) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 869299194305052832) (lf 8121016361) (lf 3244383))) (node (node (node (lf 24740957888517) (lf 16912539772) (lf 24740957888517) (lf 24740957888517)) (lf 11879702695) (lf 62128917192777) (lf 2056371)) (node (node (lf 100615985504407) (lf 109962706092076) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163571348) (lf 136903761928345) (lf 1148555360443678910)) (node (node (lf 6375612447) (lf 1597519) (lf 6375612447) (lf 6375612447)) (lf 139100906021045) (lf 123710025162911) (lf 3375405)) (node (lf 3557138469) (lf 5704818693) (lf 7449960491) (lf 3309935))) (node (node (node (lf 1433759) (lf 123155503644696) (lf 1433759) (lf 1433759)) (lf 62125695672361) (lf 1728595) (lf 16712122552)) (node (node (lf 119307280507029) (lf 109963242962996) (lf 119307280507029) (lf 119307280507029)) (lf 9076653869361651826838) (lf 16846135515) (lf 3449251)) (node (node (lf 53330676293663) (lf 17047249022) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405495) (lf 1013431976714764496) (lf 3506487)) (node (lf 1035927981531652230) (lf 119311039013063) (lf 68726792233005) (lf 3375485)))) (node (node (node (node (lf 78582687194285503361908741) (lf 12080021511) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 32438613270563) (lf 1925339) (lf 132507192058031)) (node (node (lf 1220629) (lf 131951865233436) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 990910679573102740) (lf 17114816731)) (node (node (lf 10404368998033204142098) (lf 126456051843126) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184537) (lf 139103322218715) (lf 3227927)) (node (node (lf 123705863938201) (lf 17047347326) (lf 123705863938201) (lf 123705863938201)) (lf 1581121) (lf 130857387475110) (lf 3178833))) (node (node (node (lf 22541666230281) (lf 14228185172) (lf 22541666230281) (lf 22541666230281)) (lf 11068532859376786243596) (lf 663631) (lf 1085498367919390896)) (node (node (lf 117108525703317) (lf 123156577386536) (lf 117108525703317) (lf 117108525703317)) (lf 102266796671155) (lf 136903762043081) (lf 1139548160517701820)) (node (node (lf 121506572230805) (lf 139650460008506) (lf 121506572230805) (lf 121506572230805)) (lf 7010609527555859234970) (lf 8265136760400524181660) (lf 3178785)) (node (node (lf 2886000675) (lf 131956831289446) (lf 2886000675) (lf 2886000675)) (lf 565315) (lf 925737) (lf 3375457))) (node (node (node (lf 112161729937549) (lf 94568200896536) (lf 112161729937549) (lf 112161729937549)) (lf 12819226795) (lf 101553901350691461298487312) (lf 16712130791)) (node (node (lf 819742003801809030) (lf 14362705964) (lf 819742003801809030) (lf 819742003801809030)) (lf 1499191) (lf 9150562459341049888920) (lf 9408965512754617893054)) (node (node (lf 12819112095) (lf 1753155) (lf 12819112095) (lf 12819112095)) (lf 106115557138605) (lf 8265145767599913156766) (lf 3178801)) (node (lf 30239724216359) (lf 12027736546106338197510) (lf 1941613) (lf 3391859))) (node (node (node (lf 3288473609) (lf 138548666662936) (lf 3288473609) (lf 3288473609)) (lf 62126769446953) (lf 14698586323) (lf 2056315)) (node (node (lf 88520954912905) (lf 14362771508) (lf 88520954912905) (lf 88520954912905)) (lf 101717107974297) (lf 9224371956933029675162) (lf 3547567)) (node (node (lf 35736342732817) (lf 123158724870216) (lf 35736342732817) (lf 35736342732817)) (lf 106115691372719) (lf 1013430876934635680) (lf 3440955)) (node (lf 2751782949) (lf 936859236700815496) (lf 139104396091597) (lf 3506557))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26fa4e8c27b0745 0x122a4e9c5bb0b52 0xc5c33d49d587a2 0x27660f8821493af) (w 0x276e1b281a5076d 0x27760d1819300f1 0x277e34e869f0841 0x27861ac833d048d)) (q (w 0x1d7a4f1c35f05a9 0x1ac141870b0fe2 0x27963fd87668ebf 0x1dc417249e78fce) (w 0x3437986f093d3 0x11bc14f86408de3 0x27b634386aa93d7 0x1aea4f7c6f70ed1))) (q (q (w 0x14ac35c49f186c6 0x1b9c3f1879893e7 0xb6a4fac00d0822 0x1c41cb49f7813e) (w 0x1fec3d3407180de 0xe0c1c6837293f3 0x1e3e37f878e93f7 0x8424fec2a9058d)) (q (w 0x120425749ff84d6 0x1b9e37486e69403 0x1fd43864a03801a 0x2816006806b0dc6) (w 0x4dc02b8119022e 0xc0433b4a078272 0x282e3f587889413 0x283e1d28a0d8fd2)))) (q (q (q (w 0x20dc4aac955001d 0x284e40287709423 0xe841718a158f0a 0x19da50bc27303c2) (w 0x11c10b4a19862e 0x287618783b29437 0xb6250fca130fc9 0x11bc2bd4a218182)) (q (w 0x289605e82d89447 0xc34513c4cf0cf1 0x28ae3fd87f89453 0x28be3568a2d8f0e) (w 0x28b41d24a31874a 0x28c60c38a309467 0xb1a51ac4bb12f9 0x1bf43d54a378556))) (q (q (w 0x28e64f787fc8f57 0x28ee15586af058e 0x19da51ec1d30589 0xc4c33b4a3f8cba) (w 0x290e18e86769483 0x29160cc81ad00f1 0x252523c1d70589 0x72c1624a4980b6)) (q (w 0x1ac37987149497 0x1c5618a82dc8de7 0xb6a526c05b0491 0x1fc43814a4f8186) (w 0x1c0e03580450e16 0x11dc528c7dd0c99 0xc7c33b4a538e02 0x295e28c86ac94ab))))) (q (q (q (q (w 0x1c9252cc7ab0ed9 0x29763b38a5b8ff6 0x129252fc6350af5 0x1bfc3b74a6188fa) (w 0x14c4290842094c7 0x299e402878494cb 0x1dd2534c1f10b41 0x29ae40487758fd6)) (q (w 0x37a536c17b0755 0x1fac3f44a6f82c6 0x29ce34d865a94e3 0x200a53ac2b905a9) (w 0x6042b44a77900a 0x29ee4498a798a1e 0x19ea3bcc6ff0ef1 0x196416c4a7d8cc2))) (q (q (w 0x2a06331867a94ff 0xb52533ca671005 0x2a1615c8a8386ae 0xeaa543c47d0955) (w 0x1fec3e04a898f0e 0x2a3618c8a269517 0x1e343e2c7c70f89 0x2a4651683aa951f)) (q (w 0x1262549c65f0ced 0x1a5435d4a958a56 0x2a6629c86bc952f 0x126254dc4370d81) (w 0x197c33a4a9d8a5a 0x2a8632982d8953f 0x2a8e15c830105b1 0x104438687f50f2d)))) (q (q (q (w 0x20143914aa580d6 0x12d433c4aa78ee2 0x59c0954aa98cc2 0x2ab653b87be9557) (w 0x19f2557c3170cf9 0xc045404ab18632 0x2ad63ea87489567 0x406881e90e42)) (q (w 0x10420f4c0050006 0x8fc21584e70ba6 0x1bdc39b875b0272 0x104255bc2c30ed2) (w 0x1c00181210442 0x1e5c396806700c6 0x103c08d82249573 0x103e2cb86c6844b))) (q (q (w 0x1af44a3836311fd 0x2af614e86409577 0x84a55fc3150425 0x21744308ac1861e) (w 0x13044d94ac390ce 0xc544624ac589ae 0x2b145084ac78632 0x2b2e32e8a189593)) (q (w 0x163a566c5810c99 0x1f743e68acd0c92 0x1d5c3ad87010dee 0x5c008842b047e) (w 0x7a4170807f002a 0x18c0328035006e 0xc4418a88ae8c93 0x304266810e8eaf)))))) (q (q (q (q (q (w 0x1f3455f88ba8f9b 0x2b3410988b4959b 0xa7410a47578eae 0x23c445489050636) (w 0x2b342498756959b 0x18ea3abc0cb1586 0x76c3ab4acd853a 0x1d741d0823f0be2)) (q (w 0x1bdc37d87870f52 0x1cd439b87390dea 0x4401986490272 0xe400a8013002e) (w 0xd401b807f00fa 0x8940908ab9065e 0x1e5c3a481eb156e 0x1b94376872d0ea2))) (q (q (w 0xc000871d0e42 0x4c0088007000a 0x1fc03e8067002a 0xd401b81e905c2) (w 0x442197c06300ca 0x1d4a2f8c4d30356 0xb72324c7310faa 0x20a400747498182)) (q (w 0x11a42bf47539256 0x20fc4c680788eaf 0xc8418d894e931b 0x2b3e18f867c956f) (w 0x2b4e45d8ad1899e 0x2b561908315120d 0x34a56bc4690805 0xd40008003065e)))) (q (q (q (w 0x135c33e432f80c6 0x1d441128ab895b3 0x23c2112c065000a 0x84c55cc3150636) (w 0x3a561cac315b7 0x241256ec8b31032 0x2b5446585af0526 0x2b7e1098211062a)) (q (w 0x1fa4109867315a9 0x2b561d087890dee 0x832570c9f90fcd 0x1d42571c31b051e) (w 0x27943c34ae58fea 0x2ba61d082c315cf 0x217c433828f0421 0x88c572874495d7))) (q (q (w 0x42c0858303d6 0x1c740694aed800a 0x174c11187510dca 0x1dac37d87cf0b1e) (w 0x5c00280030002 0x2bb40318035002a 0x2a22577c065006e 0x1f43e58a898dea)) (q (w 0x2b7c0f54af180fe 0x88c3a886e50e8a 0x2b6c578858f0ba6 0x140008aef0592) (w 0x5400980170066 0xd40f482e103b6 0xdc1978aed00c6 0xa744724adb80ca))))) (q (q (q (q (w 0xa4c4a64adf91a2 0x84256fcadf051e 0xc3c1064aef8526 0x1d140f54af1851e) (w 0x1d4443e86e50b52 0x174c10a8223063a 0x1dac37d87cf0b1e 0xa3c57888610592)) (q (w 0x5c01980050002 0x2bb40ed80150026 0xd442f8065006e 0x16ec577887a800b) (w 0x2184109831710fa 0x144338ae90df7 0x4c0198adb10be 0x76c03f807d002a))) (q (q (w 0x18c01a81e905c2 0x160328037065e 0x14197c03715b9 0x15b454587a6800b) (w 0x1d463f5875a8e8b 0x1f3e4298971001d 0x25c6427896d001d 0x1d443b44a8b853a)) (q (w 0x1d62161c2c30476 0x8ec3c387518ff6 0xb0e1618ac30742 0x1c743acc7f50e59) (w 0x2b6e28784929587 0x3a576c3e10b41 0xc6c577c82b1286 0x2bce01981db0426)))) (q (q (q (w 0x2baa57ac5190d5d 0xb8400282c315e6 0x76c031806503d2 0xd401b807d00fe) (w 0xcc0088013002a 0xb845748ad495d7 0x19401a803703d2 0x5403e807f00c6)) (q (w 0x2b5601981db0026 0x12a2579ca0d0751 0x1bec42f4af78cce 0xb0c5758ae915aa) (w 0x5400980110066 0xb840ed807f00fa 0x19401a803703d2 0x1ce2002c00500c6))) (q (q (w 0x19609c875d0fb6 0x1d120f4c1ab0215 0xf72161cadb0a1e 0x1bee2018401085a) (w 0xcba39cc6010d75 0x2b644294005800a 0x19411f4745862a 0x3a032c5f50a32)) (q (w 0xac417147458e8a 0x8542dd8a8a95ab 0x1d14007802f1056 0x40c16b4745862a) (w 0x1af414e83bb0cae 0x25d429f847506c6 0x10041ff806509a6 0x256420d895d1286))))))) (q (q (q (q (q (q (w 0x1d141e383c9082a 0x19618a87cd025e 0x482081cad9120d 0x1c7439880d115aa) (w 0x8943cd86e50dda 0x139c21585d30822 0x1d6c09c823f0476 0x1c0437b87710e6e)) (q (w 0x416687650ed2 0x4c00880070006 0xd40338063002a 0x16002807f00fa) (w 0x2b6c003cae10ce5 0x134c266890111fa 0x95c03c81950222 0x208447d8213042e))) (q (q (w 0x1fec3e540678206 0x2ae403388f08207 0x440198065000a 0x1ec00a8013002e) (w 0x16065807f00fa 0x19640e88d5001d 0x192033c28900f1 0x1601c8a11000a)) (q (w 0x1cf2112c7db0eb9 0xbc109423b8dfe 0x11d61bf82ee84af 0x96437bc15f00f1) (w 0x1cf63e387fe8e03 0xbda3a2c0391421 0x11d41bf875b8ca6 0xa3c10b447583da)))) (q (q (q (w 0x16019831b000a 0x1fb23aec37b00f1 0xf2420047cb8dfa 0x250e00788fb878e) (w 0x2b861c186690dad 0x85a574c2a90591 0x145774aeb8636 0x2044435800e800b)) (q (w 0x1601a800515f3 0x208257dc64f0685 0xf9a57ec02f157e 0x1ab257fc65f0cc2) (w 0x1a1c3564b018c8a 0x257416189649607 0x250c582c4d3001e 0x17d43554b078f9a))) (q (q (w 0xc545834b098d02 0x23d647a800e960f 0x2c2e1f0866b0955 0x23d2586c6a10691) (w 0x4c00b8033160e 0x2c1e065808100fa 0x2552510c3151441 0xcc57e8039160e)) (q (w 0x2bf634a86b892ab 0x1d9a583c61d0dad 0x54544c2cd1512 0x2554587c07d0026) (w 0xd457c800500fe 0x25561b682d4800b 0x84a588c03515f1 0x10d435c4b1383e2))))) (q (q (q (q (w 0x177c31e4b15886e 0x2c5e30086c08c7b 0x1cd258cc65d0ce9 0x1419747358ff6) (w 0xcbe12f8078800b 0xb2a58dca89120d 0x20840074b1d94b2 0x135c47d8a89163f)) (q (w 0x20fc0074b1b9636 0x4c0198b1a9643 0x2c6e03f807d002a 0x2c42591c4bf10e9) (w 0x1e23a2c7451636 0x2adc56c4b1b83da 0x19f255bc7cf1422 0x21f418e8b259646))) (q (q (w 0x2ade55b886d10ce 0x1e2593c50d0ad9 0x1fda594c385070e 0x1d1455b4b2b94ee) (w 0x2c3a3a2c039006a 0x20540074ab780fe 0x23ec55b8b1e961f 0x2adc47f4b1f8066)) (q (w 0x23da58fcb1f0982 0x2ade01c8b1f156e 0x47c27684e70921 0x34c38e86e50e5a) (w 0x4c00b80030002 0x13b6002803500c6 0x1b9623484d30afd 0x1cba396c82111e9)))) (q (q (q (w 0xaac38f811d0dd2 0x457482c901a2 0x18c00a80130006 0x2c3a000c005006a) (w 0x1f9c33940039122 0x4763b380d18dea 0x257459040018002 0x23fa37ac4cd0dd3)) (q (w 0x2ae40ce81110982 0x447888f7110e 0x32c01c8033156e 0x65888745000a) (w 0x1d1629c83690d79 0x43a478c4610afd 0xc5400180bd1592 0x2246448800e91eb))) (q (q (w 0x23d4374800709d9 0xc543e68039000a 0x606580330002 0x164238965001d) (w 0x45084007833e 0xc5c16a40018072 0xd40008af889db 0x42a000c03715ba)) (q (w 0x257626688f5817e 0x2b6239bc9ef0e6d 0xe3417949658642 0x2ae61ae86bc956f) (w 0xb32587c3210cf9 0x4d639681350e6e 0xd0c1a3815f065d 0x4d609a8002865f)))))) (q (q (q (q (q (w 0x4d239bc3790eb9 0x4c00a807d0002 0x24ac00740018022 0x4d608e8ae88023) (w 0x12623aec19f0215 0x2fc29c8b1188fa 0x2c86489800e963f 0x1f403f8a890e59)) (q (w 0x12a200ac013002a 0x2bcc3394b2d8caa 0x155433386d895e7 0x2cc60198942965f) (w 0x13044b0c961001d 0x25664ac800e9667 0x2cd61c7839100f1 0xb2a59bcb331661))) (q (q (w 0x13044214b398556 0xc6c0ce81111677 0x32c0198b371056 0xe45088001002a) (w 0x2cc40178abe8003 0x224200ac0330002 0x1f40098017160a 0x418a87cd0102)) (q (w 0x2c1600a80330196 0x205441f82c3108d 0x5c00a84d3160a 0x1f34040807d0026) (w 0xcc0658001062a 0x2f4599810e8027 0x43c2608843062a 0x32c0198013017a)))) (q (q (q (w 0xe45088001062a 0x4e37e873a8003 0xd0200ac5590db1 0x457c40398712) (w 0x1e5c2084001806a 0xb0e06382da806b 0x85237ec3e1095d 0x456e473b84c6)) (q (w 0x89c01c4001806e 0x48c1c58342806f 0x1ab201bc03700f2 0xdbc16d40398c8e) (w 0x1d76269875c8f9b 0x1ff43d4c7eb0f51 0x2c1632386c8907f 0x123a598c68d0665))) (q (q (w 0x2cce05882c70c96 0x2cde0b384fb0ac1 0x1f603f807d0751 0x6c60d8806f036d) (w 0x1aaa0dbc7eb0ff9 0x1fd43714b3d8d02 0x2d0615582c4967f 0x2d0e048825b00f1)) (q (w 0x2d16150828d00f1 0x85a583c695160d 0x2d1e18d8217809a 0x1e25a4c3e10b35) (w 0x284c3fb428b8516 0x2d3623f84969697 0xf8a5a7c16f0749 0xd8c35e4b518aaa))))) (q (q (q (q (w 0x2d5623f849c96a7 0x2ec37087f10e31 0x24403c40bb801a 0x189c36d46e182c2) (w 0xd041a1822902ce 0x1c6635086530cca 0x2d5e21d85db0841 0x2d525acc0b10599)) (q (w 0x167444e4b558a46 0xb9a5adc6090c1a 0xe8a5aec025004e 0x279c1634b5f945a) (w 0x2d8e0f082e296c3 0x2bb25b2c65f15d9 0x36c17a4aed8cd6 0x2da61558a4a96cf))) (q (q (w 0x1ca2505ca0b0e4d 0x21640074b6b8f8e 0x9741174b6d92ee 0x2dbe0ef82e2845f) (w 0x1e6a02ec05d0491 0x190a376c4110dda 0x3e4106479b853a 0x2dc634a8b6c81f3)) (q (w 0x123a5b0cb610ce5 0xd9c3604b738162 0x2dde02180f296eb 0x2dda5bcc4d10ce9) (w 0x36c1794b7b82fa 0x2dfe1e8849296fb 0x2dfa5c0c4bf0ce9 0x61c0764b838a1e)))) (q (q (q (w 0x2e1e26b867a970b 0x1e9a5c4c0db0955 0x5ec1d24a5b94b6 0x1e663cc84109717) (w 0x15b25c6c4570ad9 0x2ac5bd4b8f951e 0x1d363f5874c9723 0xbc25c9c64f0ced)) (q (w 0xac450b4b9583e2 0x2e5e0b3812c942f 0x19542bf842d092d 0x2e6606182d6885b) (w 0x289a5cdc0c105ad 0x29740794a278642 0x1c36386806a973b 0x31237fc6ff0e55))) (q (q (w 0x1fac393472b8286 0x2e7e2f486aa8e4f 0x1e239ec73d0e51 0x19e25d0c295050e) (w 0x20fc2464ba38976 0x2e96325848c907f 0x1d9c3d38ba78592 0x2ea60e98ae88ecf)) (q (w 0x2eae06780cd1409 0x12325d6c2a90589 0x134433e4baf8c8a 0x2ece286848c9763) (w 0x161e2c2858713e9 0x126a5dac7c30ad9 0xb6a5dbc2d90cb2 0x283c3394bb98cb2)))))))) (q (q (q (q (q (q (q (w 0x1fe606887f89777 0xbd417982630ded 0x2ef629184fe8def 0x19d25dfc5390931) (w 0xaa41734bc18cc2 0x3cc52e82c685cf 0x2f1650583aa9787 0x2f1e15d835305b5)) (q (w 0xe925e4c0b11785 0x1f2c3394a15942a 0x1e7420847298e52 0x1f2e18782dc8f3b) (w 0x1a1c5e5c5130d59 0x127c23e84e0979b 0x2e945b044e1893a 0x1f9c3fd87a7016a))) (q (q (w 0x197c33d4bcf8ce6 0x2f4e52c848c97a3 0xa3c1d94bd5858e 0x2f66331867697af) (w 0x15825edc31705b9 0x2f7625584ad0902 0x2d5a23ac30308e9 0xf2c35e86bb09ea)) (q (w 0x18742cd4bdf8caa 0x1f8c3834be18cca 0x2f8e12682e28e0f 0x2f9602d819b02a1) (w 0x8525f3c6810d91 0x8aa5f4c29f0096 0x15242544beb8bba 0x1fe401c4bed8196)))) (q (q (q (w 0x1da40db86ac97df 0x2fbe5f78b608ed3 0x1b525f8c82900f1 0x32c2544bf38c3a) (w 0x2fde3258b6097eb 0x1a045fcc7f90d59 0x1da63b482c697f7 0x15062a384170a81)) (q (w 0x19942a3c61d0b39 0x2ffe08e82c497fb 0x300620a841b0a79 0x17d4601c7f90d61) (w 0x301e322848a980b 0x1ff43d38c098d5a 0x1fa43f387eb0ff6 0xaf41a783429817))) (q (q (w 0x303e2808c04981b 0x1902608c7f91605 0x422609c44d088e 0xaa45234c158056) (w 0x1b7432786da982f 0xe4c1ca80788db7 0x19e14d80668dbb 0x3066226844b0db5)) (q (w 0x306e40c85cb106d 0x2d1459485590db5 0x22d42db8980983b 0xf1c1e483fc983f) (w 0x172c2da88c09843 0x29944414c1f983e 0xc42d148b39166 0xdfc03c4c23805e))))) (q (q (q (q (w 0x19ac5a44c258702 0x10d421783fc984f 0x13d427984a49853 0x6740d585409857) (w 0x10ec2ec8420985b 0x2c6a617c6410c86 0x2c6e17982f101ae 0x3a4b4c969001d)) (q (w 0x20945904c319802 0x30ce2808bfa9643 0x1b6250fca1f0ce5 0x199c2aa84b9165a) (w 0x1e414383b6965b 0xc6c1dd4c359652 0x2ca431086da986f 0x15c62b881ad148a))) (q (q (w 0x30e630d85fb0c7d 0x30ba61dc2971825 0x307261ec8db11aa 0x299430d8c3d0542) (w 0x236c40e88d50a42 0x2f3c44448d588d2 0x30ec280891314ca 0x236e23482971872)) (q (w 0x2042489c61d0c81 0xb401588150eba 0x24ac532888a983b 0x30fe1be83b6987b) (w 0x30742b88c3d069a 0x30e404f80b50162 0x2c0c5b08469052e 0x19cc3f487eb0ffa)))) (q (q (q (w 0x30ec46d82a90a02 0x23545e788848ae3 0x23aa2b8c5010ae2 0x3a46ac5711866) (w 0xf74202441b8836 0x166410848db9842 0x19041e4803107ce 0xf761e383dc8b33)) (q (w 0x30ce05a80b110b5 0x12e41ee859907fd 0x190c21d848511b6 0x166614b8c3b08d2) (w 0x216a46dc50117dd 0x2d4058886b14ca 0x17ec2cc804d11b6 0x30ec14b84690c86))) (q (q (w 0x10f402d85448b33 0x308461748db812a 0x216439b893e9843 0x13cc6104c2f97ce) (w 0x1a9c61684d30afa 0x229261cc29708d2 0xd945f78bfb016a 0x310628085750776)) (q (w 0x151413386030c7d 0xd941a684f3073a 0xee41dd857d02da 0x1cdc4454603852e) (w 0x30cc5f74c43902a 0xca46208603034a 0x19c424286a70582 0x166461c82970a02)))))) (q (q (q (q (q (w 0x11a42b888d51876 0xa745754571890a 0x180e2368a488b33 0x235649988430e6d) (w 0x292620984190a79 0x2bae27b84f90685 0x30ce35384851861 0x1ff458188d5076d)) (q (w 0x130433987e90fd6 0x180c1b28a490a02 0x15c42a08c2d052e 0x2c0a46ac6a7090a) (w 0xaa45b141b7836e 0x243445689371873 0x1fac3b887fd1606 0x30ee3f287e9100a))) (q (q (w 0x27c620c1d30269 0xb441288190216 0x1a9c61688d51866 0x166624285710b32) (w 0x17a46ac81d1865 0x2352622c14b087a 0x24ca2ccc5710b32 0x1fa43f587fd1606)) (q (w 0xac61948d58ce6 0x16662b88599188f 0xaa417181db0421 0x1dc43fe8b03121a) (w 0x1f943f488050fd6 0x180a624c7370ce6 0x842301c2970342 0x31266248211805e)))) (q (q (q (w 0x1b1c0ed86090b45 0x24fc15482e30d02 0x200c3fe8b03121a 0x1fac1f0866b0ee2) (w 0x1f943f48c3b100a 0x1cdc594867311aa 0x20640588c409897 0x312462588251022)) (q (w 0x177c3544c49852e 0x123432282491897 0x1ff4280809f0292 0x1fec3d387e90fd6) (w 0x195c19f41498fce 0x844619433f868a 0xca41d94345852e 0xd943018c49068a))) (q (q (w 0x140433882c1052e 0x1a9c2428a490a82 0x1aa21a2c5710b32 0x123424986450b1a) (w 0x1fac3fd87fd0f4e 0x2c43f487e7026a 0x4d6466885f0ce6 0x68402583290761)) (q (w 0x4d462383448c07 0xd1628085710b32 0x52c0a4c1490ce5 0x254217853d09f2) (w 0x14f421d8248885f 0x22aa27cc14b09f2 0x1c422b8c9210b8e 0xf341ff45998faa))))) (q (q (q (q (w 0x52459d810a8e23 0x30b4619802d0056 0x1a9c242854106ca 0x171c40c4b3b95de) (w 0x30cc624c84f188f 0x303c1a28b3b051e 0x20740074b3b95de 0x1a9c2428c01181e)) (q (w 0x52427c4b3b9676 0xd940d0829500b6 0x13e635384850a82 0x183c59381851755) (w 0x740dc86a90c5e 0x1d9c24986810d8e 0xb8c172893f0c5f 0x24bc59480b10552))) (q (q (w 0x243449a8929104e 0x1e9c41488651272 0x2c43174b279606 0x216415482e305ca) (w 0x211c42788251022 0xdf401088391062 0x140427c8b270e6e 0x1dc435384851492)) (q (w 0x1ff43f288051006 0x1e9c3f487eb0f86 0x18be33987e70ff6 0xa5402d8603085d) (w 0xd9433882c10342 0x10be35384850a82 0x30cc108c02b0421 0x19c416083b10652)))) (q (q (q (w 0x1a9c242854106ca 0x312400746038c5e 0x12146008603051e 0x84462446038d4e) (w 0x312403c42119866 0x644108828f050e 0x1504317842f0c06 0x4d435384851492)) (q (w 0x2bbc1a285011676 0x13cc2be4135981e 0x30b4235804911b6 0x111c2be404989a6) (w 0xfe42cf42118896 0x18343ae89370afa 0x1b1c0ed80cb0c12 0xaa417182e50d02))) (q (q (w 0x24e4486893f0a92 0x8445948737185e 0x134c61683650292 0x1dc435384850092) (w 0x2c0c3f288051006 0x19cc3f487eb0ffa 0x10642a2442f8a02 0x52460e44138826)) (q (w 0x2f3c0728365085e 0x104c62144198a02 0x1ff45818bcf0832 0x140433987e90fd6) (w 0x12635384850092 0x106633583e10959 0x1ab2024c3450091 0x2c0c49f842f8d02))))))) (q (q (q (q (q (q (w 0xaa448645458a02 0xc05a82c7146e 0x151440087910ede 0x12142098b290e6e) (w 0x50412344138d4e 0x8a4354833f0bbe 0x25b44e48a650d02 0x194425641418a02)) (q (w 0x1244ed4247894e 0x12b65fd893e894f 0x1fa43f587fd1606 0x8a419f45458ce6) (w 0x180e60e8a65027e 0xeda317c5c71191 0x1d763538485185a 0x2f3c3f481b71115))) (q (q (w 0x1d741a681b78ce6 0x1262808049094e 0x129e016802b0be1 0x1b1c0ed86090b3d) (w 0x30ec49f82e30d02 0x1dc440187fd1606 0x1f943f488050fd6 0xfe433982a90a02)) (q (w 0x5b40b4857d0be2 0x1cdc03c8b290ae2 0x30b41d784a70422 0xebe26986a7090a) (w 0x1a041fcc5e90d51 0x3c4bb896d0ae3 0x1fa43f587fd0be3 0x20cc301475d8ce6)))) (q (q (q (w 0x1c6400a4603825e 0x155c12340158d42 0x543ae455781b2 0x394280860300f2) (w 0xa1c14a83af06ca 0x180e1a28049051e 0x24e438cc5c71159 0x1fac3fe8b030ebb)) (q (w 0x180c28086730fd2 0x134c024828f0422 0xd143538485185a 0x545fd862e8c07) (w 0x227c40a83af00f2 0x84414a8287179e 0x30b42698049051e 0x14041a286a7090a))) (q (q (w 0x1da2024c34d0c06 0x1240db4211816a 0x27a2024c5010c06 0x188c36b43af900a) (w 0x12602480648c07 0x18be235804b11b5 0x694317873713b5 0x12e41fe47698a42)) (q (w 0x124c1e6899111b7 0x19cc3f387fb0f4e 0x111c22488710162 0x235625c88d49323) (w 0x183449b49e98a02 0x24cc36384771616 0x24fc0588681091a 0x2c0c06588651272))))) (q (q (q (q (w 0x200c3fe87a705ca 0x20143f587fb0ee2 0x19cc3f287e90fce 0x276c593cb290552) (w 0x18bc4c8876913d2 0x148428084850d4e 0xcf4121462f834a 0x22e23b4c14b067b)) (q (w 0xeea4c8c9990b8e 0x19c4160862f0652 0x312a317c365034a 0x8a424682450c8a) (w 0x2cee0588bee93d3 0x14043178c1d9022 0x904064814a8c5f 0x1e439b8123067e))) (q (q (w 0xa541438365034a 0xed446a8b269887 0x69424282c11886 0xa3c4c8829506ca) (w 0xa3c1948c1d0a02 0x140433882c10c5e 0x18bc59d88628c5f 0x19141fc462f8a02)) (q (w 0xfe63fe87a7091a 0x227c3f587fb0162 0x2f3c3f487e710b6 0x18be280862f0ce6) (w 0x1f9c3f587fb07f1 0x217c05886730fd2 0x4d4024862f11ca 0x303c2808aef068a)))) (q (q (q (w 0x4d64f0814a8093 0x20ac618434580b6 0x1cfa1fcc4850d4e 0x3052317c70b0fe2) (w 0x13e417280790196 0x29241d8837b06f2 0xd940a482a9185a 0x1dc435384850a82)) (q (w 0xdee33987e5100a 0x1b1c33586091845 0xdf45b188591096 0x1cfe32984ae89f3) (w 0x13d627a84f315d6 0x13e427a805d0a79 0x1ff440186a90bbe 0x20143b887e90fd6))) (q (q (w 0xc415486730fca 0xac08584d91032 0x15041b28149005a 0x121433886a7185a) (w 0x30cc280837b0636 0x14f421d805c86f7 0x21641be84f509f3 0x42c26c837b0d02)) (q (w 0x30cc016802b0062 0x15041b286710292 0x20943538485185a 0xdee1fc80491866) (w 0x12ac27986670ac1 0x2ecc23b8843048e 0x1cc42388110162 0x138c619802d0062)))))) (q (q (q (q (q (w 0x1214524867106f6 0x1f9c3fd87a70d4e 0x16921bdc0490ce6 0x152412344f58cd6) (w 0x306c00748d59086 0x1214600837b051e 0xdee02483f90d4e 0x24b2317c62f00d5)) (q (w 0x1ff458189e18b82 0x12433987e90fd6 0x16721bdc37b0a02 0x170446b4b2783b6) (w 0x124607837b182b 0x1cdc02d876886f7 0x1da614b834d076e 0x1cdc22684470c7d))) (q (q (w 0xa5c1db813500b6 0x1a044cf4135869a 0x4d42ef86a90ed2 0x1fac3fe85010292) (w 0xedc1be86730fd2 0x1214616834d052e 0x182431e41358d4e 0x11bc34086c70d52)) (q (w 0x2f3c09a8413114a 0x1f9440288030a02 0x19cc3f487eb0ffa 0xd3414b83b706fa) (w 0x4d63538485185a 0x42c30485730c7d 0x52434086c70bf6 0xac40a885914ca)))) (q (q (q (w 0x32c09a88331076 0xa5c1db837d05ca 0xaa43538485185a 0x200c3b88501179e) (w 0xd3433987e5100a 0x1aa432289d4826b 0x1cda209c5010bbe 0x25da1a2c34d068a)) (q (w 0xd140a0800f0ae2 0x121461685010826 0x1fa43f587fd0d4e 0x19cc3f387fb0f4e) (w 0x5061a68149026a 0x5044cc8571133d 0x1fa43f587fd0a02 0x30b461f81350ce6))) (q (q (w 0x5061a686a7090a 0x1fac3fe85010be1 0x52609a86730fd2 0xdf41a680151869) (w 0xa540a4837d1832 0x12146168141050e 0x27d200ac1350d4e 0x7440e2847b08f2)) (q (w 0x4d63d38767091a 0x542808bcf1121 0x42c2b786d8802b 0xcfc1a0813f0ca6) (w 0x1a8c5fd885906fa 0xac40a8a650452 0x5401688331076 0x1a9c2428c2d069a))))) (q (q (q (q (w 0x12b400ac501179e 0x1fa43f587fd1606 0x169209fc5010ce6 0x199431186d516a2) (w 0x277c1718c3b03b6 0x30b41dd831b027e 0x1dc415486a7090a 0x30f441487e5100a)) (q (w 0x2c0c4958bcf1262 0x19cc3f487eb0ffa 0x540db83650a62 0x199461d413f8a02) (w 0x277c59485590db2 0xa5403c8bfb127e 0x14c409f828f050e 0x6dc49888291256))) (q (q (w 0x2bbc1bd8049002a 0x1fa43f587fd1606 0x12450885010ce6 0x2c45bf40159642) (w 0x1404007886b027f 0x19cc3f387fb0f4e 0x299405889e88283 0x14040a088331022)) (q (w 0x1fa43f587fd06ca 0x19cc3f387fb0f4e 0x124c1e781348283 0x204453280b10b9a) (w 0x206441988391062 0xb040a0828f1886 0x1fec3d38501090a 0x20143b88b5d0fce)))) (q (q (q (w 0x4d615486730fca 0x1e9c09a813f10e1 0x140433987e70ff6 0x4fc43241359422) (w 0x1fec3fe87a71606 0x19cc3f487e70fd6 0x2cec436413f8a02 0x4d62808135027e)) (q (w 0x1fec05887a716fd 0x2f3c3f3885b1126 0xdec57781350ce6 0x2c8428080150092) (w 0x8643bd8332802b 0xdf45b64135900a 0x4d609a8244827f 0x303c00a80491829))) (q (q (w 0x1260688766802b 0xddc15e8aeb09f1 0x346353848506ca 0x52c04f81d30091) (w 0x230c03c81910246 0xa5c1478287052a 0x10f4524850101a2 0xddc15e8aeb0a7a)) (q (w 0x126353848506ca 0x124427829700b9 0xddc575853d0876 0xd9424286a7057a) (w 0x34660888288093 0x542808049001e 0xfe435384851802 0x303409e83b68093))))))))) (q (q (q (q (q (q (q (q (w 0xaf41bb82f90c9e 0x30cc068802f005a 0xfe41b280150a02 0xa3c6238c3281a3) (w 0x1261fc804901a2 0xaf435182290681 0x9245ab824281a3 0x20a44958c2500b6)) (q (w 0xddc1b285211262 0x52618283ba8283 0x52443888111849 0x27c058814b00b6) (w 0x1dbc19a8a37022a 0x200440287910ef6 0xaac3438b030fee 0xd940d285010282))) (q (q (w 0x3460688a648283 0x21720a4c96d1272 0x28dc058887b0b8e 0x2c0c40087910ede) (w 0x5060a089da8297 0x30440dbc93117e1 0xed410cc3770702 0x6940a08287052a)) (q (w 0x1c621a2c3650a02 0x52424282c11886 0xa5410c8345060a 0x50414b828f050e) (w 0x20a20a4c3650a02 0xd940a4883301a2 0x50414382950432 0x36c12340d18a02)))) (q (q (q (w 0xd1618283b48293 0xa5c147899101a1 0x6941a240d18282 0x86406885010296) (w 0xa5c1478287052a 0x12457783650282 0x1ab200ac0150a02 0x19a417c4049907e)) (q (w 0x346016802f10b2 0xb320a0c0b517dd 0x2e94163414b9472 0x13dc27986d88433) (w 0xdee32b86d8868b 0xfe62808bcf0005 0x104e33780dd05e5 0x303c032801507f1))) (q (q (w 0x1d843ea8740802b 0xd6419e814e87f3 0x29dc3f2433d80b6 0x1e5c3fa87d0887b) (w 0x1cba208c4110c2e 0x12b608f800d0dce 0x6ec04e8159016e 0xccc19a8a37058a)) (q (w 0x1dc43bd876f05ca 0x1f943f788050f22 0x304227bc6870552 0x141c27b44f98a1a) (w 0xcda27bc6731822 0x20145284337823e 0x15be06481508a7b 0xb140de85d113e9))))) (q (q (q (q (w 0x1ff43b7864d0d56 0x20143f587910fba 0x19cc3f287e90fde 0x29c24386870556) (w 0x141c1558b61016e 0x119432141bd8a2a 0x6f60de8bfa8ae3 0x1cda048c0910e01)) (q (w 0x20143bd433d867a 0x53c20d812c8ae7 0xd9403785cd80b6 0xd9461b45d1867a) (w 0x151628685448be3 0x4d651b81350ec9 0xcd42fdc7910f01 0x247427b89348c7b))) (q (q (w 0x4bc2a2884512c6 0x2bbc2e88b29067a 0x170c4564545802a 0x1a1c3fc86aa8ba3) (w 0x17c419e85df0ba2 0x22b42e5892c8ba3 0xaac5b046a98dca 0x45431e87ee8dcf)) (q (w 0x18f604f814d0ce6 0x1aa415586870dce 0xd9419e85f10eba 0x1a1c15581348be3) (w 0x17c415586870c7a 0xd9400a85450ba2 0x2bbc1b283b715de 0xe042e68c24826b)))) (q (q (q (w 0x4d418283b106ee 0x25645778365002a 0x151602d856e826b 0xd9400a833d076d) (w 0x2c4434433d95de 0x3227bca3709ee 0x13dc008456f8dc6 0x1e443b8876f16ba)) (q (w 0x19cc3f287ef100a 0xcf41548135025e 0x16c08a814e8023 0xedc3bd8b29066a) (w 0x28dc4938765100a 0x2c41558687037a 0x245c4888863121a 0x5419e80111046))) (q (q (w 0x256409a8aef06ca 0xd942a28c248023 0xcf60588a36837b 0xabc15681d11405) (w 0x4d40de83b689ef 0xd941608485002a 0x464ac801115de 0x1c7209ac5190421)) (q (w 0x1aa0dec00d167e 0x151639082118b32 0x502008c0110005 0x15e2008c0110a32) (w 0xb453741418aaa 0x17362258b368b33 0xf922e8c26117d5 0xf241f143e58792)))))) (q (q (q (q (q (w 0xf9e1e483e687c7 0x18a22afc44b0abd 0xf1c1ed45f1889a 0x120e1e5848287b7) (w 0x7da2b0c44b0ac1 0xbc0fa41f7805e 0x189e226862683eb 0x38a06fc02d01bd)) (q (w 0xb407040e3805a 0x11c6223847081c3 0x13a223c44708e5 0xac028404f8056) (w 0x11ce1e48afe80a3 0x2d0a225c44b0dc1 0x94069444d889a 0x35601280d481a7))) (q (q (w 0xf7a22fc43f08bd 0x8c02240298052 0xf7e221854e808b 0x185a2a7c4430aa1) (w 0x10fc22e4551888a 0x7ae01381ea88bb 0xb9230bc04d157d 0x11fc5de46298562)) (q (w 0x1aa645c88b28c7b 0x10b2370c31f15b1 0xc2c5ec442d8a52 0x1c0601187028dc7) (w 0x161a37dc8fb0df5 0x11142084587878a 0x1c0e2688a348823 0x2eaa01bc2bd006d)))) (q (q (q (w 0x304c6104719804a 0x1d761848b1a8e83 0x32375c6eb0019 0x1be400f400d8dde) (w 0x1bbe387806a803f 0x1aa37cc70b00d5 0x1c5c044406b8e26 0x13c63d784f08113)) (q (w 0x1932385c7df0c99 0x1fcc349464d8fc2 0x13c640284f08d27 0x22200fc7db003d) (w 0x1f1c3ca40898fb6 0x1c4e3fd877c8e1f 0x1d3a385c7fb0e15 0x1fc437c47178f22))) (q (q (w 0x1c6e3fa871a8df3 0x15ba3a7c7f50f61 0x1fd401a456f8fea 0x1a4e3fa8692806b) (w 0x1c7a3b0c7e30f25 0x1f8c3a3471f8fc6 0x1d9e3ea87d28e8f 0x32375c7d50dd5)) (q (w 0x1eec035400d8f76 0x1c263c1870880d7 0x1d0a399c7830e65 0x1e0c3a547438f06) (w 0x1d8e3c187628e97 0x3a1e3c3c7001d 0xf2c0074415882a 0x107620e800e8797))))) (q (q (q (q (w 0x3a1dec3bd001d 0x20bc00743c98792 0x1dbe4ab800e8ed3 0x1082007c975001d) (w 0xf0401444219066 0x20ec4ac40298882 0xf9622483e48783 0xf9a1f1c44907c5)) (q (w 0x112423943e78892 0xef641883bc8883 0x1da21e4c0310791 0x20e43b744498042) (w 0x108641d842088e7 0x25a231ec6990c79 0x210c4b047699096 0x3e42b800e8edf))) (q (q (w 0x29a201bc359006d 0x17cc3cc47718cda 0xf0403c477b9406 0x1e061e3849c8efb) (w 0xb923c1c2a905c5 0x196424e47918552 0x1e4091833e8f27 0x194c57d47958e6e)) (q (w 0xa1c14a87948f2f 0xabc50147a7869a 0xe3458647af855a 0x19ac1f247b1857a) (w 0x13fa3ddc2470952 0x27943b946a58d4a 0xaa43c882c70f8f 0xef42398a048fa7)))) (q (q (q (w 0x20c37987bc8fab 0x1ab40ab84e507be 0x28ac5f383a50746 0x1fbc3f38a770f1e) (w 0x29323edc6810fca 0x11bc32147dd86b2 0x9c42f08aa48fbf 0x264c4228a048fc3)) (q (w 0x195424c47e392c6 0x1fae2e188be8fd3 0x8223f8c2b116dd 0x2d920e1c1dd0386) (w 0x1fd617187f383b6 0xc4c35e864f0cf1 0x1bc15147fb86c6 0xc4c5c986bc8547))) (q (q (w 0x2a7c43c480386c6 0xe8c3c28a1316c6 0x217c43282730562 0x20be0ee82e2900b) (w 0x24b43f882b10e32 0x10c01f895312f2 0x1c9c07680f30076 0xe943c287891426)) (q (w 0x20ee055817b1067 0x20ec402c80510f9 0x123428b879c907f 0xccc27786450d1e) (w 0x1bc438c821b0662 0xcc606680ab0562 0x2272277c83f15b9 0x1e145098b63153e))))))) (q (q (q (q (q (q (w 0x220c13982b10746 0x13bc442888b1142 0x197c33089ae89df 0x285c435c675107f) (w 0x179411e487182f6 0x14243cc81cf043a 0xb8c325848d0a2e 0x2ac38c8a0303be)) (q (w 0x24bc49480cd04e6 0x73c159882e839f 0x1d443c28a1310e2 0xec011878713f2) (w 0x1c9c07680f3007e 0x5ec13983ab0f12 0x2c2a0e7c7cf0156 0x237c47180cb0796))) (q (q (w 0x284c3938b6301da 0xac45c587850f12 0x2ac0bd81cf119e 0x2f0445e41cf900a) (w 0x22720e7c1cf118a 0x284c5b188990fea 0x9cc15883a30f0a 0x221444588a11106)) (q (w 0x246a0e7c4ef039e 0x1ba40e789231782 0x193c3308aba839f 0x251418988f6843b) (w 0x2404189894889df 0x10fc01283308bcb 0x143c24983bf0ada 0x87433a47f58156)))) (q (q (q (w 0x20be3938bb4900b 0x26d2448c64f0d79 0xc4c33c88b38cc2 0x201640289511212) (w 0x1c6445cc3d30925 0x3cc0ee813302f2 0x27e417187f1066a 0x201c3bc85fb0dfe)) (q (w 0x1eec2a486c9101a 0x2ac15880430196 0x3bc55386288267 0x23ec09989b291f7) (w 0x1af432a867f16e2 0x2614021899b12de 0x228448383630156 0x20144a789cb1276))) (q (q (w 0x249e0ee87188267 0xac450982e30fe2 0x2d8a495c03f0076 0x15244e086c914d6) (w 0x32c4d984a91616 0x87c10d8a04925f 0x2cc407681530232 0x1ddc3898b6b066a)) (q (w 0x18a401d803f0ee6 0x19fc5b8892f11f6 0x25bc35e86550c9e 0x2ac158899b10a2) (w 0x24ec450890706c6 0x4cc402894f1396 0x219c3fd887c8267 0x2342402c87f10c2))))) (q (q (q (q (w 0x239c47488cb0ff6 0x231c3fd88c491f7 0x243a497c8a9115e 0x23b449189250ff6) (w 0x201447d892f0266 0x12b2099c6e9039e 0xcd4364821f09d6 0x73e158868d1662)) (q (w 0x15b42b585030a9d 0x1c6450184590f6e 0x33c0e781c3019e 0x20cc07880a3015e) (w 0x226425d889b030e 0x1c9c3a687c50fe2 0x1e34509857314ee 0x10c1d187850f12))) (q (q (w 0x204c44a888f1126 0x70e139883b1116 0x24cc4af898f1255 0x1e2439380f301da) (w 0x2ac0bd83ab0f0a 0x70c25f889904e6 0x3cc49580ec8387 0xe8c3c287890e4e)) (q (w 0x24ec45080ab02f6 0x9cc0e1896f1336 0x251c52088fe8387 0x179433b47fb843a) (w 0x124c1f5856c8bcb 0x1c9439389f90f86 0x143c055894516f6 0xfac47b480582fa)))) (q (q (q (w 0x1f0c249856d1482 0x3cc392872713f2 0xfae0be850f0156 0xfac02184ef0ced) (w 0x1fec25d85e5100a 0x22cc520421d843a 0x87610e89511212 0xfae44388031119)) (q (w 0xfac10e84bf0ff5 0x87425f89b487d7 0xf7a10ec3eb1146 0x84408d83eb8f72) (w 0x29dc3f883350d92 0x13be1588a130ae6 0x1f3a2f2c1df124d 0x87637481c3043a))) (q (q (w 0x1b1c2a582210821 0x1fee158868d1662 0x1fec4408b7117e5 0x114422b854910f6) (w 0x143c0c0856d0ad2 0x21d2228c87910d2 0x21b422888770976 0x1fc43c687c514ee)) (q (w 0x2d8c43c865f0ae6 0x9cc1d187851426 0x219a228cb230562 0x216c43e84511006) (w 0x87443f886510c2 0x246a10ec1330dd2 0x3cc0218915097e 0x5ec1d587890e4e)))))) (q (q (q (q (q (w 0x243a228c0ab04e6 0x218c44484511006 0x8744768923124a 0x237a10ec1330dd2) (w 0x1146442883b097e 0x2334228880311a1 0x239c47488cb10be 0x87609986e9043a)) (q (w 0x143c2b683ed0925 0x12fc25d88b5117e 0x1c9c3e280f3117a 0x1e1c3c4878d13f2) (w 0x2174055817b1716 0x114440188ae88a3 0x22a444188c7118a 0x4ce3748133043a))) (q (q (w 0x264c10ec5e505c5 0xefc10e445192c6 0x143c2b68493087e 0x3b401d803f08a2) (w 0x123a228c0ab01e6 0x100458583cd08ee 0x3cc07680330196 0x2d8c435445787c2)) (q (w 0xac45c587851426 0x1f3c57c87530006 0x2ddc38184508ff7 0x27e439387c50156) (w 0x1e1c3c4878d1426 0xac40bd8b8b0f0a 0x12fc44948058006 0x1ba440287529067)))) (q (q (q (w 0x1fee3fd87cf15f2 0x876158821d0c51 0x205440881c310e1 0x1ba4099881d1052) (w 0x9cc1d1413385be 0xcd438987868387 0x8fa402c2730746 0x1e1c0a7875100a6)) (q (w 0x9cc40283a3022a 0x22422d83de8ea3 0x1ed42a8803f0306 0x1cc43ac87670422) (w 0x8840a7811f00a6 0x2014598811509d6 0x1114346812f04e6 0x47c56180d2902b))) (q (q (w 0x20ee2d0884a9053 0x29dc36388150d91 0x70c3c2878b0ae6 0x2196304859c902b) (w 0xf242d048678d8e 0x76c0ef881511c6 0x2d7417180cd019e 0x20561588b630c52)) (q (w 0x284c3c281c300c9 0x193c33f8b71102a 0x20fc33b48158d7a 0x1e145098b6310e3) (w 0xdbc46583230386 0xac41cf82df102a 0x5640e681ce902b 0x20143148751013a))))) (q (q (q (q (w 0x1b0433f8b710bbe 0x284c158812f0d7a 0x70c3c28a770ae6 0x2184434880f06de) (w 0x4cc3a9881510be 0x56644781ce8267 0x3600687550445 0x16fc4b841cd8bae)) (q (w 0x1d463608601039f 0x1d42402c59d137d 0x4cc3fd875186e2 0x1ac3eb85508267) (w 0xce412985d70faf 0x3a3fdc68d0d8e 0x192411141338266 0x12ec54f4649823e))) (q (q (w 0x22740c3889b102b 0x2d8c5c583a51132 0x1d944f28a130f0e 0x223605882c690ef) (w 0x284c5b18a931345 0x225c5c588b38f0a 0x2be43a88877111a 0xe7c16083230552)) (q (w 0x2794525475185be 0x217c43bc1c30f0e 0x61c40a88e0912f 0x70c1d288df11c6) (w 0x2794509878716c6 0x22cc0e148d18eca 0x225c468888d11ba 0xb0419182a90ea2)))) (q (q (q (w 0x19d23a8c2df073e 0x61c4de88978976 0x2d8c1d289b5107e 0x1d944f28a130f0e) (w 0x21fc49e80b1146e 0x4cc15487511352 0x182459341338f9e 0x1b5a3a8c6c70f06)) (q (w 0x22ce30e8677075a 0x1e7410f868f0665 0x15402c86f3140e 0x4dc09c81170236) (w 0x1db400987650ae6 0xb8c53586c691a3 0xb6a47dc1df0c1e 0x1cb2493c6bd0cae))) (q (q (w 0x1232401caef1006 0x16fc402492b88f6 0x1e0c36381db0c12 0x1d945098a7716c6) (w 0x180432781d30592 0xac41b38b750d7a 0x192402c0b10d1a 0x172446b492f96d2)) (q (w 0x24c646f88e316ca 0x11462b1817d08a1 0x53c5ad805509de 0xcd411f811500a6) (w 0x177c49881cb04ee 0x1eac5b585730d82 0x1dac112876d0f8a 0x2d8c41f86c716ba)))))))) (q (q (q (q (q (q (q (w 0x1e0c0ed8629019e 0x29dc36484431426 0x1a34158892f0eca 0x8440c28bc880a7) (w 0x47c0ac87310076 0x3345ae8451110a 0x13ac2218629019e 0x1a3436482b1066a)) (q (w 0x72c316823e82b3 0x47c111827500aa 0x1ee43ac8ae50422 0x13ac0ac83df0f6a) (w 0x14c1b48b31066a 0x2dac2b988fb0c16 0x8943b687c50f56 0x3343638b5d0ed6))) (q (q (w 0x1e0c0ee8629019e 0x29dc36484431426 0xac4402892f0eca 0x114408f40538d1a) (w 0x13ac3dc873107be 0xcd411085510ece 0xac45b1868d1662 0x77c31480cf019a)) (q (w 0x167447141598f06 0x76c304805302b2 0x1e0c36486c7107e 0x2dac3d587c516c6) (w 0x1db4509857314ee 0xac4402892f0eca 0x115a029c6e90d1a 0x2e440be88d7097e)))) (q (q (q (w 0x5665b188e311be 0x2384228c4bb0281 0x23ac46f888502b2 0x2d942e4889282b3) (w 0x2d8c44e878303b6 0x1d941588a131132 0x3b222bc2b1111a 0x15402b817d0fea)) (q (w 0x1d942b980b108ae 0x1db43e287ab16d6 0x9dc11e821f047e 0x22343b582250396) (w 0x114444c44578562 0x19d2277c89b114a 0x4645bb87e30e06 0xcc2098c131022e))) (q (q (w 0x19d425d895f131e 0x2d7406680cf0fc6 0x13bc02a80570fa6 0x8fc11e821f08ae) (w 0x1eac05885df04ee 0x20fc3b582250eda 0x15cc3f881cb16c6 0xac444687651426)) (q (w 0x2294459889c847b 0xf0c4684277913e 0x15a424680230886 0x2c40be850f1792) (w 0x22343b687c50f56 0x15402b81308663 0x25fa098c5df047e 0xec00f83d3097e))))) (q (q (q (q (w 0x7a22bc7e3135a 0x1bbc0218a0307a6 0x257c4c7884112fa 0x7e22b84bb09a2) (w 0x87c0988275046a 0xcd419981170232 0x12ec4c74131844a 0x7c02b87e30e32)) (q (w 0x8fa00fc0cf019a 0xefc00f827500aa 0x1f4c3c1848f03ba 0xcc443581310c8a) (w 0x72c3f8823d04ee 0x8945b1883f02b2 0x284c2b98b6b0f56 0x22343b2876d0ed6))) (q (q (w 0xda41b382b10162 0x2dc435c85df0d7a 0x200c57780530dd2 0x169200fc13315f2) (w 0x3ca029c66b07c2 0x2a9202bc03f030a 0xcda098c54b0a9a 0x8443aa87310446)) (q (w 0xd9c58b406b80d6 0x7e00f87ce8267 0x1d4a0acc661112d 0x1b1a00fc00f003e) (w 0x12fc33d42238c1a 0x8d61e5865a844b 0x1a341d18a670445 0x140c285879c847b)))) (q (q (q (w 0x9d61838676847f 0x9962cd826503e9 0x29d213bc1db0b41 0x61c00243318602) (w 0x13be346822288af 0x1c0e055850f0919 0x1d5606e85610949 0x2e023b3c9f90925)) (q (w 0x5ec44d476b8cc2 0x198c50447f5830e 0x2c84402c72d1007 0x27e45bf4897803e) (w 0x2ac2878b910e4a 0x22963c383a29137 0x2a22459ca3713ca 0x1d5425548d18396))) (q (q (w 0x23ae57383a48eab 0x9fc459c0b11165 0x8c077492f8ea6 0x22cc3a940ef804a) (w 0x24c630089709167 0x24c436083710005 0x23ac51b493582f6 0x24d43a980b11277)) (q (w 0x61c1038bc8926b 0x171446b84d111c2 0x233415586630cea 0x22cc1398935119e) (w 0x12fc4a34207925e 0x198c33a85c5128a 0x198c13a48b3921e 0x2e8249acb21125f)))))) (q (q (q (q (q (w 0x24fe1dd83b50702 0x24d44594949860e 0x7c57c8897040e 0x81e1b786bc803f) (w 0x196a00fc01f0dd1 0xbec16a48978902 0x11e4281848c9167 0x7e00f87ce926b)) (q (w 0x19ea4abc16b01c1 0x27c16c495989a2 0x7e00f800e92c3 0x1cc249fc367127d) (w 0x13ac08f81eb156a 0x3340678255037e 0xcd427786c90d8e 0x29dc31482e31662))) (q (q (w 0xe943c28a130ae6 0x2e124b4c68d0562 0x2e8a4b6c629154e 0x7c56e49758cc2) (w 0x1a3430786c6803f 0x26462a686c892ef 0xf1429e49998d1a 0x110c362499f8786)) (q (w 0x55c36449d5888a 0x6f60de80d493b7 0x11e4281854b09e1 0x11e4272848c93bf) (w 0x281e0c183a893d3 0x9bc1d14a0984fa 0x28d60ba83a4942f 0x29261e183bf091d)))) (q (q (q (w 0xf7a459c2b91165 0x27a427843df93d2 0x13c623c811b0a12 0xfae4f4821107d5) (w 0x142637687b30a35 0x109e2468427091d 0x15aa526c27f15e5 0x2212528c43f0886)) (q (w 0xe8a442c36d06de 0x108c2494a6584fe 0x8c0784425884a 0x61c1d24a67804a) (w 0x1fbc55ac78f14df 0x140c2b44abb8ce6 0x267c1588910957f 0x2b6612786c69587))) (q (q (w 0xe92284c4270a11 0x1ebc3cc4ae58302 0x2bee5b886bc95d7 0x5e601f817901e5) (w 0x7a232c4650af5 0x1524364401f8b86 0x2c3613988e895ff 0x26d2506ca0d0ce5)) (q (w 0x109c3ce4b1b9692 0x2c8e322868f0d22 0x1bba593c5550af5 0x17941724b378306) (w 0x19ac37e45e585c6 0x2cee25c85788dfb 0x2a9259fc01f15b9 0x236646c881b11a6))))) (q (q (q (q (w 0x2d0e0778a491549 0x122a5a4cb5d1045 0xce25a8c3c3077e 0x23920e0c53d0382) (w 0x2a925abc89f06d6 0x1b1a5adc84d12d6 0x7142b746138c26 0x276c06780ec96d3)) (q (w 0x2cee2aa8b3a96df 0xcde325847b066d 0x2dd6409888f1549 0x2e0630d869d0da9) (w 0x2e4615880cf05c9 0xcd25c9c24f0821 0x1a1c52b415382a6 0x54e0a983a49757))) (q (q (w 0x2ed60aa815b0ad1 0x2ca221ec43d0d91 0x2ef61da83bb052a 0x70a5f5c50d17f1) (w 0x14345fd4bf18f1e 0x30061e48be097e7 0x277a606c51917f5 0x29ac277411b8236)) (q (w 0x28c24efc2b116c6 0x5c409b4a318a1a 0x9fc5364117822e 0x303e32e8b7894db) (w 0x2ef2112c6610449 0x5ec5bb4bbd86be 0x13442bf4c118156 0x9942d04c1388d2)))) (q (q (q (w 0xd7c1dd42658cbe 0x28e45814c15852e 0xf3c5524c19867a 0x2a8a60dc493126a) (w 0xb1260ec0f3013e 0x1f0a610c6ab1472 0x2a4435847c38e4e 0x308e2aa8a609523)) (q (w 0xace15982b50add 0xad615c82ff05e9 0x147628e85530af1 0x2cca616c3db092d) (w 0xb52599c9e513f2 0x37a618c2bb06a6 0x25d4597830b02d2 0x155425282470caa))) (q (q (w 0xa2a619c6610976 0x764164428b853e 0x97612e822a986b 0x2982618c3171861) (w 0x2f22530c661096a 0x5dc1d24c37830e 0x30f6266849a9877 0x1eee06585490f75)) (q (w 0xf6a5dbc3c7176d 0x10d41ed4c3f962a 0x194c33c4c438932 0x197434a865a988f) (w 0x312e23e865a9893 0x3b2626c4c70cf1 0x296e0bd848d14b6 0x19d2627c0b10fa5))))))) (q (q (q (q (q (q (w 0x61c1d44c51896a 0x3156265867498a7 0x148c35e4c578cbe 0xaa451e4c598d32) (w 0x317657382c698b7 0x317e0c080b50756 0x19da630c30b0ced 0x192c2f24c638642)) (q (w 0x319e291849898cb 0x2a92634c0bd05ad 0xb5a635c6890d16 0x5b42094c6d86de) (w 0x91c2558bdd0cb2 0x15ae547856a8827 0x29ba5eec16b01bd 0x2f742524c5d98ba))) (q (q (w 0xdec1794bdd8956 0x22ce1af88b286f7 0x19ea637ca331679 0x2eda638c663061a) (w 0x282c0784bb78182 0x29dc5f34c73874a 0x183c3058aa498eb 0x31e6265867a98ef)) (q (w 0x2a9463dc6830d55 0x31ea3f0c2710fc2 0x19145e945e18bc2 0x2c401c86ad111a) (w 0x298c3d4821897a7 0x2c45e988010ffa 0x31ee1858a9297a7 0xdea417c82f01e5)))) (q (q (q (w 0xb1a1bdc15d02c2 0x1bbc2b787af0142 0x2b43d74c7d8e1a 0x27c280849898ff) (w 0x28a63318a289903 0x4225cecb9d0599 0x197433c4c8382de 0x321e261867c990b)) (q (w 0x3226356856517cd 0x1dcc3ba8a2b1012 0x1ff46444c8b8d02 0xb143b289ef14ee) (w 0xaa464582e303f6 0x7ec1624c898d02 0x14143cc4c8b85c6 0x323635686ab0856))) (q (q (w 0x127a647ca770445 0x322c1d14c91817e 0xaa43c78a630ef2 0x1dcc4f28c5a9917) (w 0x1ab2649c1e10f06 0x15ba64acc8b1002 0x2a7264bc0a3015e 0x19845ee4a9d8186)) (q (w 0x326e23e8c99896a 0x2ab63648aad0ad1 0x304c2be84f30e81 0x100c027808d011e) (w 0x15a2027c4d108d2 0x327e0c38c9d8a1a 0x195406f81690db1 0x32862aa84a5048e))))) (q (q (q (q (w 0x1ab24f1c31313c5 0x2eca640c2c71902 0x28ac4fc850d1602 0x1a0c2f386aa9603) (w 0x11f425a84988bcf 0xa4e149863a9947 0x3a407588eb058d 0x11bc2ac807891d7)) (q (w 0x1b5a31fc63f0db6 0x187433286d502da 0x329e2aa86d4994b 0xed41d9837b0899) (w 0x532654c3830cd2 0x64403c4c45988a 0x7245014cab8342 0x29605282c6995b))) (q (q (w 0x7240ec87af0ade 0x2c1e3328b06995f 0x32c62aa86670949 0x43a3a3c7470ddd) (w 0x2762659c11302ba 0xc2458949d98612 0x32d62878bce9627 0x17d416286470d55)) (q (w 0x2a45f74cb783ae 0x12dc5434cb98a26 0xbda65dc0db0cde 0xa24612807901ae) (w 0x1aaa03cc31b0536 0x293a17bc6830bc6 0x13143ab4cbd86d6 0x108415f82348eaf)))) (q (q (q (w 0x129425e80de997f 0x1dbc2aa8667095e 0x330621083cb0792 0xf2401686671401) (w 0x225a500c41b0ede 0x13fa44bc69f0cce 0x2bfe23b864515fe 0x11f4258852b1859)) (q (w 0x10f621e86729987 0x29a2177c75b05dd 0x1a045e5475b8792 0x2d4054887294d3) (w 0x83c04782129797 0x2d8c5a586ac811f 0x1a7c36c4b4b8562 0x12c454a4cc58aa6))) (q (q (w 0x2b401e80f2952b 0x33260b180e0998f 0xcd25bbc18716ed 0x1cc4552811f0d1e) (w 0x92c5024ccb8422 0x92e0c483330376 0x33361e183bf0921 0x192667c3dd07f9)) (q (w 0xdac16e4cd186d6 0x26464c8870c99a7 0xe1466ac6210dad 0x3366236864299af) (w 0x1e7266dc3c7092d 0x9ec47147638ec6 0x9ec46f479d9296 0x10dc1ee494b928e)))))) (q (q (q (q (q (w 0x337e28086bc99bb 0x1a6c15d83570685 0x338e1b58bda99c3 0x190a672ca3f16d9) (w 0x1b1a321c3dd086e 0x7c417a46158c2a 0x7b41c982f099cf 0x83c04782a499d3)) (q (w 0xb401782f4854b 0x310e621849a99d7 0x30264fc8a2b1811 0x11c2676c16d0abd) (w 0x18ec32084310126 0x18ee34086c488e3 0xbc2362c16d095d 0x3232677c2f502d2))) (q (q (w 0x6242b64c8d85ee 0x198c2ce4cf188b2 0xaec3a94cf383e2 0x2f5e1b38bd699eb) (w 0xbc267bc6590949 0xe2615e81ed0712 0x33221f1c03107c5 0x14345e94cc98cde)) (q (w 0x33ee32e8b6c99f3 0x2d2a67ec3570d79 0x28543c14b4b8d0e 0xb140598b68942b) (w 0x17f435d4b69858e 0x194c18b82d899ff 0x8a611483469a03 0x296a681ccb301c5)))) (q (q (q (w 0x6243774a5b8a32 0xf9601883e49a0b 0x11021f3c03107cd 0x30c37444418062) (w 0x342649880649a0f 0x168a4acc65f12b1 0x19bc5c445a38cbe 0x329e3338ca69713)) (q (w 0x33a2685c321042d 0x1a4408d4ce98cd2 0xdee1ca837a8237 0x1e5237bcceb0ded) (w 0x19bc3aa4795869e 0x7e0fc801e8eab 0x2d6a5bac89516e9 0x110c0984b5b932e))) (q (q (w 0x1f5622487d48263 0x3192278c69109e1 0x111463b4c658786 0xcde322833698ef) (w 0x306a1f5c44307d5 0xa043f04c1b999a 0xbc018859e8fc3 0x34363508752999b)) (q (w 0x2a52687c66d0eb5 0x110433a4a9588fa 0xdee334837a9a23 0x296a19bc479066d) (w 0xae45904a5b8156 0x345667d86749a27 0xd22352c1270d49 0x2c3a68bc6a30bb6))))) (q (q (q (q (w 0x2a9c1744d1989aa 0x2c145b14d1b81e2 0x18be317818a9a3b 0x347e2aa84bd0af1) (w 0x34860e881c51405 0xb341628c7f1919 0x1ac263fc9e51456 0x1e12691c5f30a22)) (q (w 0x35263aca6f18ea 0x1aba692c2110e42 0x1abe3438b391472 0x2e9a693c76b1235) (w 0x19846284ba793f2 0xed41508b2898a3 0xaec16d4d298776 0x61401f80f09a57))) (q (q (w 0x34b63c982da830b 0x30b2093c127029d 0xf942574c2d88fa 0x30662868c189a5f) (w 0x2bea698c4770919 0xde419f4afb8a66 0x34ce051892a86f3 0xb3269ac0b10919)) (q (w 0x34de0548b7b14ba 0xb1a059c0b30f5d 0x34e64f28a2b0072 0x34ee35d843b0d79) (w 0x316a69ec3171525 0xf8a69fc3a315ce 0x23026a0c4c309ae 0x26fa6a1c8c30b4e)))) (w 0x350e6a185ad0b7e 0x2a626a2c59d07cd 0xd478d36 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(1,1277980),(2,1835104),(3,88521223381088),(6,2150098839976533167854894152990724),(7,2064508),(8,3570132465858263811203232050970677),(9,3514653),(10,8154023897059201384501),(15,66498742336049359281422377),(20,21878325319),(26,14499618272979467206722),(27,619032286222306828269533659270),(28,208915598639155),(34,9740205152083120300036),(36,4612235508165166907412),(39,75264524615074624495222936),(40,109962438246537),(41,1071983719337238694),(43,10330613552982870097937),(46,8707786544080424902813),(50,1409068),(51,7600927850414539522182),(53,1924905700249282630647034802247058569367169066872187518982),(56,864796144299327633),(60,4989982852131919602931171549454470),(62,175926222659593),(68,128451320029296518781566984),(71,101166412513425),(72,927846538478362758),(82,1387137825643929619),(89,119988322805688494993874950),(93,1703885825068828578298268649308164),(104,855784546460819582),(105,1252017190694215698),(106,1252030385236402194),(111,100066162573463),(112,117658348617879),(113,117659959279767),(119,153933305774087),(124,55617081717386495095152791),(129,3416421),(139,85837127659277656353087508),(141,124826276785104381853261853),(142,2531449),(147,66499000599488434414002316),(152,2576128492272046993798200480104454),(153,1139543211641413805),(154,4612235504314728464413),(159,106115691405438),(160,9408852908468806017184),(164,8191327264457341984921),(165,209460522156052),(169,96725650673923516201844767),(172,16711950551),(188,10330361344806667583505),(194,10330613552982870114321),(216,1008911880453062808),(219,837765198806908986),(222,163424406938748711427205283844),(224,1022633377627938737050414768154),(225,175926222889001),(230,2251510887994791519974630409420804),(231,1966121),(244,68010047216041584393093256),(245,10847144907794660253730),(250,100067236446375),(251,126456052433063),(259,1139548159443640477),(264,14794640053176776130566),(267,905324691983769753),(268,12545173129390964776980),(270,6287740115727599337909132443385860),(273,1720444884832100455),(274,136903627710648),(276,75566534542408513138040986),(279,128655344099495),(282,137455463710854),(285,3547421),(286,4685981958109330366512),(287,123314344747336099095494722),(291,999917878962077846),(293,1924905699427054138844654218362020541764606029068599607300),(299,101166412267655),(302,128654404575399),(306,1121523314097307816),(314,136905708019895),(315,135255433986087),(325,8892258482369363951750),(329,1085498367919104169),(337,8855234388183685071007),(338,72542633555360055442088102),(345,14499438109751106387972),(346,9076622342513851834518),(353,7822266263500544508056),(371,1396146124611698710),(375,855785096552431766),(379,25502392427),(407,5071112489035516588560464538108038),(408,136901815623861),(411,777511577077821967731574161436),(414,1387155418434150425),(415,855787295844155546),(418,1148553159742546110),(444,7121289991997915218074),(445,1148519072331473055),(452,9076640358562769789097),(471,227052842532886),(478,67),(480,207),(483,1613958),(484,199),(485,1728646),(493,13691846853),(494,14228750533),(495,105793553434647972016275476),(497,14362935495),(498,15436677319),(499,15436792007),(501,6896256978444235106676896467910662),(508,2498849),(519,14093884496543895805991),(520,277332120402588647808542720046),(521,42207978893596004802757520400305283222),(522,1679494),(524,8523395679932774949014),(525,1794182),(526,1925254),(528,128657491853447),(530,1531270607986597908),(531,1531270608053706772),(534,9261278953679904940192),(535,208915733127260),(542,69827176636510),(544,16712130759),(547,1080978823225868432),(548,7),(549,1004400035360940166),(550,1076457628526428294),(552,9408960997608910413984),(555,123149664657433),(558,12396716465226405969936),(559,12396716473473078755344),(562,8892344075504718553248),(568,8892402623398043582625),(569,79),(570,869295345141883030),(577,119861130461395),(595,8301940162809621061767),(598,1825580282690812405835944039596036),(624,614085967448973804700899147924),(630,1121499673456427177),(631,1720444884228038715),(632,124834135071054884078067732),(634,1071983719337214118),(635,119988322805688495799312390),(636,563016480385048635),(644,3791295481418417005295087090829540971006623764),(654,9408852907919050186912),(670,1860053722890649650),(672,1135030266232471708),(674,10293634499191645536262),(675,1148553161084821670),(679,1576329145188302878),(680,13503521126143666995246),(683,8302007728899599098009),(687,1008928926708973726),(688,1144037465621479582),(693,1445708813008764960),(695,14499438098204019703812),(696,1085497267669541040),(697,3383611),(707,255045572327589054522597621764),(716,100065961246871),(721,1121527164602728614),(742,139653010940059),(744,16040427691),(752,208915598811243),(754,6287740115727451741438544630120452),(755,208915598762029),(760,1144046262788374702),(765,3547451),(769,9408965512754416640190),(777,1720444884832051247),(778,1720444884832018479),(779,905323042246541465),(787,1080995317913796782),(788,170428262178838),(791,1947304454500553425822304321011718),(797,1720444885033402462),(798,1139532766214004890),(799,42374031015689467126541974465240481926),(801,1085484072389091504),(804,17614096474918247351157474233877225490),(806,1945622115810689074),(841,118781610915157872095215674),(850,8191345281055680061597),(852,8634089657919538003996),(855,37782916774040687840886804),(866,74356870952116175569674390),(877,140203706269886),(878,9408767324130752200838),(880,136902688120985),(881,16711606441),(882,8892344074403931488409),(883,66524413337620),(884,1736788),(885,14794586003383372529668),(886,14794766178158820032578),(887,14610172612439680614406),(888,15089733908562725355524),(889,15089787958356128956422),(890,119310501748820),(891,609128765797343324377130909840),(892,14351918195407746891782),(893,972894081235075208),(894,8523395679382683590806),(895,3547417),(896,193140408490553001469529890820),(897,12544222866021097381913),(899,3252489),(900,3350793),(901,1878068121400131634),(902,14462598659850004201478),(903,3514697),(904,936859236700323909),(905,3416379),(906,846776247090618516),(907,3547433),(908,1582191373794443236556237485244420),(909,3219733),(911,3252503),(915,3449113),(916,2302073),(917,851279296425296021),(918,1474612),(921,3350811),(922,3416349),(923,7600927858112328761478),(924,1139548160852983981),(925,7047484995257253568648),(926,3121433),(927,8191322758108935512214),(928,72845935074565467380719792),(929,3350817),(930,1139548158973976733),(931,10883930309550351187974),(932,959370087072440473),(933,3350823),(934,3449129),(935,3219805),(936,945879890841889149390168711221),(937,1523770),(938,628941247846624910751009652919),(939,8892344074404737130656),(940,3219739),(941,135255433863337),(942,4989982851225225242723798423306374),(943,2271823009066154195719340926566406),(944,3252551),(945,11252991316006586122306),(947,1878051627853185044),(948,1884262),(949,16711868617),(951,214),(952,127006882062505),(954,3449143),(956,3547447),(957,20771398479256600583629474769317969924),(958,95668115996806),(960,990909030103941254),(961,170427993727014),(967,3547457),(968,170427993726998),(969,990909029164671124),(970,510089633756239082487679156358),(971,1112493574183149722),(972,14610298737421724516418),(973,1085497266528592041),(974,8486367059600433004593),(979,510089633756252594936701231238),(980,3449173),(981,3514709),(983,14647012061241271173124),(984,1148520721598988442),(989,65289927305007552445276183),(993,2892057),(994,3514721),(995,2548021),(997,869298094323605652),(998,1139510223473713300),(999,2031736),(1001,30240126713876),(1002,1697253593662491852804),(1003,2271904730338006148787891343589382),(1005,933445177628067898627167993862),(1006,8707705472689861009553),(1007,1085497267669303441),(1008,517249969199395741771411336494911381028870),(1009,554626153516774707917492453380),(1012,1130524467246309524),(1013,123156577591392),(1016,1396148323769245737),(1017,1121523315238314023),(1018,1008892082800304153),(1020,3121273),(1021,4259869748675968034267924902659249044453457926),(1025,16711606453),(1026,16711606324),(1034,136904701649111),(1044,27201937872089213588135954),(1047,29319845686869884097691656),(1049,9187455948034465660956),(1053,1107994371125469286),(1055,16712130662),(1074,135255433724015),(1075,14094420484827164696698),(1077,16711876710),(1080,16711614566),(1083,292763116193030185),(1090,1139514621720625180),(1094,1387155418031472665),(1096,139104798605500),(1099,140202431144114),(1101,3579051196402905620505),(1106,27917819952),(1113,106115154485421),(1116,12544200348022356475909),(1128,19647000139807061178581012),(1130,972886381230612575),(1132,425883413369146834369548369936),(1133,8302003221451882676420),(1141,2398315447851960950793),(1144,8302025743848334500000),(1146,65289853292827638014066824),(1149,38387896287255459245973545),(1161,1148550411634475184),(1171,1139531664621740180),(1173,1531274456545263635),(1175,16711688375),(1176,139104127131760),(1178,1531277205727518740),(1181,292766414929133588),(1183,626459926679384547901702406278),(1185,118760745795718),(1188,616556406365119520101018894470),(1189,963875884917202993),(1194,1139511872942653613),(1195,122609909039255),(1196,1121523315909402808),(1198,64382716206258897103798408),(1200,101167217917973),(1202,136902687924377),(1204,2576145813759862172041821817110553),(1206,29318849468126955990859796),(1208,1966192),(1210,136904298913976),(1211,1720444884227678255),(1222,954858789118541908),(1224,7951650389209365051927854758100998),(1228,1720444883153936415),(1231,227057338966066),(1256,175929444278317),(1257,16108011641),(1258,210015244730447),(1259,1121531561642467497),(1260,8523220017553987543176),(1261,1720444884831445023),(1262,8301962670360853979270),(1263,4685981958108927680553),(1264,109963646017594),(1265,1121502422235496621),(1266,3416373),(1267,3088693),(1268,1531276106215890964),(1269,1085498367180873873),(1270,208915598770235),(1271,3449141),(1272,1139548160517480629),(1273,1139548160517742805),(1274,2150158270771006118228631549427716),(1275,103366241173525),(1276,3416405),(1277,77076068507949713904205980),(1278,169328482099220),(1279,92919873732657),(1280,17114579163),(1281,14647012050793696116740),(1282,1582191371073917402547305542893572),(1283,1441187618107891729),(1284,1441187617638129681),(1285,2629913),(1286,2629753),(1287,25300574240),(1288,1638472),(1289,3383607),(1290,292764215905927200),(1291,175926222905385),(1292,136905707921577),(1293,828759099802067089),(1294,7121298999747328475305),(1295,2547833),(1296,959366238378991769),(1297,8892344075504718184593),(1298,828761849185149081),(1299,1121531561441042585),(1300,136903493345433),(1301,3416445),(1302,3121473),(1303,176480005865564),(1304,4612235510913945837593),(1305,25569009696),(1306,175926222774297),(1307,169328750534676),(1308,3121461),(1309,37783433354950488090910740),(1310,169328347856937),(1311,17114800312),(1312,136905708019893),(1313,136905708019881),(1314,8301962680807086891142),(1315,169328347856941),(1316,186922681524244),(1317,1387137825644060713),(1318,544997681681211424),(1319,959370086871089309),(1320,193520556695584),(1321,1860102652768829490),(1322,136905708019865),(1323,1711436586065502237),(1324,2793781),(1325,37782068178780597851987990),(1326,2531609),(1327,72846599242925462586622112),(1328,1121518367436087494),(1329,3547445),(1330,175929444278313),(1331,153933775577095),(1332,1711437685778554909),(1333,3137847),(1334,11806425149668885504025),(1335,175928370536473),(1336,3449209),(1337,1139545959749345458),(1338,103366442541237),(1339,3383679),(1340,12986944728738130567197),(1341,871570239703709496831705153601),(1342,136903694934200),(1343,116010826244244),(1344,136903694680247),(1345,1139513522411446450),(1346,1139513522411462837),(1347,9076770979996407218326),(1348,2398315446753187594260),(1349,106114751733872),(1350,1121531561441140889),(1351,2892097),(1352,4612172457769041264672),(1353,16711999672),(1354,1139534415213011092),(1355,140204713017532),(1356,1139548158973935773),(1357,1139531665762721980),(1358,8302007727800892956829),(1359,16711999704),(1360,135802035544212),(1361,136901480063124),(1362,2150158270771006118235229424582662),(1363,2547993),(1364,136903627808952),(1365,122610177507483),(1366,4686022487209388245024),(1367,136903694655657),(1368,136903694655641),(1369,136903694672053),(1370,238050777505817),(1371,77078097640791172657332374),(1372,1139548159443689629),(1373,66526963572761),(1374,1085498366040219817),(1375,12986944728738533384224),(1376,869294245227577480),(1377,1860086709849972795),(1378,119310501748856),(1379,833265447134494760),(1380,119307280253000),(1381,140204444131497),(1382,1085498367919268009),(1383,136903694753945),(1384,136903493427353),(1385,9187347835804684288040),(1386,170428262178854),(1387,8892344072204908544136),(1388,1720444884831576111),(1389,12544222866020157857812),(1390,1376296),(1391,797230050293841964),(1392,1148555359906439351),(1393,7121222428107295891592),(1394,175928370536477),(1395,2629941),(1396,1387138925356941332),(1397,2150158270771006118239079124484100),(1398,127008023060646),(1399,1572928),(1400,7121258459103539544200),(1401,66524815949856),(1402,14020088513050138288157),(1403,9408839395470833500310),(1404,1245208),(1405,1139534413400612990),(1406,140204713017564),(1407,115461640136146265840803923),(1408,1878069770600488980),(1409,208915598639163),(1410,210015244501043),(1411,1148557009375518910),(1412,208915733127213),(1413,8523368657784919367830),(1414,9297933700459605139497),(1415,136903694557337),(1416,990910679707459732),(1417,1040432130579177608),(1418,139104999809221),(1419,1139543211641372845),(1420,17114800344),(1421,9298267029515334656124),(1422,1535756613347213332),(1423,9335025397028340605081),(1424,1490998),(1425,1010261835289819438783794733076),(1426,1121506820483121176),(1427,9408852908468738850976),(1428,9408767325230800699526),(1429,3137917),(1430,9408852905719020109974),(1431,1148555359034204350),(1432,1414200105942532138),(1433,1878047778421514265),(1434,9408767324131020636294),(1435,980472087565787576298069237766),(1436,1387141124380196884),(1437,9408852908468738793632),(1438,208915733127276),(1439,66498742336053757865033852),(1440,169328750534692),(1441,3791507817615253956627998588333557120564887568),(1442,8892258491165993844870),(1443,905329639786094745),(1444,170436516528135),(1445,4612149939770501816361),(1446,990912329042010308),(1447,21476155457),(1448,186923151433795),(1449,1139548159443738805),(1450,1139531116543770772),(1451,8855288435223476666396),(1452,1387155418031357977),(1453,594245072691046850945888796688),(1454,170427993702407),(1455,25569009712),(1456,66524010659860),(1457,1396172513025081385),(1458,1121523315238314150),(1459,74356870835014338048475289),(1460,7971749565248537874576325514248198),(1461,3514649),(1462,2080894),(1463,945870819507426018180575993876),(1464,16980598910),(1465,12544168821175362166809),(1466,386269332112014665571836854288),(1467,84628386370172851560062996),(1468,136905708282057),(1469,84628386370159656615223316),(1470,74356870862036485904154777),(1471,1531274456545697812),(1472,1148553161084854494),(1473,12544222866020493402132),(1474,10330613566177009647636),(1475,1121531560635859097),(1476,7969961829224420925593),(1477,175926222757913),(1478,12987016787981905764384),(1479,1445708812874547232),(1480,1396148323769114649),(1481,277332120402588647808542720049),(1482,74357461157846844609806505),(1483,122610177753243),(1484,7859159753297432559773),(1485,7859159753297432559769),(1486,1955517018993661739016),(1487,208915598884977),(1488,7600927850414807957638),(1489,1121531562246725816),(1490,1531274456545517588),(1491,126041880303552395066245140),(1492,1387138925356982292),(1493,1711436583582261277),(1494,169328482099236),(1495,1531291499445788692),(1496,136904298799288),(1497,12544348973407935283220),(1498,1585320401322631191),(1499,7969952807730373927046),(1500,116011094679700),(1501,8120705056),(1502,631411686836526067901787275398),(1503,9335025395928627650708),(1504,16711876823),(1505,1955580069388444925960),(1506,154485746171936),(1507,102816485318804),(1508,3136185210800812793864),(1509,954846687443263509),(1510,1711436584387567645),(1511,544986138151395357),(1512,136904701575352),(1513,563000536660877337),(1514,3394583760614417907732),(1515,9334921800491069710505),(1516,16711614647),(1517,1121499673456353428),(1518,74356907868128918665347224),(1519,1139526718027432107),(1520,140203907670214),(1521,1396146124410462255),(1522,66497856833785376866992273),(1523,210015244755038),(1524,8892235968219517862033),(1525,563017031751573589),(1526,9076770979996205047831),(1527,563016480049242132),(1528,238048629858345),(1529,572025880273756245),(1530,9076798002144061571095),(1531,66526023950356),(1532,68727665008732),(1533,69827377963100),(1534,140203907670182),(1535,66524010659876),(1536,17114734823),(1537,68727597793372),(1538,68727597662253),(1539,1531291499445788740),(1540,1878069770264944708),(1541,1697925785170124868),(1542,572025880273657885),(1543,140204444491977),(1544,84627943648315082530856985),(1545,9187564039927376715936),(1546,8892199939423304261792),(1547,169328482099245),(1548,4612122914324446879769),(1549,3791270979592536053018604915250385118984011782),(1550,84633994675830989344940040),(1551,126457260343417),(1552,4612235516959112183844),(1553,77078097811945552831226054),(1554,7600927858112060326022),(1555,130857387614409),(1556,995414278663643334),(1557,9076793500193768792262),(1558,8117540288163510583496),(1559,7748509404401696088760055184998458),(1560,1121499123700572329),(1561,77078208492409444191510680),(1562,1387137825643855877),(1563,29319587364910404303265800),(1564,1396172513025105961),(1565,175928370536479),(1566,7859258841836089974932),(1567,139104999768261),(1568,544965795038699540),(1569,972894631594885268),(1570,56825859922511189674983568),(1571,136903694680243),(1572,1148557009912217778),(1573,1126035161202991282),(1574,1121531562246709432),(1575,382836208453230614),(1576,16711868629),(1577,1441205211434975257),(1578,136905708183753),(1579,136904701550793),(1580,139102919499964),(1581,169328482099241),(1582,3578961113415845879828),(1583,29319587364910404303454237),(1584,136905707937961),(1585,136905707823257),(1586,767547912445632570012693823492),(1587,9335038908376978964628),(1588,6936804533563976556697),(1589,2576170576490284032236265043787782),(1590,9334881263146218266772),(1591,572025879401078816),(1592,136903694672025),(1593,292751569643028488),(1594,4686035998008270135321),(1595,2576145827663652890332513010057222),(1596,1121531561441304760),(1597,136904701305001),(1598,419240837358325359305714266051415610802180),(1599,69288544883575885248661720469967413254),(1600,7708078285741688073339318464585778),(1601,6789090952341407989793),(1602,140204444418232),(1603,136903627571353),(1604,314474552489265624405592317985),(1605,1950094376470749225),(1606,119697676230361337695944770),(1607,1860056473280585831),(1608,8117540287062857719961),(1609,56628540252201),(1610,37783433282878050377572393),(1611,118780098020886115820675078),(1612,75263565330344543872532632),(1613,9187446939738518765720),(1614,12987070831177568526368),(1615,106390084249006641368277017),(1616,631423777275457968792397070488),(1617,1121517267924459668),(1618,1148555360108077215),(1619,1148555359906701527),(1620,77077839413397937578238086),(1621,7600927848764735201414),(1622,119988322805680797674160132),(1623,983043179517860691706351165446),(1624,9408852906269715611846),(1625,7969822189595405746312),(1626,544988886930464797),(1627,1711537191580508205),(1628,4612231007312170688537),(1629,968391031162069145),(1630,959366238379024541),(1631,619044377214654560521313239220),(1632,77077655090088882575163550),(1633,9335065929424987324616),(1634,1148553160010981566),(1635,10330505473189352775685),(1636,1112489723677573271),(1637,28682973272333631131866567129660690736785626628102),(1638,15973802119),(1639,7969948317326429987014),(1640,103915996815404),(1641,828761848849604756),(1642,9408965512754818957487),(1643,9408965512754818982063),(1644,1085497266058690705),(1645,990910679573217414),(1646,15906537669),(1647,139104999669853),(1648,1139515171880214682),(1649,9187293795359009251476),(1650,16711614590),(1651,74357461130824696754151574),(1652,9408668240540568248489),(1653,1107986675685277831),(1654,1008928926708973759),(1655,9076626847213796245663),(1656,12986944727637813633041),(1657,1121527164602605737),(1658,12148170810),(1659,9076798002144061472947),(1660,563003285439946777),(1661,16712130686),(1662,1139548159443689653),(1663,1139548160450330797),(1664,1121532109049372820),(1665,534854781291855219797339046024),(1666,980477830443131667243044421638),(1667,99516339626068),(1668,139104126631980),(1669,1121506819946389657),(1670,17114816570),(1671,15503646889),(1672,16711876807),(1673,12148170806),(1674,16711876734),(1675,8744815141316914987162),(1676,136904298537113),(1677,2029313002487754702856),(1678,115463853326536569940009001),(1679,9408852908468738457753),(1680,119988322805682997972582406),(1681,208915598680141),(1682,193134968324319695793813585926),(1683,136902688030774),(1684,631422265417103578069189525638),(1685,103366643851412),(1686,8117526766917590098068),(1687,74357424408490929508909206),(1688,1531339877957410836),(1689,1531274456545304595),(1690,12544200348022960726041),(1691,29319144589002841736323097),(1692,1878069770264682516),(1693,139104999809212),(1694,136904701288617),(1695,292764215906009129),(1696,136903761911961),(1697,16108011688),(1698,1108016364579774630),(1699,1139527816331092125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296096,get4 s2296096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35265a880a70add 0x352e331830d16cd 0x1b2212dc25b0be1 0x284c53b879117da) (w 0x353606587908be3 0x269a6a7c8070d8d 0x24526a8c8bb0b86 0x2b9c4fe4d538b8a)) (q (w 0x21ec67c89b89aab 0x2c226abc9a5120a 0x2a426acc3a3145a 0x12ec1f14d5b8a1a) (w 0x31e41f14d5d89a2 0x131c68a4d5f9552 0x358e18982d49ac3 0x2cf26b2c1510005))) (q (q (w 0x321a6b3c3a3145a 0xbf416a4c87863e 0x35ae13c8aa49ad3 0x32820fbc59103ed) (w 0x144c5fd4ca18cce 0x35be0f082e89adb 0xb5a6b8c1890de5 0x19bc5be4d7386ae)) (q (w 0x35d605f800296fb 0x2d626bbcc970e19 0xaec5cc44f789ee 0x2ce05982cc9733) (w 0x33261788cc905dd 0x1ac26bcc31105a9 0x6e450245ed8bda 0x35f614083aa9af7)))) (q (q (q (w 0xc2c5404d7f8312 0x289e32f8a269b03 0xa6c1c2bd05e9 0x29741644d858a72) (w 0x26cc57689848593 0x1cc408f4a5d9382 0x26f425d89b49b0f 0x50c3604d899396)) (q (w 0x10dc58a842d018a 0x25f2216ca951986 0x12043524d8b8b8a 0x10b424b46a58a42) (w 0xb245bd442d8a56 0x2dee1858c788593 0x125a6afcd5f0b41 0xd746a34c3f987e))) (q (q (w 0x36360588b849a8f 0x8d26c7c1c90ef5 0xf241324d918842 0x9943b44d938ed2) (w 0x365e3508b6c9b2b 0x1cda4eec3c113b9 0xf0401b47378782 0xcbe1e0832e806f)) (q (w 0x2d12522c3c11489 0xf045ef4b458782 0x1bde1e086f697bf 0x30ba3aec3c10eb9) (w 0xf045944c2f8782 0x2cd61e08b349653 0x24236ec3c10db9 0xf0461240918782))))) (q (q (q (q (w 0x1e561e08794984b 0x2e823d3c3c10f4d 0xf0449f4ba18782 0xa2e1e0828a927f) (w 0x25225dec3c11779 0xf0465549498782 0x18fe1e0863e9957 0x1e2209c3c10825)) (q (w 0xf0469440798782 0x19e1e080669a53 0x153a1e0c4b51a29 0xdc454c4d158f7a) (w 0x15ac1d24d998d2a 0x10c5e1456b830e 0x36762aa84a49b37 0x367e2e285ad1301))) (q (q (w 0x367c45a85ab1181 0x368e2958c3e9b43 0xbae36d82eb0b39 0x357e3b481f11abd) (w 0xf1a6d2caa90edd 0x1ce446b4da7805e 0x2dc454c4da9930e 0xb401782ee9533)) (q (w 0x36b64ee85789b57 0x12aa654cca915c1 0x36726d7c02d0062 0x118c31c4d9d8976) (w 0xaf432d46398bfe 0x31424d4db18d42 0x1af439585789b67 0x1554258852b152a)))) (q (q (q (w 0xaf455b472b8d2a 0x36d630e8ca6956f 0x2c0a6dbc61d15c1 0x12e42be4db98a02) (w 0x14a426288f08afb 0x36ee1c687528a53 0xbe26decd85001d 0x260a6dfc38d057a)) (q (w 0x12726e0c5bb0b82 0x32a21f9c49907e6 0x188c2d24ca98d2a 0x181c218857a8c47) (w 0x1b526e1c37113ba 0x15640704dc58d2a 0xdc14c87dc81c3 0xa662e78b92806f))) (q (q (w 0x36025c9cd410b41 0xc8433d4dc789aa 0x92e0bb824a9b93 0x2f8433a84a305d5) (w 0x126a175c61d147e 0x372e23e8daf078e 0x1b5a648c5391921 0x36bc1e34dcd8d2a)) (q (w 0x374613883a29b9f 0x1a7e34f855b0da9 0x374e0d381950ef9 0x1e60f880790429) (w 0xbba301c69d0c05 0x104a6eac30903e2 0x128c5f04dd78792 0x92a251c61d0daa)))))) (q (q (q (q (q (w 0x66c37b424b8132 0x26646908d049bb3 0x201c1628a17074a 0x15cc38989ef0f0a) (w 0x1a3415583350efe 0x4d432580488eff 0x2342024c0b50d02 0x2c1452548d184e6)) (q (w 0x1e143c38a7713ca 0x1a6c11a4a4b8386 0x3ee07d8dd89a0b 0x29946eccae71681) (w 0x1f3c18686769bb7 0x19b45c94ddd8cda 0xae45124b9383e2 0x2fcc0074a2585fe))) (q (q (w 0x37860bb85689bbf 0x15943ea83d30915 0xe94582808302ee 0xabc3258a110746) (w 0x285c3968a3d055a 0x1e3c3f28a7715ba 0x1f9c4fc87ef14c6 0x1d4a3eacddd0ce6)) (q (w 0x378e3968a3d8dce 0x1f5446485cb1311 0x18ac68447d59bba 0x262605f86e89193) (w 0x3a1edc43907b5 0x12dc3b74de597f6 0x1f563ea86e91bcf 0x25ea6f4c1d31681)))) (q (q (q (w 0x2b9444c4deb8b96 0x2ce05982c49bdb 0x1f546f7c4c10edd 0x26845f989b48fab) (w 0x37ce69080b29be3 0x5fe0b9817f0ddd 0x1f5657787d50009 0x2a626fac0970175)) (q (w 0x343c3ea4a9986e2 0x2b9400147d5944a 0xeaa512c7ef0f1e 0x1f545124df784e6) (w 0x3de07b82d88fab 0x1f566ee87d50ce5 0x12512ca250ce5 0x16723eacaef0faa))) (q (q (w 0x32d43744ddd84ce 0x237a6fcc0030e5a 0x170c56e4dfb8386 0x2ae634d8ab89bfb) (w 0x2f626ffc1811775 0x133c4d04bd9861a 0x2f643e74e019366 0x27e410c4e039bfa)) (q (w 0x1464024421993ca 0x18443858d4e8093 0xbfc54245858b0a 0xe8c1b58b0c85ff) (w 0x2c362b283a4950b 0x1df26a7c35505b9 0x42402383cb0d8a 0xbcc17a80fb04c6))))) (q (q (q (q (w 0x36c337830919d6 0x98e34686c881f7 0x10f2362c5b50f9d 0x270449b8e058d1a) (w 0x38263628a109c0f 0xaf425785491c0e 0x19bc1f280fb0cb2 0x381e24284d901b6)) (q (w 0x378c257838b0ac1 0xbcc3e783cb0836 0x1f3a1c5c66f19d6 0x27c1c582bd1bc6) (w 0x36c1f283091c0e 0x1f546fc848509b2 0x4c21c5ce03090a 0x4c636386150c22))) (q (q (w 0xa1c5c38b0f9d 0xf2c25744d98a1e 0x37bc1c546158a92 0x283650683a28717) (w 0x422641c09f1905 0x1e026f1c0470336 0x16d447b47818796 0xe9412583a29bf3)) (q (w 0x1fbc2b9878f066a 0x64155868d0fca 0x26bc2da897c8497 0x382e2da87689c0f) (w 0x240a706c7d51422 0x1bd47064df99bf2 0x3ea1c5c7cf0716 0x261a07dc2b9017a)))) (q (q (q (w 0x1d4a37acbe70b6a 0x1b2434686f505fe 0x1f142da8a7a8deb 0x24da37ac6f51016) (w 0x1a0434689c305fe 0x22740c0850f155a 0x16d44bd42ff8dea 0x3ec30a82ff1346)) (q (w 0x12dc2608ceb07ca 0x380c18487d50cde 0x1f3c1c5876f0572 0xbfe3e287ec81f7) (w 0x380c18480f701f5 0x14577838b0572 0x3ee261876e81ef 0x3de5b68bd901ed))) (q (q (w 0x8221c5cdd90749 0x2e2230ac2730396 0x2afa37ac6590792 0x152413147d58a96) (w 0x2afe33987ce94f7 0x34125eccd470dd1 0x1e3c5724d05857a 0xdc43f486be9bb3)) (q (w 0x23437b47e98a72 0x19bc06d810f021a 0x375e06d8dd6821b 0xe92701c0f70cde) (w 0x2920bfca1702fe 0x2960bf8df3055e 0x1e3c4248967132a 0x2004534417f94c6))))))) (q (q (q (q (q (q (w 0x28dc1258b409be7 0x223c40988950497 0x1fbc53188871116 0x1fbc531824a9c1b) (w 0x1fbc6ec8e0c8497 0x38360e982cc9bb3 0x37ca6efcddf0dd1 0x1f3a0bfc9c302fe)) (q (w 0x298c0524df39bfa 0x29a440080a58f1e 0x120e27e848294d3 0x19ea209c0db0825) (w 0x37cc331830d01ee 0x383e3d78c8c89fb 0x1fa649880bf0fd1 0x19ca708c5b11421))) (q (q (w 0x21044af89330496 0xe62125c9b3131e 0x1cc03a8dab1b06 0x250a709c02d005e) (w 0x37643394943809a 0x380e1848e029bb3 0x241a125cd050495 0x104c709824b1bf2)) (q (w 0x13f418480f707ca 0x341670184fc8497 0x92c6fcce131285 0x92e07b84fd0612) (w 0x1dba5dfc0bf177d 0xac0874e038cde 0x92e701824a9c2b 0x375e33683091bad)))) (q (q (q (w 0x92e27e8d0f0495 0x2bba6eecddd0ef9 0x250c703424b8496 0x13f418480f71c26) (w 0x92c6ef4e039a0a 0x43c01683c69bbf 0x194405f849b0612 0x384e01583c69c0f)) (q (w 0x377c05f849b1c0e 0x13f407b8e030ca2 0x26d46b688989bbf 0x34161258d051bbe) (w 0x159453b88650c75 0x19cc5fd87e5141e 0x375c0f8866d136a 0x92c27e80f71a0a))) (q (q (w 0x2a040028aef0f9e 0x92e07b84fd0612 0x38244e085c11301 0x13f41848df88c77) (w 0x185a432c63b01ee 0x19bc1f384011b4e 0x13f4125863b10ca 0x100627e8b1301ee)) (q (w 0x1341f284130edd 0x3dc27e83090802 0x185e2d487688827 0x104e209866f1366) (w 0x7c43ae8cef1bb9 0xac02384130cda 0xae427e83090802 0x3dc1258ab30496))))) (q (q (q (q (w 0x27c69840f796da 0x10060eb82cc8497 0x2ee00c81b90175 0x2312209c36d05b5) (w 0x261227ec5b90b6a 0x16dc45e463b983e 0x13f431d84c1158a 0x24dc2a48e0489fb)) (q (w 0x194c32c82bb095e 0x2fcc3e689c28b6f 0x268c26083e50b6e 0x41427e89c1135e) (w 0x13f607b832501fa 0x16de5098a771a39 0x23a231dc10505b5 0xe8c13988dd17e6))) (q (q (w 0xdac33987ef0f1e 0xb8a31dc63b06de 0x18ec19248658566 0x1434517463b81ee) (w 0x272c473868d0386 0xd541b7836b0ea6 0x18ec4d382db126f 0x18ee07b8325020a)) (q (w 0x1a3425785490879 0x19643298cf50792 0x219a517c0fd141f 0x24cc171868d03b6) (w 0x284c53b8a2f1236 0x194c15386730fca 0x18ec3e780f70576 0x13f627e80f7064a)))) (q (q (q (w 0x4145f987cd118d 0x231445d80f7064a 0x3f445e8a0f09fa 0x3dc19284fd118a) (w 0x9946d040fd95de 0x3dc07e84d71a82 0x13f615d8a7281fb 0x26da07ec0fd0009)) (q (w 0x172c48a463b84ca 0x219e34d87528f9b 0x19cc3f78c8b0e59 0x32523e6c0f70f9a) (w 0x1f3a507c6810a1a 0x1f365778def0f9a 0xb72517c36f05b9 0x1fbc3c78bf3150a))) (q (q (w 0x37ac05e8a2f0ce6 0x2f45178df094e7 0xb72539ca730982 0x2f453989a7126e) (w 0x35ca07ec0fd0f9a 0x3f457747cd8576 0x2fc440040fd95ba 0xdac35688df126f)) (q (w 0x26d4340850d05ba 0x3ec07e4a739342 0x1a6c35e40fd800a 0x26cc2e5897c9503) (w 0x2a1626784b7099a 0x2c8207ecadd01fa 0x9c1744ac581ee 0x301c3634b13804a)))))) (q (q (q (q (q (w 0x1f3c07e8a2497e3 0x307e519842e980f 0x227264ac1771ae1 0x135c44985b904ca) (w 0x2d44fe489d9a82 0x26ba682c8ff19df 0xc644be8a930b72 0x2b943c389e51a0a)) (q (w 0x16e413289a29527 0x227448d8a9312f6 0x301c6a084d70986 0x231244ec0fd01ee) (w 0x22f2549c1811776 0x22744418a930986 0x172c4a240fd81fa 0x13044a3489d929e))) (q (q (w 0xc643e6489d913a 0x253e15d8a828f9b 0x22bc44e84c3128d 0x1fac4dd40fd81fa) (w 0x16e44bf47eb81fa 0x350445f863b09ae 0x3f607b80fd0fd6 0x3f425b88bd150a)) (q (w 0x18ee3298cf681fb 0xb923f5c0810ad9 0x2276153865917ea 0x2d4457cd550749) (w 0x2a164d389071507 0x2f52125c24b05b5 0xc646a74a9388f6 0xc6433d4bf5817a)))) (q (q (q (w 0x1aea67bc8ed180f 0x1a6c1ae85bf1a12 0x2f43e64a4b9496 0x34761f182649a0b) (w 0x292c682cd050e59 0xdc44654a4b9be6 0x2a7c4814d4f86de 0x2f418c82dc9aab)) (q (w 0x322c6a78d551adb 0x1e3c3bc81c316c6 0xac434686c9101a 0x2b1407e8a4b0ea6) (w 0x3dc6c94a4b9be6 0xf926b8c5b31be6 0x36a44c14d73953e 0xaa443b86a70b8a))) (q (q (w 0x238c39c89be9b27 0x9961f082649b4f 0x21dc6c985ad1b4e 0x364e34d835d0552) (w 0x364c4d8873911bd 0x3dc1ae869b1ae2 0x35c615488771be6 0xcd4199809d0019)) (q (w 0x15cc4cf8b130c52 0x1e140e281d11426 0x29946ed88fb0c16 0x23ee34682a910ee) (w 0x29c0e285d70c91 0x2eb419a8333142e 0x27943898785146e 0xaa443b87731426))))) (q (q (q (q (w 0x74c1c541c58d1a 0x15443ec8c950717 0x20a43bf45d58baa 0x175432683c308f6) (w 0x2c4c31487f116c6 0x203436388fb038a 0x35c43a9868d1916 0x110c56280e50552)) (q (w 0x716525854d0a96 0x17560e28d051be5 0x1dfe05e831905ad 0x355405e831918d9) (w 0x2276330889d16c6 0x70c6a78d6d0e59 0xac444e8a130f0a 0xdbc623877e913b))) (q (q (w 0x1d4c44e88ff0632 0x292c2a481c50baa 0x1ba46f98ac501fa 0x17566038908838b) (w 0x1d4c3bfcbf50e59 0x19842ea850d1696 0x2b5453586c8913b 0x197c2ea4a4b8d1a)) (q (w 0x283c00745d59386 0x171413288f6941f 0x198407b8c071206 0x99607e8a0f113a) (w 0x23fc05e831914e5 0x2b146f98a0f04ca 0xc646694265838a 0x322c47e80bd113b)))) (q (q (q (w 0x20343c781c311ba 0x77c316855091bb 0x159401a8a150fa2 0x2cf421785cf0a22) (w 0x256c6498c8b1002 0x14462a589a91316 0x1444316cc0711f9 0x2f9c36389a10cc2)) (q (w 0x9944d4868111ba 0x2b146f980fd038a 0x9966038886838b 0x317a0e2c1c50005) (w 0x1ce4490827f160a 0x1d4c466869b06b6 0x29449d88d1101a 0x24444118181016a))) (q (q (w 0x2ac44764511922e 0x29f2288c5110fa3 0x29a43e848dd8632 0x208c07e8511124a) (w 0x144607b89171222 0x1cd43988121026d 0xabc0e887870dd6 0x317c54483ab055a)) (q (w 0xd6c39c892104fe 0x23443a988cd0d36 0x208c0c080b51276 0x4aa090c50f1222) (w 0x48467b416582ca 0x29a467b41218cc2 0x246c3308121124a 0x2464288854b0a9a)))))))) (q (q (q (q (q (q (q (w 0x3dc4118911122e 0x4860e28df301fa 0x268a1d5c31917a1 0x2f0447f4511953e) (w 0x1cd60c08a831562 0x1f143e8cb8d11ed 0x284c61c851091a3 0x19843168ae50f0a)) (q (w 0x71409087351342 0x2c5a090cdf301fa 0x29c49541c586e2 0x18b623d80d28a23) (w 0x1e0a090c12115b9 0x76c3c147358fe6 0x31dc63586c68fe7 0x4860908aee9233))) (q (q (w 0x1d463b988070ea1 0x10f2495cb1f0005 0x1fbc3c78bfb161a 0x262e339893b8d02) (w 0x307a4d1c7ef0ce5 0x2f9a4d4c1810a26 0x284c53b82e50f76 0x42c1fa8050941f)) (q (w 0x13cc2b0806f02c2 0x12ac2548ca30936 0x1e444fe80cb013e 0x1e143c38a1313ca) (w 0x198423e8181074a 0x4846f98b211256 0x35ba028c0f701fa 0xfd650985b717da)))) (q (q (q (w 0x3f446e80510e59 0xf2c5df40519be6 0x16de39c89208953 0x11fc25485fd0841) (w 0x14e435f8437177e 0x10de648869b06ba 0xaa421b887700c9 0xaa443b88de886f)) (q (w 0xd040b283468953 0x1a6c32c847f17be 0x2da438e416586b6 0x15a42a680d312be) (w 0x27c0b284990a02 0x27943c889fd012e 0x1e1c01387c91426 0x2b9450a8c8b0f0a))) (q (q (w 0x39425480030302 0x1fa20b2c4370552 0x203436388df11f6 0x1a3415488771916) (w 0x2a7c4d743478ea6 0x60450a81e1086f 0x2b140b283471132 0x1446f9812101fa)) (q (w 0x1cb406087cc82cb 0x284c3c28dfa868f 0x2a32254c2b116c6 0x1f3625488ff107e) (w 0x30418c836d05b9 0x1d4c48d87cd11fe 0x48407b8165068e 0x14656e80511be6))))) (q (q (q (q (w 0x3f433080bf1b95 0xe920b2c1211be6 0x3c1a3c3a31912 0x25cc340899e8f9b) (w 0x27f40e88df48fd3 0x1fa40e8c2a9058a 0x2c4c3c8878303ba 0x1e143c38a1313ca)) (q (w 0x39448d82a90f9a 0x4bc028848501ee 0x22220b2c1650242 0x244448b892514d2) (w 0xd1c45147cd9046 0x2a7c0bf434795ca 0x77461c87e903a2 0x279458987910f06))) (q (q (w 0xd1c3c287871426 0x48424280fd01ca 0x5943e682a91be6 0x2a320b2c0f700a2) (w 0xc645db417f8cc2 0xd1e41288ed03a3 0x37cc0b2817f0e59 0xeac47147cd8242)) (q (w 0x23fa1d5c4a91196 0x1dfc3a983ab113a 0xd1c3e680bf0386 0x37cc0b280f70242) (w 0x20fc33d43ab81fa 0x1d4c1588b630953 0x284c47f831917ea 0xd1c3e683ab0f0a)))) (q (q (q (w 0x4846f980fd01ee 0x74444343ab82ca 0x198423e8daf15ca 0x17544d4826483a3) (w 0x19840e8878507ea 0x74607b834708fa 0xe45b18bd1135d 0x226447f85130632)) (q (w 0x1e1c5098a2b136a 0xd1c0e88ded0f0a 0x3f407b81650756 0x5960288df30242) (w 0x17c40e8c7f70d59 0x328c280817f1152 0x22ac07e847d0cc2 0x2fc463868101ee))) (q (q (w 0x1446f98121117a 0x26a444140fd82ca 0x59402888c701fa 0x359a028c00515de) (w 0xb1207ec27f0bd2 0x305a090c7af038e 0x59633987ef14c6 0x71c13c826d1409)) (q (w 0x27f45d683a3016e 0x1b2a0bfc7650f0a 0x2842132c4450886 0x1f3c26083478b82) (w 0xfd60c08a848757 0x8fa1d5c3ab0edd 0x18c5da89910d12 0x15bc39080d300d2)))))) (q (q (q (q (q (w 0x2fc2031c6f10dd6 0x84405c82550036 0x34c38e87210e36 0x842034c265012e) (w 0x18b4363872104aa 0x994034848d0c8a 0x2e618a8c6880d3 0x11161b780bd0e29)) (q (w 0xb5c04f84d90919 0x136618a82a70c96 0x2ba22eac0b71869 0x1fbc53180b703b2) (w 0x21c2b6462d8ce6 0x844375c1890752 0x34c031872103c6 0x1e3c5a88511176a))) (q (q (w 0x1f143f389f90fde 0x1e0c3c88b130fda 0x1f9453b82651426 0x19fc2f846f18ce6) (w 0x140444886bd0caa 0xeac072862d0de2 0x1dbc56286730fca 0x34c0f185448757)) (q (w 0x29c549462d80c6 0x7946788a5c8e2b 0x266c5da80630c5a 0x18e0ed885112de) (w 0x9e4136854501a5 0x18a2a2c3a31876 0x1e3410c87c5016e 0x1e443c185450f0e)))) (q (q (q (w 0x21444cd8a1314ee 0x5fa031c2a90e2a 0x1c5403187851876 0x21444b7899b0552) (w 0x175452c849280c7 0x37821ebc0b707ae 0x294c2f845458a9a 0xeac3e745d58552)) (q (w 0x30ec053817e8757 0x5fe3b2878513fa 0x1b2404e84eb1051 0x29dc3c883351332) (w 0x1a341548a130ae6 0xb8c03482e4813b 0xeae1d5872c80d3 0xaa45b080b70de1))) (q (q (w 0x18b403188e68c5b 0x2dd41ae892880c7 0x1a34344825518d6 0x2c4c3c182650d96) (w 0x15945098a77087a 0x2eec3f281770312 0x140c285850f0ce6 0x1d4c04e817e8c5b)) (q (w 0x214447388a106ba 0x143c316899b12de 0xfd4450406380c6 0x18c1b8835b1bb2) (w 0x18e1d58ac501ca 0xac421e856500d1 0x221c1ae88ef0d1a 0x6045098a7713f2))))) (q (q (q (q (w 0x1f943f381770312 0x241c40f86731776 0x2b1407283ab00c6 0xa9c05c84d880c7) (w 0x1bac57280688173 0x27e43f7878f0a8a 0x2c4c3f687c50fce 0x19cc3f28a771426)) (q (w 0xeae222800282ff 0x27e405c817f0a1e 0x3943e786730fce 0xdbc51240b98582) (w 0x2220bfc0510172 0x16422a800104f2 0x1c8401a856f0422 0x87c11080d30e3a))) (q (q (w 0x2cc44cc81190436 0x29dc08d8629066a 0x1e143c58a130ae6 0x60434682b115ca) (w 0x2144450875311ce 0xdb40bf899b12de 0x39405c836f06ae 0x2bbc562806300a2)) (q (w 0x168c3b440018dd2 0x1443308dc880b3 0x144587800080c7 0x1f3a000c00101f6) (w 0xa044c00f17e6 0x404440b9817a 0x2ecc00d848a8003 0x1a4386864b0566)))) (q (q (q (w 0x2c4c1d186eb049e 0x994400878f1426 0x1a043fb8a770d8e 0x15143fe87a916a2) (w 0x143421787ff0f8a 0x1a61e4863a8037 0x1dbc00080fb00c5 0x18e4d4801a8003)) (q (w 0x2ca000c0010dd1 0x2ce38686ef195e 0x2ee5d680970175 0x298c3c1879115ca) (w 0x1fbc509895f0f1e 0x21043398b610fca 0x4663e780fb8552 0x424284b701ca))) (q (q (w 0x64502411b958a 0x223c0c4824d0372 0xe941d18bad012e 0x2d241328c3b15ca) (w 0x1e3c53187830f22 0x1f943f78a1314ee 0x5fe154867316c2 0x39408c8b1f0f9e)) (q (w 0x2b14000848501ee 0x133c58741198236 0x402881190237 0xc5451741198e5a) (w 0x379c00043f5817e 0x3047098112888b 0x194c6e744d9862a 0x30423e849b1442))))))) (q (q (q (q (q (q (w 0xc6ff89b28b47 0x14422285a307ea 0x14408d81190002 0x3ec70041198002) (w 0x12dc24280e51236 0x1e421fac4b711fe 0x298c42a87830176 0x1fbc49d8a130fd2)) (q (w 0xaa43398b610fca 0x5fa05dc48501ca 0x320205dc0bb025e 0x1a0415487650fee) (w 0x51c09e832e82ff 0x32c24c895d0336 0x1d4c02686530c9e 0x27450785f10f22))) (q (q (w 0x228405f817f1426 0x272c42986811352 0x39459082a90176 0x3dc08c83f500a2) (w 0x276396800108fa 0x26cc24280e501f5 0x3dc04e88ff1236 0x46c028409d8002)) (q (w 0x288204ec001013a 0x51c2a184f300d2 0x126426c843505ba 0x30425b847d0936) (w 0x262c3e74069862a 0x2a8454640bb936a 0x30418a80690176 0x40288119013a)))) (q (q (q (w 0x11fc633400195de 0x2761ad86bc80d3 0x1205dc0b50c5d 0x54c05d40018002) (w 0x298c2fd83a5058e 0x203414082710f1e 0x2ee34684ef047a 0x374404181730165)) (q (w 0x1e0a059c3a3074a 0x284c53b853d081e 0x1de43c140f78552 0x1dec2c381b90c9a) (w 0x6405385070a2a 0x2eb44fe8b3d085e 0x161407b87650fee 0x31ba07bc6810552))) (q (q (w 0x45b640fb8bea 0x20c1268d7a8003 0x4661d183a50f06 0x1c340c4827915e5) (w 0x46208dc1c70ade 0x46600c8791012e 0x203a0bfc0bd19a5 0x8f6012883d1b1a)) (q (w 0xefc4ad8b7310d1 0x457c432f8786 0x103e157871487eb 0x1afa21ac9e5174d) (w 0x153463b44458c0a 0xa960f882a489b3 0x114e28584530ad9 0x6f22c2c3d50925))))) (q (q (q (q (w 0x8f45c2854d003a 0x1b245b98b59065e 0x29dc4f289f90e4e 0x192c15482ad055e) (w 0x1e143c387890c8e 0x61c05883a518ba 0x49a0dec3f50002 0x6f400241278a4e)) (q (w 0x109c273851a837b 0x11e423d811e847b 0x6f60de86e88b47 0x34e4163850715d5) (w 0xec079462d93ca 0x18ee28c8c1e8077 0x1dec3d780a118b9 0x1bc62f38d6a8d7f))) (q (q (w 0x1b220dec1bd15dd 0x1e8a26cc6c709b2 0xfb422e80450e12 0x15b40798081084a) (w 0xc0416b47098926 0x6f439647158572 0x3cc00b87088e37 0x2a3c1d2470995b6)) (q (w 0x21443948a668e3b 0x1dee5388abe8e53 0x184a3bfca6f07e9 0x1e7c01a86f90d12) (w 0x1e2222ec45d0f42 0x1d7a309c77f0ef6 0x136422e477b95b2 0x219c35e445d87da)))) (q (q (q (w 0xfbc2da80288eff 0xae417e82d68053 0x1e8615985e48f17 0xba2209c41311a5) (w 0x3a60ef820901d2 0x230a174c5b71199 0x1e842dbc8a70e72 0xaec4fb47a385d2)) (q (w 0x10941df845c8f9b 0x9940798493175e 0x24643d1442594ce 0x109222ec2650e1a) (w 0x15b43ea82bb13ee 0x173c244858e8fd3 0x1a242c186c70c9a 0x7741708a030f32))) (q (q (w 0x28c05782650412 0xba418b85b703bb 0x27c38a82d70826 0x115404080f301e2) (w 0x15142b687e908b6 0x1d343e28a670faa 0x29dc4fc81030e4e 0x1e1c3c4878d0f1e)) (q (w 0x1a6c0c383a90f0a 0x9fc17442e18576 0x191c1d744899156 0x15140678aad0f7e) (w 0x346a2c1c1870a9a 0x163e0128023004e 0x29dc4fc87270849 0x1f543c287870f12)))))) (q (q (q (q (q (w 0x1e8402244258ada 0x1bbc38683cf0e0e 0x1b1c2a5824f08ba 0x29ba00bc017155a) (w 0x5a22ec187084a 0x3cc2498baf077e 0x29dc37f89f904ca 0x1efc3e487c11426)) (q (w 0x13b40c3848908ba 0x1f3415d869b0662 0x27e45d7401785c2 0x151455687c108bb) (w 0x9fc42645458a9a 0x206c6188739102e 0x1f0c079464d8d36 0x21c03f882e8e0f))) (q (q (w 0x1f342a2864d002e 0x136200bc18705c2 0x2ab42a5845316a2 0x103403540878d1a) (w 0x95438687a30016 0x1a3417482b115aa 0x2c8410e8adc8017 0x1c5400586570826)) (q (w 0x2bc051808717b6 0x299c212809f0156 0x27e439387c50d8e 0x1e34509857314ee) (w 0x110c3c287870f12 0x1a34556854d0a96 0x20242d687fa8017 0x1e8c3b987750e26)))) (q (q (q (w 0x1ae158854d0886 0x21e469873912d5 0x1c34398811f00d5 0x152c221826f0422) (w 0xea42448b8b0a9a 0x1ae2db8087030e 0x5c3a9800b14dd 0x2e3c1d4400b830e)) (q (w 0x104a10ec28108b6 0x2c840ee80870cae 0x1f14078856d08aa 0x29dc08187270e9a) (w 0x1e1c3c4878d0f1e 0xfc13e83a90f0a 0x27c38a8bdb15ba 0x1860c3821d00c2))) (q (q (w 0x1c9c3e287eb01e5 0x1baa043c7890f1a 0x184043807d0e0e 0x1a34556854b0016) (w 0x2e0c380170ea6 0x2c04f8501124d 0x5e1fa871b0c26 0x2d0a030c5010efd)) (q (w 0x266436389770c16 0x29dc4fc872704ca 0x29bc3c287870f12 0x1dac238407d8d1a) (w 0x1b1c30488e511be 0x3c449886c081e3 0x3cc1008ad481e3 0x3c440686ff0ef2))))) (q (q (q (q (w 0xea413583311642 0x3c656e868d030e 0x4c41088d870ff5 0x99436386c904aa) (w 0x284c2b98a7715aa 0x33c0668a6f0f0a 0x2c84158896d0b1e 0x1a3403e8331077a)) (q (w 0x143c0c3801700c2 0x184c00585030a16 0x70200bc3f50e36 0x280c39982b7023e) (w 0x1c54561823f0f32 0x27c05780a3090e 0x15cc281850b0a1e 0x15c13e8bc480c3))) (q (q (w 0x193c50c4057830e 0x27c02b8add19be 0x2c2808017124e 0x2e30983f50e36) (w 0x3a43868b510f41 0x29dc4fc874d04ca 0x1e143c387891426 0x163c05782730752)) (q (w 0x259a00bc583030e 0x7744af895316ca 0x33c40ed81e108aa 0xfc0c282090ada) (w 0x29dc3c7858f002e 0x1c9c3c381030f0a 0x1f143ea87890e9a 0x61c13983a90f1a)))) (q (q (q (w 0x1e843238990802f 0x109201fc2650bca 0x1e343e281870a8a 0x3a60f8876880fb) (w 0x9cc1d48cdf00f9 0x2b7402b81870d36 0xaec695809f09da 0x254c18b82248207)) (q (w 0x11640c2c8b112be 0x15b400b8a030422 0x47c030872f0e62 0x266413280af0146) (w 0x1f543c4872714ce 0x95419a878d0f8a 0x6fc3468a770d8e 0x2cc41108a1315aa))) (q (q (w 0x1e142b98b210562 0x8fa00bc187074a 0x21c02b8041030a 0x3cc39887330422) (w 0x88400b80cd023e 0x2b54598833504aa 0x284c59082b10c52 0x1b1c4cc82650ae6)) (q (w 0x299c346878514ee 0x1f143ea87890e4e 0xcc40c383a50f1a 0x1f200bc1030ea6) (w 0x143c030cae5010e 0x2c0c380170156 0x2e30983f50e36 0x5e0c38bbb1141))))))))) (q (q (q (q (q (q (q (q (w 0x143c055818700c1 0xfd41b7801700c3 0x19e200bc71b0016 0x220c60e80431066) (w 0x2864180866106de 0x19841d287890e4e 0x8fc05780868147 0x1cc43998a030422)) (q (w 0x6fc110811f0e5e 0x334598833504aa 0x2224158862915aa 0x226436387d50146) (w 0x15cc53b87c51332 0xe943c2878d1426 0xd5c3a9868d030e 0x204c4478895110a))) (q (q (w 0x28e030808786de 0x1c6c1fa800b002e 0x14245d7400b800a 0x40e3408a30802f) (w 0x217a044c00b0111 0x21fc1b5842f126e 0x29d400d8862830b 0x18c431401b9352)) (q (w 0x216c0c2801b0602 0x6f443f850d1352 0x224396801b8002 0x442e800b037a) (w 0xee057803a830b 0xfe13e826f007d 0x1e3c37f8c530076 0x1efc3e48a1314ee)))) (q (q (q (w 0x258460d41c1830e 0xae467988790c22 0x30ec4318609049e 0x21b436386eb0746) (w 0x1e3c3d487c500c6 0x1ff43ff822514ee 0x1ab443a87f71002 0x203c0c2886f062e)) (q (w 0x6f439680010206 0x1b0c1cf84850112 0x3492044c50d0d02 0x2240074185804a) (w 0x1b0c1cf84850016 0x4e411c83a68017 0xd5442f885b0302 0xb6416a809f06a6))) (q (q (w 0x200411d878f0576 0x1042044c50d085e 0x136409882530bae 0x124c32583cf1662) (w 0x1ff43d485731766 0x152c3ff87c519e2 0x1fdc53b86810d8e 0x1d4c5f3850d085e)) (q (w 0x218c551809f0112 0x89453b886d00c6 0x21a421788750fee 0x12140de8001101e) (w 0x143400586c3073e 0x21f2031c6811462 0x1b0c000808997f6 0x18e031850d073e))))) (q (q (q (q (w 0x15c102807d18a5 0x18e08180628263 0x121418b801b10b9 0x1a9c1cf86c30002) (w 0xe7c000808900c6 0x1cb4081850d0d86 0x1b0c1cf8485037a 0x18e3e28a508037)) (q (w 0x2261aa80611145 0xaec4a782d510fe 0x6c1cf86c30002 0xe7c36183f48207) (w 0x7c0a181b083bb 0x29bc02b807d0a02 0x12141988aa3013e 0x6c1cf86c30002))) (q (q (w 0x152466f85688363 0x3c1e4876f095e 0x25b42c781c10196 0x196404f8b21077a) (w 0xb5416e86530cae 0x6c43a981870036 0x2b520e0c10303ba 0x284c49281f183fe)) (q (w 0x21e0438a6f0f0a 0x77403081b10382 0x40c3a9801b0016 0x6c63308a188207) (w 0x3a0e0c85d10ea 0x1b0c00081c10146 0x28e00d8103073e 0x194c0e0ca1915b9)))) (q (q (q (w 0x28e08180a305aa 0xfc081c01d0925 0x1c945098a7713f2 0x1f40798c530e46) (w 0xfe02b81870262 0x2c8202bc01b001d 0x1c9203ec0a30602 0xfc07983bf0ece)) (q (w 0xfe0c3858f0262 0x1f401f869b19bd 0x2c15d82db013e 0x3c203ec05703ba) (w 0x3c662981c304fe 0x1c9c56a81fd01e5 0x3c43c287891426 0x2c8401f8501003e))) (q (q (w 0x1b0c0008485013e 0xc5c00d800b073e 0x1d4c02b81870602 0x7e0ee80a300fa) (w 0x3345b5803b00d5 0x2b545258d1b0eee 0x8140fd827d04fe 0x2c842c78c530386)) (q (w 0x2c00f82db0cae 0xc0402b807d0ea6 0x7740c380a3062e 0x1e1450981f0803f) (w 0x1f43a98b21003e 0x7e05183010016 0x21a01fc3570111 0x7c01f875300c2)))))) (q (q (q (q (q (w 0x28c180801b0016 0x28c18b8add03ba 0x2e0ee8abb0f9e 0x1c6a00dc0cd0959) (w 0x2c361839f090a 0x60c386400b800a 0xfe3368b94803f 0x52202bc5070d59)) (q (w 0x1dc43b44061897a 0x13422086fa80d7 0x14bc35c407d93ae 0x22658a83dc810f) (w 0x295a051c2ab0175 0x282c53640bb945a 0x5ec31d40f19822 0x28ac2f0862c8263))) (q (q (w 0x2cf464787f683bb 0x7ee39e80ec83e3 0x2c459983d303b9 0x4620eecbd30a2a) (w 0x13dc446415582aa 0x7fe2f48b3c83fb 0x183c0ab82810c5d 0x1b1c5f383a3074a)) (q (w 0x1fdc4008a770f1e 0x6fc0f541578d02 0x1042100c33303d7 0xcd43638be709d6) (w 0x284c2b98a770fe2 0x2cda102c2b10d02 0x56468e420982ea 0x2ac0fd8a568443)))) (q (q (q (w 0x1d0460941fb82f6 0xe8c1d2826b02de 0x304a11cc46909a2 0xe9411c816f0a42) (w 0x1344688804e8473 0x8fe2f88764809f 0x41c1ee8c291825 0x13445d883fd0806)) (q (w 0x1d7a083cd1108d2 0x2f044da42d58306 0xb6633885631b12 0x2ae2170c5b91385) (w 0xcc642d82e98a66 0x1b1c13e815b0fad 0x1e0c0ef8d3f0d92 0x77e62d87651426))) (q (q (w 0x9f629983710d81 0xd5c15d82e90585 0xd4e2e28a108587 0xd5e3a982e91125) (w 0xd4c2688a9f1a85 0x41c02743a78016 0xd4c2688485074e 0x359a083cadd0016)) (q (w 0x359c4e143a784f6 0xea64e1879d0bd2 0x17a42de83a711ad 0xea21d3c00f1862) (w 0xe7c2d383a712b2 0x3a1d3cc31062e 0x13bc4038a2b173e 0xe8a1d4c7530d1a))))) (q (q (q (q (w 0x29dc3c786c70c66 0x2e7c1eec7f71002 0x2f421fac7530d1a 0xea41fa89c31b12) (w 0xc5c338800b0ac6 0x41c00583a7020e 0x29dc36343a792e2 0x17a43408b3d0fee)) (q (w 0x360448f43a98c1a 0x13540ab81350552 0x158c43c88491206 0x29dc4ea81070016) (w 0x1a042f48b3d0fee 0x2184024815687eb 0x2f4426a84bb1082 0x1fdc53b89d507ea))) (q (q (w 0x1a040058563167a 0x2ca024c3a90bd2 0x1242059c78f14c6 0x5cc55283d50a2e) (w 0xe8c1d2828104e2 0x1a2c16389ef0f12 0x88c32386450d12 0x2d405987ad101a)) (q (w 0x126024800e8167 0xaa459e813502ad 0x218443186810bd2 0xc2c43f880f10de) (w 0x2c2b180490642 0x8246be4049820e 0x223209ac7af18fa 0xf7459e41578552)))) (q (q (q (w 0x7a0b9c5e90d02 0x13446c0401f82ea 0x88e3048b1a8413 0x20343bc87351369) (w 0x10640658c4e8503 0x1b2a1d4c549136a 0x134411183a90502 0x31ec49285bd130e)) (q (w 0x24242d389c30cbe 0x41c005804902e6 0x371c43d4049874e 0x10ba0b9c1070016) (w 0x1d943fb89fd090e 0x3dc4d886610baa 0x1a044b58997109a 0x3de005887b09aa))) (q (q (w 0x160407b81731241 0x13541908bd1137e 0x3de083800b10f6 0x2c10485ab1305) (w 0x12ec2ea4173820e 0x27f44d887650cc2 0x2c2c081731242 0x1d420b9c0b10d02)) (q (w 0x31ec49089fd13ca 0x2c40b989bf0cbe 0x271c482868101ee 0x12608383a70092) (w 0x41c68c815910e9 0x56447f40f78016 0x2c0838a1902e7 0x2b5c10586428413))))))) (q (q (q (q (q (q (w 0x2842105c46907fa 0x2c18b8bb10b56 0x82433088ff020e 0x88e41f8a188413) (w 0x8240058173020e 0x2c240eb814a8413 0xa062d5897c8297 0xa04268820b1761)) (q (w 0x41c005848507ce 0x8fc4fe420b8b22 0x2c0ac820a847f 0x19f425d89ae8417) (w 0xb52140c30b18f6 0xe94363824f019e 0x210448d83a30f22 0x2ccc3c38773100e))) (q (q (w 0x263c058814b07a2 0x2a7c48f414b8d02 0x1e2411c42d589a2 0x27f409889ef1132) (w 0x7e40a5897d05aa 0x3dc14080b10c56 0x82c0ac800b020e 0xb64024800b0412)) (q (w 0x193c04440498016 0x13442348b7907fa 0x4c62688a9e8113 0x28c3a980b30661) (w 0x21ec407886910de 0x2cc1ab414b8ac6 0x25e441a89530146 0x158c0a589651306)))) (q (q (q (w 0x257c05988988147 0xba442089b1131e 0x13bc4d840b38016 0x1d4c19e876514ee) (w 0x2c08380a30166 0x12410485ab02b2 0x16f44d840a38016 0x10da059c00b02b2)) (q (w 0x52e005897d09a2 0x2c05180b302b2 0x16ac044897c8147 0x564242859107ce) (w 0x12600580490146 0xb8c4d7883f04ed 0x2ccc3b9891b0552 0xfa41e883e301ee))) (q (q (w 0x1b8c0ac80490296 0x12600581070412 0x1f3a044c66f16cd 0x191400b40a38092) (w 0x2ce344868b002f 0xbc207bc66d0ed1 0xab409a41078cda 0x23c142877c826b)) (q (w 0x93c3ed408f841e 0x27f40aa8bac8297 0x1e3c5318791074a 0x5563f287ef1426) (w 0x8260bd80ab01d9 0x123a105c2b305c9 0x2d643258135003a 0x1fbc531878f16c2))))) (q (q (q (q (w 0x2c433987e713f2 0x83e0bd8bba826b 0x37601680dd0ef9 0xb1a11cc5c7102d) (w 0xace0538281855e 0x1da216ac5330005 0x9ec5064331807e 0xe9e2dd87ce86af)) (q (w 0x357468843a98092 0xf761af87ca87ab 0x180a1f3c6650c45 0x19a455b43f58cca) (w 0x104e3348dbe8823 0x1a7a20cc65d1b99 0x14ac00244258cce 0x2f605e872c886f))) (q (q (w 0x36c2220c4bd0aad 0x194c3ad44538cd2 0x116634a86bc88ab 0x1f2093c35d024d) (w 0xc0c03c407d89ae 0x116e266894280f3 0x370a059c6810165 0x1a543a244718a66)) (q (w 0x1e63368078890f 0x352210ec1890439 0x9b43784489816e 0x46e0ea811a8923) (w 0xac4346820115a9 0x12b62d287688403 0x360226cc51b16a1 0x19b467344ed9726)))) (q (q (q (w 0x1a3456144f785fa 0x1d2c3ec45039252 0x9542eb82010aa2 0x29dc56a8b310d8e) (w 0x8061588a130ae6 0x1ba2284cc0d001d 0x2a8462640a38146 0x9cc6ac451b8182)) (q (w 0x2be428d80a28a8b 0x2be4361839f00a2 0x20645db405183f2 0x146c680867a8a37) (w 0x28c02880c1099e 0x2be2028c7cf15f2 0x14602887cf0632 0x11f4651809f047d))) (q (q (w 0x14040e8423f8d02 0x1a0423e823f0be2 0x135400041d18cc2 0xbdc0ef8790847f) (w 0x1d94400880d1426 0x1a0462d80fd1916 0x2a5407a8a8683bf 0x30fa07ac6611552)) (q (w 0x22f228dc6510c9e 0x28a42d688ab03a2 0x1cb4361839f047e 0x15360288af90146) (w 0x247c424899503bd 0x153454f8a291182 0x1cb4361839f047e 0x77e0288af90146)))))) (q (q (q (q (q (w 0x1b0c1cf8d190001 0x31c20efcaf903be 0x1536361839f047e 0x153456e8c931641) (w 0x1460288af90e5a 0x2a7c4e180f5135d 0x1b0c1cf800107aa 0x3d61cf86c3047e)) (q (w 0x15364e88ae71759 0x28c0ef805101e9 0x146c33c405195f2 0xc84007852b1762) (w 0xe7c000823f00a2 0x77c57c80a30d86 0x180413e40518f9e 0x3d602486e88147))) (q (q (w 0x30b20efc9a91359 0x29843aa841709e6 0x2a7a13ec4b508fa 0x30c001451b898e) (w 0x155e25a8ab28aa3 0x61c63a87bb18e5 0x3d42ab897c8b03 0x8145e387528aaf)) (q (w 0x1e142f985e30186 0x26a45378c6f1126 0x235c28d897f030e 0x155c48a80fd0a8a) (w 0x17144c088f712a6 0x3f607a80510b5a 0x16ac45a8aaf11ed 0x338c46f4205898e)))) (q (q (q (w 0x115c44c80fb0186 0x23dc07dc05103be 0x77e10285ab116a 0x2aba102c51b1181) (w 0x146c4814457898e 0x23fa102c20508ae 0x77c10288bd01f6 0x3d462880fd01ea)) (q (w 0x3f62968cda81f7 0x230207dc0fb001d 0x77e2d5851b0dc6 0x77e0ef8d811169) (w 0x81663f878714dd 0x115e3408841135a 0x264c405818700c5 0x1afa031c68113aa))) (q (q (w 0x28ac59e8c8d05ee 0x29bc63a87870a96 0x1a044af8841135a 0x26ba17bc1c903b2) (w 0x15164be851b0b56 0x18c4af82f708ad 0x3ec07a80510a8a 0xbde28d8d9e80c7)) (q (w 0x36bc02185810009 0x14425a866108fa 0x8144bf445785ee 0x115c4bc8953106a) (w 0x1a0402881d305ee 0x81425a81de840b 0x77e07a80fb00c6 0x27945158e0f1901))))) (q (q (q (q (w 0x29bc2c08787007a 0x22c445a88bf05ef 0x77c6c088b7102e 0x1a0407d8051040a) (w 0x12d4330847d1b5e 0x24720efc0f500c6 0x244441183d505ee 0x77c64d8915122e)) (q (w 0x1440e8868101ca 0x198423e8daf01f6 0x3c07a8063096a 0x5ec05488ae80c7) (w 0x74605487d281f7 0x22d20efc68103e1 0x26020f8c5b10b66 0x7c60f888c10b92))) (q (q (w 0x326a102cd731935 0x1e7c22f42f78792 0x18c3e744578df2 0x117e2588a9c80c7) (w 0x10bc21584e50531 0x166427f4299967a 0xf9464d442b895e 0x139607282c2885f)) (q (w 0x25ea28dc5c515b9 0x2e2c00145458092 0x1b0c0de88fc8aaf 0x160e0e58b9c8b03) (w 0x14ac24b82d31535 0xb4e23e8a951986 0x1dba216c47d0859 0xc04217458f82b2)))) (q (q (q (w 0x3d425a8aa9153e 0x3d63b7805101ca 0x9f2217c5c50a89 0x2aa454f832307ca) (w 0x3d4217827d896a 0x394361839f0b1e 0x22ea191c76f00a2 0x19845d182d30092)) (q (w 0x10b445d42d38976 0x39425d82d30092 0x22a413e81bc85a7 0xe7c19182d301ea) (w 0x18c02880e50d86 0xea44b841bd8ede 0x564024858084fb 0xc8e02489a085a7))) (q (q (w 0x10b60de831712ea 0x14407284db155d 0x6f421681b1037a 0x6c416983228363) (w 0x193c6d141b1873e 0x18c26386750ca2 0x3ec44c42d38362 0x10be48d88ff085b)) (q (w 0x151624286e317b2 0x26b40c389691235 0x7e44d8842f025e 0x18a40f2801a8b03) (w 0x331c2758a150402 0xcd448d89990d92 0x29dc4af87271692 0x1e143c48a130ae6)))))))) (q (q (q (q (q (q (q (w 0x4bc002818714de 0x25f447f82ab085e 0x1b8c2c0862b0d1a 0x14416985450ea6) (w 0x6c40de81f900c6 0xba4062401b81ea 0x2aa418582f680c7 0x3940de81b10036)) (q (w 0x13a00dc7cf00a2 0x229a027cbb1062e 0x268207ac88306d6 0x126024801b0ed6) (w 0x271a0d8c47f19b5 0xf2c66d41bd8b7e 0x22f42d689ae8403 0x1dac00d832318ae))) (q (q (w 0x10dc35e42d38036 0x14407282f6862f 0x1dbc25f80491b02 0x6e3e7801b05a6) (w 0xb940f381e50e31 0x1fe4584404985c6 0x4005887280a3 0x123a169c6c3073e)) (q (w 0x142400d42f797ee 0x10be2e1801a8647 0x276c14183f90315 0xe8c1d2824f0106) (w 0xea434080510d8e 0x1e3c217800f0036 0x19cc3f287ef14ee 0xc8c00d82d30ac6)))) (q (q (q (w 0xc8e2e0801a8317 0x134c234851f0e81 0x5bc1918a110dca 0x1e3c1d183a504d6) (w 0xb4c339827d0fde 0x62e57c818b0036 0x9f645380a31105 0x28c46542d39186)) (q (w 0x62c3744323910e 0xfe62c58b3c8317 0xb32090c1211405 0x4840eac0b703aa) (w 0xc8e1918904885f 0x252114c6a30451 0x83c00d40958096 0x2c24284e4891f))) (q (q (w 0xb4c0588e0c89cb 0xea4118848f0646 0x19cc3f78a630016 0x2d62169c4e50036) (w 0x241447288c30396 0x1426174800289d7 0x206c46981fd0ddd 0xe9413981751196)) (q (w 0x282450b82650746 0x298c3c787e514ee 0x139400d86730fde 0x75c5ac41fd85a6) (w 0x13ac0fe88a904fa 0xea427282d3091e 0x19cc3f78a630016 0xb5459f41fd8036))))) (q (q (q (q (w 0x3945c583a502de 0x2c24281fd0d4e 0x6c33987ef0f1e 0x2cc1f586c883fb) (w 0x2c247850884e7 0x1e2c314892084fb 0x93c139809f01ce 0x227c346836f0d8e)) (q (w 0x284c4b5884d1272 0x29dc13287e713f2 0xb4e04186730fca 0x1dea16ac0a30005) (w 0xb54467881b0d1a 0x292413942d584ca 0x87c59843eb84ca 0xdbc3c5421f856e))) (q (q (w 0x87c445890d056f 0x2bc04f8c970416 0x101c20584d88417 0x1d3c1f580e70416) (w 0x27e42b98a13003e 0x9b413286a70fce 0x5d42b182d305aa 0x29dc0fc83a50106)) (q (w 0xe8c1d4800b0fca 0x1e3c13e81fd091e 0x82e00d86730fde 0x204c411809f056d) (w 0x123c1058b1301de 0x1fbc37f87e51426 0x3be0fe801b0ce6 0x28c5ac81d7119d)))) (q (q (q (w 0x28e49c888b11de 0x93c139821f1aed 0x207c47983230106 0x9941d183a50d8e) (w 0x28c346833d146a 0xea413e80ef091e 0x29dc2b9800b0ac6 0x1fbc531878f0fca)) (q (w 0x6c33987e713f2 0x2672051c00f0017 0x1d8a077c9d50d02 0x2c243af8283105a) (w 0x145412785cf0b86 0x2fec59e86c70a0e 0x1f9c51583a90d02 0x1f9453b800b01de))) (q (q (w 0xe940ba83a30106 0x6c33987ef0f1e 0x1a1402b400b8146 0x28e28a85ec80af) (w 0x2d4434184290dd9 0x27e435686b11812 0x1f82077ca2b00ae 0x191452d41fd8146)) (q (w 0x2b2c45e41fb83f6 0x17dc358420b9366 0x9762ee825c849f 0x2a92127c515049d) (w 0xa132c95f1082 0x120c229427386aa 0xa0e25f86fa84fb 0x25215bc4fb1555)))))) (q (q (q (q (q (w 0x1f8450340958516 0xb4e2f080a3154a 0x2c5b642d580ae 0x19545968d2e8647) (w 0x288a1d4c5550c9e 0x27721f5c9dd0a62 0x101e36d857b0c42 0x2fe2205c4bb1941)) (q (w 0x19fc00184070a02 0x18741d480dd08de 0xea62aa86db0c42 0x1564366828b0c7d) (w 0x6bc22687de8517 0x1b6c203857b06f6 0xc26f8dac86f7 0x177c145837b08d2))) (q (q (w 0x28ac35686ab0a02 0x19cc06587e703f6 0x39417e82f319d2 0x19fc3278485073e) (w 0x195c00580d10ce2 0x7ee6c588bc81a3 0xb52132c98f04c9 0x12145c7890ffa)) (q (w 0x33e44dd42d599f2 0x33e448e437b920e 0x15c4fa440791da 0x1e243fe82d288df) (w 0x9f613e87b085a7 0x15c428899b05a5 0x263c16944838ffa 0xb4e3fe80571082)))) (q (q (q (w 0x1ca2247c0b116c1 0x19ca26cc845030e 0x264c0c38a5105fe 0xdbc57d42ff9336) (w 0x1774130862689bf 0x1aec2ec8d9084c3 0x1af41a284e59a76 0x14ec57e43458dae)) (q (w 0xaa424744eb8bfe 0x6bc04684048a0f 0x14bc3028afc8a13 0xd6c2e8827c8a5f) (w 0x9f620c82bd068a 0x124229dc2ab17a9 0x1f82248c24f00ae 0x122a2c0a300ae))) (q (q (w 0x1e3c1d28187165e 0x1dbc3e786730fde 0x163e30d8cc08b03 0x2774511852107d6) (w 0x327c067854e87d7 0x3bc3e282e50f72 0x1e143c3878d1426 0x28c41d286470d0a)) (q (w 0x11922ccc1870a1a 0x186c6c884658a62 0x9b45ad45a58daa 0x15c13d824f0bce) (w 0x9142ee8cc08b63 0x37442f088d900ba 0x16942d889710146 0x199c2aa86d50d4a))))) (q (q (q (q (w 0x60c0ba816f0576 0x1e3c1d1826b074a 0x1f9c51580570fde 0x238202ec3910ede) (w 0x211c2488b350fba 0x28ac02e82ff12c6 0x1f945098b130fce 0x9ac1d2818702ea)) (q (w 0x19cc3f7878f0746 0x1f74474405d8f9e 0x1b541f589c704f6 0x26f459a86670aaa) (w 0xe4402e8857136a 0x9ac1d28187071e 0x19cc3f7878f0746 0x225c660405d8f9e))) (q (q (w 0x1b5415d861b0ae2 0x227a1f5c6670aaa 0x1fd402b83eb03fa 0x228c44c888f112a) (w 0xe8c0ba826b00ba 0x1e3c5158b13074a 0x1f943f787e71426 0x1763e783910ce6)) (q (w 0x2c820fecabb1239 0x2c2cc405d80ba 0x7f60fe892287d7 0x364202ec05d0b01) (w 0x1a9459a85d908ce 0x155441c86d50af6 0x2dd41328b430cce 0xb9417180e7049a)))) (q (q (q (w 0x140428a86470d06 0x1aac0b781750306 0xe941d180570d62 0x1e3c37f89f91456) (w 0x1f943f787e71426 0x177c15d87cf0ce6 0x2f8c55242659642 0x5d428a86470d06)) (q (w 0x15c35886ab00f6 0x28ac59a83a50746 0x258c4238a130f1e 0xfac3f287ef0fce) (w 0x13643e782ff0ce6 0x1ee2ef826503fa 0x3644218843b0af5 0x155436a86a50bb2))) (q (q (w 0x26f20fec66713ba 0x272c4da81fd1576 0xaec03d88571146 0x1d4c2c0805d071e) (w 0x8dc324405d9a1a 0x9340df85d300f7 0xe8c02b86ab019a 0xb9417183350666)) (q (w 0x15cc3c78a2b1722 0x1f943f787e71426 0xac434387cf0ce6 0x123202ec05d1642) (w 0xcd408f85a309ce 0x7c37987591646 0x334073824d0306 0xb8c5c883a50746))))))) (q (q (q (w 0x15cc3c789f905ca 0x1f943f787e71426 0x3a00fc2b10ce6 0x102403d405d80ba) (w 0x1aac0668251037e 0xccc00f83a300ae 0xb941718b91066a 0x2b0c3c78a2b1626)) (q (w 0x1fbc3f38a130ae6 0x1a1c15886730fca 0x1aa203dcb21003f 0x169434e86cf13d6) (w 0x1b744ee8a230a42 0x20620fec3930cd2 0x7f411bcceb05fa 0x8da0fec2b90cd2))) (q (q (w 0x35a456e42378572 0x1743e785c30572 0x1ee03d875280bb 0x1ea128ca330d55) (w 0x3c3e7800306aa 0x8dc1d48b2e84cb 0x38417942e58cd2 0x22f406882fd0db2)) (q (w 0xae433480e505ca 0x1b4c4f588bc81a3 0x3440fe86dd0aaa 0x12068c669046e) (w 0x1f3c06880e19576 0x1a3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139653010686105),(1,1277980),(2,1835104),(3,88521223381088),(5,69824693149721),(6,2150098839976533167854894152990724),(7,2064508),(8,3570132465858263811203232050970677),(9,3514653),(10,8154023897059201384501),(11,462804624541409830061243905413651257065492),(13,8523808833),(15,3691708069447567644828602737066009),(20,99143945030515191230005256),(26,14499618272979467206722),(27,619042866131027395395489865862),(28,208915598639155),(29,10330559509787811454981),(31,8523251547150365376681),(34,9740205152083120300036),(36,6287802016356599320188744659763204),(39,9187564039926101483672),(40,69827377963053),(41,1071983719337238694),(43,208915598630997),(44,1121527162387873894),(46,5172638445671313396842088020279321),(48,8302034750497363517593),(49,9335065914029609517205),(50,1409068),(51,869292046204256390),(52,1139531116745236628),(53,108863933456486),(56,864796144299327633),(60,69822587350208937536323718),(61,460568705351184928605829562393),(62,9187433422341425930393),(67,1139548160517742797),(68,7932928714643804045465),(71,6789181034780524003462),(72,105015240040582),(74,4888575758291153446160486982844550),(78,1139548159443689645),(81,1711436585461522509),(82,1072079650509884784176798081030),(89,6896333739189557541592742880313364),(92,99516071190556),(93,1445724208050642973),(94,86321931657268),(104,2843682612967345523661367846084402285126058009),(105,1252017190694215698),(106,1252030385236402194),(110,968374536876777616),(111,100066162573463),(112,123153423015961),(113,117659959279767),(116,100616656707686),(119,15386390569649993064526),(120,34155290679404314486874137),(122,6973684503756694421532),(123,16577388646),(124,55617081717386495095152791),(125,292764215905853465),(126,8302007727800892760198),(129,12544200348019940556805),(131,8523251547150365376678),(134,65289927187904619238072468),(139,85837127659277656353087508),(140,435612938825829275540284432597376827564038),(141,1349327127030779783071730587415475434436050950),(142,2531449),(144,983017480915911197966488092676),(147,9335038892430503157900),(152,136904701649097),(153,1139543211641413805),(154,164715442659372633159172920717137552809990),(159,106115691405438),(160,9408852908468806017184),(164,8191327264457341984921),(165,7646782895129685708947912885936134),(169,96725650673923516201844767),(170,113944136488027611631886342),(171,1387155418165714969),(172,16711950551),(178,66524144902189),(185,136904298627124),(188,10330361344806667583505),(191,828761848849604761),(194,23576045938027306615455760),(197,116556755902488),(216,990912329042010246),(219,837765198806908986),(222,138554572242985),(224,136905707921448),(225,175926222889001),(226,1139543211641249949),(230,2251510887994791519974630409420804),(231,1966121),(232,247727118509875222),(234,1387155418031431685),(238,69288544861289337764097563979617083398),(239,572025879736975463),(244,68010047216041584393093256),(245,10847144907794861588519),(248,126457260343409),(250,100067236446375),(251,100067236438119),(253,14362935464),(255,208915733127281),(256,120960776315014),(258,75263602232841539948036248),(259,1139548159443640477),(260,10330559522981749661718),(261,1148535564871335976),(263,66524815794201),(264,14794640053176776130566),(267,905324691983769753),(268,1878051627853062164),(270,508960090381361169),(271,1414200105942491171),(272,9187519003929760678056),(273,136901345747046),(274,136903627710648),(276,8670816494189718904986),(279,128655344099495),(282,137455463710854),(283,1107986125794893864),(284,92367097831431),(285,3547421),(286,57828314142947229433182057222967091220),(287,1144051209113960601),(291,999917878962077846),(293,102766480040018832974905429),(295,1711436583582408749),(296,563017030878896160),(299,101166412267655),(301,1144046262788374705),(302,131403183644839),(304,131957436235947),(305,210015244501051),(306,5111781295508166902283382231891993),(313,103916399665180),(314,136905708019895),(315,135255433986087),(318,42374274434319201673149227963040358583),(320,169328347611155),(321,9187446939188964409480),(325,571695147906733516524789480485724849643526),(329,1085498367919104169),(332,7707630123940677681275092622393393),(337,8855234388183685071007),(338,594281041407443764039315194025),(345,169330495365139),(346,9076622342513851834518),(347,14966554779),(353,9335065927773974864024),(356,1967574486820059665611604044750868),(361,69788810523882429896913543218705186841),(362,1008875041712414745),(364,138555177050236),(368,1135033558256656425),(371,1396146124611698710),(372,139103321940125),(373,77078208586999332232421559),(375,855785096552431766),(379,12544330952411214946324),(395,1139548158973935712),(401,139643681513497),(407,1531340431739609141),(408,7010591510958326489190),(411,777511577077821967731574161436),(414,1387155418434150425),(415,855787295844155546),(418,77078356178969066445701298),(419,1638521),(425,1638441),(427,66528037314605),(444,7121289991997915218074),(445,74961665768168691168092185),(452,9076640358562769789097),(453,292766414929207328),(467,2031729),(469,1139510222869700636),(471,227052842532886),(478,67),(480,136903627808894),(483,1613958),(484,199),(485,1728646),(490,16711950535),(491,414377898519445509),(493,13423386765),(494,869294245496037524),(495,105793553434647972016275476),(497,14362935495),(498,15436677319),(499,1148547113099509926),(501,37782510914156315005083673),(505,8117526774615044055188),(506,140203505017022),(508,208915733127205),(512,169328347815956),(515,67706561323978722168455193),(517,77078208492409444191617176),(519,50583239565331),(520,1148520721666203798),(521,1148520721598955670),(522,1679494),(524,1148557009912447166),(525,1794182),(526,1925254),(528,128657491853447),(530,140203706245335),(531,1531270608053706772),(533,41543364890752995782598201984075350168),(534,7895909060827377213465),(535,983017481616946023962465419270),(538,15384998935372285378580),(539,139103053717600),(542,69827176636510),(544,1013428126947205273),(546,9335178522163913654445),(547,1080978823225868432),(548,7),(549,1004400035360940166),(550,1076457628526428294),(552,9408960997608910413984),(553,140201826934967),(554,127005875396777),(555,2271867584580155762065474714730502),(556,140204712886460),(557,959377232891158662),(558,1878068670753316884),(559,8302003224201265586333),(562,8892344075503711551645),(567,517249969057406495145456789707487119982596),(568,42041703731857149965237087932681265286),(569,79),(570,869295345141883030),(577,571715585030644291231707300642738917326873),(579,1148557007496159389),(580,973123632967559884220785664006),(583,544982287713189913),(593,77078245480487479651541207),(595,8301940162809621061767),(596,136903694680166),(598,1108016363505762406),(623,1139534412930850942),(624,614085967448973804700899147924),(626,76473782570679064679907506),(629,1148557009375305885),(630,1121523313090568345),(631,1720444884228038715),(632,124834135071054884078067732),(634,1071983719337214118),(635,8523220020303370723478),(636,563016480385048635),(638,1139545959749345461),(641,1860088912900251715),(643,544982287847432217),(644,4381515518200857953858624232325272),(648,1531274456545533971),(653,1376329),(654,9408852907919050186912),(660,1013427027905683616),(663,1148557008301564077),(669,3394583760614820585492),(670,1860053722890649650),(672,1135030266232471708),(674,63140865380784101851885930578404687878),(675,1148553161084821670),(678,4169256924874264649764),(679,1576329145188302878),(680,117110136283164),(683,175932329959449),(687,1008928926708973726),(688,1144037465621479582),(693,436900846270685209),(695,14499438098204019703812),(697,3383611),(702,8302034750498034753696),(705,16019927501525649010622472),(706,1531274456545730580),(707,255045572327589054522597621764),(711,631422266634732818616112562334),(721,10404346509172259651611),(722,42374213577184451777488465662691246237),(742,139653010940059),(744,16040427691),(752,208915598811243),(755,208915598762029),(765,3547451),(778,89462908966927663184003080),(779,1884281),(788,170428262178838),(796,1139543212849471689),(798,1139532766214004890),(841,118781610915157872095215674),(850,8302034752697527656605),(855,37782916774040687840886804),(866,16643842121),(878,1148522920622030982),(880,136902688120985),(881,16711606441),(883,66524413337620),(884,1736788),(887,14610172612439680614406),(889,15089787958356128956422),(890,972895729294401689),(891,74355727132375418508853392),(894,8523395679382683590806),(895,3547417),(896,193140408490553001469529890820),(897,12544222866021097381913),(900,3925393985485653871756437195514511943075569684),(901,1878068121400131634),(902,14462598659850004201478),(903,3514697),(904,936859236700323909),(907,3547433),(908,1582191373794443236556237485244420),(910,23689961504),(911,3252503),(915,3449113),(917,77078356066362034874646680),(918,1474612),(923,869299743993495686),(924,1139548160852983981),(925,7047484995257253568648),(927,8191322758108935512214),(929,3350817),(930,1139548158973976733),(931,10883930309550351187974),(932,959370087072440473),(937,1523770),(939,8892344074404737130656),(940,3219739),(942,609123930057148854766536884358),(944,3252551),(948,1884262),(949,16711868617),(951,214),(956,3547447),(958,95668115996806),(960,120960574455942),(961,170427993727014),(967,3547457),(968,170427993726998),(969,990909029164671124),(970,58337570662409229239976070),(971,1112493574183149722),(972,14610298737421724516418),(973,1085497266528592041),(979,58337570675921678262050950),(980,3449173),(981,3514709),(983,14647012061241271173124),(994,3514721),(995,2548021),(999,2031736),(1000,871570240589225271613538598944),(1009,554626153516774707917492453380),(1017,170435509936181),(1020,3121273),(1025,16711606453),(1026,16711606324),(1034,136904701649111),(1053,1107994371125469286),(1055,16712130662),(1074,118788399055730830863286276),(1077,16711876710),(1080,16711614566),(1083,292763116193030185),(1094,1387155418031472665),(1096,139104798605500),(1101,3579051196402905620505),(1106,27917819952),(1113,106115154485421),(1116,12544200348022356475909),(1124,139104396091436),(1128,1062213006639173833948003729440),(1130,972886381230612575),(1133,8302003221451882676420),(1141,2398315447851960950793),(1144,8302025743848334500000),(1146,65289853292827638014066824),(1161,1148550411634475184),(1175,16711688375),(1176,139104127131760),(1178,1531277205727518740),(1183,76471679362600695548346502),(1185,972888031773270150),(1188,75262753561000464883122310),(1189,963875884917202993),(1191,139100771778741),(1194,1139511872942653613),(1195,122609909039255),(1202,136902687924377),(1208,1966192),(1210,136904298913976),(1220,86321931657300),(1222,954858789118541908),(1231,227057338966066),(1233,3539065),(1257,16108011641),(1260,8523220017553987543176),(1262,1013405584475791494),(1263,4685981958108927680553),(1264,109963646017594),(1265,1121502422235496621),(1266,3416373),(1267,3088693),(1268,1531276106215890964),(1270,208915598770235),(1271,3449141),(1272,1139548160517480629),(1273,1139548160517742805),(1274,2150158270771006118228631549427716),(1275,103366241173525),(1276,3416405),(1277,77076068507949713904205980),(1278,169328482099220),(1279,92919873732657),(1280,17114579163),(1281,14647012050793696116740),(1285,2629913),(1287,68625776815248363577015079992811774002),(1288,1638472),(1289,3383607),(1292,136905707921577),(1293,828759099802067089),(1294,7121298999747328475305),(1295,2547833),(1298,85770027933761),(1299,1121523315103834265),(1301,3416445),(1304,4612235510913945837593),(1307,169328750534676),(1308,3121461),(1309,37783433354950488090910740),(1310,102262701989908),(1311,17114800312),(1312,136905708019893),(1313,136905708019881),(1314,1013416030708703366),(1315,169328347856941),(1318,544997681681211424),(1319,959370086871089309),(1322,136905708019865),(1324,2793781),(1327,72846599242925462586622112),(1329,3547445),(1335,175928370536473),(1339,3383679),(1340,12986944728738130567197),(1341,210021687222331),(1343,116010826244244),(1344,139102986404027),(1347,9076770979996407218326),(1348,2398315446753187594260),(1349,106114751733872),(1350,1121531561441140889),(1352,4612172457769041264672),(1355,140204713017532),(1356,1139527815324213374),(1359,16711999704),(1361,136901480063124),(1363,2547993),(1364,136903627808952),(1370,238050777505817),(1372,139102986395805),(1373,66526963572761),(1374,1085498366040219817),(1376,869294245227577480),(1379,833265447134494760),(1380,119307280253000),(1381,140204444131497),(1382,1085498367919268009),(1383,136903694753945),(1384,136903493427353),(1385,9187347835804684288040),(1386,170428262178854),(1390,1376296),(1391,797230050293841964),(1392,1148555359906439351),(1393,7121222428107295891592),(1396,1387138925356941332),(1398,127008023060646),(1399,1572928),(1400,7121258459103539544200),(1401,66524815949856),(1402,14020088513050138288157),(1403,9408839395470833500310),(1404,1245208),(1405,1139534413400612990),(1406,140204713017564),(1407,115461640136146265840803923),(1408,1878069770600488980),(1409,208915598639163),(1410,210015244501043),(1411,1148557009375518910),(1413,8523368657784919367830),(1416,990910679707459732),(1417,20804198407),(1418,139104999809221),(1420,17114800344),(1422,1535756613347213332),(1424,1490998),(1426,1121506820483121176),(1427,9408852908468738850976),(1428,1148524020670529670),(1429,3137917),(1431,1148555359034204350),(1432,1414200105942532138),(1434,1148522920890466438),(1436,1387141124380196884),(1437,9408852908468738793632),(1438,208915733127276),(1440,169328750534692),(1442,1085473624947933318),(1443,905329639786094745),(1444,170436516528135),(1445,4612149939770501816361),(1446,990912329042010308),(1447,21476155457),(1448,186923151433795),(1449,1139548159443738805),(1450,1139531116543770772),(1451,8855288435223476666396),(1452,1387155418031357977),(1454,170427993702407),(1455,25569009712),(1456,66524010659860),(1457,1396172513025081385),(1461,3514649),(1462,2080894),(1463,945870819507426018180575993876),(1464,16980598910),(1467,84628386370172851560062996),(1468,136905708282057),(1469,9187586551327168585897),(1470,7932955736791659724953),(1471,1531274456545697812),(1472,1148553161084854494),(1473,12544222866020493402132),(1475,1121531560635859097),(1476,7969961829224420925593),(1478,12987016787981905764384),(1480,1396148323769114649),(1483,122610177753243),(1484,7859159754946901352605),(1485,7859159753297432559769),(1488,869292046472691846),(1490,1531274456545517588),(1492,1387138925356982292),(1493,1711436583582261277),(1494,169328482099236),(1497,12544348973407935283220),(1498,1585320401322631191),(1500,116011094679700),(1501,8120705056),(1502,77076142272406910624071814),(1505,1955580069388444925960),(1508,3136185210800812793864),(1509,954846687443263509),(1510,1711436584387567645),(1511,544986138151395357),(1514,3394583760614417907732),(1515,9334921800491069710505),(1518,74356907868128918665347224),(1520,140203907670214),(1522,66497856833785376866992273),(1523,210015244755038),(1524,8892235968219517862033),(1525,563017031751573589),(1527,563016480049242132),(1529,572025880273756245),(1532,68727665008732),(1533,69827377963100),(1534,140203907670182),(1535,66524010659876),(1536,17114734823),(1537,68727597793372),(1538,68727597662253),(1541,1697925785170124868),(1543,140204444491977),(1544,84627943648315082530856985),(1546,8892199939423304261792),(1548,4612122914324446879769),(1552,4612235516959112183844),(1553,77078097811945552831226054),(1554,869299743725060230),(1555,130857387614409),(1556,995414278663643334),(1557,9076793500193768792262),(1559,945862963924879538129466015802),(1561,77078208492409444191510680),(1563,29319587364910404303265800),(1564,1396172513025105961),(1565,175928370536479),(1566,7859258841836089974932),(1568,544965795038699540),(1569,972894631594885268),(1570,56825859922511189674983568),(1572,1148557009912217778),(1573,1126035161202991282),(1574,1121531562246709432),(1575,382836208453230614),(1578,136905708183753),(1579,136904701550793),(1580,139102919499964),(1581,169328482099241),(1584,136905707937961),(1585,136905707823257),(1586,767547912445632570012693823492),(1593,292751569643028488),(1596,1121531561441304760),(1601,6789090952340601839637),(1602,140204444418232),(1603,136903627645081),(1606,119697676230361337695944770),(1609,56628540252201),(1612,75263565330344543872532632),(1613,9187446939738518765720),(1614,12987070831177568526368),(1615,106390084249006641368277017),(1616,77077323008161509486805144),(1618,1148555360108077215),(1619,1148555359906701527),(1620,77078355922232001445683334),(1621,869290396399935622),(1622,119988322805680797674160132),(1624,9408852906269715611846),(1625,7969822189595405746312),(1626,544988886930464797),(1627,1711537191580508205),(1628,4612231007312170688537),(1629,968391031162069145),(1630,959366238379024541),(1631,619044377214654560521313239220),(1632,77077655090088882575163550),(1633,9335065929424987324616),(1634,1148553160010981566),(1635,10330505473189352775685),(1636,57430765657770610398552216),(1637,28682973272333631131866567129660690736785626628102),(1638,15973802119),(1639,7969948317326429987014),(1640,103915996815404),(1642,9408965512754818957487),(1643,9408965512754818982063),(1644,1085497266058690705),(1645,990910679573217414),(1646,15906537669),(1647,139104999669853),(1648,1139515171880214682),(1650,16711614590),(1652,9408668240540568248489),(1653,1107986675685277831),(1654,1008928926708973759),(1655,1387155418165714973),(1658,12148170810),(1660,563003285439946777),(1661,16712130686),(1662,1139548159443689653),(1663,1139548160450330797),(1665,534854781291855219797339046024),(1667,99516339626068),(1668,139104126631980),(1669,1121506819946389657),(1670,17114816570),(1671,15503646889),(1673,12148170806),(1674,1837537923575791646),(1675,8744815141316914987162),(1679,9408852908468738457753),(1680,119988322805682997972582406),(1681,208915598680141),(1683,136902688030774),(1684,77077913200374232416256134),(1685,103366643851412),(1686,8117526766917590098068),(1688,1531339877957410836),(1689,1531274456545304595),(1690,12544200348022960726041),(1691,29319144589002841736323097),(1692,1878069770264682516),(1693,139104999809212),(1694,136904701288617),(1696,136903761911961),(1697,16108011688),(1698,1108016364579774630),(1699,139102516633757),(1701,9187446923244502040729),(1702,170434436194357),(1704,136353670299732),(1705,109963377033257),(1707,72543814273084859612110960),(1709,37782916796572980434305056),(1711,75264709028462819206832230),(1712,136904298897534),(1713,1121502422705283250),(1714,8117414157133011845148),(1722,117108257234972),(1724,869298094323679385),(1727,1441214009675620369),(1728,136903694672041),(1729,9076640358562769715350),(1730,139103053717532),(1732,1135026411431460960),(1734,84628386424216047893815318),(1735,170159296342070071981092742889091895443460),(1736,9224480051020600803506),(1738,1121505171081592934),(1739,16845856894),(1740,1148557007495995549),(1741,22064851788041319155441684),(1742,77078208586990535065616582),(1744,15436677288),(1746,16711852216),(1749,104465954168967),(1751,1108004270019068039),(1753,65289853518029061671321752),(1754,9408965510005369086167),(1755,9408965510005368823991),(1756,208922041360443),(1757,140200551833658),(1758,121510330073116),(1760,16107765881),(1762,1148557009711120606),(1768,175929444278319),(1769,869290396399902854),(1770,8523251546599669833878),(1777,55616823408919120069165201),(1778,138546988916828),(1779,14564368537),(1780,169328750534697),(1787,1441187617906696224),(1790,1376377),(1791,66526963572765),(1797,15436030025),(1800,13422698599),(1802,7969822186296669536391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296096 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238a0fec35712e1 0xbf42d78ce9054a 0xae41cf8b5701ea 0xdac3e780d103fa) (w 0x3c00187cf0b86 0x102a02ec05d04ca 0x56402e40d187aa 0x82c06888be81eb)) (q (w 0x702068c6711596 0x28620e0c00b19f6 0x99600581fd99f6 0x2e320e0c1c100b9) (w 0x3d43b742a58e3a 0x10fc221856a81eb 0x17144bf42e587d6 0x128c54f42f385ca))) (q (q (w 0xbce3b582f285fb 0x34cc3908bb501a9 0x1e344fc80ef0f8a 0x10c1d28c730f0e) (w 0x247448a81870a1a 0x3563b582f3122e 0x263c48d83eb1359 0x17407a80d501df)) (q (w 0x17602e88030382 0x13c5f082e1130d 0x13e46380e507aa 0x12202ec05d001d) (w 0x284c06ac041007a 0x3d615487651786 0x26144e080b102ae 0x241c4cd896f1246)))) (q (q (q (w 0xe442c741c19776 0x1a843528b2f194e 0x1ec3e742e18aaa 0x5bc23282e100f7) (w 0x246a0e0c5550382 0xbce47f89b30a0e 0x221c45085071111 0x36d4350807a85ff)) (q (w 0x1ee17982ff0382 0x55c6e889ef0905 0x241c4b78923138a 0x23cc2a289048383) (w 0x28ac589815711f2 0x1fbc3f38a1314c6 0x4d2179c6730fca 0x208c48b892104e2))) (q (q (w 0x70417988ed1222 0x55c49141358746 0x141c4dd42f3920e 0x2cea1abc901080e) (w 0x23bc47f82e10a62 0x5bc531801f02ae 0x19cc3f7878f074a 0x7e17f87cf1642)) (q (w 0xb861bd8abb06ad 0x27bc06787890381 0x241c49182f3189e 0xe940ba81348383) (w 0x70433987ef0f1e 0x4d400f807a826b 0x55c47f401f85c2 0x12203dc78713ca))))) (q (q (q (q (w 0x2dac66380f30082 0x257c4be89af1426 0x55c3b2876d131e 0x246c39680b10552) (w 0x4d607283e50816 0x145422b859507dd 0xf4c0f381c18926 0x1c3c3d580490f06)) (q (w 0x257c4be89af1426 0x3ac3b2876d131e 0xaa46278157004a 0x158c315872d0162) (w 0x4d40ba81831236 0x3ae1f280e50816 0x60c3f183d30381 0x1e0c5e181e503ce))) (q (q (w 0x284c38787ab01aa 0x33c06687650eda 0x2c41548c4f02ae 0x26dc4b18993108a) (w 0x101c172897f1202 0xa2a075c62b01d6 0x257c4d881359ba2 0x9406789ef131e)) (q (w 0x1ec47f8c4f02ae 0xf94072840b1236 0x27bc3c3813480f7 0x313c0ab81dd019e) (w 0x24044b18993108a 0x355c20382e512fe 0x121407280eb00f6 0x303c3b580ee81d7)))) (q (q (q (w 0xf545f040eb81d6 0x26c46e882d281df 0x33c4f7878912be 0x246c0b98c4f02ae) (w 0x355a0b9c0ef102a 0x1e0c0ed8547026a 0x1d944f78a130f12 0x21146278157019e)) (q (w 0xb9448089631326 0x33ec24280e5080e 0x3ac0b981358016 0x15f200fc05d003e) (w 0x1b72075c4690aaa 0x163435541a38346 0x27e45158b5905ee 0x191c3f787e714c6))) (q (q (w 0x2c43e7848f0ce6 0xbb459741c18e5a 0x15546ce82470caa 0x77633489750976) (w 0xf540ee8b7903f5 0x19a40e081e58dc6 0x7ee5f087688383 0x7a145c66918c1)) (q (w 0x1b620e0c05d0382 0x1f141c68c9f0a92 0x19fc343878d0ea6 0x24040c38a31074a) (w 0x70416a82d38cd2 0xffa00fc05d003e 0x23ac61b404b8096 0x1764de82a9189e)))))) (q (q (q (q (q (w 0xa00fc01f001d 0x706005801f09be 0x2b742d68c010ed1 0x1dba170c7cf1596) (w 0xbce50882ed8ed6 0x2b7217fc5c51185 0x33b217fc2ff0b92 0x26fc20c86d5184e)) (q (w 0x260c30385ad0bb2 0x2b721abc8c31262 0xbfc1ab837b8b7e 0x149c3e78cfb04ca) (w 0xdbc10386bb1a76 0x7c0058b7105c2 0xb860af8396840f 0x70407081c1040d))) (q (q (w 0x27742bd41c18006 0x111a103c6210c6a 0x70439642ff8862 0x15ec31a82fe8383) (w 0x155459d80711b8a 0x3712038c667165e 0x17e465f855314be 0x14cc57e82e909d6)) (q (w 0xd5e1548b6085ff 0xea615482ab1219 0x57c6e28267072d 0x199c597855500e2) (w 0xe5c3108dc480e3 0x32fc0c98553198a 0xba427585f905fe 0x1dba0c9c53315fa)))) (q (q (q (w 0x14cc1748afd00e2 0x4941cb42ff96e2 0x156c27f86210db2 0x17e465f84250902) (w 0x199c55c8afd09d6 0xbfc07087ce824b 0x2c00f839f0006 0x2bf403889b081c3)) (q (w 0xb0429982e90326 0x109c39883368327 0x1c646658211037e 0xe84663807f04da) (w 0x1e0c0c38c37126a 0x239462780cf019a 0x24844dc896b132e 0xb043b581251306))) (q (q (w 0xe7c67d81930162 0x2c5b886bd06e2 0x1db43d58b6b0ae6 0x284c5a489ef0f12) (w 0x3843a9833d0eca 0x70400f8ab90752 0x332c2858584824b 0x237c06780cd04da)) (q (w 0x24d41d0807f1236 0x140c38c371b1a 0x2d24092898f065e 0x15cc5b587ab0f12) (w 0x1d943b689ef1426 0xdc43a983a9067a 0x121407286bd1572 0x38467d81930162))))) (q (q (q (q (w 0x7c0058b710382 0x1eac5bf4125873e 0x2c840ab876d1422 0x1dbc3b585010162) (w 0xc07081c1024a 0x303c2de897c81c3 0x27943f386731366 0x2bf41d48071111a)) (q (w 0x2dc41cf853305d2 0x29bc00240718016 0x64e4f78789024b 0x1c455c83a9111a) (w 0x8643c38124837f 0x6fc28080710162 0x70400f80e10006 0x81c500842080e3))) (q (q (w 0x14cc57e85d909d6 0x384427847081c3 0x15541c98dc50bb2 0x2bec3348b71165e) (w 0x7ea070c53315fa 0x1f3c1e481258b52 0x1a3c3488016837f 0x3840df89b0802f)) (q (w 0x114401881a281c3 0x68e29981dd165e 0x1c40708b710ede 0x2f52070c01f0016) (w 0x1cc43d985a3047a 0xccc19a821b0422 0x5d40c182ab002e 0x257c46f894b0742)))) (q (q (q (w 0x1a9c1cf8841131e 0x15cc2b180b1003e 0x1e243b687ab0eca 0x68c0e0833d13de) (w 0x27943f386730f9e 0xdc40708753067a 0x7c5b88afb05d2 0xc03881c10016)) (q (w 0x19a41c6827c802f 0xe3415e834481c3 0xcf20bac66906ba 0x2dc40ba87530326) (w 0x1c40e0800b003e 0xe9200bc003002e 0x282c608401f8176 0x83c00b40718742))) (q (q (w 0x17fc04340bb8f9e 0x13fc19d86bc810f 0xe44660851f0902 0x199c2aa8b81165e) (w 0x12046c84175810e 0x5a41f284af0cb2 0x5d4170839701d6 0x99c5c08db5010e)) (q (w 0x2cbc2aa86671b8a 0x7c22e878681d7 0x34200fc519074a 0x2a9c5b1417581ca) (w 0x26bc4be82b11822 0x2e945b141839236 0x1c8c3928a1313f2 0x246c4d7897d1822))))))) (q (q (q (q (q (q (w 0x13c28c81750156 0xf545bc8acb0816 0x2c67d80e501de 0x7c463404f8ac6) (w 0x5ec055801e82eb 0x1c44c3401f802e 0x7c4e38c0f04fe 0x5ec027826502ea)) (q (w 0x7e05d80170156 0x2f0c10c877301a9 0x23fc4be89af0552 0x146448d898f12be) (w 0x102c16c80ab02f6 0x303c00b80ef07aa 0x13e07280bb003e 0x2ec607817300f5))) (q (q (w 0x2ec00f804f05b2 0x3940c180d0803f 0x121407282c30ea6 0x3ac67d8b790ac6) (w 0xe7c077800b16e2 0x26bc07a8cee809f 0x263c4af88ff12fa 0x1c60bd80ab1236)) (q (w 0x3bc5bc80eb009e 0x2ec67d8017073e 0x7e005801f16e2 0x13e00581fd0175) (w 0x56402781f11361 0x2ec60780bb003e 0x34f40988220803f 0x1c200fc0bb003e)))) (q (q (q (w 0x303c00b83e50816 0x1c607280bb003e 0x1d9450982770f05 0xf8c48d88ff19de) (w 0x7c6078071102a 0x2ec0058cfb002e 0x2c67d81e4803f 0x366a00fc01f0176)) (q (w 0xb9448440718556 0x249203dc8ed1202 0x240a02ec01f00ba 0x1dac56588f70b56) (w 0x29640ab40d18176 0x16ac4db891f1706 0x1fc02440d58156 0xf5c3c387730742))) (q (q (w 0x12615482191786 0x25e44c089150a1e 0x34406a897f12a6 0x7c00b80ab02f6) (w 0x3682068c0bb0ed6 0x34405d80d58ed6 0x19c42d6820a81a3 0x3ae06889af0176)) (q (w 0x17600f805d00f5 0x263c4af804911fd 0x26b428780ab02f6 0x26bc00f80171236) (w 0x26e2024c0d101d6 0x1ee4bf88bf01e2 0x34648080fb1239 0x3a075c01f0009))))) (q (q (q (q (w 0xbf433f86951462 0x12400580bb19f6 0x226c46140ef81d6 0x2844287817b054a) (w 0x3ac077804f0ed6 0x159a027c0bb002e 0x9341f686f31a2a 0x11e41d087830926)) (q (w 0x1dcc3e087ab0082 0x2f0c5ea80cf0f0e 0xaa462782190eda 0x21344cb898302ae) (w 0x5ec00589051242 0x2342075c50f0156 0xe943c3878d0432 0xbf4068850f01d6))) (q (q (w 0x4d402e8b710ed6 0x5c055817b009e 0x7c00580bb19f6 0x13cc67e404f8092) (w 0x1b5412c855f072e 0x26d45b88b07194a 0xe843c389ad1602 0x2f841fb891304d6)) (q (w 0x39454f861d09b6 0x2ac0bd8485073e 0x2c05d8cfb002e 0x17600f804f0092) (w 0x1c9c01d8c650e05 0x1e1c3c48a1313f2 0x22f410e83a50f0a 0x143c0bd898f1362)))) (q (q (q (w 0x1744d68d3d1236 0x13c02480bb002e 0x86447f403b803e 0x143c1d287870093) (w 0x5ec027803b135a 0xee00f80170156 0xb4a027c0bb1006 0x1b8c06a405d99f2)) (q (w 0x1ea068c03b0176 0x1f44482407b8ed6 0x1e1c3c682190f8a 0x143c055817b074a) (w 0xbac027807b0ed6 0x33ec00b80d11a1e 0xec00f800b0176 0x2ec402803a809f))) (q (q (w 0x9bc08b818480f7 0xcf43b688bd0026 0x26d45b880e10ea6 0x263c10480f300fe) (w 0x103c3c387250742 0x143c02e807b0432 0x5c055817b0016 0x13c40186e305be)) (q (w 0x121405d801f0076 0x2e00f804f135a 0x5e3be8b3519a9 0x6da00fc24d0745) (w 0xe341c983950dce 0x2e00583228077 0x1ba2027c1d91959 0x33ec626405d8016)))))) (q (q (q (q (q (w 0x12c4611407b8d86 0x2ee2de897a80ff 0x33ec62a84b50409 0x24e04981ae81a3) (w 0x3565818a39146d 0x342070c4b10281 0x39402e80d18d86 0x131c002405d8f9e)) (q (w 0xa2c02e876e81d7 0x24a02ecadd0f9e 0x2bdc070857702ba 0x24e258855508fa) (w 0x1e42070c47d08bd 0x6c4a840ef82b6 0x3c61c68377139e 0x1b1c1d18a6f0295))) (q (q (w 0x1f943f78a770f1e 0x2f844b840f58d02 0x3ee30b83c90b76 0x3ec0618aa30f9d) (w 0x8d41808cea81f7 0x95a08bc2b90f9e 0xb470a41318056 0x43e681810e826b)) (q (w 0x52e2678c791885 0x566328852b092d 0x56e20b841f0c0d 0x5ce19982530d8d) (w 0x6c4d5800b1101 0x32ac113837882eb 0x30c0a8418386b2 0xaf4083415186c2)))) (q (q (q (w 0x27634d809c820f 0x1d943fb83f90589 0x2cf43188298830b 0x28ac5f386c70746) (w 0x1fbc3f38a770f1e 0x19020c9c6810fca 0x17bc35841a388da 0x6fe05788b8835f)) (q (w 0x70618680db0821 0x2e220eec68d0d8d 0x7962618d4b0cb2 0x12640f8c6511b21) (w 0x21640d8406980d2 0x14ac23485770aa6 0x108410041b1898a 0x21c2fc81b103fb))) (q (q (w 0x14ac2628b7113e6 0x35842dd89cc810f 0x65c09441b19392 0x154c28e863d018a) (w 0xdb41ad8a990362 0x2dc44f986bd0c0e 0x131420f8417010e 0xdb403241298a56)) (q (w 0x2d4c049876e8363 0x2dc406080c316da 0xec41040938a56 0x7f42ec86d70dba) (w 0x50c2bf852908d6 0xee334809f098a 0x27ec20889570db1 0x806334803b06e6))))) (q (q (q (q (w 0x2c5447884610a11 0x1b5c2ac85d903fa 0x27cc29584c50db2 0xe5c03a841c840b) (w 0x81c1fa89d2840f 0x15e4294855903fa 0x80403183730286 0x14ac35e89f3098a)) (q (w 0x32143e782310e56 0x17f40fe4063898a 0x23320a1c52b0a5e 0x232c1008b610552) (w 0x27c642806311ce 0x27cc0a1852b0d7a 0x812031c72b098a 0xc9c334803b13f6))) (q (q (w 0x50c29586bd0ce2 0xee03184c513e6 0xec3e784c51631 0xec24380c48077) (w 0xfec0ac86d68077 0x11ac25381111652 0x156457080e30afe 0x6ac29581410af2)) (q (w 0xfd46a14063898a 0x176403183ad0636 0x1af40d5852903fa 0x18e29584c513e6) (w 0x176436b86531a2d 0x169c1f3884a81c7 0x2cd4427802f1a8a 0x11ac15b80e30da2)))) (q (q (q (w 0x176468f857f0af2 0x213c2dd88528283 0x4ac64280e3166a 0x5040cb81010352) (w 0x118407f840481c7 0x38c0fe8b1511e2 0xec05f806306e6 0x13144f986bd0286)) (q (w 0x4a40498b6d0a56 0x1da201dcb71010e 0x1da2031c3e70b5a 0xf2401783e70b4e) (w 0x2db4295878112e2 0x127c32c83d900d2 0x14ac043803b0932 0xb1201dc4c516e2))) (q (q (w 0x27c5b040698752 0x25c0dc81cc810f 0x18a456a8b310d8e 0x32049c1730032) (w 0x1b1c2eb81bb0132 0x5cc00c8b31066a 0x661af82dc801b 0xeec1d981a70e6d)) (q (w 0x26628981ae812f 0x2b7201fc455007d 0x2e5a05fc09f1882 0x15c3cc40e389f6) (w 0x11ba07fc5e7049e 0x28414041018566 0xc840268cb28143 0x2c0c5412989ae)))))))) (q (q (q (q (q (q (q (w 0x53a0a0c4850257 0x7aa0a1c3590306 0x93404182030e8e 0xe94171833302a6) (w 0x1e3c3bc85fb0746 0x30ec08c40838562 0x54e2958b528233 0x358a0acc28d0765)) (q (w 0x1a8459741738ca6 0x5c4076418386fa 0xd2c16d40cf819e 0x11f425b849882e3) (w 0x6be18d8096832f 0xed41dd82a10e6d 0x32ac39b81588377 0x5661a781bb0342))) (q (q (w 0xeec1da82950e6d 0x73602787988377 0xb32090c12101fd 0x7605b82f7003a) (w 0x33fa0f5c50d1605 0xaf41a0420186ce 0x80e195832906ee 0x816162868d0019)) (q (w 0x862049c68d0125 0x28ac09042078a32 0x1f9c05b80a714c6 0x8263398b610fde) (w 0x1cda090c2b30241 0xd4404b83b50536 0x15245f3420b8636 0x83c001421990b2)))) (q (q (q (w 0x87609586e88437 0x2094110c66f1085 0xc0cf88f4847b 0x132433987ef014a) (w 0xc2410e88211032 0x20e40108001056a 0x6c6c1802b1062 0xaf417c837715de)) (q (w 0xb4017841310b2 0x17c093821a814b 0x158420b84f3013a 0x11f425884af036a) (w 0x2be4005898d150e 0x1cc0368031014a 0xddc577801b00ea 0x104c42c82bd05f2))) (q (q (w 0x17e421802d005e 0x32ec57c80f50ce5 0x6c01888390042 0x17c42b8aef043a) (w 0x8f417c83771086 0x6dc15e841310b2 0x1cc036802f005a 0x1202fc82500ea)) (q (w 0x263403f80fb144a 0x214c57783990016 0x33ac57c830105f6 0xb468982b505f2) (w 0x1cc0368031005e 0x17c196882500ea 0x20dc2e08852813b 0xb454384b3096a))))) (q (q (q (q (w 0x86425740a58062 0xbd417786590706 0x29dc2478853060e 0xbc016833d0eca) (w 0x208415588250062 0x294374805f013a 0x2f9c59581ea813b 0x12f442c8549000a)) (q (w 0x196437a8383095e 0x204418282f505de 0xc4017802d013a 0x294374805f104a) (w 0x211c2aa8060813b 0x7945b6885317d6 0x2bbc00588110316 0xbc05286e9013a))) (q (q (w 0x215c34388250062 0x320c51b406180be 0xb43c78a63074a 0xbec675409d8056) (w 0x37a2052c8251a26 0x3d633987ef14c6 0x2062030c0611085 0x1ce403241278b8a)) (q (w 0x6d651f8852833f 0x1cc0058d611319 0xe2a0f5c06d00ea 0x20640f58005030e) (w 0x6d4186830b15f2 0x209442981171042 0x2db434a8aef00be 0x7ae2e181b580c2)))) (q (q (q (w 0xc2410ccabb15f1 0x2bbc41281eb1032 0x3d440c41eb836a 0xad418488210437) (w 0x8f6374800b1022 0x2a645a081d71039 0x2a43f7800314c6 0x2be41558b610ce6)) (q (w 0x206411b83091042 0x172c030805f104a 0x211c0da803b106e 0xb411e806103d6) (w 0x2bbc02f8825005e 0x2744d1403b836a 0x208402f800b1022 0x20720f5c8250572))) (q (q (w 0x8346cc881910ee 0x2be4135817b0006 0x1e3c04e83a3074a 0x7ac4c686730fde) (w 0xbd415382b91042 0xb45b681b50076 0x1cc036802f0056 0x18402f882500ea)) (q (w 0x8cc006403b95de 0x298c59883a31682 0x1fbc2b98a770f1e 0x845b086730fca) (w 0x208400d868d1062 0xe6417c82a70572 0xb4577803b0d86 0x209403a8073005e)))))) (q (q (q (q (q (w 0x214a006c05f065a 0xc141838af9091e 0x152425788428077 0xcf43b28a770d92) (w 0xbd432c868d0062 0x17c15586e90076 0xbc00680a51042 0x210a04ec825005a)) (q (w 0x5ee017803103ca 0x4240dac19d0005 0x214c5b0809f016a 0xac04e881102f6) (w 0x17c15586e90076 0xb400680a51042 0xda4001409d904a 0x3413a882482f7))) (q (q (w 0x7ae0548b6083cb 0x7ac4088cbb1085 0x208401887450006 0xb401782f50cae) (w 0x834181821a841b 0x209404e81e510a6 0x29441082ab00c2 0x1ba204ec05f001a)) (q (w 0x208415584870076 0x36ac030805f014a 0x2740068b6d0706 0x7ac001403b904a) (w 0xc1c57c88530076 0x2db41c18dab060a 0x29441082ab013a 0x3602f8825001a)))) (q (q (q (w 0x3201dc5c31031 0x212a006c8250442 0xc5409a405f999a 0xd5c41040618182) (w 0xc944ff8af2813b 0xb7c017819d15de 0x42c0b781350ce2 0x34015802d013e)) (q (w 0xee18d803a814b 0x1cc03680a50366 0xb404f810b026a 0x20841548b610056) (w 0xd5c00640a5801a 0x7ae6fb881c83cb 0x206424c8659197a 0x83633987ef0f1e))) (q (q (w 0x2d2c0db8cf50451 0x7ac21083e70ed2 0x51c292813d10ae 0x83428085390a6e) (w 0x40d987ef0f1e 0xc440b7867315de 0x18409a810b1032 0xac01680a50182)) (q (w 0x1cc0368031005e 0x213a030c00d00ea 0x13e442b8a4d0e72 0xdac16d865719ea) (w 0x4d418a881915de 0x20640f582c1017a 0x6cc05e8135062a 0x1ba4039806d02de))))) (q (q (q (q (w 0x1fbc3c782c100c2 0x2960028aef0ce6 0x2f400188d514f1 0x1fb43e280a50216) (w 0xac0168aef0ce6 0x18437480050062 0x23542b440a58582 0xb43f687c5026b)) (q (w 0xc28786730062 0xc44088816f033a 0x14015802d014a 0x2bba052c0610dd2) (w 0x143c001819d1776 0x5bc03086e9000a 0xc4016816f026a 0x19cc3f687c5000a))) (q (q (w 0x2fe05f800c80c3 0x42c09ac09f13f9 0x19cc3f78a6300c2 0xac01680a51042) (w 0x195435e4061801a 0x42e3278afe814b 0x2c14365859305c5 0x19ac333876910b2)) (q (w 0x29dc509800d150e 0xb412385490fca 0x22446d7413d8062 0xc42b8369014a) (w 0x2c287850d1056 0x1404002813d0dd2 0x4f61b28064814b 0x2be433980a51085)))) (q (q (q (w 0x2ee424c40a580c2 0x7ae1ee80648367 0x1d4c42b8bcd0005 0x8361a5836306c2) (w 0x17342b084f30299 0x199c5dc84aa8437 0x28ac039820d0436 0x61c415816f0fce)) (q (w 0x15242b4817d0006 0x294018802d048e 0x2be433987ed0f8a 0x34d2110c00500c2) (w 0x2a1c25586e908ee 0x6da114c031005a 0x216410d8263069e 0x88441082290cce))) (q (q (w 0x61c0be882b0006 0x91c2a4856902de 0x1b4018802d1086 0x29dc002807500e6) (w 0x1f143f389f90fca 0x18457c86730fda 0x2740064221814a 0x34c4374409d813e)) (q (w 0xc40168a8717ba 0x8a604f800d05be 0x158424684f30215 0x199c68388590b9a) (w 0x15a40be82290006 0x27442182470a92 0x1cc018802d013e 0x27e43f28a77000a))))))) (q (q (q (q (q (q (w 0x19cc3f687c50fce 0x884052806115f2 0xb5c071873e80c3 0x2bc41878c451732) (w 0xc4017802b005a 0x1214683847d00da 0x19cc1d787e4813b 0x2bb442540a5801a)) (q (w 0x29407381e481c7 0xbc56040a595f2 0x2d8c00640e78056 0xbc073881901c6) (w 0x210c33987e51426 0x2be400281871056 0x1382071c0a51042 0x30c29b81510872))) (q (q (w 0x12bc031821a81cf 0xc4017802d0ca6 0x210c23e8a4f00e6 0x27440c84210186) (w 0x19cc3f38a2b041a 0x18427180e71086 0x61c415817d0006 0x19c40b78af9000a)) (q (w 0x13ec39f82da80c7 0x30c0318525029a 0x83407184e308fa 0x20ac00180a51042) (w 0xb40b7818702fa 0x18400286710062 0x2be433987e71456 0x199c25740639086)))) (q (q (q (w 0x12cc2e08836813b 0x2082052c84300c2 0x20ac006820d02ae 0x92c37440e38016) (w 0xc3c4a740e78576 0x1da40068b631032 0x152401680e70dfa 0x27e43f28a130ad2)) (q (w 0x18c42187ed0f8a 0x20ac338806109c6 0x29437480e30016 0x1fbc53187e71456) (w 0x337c0028af90ce6 0x29437480e30d36 0x1fbc53187e71456 0x39e0028af90ce6))) (q (q (w 0x2062085cb7116a5 0x54642781e1157a 0x12bc36a865909c9 0x2db45b886671402) (w 0x7964218031005a 0x1da405784230b0d 0x1674246848b0e16 0x20e401084770ca2)) (q (w 0x2be4fc8d33005e 0x1bf43b4860d02a1 0x1a340ee8609015e 0x113c0f2854b15aa) (w 0xb42b4856d0a92 0x2c4158843001a 0x12bc3278b52815f 0x1da20a8c031005a))))) (q (q (q (q (w 0x19442ce870b0b2e 0x18242a4815108ee 0x2b5434681dd04c6 0x1d4c05785010216) (w 0x29dc509802f01ce 0x210c3f687c50fca 0x19c403084e300c6 0x1ba4071800b1056)) (q (w 0x298c3f38a2b014a 0x2be400686730fde 0x1c4424540af800a 0x39e4fc80310056) (w 0xffc1e689f70925 0x39c23b84af0ca6 0x27e4018802b005a 0x298c3f38a2b01c6))) (q (q (w 0x152428686730fde 0x143464e856d089e 0x1fb43e280af10ae 0x18427180631086) (w 0x19cc05286e90ce2 0x2082031c00515f2 0x2943748063091e 0x2a0442b406395f2)) (q (w 0x27e42468bb30a02 0x298c3f38a2b01c6 0x38c4fb86730fde 0x1f9c51587ef14c6) (w 0x192c1538af90ce6 0xac40db82a91042 0x1b403a800d00c6 0x382a057c00500e6)))) (q (q (q (w 0xb423e84af0cd6 0x12cc41b80310a92 0x1d403980af131a 0x1b24421806100da) (w 0x191c33987e514ee 0x312c27140af80c6 0x199c15380610ce2 0x2bc5b686a11086)) (q (w 0x3403182b1036e 0x39e039806d00ea 0x215a0a8c2a70cb5 0x54425081e517d6) (w 0x39c25986e901c6 0x1fbc5318061000a 0x2be433987e71456 0x1a8442186670c8e))) (q (q (w 0xac40db80af16da 0x1b403a800d00c6 0xec084406380e6 0x674015802d0077) (w 0x2fa057c00300c6 0xac05781050426 0x1860308063005e 0x2be017802b15c5)) (q (w 0x208405e83110211 0x2fe0ce802b005a 0x186001806300c2 0xaa45b081190589) (w 0x8418a882101c7 0x1f9450988311072 0x19cc3f78a630f1e 0x424006800515de)))))) (q (q (q (q (q (w 0x39e031802b005a 0xa9c3298b631075 0x2064192836f05b6 0xac016810901ce) (w 0x284c0318031005e 0xb7c33886730fca 0x1e3c0018b4f001a 0x18457786730fde)) (q (w 0x1fbc531813480c3 0x18c05e800d0ce6 0x38a030c00300c2 0x284c41888390042) (w 0x1fbc531878f0fca 0x38e0068aef0ce6 0x33d403180bd05b5 0x6dc071882106aa))) (q (q (w 0x294374800509f2 0x1b403a806110ae 0x2062071c00300e6 0x1943cc80af1a42) (w 0xb1409086830852 0x2fac60580570d62 0x20c441c8021003a 0x28ac3f78a630552)) (q (w 0x19cc3f389f90a22 0x18442b850d001a 0xc07180bf000a 0x18605286e900c6) (w 0xb423b809d1085 0x2ee4257409d8062 0x37fc57740af8cce 0x18a05fc00500c2)))) (q (q (q (w 0x28ac05f820d1af2 0x18e00286730fce 0x2a5c2ad843b0a7d 0x15241318b6d0216) (w 0x210c018802d095e 0x196467a8bcd10ae 0x4bc10680630ca6 0x2fc052800500c2)) (q (w 0x1f9c51587e514ee 0x33bc41040638ce6 0x19cc3f78a6300c6 0x2943748061001a) (w 0x18e219844680c3 0x32841238a7b10b1 0x3416f8031005a 0xd428b81be814b))) (q (q (w 0x175c3db87b51406 0x2cc410f80cd07be 0x8431481dd04c6 0x29dc2b988311072) (w 0x345098b910562 0x27e43f280ab09e2 0x15540f240bf8fce 0x2062071c84316da)) (q (w 0x1ee4578821102f2 0x2fc12a83df00ca 0x29425c883715aa 0x8457c80ab1722) (w 0x158c017802b1072 0x1fbc37f8a131086 0x38c13181dd13f2 0x28ac5d5885706c6))))) (q (q (q (q (w 0x1f9453b80610fce 0x91a052c00d0ce6 0x98c2a480a5097a 0x2eac42b836301c6) (w 0x210c0308031005a 0x1f9c51587e514ee 0xc4408840a58ce6 0xac01684bd0356)) (q (w 0x4bc0638170817f 0x2940db8cf5090a 0x2fc039806d00ea 0x13d2052c0611086) (w 0x2062071c031005e 0x39e1db829d0b72 0xd404283cf0051 0xce402085d701e6))) (q (q (w 0x84425c811f106e 0x1ee412387610eb2 0x27a412a87b70f6a 0x7741ef80cd0a92) (w 0x2e443148ad504c6 0xc4010802d0562 0x20c4059800d1086 0x33603085631072)) (q (w 0xf3c01a861100bd 0x10407980850052 0x1fbc37f88311072 0x27e44f487ed0e1e) (w 0x12e441b86090fce 0xc40168549048e 0x1d843da80611086 0xf443240298f6e)))) (q (q (q (w 0x63410880f304aa 0x1ee43de87430052 0x284c01083df0f6a 0x3436387ef0dfe) (w 0x20c405987e514ee 0x1f9c4fc85631072 0x91c25c88370ce6 0x210c018802d0a92)) (q (w 0x215c5f38b6f00c2 0x2cc06681b705d2 0x1cc03688311072 0x15cc509856300ea) (w 0x1fbc37f87e514ee 0x1fb438787e713f2 0x210c05f8af90ce6 0x294001800d00c2))) (q (q (w 0x18c59340299056 0x1954280814f0b4a 0x12e4246812d0cb2 0x91c04e8a01095e) (w 0x2db42aa86670306 0x1b4018802d0052 0x1f9c4fc884300e6 0xd8403081a50ce6)) (q (w 0xa641580a50006 0xb45b68555015d 0xf61b088430062 0x1da427780e7109d) (w 0x91c25c883701c6 0x98c0ee85490c12 0xc40168753073a 0x3416f807500e6))))))))) (q (q (q (q (q (q (q (q (w 0x27c01e8d2b0d86 0xc0d283610052 0x19cc3f28a77014a 0xa603088431056) (w 0x91c2aa821d10b1 0xa40058811097a 0xc401684851086 0x33840db402980c2)) (q (w 0xe6c340868d10ae 0x3416f839f087a 0xb412382b70a92 0x199c42c80e10062) (w 0x2634258847d1b5e 0x1b403a80730052 0xd2c3cb403d80c2 0x29dc13181b7185e))) (q (q (w 0x19cc0a987e510ae 0xadc42c803d1056 0x91c32786670a92 0x38423e84b11b5e) (w 0x26340308031005a 0x1b403a80730052 0xec40840299086 0x13240f4403b82ae)) (q (w 0x2d4054898d1022 0x1cc036802b005a 0x210a01ec09f00ea 0xf4001852d1622) (w 0x12c44214041813e 0x341548b610082 0x20ac03080291042 0x10401d86e88083)))) (q (q (q (w 0x27c01e8003034a 0x184015802d16c2 0x19cc3f78a630552 0x20ac00680291042) (w 0xed41478328805b 0x840aa403b876e 0x208433988311072 0x36016800d0052)) (q (w 0x1ba426b800b15f1 0xa64f180648043 0x34429831d0425 0x82016c02f0056) (w 0x1745b640218996 0x4c2017c00d0036 0x204400688530642 0xf92017caef005e))) (q (q (w 0x18743b4403d8b22 0x17e2cd87688083 0x1da2030c5a10ed1 0x19ac3b440638b3e) (w 0x1ce332876880db 0x1da203ac6190ed1 0x187c3b440858c4a 0x2961f08768813b)) (q (w 0x1da2057c1ef0ed1 0x2c2c3b440b383e6 0x3365768768817f 0x1da2070cc570ed1) (w 0x14c3b440e3984e 0x39e37e876880a7 0x1da2079c5911a85 0x1e43b44105944e))))) (q (q (q (q (w 0x4266db876880f3 0x3682085cdd50ed1 0x13dc3b441198b22 0x4862768768823f) (w 0x1da2096c9d90ed1 0xfc3b4413197fa 0x41e0838768807f 0x214a09ac59104c1)) (q (w 0xa0c508400d801a 0x34018802b0b8a 0x2db2015c76f15ba 0x16e40fd40318036) (w 0x3842d68adc829f 0x3401581271422 0x340fc802e801b 0x236a006c00d005a))) (q (q (w 0x5d4577402b88d2 0xc746198d811936 0xb61e487cf0976 0x330c0078a0f0309) (w 0x3415484150796 0x1cb46608b6d043a 0x110425e8aef1642 0x105418d8309062a)) (q (w 0xf1c015841b083a 0x3792015c00d0792 0x158c66d8501086e 0xf2c2588cb116da) (w 0x2c374800d0792 0xac57c802d15de 0x12c407e8db2805f 0x3f600683c70796)))) (q (q (q (w 0x298c07e888d0dd1 0x1cb415486730fde 0xbc181830f1642 0xae0158af9005a) (w 0x1dba016c0a913f9 0x11b4025402b8056 0x170c0358adc805f 0x2ba42d48b210097)) (q (w 0x1944f283c903ae 0xeda07ec0b10266 0xca40918377168a 0x6940ac814d0056) (w 0x81c3a98003069e 0x279407e800f146e 0x39424280c90ce2 0xae006872d0162))) (q (q (w 0x3f401582d5001d 0x2c57786730fce 0x36f43c0402b8e5a 0x3f6006809f0152) (w 0x2c3748d470005 0x28f4577820f15de 0x2bbc00586e901fa 0x32fa093c72d0d4e)) (q (w 0x16bc6fe807300d6 0x1e04374802b12e2 0x49c35e8369018a 0x105420d841d0792) (w 0xae00680e50d2a 0x10c0c3858300c9 0x31450880051b32 0x7f43c084cb098e)))))) (q (q (q (q (q (w 0x2c02e86e901fa 0x312415f892f15de 0x1074396802b0f9e 0x1a9c1e584150836) (w 0x1162015c00d01ca 0x1f3a021cc4905a2 0x341c0018043041e 0x2bbc00586e90f02)) (q (w 0x1a541e5802b16a6 0x10dc0fe402b801a 0x3302021c5630992 0xb440d283b5070e) (w 0x32406382b9059e 0x2db420a841b083a 0x21c3e7406b801a 0x30c66d872d098e))) (q (q (w 0x3415383cb0a5a 0xb3c03d83a6810f 0x2db40358087018a 0x1744101408792e2) (w 0xec1da83b700ce 0x336c1a78559098e 0x1b5c36c81a50a5a 0x114c1be80c9018a)) (q (w 0x194c1e5875319ea 0x422063c00d0cae 0xafc2638a110d8a 0x14b40618cdb0eae) (w 0x335c522832d0796 0x30e00686530cae 0x31416782d11a51 0x21c66b8a450186)))) (q (q (q (w 0x194c5b680c700d6 0x1dba035c00d0cae 0x2be400586e900fe 0x1ac57783c90ca6) (w 0x199c3b7406b96da 0x3434043c23500ff 0x1ae006806b16da 0x29bc00284c5068d)) (q (w 0x10745fd850103fa 0x2c37484150836 0x30e00687ef0f1e 0x3a063cd070aad) (w 0x2c06340c38186 0x29bc21b40c98f1e 0x1fbc3c780c90f02 0x30c00586e9024e))) (q (q (w 0x13f2061c00d073e 0x2db41e5802b00fe 0x2ad421b407f801a 0x30c1cf812700fe) (w 0x19cc00586e90fde 0x343467a808680ff 0x1a146c74087801a 0x1ab435880ad0d06)) (q (w 0x1cb469c8bad0142 0x1f9c5318a2b010e 0x140459086730fde 0x11241de878108a6) (w 0x2c37483cb08e6 0x1d4c03f800f16da 0x1ac0024087801a 0x39404f8a3714de))))) (q (q (q (q (w 0x1fbc3c78a630f02 0x2c37486730186 0x1dba035c00d0a02 0x3543a9845317ba) (w 0x126c0fe809f0a02 0xf1c20d841d0792 0x33ec07283cb082a 0x2db400586e90f9e)) (q (w 0x1dba050c00d0036 0x1f3c05080ad896a 0x1ac050c00b0dd2 0x28ac581808680d7) (w 0x30c5f787e7013e 0x1ae03580a10ce6 0x21a050c0c30ce5 0x2c37487811b72))) (q (q (w 0x28ac063800d0142 0x2c3f787e70f1e 0x21e339806b0e5a 0x27c37f8b771421) (w 0x7f43c088010996 0xc0028543179a 0xc0407d8d0d00f6 0x105420d841d022e)) (q (w 0x1ba4035872d0d4e 0x2db43e78cfb0016 0x1ae00680870036 0x1dbc03dc4b517b9) (w 0x1f3c00d8cfb0143 0x39400586e9010e 0x1ac00683c90796 0x21c00d8b6d00ba)))) (q (q (q (w 0xf2408b80a080d7 0x33ec00586e901ca 0xf2c035800f0d2a 0x34338801b16da) (w 0x1ec6a3842c810f 0x10741e482df197e 0x3941e584150836 0x6c5b6869519f6)) (q (w 0x3c043872d0ce2 0x34035800b0dd2 0x132c0388a1080f7 0x14e40c380c50936) (w 0x114c3a9802b086e 0x1cb407e807b1642 0x6c5b6805d010e 0x3941e583c70ce2))) (q (q (w 0x2c374806b001e 0x1fc3e7402b801a 0xae035800f0056 0x106c20e80430315) (w 0x2be43618001082a 0x6006839f0056 0x126a021c4b30949 0x1434601405d8996)) (q (w 0x1c6006877c80d7 0x112a03dc00d0e6d 0x345a2407f801a 0x286006844c810f) (w 0x1d72061c00d0835 0x3436e40c7801a 0x24600680908193 0x4206ac00d1849))))))) (q (q (q (q (q (q (w 0x343ca4011801a 0x3f600687a681f7 0x1072084c00d0795 0x341e34117801a) (w 0x5460068ba0824f 0x8d20a9c00d127d 0x345de4155801a 0x566006894882af)) (q (w 0x19a0b8c00d19b5 0x3403c4067801a 0x5d60068dd280f3 0x116a0bcc00d1951) (w 0x343c04183801a 0x6360068942830f 0x25201bc00d006d 0x340474095801a))) (q (q (w 0x5e0068016811f 0x50a04bc00d012d 0x340d74143801a 0x6ae00681ba833b) (w 0x542006c00d0415 0x6560d58097032a 0x21aa0d7c31d10e1 0x76c03041b789ae)) (q (w 0x6ee0ed80cc80c3 0x1e401f804701a9 0x6fe1a8819c80f3 0x5d423a81ed01f1) (w 0x5741db40f98636 0x35206fc0df02d2 0x1b45ee415d9436 0x2fa0b4c47d014a)))) (q (q (q (w 0x10436a40bf8966 0x43625b810c83bb 0x50a0f2c3190e91 0x3f40a882410246) (w 0x50e67d8a4281fb 0xfa0f4c321147d 0x3a41818be901aa 0x298c5158cb6807f)) (q (w 0x12720f7c7ef0fce 0xd7c50e41f3824e 0xa140384203851e 0x2946ca42078522) (w 0x1d945098c388417 0x31609780c4841b 0x2bba0cac34d0329 0x5c2107caf90056))) (q (q (w 0x2bba108c47d096a 0x134400240318062 0xd4414e819c8427 0x1dc03780fa833b) (w 0x86e262800481f7 0x120d2c1a50009 0x1324002421f89aa 0x8a629980048443)) (q (w 0x12119c52d0009 0x134c002423588d2 0x8f625c8004846f 0x12120c4bd0009) (w 0x66400242478aea 0x6b60d680048333 0x120d4c1a90009 0x158c2a040058afe))))) (q (q (q (q (w 0x93e2b1855e8497 0x14fa129c5630ac1 0x158c26e42558ac6 0x1be037809484af) (w 0x127a04ac3190ced 0x87c33e4259824e 0x10e052804284c3 0xff2131c2130cf9)) (q (w 0x8f6052823d046a 0xed41dd838102a1 0x99e0008aee84cb 0x2bba137c0770545) (w 0x6b406a42758036 0x9f6239870084ef 0x1e6213fc4730ddd 0x11cc386428188e6))) (q (q (w 0xd623980348507 0x46a142c4731919 0x11cc4fa411b88e6 0x3fe23980fe8517) (w 0x20a080c4730201 0x11cc104408388e6 0x73623981cc8413 0x43a08ec11d1681)) (q (w 0x11f4021410f832e 0x1cc0ee404380da 0x33ec10f867a832f 0x14f404d82c683bb) (w 0x26e0278589055e 0x6ac1d981ad00f5 0x97c038428d869a 0xa463438a3a84bf)))) (q (q (q (w 0x1c214cc2350805 0x97a0ccc199035a 0x924045824502be 0x6b650d807082bf) (w 0x1a0c21481cd0589 0x2fe460586b10072 0xacc3f38a2b00ae 0xe633987ef14c6)) (q (w 0x2e1a02bc2b3085d 0x133408941cd863e 0x89c0324245809a 0x9261e4805e844f) (w 0x1212fc28902e9 0x9fa002c21b046a 0x8d61d1827904da 0x2d0461d81c71406))) (q (q (w 0x12140c58b70838f 0x143401c418b8016 0x28ac02b80fe84db 0x1fbc3f38a6300af) (w 0x1e6184807881ff 0x93a150c5a712e1 0x97c07c42a389e6 0x1e42d787ce81f3)) (q (w 0x5741dc40798dc6 0x1e407c83091516 0x13411b811080f3 0x57603c8aee81f3) (w 0x42c32c803d1711 0x89406d830916fa 0x1f3a152c3090986 0x36c08582a50b52)))))) (q (q (q (q (q (w 0x6a4088410b8ede 0xf40a44047808e 0x1bdc03880f902da 0x2240f680e9008e) (w 0x36c18482410dea 0xf6085876f0cde 0x1dbc1e481091711 0x196432a8154808f)) (q (w 0x47a044c76f0cde 0x12b207cc2b90b6a 0x242c36985b501d2 0x224257810b01f2) (w 0x12dc09580db0cde 0x57465a876f008e 0x11c2608a11007a 0x1b9c05e40f98ede))) (q (q (w 0x3243a98de3013e 0x3e412980030822 0xc2437480c30f9e 0x11c25b84c3007a) (w 0x19bc04484af02da 0xf24085876f01b6 0x13411b8298807b 0x2260b184fe808f)) (q (w 0x1ba05eccc90f2d 0x84c435406f88da 0x36e41f8a548193 0x2b3a07cc5231699) (w 0x132c254411f843e 0x1a0c34282808293 0x24e0498b4082bb 0x1af20d4c51317f1)))) (q (q (q (w 0xc5412242378452 0xd7411b40c18182 0x12240818ae8846f 0x2fe2081c5110ade) (w 0x93a120c6850a0a 0x320b3c4fb02ce 0x17043e7400d84be 0x7ce32a81f2848b)) (q (w 0x97e23d84790515 0x5de0bb81890505 0x2bcc61d82790505 0x17d44f6418982ee) (w 0xa06054840084f3 0x5e6181817916d9 0x19a141cd850d79 0xa2e1da83bb070e))) (q (q (w 0x192075c0eb0cf1 0xa241d9429986ce 0xc6c1458175070a 0x144c0c08a908513) (w 0xa2e1a680648303 0x19214bc29700c9 0x8a4001415382a6 0x96c02c4229801e)) (q (w 0x2db408b83c913be 0x30545908add12e2 0x7d40d5875302ae 0x9941dd828f050e) (w 0x6202cc31306be 0x125433e40198626 0xb7200cc3130032 0x19e20a2c35f028a))))) (q (q (q (q (w 0x514125824702e6 0xc4c1af80590032 0x1660f2820e8033 0x3082098c1311305) (w 0x20fc03041458bde 0x1861e487cf03c2 0x1820abc06d0edd 0x78c3c140618b86)) (q (w 0x35606a83b282e7 0x30ec1d1827104fd 0x1cb20f1cd7f03c3 0x90c03241e586c6) (w 0x3600681be8487 0x14f42f185f304bd 0x76434382ab15ea 0x1ea43fe87a50392))) (q (q (w 0x6fc2c48af4837f 0x271464389b0837f 0x6fc59c41d9929a 0x1eb43d48a630ffa) (w 0x6fe34385190926 0x6a2123c5010205 0x2d45b041a98d0e 0x19212dc2b10497)) (q (w 0x8c41ba425f9166 0x9fe1af806484e3 0x192152c35900c9 0x8c41164295852a) (w 0xabe3028064845b 0x192115c2310455 0xdc4032428f851e 0xad611886068563)))) (q (q (q (w 0x192143c28700c9 0x2bc4032405b80b6 0xae64aa8064856f 0x19215fcbe500c9) (w 0x4cc03240118022 0x5460a880648267 0x1920acc15900c9 0x5fc03242c397ae)) (q (w 0xde01b806482ff 0x19212ec23104b9 0x23c03241c5838a 0x6ae0d58064811f) (w 0x19201dc03b00c9 0x80403242938526 0x80e10180648403 0x192132c26500c9))) (q (q (w 0x6540324207840e 0x3f607e8064832b 0x192137c23104dd 0xa34032415f82be) (w 0xb362228064851b 0x1920adc23102b5 0x1a5c10040198032 0x8060158af880cb)) (q (w 0x19c400d8cfb151a 0x2b40b8423195de 0x8c400c80290cb2 0x2b61898da48033) (w 0x2b400c81b100b1 0x1662de8a108033 0x19c400d8cfb0129 0x64374800b15f2)))))))) (q (q (q (q (q (q (w 0x256520801995de 0x6404a86530051 0x208c08588168033 0x33740174029901e) (w 0x1dac45a409599b2 0x4c450987f2815b 0x2ea42d687650ed6 0x1ba4058862b015a)) (q (w 0x1cb428d82df01a2 0x2c657c8a3f0626 0x2c2068c0b5037d 0x290c56e40b1990e) (w 0x7dc10a410b8cba 0x6fe32e8a428263 0x2c449785c51155 0xf8c0a740b1837e))) (q (q (w 0x2c6058810b07d2 0x2842085c31d15b9 0x83c058c2ed0162 0x2c40108aee829f) (w 0x350443540219632 0x7a40a740b183f6 0x7a66318adc837f 0x21c20fbc03d1235)) (q (w 0x46405841fb8b56 0xc40df814f0042 0xf4406840218ce2 0xa14691815c8063) (w 0x3460e58d368163 0x7ec50882250edd 0x8417985c50216 0x2b7418782b88043)))) (q (q (q (w 0x843e782670b86 0x6c435d8b710cae 0x16f445a41199192 0x57601087ce829f) (w 0x19d20d8c28f0519 0xa1c1d941bf843e 0xa640a9817506fe 0x3fc3394153860a)) (q (w 0x2fe23e80be81ff 0x5d65a0858b13d9 0x5120d2c1a50005 0x3aa0a2c2ab0d0e) (w 0x8cc00141fb860e 0x87e67d8b7a842b 0x46a112c3031abd 0xaa41628c3b1ba2))) (q (q (w 0x19cc3f78a630f1e 0x636260818c8463 0x7720d8c31d0361 0x4f400141dd8642) (w 0xa160108970827b 0xae614782990775 0x8fe2d3823f10d5 0x25c411f85a701b5)) (q (w 0x4ac57740db8042 0xb3e09380f8847f 0x17a168c50d0d61 0xa14462405f81ee) (w 0x53e0a7897085a7 0x5c6119822102e1 0x94c03b822b01f5 0x99c3b78d4d095e))))) (q (q (q (q (w 0x30c32c86530d86 0xaf459081170792 0x8c203bc2bb0e5a 0x2db41448aef0566) (w 0x1fbc5098a6300ee 0x3c1ae86730fca 0x2c8422483bd0412 0xa9c15d872d057a)) (q (w 0x99c0928b6c80ef 0x3c03b8971033a 0xef41e482a70412 0x1de15d872d0892) (w 0x67c061c5bb12e1 0x3ec136800e81f7 0xef415d872d0cae 0x1de03b82a50892))) (q (q (w 0x1ba44c48c3d068d 0x1de093865900ee 0x5410480fd0021 0x1dc6fe4011873e) (w 0x324c0db8058802b 0xaf401089711642 0x543e782bb0e5a 0x194c00a87cf03d2)) (q (w 0x5432981be802b 0x534091801680ef 0x27c1528501057e 0x25c45b080ff0072) (w 0xef432b8653054e 0xaec39680070892 0x5c437480770f9e 0x40200bc0150cb2)))) (q (q (q (w 0x2eb405185e10392 0x1f9c05b8a631456 0x5c3398b610fde 0x2c8422483bd054e) (w 0x1f3c15d872d057a 0x19640b886e900ee 0x8dc0074017802a 0x5e00a8657002e)) (q (w 0x4bc00782291571 0xef415380108073 0x5c437480070892 0xe415d872d0cb2) (w 0x8fc03b87cf002a 0x5c4374801716da 0x15a003c659002a 0x203c43488a513ca))) (q (q (w 0x21f2008c87f04f6 0x4443d802101fe 0x46407886910fe 0x80456e83c9008d) (w 0x5e0108244802b 0x1dba01cc1190e59 0x49c2e08a11047a 0x11e01087cf0b52)) (q (w 0x23f202bc09f0801 0x9a203bc0ab0152 0x24c51b40a3845a 0x8bc12140938552) (w 0x2b5205bc2b7051e 0x149400140fb943e 0x316c3e38ad481fb 0x2b543e38cee81ff)))))) (q (q (q (q (w 0x45e0bf80028203 0x49613f828f0485 0x5c6340853d0309 0x5fe34382ab133d) (w 0x5da0c2c2a50005 0x6765ae82e3049a 0xa20dbc26d0e59 0x2d24162838d03a6)) (q (w 0x6740db881f104e 0x10a41d283a3006a 0x284c3c78a63077e 0x1fbc60586470d06) (w 0x2fe4120806b0fca 0x143400584f90ce6 0xa6374812b16da 0x291c01ac2b1033d))) (q (q (w 0xaac65a80030316 0x3c33987ef14c6 0x2d02035c6e912e2 0x19cc3f78a630392) (w 0x22c42b28a4c8257 0x8e40f18a0316a2 0x2c57c812b007a 0x27e400e82b30f1e)) (q (w 0x19cc3f78a630fce 0x2d442b28bba803b 0x745a481e3009e 0xaac5a082b300d6) (w 0x298c3c787e51426 0x19cc3f389f90fde 0x724162401d8dd2 0x19cc15687ef14c6)))) (q (q (q (w 0x4ae0a08b6c80d7 0x46c0c4840d0d25 0x32d400180a7006a 0x62c33987ef0f1e) (w 0x13a44fe812b0d86 0x3bc3f78a630a7a 0xaa433987e51426 0x1ed412381c4814f)) (q (w 0x11e423d854f0236 0x1b0c65a80030786 0x62c01a41418256 0xd4159811a806b) (w 0x2eb40a080a7078a 0x32d400180ef03ce 0x1fbc53187e51426 0x65c33987e713f2))) (q (w 0x9c0c5812b0a92 0x1f945098b210f06 0x1ba4035801d0ce6 0xd639680290186) (w 0xd43348dbb0db1 0x1524374818b0256 0x3c014872d003a 0x1d8052)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979583041),(1,1277980),(2,8892321552557503938656),(3,102816350970009),(5,5704785945),(6,1139516821147558041),(7,2064508),(8,76167934828761751721713688),(9,3514653),(10,1085478017557864488),(11,1974345),(12,16711589932),(13,8523808833),(14,7822230201712740393025),(15,175926222905383),(16,2040049),(20,7822230203913374277697),(21,532505),(22,1387138925356883993),(23,8892235975917911220369),(24,309510702188533784370894577670),(27,75566756119510180101857324),(28,139104394575916),(29,5030515483991691649145728937426988),(30,12282306713),(31,8892235973168259735654),(32,140203907735654),(33,999917329072070758),(34,9740205152083120300036),(35,1974368),(36,15385548426756244545556),(37,108863933063270),(39,14647012061240331747334),(40,69827377963053),(41,1071974922304405606),(43,169334790332461),(44,1638513),(45,86321394720812),(46,9187437930890198024340),(47,130855172759654),(48,3691323431),(49,130855172620390),(50,139103993077804),(51,106114751733918),(52,1387210952025743396),(54,16577650790),(55,8892235959972576501900),(56,11678236816),(57,17114783846),(58,132507192090726),(59,954862078995406869),(60,106115154387097),(61,106115691405456),(62,9187433422341425930393),(63,122607426191521),(65,130870721438240493372104710),(66,140203772993638),(67,132504104607902),(68,75566055071195379098968215),(71,828755251310084140),(72,12819243169),(73,520003635142338116702095508980667689304070),(74,72845602956601049191096465),(75,7121289991998519247001),(76,14020088508101597437981),(77,8377618183791122083837563092901894),(78,132507191599206),(80,131403519107230),(81,589330187870888980967792623661),(82,118210990497894),(86,1121514515990118440),(87,96218610196582),(88,1783634368037396546),(89,100617059360870),(91,4746561748936031561917209710231596),(92,99516071190556),(93,116561655242836),(94,5010225646143304472153520015196312),(95,968391031363125350),(96,7859218298442515480729),(97,1966201),(98,98966248267805),(99,74355948493304303560368272),(100,136902687375456),(102,118210990227558),(103,10330424396301230874644),(104,29319144589005041095122969),(105,1252017190694215698),(106,7121289990349184696464),(109,17047691417),(110,968374536876777616),(111,7121289989249203110039),(112,136903493492838),(113,130856313757798),(115,8191322758109136601190),(116,100616656707686),(117,1121531561441165408),(120,9298019303495060914296),(121,16107503719),(122,66524413337641),(123,16577388646),(124,1139531116745236676),(125,66524413354022),(126,121510733455388),(127,265742618141728806),(128,3136212235148765478941),(129,65305222074798106454232810056744976390),(130,1121513416546263142),(131,7010605022307299934310),(132,211),(133,136902151184424),(134,64987621946024667106189460),(135,544758907138968248728580948104),(139,828761847506501660),(140,139104395632684),(142,66524413337636),(143,136902150922336),(144,1121496923871846502),(146,7121258457454271889452),(147,197),(148,9187383865151862284436),(149,17046347841),(150,6752301057431114416230),(152,55617303109844975584608359),(153,1139543211641413676),(154,131957435752551),(158,106115556016156),(159,106115691405438),(161,136902151053438),(162,4612194957624430927908),(164,1121513418694000742),(165,75264709028477112924971156),(167,131954818482216),(168,106114751643692),(169,1139516820878991404),(170,16779231410),(171,2023526),(172,9187347846801814454316),(173,131957301927981),(174,1974392),(175,8707723493685641617452),(178,66524144902189),(179,122609909063777),(180,65289927318518904304894054),(184,4686035998557220544562),(185,1396146124611772451),(186,1711537191580557365),(187,14462684238689358585862),(188,9334921799391490941054),(189,139101174472732),(191,1860055370077528117),(192,4612172460517820334109),(193,117111478624409),(194,103916398542876),(195,14765695124),(197,139105065934913),(198,118210990252185),(201,13909417057456000352321),(202,869297544768987180),(204,106114550341728),(209,1085498365570318481),(210,106113677393948),(212,563016480384835613),(213,7121289991998519115820),(214,6789194548328386511001),(215,136902151053414),(216,9187347846251118592044),(217,8117540287062321045652),(218,106113677860892),(221,118210989703207),(222,138554572242985),(224,9408960992109137420441),(225,175926222889001),(226,1139543211641118764),(227,435612606904196111780845518657596449406980),(230,1121531560635932825),(231,1966121),(232,247727118509875222),(234,1387155418031431685),(236,1080948031262425152),(238,1121489226216489056),(239,572025879736975463),(240,119695462567015550977966086),(241,14611262520387640500230),(242,139101174472756),(245,869294245227429932),(247,207266330877997),(248,9224425999028509573298),(249,138003474981012),(250,100067236446375),(251,117659086823478),(253,9187586551326631714912),(254,8634067138275356352716),(255,208915733127281),(256,1245249),(257,869299193835233324),(258,520003635101325144764193829908785708310534),(259,97318121750572),(261,9187446933140375142502),(262,1391668913397735465),(263,1573016),(264,136903963369685),(265,136903761928288),(266,121510329843740),(267,905324691983769753),(268,83571004678209),(269,119311307448416),(270,14228119617),(271,9187437925941187518590),(273,136901345747046),(274,75264709028467767009157222),(275,102816082649132),(282,14611262493995871485958),(285,3547421),(289,846773498378551340),(292,16510730342),(293,544982287713189917),(295,1004422578033639521),(296,563017030878896160),(297,1144036915529629793),(298,8154442781860312612961),(299,9150562459341049495649),(300,120960776315028),(301,4464494904245322424349),(302,131403116503085),(303,106115154485292),(304,136901546942560),(305,136902688047200),(306,7121289990349184565292),(307,16980115583),(311,1080961228623568941),(312,9298023808194401697837),(313,103916399665180),(314,12885942392),(315,869299743725199456),(316,208915598368813),(318,21762362033678585266511876),(319,106115557138476),(320,1387137825308385305),(321,1139548158973935644),(322,2039920),(323,106114751782956),(325,106115557187628),(326,7121285486749086908460),(327,106114751733804),(328,4612172457768638652436),(329,1085498367919071276),(330,106114751537196),(331,132504104607788),(332,139101174472748),(336,1966183),(337,1004424227301081185),(343,139104127393836),(345,169330495365139),(346,1080994218401955885),(348,9334921797191528087596),(353,9334921800491069677612),(356,1967574486820059665611604044750868),(358,9335178522163913654316),(359,139102919524565),(360,1711436585126076501),(361,92367030714408),(371,1396146124611698710),(395,1139548158973935712),(408,7010591510958326489190),(414,1387155418434150425),(415,855787295844155546),(419,1638521),(425,1638441),(445,1376369),(452,9076640358562769789097),(467,2031729),(469,1139510222869700636),(478,67),(480,136903627808894),(484,199),(491,414377898519445509),(493,13423386765),(505,8117526774615044055188),(512,169328347815956),(519,50583239565331),(533,41543364890752995782598201984075350168),(538,15384998935372285378580),(583,544982287713189913),(641,1860088912900251715),(669,3394583760614820585492),(678,4169256924874264649764),(679,1576329145188302878),(680,117110136283164),(695,14499438098204019703812),(697,3383611),(778,89462908966927663184003080),(796,1139543212849471689),(798,1139532766214004890),(855,37782916774040687840886804),(880,136902688120985),(884,1736788),(895,3547417),(900,3925393985485653871756437195514511943075569684),(907,3547433),(911,3252503),(918,1474612),(925,7047484995257253568648),(937,1523770),(949,16711868617),(951,214),(961,170427993727014),(967,3547457),(968,170427993726998),(969,990909029164671124),(973,1085497266528592041),(981,3514709),(983,14647012061241271173124),(994,3514721),(999,2031736),(1020,3121273),(1055,16712130662),(1077,16711876710),(1124,139104396091436),(1178,1531277205727518740),(1202,136902687924377),(1208,1966192),(1264,109963646017594),(1267,3088693),(1270,208915598770235),(1272,1139548160517480629),(1276,3416405),(1278,169328482099220),(1288,1638472),(1289,3383607),(1301,3416445),(1307,169328750534676),(1313,136905708019881),(1322,136905708019865),(1329,3547445),(1339,3383679),(1343,116010826244244),(1348,2398315446753187594260),(1364,136903627808952),(1379,833265447134494760),(1380,119307280253000),(1382,1085498367919268009),(1384,136903493427353),(1385,9187347835804684288040),(1390,1376296),(1391,797230050293841964),(1399,1572928),(1404,1245208),(1422,1535756613347213332),(1424,1490998),(1426,1121506820483121176),(1436,1387141124380196884),(1438,208915733127276),(1440,169328750534692),(1443,905329639786094745),(1444,170436516528135),(1448,186923151433795),(1450,1139531116543770772),(1454,170427993702407),(1455,25569009712),(1461,3514649),(1462,2080894),(1464,16980598910),(1473,12544222866020493402132),(1485,7859159753297432559769),(1492,1387138925356982292),(1494,169328482099236),(1505,1955580069388444925960),(1508,3136185210800812793864),(1509,954846687443263509),(1511,544986138151395357),(1529,572025880273756245),(1533,69827377963100),(1535,66524010659876),(1538,68727597662253),(1548,4612122914324446879769),(1556,995414278663643334),(1557,9076793500193768792262),(1565,175928370536479),(1580,139102919499964),(1585,136905707823257),(1596,1121531561441304760),(1603,136903627645081),(1609,56628540252201),(1612,75263565330344543872532632),(1626,544988886930464797),(1628,4612231007312170688537),(1631,619044377214654560521313239220),(1639,7969948317326429987014),(1640,103915996815404),(1650,16711614590),(1655,1387155418165714973),(1658,12148170810),(1660,563003285439946777),(1661,16712130686),(1668,139104126631980),(1669,1121506819946389657),(1673,12148170806),(1683,136902688030774),(1686,8117526766917590098068),(1693,139104999809212),(1704,136353670299732),(1705,109963377033257),(1709,37782916796572980434305056),(1711,75264709028462819206832230),(1714,8117414157133011845148),(1722,117108257234972),(1727,1441214009675620369),(1730,139103053717532),(1732,1135026411431460960),(1736,9224480051020600803506),(1739,16845856894),(1760,16107765881),(1779,14564368537),(1791,66526963572765),(1800,13422698599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2296096 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8d2014c029001d 0x55201ac2c50f5e 0x72c01e88ad000e 0x32d400181c7006a) (w 0x19a457c818b0f1e 0xacc0ea800b0256 0x1e33987ef14c6 0x1c01e81c31161)) (q (w 0x2be433987ef0f1e 0x185440b40078016 0x8e0118027007a 0x1e3c0118c3b000d) (w 0x2be433987ef0e2e 0x2be2003c6e90016 0x8e374800b007a 0x1cb401181d315b9))) (q (q (w 0xd60e280c28047 0x25c468480370ea5 0x2d0401e8add0b8e 0x2c57c80070046) (w 0x1fbc5318cb50006 0x1cb4014818b0ce6 0x2eb459040078dd2 0x8e33987ef14c6)) (q (w 0x32d400185010069 0x8c39640358dd2 0x34c3c84023800e 0x7144b881e30e3e) (w 0x2d4448885011876 0xc005882d0012 0x1e3c3f28a13196a 0x19cc3f389f90fde)))) (q (q (q (w 0xd401440098dd2 0x7c0bb40358e5a 0x27e43c781b90206 0x19cc3f78a630fce) (w 0x284c1548b490f06 0x1fb43e285690fca 0x2401a8b210ce6 0x1ba43968029003a)) (q (w 0x208a003c023000e 0x26012802705ce 0x1cb401181d7000d 0x2ac0be8138800f) (w 0xaac1028a36803b 0xb3200fca770ae6 0x844b540238a6a 0x8443d402592de))) (q (q (w 0x113c2b3402790fa 0x2144010884c8053 0x26140108982806b 0x251c4f888fe806f) (w 0x29e023897080d7 0x251a069c32104c1 0x643e740ef831a 0x36e0e080da8033)) (q (w 0x57a081c28b0355 0xa64141411b8122 0x76287801c8257 0x2db204ac29f0129) (w 0x1cc5b641398cd2 0x5061c68b6c80e7 0x2db2020c04116d9 0xe0c5b641558c42))))) (q (q (q (q (w 0x2160428b6c82bf 0x2db20bbc38516d9 0xe445b64189870e 0x65e1c78b6c8317) (w 0x2db20cec6d716d9 0x1b545b6419f8db2 0x6de36f8b6c8357 0xa0dcc6c304a5)) (q (w 0x48c001413b8276 0x6fe1b080028247 0xa0e0c34f0005 0x684001419b8336) (w 0x51e0a380028343 0xa02dc05b0005 0x63c00141918322 0x70e6688002831f))) (q (q (w 0x952001c14d0005 0x28ac0ba412f825e 0x5363f787e714c6 0x6b20bac1550339) (w 0x75c0478207015e 0x6b60b581b8811f 0x5040db41b98956 0x59c1a141b79b2e)) (q (w 0x6dc09a834082cf 0x5040ce41358282 0x5e00b8a10836f 0x71618d81b50775) (w 0x75c05a8b1d1705 0x2fc0d68042838f 0xeda0e4c76f035b 0x37c257816d02c2)))) (q (q (q (w 0xbc14e818d00e2 0x33404e804b03ea 0x1f3c3b7806d01c6 0x8408483c9024e) (w 0x3fc396402f802e 0x12e46287531246 0x23fa066c0dd01cd 0x268448d893304b6)) (q (w 0x2f3c03540dd9366 0x841cf89b31342 0x1adc35a850102f6 0x794017406b805e) (w 0x30ac614812e81bf 0x1d4c155824a81ff 0xbc0bd835101be 0x152401440df8dd2))) (q (q (w 0x32c1e680e707fe 0x1f043d580ed0926 0x1db423b80330e4a 0x75c29d8bc3086a) (w 0x5f403b833d0556 0x9c4d387530e5a 0x29407f84c101be 0x11c315806b00da)) (q (w 0x5ec14c8351002e 0xbc1b180210a02 0xa429181c88053 0x1f3a014c047002e) (w 0x1d4c56e872d01ea 0xd44010879b0067 0x10aa035c02f06c6 0x1b4240855d019a)))))) (q (q (q (q (q (w 0x122066c07104ae 0x19cc6a887e70a1e 0x12657c80771366 0xbc1a883630065) (w 0x1b465f40778042 0x2545a38257019a 0xd440238021199e 0x27403a802906c6)) (q (w 0x18dc01786b30bfe 0x5c03b803f00d6 0x25405280dc812b 0x5c0108077007e) (w 0xbc1b1817b06a2 0x19cc4f3806880ef 0xb3c0fe406983ae 0x1d40148017099a))) (q (q (w 0x1ae03b806b0bfe 0x1dc03580c5030d 0xa4017836302f6 0x7f426680c480d7) (w 0x1de35c869903e6 0x1f3c01f825b1641 0xcc37487530e5a 0x118c31a80770042)) (q (w 0xd8c014807500d6 0x5c017835102f6 0x1d60b5808880d7 0x5c010803f01b9) (w 0xbc1b1817b06a2 0x1de02f80dc807f 0x1da044c55d01cd 0x5ec1a880210792)))) (q (q (q (w 0x1de035802f06c6 0x1fbc3968a630801 0x25601783630532 0x17c04ec06911fd) (w 0xbc1b1829906a2 0x5c044815d00d6 0xfc41fb80f880bf 0x57404a8672819b)) (q (w 0x1dc02f83f3013e 0x17e01480170112 0x17c23f848100ed 0x37406b804880bf) (w 0x1d431e8481007e 0x8402f816b02c6 0xd8c0bd8351008e 0xa634c8029005e))) (q (q (w 0xfe059837f0145 0x1a447780fb11d9 0x29403181db0096 0x372024c02101ba) (w 0x8402480af00a6 0x12c071809c8093 0x33403181db015e 0x1904038803f0092)) (q (w 0x107c01480870346 0xa641a880170042 0x1ac017836302f6 0x17e40ab8cbe8053) (w 0x84019403f8d66 0x12607b82488067 0x12401f8acd0065 0xd8c03586390052))))) (q (q (q (q (w 0x5e00b802f06a2 0xa602080730491 0x57c0cf402f802e 0x5dc03840338272) (w 0x1cc0ce403f8312 0x12e00c872c8093 0x3592029c139036d 0x8540d9405f87b6)) (q (w 0x3a031c5510386 0x60c0b440018002 0x99c00740698966 0x7b405e838880d7) (w 0x89c1a04075857a 0x25c42de898480ef 0x48c1a140879b82 0x65c03b4089830a))) (q (q (w 0x62c04440779b2e 0x97417840899b2e 0x27613982dc812b 0x662051c29b007d) (w 0x2961d983b5050e 0x352057c1a100e1 0x9940c881a102a2 0x34b410d805e8167)) (q (w 0x17e2a88063042a 0x18e13282770149 0xeca05ec13f0339 0xc0c1d8407f80fe) (w 0x6240a840cd851e 0x4ec12140d5876a 0x35e0388227067e 0x6840c8807b02a2)))) (q (q (q (w 0x6840c880d680f7 0x4f418380b281af 0x37e18e80ea81bb 0x98a071c141020d) (w 0x65c0ba40e7863a 0xdec4b840eb9b2e 0xd4c0a740f582ba 0x14e6cb805281ef)) (q (w 0x22d207cc5c301e9 0x3ee07c80f50b82 0x3e407d80150185 0x271200acaef01ea) (w 0x3cc1a985bf0192 0x3d602380c281e7 0xd2207cc5bf004d 0x365c0298141012a))) (q (q (w 0x5740e740958272 0xa4a07fc5c301f7 0xc5408b40418082 0x22403b8070820f) (w 0x3d43e74077830a 0x540ee87ce8113 0x45e14287ce802b 0x1a1c40085a90105)) (q (w 0x245441a892d04f2 0x2be407a80148107 0x22aa00acaef0056 0x16fc4e241239aa6) (w 0x84150886a8277 0x55e01080f70426 0xa44e2415d8f9e 0x5a601081ce82c7))))))) (q (q (q (q (q (q (w 0x57656e85c302b9 0xa20b5c13d076d 0x169c0d740298b52 0x5743e7828502db) (w 0xa44b84015802a 0x540aec5bb0053 0x5d60328cbe802b 0x1aec69d85d90569)) (q (w 0x60e06187ce82ef 0x6f2024c0850091 0x8449040858042 0x26c4f641859246) (w 0x3fc56e409b8162 0x1a1c04d8b408163 0x3be07789448137 0x61e3e78d0b1229))) (q (q (w 0x63c08880d903ed 0x13426b8187040e 0xf43e785bd122a 0x27c094895281b3) (w 0x7844fe808f009e 0x284c1548bad16ba 0xacc3c78d7f0fee 0x17a4168880114c6)) (q (w 0x1f3c19080d90642 0x1ba408287ce809f 0x64396804f011f 0x33bc01e8186809f) (w 0x9ac4008a63011e 0x13c28981810d62 0x5400c872d0bd2 0x169c2de8aef0162)))) (q (q (q (w 0xf62dd8aef0402 0xf4014c029022d 0x59c09a403d801e 0x23e5b886ba809f) (w 0x36667d8c63041d 0x2d543c981f10939 0x2c406c83a68223 0x1f3c67d8c6281b3)) (q (w 0x4d62d481168253 0x3644b888c90082 0x2bba01ec0b1007a 0x44a020c1d70a9a) (w 0x31c02684d70336 0x261c04f80f1057a 0xc846ad8a89124a 0x298c02b40c78f9e))) (q (q (w 0x13426b88010226 0x17ac492891505a2 0xcc202bc3210b7a 0x36c15e8141009e) (w 0x365c063816f00ae 0x75c13d85eb0c56 0x1f3c19085bd19f6 0x5140908924809f)) (q (w 0x75c02787530b4e 0x2bbc01580110f9e 0xf439680410dd2 0xcc2027c0b1002a) (w 0x15c15e81410b4e 0x9ec2f580c702de 0xc842de8cfb03ae 0x2bbc01586e90022))))) (q (q (q (q (w 0x5439680410f9e 0xf402782710162 0x13e2d381048023 0x218c2de821f10d9) (w 0x1043e78011009e 0xf4058872d0056 0x1f402c401195de 0x10600880b10f9e)) (q (w 0x10443f8b5f05a1 0x17ac00a86e90016 0x2e577803d04f6 0x154453f8cfb0295) (w 0x2c40fc8ac70f9e 0x2bbc10080110016 0x1a1c128400b822e 0x344c0a38b9a8023))) (q (q (w 0x10606084cd0932 0x1cb2027c1ef0ce5 0x38c49e405782ca 0x249418480e9023a) (w 0x75c02785a900ae 0x1434602404f8e5a 0x2742e0808280af 0x2bbc02780b9062a)) (q (w 0xb7c058803d0016 0x51c67a8b9a80b3 0x13340b7810f0022 0xb7c02c804d0182) (w 0xc5402b86e90bea 0x2c577804f0172 0x460588015007a 0x4402083470015)))) (q (q (q (w 0x2e402b86e914fe 0xf4005804f062a 0x86400780b1002a 0x2e00a800b15de) (w 0x2be4008c1290161 0xf6577802b8056 0x17fc2fc81270221 0x36146ba8b710d72)) (q (w 0xf40058015000e 0x2c41d5803d0186 0x1e1078aef0016 0xaa005c73b0261) (w 0x2bbc00a80071bfe 0x153c0408566800f 0xae38287b5008a 0x5ec1da80a30389))) (q (q (w 0xed201ec1b50636 0x33ec0e6404182f6 0x33ec52a4045918a 0x15e2d38116809f) (w 0x2ba027c04f000d 0x3ac1db819f02c2 0x1666cb813f0382 0x28203ec1430f9d)) (q (w 0x67c1da83b302c2 0x365c09f81c1017a 0x1f603e80068103 0x16b403e85a705a5) (w 0x68401f40838b52 0x6fc04ec3b30776 0xfc0c883b48147 0xc3c051829b00ce)))))) (q (q (q (q (q (w 0x6aa051cadd037e 0x5dc64381890546 0x231418f83b50d7a 0x540da817b007a) (w 0x1c0178b7100e6 0xc7c462403d8106 0x71c45d40b18636 0x23140228ad1116a)) (q (w 0x1cb400a82ab0252 0x28201ec007007a 0x25c05e83b504de 0x1d4c09f800d06a2) (w 0x2dc403980b1007a 0x360418007005e 0xf6003831d0f9d 0x19c01f81910081))) (q (q (w 0x5ec01e809d0536 0x2b4127403d800e 0x6ac0ce81890b7a 0x2314047817702b6) (w 0x1cc00a817b007a 0x1c017897116e2 0x5cc2b7403d8106 0x24d402a802b04fa)) (q (w 0x2f2420783d7019e 0x5f428781c7003a 0x1d9450982a90152 0x1f143d5801316d6) (w 0x22ea009c2810eda 0x22ac00988bd0782 0x5440b88b1060e 0x1c04181af10ba)))) (q (q (q (w 0x3401e87cf0cee 0x36396808300e6 0x3dc67c80e11175 0x1c010831f10ba) (w 0x1b840a74013802a 0x1d4a00ec021000e 0x231c0098081028a 0x1c03e88c505a6)) (q (w 0x1cb40eb808300e6 0x45404a402b801a 0x4dc3a988ab054e 0x8ec357802d0596) (w 0x20040be80a914c6 0x144c04c885d0026 0xb4c463801d0bd6 0x34015807d118a))) (q (q (w 0x1cb40eb8083002a 0x20c017813b001b 0x1dac07b4013800e 0x6ac0ce81890546) (w 0x5ec00986bd02ee 0x1c00a8b71005e 0x340fc808300e6 0x8437080f68027)) (q (w 0xae0fc80070f9e 0x16fc0b1402d801a 0xd4c07089a4807b 0x8401389c719f2) (w 0x4c016803d0b7e 0x54041872d001a 0xdc3b589b08027 0x16fc010802701a2))))) (q (q (q (q (w 0x1cb4009800d002a 0x30a006c0110f9e 0x20c0038011805e 0x360ae800c8027) (w 0x23fa016c191015d 0x1f3a01bc0cb017e 0x3456e80830446 0x16fc014400d82ba)) (q (w 0x272006c00d0053 0x2b7414787cf063a 0xf6003800d027a 0x1714508820b0edd) (w 0x1c2d687cf01ba 0x10601e81f9001a 0x5d2008c5a90021 0x4c0074045827e))) (q (q (w 0x69c01f40418082 0x2c456e82b90586 0x2ea202ac00d000e 0x248a033c0b5041a) (w 0x1c0068153009e 0x19c02789a680fb 0x762027c05500fa 0x13c1cf802f0b7e)) (q (w 0x1c020872d00aa 0x290c3e7404f8026 0x1fa02acadd00e6 0x5640198049060e) (w 0x152019c15f0f9e 0x1843c1404980ae 0x154693812280ab 0x1d4c59c87651426)))) (q (q (q (w 0x4bc279819f027e 0x4ec04782af0d7a 0x3414c8b71002a 0x1cc0e981f91796) (w 0xcc00385ad005e 0x1c14c8b710b5a 0x1043968049001a 0x4e009804f000e)) (q (w 0x231a019c1431395 0x1c4e58033010a 0x60a009c01302ba 0x2dc435d88c915a2) (w 0xce00680070532 0x5e418e80450585 0x10667d829916e2 0x10456e81d30591))) (q (q (w 0x1746c88a11054e 0x2a4093810919f6 0xa6462c80230e5a 0x60c5b8812b00ca) (w 0x23240198af9018a 0x2dc414c812b0d76 0x3c0068007002a 0x30c00c40138026)) (q (w 0x4c007800d0232 0x4942ed80b68027 0xfc08d808b011a 0x9fc10183bb027e) (w 0x352011c28f061e 0x21f2019c09d036a 0x106058885d063a 0xcc04e828f10b9)))))))) (q (q (q (q (q (q (q (w 0xc6c56e4033827a 0x68403b4045800e 0x4f402c803b0ca6 0x4f406b403b827e) (w 0x11457c4049827e 0xce00680070066 0xd401882171309 0x8414b82d3004a)) (q (w 0x19f44c240258c56 0xa3c2de8ac9168e 0x2312012c02512e2 0x340038025003a) (w 0x6543a9401d8026 0x760068007003a 0x9c2de8b2510d9 0x1c020801d10fa))) (q (q (w 0x2b444b280ba803b 0x2312012c0070f9e 0x1c08b802515a6 0x339443e401d803a) (w 0x1c3968041003a 0x3e200ec15d0066 0x742e1801d0056 0x4f414b809c803b)) (q (w 0xae18387ce804b 0x4f40c481510139 0x6440a883b28063 0xc609e8031076a) (w 0x1ba42d680e101ed 0x543e780211832 0x7401e81f90026 0x4e414b80588067)))) (q (q (q (w 0x1d4c1428329138a 0x1c00e80e50066 0x16fc01e81f9001a 0x340038031007a) (w 0x205c18180088063 0xd60bf809a8067 0x22b402d806f13c1 0x4f41db813f007e)) (q (w 0xec3a9403d852e 0xee14b867101ca 0xec18180531159 0x6440d0807102aa) (w 0x25c40198035007a 0x1fbc53187e51426 0xce33987e71456 0xa5c49c82bd00ed))) (q (q (w 0x57c0b54035852a 0x1643a9403b806a 0x12449c403d8272 0x2d0401a803b007a) (w 0xcc0fc81d30652 0x1fbc531867101ca 0x1c00685bb0ce6 0x54009801d0062)) (q (w 0xcc01280c28067 0x9600680070062 0x22aa018ccb9022d 0xa2c1a14033863a) (w 0x1d4c1538d97027e 0x4dc08a8291058e 0x1ac44008a630476 0x5f428980310bd2))))) (q (q (q (q (w 0x3400980250152 0x1cb400e8015000e 0x960068019003b 0x72018c30f15b9) (w 0x22b201ac0070146 0x8c1d9813f0352 0x30c018827f052e 0x4c00a8025006a)) (q (w 0x1e003800d003a 0xe07e84fb0005 0x1ac003c029000d 0x6b40018042801b) (w 0x4e02880068007 0x3a00ac0750059 0x1c0068135002e 0x340098116801b))) (q (q (w 0x27e43e28708801b 0x1fbc3f387ed0dfe 0x2ac0be850f0ce6 0x261c0c689b48027) (w 0x360068970803b 0x160d282150009 0x21aa011c7f91679 0xac0194025897e)) (q (w 0xb62d3800c8053 0x22f2018c1bb0201 0x2bbc01681af004a 0x16fc3e780070036) (w 0x6bc07b4025801a 0x19f2016c62b0b4e 0xb400640339b12 0x94003801b15de)))) (q (q (q (w 0x18ac061401b8f9e 0x2612006c00d0036 0x134005401b805a 0x17a40ef80068017) (w 0x6ba012c7cf050a 0x1c10e8aef00ae 0x72016cadd0f9e 0x8742d480ef005e)) (q (w 0x123c57c401d800e 0x25c42e082a9003a 0x16a4096401d805a 0xbe4a2890f009a) (w 0x245400b800b0585 0xbc18d8079124a 0x2ca005c00d000e 0x4c09e8b210606))) (q (q (w 0x25c40058aef15f2 0x1c10e8adf005a 0xb42e0801d001a 0x3401c400b95ba) (w 0x2e0058971001e 0x4e61581b90949 0x1a005c00b0dd1 0xb4005801797e6)) (q (w 0xbe0f5872c803b 0xd63e7866303f5 0x343a98503003d 0x1cb45098009000e) (w 0x7c0d887ce803f 0x7fc3fb880114c6 0xd400680a7000e 0x3407a8aef0032)))))) (q (q (q (q (q (w 0xe61338006803f 0x1f3a01dc16d1395 0xa6418b864f01be 0x7c07a8aef0076) (w 0x7e10080a7001a 0x7c31580d3010d 0x39c044401f814e 0x3d413a401f803e)) (q (w 0x7e56e8007003e 0x69402f403b8b86 0x7a01ec00d04fe 0x16fc00f403f86a6) (w 0x10e00680188083 0x38406580bf1365 0x6140258c9303a2 0x7c0068041004e))) (q (q (w 0xec01a803f0076 0x3846498184804f 0x1cb402089c502b2 0x1409e81a5007a) (w 0x3401d803f004e 0x2b443e74005803e 0x2b4401d87ce803f 0xec13a4005800a)) (q (w 0x2c82002c007000a 0xc74019402780c6 0x9a019c8c71396 0x9e14c87cf0052) (w 0x6c06480311365 0x25c401385a70b7a 0x340258033008e 0x1c002821d15de)))) (q (q (q (w 0x3d4021402781ea 0xa442f481168053 0x1464014872d016a 0x3ca013c0f5004e) (w 0x1d4c01381f9008e 0x6c456e402781ea 0x3d4577800d0f9e 0xa60038005043a)) (q (w 0xa3405280910205 0x12c160828b0652 0xc40648a108063 0x17140fc82df0b5a) (w 0x87457780270052 0x3407a8007000a 0x2c8418380628053 0x9c14580290f9e))) (q (q (w 0x87407a8aef001a 0xeea013c007000a 0x2240ab828f063a 0x2bbc01381a5027a) (w 0x340038005043a 0x9c08f8088804f 0x1c002821d15de 0x72002c0050dd2)) (q (w 0x1214002802d0b76 0x1f3c00b8004803b 0x5c0b4801c802f 0x12142df802c802f) (w 0x763e7802112e2 0x170c00540278b76 0x142428017004e 0x7c3744017803a))))) (q (q (q (q (w 0x5c374401d802e 0x11f40368012803f 0x141e4876f096e 0x379c12c4013800e) (w 0x2be400f8d750026 0x4c2d4801c8027 0xc7445a401395f2 0x1400380031552)) (q (w 0x31e2001c00d027a 0xc45e897d063a 0x19ea001c83f0b7a 0x7641f84950216) (w 0xc00e82110edd 0xe006813d00f6 0x29dc53180090125 0x1fdc4008a130ae6))) (q (q (w 0x1f3c001875313da 0x6439680070bd2 0x45c006801f01f6 0xe0078b21004a) (w 0x2ffa004c023000d 0x2c8415480090b16 0x665fd80068013 0x23da00ec02f15b9)) (q (w 0x27c2a880ed006e 0x17043648565003a 0x29dc340800d0032 0x19cc3f786ff0fca) (w 0x170c0048007000a 0x7c00785a90026 0x5406640038006 0x26181813d06ee)))) (q (q (q (w 0xc006825f0e59 0x340048752802b 0xc0a68add01ca 0x170c00980150ce6) (w 0x357c07b4009801e 0xac0a486630042 0x2400187cf005a 0x3ea001c00900ae)) (q (w 0x892001c0030012 0x361409940098cc6 0x34005801392e2 0x16ec005c6a7000a) (w 0x26ca00ac5c30006 0x6c07088c500d2 0x7c00585a70b7a 0x7a005c003002a))) (q (q (w 0x2a009c00d0026 0xe00180130b7e 0x5400180dd0f9d 0x83c001c3bd001a) (w 0x1c00089508017 0x560018aee8027 0x16a400381930ce5 0x99c0018013002a)) (q (w 0x22c2009c003000e 0x4c00681070b86 0xc005800704ea 0xc24086895e801b) (w 0x22c415382a91222 0x3447985c302e2 0x2504000800b1aea 0x9d400983c3078a))))))) (q (q (q (w 0x5c00380030dd2 0x1428980188003 0x44000c00f0002 0xc01c80008007) (w 0x1dba001c7cf0003 0x2b441e481091932 0xc003800104ea 0x2b72001c0170dd2)) (q (w 0x413a87cf0012 0x132c7084005800e 0xa1433180050cf2 0x1c13a87cf0056) (w 0x1ba400180ff0002 0x2e 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h43 h44 h50 h52 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296096 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,(R u1 Z3 1),(R u1 Z3 1)⟩,Z976,(R Z1868 u116 116),Z2794⟩,⟨⟨(R u7 Z341 7),Z3959,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1202,(R u121 Z2102 121),(R u57 Z3106 57)⟩,⟨⟨Z584,Z4027,Z584,Z584⟩,Z1424,Z2329,Z3341⟩,⟨⟨Z774,Z4109,Z774,Z774⟩,Z1585,(R u57 (R u50 Z2490 50) 57),Z3596⟩⟩,⟨⟨⟨Z88,Z3904,Z88,Z88⟩,Z1032,(R u101 (R Z1904 u69 69) 101),Z2841⟩,⟨⟨Z443,Z3977,Z443,Z443⟩,Z1228,Z2197,(R u121 Z3144 121)⟩,⟨⟨(R Z625 u5 5),Z4046,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1440,Z2359,Z3427⟩,⟨⟨Z798,(R Z4132 u43 43),Z798,Z798⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R Z2644 u113 113) u116 116),Z3690⟩⟩,⟨⟨⟨Z159,(R Z3923 u43 43),Z159,Z159⟩,Z1105,(R u37 (R u7 Z1971 7) 37),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z482,Z3994,Z482,Z482⟩,Z1288,Z2258,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z687,Z4065,Z687,Z687⟩,Z1495,Z2378,Z3472⟩,⟨⟨(R u1 Z830 1),Z4159,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u37 (R u1 Z1672 1) 37),(R u52 (R u50 Z2661 50) 52),Z3759⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3942,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1171 71),Z2048,(R u121 Z3028 121)⟩,⟨⟨(R Z541 u73 73),Z4010,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1355,Z2274,Z3317⟩,⟨⟨(R u71 Z740 71),(R Z4088 u43 43),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1538,Z2432,Z3548⟩,⟨Z926,Z1799,Z2755,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z991 u28 28),(R u37 Z1880 37),Z2806⟩,⟨⟨Z360,Z3963,Z360,Z360⟩,Z1213,Z2126,(R u57 Z3116 57)⟩,⟨⟨Z593,Z4032,Z593,Z593⟩,Z1428,Z2336,Z3359⟩,⟨⟨Z778,Z4113,Z778,Z778⟩,Z1590,(R u50 Z2548 50),Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1058,(R u37 Z1911 37),Z2856⟩,⟨⟨Z452,Z3981,Z452,Z452⟩,(R u57 Z1239 57),Z2219,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4051,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1444,Z2366,Z3437⟩,⟨⟨Z802,Z4138,Z802,Z802⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u52 (R u50 Z2649 50) 52),Z3710⟩⟩,⟨⟨⟨Z185,Z3929,Z185,Z185⟩,(R Z1128 u82 82),(R u101 (R u71 Z1997 71) 101),(R u57 Z2926 57)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3998,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R (R Z1312 u28 28) u58 58),Z2262,(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨Z696,Z4072,Z696,Z696⟩,Z1499,Z2382,Z3503⟩,⟨⟨(R u50 Z873 50),Z4164,(R u50 Z873 50),(R u50 Z873 50)⟩,(R u101 (R u65 Z1698 65) 101),(R u52 Z2666 52),Z3764⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3946,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1177,Z2054,(R u121 Z3038 121)⟩,⟨⟨Z548,Z4015,Z548,Z548⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u37 Z2290 37),Z3322⟩,⟨⟨(R u71 Z748 71),Z4094,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1542,(R (R Z2458 u44 44) u64 64),Z3566⟩,⟨Z938,Z1818,(R u50 Z2764 50),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3896,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1019 u82 82) u116 116),(R u37 (R Z1888 u5 5) 37),Z2817⟩,⟨⟨(R u71 Z368 71),Z3967,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1220,(R Z2142 u58 58),(R u57 Z3124 57)⟩,⟨⟨Z597,Z4036,Z597,Z597⟩,Z1432,Z2343,Z3386⟩,⟨⟨Z787,(R Z4117 u43 43),Z787,Z787⟩,Z1595,Z2594,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3913,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1076,(R u101 Z1934 101),Z2863⟩,⟨⟨Z456,Z3985,Z456,Z456⟩,(R u57 Z1248 57),Z2250,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z654,Z4055,Z654,Z654⟩,(R (R Z1468 u30 30) u31 31),Z2370,Z3446⟩,⟨⟨Z807,(R Z4143 u43 43),Z807,Z807⟩,Z1653,(R u52 Z2653 52),Z3743⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3933,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u7 Z1141 7),Z2022,(R u121 Z2937 121)⟩,⟨⟨Z514,Z4002,Z514,Z514⟩,Z1320,Z2266,Z3256⟩,⟨⟨Z704,Z4077,Z704,Z704⟩,Z1530,(R Z2408 u43 43),Z3519⟩,⟨Z878,(R u50 Z1726 50),(R u37 Z2706 37),Z3820⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3950,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1191,Z2059,Z3052⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4019,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1389,Z2299,Z3327⟩,⟨⟨Z759,Z4098,Z759,Z759⟩,Z1546,Z2465,Z3572⟩,⟨Z952,Z1845,Z2769,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3900,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1023,(R u101 Z1895 101),Z2833⟩,⟨⟨(R u1 Z392 1),(R Z3972 u43 43),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1224,(R Z2166 u122 122),(R u121 Z3137 121)⟩,⟨⟨Z605,Z4041,Z605,Z605⟩,Z1436,Z2348,Z3412⟩,⟨⟨Z794,Z4125,Z794,Z794⟩,Z1603,Z2639,Z3665⟩⟩,⟨⟨⟨Z154,Z3919,Z154,Z154⟩,Z1088,(R u101 Z1938 101),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z461,Z3989,Z461,Z461⟩,(R u121 Z1265 121),Z2254,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z678 u30 30),Z4061,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1473 u31 31),Z2374,Z3455⟩,⟨⟨(R u1 Z814 1),Z4149,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1657 u128 128),(R u52 Z2657 52),Z3754⟩⟩,⟨⟨⟨Z267,Z3938,Z267,Z267⟩,(R u71 Z1163 71),Z2029,(R u121 Z2944 121)⟩,⟨⟨Z526,Z4006,Z526,Z526⟩,(R (R Z1338 u82 82) u122 122),Z2270,(R Z3260 u128 128)⟩,⟨⟨(R u7 Z716 7),Z4084,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1534,Z2418,Z3528⟩,⟨(R u50 Z884 50),Z1749,(R u101 Z2729 101),Z3825⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3955,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1196,(R u57 Z2070 57),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z577,Z4023,Z577,Z577⟩,Z1393,(R u101 Z2311 101),Z3334⟩,⟨⟨Z769,Z4103,Z769,Z769⟩,Z1581,(R Z2484 u128 128),Z3579⟩,⟨Z970,Z1851,Z2781,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u52 Z977 52),(R Z1869 u116 116),Z2795⟩,⟨⟨(R u7 Z342 7),Z3960,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1205,(R Z2112 u73 73),(R u57 Z3110 57)⟩,⟨⟨Z585,Z4029,Z585,Z585⟩,Z1425,Z2330,Z3351⟩,⟨⟨Z775,Z4110,Z775,Z775⟩,Z1586,(R u57 (R u50 Z2493 50) 57),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3905,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1046 u5 5),(R u37 Z1906 37),Z2843⟩,⟨⟨Z444,Z3978,Z444,Z444⟩,Z1231,Z2201,(R u121 Z3149 121)⟩,⟨⟨Z628,Z4047,Z628,Z628⟩,Z1441,Z2361,Z3432⟩,⟨⟨Z799,Z4135,Z799,Z799⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z2645 u116 116),Z3696⟩⟩,⟨⟨⟨Z161,(R Z3924 u43 43),Z161,Z161⟩,(R Z1123 u82 82),(R u37 (R u7 Z1973 7) 37),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z485,Z3995,Z485,Z485⟩,(R (R Z1309 u28 28) u30 30),Z2259,Z3211⟩,⟨⟨Z690,Z4066,Z690,Z690⟩,Z1496,Z2379,Z3475⟩,⟨⟨Z865,Z4160,Z865,Z865⟩,(R u37 (R u1 Z1677 1) 37),(R u52 (R u50 Z2662 50) 52),Z3760⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3943,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1172 71),Z2049,(R u121 Z3029 121)⟩,⟨⟨(R Z545 u73 73),Z4012,(R Z545 u73 73),(R Z545 u73 73)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2275,Z3319⟩,⟨⟨(R u71 Z742 71),Z4089,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1539,Z2435,Z3551⟩,⟨Z928,Z1813,(R u50 Z2758 50),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1013,(R u37 Z1882 37),Z2808⟩,⟨⟨(R u71 Z362 71),Z3964,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1215,(R (R Z2138 u44 44) u58 58),(R u57 Z3117 57)⟩,⟨⟨Z594,Z4033,Z594,Z594⟩,Z1429,Z2340,Z3382⟩,⟨⟨Z780,Z4114,Z780,Z780⟩,Z1591,(R u52 (R u50 Z2554 50) 52),Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3910,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1072 u69 69) u81 81),(R u37 Z1913 37),Z2859⟩,⟨⟨Z453,Z3982,Z453,Z453⟩,(R u57 Z1242 57),Z2220,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4052,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1446,Z2367,Z3439⟩,⟨⟨Z803,Z4139,Z803,Z803⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u52 (R u50 Z2650 50) 52),Z3713⟩⟩,⟨⟨⟨Z186,Z3930,Z186,Z186⟩,(R u7 Z1132 7),(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57)⟩,⟨⟨Z493,Z3999,Z493,Z493⟩,(R (R Z1313 u30 30) u58 58),Z2263,(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨Z699,Z4074,Z699,Z699⟩,Z1527,Z2385,Z3506⟩,⟨⟨Z875,Z4165,Z875,Z875⟩,(R u101 (R u65 Z1703 65) 101),(R u52 Z2667 52),Z3776⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3947,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,Z2055,(R u121 Z3039 121)⟩,⟨⟨Z551,Z4016,Z551,Z551⟩,Z1372,(R u37 Z2291 37),Z3323⟩,⟨⟨(R u71 Z749 71),Z4095,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1543,(R (R Z2460 u44 44) u64 64),Z3568⟩,⟨Z940,(R u52 Z1830 52),(R u50 Z2766 50),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3897,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1020 u82 82) u116 116),(R u101 Z1889 101),Z2821⟩,⟨⟨(R u71 Z369 71),Z3968,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1221,(R (R Z2143 u44 44) u58 58),Z3129⟩,⟨⟨Z598,Z4037,Z598,Z598⟩,Z1433,Z2345,Z3388⟩,⟨⟨Z788,Z4118,Z788,Z788⟩,Z1597,(R u52 Z2601 52),Z3645⟩⟩,⟨⟨⟨Z141,Z3914,Z141,Z141⟩,Z1077,(R u101 Z1935 101),(R u52 Z2866 52)⟩,⟨⟨Z457,Z3986,Z457,Z457⟩,(R u57 Z1250 57),Z2251,Z3193⟩,⟨⟨Z656,(R Z4057 u43 43),Z656,Z656⟩,(R (R Z1469 u30 30) u31 31),Z2371,Z3449⟩,⟨⟨Z808,(R Z4144 u43 43),Z808,Z808⟩,(R Z1654 u128 128),(R u52 Z2654 52),Z3746⟩⟩,⟨⟨⟨Z247,Z3934,Z247,Z247⟩,(R u7 Z1145 7),Z2025,(R u121 Z2938 121)⟩,⟨⟨(R Z515 u43 43),Z4003,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1326,Z2267,Z3257⟩,⟨⟨(R u7 Z707 7),Z4079,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1531,Z2411,Z3522⟩,⟨(R u50 Z879 50),Z1727,(R u37 Z2710 37),Z3822⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3951,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1193,Z2060,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4020,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1390,(R u101 Z2304 101),Z3328⟩,⟨⟨Z761,Z4099,Z761,Z761⟩,Z1547,Z2472,Z3574⟩,⟨Z961,Z1846,(R u50 Z2770 50),Z3867⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3901,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1025,(R u101 Z1898 101),Z2834⟩,⟨⟨(R u1 Z396 1),Z3973,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1225,(R Z2167 u122 122),(R u121 Z3138 121)⟩,⟨⟨Z609,(R Z4042 u43 43),Z609,Z609⟩,Z1437,Z2353,Z3413⟩,⟨⟨Z795,Z4126,Z795,Z795⟩,Z1604,(R (R Z2641 u113 113) u116 116),Z3666⟩⟩,⟨⟨⟨Z155,Z3920,Z155,Z155⟩,(R Z1097 u30 30),(R u101 Z1939 101),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z462,Z3990,Z462,Z462⟩,(R u121 Z1268 121),Z2255,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z680,Z4062,Z680,Z680⟩,Z1476,Z2375,Z3456⟩,⟨⟨(R u1 Z817 1),Z4150,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1658 u128 128),(R u52 (R u50 Z2658 50) 52),Z3756⟩⟩,⟨⟨⟨Z287,Z3939,Z287,Z287⟩,(R u71 Z1165 71),Z2031,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z529,Z4007,Z529,Z529⟩,(R (R Z1339 u82 82) u122 122),Z2271,(R Z3261 u128 128)⟩,⟨⟨(R u7 Z723 7),Z4085,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1535,Z2420,Z3530⟩,⟨Z917,(R (R Z1761 u66 66) u114 114),(R u101 Z2736 101),Z3830⟩⟩,⟨⟨⟨Z334,Z3956,Z334,Z334⟩,Z1197,(R u57 Z2074 57),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z579,Z4024,Z579,Z579⟩,Z1421,(R u101 Z2317 101),Z3335⟩,⟨⟨Z770,Z4105,Z770,Z770⟩,Z1582,(R Z2485 u128 128),Z3589⟩,⟨Z971,Z1857,Z2783,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,Z982,(R Z1870 u116 116),Z2799⟩,⟨⟨(R u7 Z343 7),Z3961,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1209,Z2117,(R u57 Z3111 57)⟩,⟨⟨Z588,Z4030,Z588,Z588⟩,Z1426,Z2332,Z3352⟩,⟨⟨Z776,Z4111,Z776,Z776⟩,Z1588,(R u57 Z2499 57),Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3906,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1049 u5 5),(R u37 Z1907 37),Z2850⟩,⟨⟨Z446,Z3979,Z446,Z446⟩,Z1232,Z2217,(R u121 Z3150 121)⟩,⟨⟨Z629,Z4048,Z629,Z629⟩,Z1442,Z2362,Z3433⟩,⟨⟨Z800,Z4136,Z800,Z800⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z2646 u113 113),Z3707⟩⟩,⟨⟨⟨Z164,Z3925,Z164,Z164⟩,(R Z1124 u82 82),(R u37 (R u7 Z1974 7) 37),(R u57 Z2924 57)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3996,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2260,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z691,Z4067,Z691,Z691⟩,Z1497,Z2380,Z3500⟩,⟨⟨Z866,Z4162,Z866,Z866⟩,(R u37 (R u1 Z1678 1) 37),(R u52 (R u50 Z2663 50) 52),Z3762⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3944,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1174 71),Z2051,(R u121 Z3036 121)⟩,⟨⟨Z546,Z4013,Z546,Z546⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u37 Z2278 37),Z3320⟩,⟨⟨(R u71 Z745 71),Z4090,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1540,Z2439,Z3563⟩,⟨Z932,Z1814,(R u50 Z2760 50),Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3886,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1017 u82 82),(R u37 Z1883 37),Z2811⟩,⟨⟨(R u71 Z365 71),Z3965,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1217,(R (R Z2140 u44 44) u58 58),(R u57 Z3118 57)⟩,⟨⟨Z595,Z4034,Z595,Z595⟩,Z1430,Z2341,Z3384⟩,⟨⟨Z782,Z4115,Z782,Z782⟩,Z1592,(R u50 Z2560 50),Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3911,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1074 u69 69) u81 81),(R u101 Z1932 101),(R u52 Z2860 52)⟩,⟨⟨Z454,Z3983,Z454,Z454⟩,(R u57 Z1244 57),Z2221,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4053,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1447,Z2368,Z3443⟩,⟨⟨Z804,(R Z4140 u43 43),Z804,Z804⟩,Z1633,(R u52 (R u50 Z2651 50) 52),Z3715⟩⟩,⟨⟨⟨Z187,Z3931,Z187,Z187⟩,(R u7 Z1135 7),(R u101 (R u71 Z2000 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z496,Z4000,Z496,Z496⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2264,Z3251⟩,⟨⟨Z701,Z4075,Z701,Z701⟩,Z1528,Z2392,Z3510⟩,⟨⟨Z876,Z4166,Z876,Z876⟩,Z1712,Z2700,Z3778⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3948,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1184,Z2056,(R u121 Z3040 121)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4017,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1373,(R u37 Z2294 37),Z3324⟩,⟨⟨(R u71 Z751 71),Z4096,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1544,(R (R Z2461 u44 44) u64 64),Z3569⟩,⟨Z948,Z1831,Z2767,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3898,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1021 u116 116),(R u101 Z1890 101),Z2824⟩,⟨⟨Z386,Z3969,Z386,Z386⟩,Z1222,Z2156,(R u121 Z3132 121)⟩,⟨⟨Z599,Z4038,Z599,Z599⟩,Z1434,Z2346,Z3390⟩,⟨⟨Z790,Z4122,Z790,Z790⟩,Z1598,(R u52 Z2604 52),Z3658⟩⟩,⟨⟨⟨Z152,Z3915,Z152,Z152⟩,Z1079,(R u101 Z1936 101),Z2888⟩,⟨⟨Z459,Z3987,Z459,Z459⟩,(R u57 Z1251 57),Z2252,Z3194⟩,⟨⟨(R Z673 u30 30),Z4058,(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R Z1470 u30 30) u31 31),Z2372,Z3452⟩,⟨⟨Z809,(R Z4145 u43 43),Z809,Z809⟩,(R Z1655 u128 128),(R u52 Z2655 52),Z3752⟩⟩,⟨⟨⟨Z261,Z3935,Z261,Z261⟩,(R u7 Z1148 7),Z2026,(R u121 Z2940 121)⟩,⟨⟨(R Z519 u43 43),Z4004,(R Z519 u43 43),(R Z519 u43 43)⟩,(R (R Z1336 u82 82) u122 122),Z2268,(R Z3258 u128 128)⟩,⟨⟨(R u7 Z710 7),Z4080,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1532,Z2414,Z3524⟩,⟨Z881,(R u50 Z1729 50),(R u37 Z2712 37),Z3823⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z3952 u43 43),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1194,Z2061,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z575,Z4021,Z575,Z575⟩,Z1391,(R u101 Z2307 101),Z3331⟩,⟨⟨Z764,Z4100,Z764,Z764⟩,Z1548,Z2474,Z3575⟩,⟨(R Z964 u81 81),Z1848,(R u50 Z2771 50),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3902,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1027,(R u101 Z1899 101),Z2837⟩,⟨⟨(R u1 Z398 1),Z3975,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1226,(R Z2168 u122 122),(R u121 Z3142 121)⟩,⟨⟨(R Z620 u5 5),Z4043,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1438,Z2356,Z3424⟩,⟨⟨Z796,Z4128,Z796,Z796⟩,Z1605,(R (R Z2642 u113 113) u116 116),Z3670⟩⟩,⟨⟨⟨Z156,Z3921,Z156,Z156⟩,(R Z1098 u30 30),(R u101 Z1940 101),(R Z2908 u116 116)⟩,⟨⟨Z478,(R Z3991 u43 43),Z478,Z478⟩,(R u121 Z1274 121),Z2256,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z682,Z4063,Z682,Z682⟩,Z1487,Z2376,Z3458⟩,⟨⟨(R u1 Z821 1),Z4151,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1659,(R u52 (R u50 Z2659 50) 52),Z3757⟩⟩,⟨⟨⟨Z293,Z3940,Z293,Z293⟩,(R u71 Z1167 71),Z2034,(R u121 Z3026 121)⟩,⟨⟨Z538,Z4008,Z538,Z538⟩,(R (R Z1340 u82 82) u122 122),Z2272,(R Z3262 u128 128)⟩,⟨⟨(R u71 Z736 71),Z4086,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1536,Z2421,Z3531⟩,⟨Z919,(R (R Z1763 u66 66) u114 114),(R u101 Z2742 101),Z3833⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3957,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1199,(R u121 Z2093 121),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z582,Z4025,Z582,Z582⟩,Z1422,(R u101 Z2320 101),Z3337⟩,⟨⟨Z771,(R Z4106 u43 43),Z771,Z771⟩,Z1583,(R Z2486 u128 128),Z3591⟩,⟨Z973,(R Z1865 u116 116),Z2788,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u52 Z989 52),(R u37 Z1874 37),(R Z2802 u114 114)⟩,⟨⟨(R u7 Z344 7),Z3962,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1210,Z2124,(R u57 Z3112 57)⟩,⟨⟨Z589,Z4031,Z589,Z589⟩,Z1427,Z2335,Z3353⟩,⟨⟨Z777,Z4112,Z777,Z777⟩,Z1589,(R u57 Z2503 57),Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3907,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1051,(R u37 Z1910 37),Z2855⟩,⟨⟨Z450,Z3980,Z450,Z450⟩,Z1235,Z2218,Z3158⟩,⟨⟨Z635,Z4049,Z635,Z635⟩,Z1443,Z2365,Z3434⟩,⟨⟨Z801,Z4137,Z801,Z801⟩,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u52 (R u50 Z2648 50) 52),Z3708⟩⟩,⟨⟨⟨Z184,Z3926,Z184,Z184⟩,Z1126,(R u101 (R u71 Z1988 71) 101),(R u57 Z2925 57)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3997,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2261,(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨Z694,(R Z4071 u43 43),Z694,Z694⟩,Z1498,Z2381,Z3501⟩,⟨⟨Z869,Z4163,Z869,Z869⟩,(R u101 (R u65 Z1692 65) 101),(R u52 Z2665 52),Z3763⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3945,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1175 71),Z2052,(R u121 Z3037 121)⟩,⟨⟨Z547,Z4014,Z547,Z547⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2285 37),Z3321⟩,⟨⟨(R u71 Z746 71),Z4093,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1541,(R Z2457 u44 44),Z3564⟩,⟨Z935,Z1817,Z2762,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3895,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R (R Z1018 u82 82) u116 116),(R u37 Z1885 37),Z2815⟩,⟨⟨(R u71 Z366 71),Z3966,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1219,(R (R Z2141 u44 44) u58 58),(R u57 Z3123 57)⟩,⟨⟨Z596,Z4035,Z596,Z596⟩,Z1431,Z2342,Z3385⟩,⟨⟨Z785,(R Z4116 u43 43),Z785,Z785⟩,Z1594,(R (R u50 Z2566 50) u58 58),Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3912,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1075 u69 69) u81 81),(R u101 Z1933 101),Z2862⟩,⟨⟨Z455,Z3984,Z455,Z455⟩,(R u57 Z1245 57),Z2222,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z652,Z4054,Z652,Z652⟩,Z1467,Z2369,Z3445⟩,⟨⟨Z805,(R Z4142 u43 43),Z805,Z805⟩,Z1637,(R u52 Z2652 52),Z3733⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3932,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u7 Z1139 7),Z2011,(R u121 Z2935 121)⟩,⟨⟨Z499,Z4001,Z499,Z499⟩,Z1317,Z2265,Z3252⟩,⟨⟨Z702,Z4076,Z702,Z702⟩,Z1529,(R Z2404 u43 43),Z3515⟩,⟨⟨(R u50 Z877 50),Z4167,(R u50 Z877 50),(R u50 Z877 50)⟩,Z1723,(R u37 Z2703 37),Z3780⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3949,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1187,Z2057,(R u121 Z3041 121)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4018,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1388,(R u37 Z2296 37),Z3325⟩,⟨⟨Z758,Z4097,Z758,Z758⟩,Z1545,Z2462,Z3570⟩,⟨Z950,(R Z1840 u44 44),Z2768,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3899,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1022 u82 82) u116 116),(R u101 Z1891 101),Z2829⟩,⟨⟨(R u1 Z389 1),Z3971,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1223,(R Z2164 u122 122),(R u121 Z3136 121)⟩,⟨⟨Z602,Z4039,Z602,Z602⟩,Z1435,Z2347,Z3395⟩,⟨⟨Z791,Z4124,Z791,Z791⟩,Z1600,Z2607,Z3663⟩⟩,⟨⟨⟨Z153,Z3916,Z153,Z153⟩,Z1080,(R u101 Z1937 101),Z2889⟩,⟨⟨Z460,Z3988,Z460,Z460⟩,(R u57 Z1253 57),Z2253,Z3204⟩,⟨⟨(R Z675 u30 30),Z4060,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1472 u30 30),Z2373,Z3454⟩,⟨⟨Z810,Z4148,Z810,Z810⟩,(R Z1656 u128 128),(R u52 Z2656 52),Z3753⟩⟩,⟨⟨⟨Z264,Z3936,Z264,Z264⟩,(R u71 Z1161 71),Z2028,(R u121 Z2941 121)⟩,⟨⟨Z525,Z4005,Z525,Z525⟩,(R Z1337 u122 122),Z2269,(R Z3259 u128 128)⟩,⟨⟨(R u7 Z714 7),Z4083,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1533,Z2415,Z3527⟩,⟨(R u50 Z882 50),(R u50 Z1732 50),(R u37 Z2716 37),Z3824⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3953,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1195,Z2064,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨Z576,Z4022,Z576,Z576⟩,Z1392,(R u101 Z2310 101),Z3333⟩,⟨⟨Z768,Z4102,Z768,Z768⟩,Z1580,(R Z2482 u128 128),Z3578⟩,⟨(R Z969 u81 81),Z1849,Z2773,Z3873⟩⟩⟩,⟨⟨⟨⟨Z61,Z3903,Z61,Z61⟩,Z1028,(R u101 Z1901 101),Z2839⟩,⟨⟨Z440,Z3976,Z440,Z440⟩,Z1227,(R Z2169 u122 122),(R u121 Z3143 121)⟩,⟨⟨(R Z621 u5 5),Z4045,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1439,Z2358,Z3425⟩,⟨⟨Z797,Z4131,Z797,Z797⟩,Z1606,(R (R Z2643 u113 113) u116 116),Z3689⟩⟩,⟨⟨⟨Z158,Z3922,Z158,Z158⟩,(R Z1102 u30 30),(R u37 (R u7 Z1962 7) 37),(R Z2909 u128 128)⟩,⟨⟨Z479,Z3992,Z479,Z479⟩,(R (R Z1282 u73 73) u81 81),Z2257,(R Z3209 u122 122)⟩,⟨⟨Z685,Z4064,Z685,Z685⟩,Z1494,Z2377,Z3469⟩,⟨⟨(R u1 Z823 1),Z4158,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 (R u1 Z1666 1) 37),(R u52 (R u50 Z2660 50) 52),Z3758⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3941,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u71 Z1169 71),Z2035,(R u121 Z3027 121)⟩,⟨⟨(R Z540 u73 73),(R Z4009 u43 43),(R Z540 u73 73),(R Z540 u73 73)⟩,Z1341,Z2273,Z3263⟩,⟨⟨(R u71 Z739 71),(R Z4087 u43 43),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1537,Z2430,Z3545⟩,⟨Z922,(R Z1791 u43 43),Z2753,Z3835⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3958,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1200,(R u121 Z2096 121),Z3105⟩,⟨⟨Z583,(R Z4026 u43 43),Z583,Z583⟩,Z1423,Z2325,Z3339⟩,⟨⟨Z772,Z4107,Z772,Z772⟩,Z1584,(R Z2487 u128 128),Z3593⟩,⟨(R u52 Z974 52),(R Z1867 u116 116),Z2793,Z3878⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
