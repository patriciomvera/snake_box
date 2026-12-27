import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2296198 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (lf 6644080675) (lf 69823216705591) (lf 1007715)) (node (node (lf 9887797121270329483268) (lf 139648446742556) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 92919941079177) (lf 112163408068740) (lf 1153060609606779068)) (node (node (lf 10537345173) (lf 15435874383) (lf 10537345173) (lf 10537345173)) (lf 16040468655) (lf 52232641470487) (lf 3490073)) (node (lf 10478164982626875768844) (lf 105015777091751) (lf 15504007331) (lf 3195211))) (node (node (node (lf 4630585349) (lf 11543085063) (lf 4630585349) (lf 4630585349)) (lf 2751766563) (lf 140200686117023) (lf 8523800631)) (node (node (lf 1433745) (lf 11543273516) (lf 1433745) (lf 1433745)) (lf 32438747504683) (lf 1794255) (lf 1153061709118554302)) (node (lf 100615582834835) (lf 35737416605713) (lf 104576584825608357357961242) (lf 3326247)) (node (lf 4228128799) (lf 12416639129) (lf 1071984270166999238) (lf 3277149))) (node (node (node (lf 7231862348606289805445) (lf 15435874311) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 92370051022980) (lf 1441187619047604256) (lf 8389615723)) (node (node (lf 11879456909) (lf 138550679928886) (lf 11879456909) (lf 11879456909)) (lf 1417261) (lf 14832738445) (lf 3293443)) (node (lf 88520954929289) (lf 797232803100295312) (lf 12839492372788972978204) (lf 3424565)) (node (lf 14966841503) (lf 7010609527555859234970) (lf 16040943787) (lf 3506533))) (node (node (node (lf 2751668233) (lf 10201251864) (lf 2751668233) (lf 2751668233)) (lf 100617059377319) (lf 9445602264933327044768) (lf 9372081034554964132026)) (node (node (lf 14161207443) (lf 126456722931776) (lf 14161207443) (lf 14161207443)) (lf 8707709976289488486540) (lf 1728659) (lf 3162383)) (node (lf 50031738740763) (lf 12550824083) (lf 122610177917086) (lf 3375425)) (node (lf 87045020344130017658339344) (lf 864795044787617948) (lf 110621361574202983892762670) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 11208532131) (lf 69823216672799) (lf 811059)) (node (node (lf 95118293082253) (lf 105564391079976) (lf 95118293082253) (lf 95118293082253)) (lf 101716168335497) (lf 113263053914246) (lf 69827243663455)) (node (node (lf 1237015) (lf 17046683727) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 65427317907479) (lf 3277083)) (node (lf 121506572230805) (lf 100617327796375) (lf 23891558468) (lf 3342667))) (node (node (node (lf 4630683653) (lf 12482723847) (lf 4630683653) (lf 4630683653)) (lf 3020234789) (lf 140200551866543) (lf 13798732086115580952630)) (node (node (lf 1433759) (lf 11543429164) (lf 1433759) (lf 1433759)) (lf 10994520702001000833058) (lf 1925339) (lf 17249067261)) (node (lf 1253401) (lf 4362477609) (lf 14967070931) (lf 3457321)) (node (lf 4228112407) (lf 12416524441) (lf 1071983720075411622) (lf 3342687))) (node (node (node (lf 319495) (lf 17046683655) (lf 319495) (lf 319495)) (lf 30239321546787) (lf 106115691421857) (lf 8523833435)) (node (node (lf 7674638256168252833928) (lf 13087752250) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390292621) (lf 647239) (lf 3449251)) (node (lf 101715631349897) (lf 450611) (lf 16980353229) (lf 3359031)) (node (lf 35736342749209) (lf 9224218816401005428890) (lf 138554371817676) (lf 3424615))) (node (node (node (lf 92919001325701) (lf 92369446043676) (lf 92919001325701) (lf 92919001325701)) (lf 127005875364007) (lf 581699) (lf 208915598884956)) (node (node (lf 15944596496403) (lf 1597519) (lf 15944596496403) (lf 15944596496403)) (lf 3288719403) (lf 14832787653) (lf 3293455)) (node (lf 120407194837147) (lf 20669939732) (lf 193520355475488) (lf 3506497)) (node (lf 88521223381137) (lf 1564735) (lf 1144045712696983758) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 106115691405495) (lf 2056403)) (node (node (lf 112711552966797) (lf 13892911144) (lf 112711552966797) (lf 112711552966797)) (lf 128104984289417) (lf 22012280840) (lf 14093884496544902529118)) (node (node (lf 47830836387863) (lf 17046683734) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 12618104422856248573974) (lf 3490077)) (node (lf 8117288054694580748428) (lf 828762948696850582) (lf 1892455) (lf 3424599))) (node (node (node (lf 11074084997) (lf 1597447) (lf 11074084997) (lf 11074084997)) (lf 335909) (lf 7084410014100092207262) (lf 15638143161)) (node (node (lf 1187857) (lf 102266795671606) (lf 1187857) (lf 1187857)) (lf 102815948431523) (lf 5167947789) (lf 141304291885248)) (node (lf 18143619751945) (lf 97318524526761) (lf 1810525) (lf 3309867)) (node (lf 10805829783) (lf 11585104751532957909018) (lf 7449960547) (lf 3473761))) (node (node (node (lf 1368199) (lf 94568200896536) (lf 1368199) (lf 1368199)) (lf 56628540137507) (lf 141300197744817) (lf 16980599019)) (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (lf 130304007577765) (lf 1695943) (lf 3547567)) (node (lf 7969822190145161576596) (lf 3959873587) (lf 1135028616763637916) (lf 3506487)) (node (lf 2214830105) (lf 139101174472891) (lf 1957999) (lf 3359083))) (node (node (node (lf 756688309476966532) (lf 105563585773596) (lf 756688309476966532) (lf 756688309476966532)) (lf 1384489) (lf 1630403) (lf 141304224768221)) (node (node (lf 1946361877) (lf 15435874371) (lf 1946361877) (lf 1946361877)) (lf 7449468971) (lf 14564237461) (lf 3522835)) (node (lf 981871590655615122) (lf 1499191) (lf 1859683) (lf 3342663)) (node (lf 725166411895472272) (lf 69823350956091) (lf 24696963120) (lf 3342711)))) (node (node (node (node (lf 1089541) (lf 10469212167) (lf 1089541) (lf 1089541)) (lf 8338730055520019054755) (lf 106115691372719) (lf 1728691)) (node (node (lf 385031) (lf 139649252048936) (lf 385031) (lf 385031)) (lf 8560118005452542083208) (lf 1695949) (lf 14093884494345342271550)) (node (lf 47832446984211) (lf 4362477615) (lf 6241869907) (lf 3211559)) (node (lf 8117414157133615890572) (lf 106115288719513) (lf 13208400242012121219110) (lf 3359067))) (node (node (node (lf 13221601413) (lf 1105999) (lf 13221601413) (lf 13221601413)) (lf 303109) (lf 35738356162593) (lf 15571026104)) (node (node (lf 3288604689) (lf 12214460470) (lf 3288604689) (lf 3288604689)) (lf 129205167022243) (lf 14832738501) (lf 3227907)) (node (lf 1261025489527685128) (lf 97318390276241) (lf 8389369933) (lf 3457327)) (node (lf 12819095707) (lf 105015911276699) (lf 16040960235) (lf 3375461))) (node (node (node (lf 1677795333) (lf 10201096216) (lf 1677795333) (lf 1677795333)) (lf 88859811120685952352403462) (lf 7121298999747529801888) (lf 17114816731)) (node (node (lf 10403094675) (lf 13087801408) (lf 10403094675) (lf 10403094675)) (lf 130304812884109) (lf 1728595) (lf 3178765)) (node (lf 1269787) (lf 12550856883) (lf 8523604055) (lf 3440955)) (node (lf 35736342700049) (lf 106115557073053) (lf 8523735143) (lf 3342703))) (node (node (node (lf 24740957888517) (lf 13892812828) (lf 24740957888517) (lf 24740957888517)) (lf 1333091880732508196) (lf 630853) (lf 141304224653501)) (node (node (lf 86321931657363) (lf 17046683715) (lf 86321931657363) (lf 86321931657363)) (lf 91277957943850287122169894) (lf 118761350267028) (lf 3375385)) (node (lf 51129505521685) (lf 11437512784544503578662) (lf 7181492323) (lf 3457353)) (node (lf 864779649611399312) (lf 69823350956079) (lf 3014704) (lf 3375485))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506557) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2886000675) (lf 69823216705583) (lf 1007699)) (node (node (lf 9887797121271134789636) (lf 94569274638376) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 128104447402149) (lf 1630279) (lf 1139548160517701820)) (node (node (lf 10268876933) (lf 15436734566) (lf 10268876933) (lf 10268876933)) (lf 11745452199) (lf 47834326425623) (lf 3522841)) (node (lf 88521223397525) (lf 105015777091735) (lf 15772442787) (lf 3244363))) (node (node (node (lf 1409392645) (lf 11543830572) (lf 1409392645) (lf 1409392645)) (lf 3020202019) (lf 105015911309487) (lf 7986798679)) (node (node (lf 1695889) (lf 13087637548) (lf 1695889) (lf 1695889)) (lf 32438613270563) (lf 1925327) (lf 1153061709118423230)) (node (lf 100615985504407) (lf 4362477613) (lf 14967087323) (lf 3375401)) (node (lf 6375612447) (lf 106115288604825) (lf 1071984270166999206) (lf 3211615))) (node (node (node (lf 1105927) (lf 15436144742) (lf 1105927) (lf 1105927)) (lf 94569074278532) (lf 1441187619047604256) (lf 8389615707)) (node (node (lf 10805715081) (lf 139650191573046) (lf 10805715081) (lf 10805715081)) (lf 1351106279510458404) (lf 15906480269) (lf 3326211)) (node (lf 119307280507017) (lf 864788446912512144) (lf 16980353243) (lf 3473717)) (node (lf 1318945) (lf 9224227824150620029098) (lf 9224444023324234498218) (lf 3539301))) (node (node (node (lf 79790579942186610048679940) (lf 126454038577176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005338443943) (lf 9445602263833815416992) (lf 2072701)) (node (node (lf 14161240211) (lf 138551351017536) (lf 14161240211) (lf 14161240211)) (lf 8707709974640019669132) (lf 14698569875) (lf 3211535)) (node (lf 10404368998033204142098) (lf 837769598262853778) (lf 6376103969) (lf 3408193)) (node (lf 88521357631641) (lf 1135012671898730652) (lf 140203773485287) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (lf 11476967587) (lf 96111964126363120197550110) (lf 679987)) (node (node (lf 112711552868493) (lf 11274838056) (lf 112711552868493) (lf 112711552868493)) (lf 128104447402121) (lf 4765294601) (lf 69827243532351)) (node (node (lf 30238247673875) (lf 17047347326) (lf 30238247673875) (lf 30238247673875)) (lf 16040452263) (lf 12618104422856248672326) (lf 3375389)) (node (lf 121506572230797) (lf 105015642742935) (lf 23891558436) (lf 3539277))) (node (node (node (lf 78582687194285503361908741) (lf 12483354682) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 24741763391493) (lf 140200551866527) (lf 17248887001)) (node (node (lf 1695903) (lf 126455380754476) (lf 1695903) (lf 1695903)) (lf 10994736874783114616866) (lf 1053962173398220994) (lf 141304359002305)) (node (lf 18143619768341) (lf 3288670225) (lf 16846151899) (lf 3506473)) (node (lf 6375596055) (lf 864792845495894168) (lf 15638257833) (lf 3375457))) (node (node (node (lf 581639) (lf 17046757502) (lf 581639) (lf 581639)) (lf 30239724216359) (lf 141300197744829) (lf 8523833403)) (node (node (lf 1543675923) (lf 12482895930) (lf 1543675923) (lf 1543675923)) (lf 103915460059301) (lf 778319) (lf 3482023)) (node (lf 119307817394313) (lf 483379) (lf 14832738461) (lf 3408183)) (node (lf 2214846489) (lf 9224227823600260169882) (lf 138554371817644) (lf 3457383))) (node (node (node (lf 92919001391241) (lf 94568469331996) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 680003) (lf 208915598884956)) (node (node (lf 1677893651) (lf 1695939) (lf 1677893651) (lf 1677893651)) (lf 3288719399) (lf 14832787605) (lf 3326223)) (node (lf 102814874558611) (lf 169328146415636) (lf 193520355475488) (lf 3522881)) (node (lf 106113677893785) (lf 35738356244535) (lf 1076488969238724782) (lf 3424627)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 15235080355) (lf 106115691405487) (lf 2056371)) (node (node (lf 918820095555379332) (lf 11274993704) (lf 918820095555379332) (lf 918820095555379332)) (lf 6789194545579406164104) (lf 22012264456) (lf 14093884496544902529086)) (node (node (lf 47832447000599) (lf 138553901154406) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622125) (lf 1777817) (lf 3522845)) (node (lf 8117414157133615939732) (lf 855785096552431766) (lf 56631493189671) (lf 3473751))) (node (node (node (lf 13221568645) (lf 1105987) (lf 13221568645) (lf 13221568645)) (lf 2751766533) (lf 9371810785588751483038) (lf 17181769944)) (node (node (lf 1140957193) (lf 105565330604086) (lf 1140957193) (lf 1140957193)) (lf 129205167038635) (lf 1495245658989821964) (lf 3162371)) (node (lf 10330320810210796666888) (lf 106114751783085) (lf 8389369947) (lf 3440941)) (node (lf 12819112095) (lf 11585104749883086422042) (lf 8255299691) (lf 3490145))) (node (node (node (lf 1630343) (lf 100065759117336) (lf 1630343) (lf 1630343)) (lf 56628540203047) (lf 141300197744801) (lf 16980599003)) (node (node (lf 5570224147) (lf 138550948364346) (lf 5570224147) (lf 5570224147)) (lf 130304812916909) (lf 1827023) (lf 3383707)) (node (lf 7969822186296669536392) (lf 3691405347) (lf 1826911) (lf 3522871)) (node (lf 35736342732817) (lf 103916399599773) (lf 7449960551) (lf 3211631))) (node (node (node (lf 756688309946753158) (lf 10469531676) (lf 756688309946753158) (lf 756688309946753158)) (lf 26940786663461) (lf 1728707) (lf 141304224768189)) (node (node (lf 1677893637) (lf 15436636262) (lf 1677893637) (lf 1677893637)) (lf 4228243495) (lf 14832672917) (lf 3178773)) (node (lf 981886983952621714) (lf 34638307581975) (lf 843875) (lf 3375433)) (node (lf 864779649745649816) (lf 35738356211759) (lf 24696963120) (lf 3449251)))) (node (node (node (node (lf 872488965) (lf 10470088732) (lf 872488965) (lf 872488965)) (lf 1351717) (lf 106115691372703) (lf 137454121795762)) (node (node (lf 9961593105864873607174) (lf 100067101294636) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034123400) (lf 1679555) (lf 141304358887647)) (node (lf 47832447049751) (lf 35737416605737) (lf 6241869851) (lf 3227943)) (node (lf 1302559) (lf 12953526455) (lf 13208400238163494748198) (lf 3391835))) (node (node (node (lf 11074183301) (lf 1695879) (lf 11074183301) (lf 11074183301)) (lf 95119098552483) (lf 1441187619047604256) (lf 140753059381432)) (node (node (lf 10035244966473436856328) (lf 13893025846) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 1053937981860438178) (lf 15906480325) (lf 3252619)) (node (lf 1261025489527668744) (lf 106114751766673) (lf 6241755165) (lf 3178801)) (node (lf 14966579355) (lf 105015911211163) (lf 15906726115) (lf 3391845))) (node (node (node (lf 22541666230281) (lf 13087473688) (lf 22541666230281) (lf 22541666230281)) (lf 96218610196643) (lf 9445602264933595545776) (lf 17114816699)) (node (node (lf 12013707411) (lf 12885549120) (lf 12013707411) (lf 12013707411)) (lf 6936768500368374268044) (lf 6107619411) (lf 3195149)) (node (lf 32437673631771) (lf 12282388643) (lf 6376054815) (lf 3522875)) (node (lf 2214797329) (lf 139101174472877) (lf 7449927727) (lf 3375473))) (node (node (node (lf 42333143932933) (lf 10469687324) (lf 42333143932933) (lf 42333143932933)) (lf 1333088032240467976) (lf 565253) (lf 141304224522429)) (node (node (lf 10268876947) (lf 17047249022) (lf 10268876947) (lf 10268876947)) (lf 11879702699) (lf 120960373522580) (lf 3408153)) (node (lf 51129505521677) (lf 11437512784544503578646) (lf 6913024035) (lf 3490121)) (node (lf 1335331) (lf 69823350956063) (lf 1007735) (lf 3391869))))) (node (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (lf 6644097059) (lf 69823216705567) (lf 1007667)) (node (node (lf 86321394720901) (lf 100066832859176) (lf 86321394720901) (lf 86321394720901)) (lf 97318121824393) (lf 6912925767) (lf 1153060608667254972)) (node (node (lf 10537312389) (lf 16912449615) (lf 10537312389) (lf 10537312389)) (lf 12819226795) (lf 65427317907527) (lf 3195163)) (node (lf 88521223397517) (lf 105015642841255) (lf 1053968771877191842) (lf 3260747))) (node (node (node (lf 2483134469) (lf 12214255623) (lf 2483134469) (lf 2483134469)) (lf 3020202019) (lf 105015911309471) (lf 7986798647)) (node (node (lf 1302663) (lf 11543371820) (lf 1302663) (lf 1302663)) (lf 58826892337187) (lf 1794243) (lf 1153061708313116862)) (node (lf 711652314142883974) (lf 3288702993) (lf 16846135515) (lf 3408169)) (node (lf 2080595991) (lf 12953526441) (lf 1044962122311188646) (lf 3244383))) (node (node (node (lf 73735) (lf 16912449543) (lf 73735) (lf 73735)) (lf 94569275629700) (lf 175926222913568) (lf 8389615675)) (node (node (lf 11879456905) (lf 105565599039546) (lf 11879456905) (lf 11879456905)) (lf 1351106279510409228) (lf 8707854109071898083468) (lf 3350935)) (node (lf 88520954912905) (lf 864788446778294416) (lf 14832853149) (lf 3506485)) (node (lf 35736342749213) (lf 9224227824150620029082) (lf 139104127639725) (lf 3359079))) (node (node (node (lf 84122371432581) (lf 138548666662936) (lf 84122371432581) (lf 84122371432581)) (lf 127005875314855) (lf 1597507) (lf 208915598884956)) (node (node (lf 7748434236364146507923) (lf 139650862661696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488437388) (lf 14832836819) (lf 3244303)) (node (lf 10404369013426501148690) (lf 169328146415636) (lf 23623090268) (lf 3440961)) (node (lf 106113677910173) (lf 1135011022429847708) (lf 140203773485231) (lf 3506545)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 12013838499) (lf 96114251527134608856825886) (lf 13651140118577370775602)) (node (node (lf 95118293049477) (lf 13087604776) (lf 95118293049477) (lf 95118293049477)) (lf 128105521160357) (lf 22012280900) (lf 69826975227967)) (node (node (lf 47830433718291) (lf 15435874390) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 12618104422856248672278) (lf 3391773)) (node (lf 121508719763613) (lf 855785096552530086) (lf 195719646969892) (lf 3359063))) (node (node (node (lf 9463472261) (lf 12885426183) (lf 9463472261) (lf 9463472261)) (lf 3020234789) (lf 140200551833775) (lf 17248886969)) (node (node (lf 1695919) (lf 138550008840236) (lf 1695919) (lf 1695919)) (lf 10994736881380318601250) (lf 1679437) (lf 17249067201)) (node (lf 13745439023113) (lf 4362477585) (lf 14967070875) (lf 3522857)) (node (lf 6375858207) (lf 1531963) (lf 15638249640) (lf 3408225))) (node (node (node (lf 1122439) (lf 85772107743256) (lf 1122439) (lf 1122439)) (lf 56628540153895) (lf 106115691389105) (lf 8255135803)) (node (node (lf 1812111379) (lf 13893058618) (lf 1812111379) (lf 1812111379)) (lf 130303739125925) (lf 909391) (lf 3514795)) (node (lf 6789122479188201341064) (lf 417827) (lf 16980353181) (lf 3424567)) (node (lf 4362346527) (lf 106115557187757) (lf 130307833036972) (lf 3506535))) (node (node (node (lf 684626317392527492) (lf 100066027552796) (lf 684626317392527492) (lf 684626317392527492)) (lf 8486285992611741450374) (lf 811075) (lf 25502392412)) (node (node (lf 1946329107) (lf 704579) (lf 1946329107) (lf 1946329107)) (lf 4228259887) (lf 14832836805) (lf 3490065)) (node (lf 120409073885339) (lf 169328146415636) (lf 23623090208) (lf 3547567)) (node (lf 106113677893777) (lf 35738356244527) (lf 1144045712696787118) (lf 3506547)))) (node (node (node (node (lf 1597603) (lf 10200743943) (lf 1597603) (lf 1597603)) (lf 12013887651) (lf 106115691405471) (lf 1859795)) (node (node (lf 918828891648401540) (lf 126455112319016) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118009301034123428) (lf 876635) (lf 14093884496544902398014)) (node (node (lf 30238650327059) (lf 139653412798566) (lf 30238650327059) (lf 30238650327059)) (lf 35737416622121) (lf 1794139) (lf 3277089)) (node (lf 8117414157133615939724) (lf 855784546461073558) (lf 61029808136231) (lf 3490135))) (node (node (node (lf 10000375941) (lf 1597575) (lf 10000375941) (lf 10000375941)) (lf 368677) (lf 9371810785588483047582) (lf 17181769912)) (node (node (lf 2214731785) (lf 12214362166) (lf 2214731785) (lf 2214731785)) (lf 102816082649251) (lf 14832771277) (lf 3187075)) (node (lf 1261025489527685140) (lf 106114751783081) (lf 6241869853) (lf 3457325)) (node (lf 14966595743) (lf 94905178124557991190806554) (lf 7449960491) (lf 3514795))) (node (node (node (lf 1122313) (lf 102264782405656) (lf 1122313) (lf 1122313)) (lf 88858040197222780681601030) (lf 141300197728433) (lf 16980598971)) (node (node (lf 82814444134824463330082835) (lf 139650460008506) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 130304812884133) (lf 1958095) (lf 3178761)) (node (lf 7969822190145161576584) (lf 3691405331) (lf 6376087639) (lf 3359035)) (node (lf 2214830097) (lf 139100906021037) (lf 8523735147) (lf 3285391))) (node (node (node (lf 1155085) (lf 13087506460) (lf 1155085) (lf 1155085)) (lf 26940786647049) (lf 1859779) (lf 139105067180221)) (node (node (lf 1946329093) (lf 16912449603) (lf 1946329093) (lf 1946329093)) (lf 7449468967) (lf 120960776290500) (lf 3211543)) (node (lf 1286173) (lf 65425170161703) (lf 876643) (lf 3408201)) (node (lf 864779649745649808) (lf 35738356211743) (lf 24696963120) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 11274616839) (lf 1409359877) (lf 1409359877)) (lf 24741763391523) (lf 140200686117047) (lf 8523800679)) (node (node (lf 1187975) (lf 102266124582956) (lf 1187975) (lf 1187975)) (lf 8560118009301034107016) (lf 1794253) (lf 141304358887615)) (node (lf 84022336846697872777953286) (lf 26941055115281) (lf 6376087579) (lf 3260711)) (node (lf 2214846491) (lf 101717107875993) (lf 128108608643239) (lf 3178845))) (node (node (node (lf 13221666949) (lf 704519) (lf 13221666949) (lf 13221666949)) (lf 95119098552453) (lf 175926223028272) (lf 2056315)) (node (node (lf 9731940489) (lf 12214517814) (lf 9731940489) (lf 9731940489)) (lf 1053944579064430763) (lf 13758931085) (lf 3260675)) (node (lf 88520954929301) (lf 106114751733905) (lf 8389369885) (lf 3375413)) (node (lf 12819095703) (lf 138001528610971) (lf 15906726059) (lf 3424613))) (node (node (node (lf 1677860873) (lf 10201194520) (lf 1677860873) (lf 1677860873)) (lf 100616656707747) (lf 9445602264933595545760) (lf 16846250171)) (node (node (lf 10403111059) (lf 13893107776) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486564) (lf 5839151123) (lf 3244301)) (node (lf 32437539397651) (lf 12282388627) (lf 8523603999) (lf 3277119)) (node (lf 4362346521) (lf 139101174472861) (lf 8523735087) (lf 3408241))) (node (node (node (lf 42334217805837) (lf 126454307012636) (lf 42334217805837) (lf 42334217805837)) (lf 1333091880732508168) (lf 5167947781) (lf 1153060609606910172)) (node (node (lf 10537312403) (lf 704591) (lf 10537312403) (lf 10537312403)) (lf 11879702695) (lf 120960776175764) (lf 3424537)) (node (lf 10477894764999764770828) (lf 11437512780695877238806) (lf 7181459491) (lf 3539273)) (node (lf 2617548835) (lf 34638576148527) (lf 974947) (lf 3416479))))) (node (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 87650737709102135901454371) (lf 69823216672815) (lf 811091)) (node (node (lf 95117487743109) (lf 102265856147496) (lf 95117487743109) (lf 95117487743109)) (lf 128104984289447) (lf 98531217821735768159698950) (lf 2089087)) (node (node (lf 702645114753925252) (lf 16913129596) (lf 702645114753925252) (lf 702645114753925252)) (lf 16040452267) (lf 52232641372183) (lf 3244315)) (node (lf 121506840682651) (lf 105015642841239) (lf 6644342821) (lf 3293515))) (node (node (node (lf 2483200005) (lf 12214919222) (lf 2483200005) (lf 2483200005)) (lf 303139) (lf 140200551866551) (lf 7986667575)) (node (node (lf 1433735) (lf 13892943916) (lf 1433735) (lf 1433735)) (lf 58827831877675) (lf 1925315) (lf 1148555359906676926)) (node (lf 819742003734659206) (lf 35737416572945) (lf 14832853147) (lf 3424553)) (node (lf 4228112411) (lf 12953526425) (lf 1071984270166769830) (lf 3318163))) (node (node (node (lf 188423) (lf 16912539772) (lf 188423) (lf 188423)) (lf 1368103) (lf 106115691421881) (lf 8523833451)) (node (node (lf 11879587985) (lf 12482797626) (lf 11879587985) (lf 11879587985)) (lf 97318390292645) (lf 1695823) (lf 3416479)) (node (lf 119309428007061) (lf 1466419) (lf 139103053766813) (lf 3522869)) (node (lf 2214846493) (lf 9224227824150619963546) (lf 139104127393965) (lf 3408231))) (node (node (node (lf 92918464454789) (lf 139648178307096) (lf 92918464454789) (lf 92918464454789)) (lf 127005875298467) (lf 565315) (lf 25502392442)) (node (node (lf 1220629) (lf 1695811) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 14564352149) (lf 3260687)) (node (lf 102815008792731) (lf 20669939748) (lf 193520355475488) (lf 3473729)) (node (lf 106113677910169) (lf 1135012671898615964) (lf 140203773452463) (lf 3539313)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 15235063971) (lf 96114251522628260181950494) (lf 2056419)) (node (node (lf 112710479093893) (lf 11274936360) (lf 112710479093893) (lf 112710479093893)) (lf 128104447385737) (lf 180324605132808) (lf 69826438225983)) (node (node (lf 30238650343447) (lf 16912449622) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 12618104419007622332438) (lf 3440925)) (node (lf 6936696433977169445004) (lf 855785096552530070) (lf 23891312676) (lf 3408215))) (node (node (node (lf 10000343173) (lf 12886007872) (lf 10000343173) (lf 10000343173)) (lf 2751766533) (lf 140200551833759) (lf 17248755897)) (node (node (lf 927837191354318982) (lf 139649520484396) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082665643) (lf 6241755205) (lf 17249050817)) (node (lf 18143619768329) (lf 91880723694654925561987088) (lf 9224371956933029675162) (lf 3195179)) (node (lf 10805829787) (lf 11585104751532957909034) (lf 1925227) (lf 3440993))) (node (node (node (lf 1237127) (lf 92369177608216) (lf 1237127) (lf 1237127)) (lf 30239724199971) (lf 106115691389089) (lf 17114833147)) (node (node (lf 5570207763) (lf 12482953274) (lf 5570207763) (lf 5570207763)) (lf 130303739125901) (lf 1712335) (lf 3522821)) (node (lf 7969714099905612644488) (lf 417811) (lf 139103053652125) (lf 3473719)) (node (lf 35736342732825) (lf 106115557187741) (lf 138554371571884) (lf 3539303))) (node (node (node (lf 756683911430455428) (lf 102265050841116) (lf 756683911430455428) (lf 756683911430455428)) (lf 8486322024707295297670) (lf 1614019) (lf 141304224768237)) (node (node (lf 15944596496389) (lf 1597526) (lf 15944596496389) (lf 15944596496389)) (lf 7449485359) (lf 14832836757) (lf 3358995)) (node (lf 120409073868947) (lf 20669825044) (lf 23623073824) (lf 3227975)) (node (lf 106113677861009) (lf 35738356244511) (lf 3014766) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 10201653272) (lf 873787397950718084) (lf 873787397950718084)) (lf 15235113123) (lf 140200686117051) (lf 1859763)) (node (node (lf 139271) (lf 138549740404776) (lf 139271) (lf 139271)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 14093884496544365527102)) (node (node (lf 47830836371475) (lf 139654889193596) (lf 47830836371475) (lf 47830836371475)) (lf 3288719401) (lf 6376104027) (lf 3359011)) (node (lf 8117414155484147122316) (lf 106115288719529) (lf 13208400242012121219142) (lf 3539287))) (node (node (node (lf 11074117765) (lf 1695751) (lf 11074117765) (lf 11074117765)) (lf 3020201989) (lf 1581121) (lf 17181638840)) (node (node (lf 3288473609) (lf 13087719478) (lf 3288473609) (lf 3288473609)) (lf 129205167055019) (lf 15906513101) (lf 3195139)) (node (lf 1261021641035644936) (lf 106114751766697) (lf 68725718605853) (lf 3522861)) (node (lf 10671579287) (lf 105016045559987) (lf 13355992209000575549482) (lf 3539297))) (node (node (node (lf 22541666164741) (lf 105563317338136) (lf 22541666164741) (lf 22541666164741)) (lf 88859811084653856798556166) (lf 106115288670369) (lf 17114816747)) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (lf 130303739076749) (lf 14027440332) (lf 3227913)) (node (lf 7969822190145161560200) (lf 3959840787) (lf 8523604059) (lf 3391803)) (node (lf 4362346525) (lf 139100906021021) (lf 7449960495) (lf 3309935))) (node (node (node (lf 24740957921293) (lf 10469629980) (lf 24740957921293) (lf 24740957921293)) (lf 10920688686960707141640) (lf 1613893) (lf 141304224653533)) (node (node (lf 10182728842672787832836) (lf 16913031292) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7449600047) (lf 120960776290452) (lf 3277079)) (node (lf 18143888236565) (lf 11437260579116744491030) (lf 811043) (lf 3424585)) (node (lf 864779649745617040) (lf 69823350956087) (lf 24696963120) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 11275395112) (lf 2483101701) (lf 2483101701)) (lf 2751766563) (lf 140200686117039) (lf 8523800663)) (node (node (lf 1302673) (lf 105564659515436) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 1925325) (lf 1153061709118554334)) (node (lf 84023517546408279781031942) (lf 3288703017) (lf 6107586587) (lf 3309863)) (node (lf 2214846487) (lf 12416639145) (lf 131407277777063) (lf 3195229))) (node (node (node (lf 13221798021) (lf 1106006) (lf 13221798021) (lf 13221798021)) (lf 94569275629730) (lf 175926223028256) (lf 8523849851)) (node (node (lf 10805715085) (lf 126456051843126) (lf 10805715085) (lf 10805715085)) (lf 1053944579064422562) (lf 15906611405) (lf 3285391)) (node (lf 84122774184073) (lf 864788446912544936) (lf 68725718491165) (lf 3391797)) (node (lf 14966579351) (lf 102816351084699) (lf 16846282987) (lf 3457381))) (node (node (node (lf 2751602697) (lf 13892780056) (lf 2751602697) (lf 2751602697)) (lf 127004935774371) (lf 9445602264933595480224) (lf 16846119099)) (node (node (lf 12013723795) (lf 12885606464) (lf 12013723795) (lf 12013723795)) (lf 8707655931444491223180) (lf 1794259) (lf 3326221)) (node (lf 50031738724379) (lf 12550824099) (lf 105785658223678075989245982) (lf 3350935)) (node (lf 4362346513) (lf 139100905906333) (lf 69826438324327) (lf 3441009))) (node (node (node (lf 9887797112474236461060) (lf 138548935098396) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1333091880732491784) (lf 13758931077) (lf 1153060609606910140)) (node (node (lf 86321931657349) (lf 1695830) (lf 86321931657349) (lf 86321931657349)) (lf 12819243183) (lf 52232641470535) (lf 3473689)) (node (lf 10478164982626875818004) (lf 11437512784544503480342) (lf 15772475619) (lf 3162443)) (node (lf 2885984291) (lf 34638576148511) (lf 974899) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p2296198 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xea41d28ab88eaf0d2c39f875706d20d9c078821b046a2a2255dc0e712bd19d6327867511860e6c327867511860e8455cc86703ba239233ac2710c9e0dc433a8867157222040eb83a711c92ae632788fb1216194449c86110202144c27b46758c9e242c32888fb02522ae433a8abb03a2220255dc92507552ae609481c30c9e242c32888fb1272287432a86530c22273426185c7097613ec0e8888101fa06541d58173013e02a40dc834108bd2ade04882e28d971b2c39442bd85f60af255ac26507192ace303858a928f251c13f4ab18fe61c9a557c31b04fd268e4d1856e928f251c39347838f06125a556c1dd0652018413f8aab82762aa639487e30dfd2a9e4e98724954b171c5494a8d8ca2193c3078a8c954718f41888329064622644578aa3075e10fc14f81d705c202444404aa38c260fa41f58aa191860e7c1c74a89915e2a244404a8381ba2a0a492c92507ba1a1254fc3a107192a7619484449537074454b4a998652281254bc06102752a560eb844495270f6c357868495230e741c74a8f92d222ba546c5a50b420c2c2f64a8987be2a22545c09103312a26048819705c6056414f83b282830504149478584ba0e32115c22b04fd1afe24b86bf0f092a1e04882e487fb092c1fe8378950b0c0c10882be950706dc0b94a818f6a1c0221dc43b14ff251c37e4a7d87aa0acc1714a7b869625aa53cc625049a0de253bc5890b1e15cc11a8231115616ac4414a758c8a0fac3338957087929ce023804906f91eee3dd87fb14e3162c537c6010ccd29b6126827892f718142ff897a929b0d244a64a6b87860f0432f81b702e129a6126827a94cf07744d2866694bf150c52f4a6590121e32122c35908220f1211fc23f00120912531c52702e1103e04d840f14c31b9c3ea875c8de706d406380ae81ef000c07b86b30fea1bca52fc4df09f5297609180ae94b7070c21f497392e61d5252cc4df09e9201e40388090e79295e2df861a94ab183c350477f818e0c0405746b58d6a1dfc24b4a538bb2156434b4a5186960d9a527c5730b1529363fb86b694970cb42fc4a4986960db4523c9610ccd29163f987fe8d3316e42f6830d060e0f0a0fcc62107ee176449441f383e6027c0fc46978d3217ec34b4a438c960eba520c5ff0c0a1a5251fc6010c0a163451ec94106cd28ee310840106f528e63028668946f1c440578a3582ce10941e24711855e1c42519c3a713e128c62ec85ee934f1aac4d349c782d6271a3c0c781092d1c4621183c28d9b1b343884a2f8d521a02516c429085602ba515c2b1079128a632a865b122d279e20989e6944f156434a4a25835e28261e283c903662822511c427071d2886080814e943f185427b4a1d8ca2194c2554a1b8a9a0f743404a198a3a146c2b54a1793221fe250ac41f084202ba509c6af0c6926e64dc87c4942310441c74a0f84c202ba505c513141528363548632941704040a94a09860a02ba503c7bf0d961d0c1b7470d8ffa1c32502c44513960dba4ccc73f0d8e2662501c4bb097219f2500c64f0cf927fe1f5843a93fb196c1e549fb8c7e199a4fcc6450cd127de3f18800852f08ec198825b052d27d612e835b072127ce3a3836a93e31abc31b49ef883a1a824f6c36b13d725042c649e98d9a1d124f3c415015d279613089e388320e4a4f0c2ff13bf06cc05749dd866a098414d49db8d961d0a389c6d10e251cd63f1873493b30cd405749d78bf2163c4eac7dd13a71ff43dd49d1882e0f124e7c4df09ed1b2636487ae939b19fc342865112711c163fb870492b325643dd49cb925e1d8a397c7f70e5d272630a84f4938f138407247bd8fe61ef2464c8c91056005a4e2c64f0d3d1c763ea871c92f725ec21e49c38d2227064c887aa937f0df44dec9490e4526ee0dd8170937320243ed49b788021a524dac5d31367026c24b86e30fee1e024d8c4a90aa126be1c68391037a04924d6c76b088926ae23b84f89353153434049a78c9e19fa4d2c957088925361fb894d0879268e3b489a18f6a1eca4cfc5130c7126762b4899b8ff61ff43d649998ec611124cbc9550fb926564c887da92f71a4c4bd88068f931fcc3e447538da21d4a4c9c7b913232024403498f8f921fcc406498d8caa186a4c5c6d30f1a14324c4c1cf0889261e2a68682930b20343a6c7f30e99260e2868981901a25fe3f9879092fb137c30d497b90121d824bcc3690e8f1b443a349778e7e1ff437d49758c1a19a43f4897390121fe24b8c0fb09c213da4b7c7e90c191bae3b886c581361b14375496d8a7a15a24b5c22906cd25a611a836684df0844137496784620d9a4b2c1dd087d258e1b48961926a1ffa4afc34b06d1257617282e104160afa4adc957087d25663fe876292af1d8c4aac7fd0ff5254e1d089518a2618da4a7c8090f8925361bc894b8ec225264048748928f1fcc3b249458006026c35b87f70dc51aee00186b98d761ae24a1c58b12831d0c49fc7e30f7d24f61a48368927710ec3b5c6d10ed524e62a18549095524de00184970d721fbc3c149358d921d02499c6450ccd24c63a4837a925f1ff439f492d8dc21fd439d492b87a60eec17044a7894e005a494c24d0b3218241bc49278c4e044c28749258a8e153c255492384a6176c2cc49218236156c1fa891f8a1a182c1bd491d8a7615ba48dc5350aaa15a248cc3230879) (ReplayFast.packedGroup 6 0x1b2267c4cf09ad04960278124824f013c093426f860609ba136c05104d917ae26a85ea84d70144135448188de12022f4c4d50bd117b626a85ec8b0b11d42c2456189a61582244c471091101c6026807093cb0c1c4f24b218bb229362b98598878f0f1c04d46f58006293437a4b1f8cb61a9a58ec34f069a08bc35d4b1b8d2617c418b86910be206b419586e78dce102a58cc113119d1ade35b8002962f0afc16d4b1580ce0a4a589c5ef0bf2175419589b29623154c3534b0f927e163a3adc76d0eb51d56404875493c3031c4f04b0d8c12162a585c60906d525be404896e96130ac41e147078cba0f0a35cc16300061ae43834b0787760b6a582c6130d45149629285230d452c0e25f84c105c12c064b0836e95ff16fc35182610c260e3257ec23d052529164668a4495f70d641e98af695f30d6457bc65d05660f0a57ac231109d2bce32e85b90d412bc60b883c495df17644684aed8bc61a82498c3e9101224c2575c5d10bed298631f8668881b1034373ca6101350f1e3ea86e687830f1c30983c095d30d2453c4ae78a4a149c1e24ae591aa15644674ae38112063a570c4d509a2169a507c38f071a048c50747418c7e1d0256fc3e902120e4a56ec41b083202ba56dc05100a6169a56cc34912d52b5e19e89d88b7f1a9435184d50c2616fc1c682650bd52b36216842f015d2a860738368948b20ac05747418e82291433449e58b820aea3d9c23b05620b6a3c8c2b104311d261a5836c8e4f136c2aa850a8e0318fc34a46d7811207a40cc46b38fea1acc00146c98212143a144c7ef0dad06be242848d0a160636532877282971b243c84149872e27920a2c11306922b32039c1c300aa01cc39380730e9206cc0d881450296052431c828b0b560e4c48a862511850516039884b028a1d242ff81af0186070c02a886700da00b40c68ac501e222040cb853115ae1ed438087b3027215a42848910831b01540e180730e9217fc425814510ce030c0368033036606c456280f11102063427d861905121e364888627118501ce0d9884b11ca079444080c303ce01cc43381b1038601543c647fb866e116a0a2c0c3005e0514036478d81e22a845624749922201540d9878d10ce10dc0f980c3109601b40178033036201cc550802d0e92230c144839f0c320d641c984fb11aa091c13285310a9a245448b84850ff627e2547c94f0ff11d260d781c3022604e437c870110121ed43a4874506f60fac46a8ad7032e0f4c5474ad7900614c42a687c58cda245a3c6c1c300aa1e34393c899065211143b287f30e4e2b223c6c149028a052c0d981b10386015456b86390b5624542b984fd09ee11dc30c84d909260a2448887730ef6230c24288090f6a1e343e287690a1e166c1b9843e95af14c40a4814b038601542b787af0fe61ddc31c85ab09222454242891095ab1dac21f4ad38c8a2b4629e8668959f03c456247898f12125a566c36912ee04ca565c6b10c6d2b26118827e954f04e453f844494db15cc5368aa70b151eee3fe87ba958b04ec55dc97706d12a861a3834915412abe1a4837c9547153427b4289871e0a241ca4a1d8a8614ba4efc391071e0c244ef49ff8cba09124fbc7af0add19ae30286090cd627a6363858a93b70d241b349cd821e042c4a24939846224b61a4836a8e53276c39447fb8ff615cc2cd87fd0f8d249633387e9932e17e23dfc25d135d1d5e089862706f51cfe242859a8e070cec19980ae8dfb0cbc496809a8da7199c36385888da307442b746c793ee1efa33ac7f30df9140632783650d5e239432a88d511f6242c50e8501097a11fc1a580e70ce619bc42583690e7a1cfc36986c70eaa1bec3b1867510ce040407d8881002e2a541888323065222bc44c823b05c919d60ee8135088a042455145018c9e195446a834b01ce0d94485865111f624e4425863d0c2213d435785130c5623944338489122207745468369122a1cf439f85730c461402278c6d10e050d96327836511322b142d589150ae627fc43386751216194447d8939143a195446a863d124a1fa423b84f11222121424687750d8e1d5a278c4f10c6e0e7c1d28abb1186239439f83eb0d8e1d8c21f47e98c9e23ec485836511322b142d589150ae6194432a88d5069627fc4338675127218f430884fb01ce244431183690e7a1cfc280c6d30d8e1fa437d87ad0c1a04d4280856c8dc71b8c04d49258caa193c46a834b1216194447d8939143a18442e384bb115e13ec11a80e71512162a1b2c64f13fe219c33a890b0ca223ec49c8a1d0caa23543088365097627a21b2c64f13fe219c33a865511aa01841b280e70c9e23ec48589cd13fe219c3288939143a195446a863d046203c43ab88810d8e24941ef872511ca2abc45749e989f601844f4436580c20d2c1188365158f25dc09d49e981ce04ec380834b13d20da2562c64f122218d44ff88670cea195446a839f074a230c4728ac386a20fac089862706f62b063a486d30ec210fa4ffc64f13fe2af44724abf890a15cc2cb4abd874e25424ffc6550c9e235433a8ab9113208c4528873f12a20e8436388c30ec60ca44ff4ab987522542544c94106d919d63278a8910ce19d44a84a898c9e1944329865511f6242c50e89390cea070c48588fb03a2077444088e5124a0f7422e84c3032a06e40cc80d902e519d632786751132)) (q (ReplayFast.packedGroup 6 0xfb421e46f5839206ac09a411f8dea047a5f9c1a103461a525f8c4cd09961a425f7c46b08da25ba05dc05b065602ea5eac64b0aba2f525f6c64b08062fae2ee869297cf22445f34be98ba2168a38ec64b0c420fac1a8843f0ec225243aa899114760de452183b117ca1a54349810b021e0bd4101851d02c6095c38e870897cf002c00a80130f152f961f88b8c97c71d1c11a836c97232e442fb4be18e3609625efc6f10e852f762ec861d0d212f6e2ba858a97b3042409a4bd78baa17c25eac4050d290d0e054809f06852f4e4e5836697a30fa42e886a0979f03c40e78bb4979b0ca40ee844517971d8c4978bc9846229425e3c15d07652f1616282c300fe0a9c35a86d897870e6c231845d08361c0a5e0c7430d962dba5dfc39b0c692d9646e8b64977b16a44814bbb939610f25a1c00b16852ee6394827e976f08a45b74bb59332257a5d9c9cb087d2dde5bb8690976301845644baf845228125d6c3f907f61b025d5c23115592aae5558ac8975307742224ba793a61dd25d2c7c30b192e8e32583f1144d2e86116858a973f16e42f54b9d871a0e440de8b9b81ae04925ccc8bb002a002c00987b4972f14345caca650df12e4e4ea85f0972326843f24b8f8c96289a5c6c64b17012e2e51388bc971316842d2830b0bd92e1e34889810a152e1618f89d6970726842b74a278c3e289a5c0c61d0bb21a4a5bfc4890b492df63bb87de96f715cc2cd4b79848e09ea5bbc49116eb1ddc40648c9801623225b9c5570aba26ca5b8c05b03b604ea5b7c06104fd2db602b827a96d717442f74077863a01dc1624b6981e22a6a5a6c00b16992d9e35786a911c92d9600a801300161e9a5a7c72d0ef91fae34086530d0a171c2e288dd169e00543f54b6396a604ea5b0cb5309212d7e310824b0bba0de44c28692968b23345a24b5d96921d8c497896a96b703c41b44b5986d224bc5abc76312c92d56194843c96a71bb437f4b45969e2d122dac5b516a3000c39882aa969f1a0434286510ca6171c0054b4d802600543c34b4b8652110a5a4c31b08792d1e00a80130f952d1634086850ca2194c2e388c9802a004c4644b43802a004c3cc4b4180c2124259dc24b16752cfe1f48b3d8aa61a8a59dc249139927de54d867513ed2ce618f85f88dd713243758486966f0c8c2fc4b3594fe04ea599c09f06812cc6116827e965f18841bc4b2d911e222c4a24b2b836e03740934b2987a6022416d4b278c2213da592c6c50f512c8e2f1857f0b852bde1ac823b04ba0e441c68123084602bc035833905252b9e20883cd073211643818123163d292619b83a308b128de01f85c905c928961588707002928761b08af7002527f61b08ae70a9605ac009865d078927461a487f706d223ee497874a8a5f197c29748f786b2109c4fe48f386c20d7c25248ef869a0d3c35d48eb91d22c0c17084bd09f523a625f84bb09f523660b38425078122de1ac84270cb60f0a451c0670191223632d89d086770f34199833b10eb279c057885b82ce0f0241ac66d0cce14dc29f86410f0505be293865f02de20c61af83c89037184427c48098c3213ea3fec23110d11fde1a4837a8feb0d241bc416f8cbe12940b78361079105be0b784a48fe711bc27d47f1855e0ac43c080ae8fdf00e404947ed91ba0acc00588dd05620acc3f5c0130f4d1f8e1e98a368fc3191452447d5814a289200bc847002d1f2e40b87ca8f6b209c3da47a7905e1e9a3cfc83f0f3d1e6e421879a8f33206c3cc479590961e523c5c81f0f151e1e41187868fa3194c50e44ab907612aa3bdc8390ef51d7e021875e88e3014c238446590661192137c05104dd122626884888f0320ec3c04487899211a424344ab906a12aa00ac0150955002e00584aa8027004c255401791ee005a3e5c85b002d1ed645b80168f4f236400b479f91de005a3cdc8f3002d1e6643a80168f2b23ec00b478b911a005a3c3c8a3002d1e0647580168ef723a400b475f9062005a252c4a5002d11c6238801688cb119400b447388e6005a24dc49b002d11be237801688eb11d400b46c38ebe1b0a390c75f0e411b7e3af86de892f1e9c24b409b8f4e026a001c7a700051af63ea86bc8e371fbc38d476f8fde1dba3bcc7f70f011ade3fb86b68edb1fdc3cf46db8fee1b6a367c7f50d9d03563b680d480571db4015472d8eda1cb239bc76d0e6d1ba63f986e88eef1fcc3bb46e58ffa1b9205dc7b501751ce63da87948e2f1ed43bd42f98fc60be2378c7e30fc11bbe3f187ca8ddb1f8c3bc45b7901216da290c8090a41081e40482068dc3202437046298fe218a2306c7ed0c191ba63f5860c8b6f1f442db45218f321482372c79b0a4112ce3c584b2892f1e1c24b42f98e720be2103c717040d035637880d48dc31bbc06a40bb8dda02ea04dc6e901351b3e370809a8d831b9404d402b8d9e00aa001c6c100051af635e80028d871b0c0014a0f873a283a0d7c623035d273602389cc929b18844a64a3786b228da490c62712411a6626a8698944b02ac5124b1f86b20e3a491c6251245287626f8a1c94fb171453e471186b21c4251dc351147527761cb89dc84b3012412c42558092095208ec0470239095e02482568bc313342f0455f8996157a031c04500c5121e0258486823f011c08f477f884e2c7a379c4d50efd135e26986f280df0134037406d809a) (ReplayFast.packedGroup 6 0x18742ec83f907f620a446388cb1a3e1a443238649172234744d94b9183be0cb45c84d1f9022203c4d086f10ada10e42fb4d1b99421aa431c88d51a36221c2d588d10c3a340268ec57308f228c44ea85889a3728cc4628d198652345e649843c9a2b19244d94d1388f21622688c49100aa343e08081568dd715645b986eb08f21232686c3291026341e3b5843c9a0b32843548a33118a18e468285ab110e0ca446a8d070e9e342e37885f89a0f0ca41fb86211a12341c08487f69a131f9c2fc4d078ed61d1c660844310aa070c0a880e71271341665086a911aa234451988c507ee188468049c1938215b2681c3110525340646a85d9119e2b9452984851022203c39c86ef0a1633fe303859699fb15fc30d4cfb820613e4019815299f3150c27b4cf58eae182c2864ccd81e23332679c94f0b2d33a61188a4e997b14343018a269973120c2884ca199ea32844a88854994328cc46281dd19ea32844438ced11a233a4191889d06320cb441488cb1972233c1ef8cf30c46121443780f119ee156c2ac8cbd081e14c44d1843e99ef15b43d587b714ca1d1c285860b06d132f6650888719ea33b42a98559197933d651988c519d20c8c44e8ca1110e0ea442a839f1162233c679c349146623140ee811319720f7c4378cf181e233be55d8134997b23541b2869f0d4619f42dc8cbc99d332844438ce915722152676c5ab0c6933a64678a33118a0774650888719d222c41cf86350b5623442b98623090a33ac2e885d911aa0d946444ceb999e17da674ca33118a0774313811319ce0fa41fb88d506ca1a8c64485530ba22e42673c44312961fda5c8cb910ad9322634f86a10aa60fa46444ce58aa61a7a670c235140933764e583689943338451988c5194222c41948cdd07be21bc4cccce303ae2662671c34912cd338651988c51972337266fc6530a861a0266ec89d065217e43f387dd0e8e274c5d0860912d52d165a2889c99b715642b24cd981e20dba650cca11466332c4624cd78fba33564e98c60999707741948ca4998307742214ca192a62152519c6af198228cc42a8ccb1972227465088d10b56221c65dc31f045a32de2fc8cbb0fcd3286467862319961abc65b8573090a334446a83650d02150c6508cd38b721a7c35084210ac133462ec8a31199f26e42cb4ccd86de25dc54d4ccb946621541ee886f03a203c41ed889d1982333466588d0999b16ac443831f00c22aaa665ca3310aa0f7443780f107b6227411a8cc98ae6281c2c54a338a2628ca663c5970f9a1f2439c880d0a1631163018c5693b30e946628c4515ba07944ec845a998b07b419e84629983233c3578635074a221c1d388550c662efc45888cd0226018466180e7198203c443783dd196e1a0430886530ca223a44644cc3826e1bec49789389983144c2a6885501e221ba65fc31f16dd32f618685ea961f2c3c3a14cbb8e5a2dba65cccb7168a17146504cb78cfe1a143288ca0996b14345ca81348427084c14a8299018a01b2650c8cd0a863282659c64f0c3532c60e88134995f1ce43e64cad8d521a82554c06104fe2aa409c4cab8d5218da654c56f0dda1ec2653c32916dd32962fc8c910889251e4a384449947186427b4ca18a92232264fcae50ad13276458864511810f2e1e583c3079e05c2374c6e90ffd326e1fa8c99839a10fa64bc1c302ad32562208c938bf232463788766991f0c2418586a0966b03cc5028445003e2cd2642c3031909323611c836a96130d7c5844c8b86c205ac1e24c898886321e6008768990b084415d4c8398b615b2640c39b0c6d31fe1a483f706f528461ac8a1098fb16442d646db82fe06040d380810db61b8a63dc6ef0e9d31e627a84f718ef00f424040df81be049a63ac81b09722c9a639c6050d2529761cc8add071a0e3c1348a5c98e3136c26e893698df0ae410c4c6d86b60d742374c6b822204344a2435386a60d5435b4c698c2a13e24d2c9a50cd9319e5d3849298cb1a44631c9950bdd3186118858a98bf27ec62ec9970be1316e33a87ae98b324fc400866698af187c2ac869098ab199c629c9970bdd3146118866712c20d9a627c5a50b420c2c1354c4d863e2492625c9950bed270e4e1856493130ca44c445b18b6225ba624c40106a22e3c4c28756988f1ab431a4c4587362b7422e4c4386a2100453c8985171931062ba8ba0833b0fbc0ce843e987f072c09c419d833a0ec261ec5750b110ff61a883fc98370d440878c1a9877181c2cd4c398766069c1d74c37848e0e3261ac783186715dc35d4c31903221cc4d94beb8ef230345f589b2862b0c541fc843c985f1cbc37143b586a20ed2616c4010d250ed620083b49857072c0878138985317543494c27865617e2539ca731049309626685ee981715dc6054c238646220a115ca650a1d015e02b822a843b0874124827898430de459d837a983f07643604c1d84fe07f413e4c1b87fe0dea60cc7d30bc1305e48380150016004c00b4c1587e22d525a3c6530ca2217c0058b46982719443298b64863b0c7413f47eb8fd6227a608c109071d303e18f8329113d303620484070dc5302e110858a968f217c3288653168d30260ea856e980f075c21f4c0580c209ea601c047008a04e2600c9a10ad92ffe23984750c352ff618b82f70be12fee265856c97f31adc38c4bf783920fbc21f4bf5862a))) (q (q (ReplayFast.packedGroup 6 0x4442074b77919e1ec413288d10c460aa446986ad11aa2b9431f85d90d22203c56fc6f114612afe467868b10aa0dc441488cb03ba10fc222856914ff0c64692499b8d1621544cd88d50d5a2eac462499b919e156430f82a911a618fc34588551052231c465899b03b6072c4fd87f913221a444cec5dd0baa26ca4cdc2a911a6233c4fd85591802200a3d8c68b10aa1ec41cd88c50c5a18bc6984981933a19a23d8c99b0f62221c467868b10aa0aa4469882b1302231435688d515ca18fc30f848900c229fc4688c650ba216a42b8861718c20e343dc83e913221c0253fc6ad11aa187c2428a7e9303233c4c088d10d1621540ee87b1110e01842428abf0efa124255fc76b09e210fc56f813893371ec444388cf0d162154415848900c2266c30b83470b4a2344311848514fe23140ee8ac501ce2afc40485311952124255fc477091e1df4118874706cd29fe15488d30d5a2354572863f0bb22dda4cdc7b1110e1a2c42a8061119e0e341c883e90212266c46286ad0832235430f8d0111a216942d3857f0bd9266e0ee843f14fe04e24b6c2a911a6235431f8c9f133619a23d8c39f1a76233c34588550552234c41587b1118a1ab446a8ae51a72204440789a10dde25b443784890ada15940e185311a7a185c2d28abf11a134f64d7838d072203f422580dd03251ec61cf8d3b119e1a2c42a82a911a620ac21b86b109121ec44688d370b4a1a7430b838c8f63188c0ee83711052231c465848519ee15cc69e87b09a77233c345885506e20aa44698829118e232c2d588d10c4615cc2428cd111aa1ab446281dd1a7a26d667b87b18ab615543d8856f0a7234ec2fc85ef063226d269dc6230fb61f9c4a7876b0b2e34ec21f4d3d80ba292c5be8d2a8f63188c3d587b70f62253c3b586f10b2e10fc5258d3b8bb6349267bc56d19ee1eac3d78a650eee144409684909a73187c15488d30c7e1c0462b83e90ba217641c688d10c2e16ac2d14cd18c3e16ac4688573090a33424b6c1d112d925664ac84409a6f16ac2d34d358d3a0c342194b1d86d22c741b74d33933619b2698c1dd0552234c31c839f110e0ca4118844514ce1d8c302892f06cd34be50b89fa951f2afc54789fa8d17144c3454d2d890a176c6754d2b890a12424c0c2a911a616ac443832913022492345c3a10c721a2c46885ab110e260466b4d298cca266c2b24cd7919e0aa44698829118e232c3338c55124a1fe4400880305de0ca44c886f11342231435688d515ca289c2b68565034214e42998b1293030aa446986010c7e235435688c50652335c2fc468b919e0aa446989810c7a1804301863f0c82190c34549e38296142a345c48511aa188c1d082a911a623344158829118e232c4f185310a7214f43c4886f020213f423b81af0d16154c2ad85d10bb61a9c36280b11599278e4f1866c93030aa44698981090a23146968d2b0cd21ffc4018777134212342b7847703ae34a427c4d2d890a188c1d082a911a61364696866913c71fe43ff880314ca1ddc4d0850f092215bc084805513c534b629882a911a614f4437810109fa11dc26c86190c460e84466882b1302121424686b10ee62994287810914160e3c0a880c3159934ae298853d09ee34a6080886e9a4f08c42c74abf8c3e176455f4b6196c204e2692c5590ab6103a4f1c1c302a9260635689e311aa18742ec8109119e2b942428c57130214425bac9fb07ee256a4f1c8cf0c460e6c15488d3119a20ac2428b750386079c0f781eb015e21bc4f1853d048e15bc3d587ad129e25542cd86010cd12dd6467851316e92c16582838e96eb12141cd82a911a632040aa86ad00aa23542ec863f09222dd462b4d2186b6099c1ca4ca1995e1442519c70308b50aa651988c519421aa4154862d11aa233c5728d21110e0ca469288b1074221540ee8d1c935b26b43db4d2591aa233c5728d21110e0ca430f882b09120fdc68f8d010e9a23443fa82470b4e348e2e88c4a9a43187c1d4839f10aa22c40ee811307ee15b43fb87530f6d347e3ef85f8997b1d443a68739101a32f268ecc870889345636786d900fd335624e84809723110c64885f485533284154862b1466231435488d5172233540ee851310a934461fc85dd0632312e62586969a0b191c68a4cd58ada1eac3db894913221cb466a85d10bb2234468882471a0a221c1948d1b846209e2688c82b0912169a682c24704ca22c431083f714820de266ac56d0f621bc42f74b9199421aa4572468b891a165c4a787728b6f0fe418c84428553346c65086a91466231431c88d51a3a23442d5888706520aa42db81df0ada342c3d845b79466231431c8d1d11a216ac44383290b6e1f742fc45b79466231431c8d1d11a216ac44383290bf228cc4628ca10d5223544148d1b11962eb438d876f0c72347446885ab110e341415485b70d1a0ca41fc87db0fce1f7c3f28a650e5a1ddc4d0856d038607740eb885510de34442438cd50c0e15dc2868259021209f402a81548b6f0ca41fc83fb1052231c46585f71a3e2e443ee87df0fca2eb44e9877713421dbc2b681c303ba075c42a886f1a22121c62b86010c8e192468989b285530ca41fc83fb1052231c465868b0d1e17dc3ed87e70fba1f7c39689d30eee0aa402f8ac885531b8c375872f0aea31042db8c0b0551347665086a911aa28cc4628d1b15ca) (ReplayFast.packedGroup 6 0x1b2334cd530f1d177e31f84850a221e5c3c7897f09e2255440681390cd2315c0ed85330a72177c4d94d7994de221c31b86390d5a334446a4d77919e18ec15488d303ba043c04188b11052231c465811302721bec33a89550eca10fc1f9832d1ae9051631d8a6f110e0e94462808311620d240ee810f1052231c46588cf0c4e044c0a2813901e61be437d8949125e1d5c1be836707e607f4196896c9aeb199c3368ca90c8614e44d94d73844e0d9a087c8cf010622c41a4810e972f072c2ad8b970271043e04188b10c76043c6b886f9187d35c604188b10c4e18ec0878a6f110e2524532875707ea10240d688c511aa0e943568ced11a212142884bfd82261c8c3958949150204e40d087568d1f044c0308d6f02721be437f867512921bc43d787570bde15b45fe868f0ab610326b7c1db065635b609c85f91ad71bc437f4d69849609244a24d6798b604e26b2c63f0ea21d3454087391342203409c850d18ae076c26d899d0a7215926b1ca650a2131ee3128113090a358c287860b0c0e0df463d859a9ac718943cb87930ea61bbc1be86090b3533d615488d30c7e1a1c04188b10c76044c3138ae5144e204c40887530e7233d26b0c60b0a1d357e1a9837c9abb0fa421e4d4d86921dac3a387531a9a10f26adc10109f9285e50b8b808c77215453788870752020c45882a911a620a446388cb0c76356c55c86ad118a326c28986390b5623446a18625119e0c6419686c1051215cc2428ba708f211ec03184910ee61dd453289550e4e34025d3c589174e12325bbc6430e4e2ddc3344d5b8752144c31c88d519a2233a31dcd5b0c752bbe2d58aee9ab7020c4588627119d20d62d586388c77020c45883490ec625544978761129229bc42a863b06fa0d9c1b480cb004e0aa44698829118e232c11386bb106a03da6a8c1eb0202054231dc08311620d243b1895513a624bc44383a90552234c6a8836901ce144c31d85ab11a215cc2c4866d08ee356629884fc9aa31d8c15488d31aa2231435688d51aa725544fd4d51810622c41a4876312aa24bc15488d31052231c465836706d2009c0fe8d5107e60fd46a98d578a66355632186689aa71d8c4aa8ca90ece1bc43368539149626ca6a8c76312aa1d844a4808311620aa44698829118e232c1bd80cb0d8632a433386430f12353e29c866c9a9b0de413983669a93188431f83491a960de413983670e7a24d44c887ff1a91352e31f874b0e9a25544068d498cd2158c3804d47810622c415488d31052231c4658d429a8b1d8c4978ce29a8717e43f489250fce14cc29c86410ed63502537c083116208c46718743126a24fc3ff858b055229bc4694d3d8c7e34f24cbc9971461350621e844519360fcc0ef89b29a7b0d246284d3b8e8e338a69cc32703be111266bc6ad12a1327e0df8126991f070c0a64b7792aa1e3a4f1c9e30ac92c162ad855513652b1e18f87e8957f174462b49f7958e0dba4dac36f06ce03cc477496d8dc61b0435b88ef01d60da2185c9d303e32c341b3408383e22314041839f110e0e846658854810707c446282a911a6020c1b88829118e232c4a888cf10aa07741858329065a221c67688d10ae6188c24289b48617077465241f181060aa446988cd10560e6c55e885503e20c2c44e8bc307b221bc29e80f103a225b420e8461066e27dc443430b83e2020c1cd88cf157a215415488d3157e235420e8461062217e449287db0fce1f9430285fb0c7a180c532874713421a8c2a9856d0a1a04ac1b441f183e2227455f88d5083a0c2a55fc083119e2efc15488d30c7e334462688868617020c1cd882b14fe0c2c22d86f3089327bc35286590ac10c2e041839b14fe07c415488cd10560f940f680af0892184c32c838d0ac20c2c352444987362af45df89ef0d46323c2b08c9f072507c60e1808307362af45df82a911a62afc22483d910de14f44b68a7f03e202845bb89ef0d4615842548c9f160a0e4a64fc4a9024a00441ae838d12fa167c2c24b778c26195c32c838d0ac21a94582c59f0bd52afe0e1808307360aa446988cd105628cc437853d12da107422d870314ff06c40da8b04946707b40f28add14651fa63f4866c947f0e7c676499b890a12323d8c2310b1e28fc62c40838106231435688d50552234c31f8b7719ae221a345c3f907f626ca05dc47709f5020e15488d3157e327c299899b0a7a1a2c42a81dd0f62091c4678829118e232c53f87630eca1d9c3b4895515621ddc3788ca90d6a1b6469c8d3b0ab634f44d98d41110e016c05d8277004608a40414d4184ca234402e8d2a9a7b34fc44382651a7a234269fc2471a3534f62ed85f69a7729fc3b489a10d1621540ee856c9a7329fc3b489a10ec6255415488d3157e14cc345885503ba327c4678829118e232c1968d0119ef156c2b64a7f8d1621540ee87b1119e0dc441488cb088a0ca4196888714fe09944688623090a33da55fc2a911a62afc3364d3183ba15ba55fc68b10aa077440288030ed62684222832d157d327e34588550552234c29c8d31100626842b2856f15ca077464f4d31855219b44694c9f8d5a23124cdc7b11336221c13288d1119e121431182470d1621541b882a91052232c5bb88c50d6207743438c9f0f9e2dea680c319136632a6320866694ff10fc53f8444993f1dac278843f088a04d45d5c32d0632)) (q (ReplayFast.packedGroup 6 0x13dc25c84809b4b013c02883909b47074429e8d339a6615ba6d0c0dd11ed367e130842d071932be31186010c06166c657850e9b3b188c2b9859b0f8e1f344aa87390cce180c2874c5998b2293a6cdc29500620a6a6c5c5a70b4a179c6aa47bf86b61efa3c2c35b0f0935ee27080d709f530ee61d850e81bb03746bd41b786b210441e7838f071a098412e8d8b066e0cf40578875036e27fc15d4d999016315a6cbc401171d365646f83231151364e6c8832316ce238a6c8c8ad0d5222ba6c7c8e1064622aa6c6c669149d362e1e7848308b1362635486349b0f188460686e31b0b157434a4d838c7e15646944d818c7e3602590c61d164136063328c458c3a31126bfc4d509a61a7a622c5d90ff2253c52647c98ab2176452687cd0f921ce44068c450a190ba60ef8439075e07fc17489449afb077454b4d7b836e04926bcc0f300b204ea6bbc06f02a935d60a8802f02a92ece5d9836e9ae30d6c2384b7f800e00441204adb84ca16ac56d838d0726185c0278b7e95b716ac56d8265061a35546b6c5a50913014c2444d5599da09946aa4adb84ca16ac69b8adb091135962ac8ad18c7e14f44c04a578c7e2b42070c35d071a0c3434e839101c2355452b85ec9aab185c2bf838d0d3a17b25a1c92f12aa28e41b3487990f22d0a6a3c6850d0618ac5464cc78c061a425c3c4850c3e156466386010c0e2e1a67ac6550cbe305a66ec305061208621b1c0150026002c255836317fd3346118834f01d60daa61ac57518692fae1d1833d066a2b740578b7d82460e4a58cc5371aa92c2e1b386050ccd2bbe29a85570ac92b962aa856494df13d427b847701ce2c2c2c6496382ae06c40a949278e361b02465c2ef05d61662463c227047223bc35b882981da0da231dc3670c1216322bec2270d75120e0f681e5015d05160c9818f0982025205bc0b70bf1043e20e845d08b629fc37940b5816a15b2041ca6f110e18ec04188b1021e15f43108145074a23141fb834905521fdc4a48828855304b40978926828b0aa42be8687028a120c31586b11af2233a241c2a911a615f431f86670ff20aa4469857d0c7e1a1c31d80831162233c57281130905051653788870afa0aa4469863f010622c40a288c507ee188446389910d262bbc31a48c78afa020c4588145118a0fdc31d88298ec225920a2ca6f110e051419b88c71139051604188b1069215f4310810f00aa18ec463889d028a118c23083d907d221bc07883690e7a1d0c4a4893f0fea091c41448c7810622c41a482a911a615f4415c63f148e25a20a2c08311620d242be8621021e015431d814510de03c41b4873d0e86252449f8829048e2c641be482994de221c14d82930b56086c52788d0828b15f4087805514de221c466882b03da07941ec80af08b60c2414d8145119d15f646a8b7d0afa23143568a6f110e0e94087863b010622c415488d31052231c465834919da233c468805d00b231ec12982510bf2258c6ba8d710fb52df6188857d118a29bc44383a5021e015431d808311620d245be836704360a7414985ab048e233c63d88d096fb15f439e88cf1292043c05b863b010622c441488cb1ae21d5c176840c92c7020c45883490c7620a446388cb0ff220146b8874712d915f604188b10692232c46388290552234c04188b11a8e043c05b863b03ba17d42be8b7d12c616525becb590c75249e66e843e8beb1d2c4a489550ec2165421f457d821e18ec0ee8d47016e020c4588829119617d43fc880510061dac3a389a1193610fc1f986c50dc61b0438d856f0c76043c096801d14de020c45882a911a620a446388cb0a6614e43c48641119e189c1be857d09ba1adc2c9c1fd06cd15f63138a6512de249c2c9857d04ad17d631d810f0552234c05b8083116220a446388cb0b2a1d5c467459587ea19b429985391a01043e2ca88c5021e18ec04188b103ba11143b2867519a116562fa88d514de221c1d2810f119e311c53788870b562344242849116fa17e2241c621129229944c8850d0a22315c30584830ba20df412385950b4e23422fac2a911a618fc333880509e218ec04188b118560aa44698beb0c7e199c40287470ff2252404188b10c4218ec41488c7119617d467a81db03a221bc1ec889d06920da41b380f30256088c3fb840712d933d65c188028beb0aa4469863f0cce2004378880509e2043c31d8083116220a446388cb0a6614e42fa8cd1963204e25f5ca6f110e18ec04188b10552234c466882b1052231c4658cd1066a0cf4057819b19ea235431f8621119e2b940898d650fb61f9c3ee8a65132213c44aa850d18ae04e433284db0baa076c29c8bea9acb043c2fc45f583b626742fa4cf5867a0cd41d286ad142a117426b86a30d4a195c67685ea99a329bc44383a5021e18ec04188b1119e044c66888d50d5a118c0e18d6c99a3020c31d8a6f110e0e9446788b10226156467a83e908b2070c64181388cd31b1c4fd45df81e603ac35b414594de3344443410f828a35dc462863b119e020c45881130c4e29bc44382a911a6043c3568ced11a2121469587730efa1dd453284f112aa144409c85630cd9043e188863b119e20ac24480831162044c313810f14de221c09482a911a620a446388cb11aa2b9467a82ed0bbe23442d58d650cd21434305837d048e0a5414d85a51a6e00c42bf85ed0142) (ReplayFast.packedGroup 6 0x109c24485a90ba217d44498e4711bd17d60e180b10bea17bc3f384f11c8e215c45981131c19391e1948b908beb223c44585f497370d7c308865b031213ec21a863117360e42660c9e7145a2ca41de8195036607da594c699061923662dc830d891216a216bc2b1001e002451583d306be0244044801513ce28b42c188310cba06e43f1843519ba0c3416b85c289cb0ac4007800914560f4c1af823b0f662ca404880150b0620c466e88d8852f0ac4007800914560f4c272823b0f662ca4048806d002a0a5c41888d9837202ba272c3e919ce0ac4007800907a601c427288b711b2104421180af01122ca4170821b0412083c24485a51c6e330425b80c90386391c7264e4f970e244a726ce4d121d33061588b2904360224007800914560f4c00a84cf106203240e18187030633047238e4d921a36344884e479c86391c66588629c8f0ca422187631c8b274c5274e4391ca2e1c47044e5801201c467382b1001e0f4c27283ab089e390a673c00f001228ac1e986550a9a1a0c273c5c70b8a0052272c635091218e4004807107d20d7c15883d3001e3914358865b145a02c40448b290436082410785a50c36139427381990386391c447888b112617d640e8897110a213c44483490c4e044c3ab85f519cd391e04481990386391c45e890d1c96237a723ce4710c639244704e4b865229b2723ce471166214c724c3291929391e3118de3049a2b0442b4e4587a6114c721c9e70112032417084b7099d38de4498e371129390632e861a940f0bfc19d84348313281c158800f001228ac1e98da71c8213d42a5818910620052720c2b107a60d7c0078009090212ec25c84bd156e0b8410789e1032a0ef430d4a078562003c0048a2b07a62c245128c750a96039c27a847709762adc10d8a070b1d28165028aad912e2ab44324a0586de281449a81dd0ffe27ec4334e3f81e2073c5024e3d9a8a10f271dc6a90c9e38e633f84bf0d0138de5c388988bbf388409b85df0dc538d62008b2e947324bc4aa8a3906d126c624f89b09c67150c2a48b989c6303d44774e2f92ee0dba515c3d302da197c4798a2a9c5b0cac18b8b729c571c6412c4e2988260f025c9c5d91725389e49a8e258ffe27ea711c69505ee1a42710c1db00b604e270fc413056e0f0a70ec60f0d4520c632e88309c37152c2a28b989c330abc16d4e178cbe38560b683c48e0f16f4383408583da02140cc4e13926a1d947074e118ec6383e1948ba89c1b018409c4e0b92aa199a704cdc1071a086418284328cc32ffc25384a50cc1381e117821f0d7538161cc838e998307b436b88e310ca0ca466087651562329a701c3e907d61a8c32d80829c03290453c4dff86be160411d87909b5313dc6d48da69bfb31d467a4c7f8c4231fa5f4c24717d135be0b681968a5f05b42974d0186ca150c33e4c6f80b635ba109c00904252e161168b84946f11fc51b4b6180ba2d8257bc00f15ed173e2c18c6e8b97196c32b865911910d162e5849f0b9d0cfe19f80a106892c6e5f88b1a984b0cb46804b13984a2c4a3e4c6230f91084e1078212946f00e451b4dc588ce37126e1c61f1b8534962658d2494670f64519499d899a2672582c4cb1609247e313891e9ad301246b449298c4a24a2696c6231a5931ae0238c6a96e7132c5b94cff8c4633fa0dbc397036d31c62358c70986321dc6184af7873a2bda43ac3cf10e92cb640e8b2c944b0d7c51249df9b4a277a039c0c300e51efe00787be866b0e5c19a4a7f885e29fa58ac339162937ee1cf88349bf30e7c56d4c6f86be31ba3eac09f0fa9335e1d38cd69647195c5914b4d914e2d32464c8cd119133d632e8cf48fdf12f43f74df787a606640c9808d02d61e526fac43d088a0fb40ef86c08597242c00582ca84db08441364df38e520d9a534ca69169e124213bc7230ec209dc64bc44500aa325a6f8c96f0f712d860ed8b609bdf2d4c09c4ded92c6049a6f5c94f16f526ae07389aa9bd30acc1e44de796ce1a02039c07303e937962e2867e9963044c6584ac195821fd26f1c24d18f5163604f806b024e0552262c47b04721632165c90b002a004c3ca42c7810e001c01f803105960b1c16683c5019213140c3817099ff29944a78cff0a1d376620883590719318e6318696962b08f458a46eb8c7e199469487ff1002200c2ae87770de226842f7856f0baa17740ed86ea93bb18fc29c8533133a319219ac9dd04c20cd46ec8031052937863a387b69bbf37446eec9d51461374e20886551ba5376e2d285a70c2e03844d7cda5135d3766050806d13b9375e1ac826108460e326eac5590ad9374e1e88359048a03741c74dd1846a293a6e7c6af07ba27623fdc3db0ff537361328d369b97116c22e833509052e1e2ec8b868b47160412f85a28f7f00443df4dc992aa19b26e3c3d302d6065a0a5c14b0a211cfe2b9873e9b8b11e423d89369b87156451386030a1537061c881bd071936fe31f86909b7b020c6ddc65b084e1a82306c50f0e7218326dcc46308b6107c2414db780660a4a64ac1dd192933962e88ce4951308d45448a4e9943189424281131942165a6dac04f00a20e4a6d9c35d024936c643d83d9115136be042818e9b5b17ec3334ccf999e17ba6d5c6a10d3e07042b04d338a7a075c6994da98a96151400546c789f213dc23b85310b121b1c3364da789f2)))) (q (q (q (ReplayFast.packedGroup 6 0x135400e890b0d4a35fc1f4863d0c9e241c5aa8e2b9c161d8a00ec01d0bb20ca42f8801d0fba25ee4e98ce8803b0ca400e863f124900761188e6711760ca425084a30932241c00e83f1010633d44bd88791c7e254c42f497b87ae26a200ece6704620ca44738837087a1d8c3b2892f15620d9c1b78ac91a360d341a7897b003a1adc2ee8e2a9ccf0ca421b837109ca399c4854acf83a22b3a733c0ad0156134c26a86a51afe196c2184e6582121442190c4d3093213541904e6382420e42730c22906dd397e1f58c069cbb20ec25080ab0146128c24c843d087e0c440eb82dd05ca21e404687f09ae735cc35d4e5b907602ac05187810fe208ec16e4bbd8c1e134426a8247049a2ef271ac3511c69394e26984d51ca539662898de310bd395e118827a9cab128425184d309321354322863f11921dfc4854e53883a1a92728c0cb06f92cbe1a483f7165d0c861f483eb0b961a9a189c77906260c843714e4d863608a41614295873e0a5268bc35502160df2683c23119d225064a08a50857308c451e8ce884270d7c5c98d170caa0f5c10982b90932128c46e83a50d5e19fc34085cd05620cdc1e4818708c50ae600782b91c9a341c4724e4d801e0ae447080711bbe227a723ce4311bd0ae61d286af1989084e68b8b930572084c6aec903170e23fa109c2131aba0d7c32a85830c3601c421b8e471bfe22ac6c7823508f2275a109c07107ae19541af84ad1c72153c34184bb1c8e186c27a862f0c56144c1094e4782ea136421b8dff120221044558d8f121a08d430f85590bf234443ed87e70fba1f94532873713a6268428682c50b1e15b40cf847b03be3452673c32319cd37fe2ec8dff19ce38365c388a89bff10dc5c38d949abb01c41eb8655002a151c2e686828573345c32a8bbb00e20ae2683c3d71c192eee26a84d312161aa434f42b9886e345c1eb865517260d7c68388ab1b1e245411a86a91c7619fc2e682b90e0e22dc1f488bf1776276a683cd1707ae341c6ae8dff1c1b1aa414b4dff915e372e1a48d999ba208d451e4d0784ba341a6aec3d70caa0d7c44d88c3064637443548e3b0f8619fc2e6876b1aba1c1a683c35f073e0e341f48427115e0c8c6e88d070f8535b660087449a2f35b468b88e29adb2e4c489890700e222b46e887c30e8e08d41af843713b623041cf825d071a109c4718323122e17646734d17920e01c44568b931226003c1d28cc50d5a377c48b4cc5879e33144f38dca99cf17c43ee8cc193a637425fecdc11bae02ba5cdc7bd0fbe17ba5c9c5ab0b02097c6b64aad835204d2534c5ad0c7128ae523836e944b1ffc3334a079726293a1bfc9cb12790dde1bf85ff06ed28163a18935127e1ffc53848eb899e032246cc977026920c63ff86090f7a162a2e7c3e91c7913961fb8e3c877b0e6c6ec43838c1217f41bc43818cba196c2f64301860217b217fc25f1bfd0b5e2ec8c5e852f19544d442098652350a0c4c8e306520e0a038cce706be0ac4007800914560f4c03881010a26062430a861107860f241f482d703720a5c16882e105b6086c10482ff16560e0451684170dae07a4298854b029e005402a88d9077a237c459888911c2121453443bd877a1394194889689cb19b440287470cd60d9a1dec383087a2d0c3b14383912e230453689128703144c59485ad0c6618e41d386b085ff254c45b84110d610b460dc89e105fe02bc062814f02ae0e0c595429785ae0ac41e9800f0f662bdc19c8a2d140d01c61e9800f001228ac14b8a251612183c1af82b107820374308816703120e04048865b0cba18f467383ad05a201c41de84e5124a245a272c4e507ee249446044e5887a1d843b1899112aa289c4fd890e877b0e3c6908395073e082417188e901ce0ef448b8e4f121d0ef62fc87e70fba13c44aa89fb198101c61d68ce7052e0f4c584860f0cba196c15883c101ba18440c4800f001228ac512816707020b44048863d062223ac3d982e105b6039c0c18071096e086c10480c9015e0c3c2e88aad0652224c44c8e0b1b310b46244882d10ae236c46b88df11c62394721861f0ab22e1c6908b89116616ac1a482d111121bac195868f039627721c0c70311d6060c22f862f08b10b46416885711b6235c46f888911ca0184721861f0ab22e1c69088b30692044c56486eb18de2ff44ee429785620f4c00782d7052e0c444f082ff067620c40dc80af06720b44171821b0702215c65b888887030f4c16b82b105a20b8c107821b052e003c4f0883103720bfc0578339077a0c441f48ce7001228ac1c08427087a1d945588763125e0d9c1a4888516de214a1c0c3e9087a28143b380e70de206642a5801515d6170a168c297001e0b5c4f0883103720bfc0578339077a0ac419d831107d2339c1af800914560f4c1688b9b116e1ac470685ad09ca18d472183811a2e08642e780e70c2a23a400a4e0d86be16041338b289a2f10f43b1876512aa19d466089fb112e35f44324cc1913235f44334c958c7e289a5cdc00f052e0ac419d831107d2345c5cd88de90630ac4007800914560f4c0ca88310a9600525cdc5f90fb61f9c4a4876b087a215c45985f586921d5a272c861192a237a14bc2d707d2339c1af82b1001e002451583d3052e139403882e105b6082410785ad11b200542a584bb198212dc050809f0192070c2418b9b1652) (ReplayFast.packedGroup 6 0x237424c883712061fc445d83f7003a134426a8d37048e23fc26988918ab232f241bc83711fd01b647f806d120e1abc00e83a519da240c41bcb870931147e2c2861a89a722ec24c8b2f11b9131e35783d10cfd128e1e883bd0822284c143845a893301b4483890b0c9e2eea1ccc22712d90c860ef80d3865a1112051c1eb149101b600e832111ba0e9426884d500da240c3f88d370b5622ec1238349188e242c31089fb0ff2201440189490e8e268471a87f512d223341f488a7079a0cdc22c88ff03863752036c01d064223741d2822512161ab472988bb0c4a134c1f483990c8a0d2c25184990cc617240518c590cce034c10d87f9114e25243aa833706f20ebc123829f05260b7c66b802d00d9089631f85d918a9034e1a886250ae6191441b84c70cce31643fc87ff044a25243aa896f0f7a0dec1d883af0b12034c28f82a71b89134e26984d50d5a1a921ccc3991215128664283c2803b007444843218942240c19088e78fe222ea190c321119a191433388050e8e1dac3fc87550696239c41b84c707d629d449e89db033a0ec41968319004e089c066894493a31214285495787d2296a250c321119a191433387f90eaa0d2c402876b033a2004378874718b2089c11c88e7106e131c52584a110be2ea441dc31912d9128619088cd0c8a199c40086f1149615cc3ff87bd0b1211dc402874712be039c3fc875506961dac0ce88031342239c41b84c708f217e462a85130632174c47f84fd136614c457243218642242c25083e907ee22ec1ac890b0fe2240c30e85d9003a22444fd87f9129e0e7c61b8a4c89430c84485863f094220ec5c089030fe22dd445d483b95aa204a250c32109411fc600e889104ca16ac57044a1894222ec485863f003a224426884d513f61fe44c88b811b9a240a250c90b0c42352c3fa8247003a224426884d51a6e3572190c4d309aa1dfc45d83210c4e23fa190c4d509a61dfc45d883b064210fc3f888e7106e131c250893d13a224d40cf87ff0cda14e42998c2489431354269877f117620ec4ab8321087e1fc419188a706320cb4250866d0ff220144a487471616276a250c0e70386128425184990a6205e443c816b07a6064a190c3211175255e26a84d30efe22ec41d87f10646229c188866312ad2c2e01388e7106e131c21f87f70fea032c0cf89ad83fa25124abc4d509a61dfc45d849909460c842e484990942128c21f81d710f20f4c00e88911cb608f472e483b91761d843b18949125e25544ed893d1b5a0c840138ca911ce20dc26387f70fea032c0fe86bb0cce190c6a787828fe30c8421e45cb83fa0df2272c53f0cd90e6625184a10932232426984d50b96105c3534209873207ac22c40ad9c620dba055c92704b1007600e80ab117602b448386af0d522374485832909c902b605588bb11ce20dc26380ad04122372056c0ab117600743568d3d121502ae00e88ff0156217c056890b0d521ab448388dd1caa1e061948a66815b02b447f42778c062f72056c5590c3e02ac42f80ad003a239c41b84c7024a2374357890704623954299853918ca17742ea877904ee1edc3f388130ada2fcc589427780c220dc26384f10e5a2dbc19586e3022230fa092c1dd06523472056c0ab10be02b44858559024a241c72a8d28824b02ac42f80ad1216156400e86af11ba0ca40ee89ad0ad102b600e84d309aa1aa4356877f120e237446683291752255c4fc40ab8a26007426984d50156242c354877f120e233472a834b18a102ae1d08125003a09c441d80ad0156028c251861f0f02241c357863911ba156419482311a320fa41f8808307ae19541ac8c8b07860e341c78c850fe2091c136810901fe167413b861b153f29944dec4d90a191e0633186870742007435881251aa2042411885590c3e27ec3fc87ff14ca1ef42c586070a19049609289070bbf08c415dca05161620c41b34125893212842518879003a1abc46e81d7065211143b18765125e2ac41188ce31a3634641b38e3f1176091c1f48347153e217a00ec01d11ba049455e885e824b399c6bf82bb024a22ec204840700c222ec310834911ce20dc26884c709aa23fc0898e59120608c43c08247049216a42ef85710df60f2e4e9858a824b23fc00e88dd073604a473383e91afe02ac1e5834706ba04941c98247046201846f9827a840f15dc10343cb825202ac24c838f071a04941238007090208c4030827b0e5635ec4d0853119b50aee00e88dd190235fc73388bb0802020c31083491cd20fa400e88dd04e223fc0898de3120608c403083cb0f022ef415d80071b4e039c661478186fa26f413d43cb89a202b426a861706be09ac2d442bb9206239c41b84c7094202b405584a30c360f2c2c0878105760f341e28171052e041448384f70a621baa734ce6707d235fc00e88dd04e2134425080ad0156135430a86190c22320445d8401010623fc6f189030b5209ac7348011079539a6108826a9ccf399c42f801d157a2372733c8ff11ce131c0308e6711760d243ab81130e961d3c3a8892f0d962a0449c8cd11cae30ac71080f31ad1399e6bf88ff00c204a42ac801d11ba128425184990736399c40988110e5a2684564856d06220c7c0e181d1114e118c1ec88789ccf23fc64a8b8f120e374c0414d7f803a23744858d7f0c9e241c72988bb069218f4628401d89a6)) (q (ReplayFast.packedGroup 6 0x299c1b380f301d62014401832d0632089c3b589a1165a396c21f45058c52251431a85ab0a0a077461f8893112e2a6c0788e5910d2233472a8c22953717fc1b487451502268409a85090ad914160ee8a5b113204942828910928b296c4a28dcf0f1a1ab46004945928a18a46dc8dcf0d5a04a454d8a549ccf188c0ee85fb107a23f44768c59124a36b411c8227065a0c6440288030ed61d1c4d0843f12da396e0d6856c9b9f07746e785fd0bf617fc4928dad18aa0cb418c88050ffe200c266876b0e8e13c43de89a1087e0d9c6018d790b1215b41138467035a25b26edc1dd0e8a24d44d087650ffe15bc2b68ba9064232a429c8319160936e64a2862914b604a46dc4be197c224526e7ca5b1bb6373c3c64ddb8252296c31489451b721aa454d8d949b7324443118a9b122925166dc86ad128a17ec2ff8e670c5639ac2fd81dd1bb636b462a8611100a200c2e8876b134210fc72d856c9cdb091c1f483929ccf36e435689450bf617fc7338e6b98a22222733c9451b7217ec0ee84891176399c6d68c55100a200c2e8876b1342168421f856d0c1e396e1f48b109b73251452d8c77917622625f0c623122125165f086a90d5a238c44b81dd024a243c282c0610a1214144a28138986f03741e24be194b6226448b8c7716cd28961918ba88dbb2f8436e46298c5228941cf83a51801289631485fd0bfe30dc5124d7b8a922d925decdb91cb5295646f862311c1289644488930736189c44247a990f6188c43e4629977a296c2fe85fb0bfe1ea41cf81dd1b72289433a89350f7a24946018d7906d20d9c2c48dad18aa0cb418c80eb044e119c4028803099a25b4361876b1342326c5fb8629087e34942b647a9977a39b473584890c622ef43d48d7b0bf636b40ee880518aa1dac2e8843f0b420fa452a4e6d9176399a6edc5fd0bfe376a735c1dd0f522ef46bd85fd0bfe22ec6d688050ffe1dac3a384f10f7a111421f836906ce35e42c4832d06320fa407380eb044e11dc59686c71036066c26f8e698ac21a8a5e8c743126a1bc43b285f717a210f2733c8950c46224a72ec1dd190e10fa6dcc6251b71396e45f8627121936566ca890e9be722a431188aa9b73188c45e4d958c46244a5dec4370f5235ec52d85ff03ba37cc1b88627177620f447e864f1b720da40788bbd135239541eb8d95010632241f585d1172137ce0ee87a91af617fc6f9836906ce03c472c839f118221b472a8235113539663fe8e311caa30fc44b4e558c9e0f7c4d44e31846a08c44414df383ba1ea46bd87450e8624d44d086f10eca111421f832907d238c41cf8df31181394e2a9856c9c63225c3278b6b195937ce3278b3d967a15b26bfc5310ad51ea66bf839f1af61ab43d48c009bb736b4402874706d2039c36347a99bb635fc1cf8d7b0c5e1aa451286751be6189c7188dad100a200c4d0876b11fa0c64196862703ba296c64d8c030f5138c62fd8a669be717fc512893506ce086c1b480eb01e203cc0ee85fb117222d4412886d12d2089c5338dad11361adc188832d06321fe440286e30eaa1dac0ce843f01060fa432d807107a6322c3da808d05b60b9415985c91c362dd2512c5fb1449376e6bf839f1af6373e3548bba9b731d1449a89a10eca326c190844506321ea636287a90ada15bc28b855e9aff35ec35686a90bf617fc6bf88891b5331444714d7f9af61ab409483ab0c5e1aa42fd85ff18ee223c445881d112e07745338dad06220cb419183190ff2201444187550ed61d1c21f836906ce0fa407380f301e21ff4113896d033a020c1ac865b00e22bec1e98c8b078a1e2c0b68a370016152c27e4d7b94b6352c1cf878c9abb0f7c2a6868315ca13d42e384809a97296c4818898998b14043388b26803b00746624bfd803a2ff26a3c01d1b512b5e00e8ad689cf007427342d1803a0b4268ec01d1b7101c600e807097d700745f54cbd803a373a1b1c01d06c506de00e81b6990300746a349d9803a2762519c01d1465120e00e8482978700745e14a5d803a2972005c01d0015004e00e801293fb00744fe4703803a1c0a57bc01d15ed0cee00e833a90eb007443a4015803a0052573c01d15cd2b7600e8adc93c300744f04acd803a2b32516c01d1459285600e8a14941f00745074a8d803a2a324efc01d13bd282600e8a088fc700743f149e7803a279a057c01d015d31de0ee8c3f865208c44664c378462250e4a18366980322cc31388de97bb17141654bd3831e066429381729607024416d8b03007606625dec86d0c4e21ea5ddc8c10c4e243a5bac10508fe13f250ec01d15f228740058bfe9617153426a82b310d50a5e1eb829695cb13d401e84f695c313d427b8a0318ed296e52d8ad58c42187c45e4a5b8c3e1874486812914b60e7c54dc5ab04ca18d42448dda94b7240c30f889292ef0f5441b452b8a56186a42fc85f15351d063a08366928b2d4c5a049038bfa08c44a189029217070c60049078bfe37cc13f49038bfe259a47fc7650cea35f2473c9a308892376460854d10d923362ff8bd3088922ee2fd88a78bfe314242fc97706d520de32a86828fe321fc2a58545182d13562a685430a9221e224cc3f1087d01b61ac8390803b007424c861d0c42239c481401d803a20dc481806d09a6217a036c83712061fc445d88ff022601b2269c5ab09a30ea44cf406d80da) (ReplayFast.packedGroup 6 0x3ac611d829306620ce40574eaf9ba222ba756c8e11d572e1c46f4ea9970e1e7a753c26105253a866dc8ea09d4b1adc38c82549cdb26447364ea3804e03da736ca65129e142c30186070d2a39b42cd4ea183c602ba74fca651d3b1eac2b647f388e61fca6dcc06b03d20532346c1e30d19323e0738c8e8d1336d46dc83928b3318043448598995f32bc3064bd18caa2f4274dcb8710f939e65c3887a8def0c6c73c430386b20f0c1c6830304d911ae234846b11da1564285411d8dee047274cc1e3031d3a5e2ad85109d2b153c1654e93890a21f2748c04700961442745c1d71d153a3e211839306060f0a571c00d02d62b8c0574e8d8a8e064a745c31b088930be1ef8a9a8aeb1d544b783b1076615d41f68c2f05553a2606580f683ab07542b64bad864e2eb2743c1c503a61b02742ce0701593a0e1fd8c989b87264453284691b8623b2056c0ad06cd3a064878ba311a50ba6174843c811f153c04781989cff195433f43018b4a169c2bf83008c77204c405874713a618ea73ecc15139629425e5c0831796305273dc0f901fe005a73cc43d0ec21d8c4c8892f148225aa73bc0f901fe1e7a713c22906360c5421e844507f6077c36088ef1c4e0d9a297c4df0a5d271e1ac8121138d2ebe18d8bae99fb194467e4ad58b022b52284c0110a1139be2e88c549ab715245f04c3f915a0f6443f4be18016005473b4aed981e17e2055c049015528762558a1c917709945f548a78cae2bb203ec07d05891e361328beb053519a632d8c8a8bfb07bc0f380ae889317f433484490f1a335c5f0444988922b6c3c6c78d19ae11243c68d5b114e219461f85ab1176213a61fc449177e356a453c39b083a284c3278c3f19591e36224878d12a6399a334c5fd0d5a2f8422485fd0d5a19a42898e668cd319a42fe47a989f200cc6d346698d5a1abc737878d0bf637ec334861f114e2262334c911112619a43d44e6f922e187c4874bbd838210c22ffc3eb010517f62fe8bbd0bfe17f47374e7780261f2a73ac57d0d8139ce1f98319087939be2d5844909a2356a346c1e9015d17fe2fe85ff0d1939ae3788d4a9b2b0acc5914c238b8a0d8a5e8c3d50cfd2eee4348c23110517fe6ca8bbb180208c432786a90bfe2f425ddc8bb1775365644286271125356e429862710c132b63278cac9a1f15346ad46d78cb60f4c36b4ad584ce16922fec68d15aa11246878adb1572343c2248adb0a2617f26c5cda5159a283a2fecd0f0d5236542248adb073e17f42fd85ff1b5a20143ff87470f7a267c2c4858b08ee086c4928311154213e430c84e11b4a367c6c5838d052601ac5664d8b84ba0a2c239896302ae010405f80ae9a1f09942d5839f0912362a685c3e90ba2154c3524adb90c2188c4314ad58d1a2b544448adb1176238a56dc44910ae1aa44a94ad595aa343c4a98adb15aa343c1d085fd0bf618ac7378d0b1116207444b8dad1a6624943ff880310d20cb418c87bd134204042c486c708ee11e426f84fd0a62152c2b28be70b5e2c12685c231065217fc1b38d0b0e852b5634686a912a6193c22485ff15aa213a5e8c36706522f4256dcadb089239ac42b42e9839a0ba2738c1e902ad2b6e3468adb1a1e39ae1d0899e98bb31743334d4b865217da687c449109e22ec4324adb88921aa431a83a1109e193c2ff8ad586522f4457a83668d1b1a343c6cad50f19241e433862110a51a36346839f15b62f82466c92f1a951a36735868d0a2639bc30f88e511320ca411888cd120e070c0eb80551a1e2202737c89311be0ca411888cd120e070c0eb80551a1e21ea346c4490bfe213c433885715ea0ca41b38743126a1bc43b285f70d1a2d5236bc6d70fc52f865f0861d0c3e2432735c4490742399e433861f10c1396e2f1857f0b51043e355864f021d37661cc836693b30f744ec41b7872e06dc0288dd8959f185c13285a51b362b3a72cc29f05b5376e21383590729373e26a87f09b7309840574d7188ee2e9a63bc193032e06c405f81f697870f5c1e24b758a922cfe2a182ca959f0d746b84a5b8016004c00a879e9447004c00a894580161e6a481c6ab14351ea62fe8c608c53152c5ba456786b2288a28eca0506cd142613389ae8a0b196c1ac861a821f043c4f744498c52251448185090a0a296c2fd8a551b2a2f845de841d124a315418885d108921182284c903128a2cfc2fe85ff0a120f6c6f982351285142652d83650bfa17fc34089a90a621ea407881d1159e0da402280590e8a1d0c54086cd134224fc09a817f0ace16242c580d1034a142428e8467044e1adc3d1855e967f240c2828a54959f17fc5674a3394662f0a481c629128a18d428285ab18ee17ec2ff8b3f1206225c44988890c4e368c4428869124a36b420e8311100a116c3a383d91a9738c41b34c7794b60d940948d4b1206224c4448627110a10744f78c3f8d46167c53fc393071a06fc6d9444994fe112259fc9450c5218d42d58a5b18ee245a54dc3651351141661f89450a0a07742fd85ff167e365473389251b5a21044788901121a0cb418c88031536376c4d080f306ce15b4113855b12d92cfe2ff864f167e0da41b380f1046a1ea472a8df2967f07743a2893513421d942b68b3f087d30fe2828a5b17c1308e2a385c517cd141631489450c6a16ac0ee85fb0bfe141445d888b103a224c6ed8a9b1b5a))) (q (q (ReplayFast.packedGroup 6 0x17645c08599131e24a23a6c64b1c6a261434a45998e9a20343a786ef049a16645c040d19a9a204c349864b07ee0d245ae8c151cfa2d7c2ea8761043e08bc4a4875517de256451d83b1075e03445a841f987ee176434b8813101e1d4c37781f8954719541eb80f906c205ac64583c905660abc48d818f032602442a38012953f0d840b58de9002529be57485d90e9a203434b49df9a46170a4e3c24d14990dfe1bf843e9387075c5a5498392b629824acc04700920dda4a1c039090124ee4b5889e923706cc21a478f82da3a3233dc8bd170e22fa115c0b90ad907d62e882470b4d06360b58c8b0c220392061c94913223802039c3f707e222c2036c51300da212c47280c3073a254c6fd891512221ac4331818d1102075c03980fb02061e5412e835b0f0a27d46e083e9027e3ac44578d9312b23742039c51300da030c6fd89151222254c1ce86b1031a12140fa805500d201cc2488da702a21dcc26c8109045507d60368513018637ec48a891112a60e74358818d090a054c0ab8963021204840fa80bf018e19ec10d87c909b2143c722878e8f93369c01f84f88cf70a4c123825d16f61e543e680410e2e3ad20c6c84b128604240c640c380da2264472890911f221242898ec3122208c419480c31102075c22287630ed224bc4e989a110522f6c48d891d0f05030e1d082311596343c061847711aa2944338c743127e349a0c6c4850866343c26c84770a1e0634246426d855e09b2145c1a90a21081e4af88d500e23984457411783ea0552036c2070a2601b46fd8e4680db144c1038dfb040e0e740368513022e01a4035899f05160a3c3388121024604fc0578da71bae185430c8e0908e519c64fa89c30721045e3388207073a01b428989530d62260c0908123138e156408b8b8710fa1e6c0eb825d0f0a15b475883e90f6e363c49d4117873a260c0908123138e156408489530206055c0e181f50f92210447889010ada34443d587b70f5a29944c8876b13a614345d1811709b2020c1f484f706b21954531867b07891f263e48dff048e2c524e3c39d121a37fc4e3879f04ba3ac24e3c5d90ae6040c11e815703ea02fc58a8041048e11dc52687c713a616224c1c39d02a627d407d8103130519c610385130ce201ac034839d00da267c08089431b4e0a2c14781210c2a18642398bfd1c11270e1ae89839d521e6a338c513040e0e74338806d12a604044a1896302ae042435881e9086602bc26c82611bae270c041855913062e8a4e1c90d1bfe3ac41988afd0f3d09de13b850c937b1744186494382020e740a981511b7201a44ef861918da13e23b6c1030f4d19de2ec8ce688670404551406d809e014405280a71b6a01b42194671824203e40a946399c1a22aa2cec6050c02250a28dca651cca39b2103c2070883144c7604207888222241d085130c6e237c2ac851b091208c43b688c5069626f443886390b3a19dc1034639902620443a389a106da15940bc856c8b3b19c42ac83a1171e0fa41c7838d0b3a048413386110c7119c630c835d06b618e657287a68b3b0e8431c882f071e0e340848121024609a4133859d0f4e02bc30d810300ca13640ab850d03863a7a103c34b0c9608c441688d711b614c42a185490ce215944e18b650f561edc3d785d10bba17542bf875513221d1c3bb85c30b522f541b6829f048e03b407a83b3040e1adc0af8dc51d7a1b8a4dec54d1a1e11dc5c2889f138e3aea3b6c8df074208c42ac8637018621c43b68677137a271e2e385c516ca137c63c476d90e219541ac8231137a0f543b68682937b227c60785f90fce1f9439b89a1058a15940bdc17b0ad91db62a1854916ca1fb457c8cfd079210942708a628a37391c220c9530d620e842898663138e223c40e88930ab229bc68884410106192c1f8834b171e204c408875b13420ec42b6856502b2146c0e181cd03be075c29886e310d21db40808d0f032615040ab819107be12b401980bd0129110628988930ab20e844cf8d11103a222c44783590caa030c43481d70ada1eac3db87ad14ca26443b589d3022e0fa41c6838f0b3a04244de861a822f1a5c34a84410baa18043018649065a14342c4858b08f2089c4d981171b8929be71b89c797963b0c28983a1133e271c2ac865506b21224194823114de075c2228ec50eca0fa45588d3f071929be11883290ab229bc1f4838d071e091c2ce81091a36186c54f872281870f5c0614a6f865215646258d1f0ba22ac449a87bd1a36091c2d486150afe135453740c387420d646d28655020215346878a3509ee287c41b80c309be12ec594848107161c1c00549c787420d646d28329138e3a1c68449c78caa040468789c708ee3a145c288a89d8b10fc3b08763132224bc52083669d870e842d6899e9d77040475d480787e2201c5c74ec187422b2a743c7470ed63a1c43d4ebf99fa13dc6bdc5431af53af602f84929d3306a4286431594ae20143b587470629008e114831b004620144fd40238e8e1cdc011836e9d1f0fa42d485d10d2d3a1e47e883d11da0c52742c7e31d7a39c25d6c1671d310c5618a88299d0a0d3c4144315862a3a1c21f8bad0889030e1ac815302a23a3c06180ae9d7b1f8c03880650f3d3aee2a683df1d732c9c3414807900e2942011c02305890c9e19386c09d6f33d45044eb588ee1232759c1fd0b35) (ReplayFast.packedGroup 6 0x9c3fb80cb01710a2603680231186239448488f9109204a428986f704e2134c48a89110ae612143c7888103ae329418c832d0e9a08e43f886c1092a0a243a280630e2e12423f8cc9b0236156c6b187608e9b276c3a6873d0e8611e44a48a65127e24843938bdb13651e3e6b88d0e8def226428988c311ca0ca437b878f133222023c7c8af118623944c688d50edb0fac71e46f791321bdc461474d93d6276a37bc34912d624d43b28743127e1cd4365831b1212212468d83211232326c739824901360fac6208e4d0e620ab2068c5ab0b02034231dc9190b331d8c4978583846a276a05cc43d087e1fd405c82eb13590c9e3b58747088a20a41934095838a1252011c0950046237c2698e428933137c67c44338b8a0f541598a7d05ba0ce4049429f8d622ae204ac02315721ac4011806d09a619ec1fb8349012a0a7c0eb8c0715821da44d08dd507ee301c3b0899104be1d9c3788763125e0124476890d04a6176434b85f70aba0cb424a429f89a63a6c24c40958752144c08084331a1e153414f84e11656049c04f81e312c6064c0c8806901290a7e1d48513020210cc2a68a0b02a2185430c84e1009a01a40e18ea1133e1fcc21f825b051e08643b0829f056a1d5452180828933144c269890d10f610cc26f8dff1d76171c2e28a5a886b0fdc2ac8434892b1b8c36088c7015910d60eb8c87180d0ba63b587470eb60ba218ace9b10f50c26034815285d3192c24c82e914a1097e26684cb0d2d07e61eb878e81a3097c2d2407386623862011c023111201cc03688b31a7a238a061c961127901ce0398023111201b445985130186100446281f913860344108c0fb0ed9034627b84f91d7e150c2a480d116c907e60118eac8187237c44488b3018607e407d81030f4e270c21a41f99166222406188df09ee13e475f85430a9211dc5b2823101a2231431d8b8e81a303441b081f90f4d030e46f880f11c101ce27086110c321854011888900da22cc28980c307d21004462807301ce040c27587a71c8e24e43a186f106120f0c341821116510c261ea8aec80e722cc20088c507d20d2426f86110c32237c4448231061213f423b8315161e01ca18ac68309761c1c5b2430991660d24444853106121d14168c9a119b5030e036802311be156444488b3062a039c49c873d05a2030c470431580da008c46f8559111222cc2898315086b23145c78d3b10250c561a482310b322384168873d0f720c2427e84770b1d0c2603984e109be184430c854d0a9225ac44f87ed02e10b4630a894913221fd434b8247137907e623b803f007229f45c2889e83131cf467140d18b06260a039c3d51275008e0368023110a0fdc068889700e624a4434407380da008c44283f701a2225c09481751126325440987470ea62074445834906ce31fc597893d03fa0464751402381a201b4011807307ee01b4068802300e6351460381f910fd01ce41288b51172230418a886c80470344289806d03120fa41fb8073118218fc1688e2b00450b46413810107a601c413984f709f2386c4fe82b308de0f040198b2b030e053a139c07107a6186430884df09c211cc1e186290566002a011c8b9116a209444d80231c4d06260ba80d10a2601b409486f7069206243b08763129224bc4ac8c7f165e0924139834906ce24f41178e8884e723d431f8bee83130d240ba8b4903f22114482890f031215640418e810c961d345fa8499087a3a0c409824904e6077c3a387530eb60dbc1e3809b18fe0ebc1d880cb0e121cc40b18495055507e621e8d49087d06260fc807107a604040ba8847031213dc27c854b0a8a1fc423b8cf505662a7c237808d007e0b6c118831113ad0626423807107a6040430a86190c22137c27084730c52023400582b307860f240dc82d1125610d416d830904362ca40c446f7918222f46868c9483f32d2421e843f1a9222b2068c06d01a2144c4498559110a0fdc40e888b111e07e443481d7180e2b043b087630ed225244c8892f134231fc51381190c8e19244ed893d03fa009c35d87830a7615aa0fcc88506920fdc0808d0f0a9a07e4041864b1746204c3b587530eb6126463f83b1038604240ac814f0326064401980bd012b0f7c25e809483f322141a4898d11062464466876281a3144c03686f703f2020c32583f701a107e646e834907ee2d74537898507ee21ec2ac832903f221f453c89c313be13dc57280fb0f31277e32a84d5161615fc2e289de94f30f5432a861909be13840b88b0b05661a0c2e3887882e30f0c0b883c894df0d241fb8b5d10d622a40eb85591c623b1246ecd0f08ee23744c6cd0f0caa0f5c2a68683097610cc26f8a6f0b8a12aa46ec3291c62275a37bc51300da22f42ac86f707d201cc46e886d03ae2a743b187670ed21bc44d08329125e075c45c88b5104a20a42b585350a762f5c3c148dd8caa209c2198d0f0a9a29bc1eb86190d061c1c25d85cc8def22f42ac88270cc61bdc44d898d10da237408084331d7629bc59384df0b8e308a4c6c8bd0ab2075c4c64a6f88663aec0388aa309be11cc2e385c50015294e3b089911715270e2c08982931b08c4762498386be2632494c1d70a7a260a2ccc59914dd203e2ec8a531026203c3a986ef1251224644887f6931f1a5c34a8649133926166a289c282e306e40b845998b3226143028a78930b)) (q (ReplayFast.packedGroup 6 0x301c1448b5887ef1124724888f1116224c2ac81dd190615b46888d790f561edc3d68a6513221dac4e98a2703b2180430183f18b1614341138c6a803306cc07083f10032020a069c0f113ee0dbc02e87450e86268449f856d123a2f6c5b9401987d20fdc3e2865507f20fec33181290c720f5c645854f117222d441288bd042607742ac87b50ada00643db876b0e8e0c840698dd8928f1564583463987d20fdc3e283f907f6251c0ee81290f1e18e445c88b5104a22f42ac89ea8c7319541cf83591bf20e3c06e83c507aa18e23c7c3230f1d251e43d886d1bf23a6a3e2c3f907f60fdc1f4844902521f142a78885129a22f23e2c1dd0f8a15644a38125111e222c43489eb8ada1edc3b58747064212523e2c8930f8a21ea2a7c54f13d52c1e0788d6d06dd27ae1ac86550a9a0f5c4f58683078603743838c8507290c6e116831a84db0d64136838e93d32c1c0c74831970e243a2bcc5790b2d201e089880689c7188427148079292299440346ef936a381c0758b1c84db037413641b381c206cc3778897106223041fb8981921e246e22486f6906310dc48786870d6228fc727437f839e03c41bf47f5848e2c82377cccb01c11a2e3fa84f688d704140cc422b89c2369a0d9c0e103661bbc224891b0c7e0fdc1fd83f9116a209445e81dd0ab2260429c8533106208e4113822a836706cc07088310472089c37780e10892246c1f483f101060d644f4846b0d15246e31f8bf11022077448d468b87f20fec31f844903ba15644a389810a7214cc115c68b195220144018a670e8e2684115896c8d171e0c34588ef0d7601740758ac493d30fa4449839f156a27a2377c63f1c162d5a235c88b08d60e7c3c9838d156a1bbc123873f11e12c2e025804509212b96196892493d30894486483193f620c428e494d8ab204924a3cc03172a3a42448c1cf01e22eca21dc43b02710c6e18d8946900f35843ab47f589ea2b9407e846e8a371fe43334377848e1cfa0fac11312922c2c0fa8376886b12f424084bb05bd0c2e01f846e823b1af408e42e99396276a070c4370d0e046407041b3846227a208cc44900450386185884f0a36219440a885910ba112443080e110a60fdc4488119036621545d18807102608e417441b390c203844298435109a12245a4886301a22ddc2a683f70ab210dc1eb81b310a2318c19185d1129a091c69b40e189121a1c1cf87bf1692218c2d58ced04ca34dc18080e11b361f2a28dc8610616213c28d844910ba216440a885307ee224464a811b10261dac3a387530fe9146e33184490d0e10dc1cf851b10c61ac4676451b873e21842ac84850a362e063fc89fa96bb075c5ae8444861709c457a83290bf21f9c3ee8747061527a631f8c510c1227a44fd4b7781fa04143e54b5f89ce1a0a5aec32919250396072854b0a8a260a5a5c0691b4d2d265c38860968b012c024859a965305ac3cd4b0b8c4225244c88c730ead2bf6005801517fd2bc6645879a833f067c5f984338c0a0dea01aca7d006a10ca163c3d707aa21aa077c49d058d00ae077802a95c70e7c6aa4929863e24a248cc0451231271e31289c69207193c48142c7813e0b1a015c47b00551fc631387f0959714cc5bb478d872e1e32560c44915812a8e0888b96953f101c5af4433893e10ca48cc0b312312a762368c3494f30f4c5714a6f80e237da2a7c3d70a9d28d60078eb0831b0d840c64a1d873a362a284c35b0a11281e25f8bba859f0f7c167464987aa19224fec35914691cfe311873e93070f4c4c149eb8caa2f0a3fbc4490fed250e6628364898f195426344bd897a250a2ddc06b0525110e1a7836883a70cb40e9844486a70d4c1bd40d3869a034a0ecc1d9065a110a21ec3a910c507262dd858481a723bc4b681c901a502563b58747087a10fc19683190129277e31f8c54937b1c6c12a49ad8b8e2e62136c359071a0c0c1e0865d04da32124ccc3a10c6d07260e48c1e931b119c2368588930b33d470a8c1693072a7c32e8012846f076402e8aa6805701e411b805900562e924abc06b02ad24ee19185f0925712a432e8af0925308b450344e39292264471a8be90d2503960b58c771b8e0394048861109c62a7a48dc9a117f5246600d8d1491bb1a0432a8b44919b171c5b248c78baa1e0a407cdd111c102d605a81388feb24f405c89da8f8b0ca41188e3e8f1f08d471f46f7822622422ccc599144919262e282b305b9153e32a82cf00e20d6457d8bc302da2872193c5ab04ca0a52189c7ad0add0ba61a582e8859f153c14fc5c70d0506ce32a86830b8e17145f0816d03f2065c04482cf03ee06cc1e042898ec2264452042738c92155c34a406d895e163a011c06d0046230c4728289053e226448488f910920d2418988050ed61d1c6a68c9b127a25a41f483f307d6039c45788d504e622040eb832684e7144c425827300e20f4c27c84f7097215144fe82cb0f2a0acc01983c1030e338c0ab83a911310c4e1448023122e01b446188e5062619b429e86f711010c4e1a4890911f22124654866d0a7214cc1898763125e25a2189cc9b06251bde01188af0512245c03688c311ca144c08087c50a6225c427b86f70ec624bc4ed821b0e9a212c03883d304e637dc3ca891b13c2023470c46f78202144c27b86f70e9b24cc46a46f7909601c413989571bed0c4e1898d408173) (ReplayFast.packedGroup 6 0x234039800508fe152c033880903321f54057446583ba1ed43cf84650ef61d7c00b870582262ee44a540e587a60d840724237865a08da36cc5451add1ace1e9808d008228dc15982da8a6f041429b459983ba0d24384893d158a011c0898935055223f447685988a6f077407380fd0f3e19dc3da420183ba11241b4873d126a25243b28a73087e2fdc1f588b511722584460416382c6199a0d3c65b06b2109c2b383d3186d02061a581dd12be2b143a289a10ade14d4556402581e20204086811102fa111471f87630e1a24bc51c83690a7e0d34012401f81e202043b5801f175611120bec319065a103a040c95f07de1e3c5da89350a7e14dc38e401b86320cb420781a702fa006c040401f81e21dac3a384f10e2611141b7836902660c64196834d069e007c20786b3034e1b640bf817d0a7e02020b1c34b08921fe440287550ed61d1c2228367065a1b8c4b68705040207fc4b783b309b6058a384c8d912790596078853d14722c02012c6bf126e1c24012816492c3257c3c78bb5126a14e4299871c914b19144ad40bb81ce02ea247c47b00b2123a3d2c0f1127916663b28ba4849f166412786a91149093e2cc824f10d2220c0788e3117320dba127c24f1bf2258432787a5115237cc4558573090a27de4fb85d1199d27de3278a668f4b07743d249618b3222965dd8bd71b4622b23d2c323144a1d9c37885d68f470dbc3a1893f0e7a299422489f70a16122c2c7478f93f21bd64b0895e8baf2bac644455f8a7a19b2127c55f049e1e3c44d424f839e093c58888a8849f1a1c12781cf1621093e41e88fd11da03c4127455f914a1aa42cc886b10da077443d8113144a252c3b482f99c06268472942a581e20d2455d8cb0849f28943b2867519621da44d08767039e15bc48e85350ada0c8c09d81350dea2ab402c810b0abe0fcc3d287a30d761de412782a50bae0be2452c5991776229445688c1144a1d9433a80f11962243a452c53d172e226c29e8b97114a2284410834901e20dfc1b48a39126a1d8c5d2c7ff17492eee43f8873103221dc59a886a9623044c390c34919e110ce21f87610ec625244aa8dad0866199a2ccc5990e422c445dd88829623193c354839f19da2eec45584490ae622a42428ccf0ba2299e656869f07d22c424a0c23512823742390cbd7115a04a42cc8883073e077439088a90f7e2fc45f2835906ba020c3c3864514ce199c18887f9159e366c4a7837711552fc61f48427087e020c3b18be98c8a382a5f2c38f156a0e3408488ab048e12146ce47218892220c45288a110420dc42d588ab0ae622a42428acb199e2e9c2ed85d308f611e43c487830e4223bc28e8227126e09540868d9c97af0c8c6498a24979711a4233848c8a2f07742b6856f0a2e1afc3d085409787355c3c145998b321aa45e1889b052e020c1f588a9174707745d14bc38b322eee3548297010608d45cc8a508b331664460889b1172209445a8b3583ba28941918763134a299c59a892f0a7214cc30286410f060da407582228b3307742cc8bbb1296044c4544bbb8b3222b445288a110422ee61cc8763125e255449e89db1952199c33680f301d62ece11386430a7224da1ccc3f507e60c845d288050e8e24f44ed80f307312e965d483210b292e8e089894a973324d43b28a24972f28946e48762972b154c5c5c5d1194119de33b893c929710fc4a587f68afb08e42be4205840a07f42c54b59832e02fc0c94b57843624b2033c067047a0102448c891087d2cbe2428cf2964b0f5c520c42706b2290258ec349069622c2403c627100d2c462a98e5c891f37bc2474b07884e0e324adc95b0ccd2c063d68568955b15b402e8aac95fb17dc2b685d1162107de06381f6955b2c942af4a5387d62302520c6a10d02149471c867f0b72262a4f5c2cf13150c1e2e083070bd526ee3ef85f2931712ac0098afc84f308b413c494d83ee2f4a344c0a1073e367c6d98688912328e43b1471d8ffe309233dc1a1155919de08988d88b6f16e42e082de8a9f14b44dd43f797e218fc48243f18cba37a21bcc197032602440448eb6862b01c444d428980e21e6a111c6bb11de088c1b3425f801a00143e541f586f20dec1298251139905960b2817c83b3262c3d541b394ae03c458040e18c96056c2ae8a41076100661fb8019036603840ec808304be192c13881f502ea07744b2871d14a5097e3258449091225943b0899117ca2e8c349890d0ba237320fac1f512360dfc43d41f5917a0a2443641d989120c546fc85ab0892153c0ee85590ada320c3d587b70f5a29944c881f51b861dac4e98d1104be2e2c0ec86010c0635e41f8454f8d0e37e42d5865511fa23b441e88bd03ba224443d854d07ae1a0c2a785b90d32185c5c4454f8b5634dc2d082470ae22cbc3a5874f0ea225244e986f113421d842c485ef149615b42db84790baa2dca18ac3150cf6246c32a88fd11da20f44868dcb0bb2224445482c710f60b3c2a686830b8a318c52d85530a5d0c56094839f0f7e0d642a7865511fa23b441e890d0cee22444548315058e153416786830b8a07244be8a5a918f16ac3194891889207740788891012a39745ac82390f6e204c2ab860511de247446386928f8b08a44fb43f780320fdc070463984622ee45e4454f8ab239721fdc87b10da378c43e43f981e227da144c55901e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74406944038076090a105c403075e0bc434941fb841622ca0fbc1f70076039c10d84ef111208fc1208b7f041a1c142d6862d0b2207ec08383a1116624e450288e30e1213ac2a4854319fa2d92384c6850e121a020fdc1fb05822224073882d11b60404038885707562314030837106960dac39e87430eaa1b2c49f8b6f04f62f6c195831704b21c6438f872f01360aac38688e30c8a30e2386c54d13521a14384c65309cd1c1644480e70e0a040403883ab118a0d2c1b58743127e33a4470848915a91c162248107028e0e8445983490a7e1b36506802289df07dc073821b07520e7c459892d0e8624fc35e84ef10e11af601d80fd0f4e08ec35e889e89df039c459892d0e8a2a0442b820b9962237a0fbc03b043607dc105823b0f4e03ec07e887110ae039c36684ef11be07446d188e3128e1b7e2808de68d9b20d466488e08b333aac472420b913e16640fb803b0436090c008820b020e039c22484d311c237443e1874706da0d241a588b3118a22dc011459983ee00ec073821b01fa1e9c2cc88c506960db43a1893f0d7b37445c988e08b33166434bc8e3140a0dba2ccc66304250d0e06c80db07e107de444803b043608fc1208b7f0416083c1068599020201c434b863d0d7a194432984e70a9a2d9404882e1068605cc0fb81948d7b23141a58da88d2f23141a5861b12fa13ac5af88e30d231914628459981ce041c2cc861b12fa13ac0b88b5f118a1f844714599889218f42c28a2b11c5161632780228a7f14744714519893a12a42e645178caa1a021ccc65d02e109e618f827885db1a4434b82ed1a090dde2ac861f0f6e1e5c3be848919b62e1c2b6853111c207440e581db10e21464286812f0732145c249847706ed146640987c3105a235c30186070a321a444ce84af0b110e662ac87b70ada07444388b8711c2076c0e58cdb0a62187c3be882d11ae0424089812f116614fc1f483988a7f3484249847709f6146e08280fd0f4d145e5c388e10ab21edc2b681db0396336c298861f10261e5c343882d11ae185430c84d90c2214340848113025e22cc1cc83e9071e18bc31885a1171217442dc8dbf0cfa238a1ccc8130efa263c1bfc4af09250dde30f88130f2e13d427e861509b21384082850d0f4e042408988b304ce3a3c69040e581fa0392154c25d1469093e00c86af113d08de32a865302e5073e2898da6834f37b40a941658c8a31620b1c007090104ce2138411122e0064471412d83561fda012c5610d4d007e343824f0036193c354801f185e21a40e7802507aa020c078834b02650096354864f1c7619fc34085c50a862f9a00fc01b0d521a1c1278437025230bc00f8df903e6077404080830696009409680f102c614c42b789790f6d058e1cf86a90c9e1a0450085c705a60b5416c84cf158a015414980c900a209845668b9f195904b622486a910fa3a4c2b989f6804b0d2c0ee883d11fa21ec078802506d1020632783d51481007e00d824f0d0e1aa4617808103ba2c74041864f003e04b4078813386d21d1449a89a10eca25941f48b3c825b0774561886c803f22f400f887a81031aa432783d517a238ec34085c503ba150c71984d51622296a012cbb5126a0c64040876517ed007e1f5837e803704b444b801b0106191433388050ed62fdc3a3881d1116223c1a5895f06ce03cc07582270d7637d4190883a803704b444b881d1116223c12782c10d0e04a41d6816306e2224c0b28869039e03c400f88050cce32a43368b190c0a14fc1b487890e8a24d436f8a810d9a1d9421f8445004a006c0994165884e0d6432d8071034e0f4c4fe8afb0cd2385c3c58be70c5218bc734401f839e1dac00f843e82c704b444b881d1116223c44281dd0e0a224a096c067073e0594041834b0912058c48781dd025a37e443f891301e233bc562820107d20aa2096c1dd108a23d41a58175025a259472e87610ec61d943b485550ab61d5449789d30cea26841b3895f1af215bc11380eb0d7a1ae43d083b10a821804689412d83ba211447a890506960e7c22483e907da0fbc29b8913040203ac09682370d820ddc0798d7286ef121439e874519fe1c5c4d085d3091a11e428b412d890a042409683931a56091c6f5877284030d2c4af8cef0e7a04244a783770725058e04181dd040203cc07580f1114a19140ee859908920d2c28d848907d20fb41f78537073216140b1459997f6382c3d64585808e012c0248d9d1081146e5f7851a82c7077432281628a6f0e7c2d58265156a185c2d24399907a23f4476890d18b22b9473a420183ba19141a58449176a257c3c78ac50e7a1d1449a85390a6601145f789a10eca1ffc5fd8bf718490596033839f049e04a432d8359084e375c2b38ab50f0a037447b82b30bd61dfc0df85610b0a25f2033c06701062c740b288b5104a22e44608c9d117a077410088a501e203cc07583ed07de058a0b2c3eb073207740b243999746243a0b2c3eb1149019e03383ad0d0e07740b280f101e603ac43f8873103221dc43d886d0692044c4a583990ec624bc4aa83671952199c5d9866c82fb186430a879082cb14dc41288b910da230445e853d02ca22444d2855b02f914de2cc870908cb044c48740678cb6093c21b812900e20f4c29b80e508ca001411e808d00e61b64033800b05660b6c19c8a2d10b602ba033c3d3047a) (ReplayFast.packedGroup 6 0x9b606b88d10696039c080886306d21cf43a28935132226843b2825b11c20f7435786df0ab231245c7856d117e0fa40e1839b08b9096e707861e81bb238430f88ff1311036635589ee81af0c3c45f80d911560ad4489825b10c6039c48088f110822cd4470839b1422042406b83cf10fa074429e8a390df604d206bc39b1422035c1de841106b209b43cd810514d6321406e89fe84db0e6c208878504d90c3e06c88ab056a244c12d886301ce24044788841127a2cd4187893511c221f43ff810501fa0f3c4fd86670f36245451a835f0d5a1c2215ac25b10c6036445580e70b1a23840ee8baf0c3d096e06c88ab01ce040407d810310fa0ad445f830f1226096c44a822906de24d43b2858d1d1623822c6c65507a21abc340425b8752096a187c0c30abd096e45f83490f36112442181fb00460f442c6825a856b040c07d879b020221f4073830f112a0e7415a430f863e08a41b789350eca1ffc2af891312a61abc54a88e0856b0d7c224825d160e0ef4011425b915621f4421825b15ae079c22e86af1226157c5f1880484b70d7c22c85fd03ce096c15a892b0bd20c3a2c6c5130826279c2fe858c81b32bac43e8449111a03640838afb122614f43cd80e70cda20143a3836f127a08c44a24afb85820eb41ea866911b9036600880d8911b2bac43e82c1075a039c0818863111a244c1ea88dd15ef1abc47080190d522452446c1d10a7a24341a1851f947219dc37d88bf026a10441ac839b18210d0e28f88e081b32bac43e80e701f6218c06c88e10686244c29e851f8c3e28e43b18988868713841b083d50caa0d0c28f40d995d621f406b80d906c20b041d680e7079a223448a8af712261abc46e4af794ae20143a3893d117e10441cd8b1e95d7041407e828895ab01c40c9846b16512b460898a7295772af44314aad879e10441044a8d8112023404889e70f3626d46454a7b89060f9c157818505c129ce61583490892388409b837d01e603ac6b44a7186960eca1fcc06107f1299e08981dd00c22a9a520c6110785015e18f8056936f192c4db4a378ca619445114a358c8a18fc468841712291016231845d08362b5a070c40501c128be1ce835b04ba16ec50e4a2b873a04841ae8db9143925ce1d889730ccd11ae046846a944b1ab43514a0d87a60f9c0ca49fd8cb2195c51149b58cbe19745114945912a2bdc45f46698d5e1a4c011461f8032007c48a45cb80e20f4c213835915f619a470b8944825711241a4893d0c3e04ac2e5453f8afa26d2245c27113ee08a44fe853f0892008c50688b30d520c7c41688d711be0a5c4388ce30e7a1d0c53286cb0e6a24fc13c827f00ee2f6c5d0858f0962092c2458607160a142a506c6a906b20e846dd8d89160e167c2d649fd889227f4343802313ed27f63048ba10f861cb413c8247069222cc1a588c5068e2394583834911660e844fbc9f717421f0c3968229197e215a4fbc2290c1214fc18f885704522f043048857045229ec1b58295118a039c10786550d261a04472828d09fa11dc5c2498f83a20fe2221c0eb088525e6224834b0c9625ba4b0cd751aed1c366d384f9000e1c324a5c4dd09b6251e6e2858886f305b40cb8379011a23ca349c64f145d082e1058027080228ec71a8a430d26032c0fe85b4841b2dfc106830a924f2c741b348f78f22227a46cc499131512c616284b10b1d233600f89108c73018431c48b587ba15344d48685114b1844329865109f623a400584808c3f009c4b642778c3e29944c88276851b1a1c244862b11be2e1c47086b1151a215c1bb872d0ea613c43a3828d114a0a561b3836f069603c446283d710e10a365c388e10d0e215c224882d11b6086c118822711120a5445983490dee044c204840706fa203c146429584ca0c0414a48a5970e23842ac8449116a319445285d1118a169c38e824704ca301444448b588921814300860306d6162c3dc87c114ca2684286812b0ad9229663285d10b4e16842b886170afe162c3dc87c11322268434a856d07d207441e183c510e232140b689ea8d93186426c86c907212246195827c90b71cb45bc483d8c9630b241dc34b0d21203e02e81db0271201e0788cb08f430b5444447918b8a23323c4c11314ca201c67f8d0b0a21051e0118d89028e28323bdc1d115a11c7662488b28e1b00cc0d347098cb60f0c18386a08baf07742eb470780e22142382c6bd0d011b361e88e7e8d7b150c6ad45798ba615e234bc34b12d113be4f3870688070acc19d82e087cf0f4c24182af1c51039603880e5020a1e9a16ac89f181e2eda107c0f10a9a21c2069c0d303ee112401d821b047e2dfc107868700460f9a107c1f701a608fc16a803b0482083c10688e50806039c10d8696880714043548cb309d619f21f3c0e7020e0dbc1ef89351c4a238a0fdc5131955034e0fd80d30476227c073821b06de1d0c49f85ab101d0a36493825683f7034c008803b089207dc11d81fb020e039c10d836f0e8624fc35e41fb8202144c36683e681a7039c10d836f0e8624d449f87ff01a629c447140d383ee00ec3d3840307aa231410d80d301ce086c1b78745150203f443880fb10ae036c141828d11be2e7427740d381ce0dbc3a28a8101fa21c407d885701a618d41cf81fa89df32c445940d381ce0dbc39e899101fa21c407d8857089220b446b8b6717da)) (q (ReplayFast.packedGroup 6 0x14c422488f1108223441a5825b122627e4322878f0ff220144a4875513221dac3a3896b06ce087c105891504fa335c470427d87d62d5210fc0a3112a23441a5825b122602e429889f9100a1d1c1b3821f10062684396876b0f1e039c06b8863120222fc1d08513121a336c2b78565122a070c2ad8cd702ae238402a832906422fd4055827c84b7234405180d710c611240a3825b11c20a2445f85ad177d0a2646880d710c6112412d88e1121a02e42988cd7122a15644db826f85a2204212dc0a3112a0ca412d876d117d096e22480d710c6051c4a9416f8c96082a051c0a31226035c431844902de008c1d481fa848b25a411a8b0c82df035c43180a3122602e42a18549144628dc2988449028e335c4868953056a245445f88ab19b60d246f08968826b13b427981568147035c43185130172035c4318531014623443c780e713f220143a38a5106961ffc40086f10bde17441d4880313421ddc322813509d22d2c0ab81c30add04d606b8863133e02e429884491036243466d8135122a015412241358aca124424984ff0b0e25d2051c989014604d406b843c8147112406b88630146008c32d88e1017214c448088f11086210437a806900d622fc516866d0fd220140b7832d06321dac3a3887d193612520b7c3d300e22bc209ac0a302de112406b88630046196c47080b90a6219b4402880110061dac3a386f113420c8415d82390fd217bc18883190ba20a7409a836901ce09162b785650386154c0ab862b0d3d04d632d890111e221041a488ef117e1b04213877f0336148c01240a38cc6035c4318135014605be10d82ba81470cdc1e683a30172210c17280a305ba13042a882af136a149c2fe8245149209bc2dd89e6826b0f3406b88630cc602e425f8135014626c42e440a3866e0f340f580a3051224844f44135817212fc42182cd047a08ec2e4816f0f36260c4d840dd8892051c4a840d784b6035c05c853101ba0c3c48986ad025724545308803134202e42988cdb1219037606b80b90a621abc3568913122a28e43c78a610df623444028747127a22fc1cd84111422042409a81d110fa152c1e781b7136a0c0a06bc0d7017214c406e8913068621f407881d1025628e41d286fb152e2252187c0f1061d037605c830f01ae03741d2889501720df629881d10ade316c5b442b587b6379206ec0b90a9a21f407880dc81af0d0c43e80f101ba243406b8913068621f40e880f1025219dc45f8dd311a20d2c15a434381ae244c2a680b8861f153443e40d781ae096e47081dd017214c430f832911cd04ae05c853101e20d0a06bc0b90a62035c43e80f103a228e418940d7921a02e429888f11082152c2a280d7115619b440287b10e8e24544fe89691b56181473740d7817214c4224890111e2210c42083d90b7e22fc1a4811301ae1fe4402880312921d1c27889a10bea0df41b3880f0ade15940d682f30255035e298866c81730c3c48980d711a21914333825b11c2147c44a83a5069602e4431890d0b9623c442188411b46249443e851d06221ec411a891511560f6468e451f84b62384187891301ae234432280b910c624342e5890111e2210c0308c4d11562fa43a586fb16d221f41ec85bf15a222fa12dc30f1226035c46886450172218c3c0861e81af02e443185cb01ae238400c861f04b60ca448a87670cb6236206bc0b910c60c3c489890d01ae21f429e80f103a2147a06bc30f1226035c2e5888d131322ac4a2c235057522361e78843111a07940f6870313ce116c1d2892a924301c44218a8c8b970c3c48980b910c6172c3568915121a18fc47888410cce1ec631f87f91322315c40189a10ab2336c2b685390a66076c0e5899c8b970c3c48980b910c62404478884111c21ac430f8b3504b60ca448688ab0ec624bc4aa86ef1952199c30286450c860da453388d10f0603c445f84ad0b9621f2187caf70172218c06b87b10c3e238445a887d01e21634468834b061e2432344c0a90d111ec605c88630f62238400c825b065224541b2876711b31bc42eb47b18172218c03080d7116a21f4118898e8173035c224851309fa2c9c27b861909be251401180b91226051c501867d1b5616e446c40b981ae144c27e847701720ea43d88894817325144708989117e006406b851309fa11dc4b8890d089224044788841034e015424987730efa1dd43bb894914ca1dac3a389550fbe24841908e7313b624f4654809b01721f5c2f085950bed262606b8513128a238427b83a10892254c0a38913004618645348d33143a1bd4738887c928b035c28984f709b218644868449157a335c0a38915122625145c0855914ca26442868c9502120fa4702494581ae0e9c2248513157a051c4898cd7122a13f423b8971034e01542498d530ee91bd603586f506ba2872495c5df112923fe1ef898685db0f7c4f585c5130d07565778cdb0ab214ec2b681d5038e267417685f6911b0f4c56a470986522a5237ac39d108601a4035879b159a1e122f4c18307cd16fe1cd8a32851303e407f8288828f1abc354802281af243406b88d101ce051c489826d8c8a1bd4333414781ae23441a580e7089209b443e830f11c2037400c8863122a051c0fd83a90b590c3e3578abb056b0744562867706d2018445f8745112a0e6c54089a1026a15b408485530ab2052448a841d0b7d) (ReplayFast.packedGroup 6 0x20cc41c80430c7e156455e87cb1a52319408986f70a6614e42ea85dd18de10244d9404d828e05dc007800d000a1e7c31380a5009a1e9c0b98abd0f961bdc62483e901061b341e8858d052e0b3453185bd078105ce007800d000a01343d3879f0f16029c0bb805300a21e5466b89030f96378c24085810956041c52f404d801e001400681470f1605dc00c8329009a1e541b28c890ba2352c5c882f90fc9051e0bb800f001a00143cf86270b22005c357814702e61f2a2c8c005001e00343cf80a702ee014c028804f0f4e1ab43ca86210c7e2e1c2ac84811a5214c463285d105120b7431589c8809f003c002800d0f160ca4652804d801e0014006804d009e070c0eb81dd0f321f2c2898a20860f164418345378b222e7a051c53701450fee2c883fa8b97231c05144e389c6028a2d1c5a3014507262c881c88b932ad405145bb906a028a193c327014516b64e180a281a3034405143018602028a2d5c8bb0145142628480a28b53164452a45a78b222b6a2d2c5911be516866ca80a28b3f2b3c0514587914e028a2c0ce5b014515fe3c680a2861b0c3405144d389a6028a28fcdfb01450bfe17f80a28a3b2b8c05144ff9902028a279cdf9014513b65c480a289d334dc05144c799da028a260ca3f0145113662780a2888f2974051443d9646028a134c2690145098e13180a284cf099c051443b8b3e028a1a1c5e701450d062f180a2861f1604051426584ca028a181c5ab01450b762d480a28513169c051427d8b4a028a08bc5a1014502e62bf80a2814f02e408b849f093a029c052883f0ac205cc14485c70d5e09f440f83a519da0b742f589c484fb208c0bb811300c20c7c59887230e562524540827c82e7003c002800d0f4e0a6c194806102e50a2605c8177022e20fc089849f00a601441a2825f10860c0c40f806105121bec37f89d30de217bc2e885a90ae23182181c3a505ba16ac623425f82ee003c002800d1bc62e1c242881f0f2a0e9435683408173205c04e881f001e00140068117097612fc28984fd107e04043cc80b90f4e05161948b5c817305dc3138513009a013c1d38cd702aa02e442581c31aca211a04ec3a909a6027466b830f0145045e0078005001a051440f825f0f4e0a6c40b83a9013b029404e804d009e144c50581168537003c002800d0032007c3ca424380a201341d2829b066e0a6400780050485097e41f8145103e0e94007849f0606097c16e86ad19da028c242834199da028c0bb862700a201343c487b90fb6293c10d8d030bf10b76053805300a2212c2f68b8705b90c0e0a2881f093e029c029805119ae17b418782dd9a6e210a0b9c177022600640078005001a1e5405380a5013a077409c843b0dfe19d41f483eb0de21ebc522865b15f905160bb8349028a211c118851c828b003c002800d028a1e9c00c87950c9e1aa42a4867c828b0c0c0a28cd7102d051641f8343060612740bb80a7014a02742b081450c6205cc1a88a45057f105c32d8a2482e705dc089862700c21ab40b982890df21bfc4a486f106f60fa45b586a48513127c0078005001a04e409b81c303a2039c3cc828907b22a2a0b9c1770226189c0308271014e02744118341045a0c7c554827f03861c8c4988460828b05dc6f188430226018418186ad04e2127c24e80a7014a02740298051001e00140068c470b4a38741208417089a113c2238cc3057e05cc16e80e701e205143cc421f882e087a1a1c00f000a003418180610d5a09c424e8177014a02741208637107e15840898cc301ce03c463a8799144a105c226844f088e05cc543814486070c0c0bb800f0686097c4258621014e029404e88331072010c41f81130ab2312437b8a450812131c42386eb18de27721a1c84b107e1564289800f000a0034027804d074e05dc3108155017207ac42387990c7e14f469443038606212a187c84b170e20fa181c177049b0934590897b0f8d0b362a1830e851315142a584aa84fb05dc419883900c229ca05ac1db0169096e0798c8c82ef209c0078005001a0b34144827d04b6192c166834b104e01440078005009e0034357839b072620fc1f48559144e204c40887470eb626841d8856d06d205dc07388b50f310b360078005001a1e9c00c827d001e001400687950f4e209c16683a1073e0c0a187c54909550c0e007825f103e1aa4327832905a3175c6488ba8859b09f4002800f001a1e9c35482cd104e007c4a98816859b209c027805107260fa468c42898f2a10741cd8db484fb211c13e882f107e0a244178827009e01441c9841d10960fa412d8645144e382c40542898736209a13ec00f000a003400c879504fa097c423801b04b62fa4708427d908e096c4138051009e0e841c983e9051209f44024289809a003c002804f001a2b4c505879884fb0134027876b0e8e10fc647895e84b7209c05380a5013a01440078005009e003452283591bb6212c1ca841100321e9a10fc65b0d41082e32d86a10d46082c4f283c307820d842a7420b80220d7c2a783c48257193c20e86ab0d45035e3358a0506d902e60a386368147028c05c892b122502e606b88630416112409580230cb6028c44a88e1065202e429881470a9a21f438481d70ece1da437889a10bee33942b5412b81ae218c1d380dd1226035c43180b90a62335c095420b8146225406b88630172))) (q (q (ReplayFast.packedGroup 6 0x19bc339848909fd060648b886717ae364427388fe82e7006448b81dd01ce140408280fd0f2a05cc30c84df05da22bc6c98ce082e700640ee85ad0cd6020c4618ac31221038e01a84490046006443381dd194a006418c832d10ce077447c8849121211242b98173044e2444242818101c61eac3db87ad14ca1d1c4e987270886251a0c0c5730ba6333a0b9c17317b6174c5cd41738ae60c6419681dd11f22124488848501c639143d640e38ada15bc58284af174d024e29c856e80eb38e434085c5167d00de2ef8916806b00d447185df006a238c472863f0892008c46b882d10ae236c44480371166166437588df0a6614e42ac86f702260ddc632840909e2203c4ce4037873e3aac03a403591ca112401180350c1e18f432a8083006e1a5c4fb873d0e86222449f8dd1060601d41cf84e3116501d62dd828d098d00de2248023006a195404180370ca6227c1ef80e2806b23942248023006a020c01b854d10ae237c38e809300ea039c27b84990c320bb444f81730d2d01d646f807510ad024e46f8857051a0ddc4d48b870e5a0f7c26087a080eb0d2c0b98368806f21c442b88e511be03c41a583690e8a26840e88dd4806b112401188e510ae00d430c835f06b222cc01b887101e2237c1bb84f1196100de2a68297051a160201ac6630892008c4728075006a153414b83d7051a024c2c0889f0426122c4444035806a01d41d688e50892008c4388181113e23dc1ea85c70a8600da01ac035113e10c443881818892008c42b88e5046a237c078836f02e71d1c1bb403587aa23fc01a407591ca1124011885709b2137c46f855902e621c407881d1037206bc2988d7b0ad21edc3a3871306de060410d823500ea29f444f41af8ab2215c4bb81af113d06e643880f10ab211240e88cb5022622cc47b8377170e1d1c2798e61111106be11a87a282e7239446f85590892008c26f84d90c2a198c2a6829707ae0bb441b824f051a1a6424588890426146c27e8477091206bc072c303022d038e2248023113e024c041854d11ca215c47b88ff0d0a184c308865118260a3404884f703ee03f45438ab705f62a1406080e5032a2a0c0dc80e281cb23940b981b101c70e5438e88de818308dc02780c70329024e2a6866301ca20dc1bc8790806f23741468c78806b2394224802312ee2f442a485431af60a343f680350c920b84069803701260d841af87a681270fc41cc80e31b4d00d6224802311ca2f4414689770a8615243f68d7b0a62215c43881d101e200d40498b830e89024e32a836b125a0d1c459801107860e643888425000e1dec0278241018229f201ac7ed0caa086c1188a7d111203043f78093006a001c27c861902e11e3633d8d8489c71004271404d8dae11ac0f284750b7a01341578809148213ea3c4c3cd059a0b6a3c0c6ad083a11823bdc3390662013a0a0c4d704c205040a447678ae615e45bd85970f060bd44de409d96b202740c9475b8242159a395ca8505bd1c8e1ae8e628e0725243fb46f583de255a379c1ef088d0ade15b804e8daf0b3423782c902ce16aa366c12312c11ace187897d00211a96138801e89470e5c2514691861636da346c177015d106630c84d703de1064057466b861e19aa345ce351476095c0858bf88cd70d6c30d443187ae261a0e2c3ef038a10fa182c3050861198602883c48cb30e8c2288b7d094d189e091804e8c3f250404145fd874a131a2fbccc10f8d17ae114831f178239822f4c05d0921179e532894f1875004600882b100e205c2061c0f10186295a277c5590ef50d161608344810b202404284ee880b014402787d508b1001600284048bc700144ec45d7800a17a22dfc0050b7d16f60028a7a8b5700145064403800a100a277c00509dd0de6002837887cf00141f3420d800a08322c8c0050d190c2e002830a8b030014345457f800a1fca087c005021d149600285aa8a0b001436b44d7800a17f2255c0050afd0076002801c894f001456b44a5800a198224dc00517d5120e0028cbc88eb00142414447800a111a239c00511e511be0028702867700142374315800a11d2189c005094d0be60028472859b001419d429b800a126a12fc00510e9090e0028ae682ef001456e4173800a27820a3c0051599047e0028a2c820f001450a40af800a283a053c0050de5029600284d6813b00145044053800a1f8a028c00513cd013e00280ae809b0014082803f00660d1438186b2808722c418a886c8037011c08f400f8aba2fcc2b4400d800a003c00b84a5094e00643ca864f003e1aa400684d51b562da42e88e6b0dfd003e002866308e611d424d84a5094e00643ca801b0f3e077403080430a621fcc0738677158a1ed41a5800e808737240ee8312801f1414464400d800a04a433186a9001e1e9c00f800d0fe6041c72a806103ba1f143c3400f800a1aa450086930936129c1ed85cc801b001425380e701e2373c3f94005801e0034002804304e2013c3e5829b0f4e013412f879e809f0274021404d808609c40078005001a0c0c12187a709a20a6c3e54043828e0014007800d0f161e7c053817700a601440268017009e1e9c021879519ae1f2c0308de3022612042c084ab014a105c04183510d21029626f86590a4a1a8427d85d101ce17bc6b581368087003c0068005009a005c02787a7028e1e2c0bb879f0c4e) (ReplayFast.packedGroup 6 0x245c440853d0cda1fe44a7873e850b050c057824704ba09840a081f7170e0a3a0fbc28f1cee1ab4357887b1222243c29e8d808283135c1ce81f70c4e0542057c39d0cb20a4c0358177028202ba0a1c39d028605dc228806b0539050e1ce82850246050c253829d8c560a72142c1411521079e291856082830e7414281e705260a740a08389070a1184315815483cf0e7424d8287188e129c0f38285073a048c0a681030936091c19e833706b60d7414787870d1a11242ec85f714990a1617c828509350be60a0835d06b601a417c82370f290be61ae835b00d23aa4147c525064e14941ce82f900d60a3c2cf844685f30c0c25542cd89c20be2145c2c107c108be42a884d0e0e2dda0c0c24706e632e41444173922e00065b381811132097c16688af045e22040b983e711860e7c48888c303ae112424280010e7a1d14532894f0e2e2684056c73f091a15bc12384770a621b2427a400191f221242b98403090a075c2248001092a156c2b687ab0f6e29941458094800312142b981d708920cb40e988e719d61d8429d85350ba6253c20786c1015a00042be4403863234b21f3c1d711f22124488848507ce32943f8832d063212521f3c5730e7a1d143a18935129e2a0438b893f0eca248c2628c9b064210b436a880700c634aa0b9cb6709a605ca166cb370fce1f743a389d30b06374428f88c284bf18ac3178022845f250c0dc84df1ab906065b38181045e2cdc45783d507be23544408bc913961c22117c2310fce1f743b5874713a61c245288245058e23520c0c22f004618bc0c0422f8c5606064a18b6708920ca40c088670cd214c42a6888103ae239a0c0c2310652049471f86391976154c44088d5115e06040dc4085845e03cc496404d985615a201dc1090e0500be026808500e200bc24f84a913061e54159808d0f120f34018830b00760b341f388eb04bd0f9e32e84131c3e0b2e22c845f0c3218bc27c4085830e0f9a026c071005e127c25489830f2a0acc0468789079a100c185803b010900be1e6871d0dae01342eb802f0596197c0b685ab011202342398660805f01c4048819502d6059c3ca803b160600bc17282af096e0324027404d8e3a1b5c03883cd14de0f9c2de847502d605b420987950596171c026471d8a961514165407586ca01d433f471191ca2d9c1b282b516ea1a02119c23316d91bf62248aae8def016c44846f58a8e3a52346c6f50d1903e607f80f90f291bd61ad835d0f291bae02883c28b7f28c44ca8b8c85ef0bdc1ca454182ba057c35a43ef87de3262265c54109921e720b0c349089226fc72b40b387b216fa029c65b00a50086118859d17920d2c39e87430eaa1b2c39a893f15920b0c1628d2709620084150869901660fbc265816107611b9e29e8740813b197c0b6809c8d9b027c36645eb81e217aa371cb6f169e2d0236dc5c513591b664b881a68d9f26842b546c580320ca4191801f115d016624287170e7234ac287851100b213742ad86bb07ed019e0338bc28d83019c3b341d580ce075235fc067129502ae03380aa8d6b019c49b41f580ce07d204ac0670129125603384948d33019c48c468f80ce2a722bac0670ae91a2603386e68ce7019c37e466b80ce37d2324c0671b89189603386ea8b5b019c4ee45a180ce361a2ccc0670d1d16560338c248b03019c6a1456980ce35a2297c06712d914ae03385948a53019c638440d80ce1032285c0670db514060338c6a89cf019c61044e380ce3032266c0671365132e0338bc4892f019c24b44c980ce1ad2257c0670d7d122e033877888d7019c36243c780ce0f1a218c0670dc5026e033809a885b019c367441b80ce2cea207c0670f050fde03386c08747019c4e6439580ce103a1c8cb8714b506964cc8637074e22ca08ec047034a04721bcc0a916650dde22e8463083611ba17dc5290a5505be310816e83eb18940fa42ed8c8a25ca0cfc1a1033d0b860248ea482830e8c0a0428d8c462742120c42d0d11008e3318022846f0e6c3c041f787461bd20d7c6211079065e31089b6800b0e5c00241818a8a14ba033c067111e08c40c0885d0996132422488fd16821dcc3be8a650e8e142c3058366830306040cb80dd120906060c08905032f019c2ef888e83030e9c46d80191212019c44784cd0d520ca46a587e70ed61d1c54a8bc910ee0a5c041406783020c0c033890500460ea40cb885c804736245098022832f09c41d288db0032007c484406784e2198c0cb83a9074a0e7c42e88db0032019c4844197830211240cb885d098e198c18184cb0992122447e81af0a22042408988b904ca0e4430b827c835f29944bf87ab101a2fec1fb81dd12121ab446d419783020c0c4cf41818892133426481698ae6333a071c8d31792225a063c5c50b4100d618185df1131008e0718035003211240118867122e031c48881dd02d230bc0fb40c7806a038c2248023018e05ce00c886703ba24440b4c88101e219dc46184f3113208c454c40c7806a006448b80e30892008c433854d02e606bc0c0800700122f5c6c883df11fe171404681b908d61b640cb8a5f02d20c2c4a680a1018e2c5a0dcc8ff059e2f720c0c019122e15340d7891110ce07740c0800d09c213ec66a81b905da07de5eb88ae837300641b0835d01062b0c4614181922e15340d78181093a120452f41af9286)) (q (ReplayFast.packedGroup 6 0x17f4276823f0c620e7415e837904320bf4060439d88c6116c66e8474853703f4082829b0b99084e127839d0a3604042a686630dbe27dc6ef88890606084c2d188c50ba21a5c5ef85ee873b15341f083e309ee0f9c1ce43ed846a163a1f3cc130976097c34243e388ee1534331824f0c2226a446f84bd046a163c0cc87c10f7a070c4d087df0ada17e42ac8d9287c3153427d84fd0c220e7612f89a8870b14f4368438389c2049a1adc52d037615821aac5b30b610cf64a789491246094c1f98382817724e405d8d2683a71d1c3b5809503a639cc1fa849483f307e407f847286730d0435342758e360fda031c5ef05de124405b827500c61b54216811b1d2d0cc62c48c3d0ae61782186c16f14a10c263208643081d0bd61aa8e50836306c402742e18b921fd41c642d189ca2c644148ca9081d0a662cb859b05ea0952141c44305c20d342c9428187da125212ec0b91c81093e140889b003a093c456825d05321ab414188af018621aa14cc25d049e22b400e88a11042227c35881dd0d8a007c5d48763125e25543778ca900ce14e44d2428596821df43a380850e5a0184371892d04f60cac0758568850700741418883050a0074140889b04ba093c45686ad115e18fc2248303091222a42ac891b189231941f480830ba20f3c08b82890c1e185c05c84a08503093c456825d1142208414c889f0502220c7078763125e255416885390dde32a403342d18532227c12e82811106383c3b489a11a610a6612788ad003a1ab4457863f0bbe249415d8c5511060c4410d85d9064d007612e824f115a0a0c4418299113e17f42b983a5115212145d3847908f6169466785d3114220846d18acb10d6103c00e82bb11de2274113857d0c8a14a4086860c858f15a4075841b19850a7649789d312aa33446058d2717b6355c324429984ba0a0444182838532093e12e8283113e0a044418663049e00641b288af181e0b42141c29d11360e6c14183dd021e22bc331824f04ba04a450d854d1152184432886530d0a2d34474823701fa041414d428390d609740e882831c620fe444142838cc6093c14e889b0736097409485fd0bc6128c435889d03a203c41a58e0d115e0d94095810f06d2154c14187450cfa26846bf429d853a21ac1ee825d0cc6093c454854d1536312446e42a592721d145408b68853b22a4152825c8533177c45642618a86194c26f8ae084bb2144163895311360a64441829d115a2af444f8c0f003222bc718825d04c229b471d85cd0b9e161a12ec8af140234042a48b4d1c96097217cc54314b10a7614e8850858f2144127829d8532177c441424f915a093c6c8429989a6134414e88af15720a646c8862b113e0b1c2fd86030c820c242b988a9090a2e9c23b847905f10c2644f81011a6621aa17cc8a1104213f429888a90fd21214201832d160a278a163c573114220843338c5515ca20143ff88030bb6174c3b587130f7a26842c4847708f611e416384fd0a6222a45828564858f2084073810110d6075c29e850b087d0a7670684d285331ab455c428f890a100c66785d316090a163568e0d115d0a0e33c826111060a0c22488a110a20a0444f83d107ba0e9444e886b069603c470688af188e0da439e87450e8629944a78a81127e293c53b822708f222a424288070e4e1b02141c4c70bfa0ea444f88510503006435288ae84c319e44508231050209843a2874315021b2c49f86f115da2af442880f10ce2302c030847b16de09ec175832b1152140409b428184620b1c435889d07ba2f243a186cb127e0a0469384770a26343a140c89f194e2142130cce3113608c41b780f112a6214212ec6510b0e0d0434f81c103cd08de5c3850883ef36842b34163988a27ea0adc5b70bd9055652789d5127503e60af815b0999022e057811880d70a041ce806b01160d6c12e8b07119e03e423b814303f6243a07cc08b06b60974140839d160e37043c280af061e0c3469a84c0811701ac140839d01f21c8c0fb830b0532022c18140f984ca022e04580af010e237a045c06b050202bc1ce88a901f20d743ad8723050a28746cf833902c6127c25d808b02aa25741418d8907c5055624f84bb01161caa07cc8a900d60a041ce81f706160cec07c8293162a1dec0a38b7c81f322a414081f700d600f41ce823701f221ec2c8851302ad03e6454828104ca15cc035847702ea03e40aa83d5121e16243de87ff0abd055632d842706b20f0c1e2854f02a903e6132806b08ee233c0a180f9121d050e2b986450da503e6140839d03f501ae0a18281015e237c1ce830300d628741ae835b03ee1e7c04388a9047a08dc02781230a260982035c143060602bc46f806b1152021e6e887bd0fbe2cda035c06b013e0e74154828f047a021c07c8040851f1e7c28980f904550a161408e7714550a0605788df00322442130c79f01f20c220fbc06900d607dc3cf423786623a9a0aac30702a907de1ad8a1c82ab1a9c3bf8657150905061a58a88827b11e45d340af8a2605040578155083204f43e44155815e050c14183bd0282048c2538237010602bc10d828f12a61abc0a48165122d05265c38d8d121d050e1ce899e82830e740a484d7028202bc1ce828100d605dc1c941418a26055207cc0fb02061e7a057cabd0d5a050c057824704ba09840a081f7051e10dc1428b6701f2) (ReplayFast.packedGroup 6 0x141646a802f1101081e073810501fa081c3ca4501859a13ea276c92f088624bc4aa853f09c913ae15a8e32854b03c415244e58cce353c18444dd91ca219c0578898801b005400644db8182123226ac3d31af512ee2b78c5b152d0b0626f84eb09390036009800b001a1f2a15ac6510569093e25d84bf09e904ae095824e81830b0406042bd857a093a0adc15b049d13461608eae864b0c94127402f805e093a262c711049d130e36d824e853f0a7c127407580ea093a029c053049d031e063824e896f1acc12740118022093a0dcc1b9049d12ae47f824e89471dec127437786ee093a17fc2ff049d0ad615a824e89432bec12742d585820b52154c2a9049d12765af824e80e701cc127417d82fa093a1f8c3f1049d10d621a824e893725dc12742cf859e093a24aca79049d1236617824e88eb1414127407180e2093a239cb09049d03be077824e867f0b0419f44718ff6093a237c2c1181d11863f6824e887711bc12742438486093a217c7b3049d0f7e16089e487b72be412743d994fa093a1eaca93049d0226044824e85930b2412743338666093a159c2b3049d0f4e2e2824e86f30b042e6408d811a093a158c2b1049d0d761ef824e866f0cdc12742e385c6093a16fc2df049d0246048824e863b171c12742e585ca093a17dc3d5049d08f611e824e847708ec12742db87b2093a16cc3d3049d02762a3809c80b7016c18e415d8e7a252437e40e98a3a09f206ac35702ba03a426e80d50f2e143a169c58d01050b462f7848b099a1f4c05b8d2b0bc10abe157824e825b06b4096424185b6093a0f9c6471851049e5958127013e19820f0c49911ed0556426811310f5043e4aa82d081c3043c127864f10ce0784426808110a6195442a8401168e12b4483863d086e205442c814702aa213c11688610ab203820f0c10f086e03020aac5bf0bf9043e5a385c70ca21af45494081821e213c0a3808102aa0e6c5df8af501b207cc31e86510caa2d1c42a84ad10ce051c21b881510b21af405988611cce21342ac80e1154a093a070cb3918ca1f6c3f387e50baa17743aa89910e6e2684070807703c107ce0a3808102aa0e6c5df80d910ce043c57a8437109e205442c80b3109a21846e98e670ab221543258c650baa1774095824f063e2ce43ed87e70fba1f943aa89910e6e274c4d080e100ee12c40f0412b87b60ad438240d98c9e04ac20e80d9039310ec53f415590ae051c087884f028a0ca400c836510ce21644268b251caa2154010824e828f1aa435788670032215a040c1470736215c00c8867021e213c57a8081049e055468385d11b7902060a3839b10ae0064433810f109e02046838854828f18d463e810f873e1184433864f0d52131c087869f0ba215cc43085a7090a333a087c46110ce09042178147073e1aa4263810f0c9e1efc0f385610d2619f424e851903920b4c16c84cf185e0bec0f9835d11461f2a120c39f08c2219c35484c70ae632b457f8553089209042e888670d52193c29b867d0a6215943d58b2f10c1043e17e810f10aa0d2c1bc44618032215c3578b490bf90f1e18f85f083c30f1c5b984cd0e2a15b457781e0850319ac18c83f682ef05dc22d41c5838a0a020ffc09b099a1cc429a815f0c9a05fc385870f0eaa24d4538836f03fe0aaa177c5f905de17ba228c30b101213ec30886ea87470054005801308e108ce40380f11c5d088608988ed0dee08cc1d1822118090136710804c887f1ab45c38916885b007c427441b84d2013a0d0c55b034215b220cc4cd0a523a62209c5390cc90d461a8840114850fe632d811f0d4d02ce05980c087eb188420484e30ad2357a1f9c1d11ace0e120a5c14b0ad90f9e24287170bd2188c63d811304a2094c02c43e58c4612142bc88cb160a0a321e6c3cd049d0f8e1b986f704660e8a1f0c26707190e765e8824e867b39cc19e8760841714f40eb89a482cb1aac20b87fb0415041e2b9864508920d2c49981650ff21ffc4008227129e25bc3de86f1168a28c462a85d30d7e244205fc34b017e21fc357810711020d9435785fd06f2269c34083250a32334c26a437987b63664127416f87b6093a083c0bf10fe1abc73c85fc817f0eb433180bf07ca0b0408388810d5a17f405f86450696112440c8573126631643fc87ff044e253c4b787bd1b6212142bc86be820f0b041a58873103227ec3fc8805100225243aa89910e8e1bc42f78a5106d217640b784f310d902fe49988010de220143a387f913221d544a48645069621cc40c894514a20da4127821b017e22040b785ef10da176427940bf866e0e94356837908b60fa408383af017e39621bcc45d08c6108425343258d020ad426a401d872e043c00e8483110100760578397021e219c17e88d5086e03c435787110282007217ec6af09450af61e683db11a50a36242828d0a22136c08884cc83bf07340ef843085372e3c46f423f864a17e2109c0090d21030612780c107ba0f5c462821310ae0d2c11a8d990d2e27dc39e87431112252449f83030b16008c2b8839f1166237c244811304fa086612386fc8427144c6878477046a2c3c34b40c184260304357854d0d0a229450d40c18426153412780fd0dbe163435780830d0a286c328829b0912030456f87430d2d03062a686af1436184434286510ca6005425d84f50986184c307858d1206)))) (q (q (q (ReplayFast.packedGroup 6 0x428988671222044c22488f9109212141f38c7b16c21d443e688030e8a1f0412882530af200bc48b8acb127a110c079852f0d6a199c09685390c06278a017c51310ce022c12f836509a2031c3d2801a8003022c1b8802f006e10dc03a8271075618dc00086b080eb226403a810702e6172a083c08b005e219c03a891706923664083802f10ce00dc04581dd0cee2442083c94301ce03c424c81b9003501d644c802f10ce00dc0ee8437011623e442486630d6223342e58113090a0f9c63d87f1067a123c5b0874504a214ba01bc02f10ce239403a8b67122e00dc44c83a50b76368c4a281070a0900de017807516ce00da03ac8e510ce18dc1d28899006e239426d801b0bd605bc03a402f811600bc44c85df122e055408c8d450e1104660458ce30e861bc459c811882ab23945b38abc805f022c1a4844911f2212455c84d30ae605cc33186b11b320aec08388d5005e006c29e866d0ff220143ff87470f7a24f42c480e701da11e4363857d09b20c244b7415387a600320a1c2db0035043e64d83f6813b030400d408b8116245c08788e5013a2264461844911f221240a186b112a61304433891103ba110c27684850a7e1f1c3d68acb0af2024c20741438286219c045810f0882230a0a1c08b122e043c47289350ffe355c3b287451342027447c884903ba25945d48093119a06842ca410f8116245c04e8899118602bc43381430e8a24d44d087ff021e0e1400d4143813a230c44c80af10ce022c48b8da3003606dc46a8a510436041c0458917013a230c44c8265006a0c9c2448300821f022c48b809d118622640db874c818f0d74340867f07a61bd2045c09d1132230c063808b10cd031e087801b01e2050c33188c3013a05cc44c839f098e021c0a080c68287027444c88c3073e198c0b98911021e006c07881d1098e15cc47c884900ea05bc17d88e511aa257c5e7873d0e8a0cb4532894f134224741f2410f8cc6230c04e817311320e7c263848311ca021c24640c791ca0bf446a40b38c16180c5238368813b230c06380b3021e219c04e886700c2077418d409d803600dc709835d1792081c46a8359013a19540dc4119803600dc1ae8449091a1534334410f816610dc08c40b3818e006c461803711ca2d9c05940c79186031c2ef8917021e23940b7839b13e217ac2898866821f0ca421b82311c7e046443340c7818e00da06cc92f021d031e0638743126a1bc43b28b390e121312063c663018e3984078886702e6254a063c66302e601d203ec31f045201f205fcbc9010502c630882c0804b07f435a401b804a02fc0a9801b18fa18d200dc0bf02a6031c43f802510d22544426801b1102006465d8871056a05bc6e780b10649006e05f815312a200943fe8143018e21fc31a80d90035054e063887f0d5e1aa4440801910e1050e436802510d22134439881900c20fec0a140c78cc6054a05fc0bf074e21c400c8881089200944348329074221b40a9866302aa05942fc87e70e8e160c25080c71b9d05963b6808282ab02fc01287fd10d20e9c43883a11c9621b205fc0bf0736006a092c9d30489006e426887106e200944348e0f0eca1ddc558867503ba0ca44398061024a35f42488aa7183a35e407581ab0a0e006a0a9c02510d2177c43f40bf804a21a442680bf00c221b443988190ffa050e0a1815502c1050e0a18cd1010a018412486c30ee2054c37f8c2b050a15a42438113101d054e0a1808519a2092436187710892018436586ed127e2b24248849317b60cac24384790ad214a4551414380c21d143a18a810e2e1b2c61584931cae2b2423d832b058d02fe4368349004a0ae443440b18ca60f541e9831d10f1009601283a9074a213443886a500322202012c0b110e2006444086a5109a134c058887100322204352884d03f621fc4cf85130ae6021c0be80bf0286162443787bd0cb61ffc3ef8d570cda32a46a785f9149617bc1778c310a620c442e8819b12e205940e7810300d2084c4e781530db20e2c01241cf886a0ac43cc417d816221c400c88810d4a213411d823d0f320b3407d81ce817f11e423b8087089221fc2b980bf02ca19b43f48803065a2684439881910f60a3c2b24165889221cc40c85310a6613f427a887b02060b342428403145e333c43685d3091616043f8832d086102fe18884a3050e0a443f4892512c614c432280fb020613d4437817d0f3102c605f886f016221fc35783d10bfa39e40b28880816302fc43780b110da02bc279841106b207dc44082e1137228c20fbc6ad043e0c1c0fb40b1817e21bc05888810d5a0afc66b85fd043e154c4268573171621ea058c0b1109a39e426940b1817e112443788731032090c19b83cd10f618fc5c3855912361224181862518ca10242e885ad09d2045c05882630c1e185c2024243869220aa104c32b1609048e09187ff0f7a08220d2c24306b21bca091c371086e069435683a70cc624cc0418359077a28442238267024604840f7815700ca0f842af879884130e9c1b88437034a1ab405786630252163c2c584770ae2180428c81eb02a2055c3668121091213741f0838707120b742e88c5d06220c7c16d820887c307ac22380c500ca02f45568bd3094a112c1f044dd89ba224c2ac8d591a5114662c5860906e210dc0d286ad015e04a42ef88690dce1372285c2310539) (ReplayFast.packedGroup 6 0x21540eb8e5f0ec61da449789d3134224f449380e7004e03b427d8477123a1a3c2c4400d8082003418e854901de19f2020c1210082020c00d83d3003200040eb814d0d52020433e88530a62268c72f414d8032000400f8329179d048617d8053001a0f4c1ce80ef803201c6354800080a7152414f404189560b3c0a94039803600640388e7b0242005c0468039000228a40298475116e109c0328985096a03bc25c80408293011c02486fd1049048616c8121031a108c2128591092904d616c801a825b09d412b4125966e1f9c3ee87470249049e11a8123966e1eec3ee411f8cda1fa440184390d9d047600c800102521a94665842c82331124322834b17dd041e374866682030114024827a813b03c404e40218652008207cc3f7099a1aec1538357178d037e0cc801a81930f341e140c799c623ec71a40c58a8a006a060c349061a257a05ec57b1d6500ce1d783b10556057c01940a988860dbc0798222811f0e341c782690361019e1d783b1054203e201cc36106be00e430c833b0202144c27c40639662225a01cc08f00c6002405e86ad01fe019c05486190c260d1c2898629099e328c27c83450f52351c01c8135029e0ea419f823501920d9c3a1893f0182293c19c40c18c26185c34d81bf056e170a05ec0ff00ce0024054808f00c60d841af83590c32184c35086a307be02f42898633068a31f421e8d46817b01a41d48c9f029902a608f83b70151023e004806701fe184c1eb81f9011e1aa4005867f15e6047c054c3b91b5d018e07f80630c32144c3e440a199c639ac3a1406385b2023407f80670332063c29383bf175a0b8c25f800b0152028400481e700c502a607f808d05b22eb40278065008211dc033818f077e01cc17181990a4e12fc00583d904820c4405488970462275a054c0ff011a0b64033818f077e066412083110a621fa2039c4a3047a0902033c06701fe18642898d4680cf019c25481e903c600242b083f880df08f403940678b22179400440638bca0fe201ac4850bcd00ce24b873080631124096819f0ad90026018827100120004224803500c6006447183a70a2600cc0f58d51020214c40ab81090f521364487855903b2336a031c009006a0004018801b00c6020c325801911c60e9c47a884504621124289890f091205242ac806719c61d2446080e700de05440ab81090f521364286879314ca25fc37887ab101a0752037c5590386135c0f7856d04d2111c3d5861713222afc16e40638036144c01880010032002401a88e3074e23d44228449121e2e1c031806700de0694460406f879a0dc449c80e70e1a37f430c84df09c205c409382af09ae0542033c73d0e8a1d0c4c889a10de20752031c23101522ce201ac4490a2600c413880010032019c4f88951133e161463e807500de02f41b8809f09420bec03185490a8618641b0835f08c21e9c01a8cfa817b006c00c88df0ab2006441688d70462112409480a90bf20bbc2f7832b0baa02f466d87ab0f6e1eb453289910e8e274c693858b181611e423d86090c02181c1b68a270a1a03b420c811d0dc902f600c82ef105a235c298853b0a6a128458988c5038e27045ea40a98ab21f9c3ee87e50e8e274c4d0858b19b615b4304817906d901d600c8231018211bc59c801b0fce1f9439b89a111be0b142ac817b19b5019e000801907420e9c459803111be15640338ce300320e9c1d088b308921cf43a28075134223142b285310941019e0338b38813f0064045c8c5031201d62008991053501be2a6835d0cd1019e5ef8ad880c7128417d85490a8635ec230825d09c20e6201acb2b07920f040de80de8063000400c803111123aac2694031874e144c4f883a70012225c4a884d3001210fc48740098a260024000801900ce2af4016c5df1111002633186b100ce00d4000863f00c6199440189a1001200b4118806f0245002633186b100ce000431f80350cca1ffc3de898d1006268440086f1100a1d1c00481c319b617e462a856b0aba155c01840098cc61ac40338001074e18fc01a86651006268440086f10ffe1ef440287470ff20024224898d132218fc66d85f918aa0c4422c83e90e0209cc2ae80319126338c693832b104a11e44ce40098cc61ac40338001074e18fc01a86651006268440086f10ffe1ef43fc899108aa00c4004807502a201be07380d6806300b41188d271356035a016ccdb1125002600080630c7e18541c184890152027c03a80d701ce055c0378009006200b413582dd0ba2056c62b83c7112501d611a8231079a22144438d97112500ce080803309f900d62988035006614f400d4033874e04040f58d5102ae13dc4e7803300de027c06280bd070606445568a8280cf000426980638ae618fc51887dd13a625542c4866508ee00d201bc485174e11dc23d80350cda1fa43fc87ff100229943bb87bd0de2018c52740358a6214f427e802f8202006a000c0010a26219c4888489005e00d448b825f0116044c01b801b03a21c8201bc08b09b60a5c0ee8ac311a900d6045811311f2212401b893d088603cc01a403782260d2439e8745126a252454089a10ffe1bf43ab880f1952355c6a782f30342133201ac03501160d2447c884906ce00dc37e874b12aa32a46a7857d00cd00de47c8849048e07f413e82890d6e02e438c85ed04620b9c12b402f8116)) (q (ReplayFast.packedGroup 6 0x20b402c8093004900060b2817b0001009608684850ae62e9c667847908f6174c05887730eea29944a789d30e4e166c0128a4e816312142f48d2b160a04bc74f815a8127237c24285a90bb605a202cc8df090a01642ed8cff0fb60bba045c1cb0ab6052a02cc51310ae237c2428b610b5201d447188d7105a022c38b873913420164695850f0a22182c30180930f8e253c4aa87db08262c142e985ee8127237c24285a900ea238c289885711ae20b42bc80bd160a024c209813113e62012045c82d11be12142d4807511c6144c42b88d70f9a200c3f287c10af215cc2fc85891aae11e41f28b05099a29940e58e9c80eb01d475580d480eb02c437c808b004601d4444839f1166084c42b88df01aa246c20384090f56156408980b50fb61ee439e882d0bf20914339409f93222994224809e81632644532808b004601d4444839f1166084c42b80d50892237c04fc1130ab2027c28685d1198d027e53289490226156448d81570df901d613880d501161124058885703f601d4459809f0caa0bec25081511af602e4244844c816308c406a88d7105a32ec06e81c1029a05d40588311196d05d63f5825f011a024425e8c1318f20be40aac49d05990536030823101e207445b48aab09761bec33a853b13a61ebc5ed8e2d0ad9022e18188890462022c0fd88571976053447b831d0a86137c63c825f03821faa0a6c3031112022c0fd885706e2035406e849b118a237c244810f01ce03c40f684ff1d71043e325834b00c208c4224836b0e7a1d143a1899115021c5c365878d17da04dc5b88b4104f6140c055857712f1037629881e3021e083a045c8b30606222406a814d02aa215c06e80750c5a098447b839d011505560a688df01aa01841528113189232ec0f18cc3118a126c07381e0829b035446f851304be215c4fb82a51892078c0f688dc81ab03540aa88b303f6215c444823102ea05340e0cccd03d905d60aa88b303f6035444489f7042d05561a480d51112057c5b388d7105a07f411881550d0219fc10b81e31af611bc4b485af0b72167439e874303561d543658735127e1bc41f4821d04f212c403b82c30be6019c1258207055905565b380d5111207f40aa88570a2609841b8815f19c61d0c49f81f502ea0bec47b867d1af602e40d281b70356170c0e0830482eb08c46718743127e2f6c37887350d9611bc10e817504f20b0c1d6824b055a17cc103c72f183107d628981e3005e07b427e847707d9055606a888902520a944fb81ed042d03560af8b670426215c46f80d50c6a0e7c459834902aa0fa42fa874b0ea224bc54081f5100e07fe0f1868082ab0554109885716ce237c06a8635073e22cc08983491802057c0d881ab0aa606946bd868103ea1cf43a2874314ca2a0449f850d100e07b411a8ab283eb2d6c10341558426215c5b388df01aa18d41cf88b302260d240af88d7105a12140aa857307ce2d8411c81ff0ea20fa40fa40d5860608541b880d4842b0c0c2b9821310ae2d9c46f815f11ae20b445981ff07d217d41f3875083ff06c45ca81aa81ab07f444488df090a2e1c2d4821310ae09c42b988d7105a055411a8239044e085c0f682fb01e223141a580d506d21adc39e8719129e0a620aac8df090a2e1c2d4857311ae20b410a821703da0bec0aa80f103a2263c462873d00ba0d2c4a789ed19de165c2bc84790222176c0ff421782be2d9c3f584d50cfd08566e887c30e8e02741b7421387520372107c1d1097507f62b98231041e0f2c0fe420f99d21ef43ef87c30e8e078c103820f0fd628c45b3420f99d21f0c3a3820703c61a5c49488c516ce145a103c1ed03ba1a5c46241fd8e9607f42e885d916ce057c0d583e915d222cc0bd8d07118907f63e389c7116607ec42b80f10fba0f1c4058231089220b467487c30e8e02fc52882fb06d6181458d8b6702f623741ed8d7a83f70e8406e41f98ab2044c13b86f9100d0536114814d0e5205520fbc16b07e1034e2ef88e28163078c3f5825f016207dc59388f70d0502c60f187eb020a03f406987a705ca090410b8215016219bc30d41f784be126201bc129006d07be17782d082eb05d4145418f82ea154200dc18f003506560ca801a8327064c00d41ed86ba006a0f2c1e500350226044801a811b023400d40ff81fe006a082c1050035060e0c1801a83d707b400d41e983d2006a0f3c1eb0035078e2a6801a83bb0f5c00d41d9879e006a0e7c3dd003503f607e801a8123024400d41c78a96006a0b6c16d0035061e0c3801a8317062c00d416782ce006a0c2c185003505ae0b5801a837f1a1c35841b98d0e17b2000c6a7000106de34f800083631a8c00041ab8d4200020d2c3410001067e2148000833710ac0004199884200020c8c41f000106361a180008313105c0004181883a00020bec69d000105ee213800082f31aac00041738d5a00020b8c6570001059632d800082bf193c000415b9d220a320abc3750301055608e829482a725641a940358c4600d206ac10d01a905461af84b6829b047416a412182de0c92008c35f0021043e08e820e815f02bc19a40ef82de30fa004ccd7001101064ed89350ffe24ca013c2f10b69007e739810e801b0064000800d0a86007c04182fb0d25007e013801900022f3400f4027801a150c26f8515102a0064000869301020d7417d88530036) (ReplayFast.packedGroup 6 0x1d6439983af00fa0a9c033411182e206940d540dd81de230201ac359006a172205ec13501ba02f4027410987a62f9a072c0ed0dc102a6054804e803b059400e403586b205ec072838d0212091c01a40db82e61172000c13502ca0d640bd800101b61582086c3b314321ae2077c143073603ba054c16508e60abc05e83c106c2061c0c2818310120c2c12040a588ba066421d402982ce00a2049c01900e2057c049401d86be02a2002c18102be036401b8397000a00740c680a508b5040e0c481aa81ff071c04880de81f707ac23140ef86ee07940f5843b02ed03960bd838e81bb05940cd80da817b05940cf80bc81b704d40b383c481b306040d540d594a6234a069c08d01fe037a05ec2af078502ce1c0836102d60f12058c0ef011202340288473002e0d840b58660814705ac00b409383c607743404007800e08aa03ac93500e9022e40287ff0e8e01d63de81f0807f002c1d1801500260c5416e403d833206440274037830206c2016c58d00e900a60ca82c90781009603a88e3005a00f401280370a62122446f84f50c2a00fc073802909a6147c1818857116609f4089893d048e057201bc029007e01d447180e7004a035c1188036807f00f4014807511c6009446b882d103613f427c85310c32137c46f8489007e0b34068888901162b1c0e380a916ca23142d7864501a61fa46948479062e082201fc03f011700f401284f911be137c27e8531005201d447188d7105a063c2568da30cda215c3ff88011006134c3de86f1134222241778c090aca08c45ed8b04807f00f401284f911be137c27e853118d201d447188d7105a071c5b285af007e231432289f91a5231543ff88011b06156c2aa85d10eee1ef437881ef08f202c201fc08b007a009427c84df09fa071c5b28619026a00fc1f8408b807a009427c84df09fa071c5b2807511c6122446f853118d200a4336880110061bc44d08b3919b622240d280e4807f00f401284fd0316059c27c84df038e2d9403a88e3056601cc01640378cda2224402851f0e8e00da01ec03f08ee01d4471803d0a6212e45b280c5012619b201ec03f004a022c01e847f139e2d92045c07511c611dc0148025017a02cc1878a1f0146084404540b3805201d447180d3118a02cc444894505fe0b34051861b012627ec0b240d3869601d4471802901a6222418189331002024c37880a316d6168a069c231147a349a05ec07511c6009465180db01ce1e9c1af826d118900fe01480b9093e11dc03a88e3090212f401f80bd0ba206942e085b918be27ec18887ff05be1ef41f640bd891200a408b8303111202ce03a80d2816300a424481171a4e0c0c44440938052009440287ff0e8e1ef4693888909a6147c42b87a51165016606289ce806f24f4459400182f6000418383c2805301d4471802d005222cc1a4807511c615cc224802511ae20b404980b3020a1b1c26c810711be19043218485006e333c5d388570bb611e402c811316c21332049c07511c6009404987a7059a028c6d380fb0115024e0148093016202ce459807511c615cc2248025105a368c42b803711bd02c6459834900ea238c2b98449004a02c4083863d0c8a23144a280a9826a02a2058c4d91b4e039c05940a9856200440b683c8814700943d382cd01fa369a049c61900ea238c2b980250d8e036c0518645118a0d7c04987a6814701d447185730c32009436380e7005222cc1a484490166041a014c02500ea238c2b9844911ae20b401486c709b2237c2428a8f174e333c565847708f211ec2e885d309fa103c29888ef12ea278c322855300022312014c07511c6039c6648235014600a407d808b01f900a601487a6814701d4471809382060414045cda310ad00a61cf89f50f0a06f4154813f0f7d009603a8489004a144c42b88df0052044c459808b1112238c41d851310ae237c01481131166042401288c506b201d4244808b1112043408888e311ae20b405480a3065611bc34480b10bde174404987b710260e1464a813502f60594000835b0789024e03a88e309120094289885711be00a408988b30116222441688d70212044408688c50152028c19583f71c0e1d1c2788b6901260a7440540b18fb61f9c3ee89910e8e036404940a38a26215c03a8489004a237c01481131166022c05188888153144c42b80750912009446f8029022622cc04580b081270d641fb86891c0e3254054817b02ca04d458f83c50c5e0d6c0d84029804a01d4471851310ae237c244882d012600a44448303011622cc4a280bd01aa1d3c3a886f1150226842fc880f0ce6072c67b40d586061bf42fa824709d217442f787db0fce1f9404f84f11342203c0d0840c817b19144998c550ff217444a48219051100a605e851310ae018403a88e3004a122446b882d107608c463788c5053a1bec39287750fba04dc09c827b092617bc01480eb0396091c2b485d111660a241ac8631135d02f6289885700c201d4471882d09c202f406a84fb08ee124c285877481ab1384289885700c2009403a88e310760fcc46281c7018a0d8412e8b64817b144c42b807511c6368c07e4093812602c64448317014717e43f3872d0a262ec442b4093804a122403a808b1166024c37e82f30fed024e3a786f105dd022e2608265014606fc0be84e880b30444045402591be16a4289885711ae))) (q (q (ReplayFast.packedGroup 6 0x225c0e880f1066e0e942fe890f0cee23040c0845b04020af2002c01f000205e40af8007025605e40af8121056a05bc66f805301e2262c1a3800501c608c442f400582de057c0bc8005074a11c40c4813680730e94011403782e6050c44b8337074a0082015c1650205007e0158037003e001c11a808b0abe17ac432401f82be00040b98037005608d4224801f063e01d42ce873300fa01dc16282c300f200ec04180bf06960a8c15382a10e7a1d0c5f786cb127e09e42c580490c0e00e40338541015609640d4871901ca1ada01dc00102be05e41e88139020500e611a8ad90e8624fc2c586070d9609e41258c41063e087439e834900ea1ccc162807900fa01dc3ac859d00ce15041f483ff036203e42a985350a4100de0158235000200e40038173006e020c0b281030ba2177c18f886516de2ac44dd4037803e00ac01c800710760c7c13882350892219434b80750e7a1d0c39989490d9624fc60582c5058612c4031827900ae016c150869900fe306c36e402b806e08d4015801f000205cc2fe4037846a007c000817902be001c01c85fd109e00ec31a8893046622140c080d9039200da01dc00102f2007c2fe884f046a0e6c4428233112500e6000815f02f2073c0ff4035874a0002010c45b08c607ac01e401f8002007c0b98dd10f7a1f7c4a0808302ca040c2e883c6803f08d400f802100570aec44b4021803e37443e18747000205cc003884f046a057c0108139039e0f44015402181b2040c493401f846a001c000801f004237443e187bd0e8e1ffc2af8cd910c900860b983a50c3e05940c481d9020606c422e845b036a029a00fc007000210dc00f802101020bf4015c0f10282020a010cdd10f821c5c5e584490ae61ee44a78b450f861d1c53282351b96214c45e809d005612141b68579027a1c9c1a6834f0d69007e000815f02f2073c1d281390356066401e84a701f5001e00480008007073c22e4001804a001c000811d046a000c191801f0102008200fc03905d22a52001c001003e000a003c025006a000408e80070102214c31d80930bfd001e0038034807304744294035804a0004001811d046a007c010c12310c9007e04384d2801b297c404898a80030094000815f001a0004003c21300050006012811d00021124012886500060ea42698513000e075c01088c100d6121400f877d0f2e1edc3e780ac803f15cc20184851182075c47a884504e21dac04a801f06420fa469288d30ada00d43d5402183ae134c22488f5108a0cf40e987b70f9e243c242856d123a32942bc832d1609001e1d484d30ae6144c22488f5108a09c40178007118201ac01c84850806020c00f877d0f2e1f3c4cd873f08ee091c36484f8803f0d2c2b984490ed61d1c19083ef06d20d9c1fb822700421c6c06780cb04aa32ba003c3a9133e144c017803b000e134c1b8801f0efa243c6958055034d00ee251829112c5007e1a48371089223d4422876b0e8e1d4c190801f127a276c10d857d01960bd41bd824701aa0a4c00e8069002d00060128d33004a000c138804110b2205405080830002012c4294001826a05941cf817b06b200ec00085c880970aec11384490692160418c832d019a01c43fc8805100225243b587470de2326c00f83690bde10c404d871b0afa0bd43eb80cf04ae0cc41aa857308f2041c321848a8083009400182bb044e08e42248041010624cc3fc894f02320194025804916f6134a020c02f003a134c289804100b20002066c32d0632355c6a784e5195214ac24585950afa077c08a843280e31f0c3de876b0ffe326c6ab8d4f0b2901062698513075215cc00386c7059a01a40d3402187de15f414040038082222408e80411112049402088890042057c03880cd03ae213c0fd888501c60bec04183eb1582222c40e83490a2618cc72f8763125e0da452880e701da03d4113849900061c7c07b867d0a922f9c63e8257034a04441738bbd036d03de18e810881c7014c33f8cdf021103360f6867f140e1a02020c041017b08b403a87df167101060108025028a057c0f681e300e21a0201dc17b00750086010811d004900ee0b683c4804300840128897007614f433688010de2292c40e888b100a074c3a3876b0416301c18c81c5072a06b408f403b8042225c01281270042213c289802f00b2225c012881d111600ec020808301430aec11c822700c9010609a804080cb11241a5864512661fe440287550ed61d1c0ce832106d203dc06780cd0ae90106017817b06b20f6c0a580ff17cd00ee4428041110e04d401d404188922074445864507d629d4020893312b60c641968239044e1fe440281cd03be25243a38b2d02a6032c49e403b8a2600bc02c881d111600ec30c8ca309f2071c25e820d17ce0acc12083110b0100ee00e8165005e052c05e80ff01122f9c06f82b303ee0c4c29883c300ca19b41f4814f00761fe2010c0250bbe02841b8823110ca23d44228329028a038c01080750eca1f7c69c8b55088a0f1c0e682f681c70ca41d08513046200bc01c80e30e8624d43658765192e09fa01cc133026a0f6c01c40a19182338c49a87650e8624fc1188845193634e47258bdb1ce611ac3ec85e10141052e0f480bc80470c0c011413f871a36cc1c941398cfe38e42dc8378826f0ad41b141319c720d8a097c24f18f1019e11680750b3a) (ReplayFast.packedGroup 6 0xe940018337028600f4003842f002e006c0f281eb08a6013c157806f01460f0200dc003066e050c21783a500ce116400d8dcf082a05ac1dd807306250046001801f004e00042248143002200744428029005e22c44998d8d006f058c16b880504720bac3a38282805f000c19b8143075a001c0218037005e07940f58453009e0abc1e0818502d601bc3da402f800218fc001814300ce116429883e9142e1992014c0010c7e0c0c24488bd01a2156401b8c650ba2045c2b8861500bd00460158003004e00042248011010624cc3fc880512921d544c8874702920302008c01f0002000c0a18011038607940f58051009e0abc1e08183030a061c0b5802f103a224c2ac891b02261024014402f85fe00ba014c0010c4a15b42d687b709e2203a008c01f0006012c073810501fa011c008889305fe1e7a008c0030286000448d83e90052116422f83a50c5a18bc3c5809f00220ac439e8b5700a5011e00f80010c7e011a025c01f000218fc001814300ce011e29886650ff225240a48624805f01bc2bf4027803e009c00088c1005e0116624890e805f23041a48845086e020c022802f038616644874045918204a4073803a805f000c01e81430002012c07f801b018a373c67a816702d60acc02a843b04820c2c01783e9130100be16580c8804f00bc000861d0ae618fc00f8437046201144128027107617642c58993163501161268000805f007c00181431076020c0178825008600dc022853100ce07940f5843b009e014415783c1030a05ac2288240808b1894000402f8002009c61382310c7e0d2454f802f0a6614e40318069008e0114024816080d3334404280010c7e0d2454f84490a161d2c39284e707ea0dcc1104063800218fc39e806312920522033c0030326037c0b5808d097a15fc00884fa805f08c40178b430e4a0402031c0010e7a1d0c4c8893f0b422f6c245402f800218fc1a48a9f0462188406b8665168603ac07987ff0e961c943de84e707ea302c1f1401f803e00245a48000803f007c031802f0101018e00f800910ca0004031884f00cb099418180af091209f414480b90371018e001823100c6039c3f0822e80c70e6c00180ef0286218403181e503d6114c20d813e80c7000431f80030ab208dc694853101be023425e8500803f018c00f402f83c6000c0a181e7005e037c06984bd14be13ec308815480c7000c0a18009028e03840ff401f8002000c00f84490286016431f8009109e0c0c244886101a2156463285d1022e15c430a805f020a03f43e5405f800218fc694853109f611dc25e858901be242c3e0401f803e002440a401f803e0024430401f803e01760048852803f016400083490ab218fc2248a9f1a52319429985390baa122c02d801f099a138c409881102361d4c39c891e80b70cac613805f0fce1cb4564405980122192014c143005210ea01ec0910079004630884df002100ce1188bdb0002192c2248003080228ec71a835107fa042c1248b51006611f4036807b0965015e1ea8cdf0985015632e801080a7000c27a812f097a0b8a012c0190049013606180008097037c07f803d99ea02c200bc0fd020a005a01bc0fd020a1ed201ac05d03b62d8c2f4403180ba076c09d8b53092500ae1128000800b38d45f6812c800702f44a28001003200940028003112e23046ef830304ca122405780e909d1000e0008019004a001400e823508921abc6ef85fd11162074449855900ea16743d787df101a1a542b681d507d2070c0014005800200640128009046a0d24002884511ea225c4328ddf0606243c2ac809f0226246c37c873d0f561ee405a840708120dac12d858b07ee03ac61940058002006401280090d5e377c2fe888b103a0014427402184de289a002c0011bbe0d2411a862106ce01d42ce873d0e8a1d0c3d787df101a2524540893f047e0bbc018858f0b16168423d8577000a1ada00fc62109c61c0200ec39b0041001e231845b03d60142002cd170216095c40782748003001c002801f0002007407881d10a7a19b440287470e2605fc0ac878f06d2020c1a3816503120f341e24021874a221200ec01f00020084003801d000a007c000883b010605cc1cd80270056012a013c7db0fba25240a4850a803b007c000801d0043050c01080db03ca10ec0b9845a8043050c0cc843b02e6008200ec01f0002001c00280370736009c041801d0057115c026401d803e00740b28001028600d40b9845f036200ac21d8333037602cc1e0878b0592041400d4027800a0d2c49988050e8e0d9c113844304b6200c4d088010de21fe408c875512921914000801f0892052401e81c3074a221460d85ef004e043201ec005126620043788001003e00dc0a1817308be0c442fc403782860fa40c48181007a113c0418b1d011224cc176880502b21d1c550801a800f001c2ef8004800f001401b853d003e000421b8007102a19b440088030de22684604856505de1fa42b781a30ce501360c4814303ca07ac054404b8312050c22f83110be217440154037803e00040208173028600dc0108337109d01061d383a5109d00de01081e701490016002801f0002002443280370462333400280010012219400f803702e623d406e834900c200ec07580f3121e044c0b0804d0df624bc4b3403b90ca01842328cc2806f00244328173006e)) (q (ReplayFast.packedGroup 5 0x12008c001004a0014008882500ba0534000802500ba00144428039118213bc45e40118002009400280030692004400b800900361abc0b78cdf056a006405f808302621cf43a18747018e03844a48755127e012401940198006000401286af001200640028655005a0df4095401b80020094004800510ca03c401d401780020044012801b0106002400b804100b2008c42740178002009400b8c490072224a00dc00100220094004801b002e219200dc001004a000c1e686af0caa00e407140178002001444b8303121e201c04f86f880230004002853d14ae2014401874713421e9400080250012003e66d8860800b00040128005000f11b42338469174d00160018007000a1abc0774005800e000c0a181e3000a00363578056800b00040038005000600440f181431886003c18e83d300421cf43dc89390176349c073861108ee0032007c00307a9001600380030286005c002801d098500160038011001e001401c881c801f000420085be800b000c00380110002100400f801707a60c741a584490cc610dc002873d0ee61eac3dc87db04b60bbc00d88130ea6003a00dc0010bde17542fc82ef00062f54139801b0ce6132c05b837e800b0004200864b000625243aa8991183638d451d8bed032e06bc13981f3048e042c2a985d1007e1f440ac83b504062d44002864901e600c2010c949132238d40d782470ba200fc00ec6af19bd005e003800303c60f52008c1e305a5003e71a82050d15001e0008007001e009c44b82310052000c003800f003e005c0138897046200041cd81290286018465b83110022020c325800302860004487802119b60fa43db885b0039005e003800f0002009c44b8231002e00a66ee8a4e802f000c003800f004e225c11885310892007c000839b108a0dc4094814300c2016c65b8311062e0044041864b0696243c284810f002e03ac079802909b2181c27d858b08ee319a014caa308621adc2bb8df1181500461cd813306b20042013c0011062019200ec45903ca04fa007c5df001d004622c81eb011d003e2248011000218fc33288031342200437887ff0eee1fe44c8801f086e003c00dc0030ade0bbc2fc81db161619ca008c02b000200442ea89df0001004600f80070a7214cc26480110e76006a008c0011a5e004200dc0010c7e10dc001809701320cbc49240118a6614e4207801101d615f415d40118a7214cc257875d0002112431f80110e02388c1368371086e102c0e58c830cf50046207876f0736000422485590aba158c2438011006a1332008c2ef17da1f9c04184f117b22842003c01f0002009c00888c1112e001c0228082800f) (q (ReplayFast.packedGroup 3 0x532007c001004a003400480110462001400b80590a7a2d0c3d6800e802f00040068011046200140d988450299004600080050022176400c801718a6295a00cc001004a000c357816f0036337c15a8390802f20c4000401180020094004800300ca213c00888970d5e05bc00d8cdf056a2f9a008cda30009003600080250022005c02e800d1182177c00c400d8002009400186af02de13ac0064019800a000452b80370365005e0088001004a002400180190d5e05bc66f82b5003600545f0800b0026005c3cf401b80020094001831d0a920f5200cc001004a001400c8059132e295a00cc005009a243c00bc00103f2) (ReplayFast.packedGroup 1 0x3800d0022000c0008025000a002400786af02de006c0408cdf056a005400580130ebe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296198 : (runProg 6 (evenMask 217) (s2296198,get4 s2296198 0) p2296198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h44 h48 h50 h54 h56 h58 h64 h90 h100 h106 h107 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u42 := (R u106 Z2117 106)
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u52 := (R u56 (R u50 (R u36 Z2659 36) 50) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296198 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z821 1),Z1566,(R u57 Z2923 57)⟩,⟨⟨(R Z270 u5 5),Z3979,(R Z270 u5 5),(R Z270 u5 5)⟩,Z999,(R (R Z1761 u100 100) u114 114),(R Z3207 u122 122)⟩,⟨⟨(R u106 Z479 106),Z4122,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u71 Z1165 71),Z2183,Z3437⟩,⟨(R Z678 u30 30),Z1372,(R u121 Z2529 121),Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3901,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 Z868 50),Z1589,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z321 71),Z4003,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1025,(R u101 Z1895 101),(R Z3259 u123 123)⟩,⟨Z522,Z1196,Z2299,Z3506⟩,⟨(R u7 Z713 7),(R u124 Z1430 124),(R Z2641 u123 123),Z3746⟩⟩,⟨⟨⟨Z87,Z3929,Z87,Z87⟩,(R (R Z914 u90 90) u114 114),(R (R Z1630 u30 30) u64 64),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z363 71),Z4048,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1076,(R u101 Z1940 101),Z3325⟩,⟨Z577,(R Z1231 u120 120),(R Z2354 u42 42),Z3566⟩,⟨(R u71 Z751 71),Z1494,(R u101 Z2742 101),Z3782⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z3952 u107 107),(R u36 Z161 36),(R u36 Z161 36)⟩,Z948,Z1657,Z3155⟩,⟨⟨(R u65 Z428 65),Z4074,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1126,(R u121 (R u106 Z2100 106) 121),Z3382⟩,⟨Z615,(R u121 Z1280 121),(R (R Z2430 u107 107) u112 112),Z3614⟩,⟨Z779,(R Z1547 u90 90),Z2832,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z840 65),Z1572,(R u57 Z2927 57)⟩,⟨⟨Z287,Z3984,Z287,Z287⟩,Z1004,(R (R Z1813 u100 100) u107 107),Z3225⟩,⟨⟨Z493,Z4130,Z493,Z493⟩,(R u71 Z1172 71),Z2189,Z3446⟩,⟨Z685,Z1381,(R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58),Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3907,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z875 26),Z1594,(R Z3024 u60 60)⟩,⟨⟨(R u71 Z330 71),(R Z4009 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1044 u5 5),(R u101 Z1901 101),(R u124 Z3291 124)⟩,⟨Z546,(R u56 Z1200 56),(R u101 Z2313 101),Z3512⟩,⟨(R u7 Z722 7),(R u124 Z1440 124),(R Z2646 u123 123),Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3937,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z919,Z1635,(R u57 Z3117 57)⟩,⟨⟨Z386,Z4052,Z386,Z386⟩,Z1105,(R u37 (R u7 Z1971 7) 37),Z3333⟩,⟨Z589,(R u57 (R u26 Z1239 26) 57),(R u106 Z2372 106),Z3572⟩,⟨Z764,Z1498,(R (R Z2800 u114 114) u120 120),Z3787⟩⟩,⟨⟨⟨Z181,Z3960,Z181,Z181⟩,Z961,(R u37 (R u1 Z1672 1) 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z441,Z4083,Z441,Z441⟩,(R u7 Z1132 7),(R u106 Z2148 106),Z3388⟩,⟨Z629,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3618⟩,⟨Z795,Z1553,(R Z2853 u120 120),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),Z1580,(R u121 Z2940 121)⟩,⟨⟨Z293,Z3989,Z293,Z293⟩,Z1015,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R Z3232 u64 64)⟩,⟨⟨Z500,(R Z4146 u107 107),Z500,Z500⟩,Z1182,(R Z2195 u44 44),Z3456⟩,⟨Z700,(R Z1391 u123 123),Z2594,Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3912,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u50 (R u26 Z879 26) 50),Z1600,(R u124 Z3098 124)⟩,⟨⟨Z334,Z4034,Z334,Z334⟩,Z1054,(R u37 Z1912 37),(R (R Z3314 u112 112) u120 120)⟩,⟨Z557,Z1209,Z2329,Z3524⟩,⟨(R u71 Z736 71),(R Z1470 u30 30),(R u37 Z2712 37),Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3941,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z932,Z1641,(R u121 Z3136 121)⟩,⟨⟨(R u1 Z398 1),Z4060,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1115,(R u101 (R u71 Z1997 71) 101),Z3339⟩,⟨Z595,(R u57 Z1248 57),(R Z2379 u112 112),Z3578⟩,⟨(R u48 Z771 48),Z1530,Z2806,Z3801⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3965,(R Z191 u100 100),(R Z191 u100 100)⟩,Z970,(R u101 (R u65 Z1698 65) 101),Z3187⟩,⟨⟨(R u26 Z452 26),Z4093,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u7 Z1145 7),(R u106 Z2158 106),Z3410⟩,⟨(R Z647 u69 69),Z1341,Z2488,Z3651⟩,⟨(R Z806 u112 112),Z1557,(R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64),Z3857⟩⟩⟩,⟨⟨⟨⟨Z35,Z3897,Z35,Z35⟩,Z859,Z1584,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z312 7),Z3998,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1020,(R u101 Z1889 101),(R Z3236 u64 64)⟩,⟨Z509,(R u56 Z1191 56),(R u37 Z2281 37),Z3500⟩,⟨Z704,Z1426,(R Z2616 u52 52),Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3919,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u50 (R u26 Z884 26) 50),Z1614,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R u7 Z342 7),Z4039,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1067,(R u101 Z1936 101),Z3321⟩,⟨(R (R Z571 u28 28) u44 44),Z1220,(R u48 Z2343 48),Z3540⟩,⟨(R u71 Z745 71),Z1485,(R u101 Z2729 101),Z3775⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3946,(R u36 Z156 36),(R u36 Z156 36)⟩,Z943,Z1653,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z418 65),Z4066,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1122,Z2064,Z3372⟩,⟨Z599,(R u121 Z1274 121),(R u48 Z2388 48),Z3593⟩,⟨Z775,Z1540,(R u56 Z2811 56),Z3825⟩⟩,⟨⟨⟨Z264,Z3970,Z264,Z264⟩,(R (R Z992 u28 28) u52 52),(R u50 (R u36 Z1724 36) 50),Z3199⟩,⟨⟨Z467,Z4101,Z467,Z467⟩,Z1151,(R (R u106 Z2167 106) u122 122),Z3432⟩,⟨Z665,(R Z1363 u28 28),(R u57 Z2499 57),Z3656⟩,⟨(R Z810 u112 112),Z1562,(R (R u56 (R (R (R Z2885 u40 40) u52 52) u54 54) 56) u64 64),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3878,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z823 1),Z1568,(R u57 Z2924 57)⟩,⟨⟨(R Z272 u5 5),Z3980,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1000,Z1765,(R Z3209 u122 122)⟩,⟨⟨(R u106 Z481 106),Z4123,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u71 Z1167 71),Z2185,Z3439⟩,⟨Z679,Z1373,(R u121 Z2532 121),Z3665⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3902,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u26 Z869 26),Z1590,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z322 71),Z4004,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1028,(R u101 Z1896 101),(R Z3260 u123 123)⟩,⟨Z525,(R u56 Z1197 56),(R u101 Z2304 101),Z3508⟩,⟨(R u7 Z714 7),Z1437,(R Z2642 u123 123),Z3752⟩⟩,⟨⟨⟨Z88,Z3930,Z88,Z88⟩,(R (R Z915 u90 90) u114 114),(R (R Z1631 u28 28) u64 64),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z365 71),Z4049,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1098 u30 30) u54 54),(R u101 Z1941 101),Z3327⟩,⟨Z581,(R Z1233 u120 120),(R u106 Z2361 106),Z3568⟩,⟨Z758,Z1495,Z2748,Z3783⟩⟩,⟨⟨⟨Z162,Z3955,Z162,Z162⟩,Z950,Z1658,Z3158⟩,⟨⟨(R u65 Z431 65),Z4077,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1127,(R u121 Z2109 121),Z3384⟩,⟨(R Z621 u5 5),(R Z1282 u90 90),(R u48 Z2439 48),Z3615⟩,⟨Z785,(R Z1549 u90 90),Z2843,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z843 65),Z1574,(R u57 Z2928 57)⟩,⟨⟨Z289,Z3985,Z289,Z289⟩,Z1006,(R u36 Z1822 36),Z3227⟩,⟨⟨Z496,Z4131,Z496,Z496⟩,(R u71 Z1174 71),(R Z2191 u44 44),Z3451⟩,⟨Z687,Z1384,(R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58),Z3679⟩⟩,⟨⟨⟨Z61,Z3908,Z61,Z61⟩,Z876,Z1595,(R u124 Z3095 124)⟩,⟨⟨(R u71 Z331 71),Z4012,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1046 u5 5),(R u101 (R Z1904 u69 69) 101),Z3294⟩,⟨Z547,(R u56 Z1201 56),(R u101 Z2316 101),Z3514⟩,⟨(R u7 Z723 7),(R Z1441 u90 90),(R u124 Z2682 124),Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3938,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z922,Z1636,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z389 1),Z4054,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1107,(R u37 (R u7 Z1973 7) 37),Z3335⟩,⟨Z590,(R u57 (R u26 Z1242 26) 57),(R u106 Z2373 106),Z3574⟩,⟨(R u48 Z765 48),Z1499,(R (R Z2801 u114 114) u120 120),Z3789⟩⟩,⟨⟨⟨Z184,Z3961,Z184,Z184⟩,Z964,(R u37 (R u1 Z1677 1) 37),(R (R (R Z3183 u30 30) u54 54) u58 58)⟩,⟨⟨(R u26 Z443 26),Z4084,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1135 7),(R u106 Z2150 106),Z3390⟩,⟨Z631,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3619⟩,⟨Z796,Z1554,(R Z2855 u120 120),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z853 65),Z1581,(R u121 Z2941 121)⟩,⟨⟨(R Z295 u69 69),(R Z3991 u107 107),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1017,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R Z3233 u64 64)⟩,⟨⟨Z503,Z4160,Z503,Z503⟩,Z1184,(R u124 (R u106 Z2265 106) 124),Z3458⟩,⟨Z701,(R Z1392 u123 123),Z2610,Z3721⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3913,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u50 Z880 50),Z1603,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R u7 Z335 7),Z4035,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1058,(R (R Z1931 u40 40) u54 54),Z3317⟩,⟨(R Z567 u28 28),Z1210,(R u48 Z2332 48),Z3530⟩,⟨(R u71 Z739 71),(R Z1472 u30 30),(R u37 Z2714 37),Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3943,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z935,Z1642,(R u121 Z3137 121)⟩,⟨⟨(R u1 Z402 1),Z4063,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1117,(R u101 (R u71 Z1999 71) 101),Z3341⟩,⟨Z596,(R u57 Z1250 57),Z2382,Z3579⟩,⟨Z772,Z1534,(R u56 Z2807 56),Z3820⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3966,(R Z192 u100 100),(R Z192 u100 100)⟩,Z971,(R u101 (R u65 Z1703 65) 101),Z3188⟩,⟨⟨(R u26 Z454 26),Z4094,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u7 Z1146 7),(R u106 Z2161 106),Z3412⟩,⟨(R Z651 u69 69),Z1358,(R u57 (R u50 Z2490 50) 57),Z3652⟩,⟨(R Z807 u112 112),Z1558,(R u56 (R (R (R Z2882 u40 40) u52 52) u54 54) 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3898,(R u1 Z36 1),(R u1 Z36 1)⟩,Z864,Z1585,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4000,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1021,(R u101 Z1890 101),Z3245⟩,⟨Z512,Z1193,(R u37 Z2285 37),Z3501⟩,⟨Z705,(R u124 Z1427 124),(R Z2618 u52 52),Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3920,(R u65 Z69 65),(R u65 Z69 65)⟩,Z891,(R (R Z1627 u28 28) u30 30),(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨(R Z360 u40 40),Z4040,(R Z360 u40 40),(R Z360 u40 40)⟩,(R Z1072 u69 69),(R u101 Z1937 101),Z3322⟩,⟨(R (R Z572 u28 28) u44 44),Z1222,(R u48 Z2344 48),Z3545⟩,⟨(R u71 Z746 71),Z1487,(R u101 Z2732 101),Z3776⟩⟩,⟨⟨⟨Z158,Z3947,Z158,Z158⟩,Z944,Z1654,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z421 65),Z4068,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1123,(R u57 Z2076 57),Z3373⟩,⟨Z602,(R u121 Z1276 121),(R u48 Z2389 48),Z3596⟩,⟨(R u48 Z776 48),Z1541,(R u56 Z2813 56),Z3826⟩⟩,⟨⟨⟨Z265,(R Z3972 u107 107),Z265,Z265⟩,(R (R Z994 u28 28) u52 52),(R u50 (R u36 Z1728 36) 50),Z3200⟩,⟨⟨(R u106 Z470 106),Z4102,(R u106 Z470 106),(R u106 Z470 106)⟩,(R u71 Z1158 71),(R (R u106 Z2168 106) u122 122),Z3433⟩,⟨Z667,(R Z1364 u28 28),(R u57 Z2503 57),Z3658⟩,⟨Z811,Z1563,(R u57 Z2919 57),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z827 1),Z1569,(R u57 Z2925 57)⟩,⟨⟨Z284,Z3982,Z284,Z284⟩,Z1002,(R u36 Z1773 36),(R Z3210 u122 122)⟩,⟨⟨(R u106 Z484 106),Z4128,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u71 Z1169 71),Z2187,Z3443⟩,⟨Z680,Z1378,(R Z2537 u114 114),Z3666⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3905,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u50 Z871 50),Z1591,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z327 71),Z4006,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1030,(R u101 Z1898 101),(R Z3262 u123 123)⟩,⟨(R Z541 u107 107),(R u56 Z1198 56),(R u101 Z2310 101),Z3509⟩,⟨(R u7 Z716 7),(R u124 Z1438 124),(R Z2644 u123 123),Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3935,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z916 u90 90) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z366 71),Z4050,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1102 u30 30) u54 54),Z1957,Z3328⟩,⟨Z583,(R Z1234 u120 120),(R u106 Z2362 106),Z3569⟩,⟨Z761,Z1496,Z2788,Z3784⟩⟩,⟨⟨⟨Z178,Z3958,Z178,Z178⟩,Z952,Z1659,(R (R (R Z3179 u54 54) u58 58) u64 64)⟩,⟨⟨Z436,Z4078,Z436,Z436⟩,Z1128,(R u106 Z2144 106),Z3385⟩,⟨(R Z625 u5 5),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3616⟩,⟨Z787,(R Z1551 u90 90),Z2847,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z845 65),Z1577,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z290,Z3986,Z290,Z290⟩,Z1011,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),Z3229⟩,⟨⟨Z497,(R Z4142 u107 107),Z497,Z497⟩,(R u71 Z1175 71),(R Z2193 u44 44),Z3452⟩,⟨Z694,(R Z1389 u123 123),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3909,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u50 Z877 50),Z1597,(R u124 Z3096 124)⟩,⟨⟨(R u71 Z332 71),Z4015,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1049 u5 5),Z1905,(R u124 Z3297 124)⟩,⟨Z548,(R u56 Z1202 56),(R u101 Z2317 101),Z3515⟩,⟨(R u7 Z725 7),Z1447,(R (R (R Z2696 u100 100) u114 114) u120 120),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3939,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z926,Z1637,(R u57 Z3124 57)⟩,⟨⟨(R u1 Z392 1),Z4055,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1109,(R u37 (R u7 Z1974 7) 37),Z3337⟩,⟨Z593,(R u57 (R u26 Z1244 26) 57),(R u106 Z2374 106),Z3575⟩,⟨(R u48 Z768 48),Z1528,(R (R Z2802 u114 114) u120 120),Z3791⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3963,(R Z189 u100 100),(R Z189 u100 100)⟩,Z966,(R u37 (R u1 Z1678 1) 37),(R (R (R (R Z3184 u30 30) u54 54) u58 58) u64 64)⟩,⟨⟨(R u26 Z446 26),(R Z4087 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,(R u7 Z1137 7),(R u106 Z2154 106),Z3397⟩,⟨Z635,(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3620⟩,⟨Z798,Z1555,(R Z2856 u120 120),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3895,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z854 65),Z1582,(R u121 Z2942 121)⟩,⟨⟨(R Z296 u69 69),Z3994,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1018,(R u37 Z1885 37),(R Z3234 u64 64)⟩,⟨⟨Z505,Z4161,Z505,Z505⟩,Z1187,Z2276,Z3472⟩,⟨Z702,(R Z1393 u123 123),Z2613,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3914,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u50 (R u26 Z882 26) 50),Z1604,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R u7 Z339 7),Z4036,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1060,(R u101 Z1933 101),Z3318⟩,⟨(R (R Z569 u28 28) u44 44),Z1213,(R u48 Z2333 48),Z3531⟩,⟨(R u71 Z740 71),Z1473,(R u37 Z2716 37),Z3763⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,Z938,Z1647,(R u121 Z3138 121)⟩,⟨⟨Z410,Z4064,Z410,Z410⟩,Z1120,(R u101 (R u71 Z2000 71) 101),Z3351⟩,⟨Z597,(R u57 Z1251 57),(R u48 Z2383 48),Z3589⟩,⟨(R u48 Z773 48),Z1535,(R u56 Z2808 56),Z3823⟩⟩,⟨⟨⟨Z247,Z3967,Z247,Z247⟩,Z982,(R u101 (R u65 Z1704 65) 101),Z3193⟩,⟨⟨(R u26 Z457 26),Z4099,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u7 Z1148 7),(R (R u106 Z2164 106) u122 122),Z3424⟩,⟨Z652,Z1359,(R u57 (R u50 Z2493 50) 57),Z3653⟩,⟨(R Z808 u112 112),Z1559,(R (R u56 (R (R Z2883 u40 40) u54 54) 56) u64 64),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3899,(R u1 Z37 1),(R u1 Z37 1)⟩,Z865,Z1586,(R u57 Z3010 57)⟩,⟨⟨(R u71 Z319 71),Z4001,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1022,(R u101 Z1891 101),Z3246⟩,⟨Z514,Z1194,(R u37 Z2291 37),Z3503⟩,⟨(R u7 Z707 7),Z1428,Z2624,Z3742⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3923 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,Z902,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3105⟩,⟨⟨(R u71 Z361 71),(R Z4042 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1073 u69 69),(R u101 Z1938 101),Z3323⟩,⟨Z573,Z1225,(R u48 Z2345 48),Z3563⟩,⟨(R u71 Z748 71),Z1489,(R u101 Z2736 101),Z3778⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3949,(R u36 Z159 36),(R u36 Z159 36)⟩,Z945,Z1655,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z424 65),Z4069,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1124,(R u57 Z2080 57),Z3375⟩,⟨Z605,(R u121 Z1277 121),(R u48 Z2392 48),Z3610⟩,⟨(R u48 Z777 48),Z1542,(R u56 Z2815 56),Z3827⟩⟩,⟨⟨⟨Z267,Z3975,Z267,Z267⟩,(R (R Z995 u28 28) u52 52),(R u50 Z1731 50),(R Z3205 u122 122)⟩,⟨⟨(R u106 Z473 106),(R Z4116 u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,(R u71 Z1161 71),(R (R u106 Z2169 106) u122 122),Z3434⟩,⟨(R Z673 u30 30),(R Z1365 u28 28),(R u57 Z2506 57),Z3660⟩,⟨(R u1 Z814 1),Z1564,(R u57 Z2920 57),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,Z833,Z1571,(R u57 Z2926 57)⟩,⟨⟨Z285,Z3983,Z285,Z285⟩,Z1003,Z1791,Z3211⟩,⟨⟨(R Z487 u90 90),Z4129,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u71 Z1171 71),Z2188,Z3445⟩,⟨Z682,Z1379,(R u50 Z2551 50),Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3906,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 (R u26 Z873 26) 50),Z1592,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z328 71),Z4007,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1032,(R u101 Z1899 101),(R Z3263 u123 123)⟩,⟨(R Z545 u107 107),Z1199,(R u101 Z2311 101),Z3510⟩,⟨(R u7 Z719 7),(R u124 Z1439 124),(R Z2645 u123 123),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3936,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z917,Z1633,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z368 71),Z4051,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1103,Z1958,Z3331⟩,⟨Z588,Z1235,Z2365,Z3570⟩,⟨(R u48 Z762 48),Z1497,Z2799,Z3786⟩⟩,⟨⟨⟨Z179,Z3959,Z179,Z179⟩,Z958,(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z3180 u30 30) u54 54) u58 58) u64 64)⟩,⟨⟨Z440,Z4082,Z440,Z440⟩,Z1129,(R u106 Z2147 106),Z3386⟩,⟨Z628,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u48 (R (R Z2457 u40 40) u44 44) 48),Z3617⟩,⟨Z790,(R Z1552 u90 90),Z2850,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z847 65),Z1579,(R u121 Z2939 121)⟩,⟨⟨Z291,Z3988,Z291,Z291⟩,Z1012,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3231⟩,⟨⟨Z499,(R Z4145 u107 107),Z499,Z499⟩,Z1177,(R Z2194 u44 44),Z3454⟩,⟨Z699,(R Z1390 u123 123),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3910,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z878 26),Z1598,(R u124 Z3097 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4016,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1051,(R u37 Z1910 37),(R u124 Z3303 124)⟩,⟨Z551,Z1203,Z2325,Z3519⟩,⟨(R u71 Z733 71),(R Z1469 u30 30),Z2700,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3940,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z928,Z1638,(R u121 Z3132 121)⟩,⟨⟨(R u1 Z396 1),(R Z4057 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1112,(R u101 (R u71 Z1988 71) 101),Z3338⟩,⟨Z594,(R u57 (R u26 Z1245 26) 57),Z2375,Z3577⟩,⟨Z770,Z1529,(R (R Z2805 u114 114) u120 120),Z3792⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3964,(R Z190 u100 100),(R Z190 u100 100)⟩,Z969,(R u101 (R u65 Z1692 65) 101),Z3186⟩,⟨⟨Z451,(R Z4088 u107 107),Z451,Z451⟩,(R u7 Z1139 7),(R u106 Z2156 106),Z3401⟩,⟨Z644,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3645⟩,⟨Z801,Z1556,(R (R u56 (R (R (R Z2880 u40 40) u52 52) u54 54) 56) u64 64),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z856 65),Z1583,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z303 7),Z3997,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1019,(R u37 (R Z1888 u5 5) 37),(R Z3235 u64 64)⟩,⟨⟨Z506,Z4167,Z506,Z506⟩,(R u56 Z1189 56),(R u37 Z2278 37),Z3477⟩,⟨Z703,Z1425,(R Z2615 u52 52),Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3918,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u50 Z883 50),Z1606,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨(R u7 Z340 7),Z4037,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1064,(R u101 Z1934 101),Z3319⟩,⟨(R (R Z570 u28 28) u44 44),Z1219,Z2339,Z3534⟩,⟨(R u71 Z742 71),Z1474,(R Z2722 u54 54),Z3764⟩⟩,⟨⟨⟨Z155,Z3945,Z155,Z155⟩,Z940,Z1649,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z415 65),Z4065,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1121,(R (R (R Z2058 u100 100) u112 112) u120 120),Z3353⟩,⟨Z598,(R u57 Z1254 57),(R u48 Z2385 48),Z3591⟩,⟨(R u48 Z774 48),Z1536,(R u56 Z2810 56),Z3824⟩⟩,⟨⟨⟨Z261,Z3969,Z261,Z261⟩,(R Z991 u28 28),Z1712,Z3198⟩,⟨⟨(R Z462 u42 42),Z4100,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u7 Z1149 7),(R (R u106 Z2166 106) u122 122),Z3427⟩,⟨Z653,(R Z1362 u28 28),(R u57 (R u50 Z2497 50) 57),Z3654⟩,⟨(R Z809 u112 112),Z1560,(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3900,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z866 26),Z1588,(R u57 Z3011 57)⟩,⟨⟨(R u71 Z320 71),Z4002,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,(R u101 Z1892 101),(R Z3258 u123 123)⟩,⟨Z519,(R u56 Z1195 56),(R u37 Z2294 37),Z3505⟩,⟨(R u7 Z710 7),(R u124 Z1429 124),Z2627,Z3743⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3924 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z912 u90 90) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z362 71),Z4045,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1075 u69 69),(R u101 Z1939 101),Z3324⟩,⟨Z574,(R Z1230 u120 120),Z2349,Z3564⟩,⟨(R u71 Z749 71),Z1490,(R u101 Z2740 101),Z3780⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3950,(R u36 Z160 36),(R u36 Z160 36)⟩,Z947,Z1656,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z427 65),(R Z4071 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1125,(R u121 (R u106 Z2096 106) 121),Z3380⟩,⟨Z609,(R u121 Z1279 121),Z2408,Z3613⟩,⟨(R u48 Z778 48),Z1546,Z2817,Z3828⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3978,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z996 u28 28) u52 52),(R u106 Z1756 106),(R Z3206 u122 122)⟩,⟨⟨Z477,(R Z4117 u107 107),Z477,Z477⟩,(R u71 Z1163 71),Z2181,Z3436⟩,⟨(R Z675 u30 30),(R Z1366 u28 28),(R u121 Z2525 121),Z3661⟩,⟨(R u1 Z817 1),Z1565,(R u57 Z2922 57),Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296198 ok2296198)
