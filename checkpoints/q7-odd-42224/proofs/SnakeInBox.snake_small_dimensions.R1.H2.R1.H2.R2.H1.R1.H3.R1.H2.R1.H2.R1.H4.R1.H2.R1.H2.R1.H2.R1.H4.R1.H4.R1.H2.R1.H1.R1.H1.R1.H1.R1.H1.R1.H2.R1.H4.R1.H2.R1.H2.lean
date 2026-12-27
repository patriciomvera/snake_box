import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2296182 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473729) (lf 155653) (lf 155653)) (lf 123708011454621) (lf 9445602264933327044768) (lf 1053968771877191842)) (node (node (lf 95118293082253) (lf 3506545) (lf 95118293082253) (lf 95118293082253)) (lf 128104984289447) (lf 15906480325) (lf 130307833036972)) (node (node (lf 5704425477) (lf 138548666662936) (lf 5704425477) (lf 5704425477)) (lf 35737416622121) (lf 119311441649815) (lf 8389615675)) (node (node (lf 981886983952621714) (lf 14228676692) (lf 981886983952621714) (lf 981886983952621714)) (lf 138001528610971) (lf 123709890928845) (lf 3449251))) (node (node (node (lf 2483101701) (lf 3277139) (lf 2483101701) (lf 2483101701)) (lf 15235080355) (lf 13758931077) (lf 128108608643239)) (node (node (lf 1302663) (lf 3359103) (lf 1302663) (lf 1302663)) (lf 102815948431523) (lf 6510223437) (lf 7449976913)) (node (node (lf 47830836387863) (lf 94569274638376) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 14564384921) (lf 208915598884972)) (node (node (lf 6936696433977169445004) (lf 15034081376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905906333) (lf 69825498701911) (lf 3178773))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (lf 303109) (lf 15638143173) (lf 1925227)) (node (node (lf 82209907429036952849055752) (lf 12483354682) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739125925) (lf 14698586323) (lf 974899)) (node (node (lf 10330573011789929414664) (lf 13087637548) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3422855189) (lf 104576584825608357357961242) (lf 14093884496544902398014)) (node (node (lf 10805829783) (lf 126458870415456) (lf 10805829783) (lf 10805829783)) (lf 106115691405471) (lf 9371950412022486253726) (lf 3522845))) (node (node (node (lf 84122371432581) (lf 3359079) (lf 84122371432581) (lf 84122371432581)) (lf 11745419427) (lf 1925315) (lf 8389501035)) (node (node (lf 12013707411) (lf 16912539772) (lf 12013707411) (lf 12013707411)) (lf 4228243495) (lf 121510330785989) (lf 8523800663)) (node (node (lf 7969822190145161560200) (lf 123157785346106) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954029718) (lf 68725987057749) (lf 17249050849)) (node (lf 53330676293661) (lf 35738356162593) (lf 141302345375905) (lf 3440941)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (lf 7084274890716363292816) (lf 581699) (lf 1603340847951921220)) (node (node (lf 918820095555379332) (lf 3424627) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034123428) (lf 15906480269) (lf 7449960495)) (node (node (lf 117108525670547) (lf 102265050841116) (lf 117108525670547) (lf 117108525670547)) (lf 26941055115281) (lf 999917878962077846) (lf 8255135803)) (node (node (lf 10477894764999764770828) (lf 15033983072) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 9224227824150619963546) (lf 123709890863261) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3473749) (lf 4630618117) (lf 4630618117)) (lf 2751766563) (lf 1630279) (lf 1044962122311188646)) (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (lf 129205167022243) (lf 15101206733) (lf 7449747505)) (node (node (lf 14429659287) (lf 13087604776) (lf 14429659287) (lf 14429659287)) (lf 106114751733905) (lf 14564368537) (lf 208915598770268)) (node (node (lf 8117414157133615890572) (lf 16913129596) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1564735) (lf 69825364418591) (lf 3293463))) (node (node (node (lf 319495) (lf 3408225) (lf 319495) (lf 319495)) (lf 94569074278532) (lf 1044953874094915720) (lf 16040960235)) (node (node (lf 10805715081) (lf 1597575) (lf 10805715081) (lf 10805715081)) (lf 8707709976289488486564) (lf 14698569875) (lf 811091)) (node (node (lf 119307280507029) (lf 117659287601196) (lf 119307280507029) (lf 119307280507029)) (lf 3355738132) (lf 14967070931) (lf 141304358756543)) (node (node (lf 12819095707) (lf 139653412798566) (lf 12819095707) (lf 12819095707)) (lf 17114341567) (lf 53332690018385) (lf 3211559))) (node (node (node (lf 10268778629) (lf 3506535) (lf 10268778629) (lf 10268778629)) (lf 8486285992611741450374) (lf 5436448837) (lf 893005)) (node (node (lf 7748434236364146507923) (lf 92369177608216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702695) (lf 990910679573217428) (lf 17248755897)) (node (node (lf 32437539397651) (lf 12885450816) (lf 32437539397651) (lf 32437539397651)) (lf 1581241) (lf 68725718556749) (lf 1157564759124213952)) (node (lf 53330676293649) (lf 1441187619047604256) (lf 9445746397716005126304) (lf 3211569)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (lf 2617548835) (lf 1630403) (lf 1603340847549022244)) (node (node (lf 385031) (lf 3219847) (lf 385031) (lf 385031)) (lf 8560118009301034107016) (lf 647239) (lf 69826438324271)) (node (node (lf 117108525670533) (lf 10469629980) (lf 117108525670533) (lf 117108525670533)) (lf 3288702993) (lf 53332287348761) (lf 16980598971)) (node (node (lf 10478164982626875768844) (lf 16913031292) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 106115557187741) (lf 139103053717661) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3408215) (lf 10000343173) (lf 10000343173)) (lf 3020234789) (lf 8486466157489704943750) (lf 860263)) (node (node (lf 3288473613) (lf 10201653272) (lf 3288473613) (lf 3288473613)) (lf 26941055082509) (lf 1728595) (lf 1657385143260479568)) (node (node (lf 7895918115861830975622) (lf 117659019165736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 483379) (lf 15101272217) (lf 1153060609606910140)) (node (node (lf 4228128799) (lf 123159530176596) (lf 4228128799) (lf 4228128799)) (lf 69823350956079) (lf 140202833862871) (lf 3473689))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (lf 10846892702916925472774) (lf 12175328519692063703106) (lf 16846282987)) (node (node (lf 14027071633) (lf 14228185172) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488437388) (lf 46734814781461) (lf 2056419)) (node (node (lf 101715631349909) (lf 139649520484396) (lf 101715631349909) (lf 101715631349909)) (lf 12819308695) (lf 1810525) (lf 1153061709118423230)) (node (lf 14966841503) (lf 12819325087) (lf 53332287299617) (lf 3408169))) (node (node (node (lf 11342651529) (lf 3457387) (lf 11342651529) (lf 11342651529)) (lf 57727112224777) (lf 6241755205) (lf 7315497005)) (node (node (lf 1946329107) (lf 10201096216) (lf 1946329107) (lf 1946329107)) (lf 12819226795) (lf 1761367) (lf 17181638840)) (node (node (lf 102815008792731) (lf 116561118134336) (lf 102815008792731) (lf 102815008792731)) (lf 106115288604825) (lf 105180088500219139439820828) (lf 3227907)) (node (lf 123705863954589) (lf 141300197744801) (lf 843875) (lf 3244351)))) (node (node (node (node (lf 873787397950718084) (lf 3342667) (lf 873787397950718084) (lf 873787397950718084)) (lf 11208532131) (lf 5704884293) (lf 108203214782563847118798918)) (node (node (lf 1187975) (lf 3441021) (lf 1187975) (lf 1187975)) (lf 10994520702001000833058) (lf 1695943) (lf 1144045712696983758)) (node (node (lf 954848892909928580) (lf 123155772080156) (lf 954848892909928580) (lf 954848892909928580)) (lf 4362477585) (lf 119311441764505) (lf 16846250171)) (node (node (lf 86322065875085) (lf 14228774996) (lf 86322065875085) (lf 86322065875085)) (lf 139100906021021) (lf 1826911) (lf 3260687))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (lf 335909) (lf 15638077639) (lf 1908967)) (node (node (lf 5435957257) (lf 11275395112) (lf 5435957257) (lf 5435957257)) (lf 11068532859376786243596) (lf 6107619411) (lf 1657384043480219696)) (node (node (lf 18143619751945) (lf 139649252048936) (lf 18143619751945) (lf 18143619751945)) (lf 1466531) (lf 6241869907) (lf 2089087)) (node (node (lf 4228112407) (lf 123159664394326) (lf 4228112407) (lf 4228112407)) (lf 11732417495893935505438) (lf 140202699579551) (lf 3277083))) (node (node (node (lf 22541666164741) (lf 3424613) (lf 22541666164741) (lf 22541666164741)) (lf 127004935774371) (lf 1925325) (lf 1941613)) (node (node (lf 3422724115) (lf 15033491552) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 12544182333624451366932) (lf 1859763)) (node (node (lf 7969714099905612644488) (lf 12482895930) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096216887446) (lf 68725718605909) (lf 141304359002337)) (node (lf 53330676293663) (lf 17114325167) (lf 12986944728738332016672) (lf 3195179))) (node (node (node (lf 9887797112474236461060) (lf 3408241) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10920940892388331929608) (lf 14027432133) (lf 68726792233005)) (node (node (lf 1677893637) (lf 116558433779736) (lf 1677893637) (lf 1677893637)) (lf 16040583343) (lf 103367511432038939215151126) (lf 2056315)) (node (node (lf 120409073868947) (lf 138551351017536) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 139103322218715) (lf 3293443)) (node (lf 106113677893785) (lf 7121298999747529801888) (lf 6913024035) (lf 3350935))))) (node (node (node (node (node (lf 548883) (lf 3506497) (lf 548883) (lf 548883)) (lf 106113677861009) (lf 9445602263833815416992) (lf 7315726405)) (node (node (lf 112711552868493) (lf 3539313) (lf 112711552868493) (lf 112711552868493)) (lf 128105521160357) (lf 13758931085) (lf 1957999)) (node (node (lf 83418980732527781374738436) (lf 139648178307096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719401) (lf 999917878962176198) (lf 8523833451)) (node (node (lf 1286173) (lf 14362001475) (lf 1286173) (lf 1286173)) (lf 7010609527555859234970) (lf 139103322218709) (lf 3482023))) (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (lf 15235113123) (lf 14295801989) (lf 131407143526567)) (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (lf 129205167038635) (lf 5436448785) (lf 7449976881)) (node (node (lf 10256777031044682629126) (lf 102265856147496) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 106114751766697) (lf 15101272277) (lf 208915598884956)) (node (node (lf 8117414157133615939732) (lf 15435874383) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864795044787617948) (lf 53332690001951) (lf 3211543))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 95119098552483) (lf 15637979273) (lf 7315742763)) (node (node (lf 9731940489) (lf 12885426183) (lf 9731940489) (lf 9731940489)) (lf 130303739125901) (lf 14295916691) (lf 1007715)) (node (node (lf 10330573015638421454856) (lf 11543371820) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 409636) (lf 14967087323) (lf 14093884496544365527102)) (node (node (lf 12819112095) (lf 138553498501216) (lf 12819112095) (lf 12819112095)) (lf 140200686117051) (lf 1843297) (lf 3178785))) (node (node (node (lf 92918464454789) (lf 3408231) (lf 92918464454789) (lf 92918464454789)) (lf 127005338427555) (lf 1925339) (lf 7315742765)) (node (node (lf 10403111059) (lf 17046683655) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 121510330785941) (lf 7986798679)) (node (node (lf 1269787) (lf 126456320278586) (lf 1269787) (lf 1269787)) (lf 104465551376534) (lf 53332555767837) (lf 17249050817)) (node (lf 35736342700049) (lf 1441187619047604256) (lf 9445746397716005191888) (lf 3457325)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (lf 8265006124671624773776) (lf 680003) (lf 1603340847951921188)) (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 8523735143)) (node (node (lf 86321931657349) (lf 105563585773596) (lf 86321931657349) (lf 86321931657349)) (lf 3288703017) (lf 1777753) (lf 17114833147)) (node (node (lf 85837127537679366701088780) (lf 15435874371) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 9224218816401005428890) (lf 139103322218653) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3490133) (lf 2483200005) (lf 2483200005)) (lf 2751766563) (lf 12027664488512300269574) (lf 1071984270166769830)) (node (node (lf 927837191354318982) (lf 3506559) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053937981860438178) (lf 14027432081) (lf 7315726417)) (node (node (lf 10671546515) (lf 11274936360) (lf 10671546515) (lf 10671546515)) (lf 864788446912544912) (lf 14564368537) (lf 141304224653533)) (node (node (lf 1302559) (lf 17046683727) (lf 1302559) (lf 1302559)) (lf 35738356244527) (lf 105784551419033653416149022) (lf 3375385))) (node (node (node (lf 581639) (lf 3440993) (lf 581639) (lf 581639)) (lf 1368103) (lf 1044953874766020744) (lf 15906726115)) (node (node (lf 11879456905) (lf 1695751) (lf 11879456905) (lf 11879456905)) (lf 8707655931444491223180) (lf 8043744303020015894674) (lf 811059)) (node (node (lf 88520954929289) (lf 123156845821996) (lf 88520954929289) (lf 88520954929289)) (lf 294932) (lf 14967070875) (lf 140204578824415)) (node (node (lf 14966579355) (lf 139654889193596) (lf 14966579355) (lf 14966579355)) (lf 140200686117039) (lf 53332689952801) (lf 3227943))) (node (node (node (lf 92919001391241) (lf 3539303) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 6241787981) (lf 892973)) (node (node (lf 1220629) (lf 94568200896536) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 972894631594852500) (lf 15638143161)) (node (node (lf 50031738724379) (lf 13087801408) (lf 50031738724379) (lf 50031738724379)) (lf 12416524441) (lf 51132995575837) (lf 3162371)) (node (lf 87046200935750735069642768) (lf 1441187619047604256) (lf 9445746397715736690848) (lf 3359035)))) (node (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (lf 2885984291) (lf 1728707) (lf 1603340847951675428)) (node (node (lf 385055) (lf 3375485) (lf 385055) (lf 385055)) (lf 1400875) (lf 778319) (lf 69826438291503)) (node (node (lf 702645114753925252) (lf 13892812828) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737416572945) (lf 53332287332377) (lf 17114816747)) (node (node (lf 88521223397525) (lf 17046683715) (lf 88521223397525) (lf 88521223397525)) (lf 139101174472891) (lf 139103053652125) (lf 3162383))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (lf 24741763391493) (lf 14027382981) (lf 7047274537)) (node (node (lf 5435957261) (lf 10469212167) (lf 5435957261) (lf 5435957261)) (lf 11068262641749675245580) (lf 5839167571) (lf 1657385143260479536)) (node (node (lf 1253401) (lf 123156577386536) (lf 1253401) (lf 1253401)) (lf 417827) (lf 1777817) (lf 1153060609606779068)) (node (node (lf 6375612447) (lf 126458065109076) (lf 6375612447) (lf 6375612447)) (lf 69823350956063) (lf 123710025162911) (lf 3490073))) (node (node (node (lf 1630343) (lf 3539297) (lf 1630343) (lf 1630343)) (lf 10847144907794593103878) (lf 1695949) (lf 16040943787)) (node (node (lf 14027202705) (lf 14362001415) (lf 14027202705) (lf 14027202705)) (lf 1433647) (lf 51132995510293) (lf 2056403)) (node (node (lf 119307817394325) (lf 105565599039546) (lf 119307817394325) (lf 119307817394325)) (lf 12416508055) (lf 53332555817045) (lf 1153061708313116862)) (node (lf 1318945) (lf 17114325179) (lf 12986944728738600517712) (lf 3424553))) (node (node (node (lf 6198790635083801870468) (lf 3539307) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920688686960707141640) (lf 7315497029) (lf 8389501005)) (node (node (lf 5704425491) (lf 13087473688) (lf 5704425491) (lf 5704425491)) (lf 16040452267) (lf 48934106587207) (lf 15571026104)) (node (node (lf 120407194837147) (lf 117660629778496) (lf 120407194837147) (lf 120407194837147)) (lf 12953526441) (lf 105181121531399715726917660) (lf 3252619)) (node (lf 106113677910169) (lf 141300197728417) (lf 876643) (lf 3277119)))) (node (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (lf 11476967587) (lf 5704818693) (lf 108203214782563847118798886)) (node (node (lf 1302673) (lf 3473789) (lf 1302673) (lf 1302673)) (lf 10994736874783114616866) (lf 1827023) (lf 1076488969238724782)) (node (node (lf 954848893111279748) (lf 126454307012636) (lf 954848893111279748) (lf 954848893111279748)) (lf 91880723694654925561987088) (lf 15101272279) (lf 16846119099)) (node (node (lf 121506572230805) (lf 14362001487) (lf 121506572230805) (lf 121506572230805)) (lf 106115557073053) (lf 53332690034775) (lf 3293455))) (node (node (node (lf 13221601413) (lf 3473755) (lf 13221601413) (lf 13221601413)) (lf 2751766533) (lf 14564253833) (lf 15638257833)) (node (node (lf 3288604689) (lf 11543085063) (lf 3288604689) (lf 3288604689)) (lf 97318390292645) (lf 5839151123) (lf 1007735)) (node (node (lf 48930482233365) (lf 102266124582956) (lf 48930482233365) (lf 48930482233365)) (lf 1466515) (lf 8255152219) (lf 69826438225983)) (node (node (lf 6375596055) (lf 126458199326806) (lf 6375596055) (lf 6375596055)) (lf 11732696719070832476190) (lf 8265145767599913156766) (lf 3326235))) (node (node (node (lf 22541666230281) (lf 3457381) (lf 22541666230281) (lf 22541666230281)) (lf 11745435815) (lf 1794255) (lf 893035)) (node (node (lf 5570207763) (lf 15435874311) (lf 5570207763) (lf 5570207763)) (lf 7449485359) (lf 12544200348022960848916) (lf 1728691)) (node (node (lf 7969822190145161576596) (lf 13893058618) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104465954128038) (lf 51133398294557) (lf 141304359002305)) (node (lf 35736342732825) (lf 17114325151) (lf 12986944727638820388896) (lf 3244331))) (node (node (node (lf 9887797121270329483268) (lf 3441009) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920940892388331913224) (lf 14832771277) (lf 139104127639725)) (node (node (lf 5704458261) (lf 117657945423896) (lf 5704458261) (lf 5704458261)) (lf 8781505959783715651750) (lf 103367511405016791359471638) (lf 8523849851)) (node (node (lf 837756402579759250) (lf 139650862661696) (lf 837756402579759250) (lf 837756402579759250)) (lf 11585104751532957909034) (lf 139103053766869) (lf 3318163)) (node (lf 123705863938201) (lf 9445602264933595545776) (lf 15772475619) (lf 3375425))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522881) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863905425) (lf 1597507) (lf 7046996005)) (node (node (lf 95118293049477) (lf 3359091) (lf 95118293049477) (lf 95118293049477)) (lf 128104447385737) (lf 15906611405) (lf 7449960551)) (node (node (lf 86321931657363) (lf 92369446043676) (lf 86321931657363) (lf 86321931657363)) (lf 4362477615) (lf 999917878962176150) (lf 8523833435)) (node (node (lf 18143888187405) (lf 14362894422) (lf 18143888187405) (lf 18143888187405)) (lf 9224227824150620029098) (lf 123709890928797) (lf 3514795))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (lf 8338730055520019054755) (lf 117111747289221) (lf 1071984270166999238)) (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (lf 102816082649251) (lf 6510223377) (lf 7449944145)) (node (node (lf 10268893331) (lf 105564391079976) (lf 10268893331) (lf 10268893331)) (lf 97318390276241) (lf 15101272277) (lf 1711436586065690716)) (node (node (lf 8117414157133615939724) (lf 15436734566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1135012671898730668) (lf 69825498701855) (lf 3227927))) (node (node (node (lf 73735) (lf 3342687) (lf 73735) (lf 73735)) (lf 95119098552453) (lf 1044953874766020804) (lf 7449960491)) (node (node (lf 10805715085) (lf 12886007872) (lf 10805715085) (lf 10805715085)) (lf 130304007577765) (lf 14698602707) (lf 1007699)) (node (node (lf 10330573015638421438472) (lf 13892943916) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 409620) (lf 16846135515) (lf 14093884494345342271550)) (node (node (lf 14966595743) (lf 139653010145376) (lf 14966595743) (lf 14966595743)) (lf 12953575599) (lf 53332690051161) (lf 3244321))) (node (node (node (lf 9731907717) (lf 3424615) (lf 9731907717) (lf 9731907717)) (lf 15503515811) (lf 1053962173398220994) (lf 68726792478765)) (node (node (lf 14161207443) (lf 17046757502) (lf 14161207443) (lf 14161207443)) (lf 7449600047) (lf 117112149942421) (lf 17248887001)) (node (node (lf 32437673631771) (lf 138550948364346) (lf 32437673631771) (lf 32437673631771)) (lf 12953526441) (lf 68725987057741) (lf 141304224555201)) (node (lf 53328528744465) (lf 175926223028272) (lf 8302034753247350751392) (lf 3522861)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (lf 8265006124671624741008) (lf 811075) (lf 13134568226422138634276)) (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (lf 8560118005452542083208) (lf 1695823) (lf 7449927727)) (node (node (lf 117108525703317) (lf 10469531676) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605713) (lf 53332287348821) (lf 16980599019)) (node (node (lf 10478164982626875818004) (lf 15436636262) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 9224227823600260169882) (lf 139103053717709) (lf 3178765))) (node (node (node (lf 4630683653) (lf 3539285) (lf 4630683653) (lf 4630683653)) (lf 3020202019) (lf 12027736546106338197510) (lf 1071983720075411622)) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 15101206673) (lf 7315529777)) (node (node (lf 14429642899) (lf 13892911144) (lf 14429642899) (lf 14429642899)) (lf 864788446912512144) (lf 1843417) (lf 141304224653501)) (node (node (lf 2214846491) (lf 17047347326) (lf 2214846491) (lf 2214846491)) (lf 35738356244511) (lf 123710025195735) (lf 3408153))) (node (node (node (lf 1122439) (lf 3473761) (lf 1122439) (lf 1122439)) (lf 56627600613411) (lf 1044953874766004360) (lf 15906726059)) (node (node (lf 14026940553) (lf 1695879) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488486540) (lf 1744981) (lf 679987)) (node (node (lf 101715631349911) (lf 126455380754476) (lf 101715631349911) (lf 101715631349911)) (lf 12416606375) (lf 14698569883) (lf 1153061709118554334)) (node (lf 12819095703) (lf 140200686117023) (lf 53332555800657) (lf 3309863))) (node (node (node (lf 10268844169) (lf 3359083) (lf 10268844169) (lf 10268844169)) (lf 26940786663461) (lf 7315529805) (lf 8389501005)) (node (node (lf 1677893651) (lf 102264782405656) (lf 1677893651) (lf 1677893651)) (lf 16040468655) (lf 990909030104334484) (lf 17181769944)) (node (node (lf 10404368998033204142098) (lf 12885549120) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515689) (lf 68725718556701) (lf 3187075)) (node (lf 88521357631641) (lf 175926222913568) (lf 9445746396616225063072) (lf 3440955)))) (node (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (lf 6644080675) (lf 1859779) (lf 1892455)) (node (node (lf 647215) (lf 3391869) (lf 647215) (lf 647215)) (lf 32438747504683) (lf 909391) (lf 140203773485231)) (node (node (lf 954848893111279762) (lf 116558702215196) (lf 954848893111279762) (lf 954848893111279762)) (lf 4362477609) (lf 14564384981) (lf 17114816731)) (node (node (lf 88521223397517) (lf 17047249022) (lf 88521223397517) (lf 88521223397517)) (lf 103916399599773) (lf 9298167940976811344076) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (lf 3020234789) (lf 15637995717) (lf 7047274537)) (node (node (lf 2214731785) (lf 10470088732) (lf 2214731785) (lf 2214731785)) (lf 11068532859376786292772) (lf 6107603027) (lf 1657385143260282928)) (node (node (lf 18143619768341) (lf 126455112319016) (lf 18143619768341) (lf 18143619768341)) (lf 417811) (lf 1794139) (lf 1139548160517701820)) (node (node (lf 4228112411) (lf 138552693194836) (lf 4228112411) (lf 4228112411)) (lf 69823216705583) (lf 140202833862815) (lf 3522841))) (node (node (node (lf 1122313) (lf 3375461) (lf 1122313) (lf 1122313)) (lf 96218610196643) (lf 1679555) (lf 15772442795)) (node (node (lf 7674638256168252833928) (lf 14362402902) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719403) (lf 12544200349672429731908) (lf 2056371)) (node (node (lf 101715094446217) (lf 12482797626) (lf 101715094446217) (lf 101715094446217)) (lf 12819259559) (lf 68725987057755) (lf 1148555359906676926)) (node (lf 35736342749213) (lf 140200551866543) (lf 12986944728738600517664) (lf 3457321))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (lf 10920940892388331929636) (lf 5167947789) (lf 8389500973)) (node (node (lf 1946361877) (lf 10201194520) (lf 1946361877) (lf 1946361877)) (lf 12819226791) (lf 52232641470487) (lf 140753059381432)) (node (node (lf 102814874558611) (lf 123158187999296) (lf 102814874558611) (lf 102814874558611)) (lf 12953526425) (lf 105181121517887267174711324) (lf 3260675)) (node (lf 123705863954585) (lf 141300197695649) (lf 811043) (lf 3309887)))) (node (node (node (node (lf 872488965) (lf 3244369) (lf 872488965) (lf 872488965)) (lf 15235063971) (lf 11953868503918561476612) (lf 108203214755541699262988326)) (node (node (lf 1433745) (lf 3506557) (lf 1433745) (lf 1433745)) (lf 10994736881380318601250) (lf 1958095) (lf 1144045712696787118)) (node (node (lf 1237015) (lf 138548935098396) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 1777879) (lf 2072701)) (node (node (lf 88521223348365) (lf 14362992726) (lf 88521223348365) (lf 88521223348365)) (lf 139101174472877) (lf 69825498701915) (lf 3326223))) (node (node (node (lf 11074183301) (lf 3178845) (lf 11074183301) (lf 11074183301)) (lf 3020201989) (lf 15637995657) (lf 15638257833)) (node (node (lf 5436088337) (lf 11543830572) (lf 5436088337) (lf 5436088337)) (lf 97318390292621) (lf 102157552558725185994768402) (lf 974947)) (node (node (lf 10330320810210796666888) (lf 105564659515436) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824099) (lf 6241869851) (lf 14093884496544902529118)) (node (node (lf 6375858207) (lf 138552827412566) (lf 6375858207) (lf 6375858207)) (lf 12953575611) (lf 9371954918371161129118) (lf 3375389))) (node (node (node (lf 9739988966106397196292) (lf 3506533) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127005338443943) (lf 1925327) (lf 8389501035)) (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 12544200349672429617172) (lf 137454121795762)) (node (node (lf 7969822186296669536392) (lf 116560715481146) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954128022) (lf 68725718605853) (lf 17249067233)) (node (lf 53328528777241) (lf 9371810785588751483038) (lf 141302345490641) (lf 3309867))) (node (node (node (lf 9887797121271134789636) (lf 3457393) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 128104447402149) (lf 15906513101) (lf 139104127393965)) (node (node (lf 1946329093) (lf 123155503644696) (lf 1946329093) (lf 1946329093)) (lf 1450033) (lf 122610110882003) (lf 8389615723)) (node (node (lf 981871590655615122) (lf 1695811) (lf 981871590655615122) (lf 981871590655615122)) (lf 11585104751532957909018) (lf 121510733455517) (lf 3326211)) (node (lf 106113677893777) (lf 9445602264933595545760) (lf 15504007331) (lf 3408193))))) (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (lf 123708011454617) (lf 565315) (lf 7315431461)) (node (node (lf 112711552966797) (lf 3391859) (lf 112711552966797) (lf 112711552966797)) (lf 6789194545579406164104) (lf 14832738445) (lf 8523735147)) (node (node (lf 117108257235091) (lf 94568469331996) (lf 117108257235091) (lf 117108257235091)) (lf 35737416605737) (lf 972895731106496662) (lf 8523833403)) (node (node (lf 51129505521685) (lf 15033172035) (lf 51129505521685) (lf 51129505521685)) (lf 9224227824150620029082) (lf 139103322218701) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3424597) (lf 2483134469) (lf 2483134469)) (lf 1351717) (lf 954875284410613892) (lf 1071984270166999206)) (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (lf 129205167055019) (lf 12396644407632502292496) (lf 7449944113)) (node (node (lf 10671562903) (lf 11274838056) (lf 10671562903) (lf 10671562903)) (lf 106114751766673) (lf 1777877) (lf 1711436586065690716)) (node (node (lf 8117414155484147122316) (lf 16912449615) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1135012671898730652) (lf 69825364451415) (lf 3277079))) (node (node (node (lf 188423) (lf 3375457) (lf 188423) (lf 188423)) (lf 92370051022980) (lf 972891882010476680) (lf 109412288176133265261609002)) (node (node (lf 11879456909) (lf 1105987) (lf 11879456909) (lf 11879456909)) (lf 6936768500368374268044) (lf 14430134419) (lf 1007667)) (node (node (lf 101715094462613) (lf 116559775957036) (lf 101715094462613) (lf 101715094462613)) (lf 3355738132) (lf 14832853147) (lf 141304358887615)) (node (node (lf 10671579287) (lf 138553901154406) (lf 10671579287) (lf 10671579287)) (lf 12953575583) (lf 53332690051153) (lf 3277089))) (node (node (node (lf 92919001325701) (lf 3457383) (lf 92919001325701) (lf 92919001325701)) (lf 15503581351) (lf 1679437) (lf 1024109)) (node (node (lf 14161240211) (lf 85772107743256) (lf 14161240211) (lf 14161240211)) (lf 11879702699) (lf 990910679573217476) (lf 17248886969)) (node (node (lf 50029859676187) (lf 139650460008506) (lf 50029859676187) (lf 50029859676187)) (lf 12953526425) (lf 68725987057693) (lf 17248821441)) (node (lf 53330676293657) (lf 175926223028256) (lf 9445746397716005191840) (lf 3178801)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (lf 1335331) (lf 1614019) (lf 1603338648525766692)) (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (lf 8560118009301034123400) (lf 663631) (lf 8523735087)) (node (node (lf 117108257235077) (lf 13087506460) (lf 117108257235077) (lf 117108257235077)) (lf 4362477613) (lf 48934106603545) (lf 16980599003)) (node (node (lf 10478164982626875817996) (lf 16912449603) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 106115557187757) (lf 121510330736797) (lf 3195149))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (lf 303139) (lf 15503909063) (lf 1908841)) (node (node (lf 2214731789) (lf 10200743943) (lf 2214731789) (lf 2214731789)) (lf 1417261) (lf 1008921229322190992) (lf 7047094321)) (node (node (lf 14429708439) (lf 116559507521576) (lf 14429708439) (lf 14429708439)) (lf 1466419) (lf 15101272217) (lf 1153060609606910172)) (node (node (lf 2214846487) (lf 117661971955796) (lf 2214846487) (lf 2214846487)) (lf 69823350956091) (lf 140202833862875) (lf 3424537))) (node (node (node (lf 1237127) (lf 3490145) (lf 1237127) (lf 1237127)) (lf 56628003282983) (lf 745549) (lf 16040943843)) (node (node (lf 11879587985) (lf 14227767303) (lf 11879587985) (lf 11879587985)) (lf 8707709974640019669132) (lf 51132995625029) (lf 13651140118577370775602)) (node (node (lf 119307280507017) (lf 138550008840236) (lf 119307280507017) (lf 119307280507017)) (lf 12819308711) (lf 9224371956933029675162) (lf 1153061709118554302)) (node (lf 14966579351) (lf 12819325103) (lf 53332555735073) (lf 3375401))) (node (node (node (lf 11342585993) (lf 3391851) (lf 11342585993) (lf 11342585993)) (lf 26940786663433) (lf 5436448781) (lf 8389500973)) (node (node (lf 46730922074131) (lf 105563317338136) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 990910679573102740) (lf 17181769912)) (node (node (lf 10404369013426501148690) (lf 13893107776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1515673) (lf 68725718491165) (lf 3195139)) (node (lf 106113677910173) (lf 141300197744817) (lf 1859683) (lf 3522875)))) (node (node (node (node (lf 1597603) (lf 3260747) (lf 1597603) (lf 1597603)) (lf 2886000675) (lf 1613893) (lf 61029808136231)) (node (node (lf 9961593105864873607174) (lf 3416479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58827026571307) (lf 1712335) (lf 140203773452463)) (node (node (lf 954846693886673028) (lf 117658213859356) (lf 954846693886673028) (lf 954846693886673028)) (lf 3288670225) (lf 14564384981) (lf 17114816699)) (node (node (lf 121506840682651) (lf 14227767375) (lf 121506840682651) (lf 121506840682651)) (lf 139100906021037) (lf 8265136760400524181660) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (lf 2751766533) (lf 13356277897) (lf 860201)) (node (node (lf 3288473609) (lf 11274616839) (lf 3288473609) (lf 3288473609)) (lf 11068532859376786292748) (lf 5704933395) (lf 1657385142991847472)) (node (node (lf 13745439023113) (lf 138549740404776) (lf 13745439023113) (lf 13745439023113)) (lf 1532083) (lf 6376104027) (lf 1153060608667254972)) (node (node (lf 6375596059) (lf 139652204838996) (lf 6375596059) (lf 6375596059)) (lf 69823216705567) (lf 140202699612375) (lf 3195163))) (node (node (node (lf 13745036271621) (lf 3391845) (lf 13745036271621) (lf 13745036271621)) (lf 11342766243) (lf 1794253) (lf 9224444023324234498218)) (node (node (lf 1812111379) (lf 15033171975) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 12544200349672429731860) (lf 1859795)) (node (node (lf 6789122479188201341064) (lf 13087752250) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12013854871) (lf 53332555816989) (lf 17249067261)) (node (lf 35736342749209) (lf 140200551866527) (lf 12986944728738600452128) (lf 3522857))) (node (node (node (lf 24740957921293) (lf 3375473) (lf 24740957921293) (lf 24740957921293)) (lf 89464347790445215167578120) (lf 7315628109) (lf 7315497005)) (node (node (lf 46731190542357) (lf 13892780056) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 103367511432038939215151174) (lf 140753059381432)) (node (node (lf 120409073885339) (lf 126456722931776) (lf 120409073885339) (lf 120409073885339)) (lf 12416524441) (lf 123709890978005) (lf 3285391)) (node (lf 88521223381137) (lf 141300197630113) (lf 7181492323) (lf 3326271)))) (node (node (node (node (lf 1409359877) (lf 3342673) (lf 1409359877) (lf 1409359877)) (lf 11476983971) (lf 14295867589) (lf 108203214782563847118569510)) (node (node (lf 1695889) (lf 3539325) (lf 1695889) (lf 1695889)) (lf 102816082665643) (lf 1712209) (lf 1144045712428351662)) (node (node (lf 47830433718291) (lf 139648446742556) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783085) (lf 14564384921) (lf 1711436586065690716)) (node (node (lf 103914654638229) (lf 15033172047) (lf 103914654638229) (lf 103914654638229)) (lf 139101174472861) (lf 53332690034719) (lf 3490065))) (node (node (node (lf 13221666949) (lf 3244381) (lf 13221666949) (lf 13221666949)) (lf 368677) (lf 15638077637) (lf 1908905)) (node (node (lf 5436219409) (lf 12482723847) (lf 5436219409) (lf 5436219409)) (lf 103915460059301) (lf 14430150867) (lf 974931)) (node (node (lf 10330573015638421454868) (lf 11543273516) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12550824083) (lf 6376087579) (lf 14093884496544902529086)) (node (node (lf 10805829787) (lf 139652339056726) (lf 10805829787) (lf 10805829787)) (lf 106115691405487) (lf 9371954918370892693662) (lf 3391773))) (node (node (node (lf 9740061023700435124228) (lf 3539301) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15503532199) (lf 1794243) (lf 7315742765)) (node (node (lf 10403094675) (lf 16912449543) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 119311307530437) (lf 8523800679)) (node (node (lf 7969822190145161576584) (lf 117660227125306) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167016493206) (lf 53332555767885) (lf 17249067201)) (node (lf 35736342732817) (lf 1581121) (lf 141302345474257) (lf 3391789))) (node (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (lf 101716705222823) (lf 14832738501) (lf 138554371817676)) (node (node (lf 5704491029) (lf 126454038577176) (lf 5704491029) (lf 5704491029)) (lf 3288719405) (lf 119311441748167) (lf 8389615707)) (node (node (lf 981886983952629915) (lf 14227767363) (lf 981886983952629915) (lf 981886983952629915)) (lf 11585104749883086422042) (lf 139103053766813) (lf 3350935)) (node (lf 123705863938193) (lf 9445602264933595480224) (lf 15772442787) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p2296182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x278e3858b5d136e26544d68ab9083e1c2c4ca89ad16ba26dc38689e30da6149c2734b7d8be218625bdc37513d92c263858b5d136e14a45844b778da62dda5bcc10d0a5613a25bbc5ed08f2139a5bac6390dd92dce04382ce8fab04a40ae47838f061f525b8c25f06b52dbe31f8a4c93cf279c13d47d3911a1f4a5b6ca3b0bb52dae3b089c493cf279c3e94815902a1142505c1db07cd2096505882496cf04a42834b5d8e161c444b3833116ba2d9c1a24b6986da0d725b3c0fb12062d962998b6386de1bca5b0c0fb16bf144c0f3813e96bb18fc4fd8938966b038c59a4b5b93f2259a5acc60f0d9213625abc0ff06892d561ba8b538a661bc25a8c36f06b52d3e094835c969b0ea41ad4b4b86ea2d2629086f0968f0dbc29886f0968b0e743b1873696870dac1ae4b4181f6136259fc39f03f21cdc24481a88297052c1434b3d8cfa1cda584c70b132a26b455c870d0da62c2259dc25706b508ce119827a902f21043bbc4510eee205a59cc08705a12cde177821f05592cd60e381808f6721443d94b3386be0d6c08e83a9027e0f8c598c9e70f5d2cbe39386c30c152cb61cb82a3059d2cae19889fe940f07d45034af382520d7a44ac63915e5215e42b88950c161b0c3904a538d8e1b045294b29870a0e0c38d81c702f92c9e0f38a3d0e41204625084a508a201e4408888f0f192c562bd8b14964b160c29284ee964703ec1a5482f914620ba590c337077a0e1a58fc0df163b151c0be476d812e1e4c3b6881b094d2c6e04b83bb16331e6443a87f2962f07143d0c0cf0155040e00281030ed6223c3d04b15898213b22d6c5ad098a140a589c12701552c460e983e6961f13042734b0d8ca21b72585c10f09d52c264f1841f09cd2c1e06782ed01552c163b6881108a12c0e34585a10e852c06198834295ff22443b74afd8632129435c4afb8c7a10c257cc6fb0e412bde198834895eb192434e82f905e60e12579c42f15321b5c31441cb8396152c2de4af1896613e23a2c5f10dbe186a3a1c7450d761d0a577c70706f52bb636086c70e812bae363834295d307e40fd897495cf0bdc176828e95cb2264413c88d104d17860e085e0959b14bc5664ae38d8e1c8a570cad701562b7e0b883d1070d2b5e14f8ad695bb0dd45414adb896a156426d4ad98d161ac251fc75b147d204e409845095af0f3c1c24ad58eae1cca569c75915a316c43a84acf85420e2a566c1fb02b12b2e388871713950f061df83c0959316843a04ac7837e2a9e1c3838b03862a9a562c31d01552b0e1cc873295830f4c1ae4aa986ee18fc5544abf8dae13a255ec3a907d12aee25485ec95731c343878464956f288c4494ab587960f340554ab38ac2176a526c7630ddd2186526886095630ef41ae4aaf84b602aa555c52b15552ab63ab86ec955704340ae4aa98a661bd2553c2f101551efe44b87be8413178c2f681c504112a961ed835c9547120423f872e954314b454fc7610dd91bde29886f6953b1c2c3974a9b8e2e0e3254cc42f0a0d2a5e37d8a958cea1c82549c7010e452a165428a6895230ddc53945e18bc2082a547c5270de51f8e15c87e30e412a3643f889a95170ddc544c533150f18fc3794a858896112420f84ae95071d8c3784a8187921d3a53fc40f082211221e0c3c1015529f642d887f105129ee12d8a79878a0d8253bc2eb14eb070c0554a738a661bca538c4970932112a52dc53314b51f063c387c08fc7226c43f87e294df0c840554a6d90f229ae44b88568f531304274477b8ef61ea2534c44b089211e421347818f02212a533c567032129961ba86f294c712cc26c4a61885e18a23dbc8910f6d1f7e44b87de946728cc41249f593ea215a52fc63f05192976294810702b91f6644887d89303260400c46f78ec21bda52dc7630ded2966468899901551f8626180e88c1b17c43358631057218343f08859911a216252bc95711820062103c52f040e057a52ac9b10eba26da529ca0f07c9294639e8a23108d293e0e5817c949b228c43b4a4b8d1a1a14524c09708a21e544488812948f0d6c1af81cd0261291640283ec948716142744a418b221cca51fc70b0e6128f64f983ec9477200c427c851109d28e629586f2946f175451ac8951467225c4244a31897e141a517c9f110f128b6359873d1457288c43b4a0f8e7e228650788a090cb22344324a298ac607842ea4a278c5e1bca512c8551447228c4504a218e221b7250fc68b0d6528762d085d49437076c1f64a198b221cd250bc4f9142b229c509c88d1065284626086dc941f228c3fd4a0d897e140a505c8970f5922163678723110a228c4494a098ada1c8a503c2050155281644286ce9407025c02f8793111e1e22500c08105a11e76407877f812e1dfc3ce49ff84620d0a4fec23f068527ee11c83429057079c1f347858f0a20aa4fcc3310689086e16882cd04360ab24fbc9f307cd27d644b87fc93e71ff44f8c897112927be1b789ed8a561bc24f5c85513d3228c43049e7911a1ffa3b9c005012e1dbc44887948ee300143b9877093cb21fc42d48058f0e20124f1c57b0b1a11924f0c3c907a60e8a4efc7fd13bb225c41249db800a11443b8888b102927662c1872e93af1c0439047e78f26223c3f349d58e261c5423249d383fe07c405549d1873608041ff446188c200624e7c5570b3617524e6c30f07c9) (ReplayFast.packedGroup 6 0xc9418e835895f70cdc121825706be0d6c09383cf015601ac192828695c30ef41c7836707f22dfc0938c2e958f0c8c1b883f88cff010433f82d095370a8460b8016950b0cfc6028014932b0cfc5fa858f02ea005438c8386895b12b406a49918e36153a4c6c33707a62a6a4c4c33f067a117a4c2c2c30582010a4c0c333066a1dc24b5c17107a20e0a4a0c33707a624a638b8384921f018c06a48f3871e0c7c19388d1878202ac0b8838291930cf41c548c78472241245ec33f071505e60bc845e916b266415082a3001a228e00a888889db1b6c19e840f09d9225e01d80888ce71dc43398814912325bc151800d12de0a84151888f802a21c2446c39515c1222e0508ac68033236400c487591c221d2439c8b110e521c64628870911323444c0486f91aa21ba436c8dd10d9214645a88509087239442148139172204a3fcc8bd0ff1221e3878baa90ff126457d4465919a1192208c05308211016463840490fb0be45424431893210c2216c491085910ae248842a885b1024216442b881210aa232c8c908c9005e00b8464801b00342324015802a119200cc989003121d64c8801890e723cc00c487192d60062437c985003121b64c6801890a3243c00c4843932a0062409c92900311fe64a0801888bf117c00c441188220062202c4050031104e209801888ab115400c440f881e006220ac41500311df63fc877c8fef1fe43fb47bb8ff21eea04bc843012d001642180048eeb21d43ba47cb91161f2a3d2c88b0f492036445880c900f2244409476f91221dba3c7c8910f1d1e4e44787928faf201c3eb47e5900e1f92367c88d0d9d20e644b88388f37225c3cd40c190a2030241ac85110691e7e43f879e90cf21fc43e483b90fe219a323c8a30c8d1e5e45187968d9f22243674839910e1b3a323c86d0c8d208643986468f3f21c4323479b90de191a2a0c83b0a811e5e41c8540897b208425e40c18f3e030204bc79b012d1e4e3c980968ef31e5c04b40058ef200123bac77500091df63be8004950b1d1c324869c94ff29fc5424aaf86d62aba408c48f10212b8619b8ae096ef10345cd4af5893a2bd2563c0a7158d29a653f8a689407011450145818b022dda59fc593167d30be19b835c94b70dd452d4b6f86e62dba5d5c4c11755225628e8894965b19ec5964afb88222bea56bc33715ad178606885e0840f0dd410342538092094a128c04904a112f620584bc8b57124c2d5441d880e107202fc04500bd0176022805c885b012c216442b809610aa253c48f094d048e023812297a30f4c6174b07893a2c1a58bc49b162d01ce0268072895f125c2574131809e04c2134c05104d11a6e24e869a8b7b126c2de44cb8826132a34cc49d0d311a7624e869c8d3f127434f4601882a18022e0c49b0b8116ee24d85ba8b7f126c2df4431882210c258fc2f317a1066e0cd8b1e8397126c0e54c33895a02aa618c68b0be2186a57fc42f0c490e261c480968f47001457f87a2985f1c5c3aa4c2d866a0ccc11b877098571cfc35983030e7a1acc0de83170f331e641dc476f8ede0012614c2ad058d309e0318286984b055406a4c23913e0df43f7c8070fdd1fae45187ea94ef033c53b414d86b605341b14c218d96182a60fc6cb068d307619280aa940b228c5024c1b81e61dca60cc2a10709305e38c8384982b16642814c13825e0d72608c6d50ea1303e00581188a8b15142a18750971f2e3c1a24487890a121c1664c0d809e01441b14b8d971a1c8a605c1290a110d664ea80ab066e013c028835893ab256c4ea4c09866e0e546024c07866e301638c82a30709300e11c88e898031c64324874e8b4f16a42d38a4897ff1d4c5f947c3812e1e4c44787c297fb1a2c4b14bfb8936125c2f54bf98df61c8a5fbc42f0a112c6658288088f332c6404b438990ea1e621c1c3890daa0e0a5fac5450a8e0e1a5f9c96112ce16844af4bf181020682213c40f084d2b36027804d116a2b344584bef810a09141674bed8966135a5f5c49d093218aa557c35d06b6049c5574be9807a04625f3c3a9023a0d825f2c3c7078a02aa5f1cba106852f8602880530c552f7e1948a6e8ca31d4c3a8849d0daa19441ad825f0d350f6e1ec83db01552f76094815e97b703ac1a24bd9896613ea12ec25d0d2e189a4eac8c10155255e38b895713a92f5e1e9875097ab04745e9c5990a092f4632982aa979f090c15082c6979b0a841124bcb80de0a3a5e4c4b90b3613da5e3c6fb0e812f1604081f703511dae447876b00092f0e038828e906714cc31f807108991e063c0883294f70d9453d4bc181ea0d125dfc5070a1213142de4bbd86460fea5ddc9e90f9d2ee640283e6976f1c0440cc5670e45114640c8450976b03ec1a24bb38ed21bc25d8c2390c6e09ea5d7c14316620fb242bc89710ad2eb625f851509d12eae2bd854e94eb0d7c1ae82f514e92ea65cc8ba795ca1c8a5d2c71916412e8e07d814497431b1c3658727173f216c3054b9d8a6618fc0388448973717dc2fc89da9733158426b4b9780aa2e1a5cac6c509ad2e4e125835e97230d1c5c7c6cd09ad2e3657284d697171d9c5c4c51b0de12e1e1258278970b1c845c1ca2f0d712e0612b8a4696ff0c9c18f80aa8fcf0c6c3f3809695731c8442d8608951b1c7c42dca8d10b51ed633387208f5f22343d747878f0e1ed23cac795012d)) (q (ReplayFast.packedGroup 6 0x365617a82f70e9d364e405842a987f03e41a583ed004230fa6c5c2ef1b15364612083469b1f363443a8c19867a30626c6c33f02ea0e1a6c5c21f055536261b486f097ab32dc5ea4d87882e111a6c2c3eb10762002558c3371561333e11c8c1f199d2d361258b4c9b0710ac6c0c80d1029333e11c8cce9aff186c30c824f1afd2f5631f89368f671ecc427813f17aa17526bfc79d085530ce2f385ed0b6a30ca6bec5770b5e179a589c36717ca0d6c1ae82671625352e3318d4a9af70ce419d840e9af31b5c2754a3d947a1ca26bbc6fb0d161b7c6bac73d1ae728ac35846958d2a1d3a6b8c2390c1535be3af876712ce25842b08d6d8df618bc31c89630cce17c438f88931132226c4f4885904db219c136860a9ad72be451786b29ad30cbc5da4d678c72258a6b2cd5d0cea358e4f2889b0e41358637085a10e79357e3908a2f0d611896370882f144613dc312873c9abb19d46524d5b8a361bb23ddc37b06fa190c0b687bb08a13566337830b17092e2e1b48b8a94a329442e94d5781f6135a6aac12d098e2a62531c50f14c51376289856109ba1c7a50dc3151435354e2878bec9567144c25281e51565292e35c86b3094a128452541358ac212cc37085a1173213e409a85d49aa31d7c377426d8d161b7c359826d0c35353e1b48be507f935362898b9889bb226441384dc9a9717cc65241af835e06ec2ea41ad875a0f9c0d6837c9a93092c1ad4d4786020ec41f24d45902a203452485a90855350e3ec879496b317f41328626847729ac4ee841b04762d626a0c3131a7f078c1f648178d0e1cfa2b8c8170ae134f61e4835c9a7715a4336871e8beb123c24985d2845717d4115493f928622ec49f8a489a730c3c4904d378d0a1862119c059046534d60f187789a6710ac30e4d3180b208ec13d46458c8a0a6a662ccc504f133d66708cf50cd2201a697c6690cb6181c228877d096e03bc26c4d2d9352005c006801510e934ae2cc87409a530ebc62f48a39332228a626c70f0e1a23dc0068c4c9a4f1c343878c64911f223c49e4d25823a0d72691c981102908ae115860a9a43016c0f18144989b23dc386870f189931f635c8c7d094a1e52687c1e107cd341e68384d71a22343a68fc275004209e268ec76f0ee21e5434488149a37154c2ea4d19891e125435b4d178826105436e4d15891e124c2ec4d138942157c2e94d1189ae11c426c4d0f8eee21042b94d0d8816101c26c4d0b83ae0eb41f34d0983ae06ec09f4d07896a14dc26b4d05896a154c2ce87968f471e8c0914d03836206cc3a04d01892a124c39e4cff8816103450240c180b60c5c25280c099b71c1c2d28cda98fb1ae435984a118f90ed638383b50d1e1cfa67acce10c2610644034c81990233d2679c92d19e533f628e893099f72ed44974cf98d9e229a67accf5124533de334881499eb24bc63088e899e7003400b8015102533c61d78c9499df08fc1a44ccb873a332a440c8810d6d33b62968c7899d731844da4ce986d2339e29686f099cb1a2c36f873c99c71aa43a14ce18cb617cc3054cdf896a154c26b4cdd8d0e196c3594cdb876e1d02516c6350d1628b266cc60b04ea17bc125862699af28ac3594c81990233444ae48a3801a228a66ac4a50bb1334e07a89f899a308e45804b1996321072667c60f10ba1e141a386cd168133361b48ccb88060ff41e38b7e990332dc6404cc98c1618e42f889629977270465d89ba998f1cdc3998659143e278a662c24b198704741b14cc1927a32fe1b486ee98cb25bc6324cbd98c2254a65dc4b3193531160068c449973011c0228140996f03ec65ac239069504be09785068c4b10a434186249943079c1d08ca099671b1c1a34cb193020d1a657c93b195b08c41a54cab87620ecc3bc4ca98be218cc3054ca78e0e0ebc5644ca5846a182a651c1e703b62462650c3ed12121ff44ee8c9a993f12cc2898b5f09f21eae41787aa993b29b4359412f825e16f42814881909e220264dc51301ee158c26b4c9985ea09a264bc707159132563838c7699271b44369862906a6141a648c6250c520bdc34e4c8f84ea09ec12580550c5211242f784170c1d320664088ec991b21545758a04942b1cf450a84f699170da4644c51d0de1321e2a9855f08a1321638383af19070f944508c76983707a41148237183532066018b0098ff1a3c3bc4c7d8d0e201a564c6e1159131ee28e8c798c721bca63bc6df0d161cfa63ac779101a10b2639c0fb18d5311e0068c4698e31a0c62c4c6f873a3122636c59d0b4a2922184c05b03ca051203bc30900ee0ae2621c999073a31546214c51801a3142635c239068d31a625b84d698cf1d8c3ab897a98cb005c00a800d10e1223e399870f0e6e19f433d896f18aa005c4474c638abe176a630c0fb13f131264ad8c4898bf0c541f24c5d8c72316e28e86ec989331546244c598c72189a62bc4a11491315639987370e1a1c3c33e800c98a7127c35c4c51802a005c3fc4c4f860e0f92626c017002a21ca625c42f088d312639987370e1a1c3c33e8c47802e005452b4c45802e00544284c438e661cdc386870f0cfa228e00b88a298831d8c3b08974852b0a543b94c3f9662051261ec56703c2063261dc92b124e1dca61cc39501020b1a61bc6d309d130d64c3899f11ae1dca602c3050cba2922500c39514012eae3bf88449737) (ReplayFast.packedGroup 6 0x27a421588771b7e337462b48818b02254c08d8757033e1bcc31f8923062a259c31c89630dbe1a2c2f88d8707620ecc1d4862f09e6258445f895512b222046dd8dd718ae1c0c32d8a2c9baf1b7c382873d114a22a441d8d7f0c3612e41258839065e0d6a6ddc19f12c216044a9811b11020c543ab896707620ecc45f895512b21adc6dd88790e7a29ac38187051bae35c2440c4a511013776094895e910307a418c88810bb136ee45588a9109e219c2ec83e10d6d361e3798d871b75376625f84e69ba31a2c63b87430e0631b26c3c58112a6046c3ab819f0de6259c6c38dd91ba1376e3828a489ba3259c4b087430b4a168418a862f117e256431c89630dbe17c46c286b710ee220c4f488051afe07a41f54d85862a12942e58d851afd361e18a862f115a229445487d714d620ec4338dd90d6e127c31c89630dbe17c46e882391762183c02a8d869bb31a2c6b34dd78cd229226e9c5fb0db937360758cb48ba3043c275803502b913ce0cf858112a6046c3ab850b0de613cc6e6896712c218e42e84dcb8af613a22e8c62f12c61a2c36f85d11b9e16643a1863f115a22a4491880510ce0c546e545d192c618bc2148dd10c7e21ac49188050be20c541f585d11b7d37364b3863912c61a2c4b389610c72258c36f83b1076618bc45f895512b2373443b8dd30852374431f88651246229c2f883151b7e33742e48c571bab1c1439e4dd38dbe13c431788bf12aa25646e785990c7e248c2f883150d6e33742528c571afe1c1443288a70e7937364b38961075218e44b186df07620ecc31788bf12aa25644f48a231ba2373c2cc873d0e061c1462b8dcd062a36ea6e8c9630c5e10a45be4dcf8a1614246cb812912ba144c4764dcd8d861aec28589611b7e186c214824b06b60d8436d833b067204a4097850314ae23b42a1851312ba2c2e21184e689e718bc285896712c222fc4aa895912be2fcc370850d0a22257447686390c7e258c49185f10d160c546e683a907660ec427988a91ac21c0c3828c570d6e21dc4f4861b04960d6c36d833b0672295c2118b0a98af129462b44f38d1617c4370883b10ce186c30c86b719ba092c27984a509420d6c524832f0e0a33e439e4dcd8d162c0c45688a9100a219c6e5c3eb0ba21ada6e4c5911211371e32c8ca9847232a26e2c6cd0689046e08d89230c7e0db43774dc38c761bba6dfc8610d6d36be33586b296f3079c0f088ed16f224226d0c70f0af61cca657c52716e93126624893a823718dc08d4bff93ba135a08dcdaf17fe046c335893b07422424650c2390559046e5ff86591b42046c4ae890901ee32d25ffc58112a60c540cf89611b7e1bb4377850b06de23b40f38c5b0a4e257c4ae84b301f632bc6508c490aa2135c4168829104e2014433884b18de1acc2ea83a90d0616645ff4dbf9b5e16044a98315033e258431c89630be2370435986830d16259c4f1874f075231bc6df87fc9b8321e46dfca6b1ae136be4768b5386de2d4a637c1e707d516063b18581147f149c6c4486190c218622c0cce71b7625746d78add11da36e44af8ce70ec6067c4b0863912c61b8c6df841b083208e407d85811aa6154463787370e6624ec32c86f916ba0c2c2d08a2c8b032b7447680fb1b72257c3718daf19ce18bc3b1819f12c222fc4aa8959104620a451189e5068e160467086c71302196433588150e6224ec2cd8b5d0e7a31bc4ad86830d16259c5ae8a3f0e9a19ec33e8543188d36fe6dc895f033e258456e88ed0a22339c3178cce9b5f2b74476839f121203d41ce847912752b762998adc9a9f1b146b0411b92b61cdc398857f0b2636ba08ac1150012046a537c3731b7a353c5f281ef14de0fea6dec1fd0652100a6dcc763191536d628e895e9b67149c4ae4ce78ec632fa664c95d198f14ac4764aa18966135c54fc4f713ba20c253ec3730ddd067e296819e8dd714b45ba419f8ec236240cf43a38a4a1bb20cfc52d033e2a7a104c60914fa13520cfc76119ce067c4ae820907460e8448480ff0c7e32d449145818c5e33221d1c19f12ba24ec11f8b231b6d08261d186eb0c5e08244a9876112b63124399893b0e1e1c34623847d0bda0c3c0e983ed1002219c6638d668747067c4ae820912b6161c2c585791212311c33d83a3127511e611f834a874718fc491823506de23b407b834a833f18fc6db87610b06082437583a3033e1cca1d1c95b0da61c3c38684e70902311a0cfc9230472067c1d08909055b03d41a5419f8472160c375862f12a61d8449d83a3060e067c2f6843f164a0a0e075834a833f082432c895303a6067c59284170c26291442f42098ec2256c6d98aa112ba14942c1872f0da61c3c3868c3709ce1bb43788c47084a120c23c858102a2067c1048113074602740678013055a0b2c141824695432a846dc8db4999f03ec6674db99b7236ee31f89229b7332dc6dbc36f11d936d63b08ce6904b076c26b8825027d36ce4ad87310e6e1c3c3868587188d36c63b086ee9b5f1c346234da18e621cdc3868da09b5b13e43d5813e9b43256c2bd8da09b57077409f4da98eae1d3a6d3c5830ec21cca6d2ccd71ac1368e3ab86f093cf279c1f64da18b1a311a294c52909d51c963928a2f0d69367e36788989b3b07641f34d9b83ce144c07d83e713be2e6208cc15f02ba07dc08c4d9990ce20026cbc5171419))) (q (q (ReplayFast.packedGroup 6 0x3044647851116c623b2647c11b12ca1bec5118ac91ac20b941d486e1105e18e430a88bf12aa256427c84f70c4a04740dc842d0bde1b641ae880f140a0db41b4836f0efe0ccc19a892312a623b418981e5187e1df2608c6390d9a1bcc1b689fb12452ee64b0811b12ca259c37d8a23105e18e4285851d0a4e1ba44af8bf312ba12cc56486e109f218941d4811d1bad2e4e2d085a31635173e29685f1062a18bc2e78abd90b235c22e7c7ff113221ec35986b90d061a2c24f89670eba1ca439085510df217b43a781d3157914ee18a85f11ae2215442c882f0d721b8c45f895512b21ffc44c87290e42171c29d85cd0b9e1b1427c8a4b03720fa25c5c5610e5128ee1b7811b12ca1b8c33385f10c7e248c299862f117e25644a98d7110aa2164511887b1476259c3af86f094771a2c37d8c2a84db046c4b2862f0e4e257c371863f0a66248c6c485f10cce1d9c3af896717e61a2c37d873d114a22a4535883b04d9285e608835c8e4f14841b4811b12ca256c6c48b8b0ebe258450a8967087a18fc0af892303f235b42b389088b030ce4132836289e7281441188930692136c3038726833f2dfc1fd411b89e628ec31b84f30b02254c0cf896117260c541b788ed03ce36d42c08953033e2584279811b0eae259c647836f11da079c1d883b3142e2e4c18a84f1117e25544ac87d310b221945dc89630d160fb43fd88011446219c66386b6999303ec4ae4cc78dbe1a2c25284a11afe1b0c2fb8c6d0e79323e2c089530236285c5c9831509e213cc3ab8967033e258445f895906de23b463787fb0ffa1ffc4008a2314d61f4c4338bb912c61a2c36f8c770e861adc36185a51b092ee62c0895302360c5427986e90dce10bc6648c8e972728ec2794b79977222b2519c6a918ae1c0c39f4a1789e616044a98b93118228cc21886150852046c3ab896712be1b840cf8bf309e616044a98961117e25544ac8cc7142e257425984f7106e20c44178a130fae277442388a7177e344c1d983b106da0dbc664892311da09ec07d805b19be378250bc95f033e046c3ab8bf31466331c214896709e616044a98961117e25544ac8b7907660ec41b788ed03ce285c6dac7ff07d93326279836d0472248a50bc1e70dc2284c27b8bc90d8a332439e868718ae285a522ca4510a5332652288ac96f3046c3ab89670dc216044a9819f12c222fc4aa8959177e284c27b84b10d8a1d04456880507d607846e48b78998f13cc0cf89610a2236da519c11b0eae257c0cf8bf309e61ba4373858112a60dbc5194bbf8ffe212c43d88a707d61d0c56481d903d21a3c3438705149231f462b84770ba528ce5198b93862a28ee1b689229467258447681e707da23b428887ff10061f4c42785d9093e112c02a836d1762248a50bc3ed1476176250ac5090a0e2efc36d81d11825220651985d48e8b0d6c1af83a9023a285c3a146a78f261e3403c44f382361d5c4b3858112a6067c4b084f311021d145c98cc7142a0ecc2d281d90d4e17643578de50ff60faa353c84710a6288c40287430d4e0faa663c11b1102067c3ab8dbb033e2584250888109e616044a98cc91a2617644ae81e7198d33264408db31092277444084f30a3a257c2598d110a6603ec4764b938236220437284f3033e16044a9875712ce25842ce8b931992211c6ef8db4999317642e981e70aa633226efc4b90dc21674382882f144613e46b08ac9023a1a2c1d489630c4a375e36c835c972716746f288470a66149c476895d03ce346a50ac745110213cc0cf858112a6046c3ab896712c214cc28e852711da257c5f9895d03ce1b842598a150d162e4c38185f71ac222b445288ab100a20e441a884f065e2bc42ec811d0d5e2af41ae4b9383ce22fc4aa8959100e2e4c2ec8853100a361c3ca8ce386320fb25c9c8bf12aa25646f28c570ff6361a50ac52712ba14744af84b30a6623b40f388bf12aa256450a8815101a10b46ef8837105e20144238d8718ae176250ac6e10e061a1c6b08a15115a22ac2168805109e20346c385d9094a1de23cec3eb1b321ad23a2c11b11021b94279819f0b02254c3ab896712c2375c3a281e70a6623b23a2c8bf12aa25643a284a5094214cc28e852711da257c4ae84b31bca1fec4238d870baa154c5c9879d1426229c6f083b319c60faa6f0c6e11bc2292421687030d0e28523cec51d12be1b84293895d0a6623b445f89591bbe2bc421681210f392e4e25986e1117e25544ac868b1bce22ac45488a7106a20ec578811d0242292438185f70d9e186c1978b929bcf1a2c5818d6107661c0c5244de58a3a257c370852712ba14cc47684a1094a22fc4aa8959105e288c6ef8af102423784216868b160635841d88ddb8e06376a6f0c80f101a1dfc655868f0e851d162ec884710a620bc3eb87450d061a2c4b18de10496097c49183151bc708e413a4de18c5610a46efc51d0a4e257c4ae86e1174712cc27b47458bb2214c42688670f0e211c4f486b705fa0c54491874500aa14cc29388ed174625723a2c28f0496097c3a289629baf046c440819f0eae36ee28e8bf29b0f0ec418283ea9103067c2c0895302361d5c4b38961117e25544ac86f30c5e361c31c863f12c6248c2f8868b0dbe0c5444085a10b3a36ec2528dbf0d6e10ac6e0880d19ef196c67b4dbb862a1b7c34585f107620ecc6558d7f101a) (ReplayFast.packedGroup 6 0x25942b2866d09422e6444e884f0ba6176c5f981e716c52e6608d872912c92d8e3af895295671c9c13688ed086a046c4b285550dfe166c559895303ce28da559c11b12ca155439384b90b361bfc2e184f1086a1d7c1b489670dc22acc5b18d61114a27745cc895d1b662ee65f3892296c7259c08d89650d161a844b1871f0c72224c5dc86f29567259c2e184350ba62944423868b12c62ee45b141358a7604d4491825f12c60db4559895d1b6718fc5474d718cba35c26cdc305180a29246b8c6fd0e4109c61f3827107d9347618c830502422c6a5fec11b12ca175452bc52714ad2e4e393853b04be258c37185c309e2046c4b2875f12ce2fcc37d868b0e7a22944f886671b6d2ace39386e30b8613c413688ed086a046c4b284b30ac22e64411882d104e288c402884b156613d44a9875f12ce2fcc37d868b0e7913d6393826d11da10d445f895903ce0f9c1f685d504e30c145c941358e4e09b44768435026a259c3af8953062a079c1f687ff10021ebc4338d21028a04fc02c8121023e13d4352827106951a9608d89650cce1aca27ac31507da200c42787fd14d6277408d8965117e25544ac8d1d041e1a9427a8b9912ba149c52b8a3d0d42176a52bc5510ace24246b884ef09d2108c2618a568d4b176435086a5045504d63938435023625944aa89590dc216845fe8953026a1a2c3438815101a366c4ae8561085a2a826cdcbfd12a61c9c2d086e117cd04d639385a10dc2046c4b286fb04da23b421a873d114a22ac4ee8835109e04d44ae8be786d22f9c5474c8f8d1e1a1c5244c1189662ea62b08ba897fb046c39c85c307be1da255ec95b117e25544ac8423083e295c623820f0c82276a29dc26d11da14ec1b489530dce1ba455e453b8e4e304429d89530dc21d7c4b34a37946e1c8a29dc7270a762a3c4ae84b304da170c27888ed086a046c4b28c1112a61d7c4b38bf30df603ec5cc88231446323c5fe873c9823046c4b287270a762a3c4ae826d1b3623b229dcdb31246170c39384f10a76254c3af896717e61b845f3c11b12ca1bec31786391822258a29dc62f1b66248c393811b12ca18e44b186670be214ea0a1c8050f0e0f9c5f381429b670db431f86f30b861c9c278826d11da10d408d89651b92254c3af896717e636ec45288ab13ba20d442781351b6537261b6863f0de61c9c13688ed023625946d98d9b8966366c1d48d6906b5370602a828e9b771b8408d89650df62f1c6b083a90d061a2c1ad89630db218ec3134db782362be44b24db58986361629384e89ae304240888a569adf18ec3154d678e8e0be41ee47278e4e359c4ae472792be1c9c4a9875f12ce0da428b86f30c5e046c4b286fb12a60da445f8959198e18e449189630cce17c434586df1ae2215442c8a2310f630aa6b3c95f0e4e254c1b4811b12ca147466386f31ade248a5ffcbff1091331e28e8a86946b0d14616834a8e4f1c9c13688ed146a258428e8abd8236259433386f306da248c18a823915d62c9a51ac11b12ca199c393875d0a36259c3798af906da226449188590c6e08e461089fa8e4f046c4b2826d11da18bc39389670eba25840f3863912c618fc491831507da1ff453585c58cce1712393c6e702360f7c39c85cf0ed109b61b7826d0ece14c451d895284db14cc1b786f304da1c9c4a9812902361da455e8749087a057c0e9863f02362594333896112ba1584491831514791d260948b670a121b6c3a4835c8e4f04a4393426d86de1bcc1368d66945f1c7c51a85d284db257c1b786f30c5e258408d896504da1b0c37d89670ebe254c31f89230cce14ee6e0853a8f031e0427b426d86de1bcc4b0862f02362594136863f1246199c3908a2f0a7530c6282835f05ea07441ee4b7d8c621b7c3458b7c92af18c46184435886a25844ab8d850a1628ee37985cf82362594676863f12c6248c238c6670b9d10d608d896512ae0f7c21a88ed1b0a142c4aa89590b861da4379862f1476257455e895f0c7e18e449189630cce17c429d887914d627c4304860b0e421ca4238802f0dfa1bfc58c4abd825212fc28285d10e920d7419d833914ad28ee317811b12ca158431f86391246258c33385f10e522af444c4957886a23b46c2850b0de609b64a9863912c609b451d8ddc886b046c4b286671b0a142c21a86f291830fb435c81e3094d10d608d8965086a1ca444c88590c5e18fc31c892312c617162f88d70886b171421a89528b8b36143af876712c21714663443587be3614285811b12ca22fc4aa8959086a1d744b386fb15f204ec5438922886b15446c2850b023625944ad88c112c21da428885130ace257c4ae8909097e13a427386f3007e042421a841f1af6295c6e789570dba08843a4835a9b0b142c08d896506da0da41b7892312a623b46c289670eba258418a81e70a22144c4af895d097e199c5938a3d0d8e15441a280eb09d136161b4895306de23b41b68d85124504ee449889f144620146a08d471b6e08dc114813b068a1b044c087791956340c1f3413b81da04ec3b88db49b6f0d2c1a180f9027626046daccab07cd361645f895512b208e46c2889f100a0d2c1a180f9027626041f38d411955361608d89651adb1bec3da4cc78a16046c4b289670df61bcc31786390c7e258c49186df182317c4333868b1ae2289439e4b638c7225844b3895f17e6)) (q (ReplayFast.packedGroup 6 0x270a71bc04d00a20a3a71ac7570ddd38ce3338bfe9c6316943a04bff8be218c43054a2f97fe1752351c6fb0b4238c46b086a90d4628ba718c8a5115627c4427871f0d5a174a716c6670df638b2717c6df12ad38ae3798e2b0ddd38b638f8e278dbe389a715c52d0ed138a624e849b0e99389e3458d4f912627a471248698b421a2c712886910ca20d44538d4f09f138962f886310c3538867108e23136214444d74e238a26143c4dc4e2191f223f428688fa806b114c24b8499006a111270fc63f00e20a4270ec1e907c20dec10982d50ee530760e3813095cf1b7c44d88671126288c318868b15b2172439e4aa182b600c40af4035806a109a208c3390821244e31489130c55092614480cb0519039612f863b1b861bcc2858c7b01ca092460e835b06c21b6419783390c521044214843b0a6636cc676828d051e2b9c0988227048a026c19587630ebe387448b88e71232245448f891d0dc2168407d8561154138761a48c4581fe03d447c4c1d8c761bcc1248dc304be0be460e862900a610ec299828d051e31145234c1d9b86097c489424984be18ec3138be10db214cc52340e58c761bcc12f8beb0012003c009833b06be0d6c0e680e51ade10ec146828f04920bac60e40e584be03946e14b0d8df6159c51b48198df62062072c33b06b60be43a3835f01ca244c586869c988b0ce419b83ef0822359c122809b0655244e36c85fb06b61d1c34e450184be18ec6b786270a021b641af47a1922631120dfc1bf0f4134ae217862a8a9f12c43628d2b0a9d386e388871b1a590bc617882f50449386626480df0a9d385e11c833501da0d1a70ac4d91c271b243044e118c0e34bc25a84d8897b205425e87031409383e345861a9c1b0dc4194832117ca02ac705c12706c129760928a5c9c1304a428c8a30970715745c1443586960d0c07880fd0d8e0ccc57187710e4215742b78434983f08fc33a83430d8e1c82404c4e709d2105c0758c1f0c1d10763b588090839381e1b5812702bd38160b081c102b9380e14184e89c030b642ed85d5017e06f43bc4dff8b62140a16dc2db05ae186a6fec22f048226043b78dfb81e20d126fcc3431bef1b2c3074df5845e1dc26f9c2390c2537c60fe81ef015502de05b80b90d711c9e1e483fd07f61c9c5834def817202d42ec46fd8a2e1bca332c6fd0cca1c826f6c1e707d937ae3fe8de993e235b26f3c75d0dd937963338a3c9bc70dcc6d94ab586520c841b9875f156a0ff458b86509bc30dcc6634bfd8c622ff26efc7670402100a6eec5610a26173a6ebc85b15f1373e31f86ec9b932f1c6ddc8a1105536de3ca876f045e0d0a602c3190cda301268fc63f0de9335e1b987670de9332620b8d7897fb31dc3458cd697e71b044fd4be7821a13ba5dcc24b044e0a225ccc63b0de52e4e2aa8b838dfe1c8a5b1c66d0e512af6391872108ee155440a4ab3862a09d252bc31303d20fb251dc5310eba1bc24f6c75f13d9285e0e981568f031e042e9495d876622fa4aac34b068603e44c048bf8f2a1de43b78471930203b41a242738cce08e45d887d114d6046e610834280fb09cc4ae807d142e258429286ed12aa0db449188bf12a6046c4b28caf08e2258a50bc8bf12a625541b68923062a0dbc476811b12ca09cc4ae807d03ce0fb43fe8a6b0a4e32bc37689630c5e17124aac27312ba01f429386f0917f09cc4ae807d147d1c9e0e081c5142d067e0fe81ef17ca067a355cb830e511a96337872884e709cc285811b12ca14cc29688ed12c21a862b085ce8cc30db46e145cf81f6173c44c8827171d173e5718bb4886b198440a4273886a0dbc13988ec8a77199c305443580fa1bc2136c2390c262bac6b141358c6e378a03ec07d12c21d9c4a981350dce173a09ac07d12c214b409a895d04da23b4379827386da32dc4914271866a1dba09ac07d12c214943b38953147601f44b0811b12ca1d744b3876712a609b447688bf12aa25641b689231ada0c5444f88050fae0f946a08cab0c6e27ec698898080fb1c9c278826d11da170c03e89530ebe259c5f986e1026a2acc07d827112b904d65b1826d11da04d4664872700fa254c3af89670dc2170c2788bf304e32e4c5dc40c187620ecc524407d82362594138856112ba2d8c2aa81350ace09b447681e70a76092c39388bf12aa256435287fd0ffe200440189f10fa6219c6b88b050f1a1aac21a85a30b8e1a8452484f51246016c0608273004a08c403e46a1823625942b0895d0d42046c4b2856112ba2af44b1826514ad2af631a868d0d6d10d635586a51006213c3ff87d316c6046c4b282710aaa04d4075856112ba154413688ed03ce14ec125843517fa004c12b82651246258c293863509de13a468f80ed09822af2355c6a51006213c3fe89f102362594138856112ba155413688ed03ce2d8c29d8727086a22fc4aa8959062a0c644918d9b04ae168c5fe46a582362594138856112ba09b447681e707da0c54350c92309eb0db46d9427184da23b40f3811b12ca2d8c3938435117e25544ac84f50e461ca435d86c50dfe1a844238853105e20141f68319180a09c409084f88d43046c4b284f50e5209b447681e70e4e10d445f89590bb6175425286ab0d421ab4138880110ce1a9227ac26d11da079c44f889d100a213c1f6831909e92d8e2e1872709e209b447684350236) (ReplayFast.packedGroup 6 0x1b5c13f82f1044e12b46cc83a90b823b646b98933126224dc49c89351daa28965128e329ae7149c008800b159e0cf47668ed31d921b4c1508395070a0e2c0e48ed10dae09fc17882271dbe0b342568d990b823b6402a8659077a35cc7674ed98b0a17926ccc0cd111935ce76183a91ae635de4e189cb138e2c0c5128ca89ae735cc18a827b0fa61ffc62f4d7392ea25ec4bb8ed91da912b61ca85271d920cf415086d3070a3b4427080111da60e2c0e48edf059a19641788219044e1b5c13f800b159e0ea47668edd093e11f400b86491dc21124316862f111a12b44a083bd1d9e35dc6cc897512f635cc4bb4d99862a1ae46cc83e49ae716843458d729aef24cc4988937127224d42d08d769dcb201462f4ee392722ff449a4ee18872189c2184edf8a4e29dc17580ab0196034c2708edd889a111c31c843085e30e542938ec90dae0cf415086d3070a3b441c581c91da6004416382f1044a29dc05580cb01a60d3c54786390862111c270c4e509c206a213fc2a1067a36cc1218bcf04fe089276dcc5f0ffa29ac2e24ed9944a171276bc31512653b5637d8ac89da712fc28b8ec89da300440058acf010e020400b871911193b3e4de89bb1c8626fa766c01100162b3c1ca87110b221cd4765c67d0cf6005a764c01100162b3c19e8ebf002e3b1e2ff8ec58e321b72760cec11d8718dc31889349d8324cc49889350c2628945814ebf883e163c27342638432087c1318c3911a13af6211811109d53aee1d48c069d731d5c3858eb78e6212143994eb58eba2542759c97b0eba25d2571c9f115c60d12758c0fd13012b3e1ca81770e3626245674e1181f6364470883469d5f0c5c1818c6c9d5b1f241294929878624a2755c3bf07053aa63458c9c9d4f08f44c04ea586ea045a751c17703493a861988cee8fc719d411a87e285a302141684e9f8e820b9439e4e9d93ba2e42464c7191191305e14f82c68c9b1c6c303c177070d180e3268c16826f12cc6a98af109aa04dc303860304f53a6e1c487a78f4e048a74cc3151bd93a5e3b385251b113a5611b82290ee13a4e1b3835c8f871f0c0f54d078d0e341a5e6c33d0bfa090c5e6428b81920a2a73dc177034d391e1b68936932305dc4c84a33891e28ca686c50d1c8d341e6868d069a8b10246a2482581ee2092139c63704e500ee212803a9b0710246c14afb80222bea280c63b0a0138062b086fb0e46224c5118d610a1a20bc25986e10b4213dc44e884f15920b9457881b9092a011c2ea85d3017a1de4406868b08592efe2d08bbe985734046154d9b8632366a525cd191495341e2498d069a8b124c6a2467f9a2a380201dc03b0cfd153e35f854e991f1b8473d419f8736067a62bc495191d30ce2478c56945b1b7c51645a78926169a5fdcbfb186531b62498c6c94c30d945304d838926360a743c6d71d0d071e1b281c69823143460845c58c6a171220ec4070839363e1ca8d8e95f70dac57d48d18722234261dc8b718752a6e19e8a9a94eb398c53a450186da14025c0c011170113b619f84ec984f0c946134035806a29c2748c36d173103961b680e49c3f0ddc70f4d058e0a3412445c09b111527b61ba89ec98a325146284c4792b6311a70dc7191c35225e241889690ff014c43f443180a610c2747c3e507da0eac0f48778857726b400682ba895b02042564ab3896a12dc3be8ab29a6f087c1344ab3901e11442158d3694ff18d455948258ada20922f0c2a30715122e0388161089617840ae42c186ee18fc038816114fe034422542bf8cf61cc215dc9ad002e0054421407f8cce09b2019c07f0012010401982bf05760b041c380d50916065c0be4e8b877a38de19b835a9ae735cc3a14c27848a309a530c63d04be10bc530862906520c847454a6184be18f471b8a609b0716842ce8d829c6f1b6412f863d1c6d310e62189469c2308bc7084e8b8db23a2a746c66b1d0229b456c4b21877a1c445904a479cc6291a745cbe5182602aa744c33704b60f3c1ad4e8789ce13a401f80dd08292c861c98337164230741ae4e858e0e01f2741c35b0db6140a740c23f0cd62ffa5dec39d177935be12f8d6e9cff0fec1fe83211be12e060098b808a0314043794e7d872a05d40d34e7b8b422b2436284f6839b0d7c0e6835a9cf327ac30c4e7780fa39d638b83d30e9d39ce20183fb079637c2726c4591c9939c626586dc9cdf013c02883609cdb0cec0984e6b8d761c82430c8610d6139a63a7874d03a216ea733c4eb09d2105c2a886091ccb216c3944e63809e01441af4e61983a2632124c28904920caa72fc25b07b20d6a72ec6671ac638ca72dc28900660a3a5c0c339170139661928063048a0a4259dc3391675395e296875d0de930760718c1c9c6f38dc1ad828f00de2f920e3c337077a0e441ae835b04b6095c7208323065202ac46881c7174a0aaa6d2c6310d16369272ac839114a3582349c6df07621a4c39f4e538cb21ad2728c47d095d28be0f08563145d2ff637d866717f9335e31f8cd69c9f18c47254cd78a5a335a726c4630b2d392e3338d6a9c9312042134e4789661d12434c94f0eae25423a2c6e30b4221a4345824b0e8939164b8830f128d390e3338dd71c6539061c88df107f121a634586e11c4a21a4432811d114e0d741d48b029c7f10bc2244e3d87f20bec6f84e3b92e21d8c4da4e399882)))) (q (q (q (ReplayFast.packedGroup 6 0xb3c1128e49090a11f406580cf0352052408b41bf92723b0449a414986de30bc09481491db9053638e827f05fa0ea400882f1029a0a0c0d4414d837e0ba40a642f18016004c08b82eb03a606a2175c2eb05e10cb67548bfe85d70fb43fe89f10f69051e1ca801105423b44100896b02aa0ea460c86f908b2250434c80d5158a054438e826d067a0b1c2438227043209fc1ad836305f602ac0a381a9178a274c15082c7044e0b3432c82eb12e223bc5c8897485d70a841638227059a196450f41478016004c0a3811682ab0e5476882a112d62b144a0820108b2054434c80d50e3a0e54196827f02aa196416682fd05d625dc5fe897a865b0e5411382c704720cb20aac71d04fe215c0aa40d5877a03520aaca2512ed035615083951da2004447982c704320804166847d090e09b400580131c7a0bec4688df101aa06a40aa8116865b0bf477142f192ee25ec333815285d7199c42b4201872a00440058acf05423b4400b8a9b0bfe1c6410082cd0cae0bac1318eda84030e5476882a10022002c5678017119205c45628a9b0752054419e832d07022494479892904020b1c49c8935044e0bc21c0c239065a0e54008800b159e2a6c1d4815105420e041318977128228921c0c01100162b3c1ca83bd15350cb6008800b159e005c1ca8ed1054223240b88ac5153605441968263126a0e0411383bf95d639721c0c3a905420b1c17e89411dc50cb60a8801100162b3c32c839515360ea411c8856844b0b1c11282e90659098e2fe826d0022002c567833d00260994767826285db1bec5078c5e84c70e5415085fd04ca3b44166896b1282054438e858084030cf41508ed1072a0044005826d11e60efc10082cd04c624a42fe80130ece377c4e88375022e06841c082ec877f0804008826d0016004c15083951da223cc56781510e3a0efc0d48117059a098c2fe859508fa0ffc546887d18b10ffe1ff8403184a0f022cac01100160a841ca8ed111e62b3c16682630bfa005c3248c58877f121c2ca4201872a004400582a111e62f34768826d059a3924131833d040207e46f881fd1ca201cc1df8383189630741b14b9181f61584289871f1132209c5c84a8d8016004c0d48ea507f1287e31b82a110ae0ea460c86f90e4227ec44c86cb10b235da2c0c243002618e431386290c9210bc34e82f91c5616041b781308b13226436588590c150b162a88a8c82a30e541508ed1058a0b1c10c815104870da474541518022002c56782431d960a841ca8ed1058a2f3c49b865912f20c540a889c71282054c4e5415182a2090c15083951da20b14163821d04320cf44a082ed95ea31620a9c6371d5232a20a8c01100162b3c1218ecb05420e5476882c5058e086413680130e2e386c243847d02a205c40a981a9022e0bb42c487478ed22d4a2d3c36f0de1162629885e485db0cf476685c082a70e54768826d0022002c56782431d960a8416282c70e2e386c2438151070205c40b1847d15961c645e7893712f208641138e49136a196419e80130326054c17689d303fe14b417d8073088e3b74217869885db24dc38b897913861da41b1890101f604740988b5f18ba1eb44e38a6b1951054e18a8637131e269c1078011178a07ec05589c305a60bec34186990d66185443b888310f234143eb8a6b19ea3ab413a41518016004c0d281a7022e07ec0a9815117650b16005839500222b3c1508ed104863b2c32c833d058a0bb449b8ac502e20e0c1c58a771c3612140d242ed85fa0e5431b82a1067a08e417682751d92092c42c822510f617f44e38941143e272a176c2390fa229ac654860b138e17bc1328224848709b41ca801105423b4419e8013059e0b34113821904860bf44798747136a237c4d3898f126e25e431b8ed3138e0bb44a089cb12d616241d48c1906b60d8c36986f906de240409880fb0a3a169c3e789e914462df467284291829169e13d8d3100b632c4655458980220a841ca8ed1059a0bf447989790b121fec1f24589872a3b4415082cf059a00440058acf048624dc19e894113961b7c345898f11be08744f48a231c4a31dc3a1824f0df21c0c2cc8385111a195c53b80ad01a6005c23385a718da26f44e1851b0b121792176c2ed1db7250434f4ed3872a3b4415082cf0022002c567826d059a087410c833d00263b3e31c86270c520bb421784cb0dba1c6438b869c8e8f0e543888735072a0a840088ed1059a23cc38882cf04860cf41c282eb065a034c065821d04da002c56780130b26109c00b86570e621d1c34f86dd0996312e28e8c4a9d9b0dbc5794ec984ea182c12585ef0449215e31b8c5f10ae1ff25e6c25917993b0617e8d998d16392a562c011179e0c945624d77859a0b1c32c82270c1528961788edb12f512b63888a4085e31bec5128c7684ff24dc49c8e43126909b619e82a10022002c56783951d9a3b4c2938ec90dae1b4c1c2838b07523b440e4827f05e2089c10c8edf059a19646b98ec3095a065c0c984ef082e366437683d3087e170476785e304da3b0449c426d84da35da6ccc011067a3b3415083950a4e3b2436983850dae3b4417882191da60e2c0e48edf059a35cc25683f107a61da41e789d29ae718e4657887d0c4d12b6150833d072a149c76486d3070a0f4c008800b159e0cf47668ed30a4e3b2436982a1072a0e141c581c91da2) (ReplayFast.packedGroup 6 0x25bc0df83ff00b214744ce4059804625bc1b4813300b20ea413580a9014e13c465f84e506720cec09884df06c11396135813309e202a4053835d06b604c400984df8c7209a21ffc0231b1225ba02cc02312de362428e802312de01640dfcb5511ed01664ce81bf1342144409980590b421b84011896f04d625f4465848d06d20ffc45288ab13ba29ac4f8883509be256c383833109ca26a44fc83431ae213f655e80ed1d291396011896f06d225f4465848d149a362431c8527134a26647088ca889bf0da44ce80a9014e090c558811d02622bc40098999195e09a21ffc99d1daa325c4d48b2100f906fe0118ce912dd0166011896f037e26b2011c97d1196123424d849d004626b43a98bd11c520ea44ad86f90e160cc44d48c5f0ff61ff43f589f106fa0dec58083450e421c8c6b88213046e035c336853d13b5008e0118059062a1a2c12c89450dbe0bb44d48453190a0f9403e87fd1c3629ac272425994a627fa02cc0230d1618d430a831504d6116c054845d08a60ea41d7807d066e0ffc4d48e1b04b234dc1ad836f11ee016435986590e620e5c1cc89450f42121e11882ac80b30ea41d7807d066e02a413580230c2a0ffc4d482591a6e0d6c1b788f70526114c70d83b307620c54465848d110621e43f287d714d6121c26f805909ca251411882b309c20ab435344e5872e371c39844e18ce2055226fc05b16a623da243c31517610ffe011868b0c6a0c5472541998df621dc43c8a2313e21cf429b872280470c544be88cb091a18dc0cc86fb00fe199c13989fb170a0ffc0118981017232aa0ccc9a50472116c22e845313520ffc1d483af07620ecc03e83371c3606643d082ad11ee0dbc4f786ef0de20d6c1ae85210c4204947384199866e18dc18a897d119612341cc8a4103320e1c39889991342058c32c84870f9e1f4c682887b18f9121e18a8135049618e45f543ff84720c544be88cb07ca1ffc3e9834306962ec409a8333066a294c00f876f0d1e3ab217dc31507ca200443387ff0fa61ff453587fb144625f4465848d04722ec466e834306961b2c5768333066a007c305859d0efa19a422842f190b218e466c42eb8c721bba168cc2d16450b06092835e80571c44385895b135a25f4465848d0662336c58089f9075e1c1c1be802b07ca0f9c06b8e1c8517091416842639d2a2af20dfc49b093a06fa12cc3370e22116c05480a7070a0e341cc817d01c6004c1348362844b126404f84970a4e1114538842300e5087622d845d0936114c24e87010df6311c5e889ac837f0f243a9419780e229c20aac30704620ad20a6c36d051101be19e814d044a1c441cc806f02aa114c22e896f06e61d8c39887330d020a84191838b032e100a0aac011043a0554175897a82ab004410e896912da230c065893d12ee1c441cc819912ea0cf4345836d04ae055459d80ad075218c474082551d1a215417f8a23037d08761b9876304b101be112814d04c61ce4388839903320cf403787350b22164c10e82f10bfe0aa432b80c30709087619e89a5134226641b68d0d198e2672037c7110732066403789a50e220e640cc89a1067a0db4045899d1a1a36cc4cc41998ec2162c39940c385f21a7a037c33d0e22087417885ff0dba118c009806f0996022e1b68cc680df087417882a9073223240b8833d0e2217fc36e84630196002c0098591097e2904037808b018606540cc836d04ae291c295816080df12fc218828b1ca201bc068863f0a4e1384224428b897e10c41ef800b05f6139427084df0c7e112c160806f041908761cc8711067a115c75b85930ec21cd4244848108fa0bec36e8221043a088c1c2838b02e20a2c27386e90dca2a3a145c3df0022002c009863f1066045c0d4820d14ee0a2a17dc01305f636cc66384ca87030c3c12a42fb87be0ddc37386e905f612fc218844485f70cf40058013022e06a4445820d01921132178c0cb07321c4400b857f0d021cd2131c2250e220ba4065826285d71c441748399067a004c3ab8eb9095a1cc4399857f002e17fc32486dd0e9a132c27e8dce85d3127424d89ad0eae1d32131c22507321c440a6826313921d5c75c87310d020aa44a042cf8eae18fc377426384ae0cf41b6835b07520f4c4a8830f1d02217c40283e484ab19ac12a422584c608944bc4263829a271c4d480cb129e0cf41ef836d04ae0d6c1e98979061e19ac4e5868b04ab3a043188c9c844b26a4065894f029a271c4c789a711be00441b982590ece1d7c4e189cb0c62089417e831105fe09541d482631ba2128474642638432229212ac391067a00447208255054a0e1417d87190d3109661c88dbd078239fa112c68b129e19ac3598879043329ac7404201998e26f20dfc4a11ba105361b685fd04b218ec314833d00262a3c0a687110de61b7429984ff148d05360a689b482ab073474480aa829b2f344a78b990a6624040a4c0fb08f1051e1f289f3152d04e631c8afe8197098c06540d5837204fa065c151072a0a844a08ed1040225ac22c869901aa051c17e81550752306437c8383158a3b0c136833d06f206fc065814d0aa21214167821906b60dbc17581b10e46227c44d87d710ce0d2c13d82751a3204e402280b505c22c6c72188fe81970a841ca800b1da225044b58ac50402051c13684590d3203540aa83a918321b4419e8013044e)) (q (ReplayFast.packedGroup 6 0x5e01180169197008c57048c980462f9244ac02314ed0f6e01183da911b008c557435980460d62445c02314e9215e0118a068f97008c55347a1804622321e0c023078102ae01180aa8f3f008c4e94745869a1bf65f989388a8f19ec15d453b834206a42a38180895708e429d41cb83961412032c065084212ac22644258222109427746f980462fd400a800d08ca345a368c023180e2a140068d168d3b184420b84ee8c4300c42774503815a32aa1a9c0fb06a512b61cc84ac869b1b7c281834d0dc214744dd45038dc20d34281836d0c762a3c310862b8d822ed2310c51d135d140e5f9834d0dc233f21a9c561174e353202cc0591a990d3636f834d17e624d41b686e1198e26ea069c0cd01a60a3a1a6c6df0dc22fcc31085ad0c722fcc748834d125e03ec36f86e10c421ce437686f306d21da44fc89230e220cdc21786d10dae17ec54c850306a60d440e5862b071a0bcc34e46d1885e0cdc09c8c910c52194c1a9834f071a072c5fb434d8dbe1b845f986210e720d3234cc39709bd0d3636886390d321bf41a686ec8da313d449a46998c72179437e462192623a444dd45eb8d822eb42f4c0eb068d179609785e4858b0b145d643f587ea0fc41ae45e5885e28c41a98628898b13144c845b38d7a16ca2eec6370c1516ce3358637194916b631c8d5b0c72146c379834d8a3635542d68639069916b6011851b085e16b431c862b112a18a4327804f0bfa10540068421095211121a6c023085e324c6aa805104ca0d3413383531a2e2fdc2d985dd0156019422545958ec22dd22c4c6c118d516063608bc08aab118c2bd82f08a6f26ec5d689b289ff1b041a144e58baa11ac2ec44df8e221cd2178c9b5123a163c2be8d2c85d316442bd858d0f41065e1d783e6826f0cdc1af412f8bfa1b5c217851515322834097804f0a863a1a011c02305d21b7c178402380460db409b4023832e268426f80231b6226a226fc63f026d065e0cb82f0892f18ec1bb8a38832f04dc31f819713321236293849a832f137c174848d12de125c0cb88f7026e0db428684b303ce16841d483af12b60cdc1ae811d01f636b226fc2e9091a25bc24b819711ee12760f38b791605126e1b686f2832f04dc31f8533032d12661bb8cc6892f26740458136891b008c4d48b6f026d117630086dc88b718fc14444538ec21bc2174c023135226b438582e8886b1f2c65542fb863234fa0dfc6870f3d04ee0f48ce2824307e4563402385e204dc090896f06e6008c4d6863f1aa1008e31885f10cce048401188cb091a1bec57c86df0d16390c6cc88931abe08fc4f48a23017e0b6c6728c77037a1f9a09bc02312590486178812112b61c043338721113e201409d849b093a06fc4d0875d0ea604dc1d48b10837f04844ad87010cce1c8444987eb0662227c40281ad1136219c72e822f048218c44be88cb091a2bf40df88f71bda087618288be837f18c4090895b0e02199c39085f1113221643048417004624b424b8832827704844ad89ad075e04ea090c121043a0ea419b89ad037e269436f868b004624b43338af9112627a41b68d491c490bc60df89a4843b048409d41bf804624b412f863b17d504ee4d686670df6008c4968499093a2be44498a2318ee35bc4d24137892e126c2f585e90a1614c4292855108b623da090c49b093a2f42054c36703f20fe204fceb1069500d674a8981005703cc1a240238932126c0118d97086a266465b88f68047008c4be88cb091a126c24e899d015223dc0158137006a26b43ab875f17a226a44b7895b043a15542b28315164e27e432e80ed102a3a544aa4035933a02a447b81370a2200ac2a881bf004609ac04f8497027600d431b82390dce18e409089a505e23b74277811100e50bc62f885a1119a105c211860f1af621543a28a23044b1b146724035844a00d209dc0a9004609ac37486e5044a048609b85a10dc202a447b85110056008c135897d1196266407d85610aa6157c4d4876312de0c5464f8c81023a048419b835d075231bc3fd87ff14461ebc3a18d2118ad04de01589a10a5a008c4d0876113521d9c4b783150eba26b42a88497093617940e98deb07d900ae05488f7037e008c4be88cb091a125c24d802b026e26843b0875d0ece26a44d6896f043a1c7c18a8a3d0276173c0e989990a4a3b6209bc0a911ee114c4d685a10a2200ac24e8637047204dc4d4821d0d461c7c516889f113226943eb82f0826f02a447b8453135a168428880230ec625bc18a81e7148a1752015c0a911ee06fc01186670cd626a44a287610ec61d5c4d0896f135a144418a81e70dc216842ea884710a621243f5882f144620143eb89dd005604dc17d85911331116e2e7899888a7008c24d849d0eae1d7c5e889a912de256c18a8ded13e62a4a054c53301510bee32c866713520e8439a40a98936127405489ad17a233444ad40a986de06fc011826b0152114c4d487610ec61bcc4d0896f0c5e0bec1d483af00fa0e643888337070a0d6c31c8d3688a70dbc37982391c8618e44d244358932126c2908c0a837f114c22d845d0f4206fc4d4897d1196123431b82390cce10d41ffc589068506fe229845b08ba1e8401187610ec61d5c4d0896f135a078418a83ed0ffe1f4c31b8239026a0bec1a182ad04960ea41978b5111ed029e261841280b32b9438f40238046) (ReplayFast.packedGroup 6 0x1b421fac25f13310a3e12f8999051d0a2638b8d8c807b080c0f980aa80770a2401e803b0a6612ac01dc03b07ea322c5b544ab86ea1bc21fac639197d0fc66b1860a807b0a2401d875f06d212ac3c184fd0a421d9c3af812912de014c35d807d0de6331c21e815f02ba080c0f983f307e20fd41fb80eb01560d8420882ef006e00f41638b12895700ec144875f06d212ac63d8afe895712ac1444b1393a62bda255c4ab06d231ea35dc129156112ae3af876316220da435d86f31d2218bc58986e1127212ac3338d62962726fc49884ab0cce375a588c9cb0dc226f257fc533162129162db84c49227089c3048e1f082e0bf462988328d83005443946bd83ee02aa316c3970e610d36482834d124118a64a5867b155d16b63858da8895f16445f3448b8e2e0e5457f444b84ca18a2144c5ad0d7a022c144442181560f6c609428980760a245b584210eba2aa2210c03b05122dac554828900762dac29984208877398c1ed888c88430a2401d8b6b06da18fc2188a3900e22e742258a69007e108424586fd095d0a26316836d1b8600ec1b6863b04be1b041a189fd044e23ac1468289063a244c21d8e9094772d1c477474986de28ea35ec5ad0d7a2914589836f0252148436086f30de21d2421e8bdb02b92de62998da296d723ec37188fe8d7b18e435e46fd80da1bf25b2c1d91c392d4603680aa8dfb07dc0b046bd96ca2c4a2d6c5ad00761af424c86fc893718fc24d46fd80761af428e803b1d221e0a35ec4fd162218b62998e908b5b1bf436f86bd0c5a1b842d68bf312612c4e01d8bf311d12c4648186e111f518b63168b510de22c4c2908b1109f92d461b78b1380761e0c31689030dc2317447d462d8c5a1af436f86fc8d7b2fcc49a462d8c5a1af4588c53318f12bfe5e287a08d7b18b435e44fd89fa1b7c37089ba8f07240c36f88fe8d7b00ec48186e118f623ea316c03b06de240c37088fb0dbe23fc47788fd115e23c447a88e90dce1ba435e83150c5a23e457f878313ca300c31b8bb10c1e015420b8e3e95ff1b044008c5f02760d141a18cab01e63a52316c03b06de240c37088fb0dbe23fc37386e90bc9189e316887f0c4d1c9e3ad870b0e4d071e1b281c700a23a2a57dc6d904be18a472d841095cb16345574ae187a60cdc1b142e9899a0ba41784acf84b602aa062c1a3034e0704062820c958f0e641c34ac5897e145475f4ac18b1a2ad62bd82ba88230cec2084aaf802a003400b801884c735c41314aa788ca2a6e00a8017081d2a3600a8017150b003443644ab8d7a12aa53bc423081d10962c7842494eb0cdc5604a718f9a094a523c42309dd290638b83370db901662b08058945b146c6ff4507809e014c28347278e4e2a0250ac79f17f5067e0cf895a941f18fc49c462b93a60d0a175c9e31481032e4d8858b122900ee01d80cb0dde18fc17543538e6619ec2bf88a285d70bac01d80cb0de21b0428e8527148e31cc50a42eb8076032c175434d8afe0b1633d8cf282871d1475940cb8c561c74162803b01961d7c0a18db306a5050e1a686c1141e050c5da8a5482870b1401d862b141e37740a18cc7148d050e0f386bb1d2218ec12f850b0cce39ac593889f05fa37040a144fd89fa2722065c34d0d82283c065462b869a283c3158a6e941f00ec6d982c48e8b1d9c3af89c489fb1b8c4df42c580760d3427e82c50b021d742c4ccb71265160665b893889ff16245b589ca858b0d3452a8a8f0c721604162875d09fd16062c085898eae1d744e144fd8d7e1aec2c480fb0a262ea42c484cd0e8a1d5c3af84fd12f117ae60e83868b1300ec2f58a0f0c5e1b9431c82c50ebe16245f989248b13291438e86bd0d8228b427e42c5869a1aec49c89b71392199c2c486e30b8a03ac16289be941f1c7401d834d151e26dc6a884fd12e117ae1a68a6f151e18e42c08757141d16061a689391396272411c86e30b0226fc48f85910bd529be4db8757136900ee1b6803a94c30c3c6f64a4793661b8c4d7403b80761b045f98cfa944b105c76e49ad8b1a319201dc5270076373c29389ad00761af436086ed0c5e28945228a2d897e28b2522cbf3142928b63338bdb1ccd289601d8b74943f16ec3a84a15926a1b8c4984a078a4e373a4d6c03b135a1b041a2834301ea0db446389d3140e283e5f98936940f1c2c1d08a4093a708fc11c892093a315442eb403b86da26b43ae875f0eae00ec1a984fd09ff2fcc49944fd89fa13fa1a9c34d0d7e1aec759897906a625c227fc9371bba24ba27ec6bb0d8227446ee8315132e233c4bf8b271bda13fc32e87fd13e213f41a249d1976a26d201dc9ad0ebe1b0401d89fb124900ee4d6875d0dd21d5c35d86c117e624ac49388b7126624dc0f38667164e39ac17e8319061e0c14449889f12421fac40283e7068a0d0c1d480eb01f203d4463822f117e06b403e83370e2e008c60483951b1a0e1c4098177007600342c784ee935b0db43a240cb976a26da011c023019526a60118a60934b008c5ef49a180463b2a4cec0231ce50546011815084db008c1364999804638324cac0231cfd071e01181c69323008c537419f8046067a4bec023156925be0118a1492d7008c6f8495b804633324a2c023162524b60118cca801b008c006401580460052494c02318a923de011899491e7008c5bf48d180462e6a466c02315f5))) (q (q (ReplayFast.packedGroup 6 0x2c6a10bc36f127227244e282170bd211b42b089cb16ba08e427d828302c113ee0e981f709f625445fe89f51d0113ee47287a119a2259a236c46d01d6042c42189f912ce008c656895088db26fc28684b3144e23940b08e0503a607dc05582d308da20c441789dd108e135451285da88db057408e89bf096613ec2368853109221343eb89dd10ce135420b8edd093e0c5409a86170d6d11b60ae811d15e2166c2d1816103a612cc4c988e30bb611b426a882913ca37cc32d8c328bd30dbc0948be502be042c0fb8ccb111511b620b815d02c204740e984fb0bb610a424f844687d327a4511861b0d8633920acc53302b20f761b58a86844b089427c43818d160e0209bc04f00a202840518e6f026e0f7210bc125020a05720acc74702b224cc4ba836f0a660c54379863913821a2c62a823904aa25844a58711172d082e5dd861e833725e46b2893c82b31d1c1b785330de618e41058533042e05644b985a106de1bcc317892512ee08e42f8819b12a61c1c1988ce5114a29ac41c860f0962105c2f484ea833725dc2f8892504720cdc3888a1310aa2ffc740860f0cb224f420b839715ae314c39a869f07a215ec2c68c6511220e2c32b819b1af1085e299836f0de6082c4b8821712a61c1c19886390a6625dc34585f107d225cc2598e5487d317c4094896f08522df443188651072229c2588bd319c9085e105853306de1bcc31c833712e20dbc4bb81191a1a25ca105c46d13de1da41b7846d147218e4236820b0a66056449888b7124e0dbc51c862f126a1a2c2f883e900fa1c1c1d78331192e22b445288a90fde29ac41c883b06f63a0425d8e2505ba085c12887c90fb21dbc14d824119c10fa649a836f147214cc0ac85f11262168431783370e222efc50989050ff6211c42a887703c23a04490839715ae314c1d483d107d22d444e88ad90c12289624f8a2493a3196435689d109bd082e236853302b2082c1b786391471284e34589e9144638945a68b028417082c03e83af142631544dd420b86de28e43178ba7177e0cdc105450387ce1fec5118aed0685082e2d0836f062a29fc46d898b134608e448d81e117e60d2c4f388ad01d601540b08e0517ce0d0c105850315d929fe3458239179a0ea41ad824b14fe2eec7124bcd984a2c0a5dfc3371cc61c440868d3e974f1c441b789bb04720c54345825512922e5e1cb8c530752294c1a14a13974e325a0acc36f025212fc0ac85d1020e336c618446d8a6611b41b78bb28d27004c607446d86de14cc379846d0c720dbc49789350d2624c425985f11a1a0cbc19b807d0e0e33e46784693926a0dbc08c896f00fa10a46788693115111b6299836f18f211b2349c83b16f911b61b786f30c5e34a423688db1316268c4d989bb179a143425983150b4201f436883370e22246c731839915be314c1d483cf177e02ac3e98a1303ee2bc408e8137172e057a236c36f0de6350c67e83370c5e1a4c68688cf12fe265c48a868b062a338c44188ad0d661adc5818d61094a11b46484693866e398c3888917135e266c469898301fe158c656869318d625226a1cc5500f933f61b783371a8603ac0858105195a33f44a48d0d128d350e1b783371cc61c4469fc39915be314c1e786fd015534a61b7811917ca01f468dc0eb13f125be1b7812912dd33f619b87110046398c68b49ad8af626b267dc1b909f115362a684ca99eb20145f54ce3900a265c467897f17d52fce40288db1316268c5f5cbeb17cf2f9c19a8dfa97d7351c5f583e717e60fb24e7c4e5139e2922618c129097e332c618835c99b71c4419b8129097e04dc7318d170442288208cc3370252398c63a813706ba004c005826107a202ac5a8811897cb04a44b78be502ba01a42084be5825205740ad80c9111505660948158886f11cc20e4159946212fc28284e909d6150c21b85bd038a056210fc337043d1a4e0f083a907a20f3c1f380ab0ff61ff40568a230f7e06441a2834b004e1b1c57689810d2616943bc4bcd994e22b440281971a8e2f945e68b00999b167468d4ccb8db610445b347cb9c361f2a64fc563123d327674089509933096c14341ed80ce042c649815703da02aa649c06b03ee055a35ec1ed0d79324638187050181285e0758a16959f39bc567836098fb03fc5ab86c7182131d619b813719320d72316c7110c592286450819698e727e403e4c6b872e314a5c7c9dd171d2dfe1838b7e98ab2e9c6784c53866e0e141ad8c2d85de34da612cee51159302e204840b1306168427b421f843e302a60dc3cf06c20bbc1c24b51809a2d425f8c00f02ea2fc4055421f86c6087c1c24c158afe068a605c363070a0bbc1344bfd860e0fb25f6c56301fe2fb25fbc3a105d52fd63f58a0506fa0dfc2f983ab1a860a6a5f9c31319552fae0ea81df0ef12f9e74a809e97cb0ecc6ce4bdf8b422e8a5edc49118e92f66511882f0812323c4c14bcf808e012c5ec88d2813f027c1a14bcd983627e25b2cb6507c92f160ec85d497531a1c6434ba7915a20146944b9b820a042c43a4b7f87ca1fec5118aed13fd2c4e082810b10dd2bfe25986d081b31bec2b087231126288c1a1834b01b20ccc080876f0ee21e5465585a5178d28be580807c83970cec263812d039603a23c1c70d1ba5112e2fe844a8da303fc51746c1929e0e6c48e46bb801a005c36044fd88ca) (ReplayFast.packedGroup 6 0xdb44e9411783ce144c26b85db0962214c36e87870caa2d7c6c58cc280631c4419b8ac702ee0e146c689dd01f63a741a385510d9a1ccc39a8b410c06394420b8c511b1612241ad81a90dd21b9c08b8031089912be630807d07520ec41d984af09ab1c441618023066e3024563817709f912be630807d0e22363428980fb12861dfc19b838515be0a4c257823912420db41ae8cc7026112be4ee8cdf1d3a0d1c2a8855f190e1b1c365873518ae19643cd42e38192007c124c1e70a2603ec1f383450ff61ff43ff86c70d9a0ccc19a8a2313ba1ebc564874116822c8c2058b0916be169401787a2833b157c25085da829b18ec12f814c82a30db431d825f0491032600f80c9075e01f40a8839707321abc4754151875e01f419b8711075222bc47888f5070e058c0a88c07033a239c62281e113a2158c0c688fb0f7e1ff45f584d4833b1c4416181770d75054647583a9075e01f419b830f02a223a41b6835b04be27dc47f41518e220cdc1d4838702c60e1414988af11e223d40a8810119590546118830f02a204ec3fd87fd1a0a1f7c15a84e10686197c6914151995626044ff40c9895e007c06483a1072e239c0ac88ec8193007c064815111d9056662289f882a32c0460189f9115e23c447a810101e60564456815082b30cc43f741518e0e325c3b988fa8193007c45788f111ea03244738c4503c2158c68787fb0ffa288c3df89dd03220d2c1a280270d8e1b34199833515da1cfc26d877d0b3a1a1c23a84508193007c2578711055e0b0c1718b650e66137c0ac81510cb219ec07581d3033a064c35d83e70ff6288c1a5834501921b1c3b98e2085c722bc47888e91806317c18a87fb0ffe288c3e9834b068604d408080f30d8e0ccc52982e3000a31dc53844af803e23ac2a788e7095e0e643ed44af803e23ac25787db8fb623b23b9cc770e7e1dcc47f47db965623a4383830f139a32143fd88ff1446325c39f88fb0ee71a0c28044af803e23ac25786af91ce153e62289d1195a23ec26ac08b11d112be1bc88eb09aa142c11f89cd0ff6288c45788f111ea0d0c3638aed18ee167447f84af1d2223a226ac8eb139a1ff418788af11e223d426a8b8f068a0d2c199833514a608f43be8ba889ab23ac11f8101115e23c447a84d503b207a426cc30f0686260463f8a5289ab1c441bc88af11e20f9c28187fb0ffa200c2ce8a230fbe277442783430d8e1b3419989810e7e1f6c26a87350cb20c3c343868f053a0ad226ac8f111ea15442c9857f0bb6135435d84690c822052064c53503a60904117822711d622bc47888f50ee6157c26c82fd06320c1416382930a9e229445589dd14d6213c41481ab0b4a08342ec80c901a21abc31f8e150522105c374844c9053376c5248c570be61e6a2a7c30506320bf445788f111ea374447f863b105206ac10680c906da0a4226cc53503a622bc47888f507d61fec3fe8801105e288c4ee88670a9e136420b860515fa337435c86b3100e127c62b868b101606ac47f842d041a2f7c0648c4b11f51dce45e8d8707d60c6451988a5115627744278747150e1dca519c5350a9e135c413884b146522f63fd87fd144627742a784d68587164c0e1c67d0e690546388871d02a21cd433e867b0d7605dc0d28085058622f443941598e221cd433e867b0d7605dc0ac81a701020b0c10681c3070528ce5438a330bb521063b7878b00bd1a46091802b866a00aa1c4cb4d0aea21043bb87030e821cfc2d2869107112d9638e81510e22164c2bf85e90d7621cc33d82a317dd2d36382859d0e81102e205840712fe2d044784b09808e233c5b088ae95ff07540c747b986ee36ca237c4c11b950ac633d839705462cb416483250111063e3ca87791bfa027a0b7c5db0cfe02fc04f83890f261ee43c6816f031a063c07e846f056201ea53fc97107320e8403e8e4519091fbe40287ef14fd2b966638916950f16945e24a7f8e0e065c5b28b00944b04046c84a13892a124c3a14159873205624fbc68b04a927462d0850d15fd25be18e8c1690b7199c31b871f10b637ca426c24b18e109b613683950db61b4c26084c308260e1421282a30019185e1c2861707150fa634583e89053315c6ed873e8e8f03cc6344617839205f22f4c33f02ea178400a40358df61584391889f100a351c3bc803501b113ee668807c895f0c546278cad13fe09643fe81010666260434786870fbe11b63ed8815053a1382221ca6900821122189c57b15c90c064fb8bf882b305dc60a411982ea363436980e8803f056408c801f04d60dac5078a38803f04641b78a390c72056408c836f147218bc4e2897b1272133447189c90602247c0f083150be208e41f689e706961ff400f80f114d60d0c5ff860f066610da180c159139204641b78a39127214cc1808bb3088612ba180c119021a14cc0ac897b06de05845d98b0909f5085e14f8d36823314cc0ac811906de09ac50786f2823314cc08c836f18f1046608c8159127214cc4e2897b136e26ac4718301137e143410b8159127225ec4e4805500da239418a823917621f445358b011d0217144b3895115961e82180c36f12de10f437942178602247a08cc53306de31e40ac89b7127225ec1b789c51356238c2998217123e03fc180850d137e04645ad43018ac603fc0f08b8f0ffa21241f683e714520c4c18081bd13f2)) (q (ReplayFast.packedGroup 6 0x1eb44528bb50d8e0ccc576873f0b4a00c43478925046e09220cbc003032e25c2236c7111585065e00f8b2311dd00c6564873f18ee25cc341850112ed000e0188003003e23e44d889b5032e0ebc03e833707521bec4cb897f119e1da42368471125e0db41ad86610496199c24489b288e30c5411b8ded164e1ff432e89f1157a11c474a446d8df6265c4bf88cf08da0c644aa8caa88db37b459387fd0cba27c44aa8abc832f37ac41540d995c61eb201ac64d155d00c6001801f006a01f41d78c61006100d6001819707520ecc1d880d9006a1da44e1833708da0db4330835b1382199c12584898d16353c57c446d91ae261c4cf893305672c8c114823707122be444f880505650e2607d866d0cba0a9c3fe82b39a8222fa153cae3068a156469140d98006065c1d483b3076200d407d87691bba144c4c788df134e0cdc153893706da19841ae835b01b2271a153c1e7062a37b41a58c3f0ffe08a43d78249861222fa06cc11d04961a2c5b08e2510761ec201ac769003e23d447888af11fa24042b0833717f2227c402824911d204ec01a80d884930db4330835b11fe092c7164035846e00d20cbc003003e00c4124801f00621da44e18cb712661bec33089c10cce31dc08bcab715f100c647e89010df638042b088fb17f2224c44f8a23100a1cfc63b8c5f0d0623fc28088e88007000c4d8801f11f2079c01882a700fa1c1c1d781970ff6288c39f8683022e056448a411793620ebc47c81e7032e1fec5118cf10742045c4a342a7872e0e640a8c94701922452018c003003e00c448a815102b201f20a8c915136223e4388815107520cdc1c38ca1054d054648a80f5069608e449789151a1e1fec51180e502a20d12018c03105660ea41d784d500f90ace0c180031362007c47c81e7132e25fc467871d1056200c42782b31c4226bc2d08cd507110ace045801f000623e44d8882b1002219c3ff87d30ffa29ac3fd8a2303ce24bc18a8239069603e428182b30b4226ba1c4c803109e1fec51184e507121752159c99712fe18dc09a8cdd0496055463b873f13661a0c31c8d2a82ab1b0c382860f0c1619a458c40318006007c47c89471c8a00c41d483af07660ec403e83370e222b7c1c3838502ee0554153c489125d055614989b114c21ff43ef8183132e233c1188cad02aa138415980f90cb21a9c26f80ad0b26296415388a28063007c00188f9128e26c453087fb14463914018807d0e0e321439f8683022f26c453087fb1446325c4d789b30a022cac49740318e220de400f800311f226c419b8adf006224bc1b68e8914b202b408b82598a16126a08bc36d128e29843fd8a231c8a079c61f811716660d1412f81518d8e31dc4d94117928e29843fd8a2303ce265c4bf88cf01da045c1a08aed0b4a136208bca23128e39144cb897f119e0d0c113822d02a21dc43ba89b30d1631dc58186c30e0a12f433884a10f3900c64a389b114c21ff43ef8e45132e25fc467823104b21a1c34789ff16fe2554199859d08d9000e00f800311fa00c42578397074225841d78116895f252c630807d07322464064c23f055900c600f800311fa03241d483af00fa0cdc3888387070a058c14984af09aa246465180310a16126c6508932806303ec46b8987133e00c43fe87ad07da04fc76b811d16d100c607d87bf171e06245da8b230aa2156c2b580270d8e1b2c19983350e6a1dc432c8030895f05244a542e3976a3a9c59140c9803e000c47e811701920b266308960822f328c1f387fb14462ed459186c718ee27040728116819303242858b230936045e11c89328193060c388871d022e252c16182c90ffa218c3d688a501910b260c180fb11ae261c38e89dd171e2ed459186cd06660cd41138b411a220b2401785350ee220fc2b9411781f60c3c4e687fb0ffa288c4ee8bb50d9a2bb46838a528193246438882c3004603ec46c83370f4202b404080c903a6075c08b8aaf0bd20b2423082270036091449983471c2e1b1c199873f0d1e30d2164c7110046236455785e9165a021423042a38cf60a8c16441178afe3a8a064c3eb027e3b5c08e836d06be092c12f89571381000e00f80c918c201f41718003072e0e641d883b30752079c28980fb022e1ff43d68849027629845848b5f1a2a32ac48387a50a9d045e28980fb13ba2e3c5da8b230816158c1978333116624444838a61047a1ffc45f87af095d000e17183b3075203240f38c6100fa144c07d801f0006045c3fe87ad109237b409d8b0916be345418a8cab023a1e942a78905066e2da22a7c9d10d21045e388851301f627745c78bb51646102c66f85510ac6157c19786c70d961b3439a88b312220e145a08659052600bc4c08031822e2052001c2e307620ecc1d480c903ce318403e87110a2603ec00f80310ffa20c43d68849027629845848b5f028a333468a8cab023a1e9400184d50a9d00c606481490061000e204800317be048a27ec4a51bde13f42ed454f8a260cdc1ae8363070a0db46c589210c82016c49f8c3318c513f62a8873b1ca61cd2257c51316be0c2408e8b69120912261b6835d198e3072018c2e307520324630807d0062135445d40318192318403e82e30752007c28989dd081612bc05684a509aa00c208bc6870f3500c64ee87110a2603ec19b8adf070a083401881170aa21cd43018d8b06b6) (ReplayFast.packedGroup 6 0xe5c151455b80962f6a2aac33715bd06661ca81988a031c4456343138b060c4a269c4cd0aa9132619a8344813f1c4440283ed062a0c3c4938921013e0e5c253c163070d027e3e0809f068a0624013898087d7078c18c83ea828f0c3c0a344a38d16392c18a8210889f0ddc37b44358ec21bac47f440d842e245a17dc64b0c01000600084c9056714b424d40e983ae03a2133c80507ca0f9c18c830515fd0846318868b0cce1bec57c8e430abe357c4498319060a123c4f48a2312ae1cfc02482110869000615984c90002099c17d4301920a274c15642678ec23184591807d04ce274a17dc2b30992000447482ed8ec22d1a133c711072e18b4133867b0e6615e467942b3800213243b0852d16ea13ec7618761042e0acc1688907123618b418a865902a50b4611c829885670c1c153855b12350a9e118829981fe0d2a13dcc551235099e2c38b3c84530e8439b42178b1611b20fdc33706b6314c1c18719042e362a05ac1d71a69000600080b5036732dc49b40f38c6e200443387ff0fa61ff45358315046a18ec335868319b1000605a89370002240426480f318be1ffc3e98531062a08e45d8834b00aa03ac07f836f02c207ec48e40f38a620c5447089a7131e237c1d483af00fa0dbc19b835b06ba092c1338265024e049409a885710ea02ac3e980610ffe05845f5810b123902d605a80f3036624ac49388b70df6199c57c8893113e288c402873f07ce2ed4591868f03ae078c19981df848222fa0d9c3b30762199c57c889f100a2ed45918333066a090417d8c3a81e732dc05a40c1880e103430440b58df602d449583150c6e03ca05ac0010992170c05a88b711d203040ef8d6d0df6224c44f8a23100a1cfc5e383e507ce1a3c0d983190f85077e37d80ff0ada2d5c504830115c61b3419983351132077c0ea87fd104e0f941a584db060a00bc61d40c18a62249c45b873907be0ea41d7807d06de0cdc09b835d06b6049c092826704ca204c0558857003602b40308cab02c2042c482898116ad02d6333823900fe18dc2698be280ff18dc03f40018d42000449b88df131e269c4e3831506de3214480807d066e02d205cce1b0c0e34b205ac68b062a02d45298bb4816b03ec31a8315075202d465582d1176902d60f18d4100b61ffc3d787d3198a04f2000c6a10992170c37d80b5116e249c49589350d1602e407d800118ee22b4452880513e22b8c1f283e718c234ec2ac830503ae08a2000c68b0df60ebc1d883b300020c64655877f108a0304602822915f215a444985cf1446143c2d58ce48453301418c87950fb20c3c6cd8807112617dc323829906662ed2060c0fb04520d2a000c3b3076203ec34586fb0002113c2b4866d0b9e2b8c392850f114a128c2808ce480030ecc59180fb0182078c1f687fd0ffe27c43ba8ae30f5e35c40008c3f004215643bb850f0f4e04f2060c3b307622c8c34586fb19561dfc40f8229018219746b8889b10ce09e625386b4845303ec2ac87231132209c5da8adb041700bc4c040b986de23a205ac6fb0d420dbc05a88db1346262c47f80fb01720bb462f8b230d0e1ff411b89f11a760a9a05cc3b107660aca05ac6a106de1bec18a863501e602e405a40f39a0228ac68c40b9862a18d43458d6b0cda1bec33883b3076203cc26485c30172102420685db1b7e21ac4028d410ed903ce02580450092082c13c40b98df619c41d983b1062a18d434582291ad502d618a86350d1635ac336865d0df619c445788f111ea02d43fe880113e2219c39186b70ab2030440a80bd017203cc4f341998bd21c6400a40b5862a35ac336865d0d2213242e183ed0d5e02f405a86b7110621e40cc87d7102a09ec079c2371d2a03cc3ba46a18d421dcc13fc9350d1624dc37d892b124e22dc39c8ec30cce09fc6b58af9048208bc18c83051126288c4ae8c768eeb27c46b882a68ee732dc35043898c6a156a114cb23046e08a41c446e793e62822357c3151a8e317c1f683b30f851a8639c86a1116e24ac49b893504fe1bec333855f045e2be418c8305112627a4511895718ee10d621a82508d431ce41ef813709921a8448089c70a5f08e418a868b160201f419b8dcd0a5e0f3c1ad824b1c4a2eec09a46a19d8608e403f89fb0cce2e84269c4d306951a4637d8cf5113e2822338c3151905197e70984da8c770c3c6d746118a623a42297c52f10ae056c0b0812716a1176e204840d0c3115ce2968e908ad71564391455f8d16393a2adc2350cd60cb22a7c5f10c663292264c739099a0f7c00140e983c61e52062c175018a39f407480870da613242f44047808e3a6a29ac51d1765131e263812d0a0914065d585aa89c30c642528b6d07d513664ee8b94898b1ccc3888c48897b10342038610806315fc26240038006007c477897512e200c428986a112f112be31f8c5a832f0b8430d4031832e00c400f800312e223bc07d84af13f2254a257c97511de25c428980fb095e242c0ee856304722e3c49288490baa16840458972895f0ea41cc823f09aa24f2124c67d18c906fe236890a8063007c0018975032e23bc4b88239197a249412485631216154438883990e6a1964120823f127a0b0c33d8c6502ee12bc2a9855f118625a44b6803111522ed419786cb13020e2c40a8293037d12be07d84898d8e0d12124c51301f6230c4b4896d171e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xea418689050aa22484079802307c503ce36984c3043e155409840cd819a24dc0a380e9862a237c4c789a70a5a029c11c863716020ab403e891d04da253c3358381138e18e40798d411a8e0f941f683b301d21e4c30e881b10be220c2f2861308d21ae2066c6fb014e051c296803b033224ac45b89271262199c57c84731126227c4828a23100a03345e3873f07ce0fac2d4868f016a255411781de819b22e449388b71256029c18684e3124101ce2248445019a01cc2ef862084f7029c0cc827e828f04dc162412f8a2a147424d81470a2a0f7c13d851d0efa1ec4053812f00fa0ebc383882b0ff6288c678803b0e821664506842f19a224d2097c4bf014e1ce419b8a21025e1e9a28ac51504f6126c293879e8a2b1e942938147014e1ec43e1851512621e0c03e839707320c0228ac0a70f7613ec0f383970732274c3dc8511055a145435747c38f62051c05386390f7624c449a8783070201f41cb89208f77029c3d384fa8f73252424389168f63051c13d80a7126608e458082ad00fa0e6448c47a584f61e7e39c83df0c21191637b892e8a2b16846568bfd01d61fec401884f0686175436386cd0aa22afc312448d8c721452162c739136a2c4400041478e7209ec1ef81470c7e00ec246800284f714b432287611b9e1e9429686450ec22dd405387a700fa1e7c1d082c504720ab413d479f8f3e1e6c4a647a7872e0e644e982ad0d5e0e0448d47a58a5a19143b08b750076000405383df136629fc1c08915128e334c1cb807c8c8b0acc0a3c0a7028e269c4c788df126e08e431b831516020ab403e891d072a253c3358389138e18e40798c5f1a82351c1d987950efe207c30e885f110637cc35c84690bc9187611c87d71c2e0d0c11983a586661dba0a3c0a700760f7c37d814700fa0e941d78331055e066449588b70c3a1ed468583e507d6224c18287950fd6288c1a187d915de1cfc1178644828f066449588b7124e11cc482839512420c340a344738df61ed444f880503b611cc1f68d87076615ce18c818e826f029c37d803b000225fc4cb88cf0f6a227c09b88050ae6317a3cfcc551a7232123c1c3af0f051e7611f85028f3708fc580477d80761df23c1cdbb194d1df639c8002858b14944fc8b0101d60b144e9450189aa0cdc38885910732140439a8385183a180c6c5836288e711cc156430d87620ecc54b823f113e0c3440283ed12aa02d20fdc33703f60d7230eccd3066200ec37d87fb19fe18723b6c71b0db9187619883af00761bec3fd87fd0fd6288c4f8837d178e27e457c8a93036e14fc076861c8c2300ec0014573900a3504655843592aa3a540768a3483f730740fd43e387c613a2136c58511c209b4011839507a20f3c21a879f0156130c04088750a5f04440d444e387520ebc136807c861b0c344aa8778894724cc4e0836d16e111ce117824103b603d41f387fd13e20d1457c8d7117060cd4339421180760842136c26d004610d62c28a4307c7139c5858109081d08462d08dc8826f24bc10889b300761ce41ef857300050106020840e814f029c1f187b9014e0f8c21a813708e50b162c1876108de2c9461b8aa3058a2762239c03b0e720f7c00f89ef06de1d8467689c6826f029c1f1843500761ce41ef801f13de0dbc09b87610a5e24da21ac435014e00ec39c83df0566007a21ac0a7086a066449a803b0e720f7c00f836f19d910d630a803b1d86128a1f1c0a7007600041b7873907be007c22989b5086a18441f14435807600041ef836f0e72007c22989b5136610d41358210886b00ec000836f0e720f7c00f8453136a0f8e497819984721e6a0c2c5310076007a053c77d014e126c47440a78efa1e74480818511fa09ac01d800111f2300c0cc8315160223b419b80a70b1a15ec2c886bb11ce1e0c0f084bf09c60fb447d876d0b4223ac28183971d75029e1358c0303322c044768711066e18dc01d800111f223d447888af0e7218e41f188e707321cd457a8b5917c21dcc27784e90846029a1f1ccf50696217c07584ef0686105c6fb419984d6300c01d800111f223d447888af11fe17c431981990b22239c67a885f10d632a430784731c5e0d2c12680f101fa10720ccc26b18060c541c08b01065a23ac47686590d31061601d800111f21d842c1843504d6300c0cc88f511e222bc70186d30e5e19646548cd110be23b440287e5095a0e5c1a588e711d62f9c1838077057232ac0c283e28f3b09ac601879b8c6e27ec33386cb173e2be23bec03b0002149c47c477382120444439476d8ffa29ac31b82350cd61db466486128edb200443387ff0fa618dc18a82350c76213413a41998e661cdc3698c4d0902139a062c0c50b1e15f40cc42118dbe084230ec4770f75012e02580490c391c964de812912011bde01d80008a9b1954111860081cf039c2a646bf801a005c68b44538a62114a158cb2d006e0ac232fc4190cd2197a357c399072e241a348c4b30d2100ce22b803287130c2c1c444e183d21382350c50d17d905be16c816e8d231afc55946719a2a273a2f2cded118100ce04d803289e700ec27945158a2a1792196c63106590a3e1b2828e8c0f012c6a243e98dbe0fa2158c459056117a61ca8bf08b5718c474644d5873213520f6c00703d9046619f8118890b0cdc60d443b86d610ea1a6c48506990b0e1d082c28547) (ReplayFast.packedGroup 6 0xebc4a58c090f420e5404d864d155e16ec1d88754806b0cdc099836d006a2cec53a8755183a073c4c683870b760e5423182aa806b0cdc099836d167629d408e8c1d104a26341c38919072a2c7a00dcc61012a377446b8987133e03ec1d4807300fa0cdc00d8065075e252c1338ca3072a302401a4267862a0fb41a587fd046e27c40e5877480cb01f419b89b912660db4744863f1676304c1ae8359025a006472c81490421006e04a8ddd0036142c03e89b90752162419b836d18260cdc1b68e890c7e2cec1ae835900ca04b400c401b812a01f46ee89b90b9e15442b6891905c6006c5228aae803702546ee85cf0ada24642b488d7130e267c136807d066e26e446c80fb075201cc1d887550b720ecc4a587a100460e546c6801900361dd43d680d516360b6413381d30b120fae041836d11a20a2c23e890e876702546ee88d7130e267c13683a900e60c3c13381d716360b941d7825509450b8e04a8ddd0b9e15b448c85690ab2235c4c3899f00fa0ea40398641181220541718210876302546ee85cf0ada246403e833711b20ea422c83b112961e8404e869b0c2a32dc25143b1812a377446b8987133e09b41d48073061e099c0eb8b1b05a61a6c1d7861509450ebe1188b22812b025438b830d98c201f204ac0fb00760ea42668133061a12cc28785cf0aa21d743a88599075e0ecc1d8809505a60b641d5826700fa074c19b8c0d0a5a2fea1d9c03b08122a7c20543b1807603ec1d784b30a1e09e427880730702088c41889dd00562c8c5da8c6114c60ccc1dd802f000a1fd21d7c50f09e22f3c3d58cb8870309b41c04279837a09e21c0c07318c22c6a186c3a904160c321a7c75d0cc10c361628cb712610bc6329864f01cf26340738a40858b0db413d4293813a0db472f8e6d159d09fe57187fc81ab06c406a427b8c7e395a0ccc0fb1132209c5da819914c5099e2e7856901f6099a13cc1b1037236b2136c5cf0ad203ec0f1831904cf30fc1f687750ff9088e2488ba31335087e2a58a4e81df15a40774079856e0ad4013807883bf194c6c54123811e0b9413c40ef8cf21ca2046c073011a077c02d83bb01de048c5d742119296252475a8ad084171d7456841df9a422cc46a041cb8ad22d8a091c1230ef61fd20d1c6ff0ad506661058b2282ab340437d89a682a71c642f04147834e068c04380810f9504de011886c825f03a4079c101047a0d2a074c771130208b41a140a7801e001c439409f8a222872039c07306da36cc159879e80e703cc04f80730a4e03a409780a70e7205540a98933126a079c25f80a702661ce409b814700fa228464a4155891a31ea0a9c0a701d201cc04f80f30a4e04bc099873909f6051e25f8507066e28840a38591158a137c1f1864b00461a020a3c3370e22051c30080130016088c089846f0c2d051e19b84630caa185c1c580df039504de1d483af00fa1c4419b8a210a9a0e1204fc09f026e03a449989310332168405381e700e603cc0a388b9124e22dc495812f02661e740a9892102aa24120ccc0a70f0601f20aac5910c722a3c29385010046137c1a781df07c5054e07a8267068a22b4576409f826e03a449989310b42029c28881e700e603cc0a38615124e22dc495803b025e04cc1d483af07660ec403e8711066e14041c28905052603d40a983191956156c04f883710a62f2427b84e50bb219c436286c918ae1ab4410415381ea0ec41d981e71bda1ffc40088030f5e219c427818f09fa051209bc19902a6029c18a8c6f0ff6288c5098803109e2004433882f03ce051c30a863719ba055428885a1191e2b245ec84e5026e10b20aac63702a601cc0798199014e0c5463787ff0fa61ff453581470a4e04bc0998cd102aa01f411c81350b22140426f824b1012077e36b8d7282a703cc0a38639151e32bc07480730a4e04bc053813311b2054c11c8591160201f428084df10fa0d3c5ac8c590dae0f8a0ccc0a701d203cc039813307520ebc03e850102a60cdc0978711070e30741b1824b062a37b43ff87d302690556650891682a7328448c414781d201cc07980a7025e051c0a989331262127449a41539d8613340a9803b014e0c5463787fb0ffa1ffc400882f144629ac3e98867142606642888ac9181608e43818d3102a906665098983137631dc11c8d3119ba05520a9c0a71dae27041c081530472252c32c8b01055a01f448c85910d31051e053813307520ebc03e8711066e0e1c60e821e826f1c146c040f38f3e03a6039812f014e170c296876116ea03a432286f7136608e41c08c55055a032c26240e98a5a160c6d386d30e1a1c3c066cb0b09ce107c553407380e61ce406680e9007600044da84bf126e238428e812f01e6060c75e82391c062c0417884d300fa1c6419b86dd0aaa17fc2de84c7082903ce03980a7126e328448e40e980e600ec00089b501d224da039c0cd0e720f7c039879f0a6a123413d4073819a029c099813704f6147425f85070c7232bc2178a9900e6112c0968a76819b03340a389c307be1ce43cf8527007600040978199126e08e44de8b0100fa029c19b85a103ce140c1d48133055a24740798ebd1c0623dc1788ec710e9051e066879f0e720f7c0a381998ed232ba0a3c6fb019a1e7c29380a7025e04cc0cc892b116e249c45c89331262079c3c185110b42084403e8b0d146e)) (q (ReplayFast.packedGroup 6 0x1c7c36185dc803b018c122804280370194039858100e6019401a89c50a26079c00d83e70ffe1ebc4c988e511c609ac01889cb16ba007448f80fb061a2ed4591802b16c205141068333004204743b7836d0aaa12143c580ab015a017a00ec51303ce006c1f38803109e06743ff87af0ffa27743df87fb00e601944c989ab01ee158c04a81911452051468484e1172a14fc00e805f14061e2c3c7880700f617cc33182970d12191a01ac06500e600d20ccccb51271064e2a485c082df127c358406580e605bc07b81db0036133409980650442388c0c9822d003626f40cc89c2844305bc110851d0ac6144c07b81db046e1ff440189dd193612c43d9423783b6006c1f3422180ca05bc07b808b196a24ca0ccc6a113be20aa032c75d0332142c378850f02de03dc1b682210332142c0398de700ca2f545ae8ad307a60c32032c75d0b6206642858de700ca10e42f1855102de03dc0ed801b042f09fc1f3419980e61334099821709e20664116cb5d01ce0c320ccc19902de03dc0ed801b0325085e0b780f70566085c110ccb51261085e039852d1bce05bc07b81db0036064c5ea8b5d15a60f4c63941938ada0f9c0c984d90ff9064e37383e682df05bc3ab80fb00e605bc5ae801b099a04cc0c98217121a22cc48c8ca30a2620ac18687ff10060f4c07387af109e1d44155802b164605142cc86af047a08b46f78cad1081085e039816f16ba06cc18642118afe18a20d9c39903570f4c19b8380832703ec039816f16ba133409981930356039c4fc8908835701cc0b78b5d15a60f4c630890881cf0f4c0734193832605be00d816f01f606644e181e707ce31843ff807d0f5e2d8408e81ab14e9066616281b282df05bc018cddd01f6261c4cf88d700621ff44ee89f116462ed40e586cd0eea08dc017893304b22d02018cddd11ae267c4c3801b18be0f9c1f2893303ae0c141b68031016a066466389b882df1d74375875d099a04cc630807d0e2e0f4c105874f0ea20bc42da83af0d3605bc1798e6082df13345da8c61065e01f438b82c880cb1d745c4851b0b6228b428486d306a2082a02bc3d306b500c60e581a31b35006e630805700e600c4032801b1396259c1cb80c912a1015e018807302de019407b80570a1e12cc00d89cb16ba0ea439985511aae0d14416832f06621f044b384a7042105be0328073003613fc2b180f703b6015c28784b300e600c44c989ab11c600ec6ab802b171e0d143688279105a1ff442483310b361f040b783ec80cb00c4039891f00ae13c400d89cb16ba0ea4099821700ca1cb407d8b5b1b1a155419b84d502620d8c1c286031b1501960188073123e085c00d89cb075203ec110839900e600c4032422196ba1ccc75b857f068a0aec19783310c06259a10bc0570a1e12cc039801b0062272c5ae89ab11c6085c27f803b01f609e410687350aa22e3c1a287fd066204ec6f682d91635085e5ae873107320196630896680af01cc00d806509fe144c01889cb01f60ea402b8b8f18c22c8c4b38c9f09aa08fc4a8421183b603dc0c64065806201cc00d89cb16ba03ec032851300ae2e3c63085510ac6259c3998399123d015e28981e700e600c44c989ab11c61ff43d68ded05b2015a106c39916b501960188073137e27145c4836d0b0100c61d48073099a04cc0328b5d006213c418680e78eae1d442d6833701ce0e0460e81cf072e26340988013163d064e10b830c829308fc15c40e78eae1d442d6833714ea2b841c0836d04420e5c1648b1f0c46039a018c031061902362c3867d153900c603983a901f601945ae80310eae0cdc1c087510b32023428981490d5e158c5c788490ba9023603983a900ca2d743ab80fb066e0e041cb8479042100c63ab81db03ce023465189b900620e6475c873118022aba046cad30819015e07d814501aa31840398b1b0776015c14587f080cb006c0468c6100c902366b4801b01f602340f389c3058a064a046c0fb011a0ea400d83b3007612cc13c898f134e237c630820d07d60b9416c82df069630fc1f687fd100a27740158bb519be344436386cb0666276c697882087d7006c4c789a711be01cc58d83bb06321fc461f828b93022ed2106c3a900360ecc07d8073011a12cc01d84ff0ea216646d6811d06ba06ae1b68193996a24da046c3a9003608340f383b301f631844b281ab0326023448e87ad0ac62e3a0d5c01b131e237c07d809305b230fc1f687ff0f5e00ac5da813f06661e8a0c9c1e70036269c47088df075201cc1bc808d0f5a1ebc4ee87ff176a0fb4530813b0d9a0bf418a894f16362d0449b83951b1e301c3d081ab082e018c1458385070e02e44c2819307d5023600d8073134e237c07d83a901aa04fc58d811d06320234723835c8767144c287820c85570aac39943b186da0b3a164c75105920d8a1d7c34f05261a6a1c0c74f0e66151475b87310c9209b2171c2c304d90b4e32982f30d3509b6232826c8593365413482218026088436e854909950aae5698eb70a8a165a136c0150d7d099e31b823504e908364de820b138500c62db80308137083429d40958ac60632032c70b0e2e259200dc01b00e637744e280358566160200dc09500361c5c6ee82c88037318404a803b003612cc28780fb04f2377446b898711b2267c27883a912c20cdc1c085cf05a615b448c80351266) (ReplayFast.packedGroup 6 0x27220c9c23f061e3a04306885510be27a43f282b513fa1e6c23c8335004a00143ee829d0d1a0b74712417b92a2278c3b2873300760e4c11f896706622dd44e485f1191a3a020a8c7610a46278c0bd815101d6160c4ec8193061a19ec18cc47912a1064e2c1852315462aec25484e71bb2064a0a8c0eb0eb22764291808d155a18fc0a8408d8eb2160c046867b061907d6124893c82f71d842c1852309822c2c231845713c627643998681072e2fdc18c85af1afa221c70c811303ea05ea18cc96707463344507430d88ca005c0068015081e104c273430388de09b2180c677057211d430942258dc220bc511822485e7170c39c852705510bc61a1834b066203d44a9839912150b561a18aeb0d960fc2164c5211d9a1b6c5b342c58d1a093c30f42bb86de04a453a42b38ec21d5c15442498cf6092211ec5270a5a39320dfc34306960cc407a823d037e254a155c03b0be218cc73c8ca8813f212c04f42a98c2225ea06fc0df070d0a5e18b830314910a4e01188ea85170d2c1a180eb0d961a720c9c5e3038a064a0dbc3b706fa06dc3a0427f872a25ac14f8eaa84f707841f64279931a30b457040ad804602b40888870800700ec4f1870b000508a62c8822884cf0aa41c2425980e626dc00d8902847b03ec07a89710b22242a11bc52b1b45088662081431ada25e210ec0eb044e0d2a10bc7370e661c3c4d0421581be03840a9420b88a61c2c00f420588ae118c34041e38e221cca0edc5171bb1075e38c8616836b0c2c13341ab8a4a160c4ec86d309cd06764f48a231c5e2df463b8ce5049610a41d485991d05062639e874305b2376a0c0c111021221c20b6c52709dd02b608480ac825b01cc3b1893c82571c44387818081b30f4c1de89cb00e625e2062c205007a007a05ac21f071902c60588063003a006c49780b5072e01f419887390eae2fdc5e08904816b1d5c3858eb90e621ccc33d857b19e502c61d8801c804f1c2c1cb81aa80430e8416183530e610076058802100fa00746698904803b02c449b80c51262008403e88b7124e24ac00e893303ce27e405a80f901da0eac1d681e703061c0445b8927125604aa00ec01d0b0a009c058801d0a4a379c317875d004201f41988937018a24c438088b7124e24ac05a81d303ae078c2f6849f0cce27e41108343170a03e4076837b045e0b5461d4027804201f41d683ab075202c400e85250eba170c0c18331126e22dc493892b0036199c01383430da60904117874f117e1a0c0f18319033903160588937004201f438088b7124e24ac00e8517097e1ed444f88051a16009c48281db14160fb41d58572804f1c043da889f100a342c45b892712560cc44fc834301d603e4076822f14861dc44998e8f02760872010c0b1126e22dc493892b003a018c15787390266009c49880c5120a03d4010889f09121ed2062c3d3066e1c5c011812d072a155460482890c9a204c67984250a4a1ba450f402183b6201401083e6804f0f4c38b80b1126e22dc493892b117200740318517097e082c49981e70cce031448280f50ace085c3948a3d004e227a062c33700460e5460483e30b1e1be2058c4f5003902b61ca833f0189022e2be8e7a803b006c4da80b1003603ac0998063125e311407c80ed01160ea41b68915003a01f44bf88cf132e02b2045c133003624bc1b68063122a007403e897f119e265c04580ad816a079c0c4408b8e7204cc00d892f06da01f40458b8106621c0403183ab075a05b40f389b114aa0364056888882db01f41d683ab0036022c4d7870112fe233c4cb812b82da1ed206cc0d906da02942da865081b30a4c06c8a58815b006c497836d12fe233c4cb833b1cbe0d740958a59015a36da045c01b011624ba06cc24512fe233c4cb80ad064a1e540a6876f136608bc72e401d8e2e0cdc1e98e89025a008c1ca8e630c9a10846c68889010a09141928a01003a30e424088b48163006c4da892f00c604cc1b680b1135e06d40f3851113f201f453a812d023a245409f856701b106d600d892f06da062613d89b0825b1c5c19b83d314ea0e542f540b180c6006c49789f906da01f419b83d31d1229d46098b3b06b204b4444863f1cb1009e16c80f50f820d2c1a28a67187a0ccc01380b1036a22fa010c0f513f220140108d1d07d9008607a88050f0e1f041f6834b068a04f4182831906660cd40108b1b0ed606d43c6818d031215bc03d416d866200ec449889f0fd620141f6834306321e5445f87b7042a084c502837f097205b2116c511027d08864fc80f906621c0401d87ed0fd61fec4498b0107ca1c841828c05117e12e410a86ce816b0cc438083e70ff61ff43f589f106f60df44fc8b0115261c84109864301ae14f407c867280c7018c05a830082a3274c1a540b589ea018c00d815080c7018c3858757036601f41d883310c55018e031801b124213d44a3406380c624dc45b892712560c3c05a406389ea006c4da801b0442018c4d84221869e26cc106c23f077d02d611f8675183e255444f88050fca0fb41f282b505be02d2032c66f061e298459387fd0d8e1bfc4f8834501f201920ceca3d07da1ff440089f110ce1c846b886b50dfe11ac2b840958f3601f2032c6650e421ca4363856500c9018e33a830f00c62c9a032c815068a03b40744063847e2baa02fc23f1cb900d61208df48063))) (q (q (ReplayFast.packedGroup 6 0x2c0209fc1d3138e03744b1870100fe23fc4d1898b11b608cc2388b0081bb01fc47f81d3138e03744bb83b10465037603f88ff03a6271c1ee80dd1236159c07a81dd027d03761de807f11fe074c4e38ddd13660e4406e816d04ce108c24183b284cf0cf40b6864d09060b741338a8c81bb074c4e380dd00fe23fc6ee89b3072223740d381a9011605d40fe896b078205b421184ed10da0a941c2871902f505b603f88ff03a6271c6ee89b301ba05b2130c1d3138e0c0c0e989c700fe23fc1308ddd1bc626ca1d8c26b0607199c224426183a6271c03f88ff0b86268c4c588db12ee1da41198065042a25343fe89f1086a35c455e86c70e021bfc1a28963102a03d423381bf1235074e13089b30a4e074a130c07f04c223fa0e9c07f11fe074c4d98261803625dc1f5842483a703742e18bad08de13bc61b84e90db6074c4e487570605074e03989770ec6362203fc0dd0b8600ec0e989b3175a14ac2778c3709d21b6c2608261003e01fc4e3822d06072a8c3978e690c920c0a03fc1d31366037429584ef082e0ec41bb807e8763074c4d980dd0a5613bc20b8a390c7e01fe03f893484c3074c4d980dd0a5613a425886db0a6e0f742e1803b06ea2dec4f6822d1392271c1d888931032098448d43b18b4220bc51184f91daa04741d48e9283a70ec44e381d30076170c11680dd0842246c1f5896306622d5a210cb3f073e0ebc39943b183a60dd41ee80dd0a66098448d80ff0841098646e81f90dfa05840ad88c900d20494093886d01560ce4130427386ea090c55883bd066e232c1c78c2d024a07e459441d38076170c00f836f03a62de44e341d384e60dbc4bb84cd01ba15841d889350a6618fc0e9815d05fa04a470f843108850ec64bb856104e60dbc06e831503a714cc0b081d31bc909ce1b789770076170c00f8055076224d418a85331b4609cc4e3445d8ac22a4a1d8c06b07620cec21d43dd88ba0f7447f426184c20d6a22ec0dd0a26144429b43dd8b8600ec1ee86590cd6199c4a689c7045a2d1454e801e889700ec5568a5b003d0f7628585c30076112c00f8453138e0f74224445386de368a225c50b06ea126c2248a83138d112649a8ec3041d088611c822088730e8450c42e387420b8c33d8a18885b09144b741378ef204dc524440d862a09ea1d8c36b11ba019c035886d07b62cea09bc03519c1045628f8bdc81bb03744d98137076223fc08a840d138e11b4212cc6112c5103606e89b30762377447f432788060ff419383c0833f0da40cf43b1826e03744d980eb081a271c1d8848918210ec61b783b0881b103449a80eb007632b44a6837908491036554813781ba103429981370c7e01c424c8431089200fc534413781d604dc212c9f912c504de49a80eb084a04dc656894c884b26cc01d85c3045a271c48d8c7d0d2626ec1b7812918e910862b084891b8a2e3209bc105021604da206c0dd136623fc144c01b12ee1d8c6ee89c6845b1d8c3ab801e81bb037468d8962842b3a6411941fb8ec62dea0edc75b1501037610a894d081a271c14488ff01d6268c4c588db00ca25dc1b48ab1023a03740fd83911236044c0ee8567007e2b8c0ed87ad045a26ea0fdc3691562037412183bd066e07ec4368111007e2ca40ed8d8b183a2e920fdc369156203741de800b1676044c62981fb158a0b72206c28911fe08544a680eb07d625dc656823285130854144894c87d71c441c987630e650a26087810710da03ac2e18cad126a0dac19e803b04ae015c121801e842b0fac2068215022621b4075834b04720a221bcc2af06f20e5c12984c4842b004c10a440d87d6246c157837901d6043c01f88ff081a271c1cb84c50ec625dc0398757139110360ee856703b626ec288840b027f2b8c3d6813f077a0cdc1b48d24881710344bb421587d6246c075810711fe102c4bb8215138e159c206c23315c61ff450d421589860cfc1cb8711042a1172205c0dd07e30ef41b48c2e87d704440848136877f0dc414a43b390da0b746c6437f86620dfa1d8cb4913750ebe387870d15190e064dd89c1197607742b1809f904e027a1bec9c900e625da1bdc36b024a0cec649843a86b3021429743538ebe1d4216ec71b0e322a32144c8cd1269094e3b18761061a007a119c07301622722110c9c9126a18fc54880b111fd06fe011839507a60cdc60482890c9a2a120dac231068619ac31b823100761b2c6528859113206d439c81bf0b86007c0cd41bf8cd625d41108af912f206fc51d41b58cd618dc3658ca510be1f5c0da824b0662254c197897b00ae0dbc0cdc66b0c6e0c2c4778231055e230c4b48353194a217c3f287d71c2e06d411989ff0d8e0ccc3b787c9033619ac0df82b518ce0b744fb825286a708c4365834281db03b4264428d80e218f414640ef8cca03bc0d1881486a300ec198870714090d3e2b386a4852b100c1fd820307810596383837d15de05940b48294828f05dc0d38147010a2622186c70b15a9083e11c82d482f7108c20f8a9a82a31c4c34a408d8a46278c2c1815108de13a427786db083e0c0c0bd875913b21ccc04686490e9e0f244f083d307b2060c03e8a15118a2b340c9ccd1016105ee4f1817b0ec227620bdc5230b060544277842309d2130c42189e3083e1b6c1818641082e12c432c867b02f625ec4a8820f1326238c01d81930b2a) (ReplayFast.packedGroup 6 0xb2a160c33b0581080e10182148993013c37944c7929608fc001866f098e0dbc2998a2705a9131e4a588fd047e000c33782d50c6e18c44998053092e25d412189fd066225821bec53306f912a61b88bc2894f15b439444a3801e2e7224ec08d142208ca24bc073138a0c4e13580b0819b0c4c066448b886210921f3c08d06721b721dfc399143107561d681d507cd0c9e1e0838685a30e4c1df422d86e20fbc705847284230dac029806483db07b409380aa800700ec4e1822d1362000c620800109fd000e11689b1138600ec19383df0002006c00189c511fa122c108891915520b44499421192960e84161830d04221cc2245c22d13620c9c4e183df000608fc01d800109162712246c533075d122e14c8b01123206cc03e4327845a25d45aa848b126608e419389b0891718fc65f422d845a01cc71c8073147e25d2244c37304bd086610c8862845b270c27f822d00fa27141988527155a18fc4fd8932845b2714256848b09120f0c1c9822c89132714245894b095a246424488fd12ea121c031448b872e18b4186867b062512264e2836f046d0c9e59188fc852b0c9c14a81f308a908ce00982a10046185a003c007046506fe00381be84e7001c1394327800e0c9a0cfc007033d0efe00383be818b001c0624147800e051a13fc00704fd05ee003817a890b001c35e4041800e010214ac00705290f8e00383e28907001c39342dd800e0b7223ec007091500f6003803c851f001c1474263800e098a239c007134911c6003899c88d7001c4cc4469800e2652233c00713211196003897c88c3001c4b5445f800e256a10ac00704291176003892c82f3001c0bc4455800e23ca207c007081d105600384148893001c22a4435800e232a218c007119110be003889487b7001c1ed4425800e2232210c007160d104e0038b168817001c3d043c1800e0f02055c00701550fd6665812906ce2a821eec5a51a0617521d9c0f51b550ec629384ea85a7006c4448527000e01cc421801b1112104c20a8455081e117c23084eb01d627e45208c4680ff185403f42738c2a09ca146c61505a509e630a827880cb0a3403243af96ea019217dc61505f50e065b8806486fb2e64032414d829a0192181c61518e90b761fa8064859318545b542bf95f60192147c28f00c90a963138064827304e40324289892e0192134cc5900c9099e748806484cb1854761426393520192072c0e500c90986657806484bf370c032425d8cc2019211ec62500c908564a28064840f355403241d398ba0192053c25d00c9028e1328064814310bc03240998d2e0192046c5fd00c9014e12f806480a318f4032404f8c720192026c61504d1007630a869a802317ec032400f8c2a10c2003c01d000e01343b18a3e800f013400e800715ba22c2003c08d0022003c0038c61111101360088007001e21c40398011000e003c421808d009a0db466888b8809b007471a80a10c7e22e200ec08d11c20074462805311aa01440268011000e013c00780990db60da41b083c911ca028c0e988891c0223641038c61014d074e462804f00a20d841e488e5075202343808011000e003c74b8019159222944f887230aa23612051cd1b0119026600e88c506d2398a00ec011000e003c03988430132029c00e80a199a2023204cc8e1011a01440088007009e003c039884306de0d841d48749003202640e9889e8133028c0508099009a0044003804f001e2edc22e8851155629620e9c04d009e20141f38a1713f1014e029805103a60b2445841d38022003c00381d31112318404641d380a6013c28b8a30811b028c050809900a20044003804f001e275419b8ae111ca0d8c1de807310e1019603289c1042a25dc0e98765047a12ac046423d811a019429889c084670dc41c9829507fa0ca41e04215842a074e4e38303011a074c554422d8e2e1d3c3a8822d163e0e141c1833f043d08b6009833d043e0e1a10ac065138201cc4e48759168e02320b6c7011529023647f80651382023449a823319ae25da046c26b011a05b20e9c06513821d9c3ae837c811b23fc03289c103a625dc00d8073011a26ca0e9c06513821d8467441bf80e204a408a8a7b0079030e5d0834880cb030c032816d8606271a032c03b0b86019447f822d16a504fe4fe823f0cd63082061c065151623fa03fc4630c2e1b6432b80c30d3e0e0c0528b1c80cb019409f89b300fe1d8c0b6407f92ee019403f85511346262c46d8073046608544e487fd0eae27c44e38729086a19b432e87230dfe20520b6c9c71bc60c0a09fc28900c900c644e885d006103763c28b9480cb03740e989c700ca246c0b6813e80cb03740e989c71bba26cc03f858f00ca05b61b9830280cb268c4c588db12ee01940398233042a25344e487fd02da06fc4b141d383a60da406e4221873a0afa0e9c07f12ee006c4d98591123601cc11082ac81bb01fc06e89c703a609844d9858d0af62a3411e86f084c3074c48d81dd01ea03744e3807f0aa2170c289801b171e25dc42485d50b3232241c089c913c60f241a941d381ba271c03f85910afe164c4d983af151a006c07d8977073e1cc433d8479129904fe03f855101ea102a06ecddd1366149c37a863f060501fe03f88ff03a6271c1308ddd136604fc4bb80dd126a0dcc2938d1e81bb0374668896282db1c044f880ed04c6)) (q (ReplayFast.packedGroup 6 0x1be2918002800b1b4c386870f0199000600080ad11ea0014037896d003609844cb406f86d2026a002c06f000a031a04dc0010135033e2968002815b0004056809b8136269c027800a815b02b4063c9a70137026c0a5892a815b0dd44b68073135600043ab848c81370004028809b134e002c1bb80ad11e9002e71a8a4d0dde1d8400540ad84d60dcc4b68073016226aa04dc36d000200ec04d88f504be01bc00180c7132e144c05640c780a22a3a056c06f00061c7400d856112da17d43af88471356288c0aa409b8002014401d809b0de5000600084950922123c01d85f10cce18c4430409b89261244247850b0a56148429889971336000c2b084b30f0101be3ae876700de26aa044c14b016100064d3849509220004045892b01360014044409b934e0bb4000406f80e625b2000c0010a16269c47a809b0ec21bb43b08495092200ec317863f125617c4155823900de19643358863128629ac316860f12b2105c19881ab068e03ec4cb409b8002269c24a849100060014288899b095e24ac044c2ab0472196433589430c5a2c044ac4001934e02240008996811718fc299844f0895000601d84930116088c41889dd133612cc000896d15ba23d46ab855107d631844ac40018002006c4d588f50eae2d4a045c03b0a3a36e44b68001003626ac22988f48113269c24a8491091e00ec04480030ec2160c04589ab07462a7431786590be22182045c0731d2e25b2044c089108e27a44d385c3000a00ec29386ed0c5e022a044c9a70b860014249848f0ba634542a88089066201f423683eb122207844b6408b8be201ba044c493091e174c68a85c3000a15440448911030e0d12044c493092a123c01d846d12b21e6c4a18bf704521c1c32c86311ae900163b18757000901be24884950c31007e4b28cd1126d0016002803b003e0964037800b0e3a1da4130400b80de001401d801f04b20984002806f0076007c00580731206247c07a80e50331002e0028073139601bc01d801f04b2240c00185910112278c0638009001602b443483a1087219ec04280ed06b2022c0d38b1502e6010404d809d019e30a2076c4390586151a063c07304b2272c2c88903018e36d416940c7939616444f180c70a4e1ea2063c9cb0b22240c0568869134210e2056ca610ffa29ac11f866b0a4e0a2a044c073139603ac4f181110212210c1f386db09820b8c18c406f800a01cc01d801f04b2149c037800312061da404483150159022629389e30e3a079c26688e307da1ff44008a6b10ce3a0407688690112196421c891f01ea32d4056c49b1271022631885f10d7218245ff84a1005e08bc20e406f800a01cc01d801f04b201bc48140759d6e1ccc33d8ab480df01cc29386ed141e08e4156891f00722fdc256809512a100e60a589ca800b00144bc814b055213d44924005800a1c4403e879b0076007c002871100fa00e4387893d0742031a002c03b003e0aa4002807d0072164429389f901d613a423786db05c624f40cd81468073242c66988ee800b000c154897b000a1b6c19f833d10e201bc485852702562c2c49e89ad0cf600e2037c59105e60f8a002c71d0076007c00182a912f601d4002859107320bcc05683e3127a01bc0da8924800b060403a82a912f600ec00f8003121604ac49e81f5072e15ec179846f1616001408981791c3202241c34181855200e449e83bf121604ae01d801f019223ba01cc2a9072e10e401c4075800625ec01d801f055223bc25f84c112e614442d0812b121603d40ee81a1030215444d685d510a61f041a58191044e08fc03a8b2d1279060634c893d05e606020d0c1f50a4e06060da814789362492095c00312f60aa426084c30e3a164425682e3025a0bcc0da892500de06045238870818f00ec00f82a9127a02b42c8800312f607d421c86d50da61c3469382f3010e13a410e810916722dcc1738b37018e04ac0d28b3503920d8a095c42f03820d8a063c12b0156033c0d240ad8b221c7405684df028e0922044c1d10b7e081c17d8a2080731c44154897b00061a642c6857b135a0bcc448808905460b3401c80c7067e0cf443840c78466126c12340898552000c01d801f12f60bcc34c857b0b1a22444d688ef121603d40448711068e0cbc119838503ae2b5c1e88009024202ac12380c7165902264488711044e08e45968925018e225c04482b1001213ac36d861681ab03547184013871e0a52002c0130016044a001c0051266000c0a5c6670c6e083a0a1c2391c850486192831d015503e601e825b029629ea00cc2271c3d001600c89610662125c4ba8373000a24646d98b571361006624b8975098e0e3c1b28323077a0fec19b83810486050c1258e271ada000a002c4c7092e25d4191839b000a258400c8373077a0fe200cc4c700460e6c230827f02ea06542168018800b131c24b89750736001407c837308d103e6269849712ea131c1cd800506460dcc201846105ea116a002c003024223f44c388d70342275c44989e9144603b44fc8b0101f208bc00287cd045e089c01d84c7092e25d4191826b02860ed41288e2f0299068633380028243131c24b897507362ba409083bd12c2346c00183a9098e0e6c0d080810861134e1138b0083430cc438081a9034215440b18c231525132e0928a74892f125c47e83770c7e29cc47e42cb966e) (ReplayFast.packedGroup 6 0x3e41ef863f198102ce0ab80b3019a05fe06786f082af0da4059c0b3127a01c406289210243052c4a740b3927a01cc038813301a2251c4a880ad018a24844f1821d01660ac2038c8eb00e224840908b5311d505361e483530ea61b54389801d05ee0d6a096c57b161d04860a580f8820f052c49040f9929e04b443440718c7e0ddc0388e3512a204b45544071929e03e42f8837700e228e44a386670c621584394889911362164433891317fd03e61bb837c81df12cc28685a1047901c608986f5015a033403840d38166248447580c516de24f2062c07306262542059c72d01661abc668893a816708e414c834b128e03d44f788ea811b033c1d740838252146470484bf0ba214142088b4f15e6027417a81d116a101c64a88073127901ae6b68893113e22643f288590165019e7138d6c80cb00bc121405786ca0f1c21884731795010607f8348807f19ac5ff8a6d0c75002624c80f906d60194004833904ae015c4af803f082e05cc4de8da3088238d201fc0090672095c07c836b00ae073459d800f011a0a946b3825c801301941b580f900120b04033804114bd00260328009081e014c2f8824b007e105c4c18423135e18c4335860910aa21644f4889903da03bc735880d1a65002601f82af00ca03e41b5833b024a132c069843b154a01ac004845702fe020c03889ae8107041c3f0403f80ca03e4007836b129200fc19d84cb0582034c21d8e5f00d60c9400484590902020c062821b04fa38d41d340098012297421340c588b2120404182ca807f252403280f906d6019c020840f007e0a1c613812107b6382a01fc94901f2019c032803f06d605340628917090a055c0b084411cb103164a480f900a618c42f8824b00ca105c0c181f3018a0e5c4de803b0cce182442a885913d2226471287290d06159c0568e74818b1c5c1e98337070a0e1c10f80c483e7014c032841712be05cc0f6c08b137905ce31885f10cce1c0455c406580ca21fc5ce40d382e603e2053c113015a169a032c0f901a610ec19d833910de128c21d86d9001e0dac02980a700ca0afc122832a81a70dac251805301a620ca0b9cb1306f5055e1b581ec81f3003c4b98073137d019e033806b01f221ba0a6c31d1931031614680c481f30ce421d40c58eaa2f443898b3680e3257c48b894901fe3a82007c0f9029a0dac03880c50c7e36cc299800f088503e607c8aa8829f36cc4db410f9b6626d207cc10f01f2096c01e80711c3e381c23940f986d608b4143806b086203e4212410f86d6043c21883ef00d6055a087c36b021e049c0a7847302af1b94148410f968603e61b58071021e0a1c14880f906ae0d5420086e502bd043e1b5846b0502354423981f300e20dac093815701d60c8c197814d02e6043c14286df04310a166778950843311ac1258323029a1a2c19b832f1c4a17c44318a6b1d0224ec4a38707107212cc062894882e711ac125832906460ce419d814d0ff205cc10ac03b0d160864712414d85ba053416e836b051e01ac14282bf04290a3e028828e825f27c409780ee889701cc5ae432187b61d42149c8ed11ce0a4c3b940e1864200f206fc0e101bd02f62ea80bd0ba510be37286e9001510b61b280531d150fae067804f019a1bb206ec0fb19662e42018c5130ac203ec11c8667006203745c843e787d6272c1f3839f073a247c243895087cf272c4f183eb0e621ccc32c855107ce254451f89b706d229343788c89009e142c4df84b30a9e21743c28d5687cf272c1f5807507ce26da1f5c939141e29f21f3c23916aa2c8c481407593c601d4398411592f6319c4f1822115821cca04ec11502520274445417382e6122a016c02f005a0d2a097c02b025d0ac6095872e82e70ce419d884282d305cc05541658c7e033c37a40b394461fac37d866b046a0c2c31b8d591aca1f8c2d98d4b04560c043098d6b0d961b2405983b5005206dc62b82b102ca05a42ae873b0f2d0f8e31f804f071224ba1dfc2e5045105a60b4816b06b10eb61d68d9c854715d4151883c809b0d8419c804c833f0e6c0cf43bd8e2e102a1d1c06d08622d3a1b8c84f0bad0d8e03780c70dd904de1ba81130de10006000813681df0004077435f800233da14bc001052d0626000818882cb00040b243598002276a0c7c001031d011e0008046863300046ed42fb80022fd2179c0010f310bb6000869085cf000470842e380021f9a162c0011d1d0ace0008dd08563000435342ab800235fa154c00114910a8e0008b04852b00043bb428b8002201a13fc00108a1097e000877e84a300043ca40978002025a124c0011029091e0008778848700045bb422980022c6a111c4311d2505063b182b281771f5c3c3805b0282051408e80bb170e0d7a068c8eb003624f2001c00301a2075a002c005043b04ac399412385b2048a018c667006106de38381b681f30dc407c41bf8c6a0b12005c71d001503161b381be800b01bc002409d813a0312065c12b0195083e2e1876883ff170c2cb41f18b8616ea0f3c5c30b7d000e2f3800283af178c00141c98bda000a0d5c1f10005069e2bc8002834315dc00141998b6a000a0c8c5af0005061e2d880028303161c00141798b0a000a0b9c1ff000505562c580028257160c00141138a62000a076c759000503363b38002818f1d8400140ad8eba000a04dc7650005)))) (q (q (q (ReplayFast.packedGroup 6 0x8f413080ed05a6334470181991212130c098817d04f10de6473890b01ca2414459836b847218dc00d8e99064b0c943fe435581ca0d544824357923e01cc1b4890a86ab052c48e40e581ca0ddc1b988e712160c4c039891e81cb03944858073123e0c4c54488e681cb03941a9c0cd02c9039607283550cce18fc5728d51123e1bec34583531ac20bf445288a914d620ec5ff8bb91c5d0d5631f8a4d12390d4e37d86671b49080e152833704050cae1ba83298a661322179cb4d0b3a3a7c179432594d600b2191c36f030a1bd2190c33100761c042b08884863f240400d89b485a7334403e871717ad005e4578009116d003600b800c813f027c6a942af883607b20b5c1e102d5003600a800d05a621ca110c70d044108161578204822b0abc64e4071822a01c20e1c1c300e101d603a8070833f067c038431d877a01c2009c01300e10c6624e8070846708cc03842f9887201c217bc2af1c890886110807085eb0de4038427384e601c210bc21700e10086010807080c70abc031415382a601c20efc2af03bd0b7634c807085870b0c03842d18bd201c2167cbf700e10b3623e80708047008c03842cb983201c2019c03300e10b2672c8070858f2ef403842c188be01c215ec89100e10aae49480708553115403842a5886a01c2150cc0700e10a7e5a280708537102c0384081810201c2148c2bd00e10a3e18f8070850f19ec0384285855e1a02042c08500e10a06150807084ff0e84038427d864601c212ec2cd00e1021e043807084b719f4038423b872e01c20f4c39b00e1076e1ca8070803b0be400e4137819a04da003c9bf00e625cc3b1800683ab0a7c038411f8ac6168408f4007800e0b420d9c2c700e1069e004892482b31c0c40b402781ce009c0ac804f197d056647780b501ce009c0ac88e9034e23e40d9840d188a158c3fe8b8f0a160eba0d9c0e700e6278c48188e7036632020d3c0e7004e09820c0c04f0ddd039e3ab8763120601cc477402781ce0da447780731206056447486351806009c038803f19a21a0c73b402781ce0da447780731206056447480270301013602681da81cf1bc40ac88e90a3a149c47c81a703aa039c47741d591f612cc16480b509062c8448188ed0b423434383832f04a1069e0d388ef16420e741cf88ed00e2239c6228ea0834f23e40ac88e901cf096422580e703033344476415986da0564167890282b301cc5b788ee82ab0c2c6d74101820208ea095c2c5060a091a062c1d5018902d606381a711de01cc48189e3016a01c4067812b0e5e19ec33e86bb0322000a095c18111da0554095815911cd060605a8071034e23bc0398903018e0e5c316830d0cf6060205ac0c7011a031c12d88f903d20db40d380c704b623e4037812b11d208d4477807313c6240c66889fd1c0601f419784c3095a0f4c73a8751051a02d212dc1a711de01cc06389e31206033c376863f11d208d4668829900fa06cc47341a7819e031c6c44181834e060435d42138a3a31f447d416b8cce28f418a836d11d1025e04b82a90fba155c0b58709031a1ef43f5837f0696084c14d425782561cd210cc6350d161294250882f13d2288c0d581bf07d21d0c39e824f0d861b1438183190c320a2c0eb8d92837f18d434584a5094216842d282ab0bee31b46c181be838f24dc293836907121322032c63f00ca247400789010dde03343af851103ba272c2d08a8f136a158c08fc8810d410196007890111be071c03e82570dc6096c2338219019a272c28887070b42339445288ab0c7e2a3c41a884f136a2bc468984b3023e277419880fb168220e41a38cdf00c9096e0e3807d03061e6c360425780a2071c03e800f12022a3c67542518be233e467240d38cce034a122c3731c02331c47d4225816223a20ebc5a319f5061e2d08a2313d21a2c2f88b03044a33940d5818f03721c1c13f87f7077103b60958dd9030e03b4506843303ad00161c98004817b3a7c05e8250839f17e41268e0e829b117403840a58ac21c7a026c75f06d20f240a6874b009a07c4231801d1b2a29e4736835a809b0f2405281cf009a34f2121c1cf03e108f60c881a10007000c190422d871e01c210fc6590cd608763168070829f159c0f08a3c80bf2034123402f8cce1c041ef826b0be218c402f87b51126226c4f48a2310ce00bc34586df0e7e0ed402583b7017d00be3808e5d0be21ed4449837300760cc41178a0511c6199c31887b51132216406085f10c12224c4f48e5d005e07b40a7405f8e02017a10dc68b017d08661b9875f08ca11c20f9c39d00e107b62f8841905d907a603786f083a31c743b183e6839324c44748e09125d06ae2ce8dd4832f07640f48250831f0b940cb4169835605a20abc527150503860458924800f0384003412182f2072204dc5c70d61001604d8004817f1acc05f86b0820f147c3ea405780a6014402b40f99856034635986b105b202fe05f82e2805b0d0c6fc811b06660cd40168436818b0eac0c7401180223b12059c527099101c603880c5127901c6068894f06d201c44a38db3020d01c6068894f0166377403840d38df61a8c6d240c580e20314490812101a301c4099871d01f2055c49e80d100e603144a3895113a60ab448382eb0b22034c54e41578e3a03e4038813306d236240ab89d31912149c5908947127603ec57b41578e3a) (ReplayFast.packedGroup 6 0x1fc259850d0d421b3c026833104fe01f4262821f0aa22ffc1a084d680ff13340a0805f01ca25ca02fc5210b4d00be03984cd02821a2c6b0802f11862d2c469402f8d161b7c39f83a90e7a06ac6b08073099a0504017865b0cd2087c335807d076a017c11c807f10aa27a46c18b7c80ff169434586310be21b7c30784071b060a5c6198dbe80bf069c1ba8b4b058e24c2017c68b0dbe1cf42d2873f1ac2017c654802e80bf18c42f886df10aa21644f4887b16fa063c56c842b094a017a017c68b0c6217c47408bff01821824120822f005e21dc068403785b21aca017c6310be21b7c4f48b7d03da10ac50282711015002602e802d00e600ec004802f0df6199c05288931132226c4f48a2310b2219c01b85f10c621a2c74085c50096339463b8ad90d66169401ec18f094a0b8a01bc533009e00245328185041e0eba017c02d00e625e41ba802f065201cc4bc868b042a0e2412a824b126e0bf431f84a8805f00b401785330c7e01cc5328978805f00b4039897906ea29cc016802f00fa013c039827312f100be016805d001200bc372807312f20dd401d84cd0e0e0cc40278037096616841284037826626f4392807f0676332c1fa8069007a07e41f983f7020e29e41778be9006e06ca03fc3a3013900be0398b5512f1002601680730226020c03f8113005a034c00480cd0dea004c03e80a9005e0142054c0cd002601f4198802d0cce275c44987eb0076288c0db83b51136219c08986f500ba02a4070c19f009902a6317866700e601d411c804f116e086a004c02d00fe01cc4618d6d1126226c433809b1446199c01686fb0076017403980a9001217c4318868b19ca31dc25983510b5203e2069c07306ee0dd404dc14b124901fe1b7802d00fe08fc721811300e6026c0da80a91249026e11f8e43019a013c37a408381a625e203fc02d00e604dc4bc405d81c20174032c36f01650176016868b005a01cc04d806501c204341358265047200ec02e897906de020c4f7820b12e6031c1c480fd12a60cdc17a823b0b2216342bd872b135a0af4119815300fe038c18140fd8b4217c401d87070662358412888a5096229ac307841715ee03ac294405d80ca09ac132823900760384295809b005a0dd40fd898f1b12020c06689bd07121684139807d00ba1c1c198804d1ac2094445288a9097212ec535883b15ee32a467081cf01fa19a41ac410d91be2b7446140e1813600b40398e3b16aa25c2032c09b00ca26d4045892e80cb026c016807300ca03844bc406586ea14ac541809b126e0dd404d80650401026e299802d00e6026c4b8802d0df6199c6b688931132226c4f48a2310b2219c0a580730076230c49282890d1617c43188ce518ee3a040c781bd017d026e04d80d3819a12aa04dc0d3021a098404d802c821b034c0168073095625c2069c71d041e003c016871d041e034c497814306ea1322069c71d041e0dd401680b301371a2c36f86fb0cce17c431880d30c12215442c8a23113221ec39e809b0e3d034e31885f10cce1a2c36f86fb082e101c086871f1c5a224c44d889d15ce01244f48a2310ce213c06983dd0c321cf463b81ab0d62292c21585cb101a19fa086c5510ace13bc078c10d0099030e143800c816f07a4026404183ca02dc0a2402d805a03c44bd8115136e006c48180c30082083c5078322822b00b427a893881e3030c4e58041005a24e4007890306ca36cc6ee89b68187030c48181d1005a030c481893912f6006c27a89b681db0db400540c3805a022c49c4071818e044c2d34041808201c448140a98226099a038c02d12720db408986f3005a283a020c02d12720db4099804112f636cc12c4041805a24e401cc36d06a500b6020802d00e2240c00d89b7009a238c01c836b0b223344063846d12cd01c6038802d009a01041ef8039047202a44db8b5d06de0614668834b12ce03ac37e829a8153013401c827f00760b3c2c8825280e300e4016804d00e226dc2c8804107be00ec668836f030a1bc44b3839904a501c638e804107be264c471863706de0614378800b09fe013c038885f022901c61838231100a1f5c62f83ed13fe00ac079827505c20e940cb4041805a0134020803880bb07a40fc8369021a14ac0ad8125024e0aa429d80a9010210c2020c97b073e319c1758070805b01740a589cb005a25ec633839303e60da4541807d04620cc41f389030a5601044db402d87be238c31b8239055a240c0c285a709fe10343fe834b14d603fc016405d80ba00e203ac56d01fe030a02ec23900ba0a644db407180e225ec12c81850b4d01c638e8b5507ce240a02ec2390c6e264c4718071061632b44ff866b027e03c407e80f50666217c3b587e50fae1e2403b805d176101c626682390c6e1c74471807100ea13fc01689f5081903961b381f3029a00f41e2828f07f501360768131123a08f40c0804d123e01cc36f890b01ca05fc48a8c8916aa245c2d084b31a1a2c84197807d0e0e09420bfc04d123e01cc4858131123a03b40ab40e581da08f40bf404d826224740768da3019e04c448e870b01da368c0c0823d01ca14cc2938c8911ce245400d804d1215060611e80ed030108f6098891d0ec61d5c48f8073121506662e285611cc904c638e835481db0dbc47383691216006c48a835706f202b403780e5120a231c1aa870b0196)) (q (ReplayFast.packedGroup 6 0x288c4f4809b003605d411c803b12d2230c09e80970282223c0fa842f018e319c237868b15b203ac07183470d8e1cf20a0c13d0136006c0ba879b0712254c63381e2827b06040b8879b12a5025e11c809b012e006a061c09b003605d411c86590cd6060404bc7350e6e1b4c2178e0280b7016c341868b18ce278c093810d09f5016e43c87d110c608e401d85f10c62026c00d89691186186430d8429049a093c0a080710cb2196c33488ef01ea025c35b8bb11a62127c02a805b0a4e111c20b841f0c1e349c4f28e1701860d1c3b8835904ae1b1c366824702ce167c2ab8540812f026c00d886300e223bc2f8803b0c62186c0a086690cb619641278879011a21244b488c30d5a0c5c137809709f6087c16e80c70aa2077475785d6812f03d442487ad0136006c4b488c318ce278c158872f043a07742a88953027a175c0dd80968283026c00d807111de03d443c808d114a08e401d8631118613ec580823b068e1b1c6158c67021a131415089ac80e30dbc038409b899a063c4778191013625e40a0848c8137061c04d41918322061c492819312f2199c0cc4193899a05040c78b5311dd05860a083ae8217052c4bc406980d2042c0b04191831e001c477418f830e32dc4924187831e061c076c63f01d9063e067849a830f25e45458ddd11dd0076098801d025d06160a0842f08dd060e0c181fe82fb060c0be404d834a01320c0c27f009905fe0f7804c810302040264085810a0132085c10b00990446088804c82f707f4026417983ee01320bbc1f9009905d62c8804c82e30e64026416d872201320b4c39f00990416082804c821304240264087810e01320aac58f009905462c9804c829b05dc026414982e201320a2c195009904fe0ba804c826f1ce40f3402d8eaa00b2098c74d005904be3a8802c824f1d3c01640ad815a00b2091c3d5005904861eb802c823f0f340164119879600b204cc099005904561e1802c82270f24016410d87a600b2083c75b005903f63af802c81f31c5c01640bd87ba02f2079c6c905d903a636f821881c71b7c0df40d18dbe0942065c3ad058900fe318803e8187000c17840b98a1a047a058c00f04e5029e19e8318811b18dc0aa40899886006a03cc33d0465004619b8010800f029c0034071846e001a037c2bb000d018e0f986c08013002471d403393da001a00dc00912e1000e039802d000600cc05882310036002403185910eae11b4517406380e600b405880030066121c0264003800601cc044802c800701cc01680b10036002446f836b047201bc001828300e600b4058823900360024277817901a1000e03988df005a02c41b584ff00360024037800300e600b4058801b001201bc376823902f610fc046834b01ea01340b480788067006c00481330e1601cc01680330af6018c03e823b0619018e0138073032600b2019c063006601f40268cd3004d018e11d8043001a0a1c10e807300c31d5c01640438b1a070a019c2f90586030a012c02d0eae1cc2011c04d00e6008c5cd802510ea021419b802d15960c74166894107a6018405c847b006611fc021402583b6049408c83cf07a21214168402183b60132004c0090c62008433583df05ee25fc11f8e8110be21643f2889910f60ae4038806304aa1ae434280e306962e4c1a78025102101c6010823f00e6295406780e900e2126c47c892f055a032a004c0e901e60022065c04d19a2032c236807c81e703a438e80e300c70084039802d119e23e41b5806281d301cc01689b5029624bc1898a8b11f1008601088f901c6052c545892e81c714cc0398a6f0b4d034e39486ab113a0f841b8402180e600b446781330626089411c814b06d626d427f870b00420346156804c815f00ec380833119fd02a66cf8720813b06a402640938afe0132048c3370ed9023e2be804c811b0f640a84083863e25e203cc06f0241000e0d081910e2a000a02ec9010cde0c3c47888af025e1ff443c83e507da06c402e889f0fca03cc01580e90f22020c0a7813b048e0b7c172807909421ad2041c05d113e03cc47888af005603a440e87c51132209c3f2830f025e1ff41f283ed036221e433784cd010607ac123856d188a0b7c6e284db056e11d4091408380ba227c47888af0fca0c3c09787fd07da19bc057814880bb0c3c45788f1025e1ff41f283ed036219bc0398d710e5205b40e581a3094e0a542b087c70fe607ac04783ba8013031c046400780ba13340168073001205042468009000e01c203fc0ff08f1017e1ba8012800f00b434586310be21b7c004805d099a01cc01787030e0e1c1403e8141043e01fc17a8551010608e4120822f000e218c4f4886513ba29ac43b88a70182182456c86b30832129414587e9063602440498359031217243a34007805a01cc02e84cd001200bc383807d0e061c140a0821f0dbe01fc17a8551010608e4362805f013a001c498409d8dbe18c434585db0be2012c041822f04821434104841906b21d1c0c3882281071a2c31885f10dbe2ffc196885510ba21644f48a23109e21ec0258b7d0bb60b6c56c8c33094a12842d282b3051606c440585d50a1a10aa03fc68b0c621b7c740821504aa16ac42a804905fe0c44250882f13d2288c5be85db0c0e0a2c61982b3101606e4215850d15e100be2f886df099a01cc0a0802f114a229c4ee8a6b1d02) (ReplayFast.packedGroup 6 0xc07e879b00fa0da40124017802e010a00dc23f002e000c003801b00ba008449b80fd0086159c1a788e9005a227c0ee80f50f822bdc1a4818d00fa0cbc0b1805a80bb006c11f80170006008449b80fd005a009451740438656000a016c007000603f41ba88e91bba09844974021802e000c07e84888037006c0108003020e005c24480c911d1008600b800313c6041c0038169004605041028131024e047c0e981f08037000c00b871d0042006a00fc3fb080605ec04740178006005c07e8e8110b221ec3cd807d01f20464341808c802f08fc00f866b0c62005c16a8936802f007c00180fd002e23a44f1809b028e050200fc23f002e000c003801f005a3a0442c8899069e0ab4480402d81fa0dcc04a802581f204540b68119025e0ff41fd81c50841007e5b7800280372b7449b4017827a000a006c0fd1551000e008800d003e000c00b802706da01746d9801a801b0044006801f0006022c013402393c60092010c377001500360088003003e00345458900801b004400f8007001a18c400b802109ea006a010c8af11e2199c5c5889f100a04ec015836d00a6029c03e802d16010036003801f002200340108567004605ac6d940238cce053c17e801905a9008600880070cce007c00684cd002e23c4457807f00fa0a4c01080f906da043409b833700460e04136804302aa2eb200bca8b003d0036333826b003615845c5889f1132226c3e0882710b2219c0608afd001a078407f80750d42197c533824100f61e4401580170069003600d800d00fa199c5c5889b10ce2bf444c88590182227c40282d5005602a4113802d042222ba016c3ad006a04aa006c021005a03e4545863f021a04dc19b802306da0e1c042800d027e0b24224406184b602d2014c1810e620d34399401f8052007c01f802680470434011403f80c22d4a00fc01f0053000c0084023829a0e1a00fc01f0022001c49b88e900de199c011836f1472159c394889b10ce18bc57e88b7124e227c402889313d200ec0a78d0f060a0ea40628229124606f419b80d306b61aa41258e25009d008e00f89370cce01bc474852b0022001c0788065004608fc1b78a39016618bc04185f1007e39742788e670d061c0403e86db0052090c06f402380de007c474852b01e2019449b86670022001c45b8927099a0dbc51c862f004601fc03e408391d20dbc29584cd12620724094843d02b901fe16a8241045e01fa011c021004501fe01d83310e02275c449889f0fd620140d6813b068a040c06d80d705f5008e078810d066e0a84051810519e5007e008806f0296001c11c890111be133431b83150046007c3358cd101221ffc43d8a5718be0fb404681d9077d008e18a86370472237c192827a803f007c06c80210542008a037c01b00fe020c4748937116e249c00386671716224c44c89e9104e21640808e81019601bc03e41018a660dbc26440cb8be209947198173064208bc157406f866e01bc05186a11261028e0bc808480ff004400d808311d2001c49b856106de199c2998729113e226440288590196248c086833701be04041ad812500fe3a0405180691025032e015813b116e249c1988b01075a2894117803518760c1406541018a660dbc19b806f01be24c40928c7d00d200b440940838022006c003814b01060c5400f863706de263c46f82390076036419b806f01be0d6c4de811d0496143409a87cf0fa220bc535810115e20d0c08d89810b360d7a005c0510015054e1ad8e6d06c105262f882650c1505063988eb70281051e1c9816900fa03d475041418c920a12063c26501870cac4744007800e1d1408540ad847218dc3338074813302640934007800e02b41b68164810b00840618085015502d61438cf280b703e402d810d018e0e32003c007016a249400188e8816b001c0088141000602d20a0c0110006052c480402d81f200b2054c701066217c401d866702e602a42688dc4827b03f45aa40a7821a38da021c02101f20cdc0868043014e07c209bc10d054104b61fe811f0551048e13e836507f101360a4804c805b0cf4016412188260fea08cc115024d042e0678d88820b0554043809c81c705ec05540df821a0d72063c1df06b5030e07c8121014d021607c81230109029e0108149070d026e08981268103056c5508080810b07541c24081820a21d2031c063010202141e082cb10ea0cfc09f8326812f0cc421689648123216408d408f823e0464055400d801a319203cc113025d01c60b481510e6d013602682910705019604787a880b703e4086812680870434014828d0709004602d849b124a0044085402d80420a0403c814d071500a607c810d0059004604d801b0a4e010c04d801b009e0d8c027800b00220db4492401189f600a4032819b0136006c29382610e2208ec053801105ba07d4260818501222c2c20a80df040e38641e8813680230cdc11d809b003605d42bd89ad00220a840a984c307a205f2032c09b00ca006a014c071124a319c04d801b00520982038c09b0036319c503405b8136149c00d4043828e00a604d801b047217c431888c30186016c3df8a6b09f61774740860f043e1c4411d86590cd2105c21780c70086025c0968c650aa201c447780f51c2e07741a3832f0666054c20e81630052062a038c09b00e2006a061c631018632a442c887b10aa))) (q (q (ReplayFast.packedGroup 6 0x4006402f8c6e000c305885910f6215401d8a23140a0ccc19a83590d0e30aa016c0b7009a0aa2010c087004100a603980108043386c03140178212044443a40018006005c00c86fb0002249c45b892f11d2199c052851301f600ec449889f1136037426e805914461e1c4338241045e181420c84b5096e035402083591876056416c8cdc8003006400b800300e600441b9800504fa18fc000805304c60082000c0010cce000c37d868b1bc226bc08b8d60800300ec33380030df60914052851301f6224c44f88991136037426e805914461e1c42c88670c0a101c20c84b5096e32e406a804118ae000401b873e8033005c00180730022001400c8937125e23a43b1802903ba02e4645893080530884014870f00c201c467940198006001400b80730022006413e837300a200fc029802180ae0afc0e681528033000c039801106e6005c07689b5120200640ee80b9040100664808011000a02dc1b9801900fa03647448ab102460704071401981f6000c289898f11be1a2c31885f100761c1c1988021114a22a400c8839107610642678631144a3a7411780f28043000c38383731ac2080200ec1510041006e3b180e0803303ec45289dd14d60b9c70a4017800601cc0088133002e1bec00c8927116e24bc3338561014a224c44c889b113a006c1958a23104e2164433884f15b21a2c5738c7719ca38cc35985cb0e8e00d433f4019800601cc008832b002e000c0398011001e199c008800504fa000c37d80a51132216400c8e32802f000c0398011000a2a2c49b892f0ec60cac017805f1d09002e2f880030d162ffc196885510b227a4511887b16fa176c02582db03562b6421584a1094a0072002c00300e6004400580050df6016a002c005002e002c011c00300e6010c00840178712000a002c00b000601cc0088017007224dc0028094802f000c0398011001600b4011400b801619ac00180650df61ed4449889f1132226c44e8a230fca1f5c42c8867109e08340278017046a0c2c31b8d5900ee16cc6ae822b1a96023415a84bd0602184c24f85ef0d061a3c20b8269049609dc022805500d6113414e850b019e1f642b38c6d0179005e00180650df601cc00880170072017200bc01700cb0194001807300220e24027806f001232fa037c00b054e0196001807300220194066810a80cb002c0018073002200b4027832b06d229344da89371202158c07b81dd04c6027c4de402d80061b7c31885f10d1608fc74085ab13ee215425284a105fe27a4511804b16fa176c0d5801d08562bac6b0400b800601cc008800b0df600b401c805d07120faa02ec23f00b639744978b23018500b6001800b0df601cc008802d00b708fc72e804386d202ca016c00b0296002c00bc0030df601cc008823f1cba005c4978ddd0185005e0398011160210b403e400b80160036067800300e600440668d888017002c001807300220034135838904c21d8c0e3400d8016000c0398011006600ec01185ab0d1617c431889f71d02129425082fd05fe215441789e91446012c5be85db03560acc00e842b0b4235840c486c50e0e075c03e83690a2205b400b800c804702cc13083730ec624da00bc0e71201002e00180730022002c00483e3197d002e0168003002e08fc01d866b0a2603ec0058ccf080e10641a386c70d96177442a885f10ba216451187870f0a21ec06a83091972337c62b808c8017005c001802d01f608fc039801106d2008c027800a805b000c03980110c6e18c4021802d1369010e0018073002e18c431b862f047e004407d800b8016339c49b400b8016025c1a3403f8a3a05841318936802f005c0138900802f000c0398011002e006c195800300e600441c4803f0045006e31b80c6802f000c039801104d600fc00b8023003609ac0018073002200fc00b832b004708fc01d800300e6004433585ab0d1617c45ff89f7094a128442a82fd05fe20bc4f48a2316fa012c2ed81ab0566007421585a11ac20624362870703ae01f4286816d0012003200ec80b101e0a2c12f87030b4a339200bc00300e6004431880170037002c48040178c620402006c40307f605ec1e04007849a1072001c00d003a005c0018007003603d40ee85670cce1ca444f87c1031a058c4fc834500fa0cbc07c8115045a0e1a00fc1450705004e4f88a6b165d0036006814b0039003600f80030026003447c88e901fa281a006c01300060034019892e801b00340014013800600fc00e8007002623a407e863f04261bd2009c0170006008c03e80fd0025008e07f801d000e159c00b80030e020cc43338b8b15ee224c44c822f13d202bc42c8023116e010c2f8863109e60abc304402384fa03fc00c8af6803f005c001803f01fa02dc011801f04fa23a201fc37506e623a2011c01f02ee04b200ec01d000603f451f401d8006007409e89b51202000c07e8bd5197d007601f80170006006c00e80030472311400b81f313c6041c003802304b61ccc0c18543025e0454012caf700f9007600e8024805b002c497402583e6278c0838113058201e404c83690241002e1b9800a803b041c0f98b6f13c6008c14380610e66150c00e40218126228a00dc017000603f4070400f801e24ba00bc0070036008401280170c6e19ac11f83ff069e03244804025803613ec00189e3020e0e4c0a081188043) (ReplayFast.packedGroup 5 0x55c014400b9b6624da003c003005200440028003000e10244bf800b131e199c007863116fa27ac060400f8022010c4bf400b816e05d43b1829f1b42085c155822104b600542024007800a006c007800d0006006446f803b004a24dc31b8239003e001c0a4885510b221ec56c800b0a2203a2003c01f0be200140088019136a003c0108025126e08e431b8003001a0da446f8659002e01f429387070662001c28889bd097e067442a83470c1e03ac20b83b0800f196c33485f1047218dc01d8011001a000c01380e90d5a1f3c42a82751a62385c003860e804f000c34585f10c6e00345288eaf0061005e05b80d9002e0a8417440218032237c00680030042009449b86370472007c0a4885510b221ec56c85cd01d1007e0088019003d00961b48011021d00862a88005002200644da8003001a196423b865b05461c142ce8539002e01f419880d10022007e02189b4802f036400b40198296003400186fb07be001400083690076199c00c871f1126226c44e89e91446219c42780b30be218c43458ae718ee2b6402586b307ba00f200cc01f00061a2c31886fb003233946f488a4803f003402180008033000c00686670df6171c6af4017816e008400c809d005a005c140825c803302dc0bf817b05520f0405581d5003e0972007c00f0032009a007c025001e240400888f906d200ac6d988e8801f00cc0128011001e00444da802b8286000a012c0430022007619588f8803300cc38e8011000a002404482210039004e4da80331201004600684cd0026006411c800300e60044017856301fe009428981dd1d3a027c3d68849114a0c241d9811d035e00ac1f8807c805700ec1da802b008d0096001807300220014012876301ca009a012c005005e03fc00684cd0026006411c800300e6004448080250162080a017c00d099a004c00c8239006a03ec57b800d006a144c2668013003218dc0028ccf0836106407d800300e600440708763131e237c11c8037007217cc381865b005e1b341a340399962092201bc07d066e003426680130032001401a80fb0a26000c039801101c21d8c46f83690c6e08e401d87050aa6337c74e882d0f5a229405d80d505e500d6001807300220014070876300262404195800300e6004400280e10ec6004c480817706d214cc03480350102057c19c806d044500d60098901001a000c092872510ea0ce468640319b0636fa009c00d006a00c401a8239001a158400186fb015a00dc31b866710b6029400984171126226443c88590b8a177402785ef01de23ec28e813901421a0c0b78444806f000c039801102ee00d4002823916020a9403e4035899a)) (q (ReplayFast.packedGroup 2 0xac00040078022002c0068001000600a4003801c8017000c0148369001e008c0058239002a000c01480111c86004a00ac00b000f08e41568006801700140018029007601cc003800d06d2008c3458631001e002c37d85671032157c03386671126226c44e804905ae2b9c5118867109e0f7405f400f8006) (ReplayFast.packedGroup 1 0xc0148011001a0014005800106d2001c4da80091506039428e8b2109f5001e003800b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296182 : (runProg 6 (evenMask 217) (s2296182,get4 s2296182 0) p2296182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h50 h56 h58 h64 h90 h91 h100 h122 h123 h124 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u154 := negOk (f:=f) (i:=154) (fun eq => h154 ((endpointIff z 25 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296182 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R u1 Z5 1),(R u1 Z5 1)⟩,Z800,Z1657,(R Z2537 u114 114)⟩,⟨⟨Z287,Z3831,Z287,Z287⟩,Z1003,(R u101 Z1937 101),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u26 Z460 26),Z3958,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1187,Z2205,(R u57 Z3112 57)⟩,⟨⟨(R Z651 u69 69),Z4086,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1489,Z2366,Z3333⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z853 65),(R u100 Z1751 100),Z2624⟩,⟨⟨(R u71 Z327 71),Z3880,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1054,(R u56 Z2025 56),(R u56 Z2862 56)⟩,⟨⟨Z500,Z3980,Z500,Z500⟩,Z1213,(R u124 Z2259 124),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z699,Z4119,Z699,Z699⟩,Z1546,Z2388,Z3412⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u50 (R u26 Z884 26) 50),(R u100 Z1858 100),Z2700⟩,⟨⟨Z360,Z3908,Z360,Z360⟩,Z1109,(R u121 Z2096 121),(R u57 Z2922 57)⟩,⟨⟨(R Z570 u28 28),Z4004,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u26 Z1296 26),Z2299,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z736 71),Z4148,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1582,Z2434,Z3458⟩⟩,⟨⟨⟨Z178,Z3784,Z178,Z178⟩,(R u91 Z954 91),(R u101 Z1899 101),(R u50 Z2758 50)⟩,⟨⟨(R u65 Z421 65),Z3936,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1146 7),Z2148,(R u57 Z3011 57)⟩,⟨⟨Z598,Z4058,Z598,Z598⟩,(R (R u91 Z1392 91) u123 123),Z2341,(R u124 Z3302 124)⟩,⟨Z774,Z1614,Z2481,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,Z805,(R u37 (R u1 Z1672 1) 37),(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R Z295 u69 69),Z3837,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1018,(R u101 Z1941 101),(R u56 Z2810 56)⟩,⟨⟨Z473,Z3964,Z473,Z473⟩,Z1194,(R Z2221 u123 123),(R u57 Z3124 57)⟩,⟨⟨(R Z673 u30 30),Z4090,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1497,Z2370,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u26 Z866 26),Z1765,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z332 71),Z3884,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1067,(R u100 Z2048 100),(R u56 Z2869 56)⟩,⟨⟨(R u91 Z529 91),Z3986,(R u91 Z529 91),(R u91 Z529 91)⟩,Z1225,(R u100 Z2264 100),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z704,Z4129,Z704,Z704⟩,Z1553,Z2401,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3759,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z915 u90 90) u114 114),(R u100 Z1868 100),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z365 71),Z3914,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1124,(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨Z576,Z4009,Z576,Z576⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u101 Z2313 101),Z3247⟩,⟨⟨(R u71 Z745 71),Z4161,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u91 Z1586 91),Z2440,Z3500⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3791,(R u100 Z182 100),(R u100 Z182 100)⟩,Z966,(R u37 Z1906 37),(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨Z436,Z3940,Z436,Z436⟩,(R u71 Z1161 71),(R Z2166 u122 122),(R u124 Z3097 124)⟩,⟨⟨Z605,Z4065,Z605,Z605⟩,(R u124 (R u91 Z1427 91) 124),Z2346,(R Z3314 u120 120)⟩,⟨Z778,(R (R Z1630 u30 30) u64 64),Z2485,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z814 1),(R u101 (R u65 Z1698 65) 101),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u7 Z312 7),Z3868,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1022,(R u37 (R u7 Z1971 7) 37),Z2821⟩,⟨⟨Z484,Z3969,Z484,Z484⟩,(R u56 Z1198 56),Z2230,(R u121 Z3138 121)⟩,⟨⟨(R Z678 u30 30),Z4100,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1529,Z2374,Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z875 26),Z1817,(R u56 (R u50 Z2648 50) 56)⟩,⟨⟨(R u7 Z337 7),Z3896,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1088,Z2064,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z541,Z3991,Z541,Z541⟩,(R u57 (R u26 Z1242 26) 57),(R u124 Z2268 124),(R Z3206 u122 122)⟩,⟨⟨(R u7 Z713 7),Z4133,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1562,Z2414,Z3436⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z938 u27 27),(R u37 (R Z1888 u5 5) 37),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z369 71),Z3922,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1128,Z2126,(R u121 Z2939 121)⟩,⟨⟨Z584,Z4016,Z584,Z584⟩,(R u91 Z1373 91),Z2329,(R Z3260 u123 123)⟩,⟨(R u71 Z751 71),(R u91 Z1591 91),Z2453,Z3509⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3806,(R u100 Z187 100),(R u100 Z187 100)⟩,Z986,(R u37 Z1910 37),(R u56 Z2769 56)⟩,⟨⟨(R u26 Z446 26),Z3946,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u71 Z1169 71),Z2170,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z628,Z4070,Z628,Z628⟩,Z1437,Z2351,Z3321⟩,⟨Z788,Z1642,(R u57 (R u50 Z2490 50) 57),Z3609⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3670,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z840 65),(R u50 Z1729 50),Z2615⟩,⟨⟨(R u71 Z319 71),Z3876,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1044 u5 5),(R u101 (R u71 Z1997 71) 101),(R Z2853 u120 120)⟩,⟨⟨(R Z491 u90 90),Z3973,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u56 Z1202 56),Z2253,(R u121 Z3149 121)⟩,⟨⟨Z683,Z4115,Z683,Z683⟩,Z1536,Z2382,Z3386⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u50 (R u26 Z879 26) 50),(R u100 Z1850 100),(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨(R u7 Z341 7),Z3900,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1102 u30 30),(R u57 Z2076 57),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z557,Z3998,Z557,Z557⟩,(R u121 (R u91 Z1276 91) 121),(R u37 Z2281 37),Z3211⟩,⟨⟨(R u7 Z722 7),Z4140,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1574 u27 27),Z2427,Z3446⟩⟩,⟨⟨⟨Z155,Z3778,Z155,Z155⟩,Z947,(R u101 Z1892 101),Z2753⟩,⟨⟨(R u1 Z395 1),Z3926,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1137 7),(R Z2141 u58 58),(R u121 Z2943 121)⟩,⟨⟨Z594,Z4054,Z594,Z594⟩,(R u91 Z1388 91),Z2335,Z3293⟩,⟨Z768,(R u91 Z1597 91),(R Z2460 u64 64),Z3519⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3827,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z995 u28 28),(R u101 Z1932 101),Z2773⟩,⟨⟨(R u26 Z454 26),Z3951,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1175 71),Z2193,Z3105⟩,⟨⟨Z644,Z4077,Z644,Z644⟩,Z1447,Z2358,Z3325⟩,⟨Z796,Z1653,(R u57 Z2503 57),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3618,(R u1 Z16 1),(R u1 Z16 1)⟩,Z801,Z1658,(R u50 Z2553 50)⟩,⟨⟨Z289,Z3832,Z289,Z289⟩,Z1011,(R u101 Z1938 101),Z2806⟩,⟨⟨Z462,Z3959,Z462,Z462⟩,(R u56 Z1189 56),(R Z2217 u123 123),(R u57 Z3116 57)⟩,⟨⟨Z652,Z4087,Z652,Z652⟩,Z1494,Z2367,Z3335⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z856 65),(R u100 Z1753 100),Z2633⟩,⟨⟨(R u71 Z328 71),Z3881,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1058,(R u56 Z2027 56),(R u56 Z2863 56)⟩,⟨⟨(R Z519 u27 27),Z3983,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1219,(R u100 Z2260 100),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z701,Z4122,Z701,Z701⟩,(R Z1547 u90 90),Z2389,Z3424⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,Z891,(R u100 Z1860 100),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z361 71),Z3909,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1112,(R u121 Z2100 121),(R u57 Z2923 57)⟩,⟨⟨(R Z571 u28 28),Z4006,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u101 Z2304 101),(R Z3235 u64 64)⟩,⟨⟨(R u71 Z739 71),Z4151,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1583,Z2435,Z3469⟩⟩,⟨⟨⟨Z179,Z3786,Z179,Z179⟩,Z956,(R u101 Z1901 101),(R u50 Z2760 50)⟩,⟨⟨(R u65 Z424 65),Z3937,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1148 7),Z2150,(R u57 Z3013 57)⟩,⟨⟨Z599,Z4060,Z599,Z599⟩,(R (R u91 Z1393 91) u123 123),Z2342,(R u124 Z3303 124)⟩,⟨Z775,(R (R Z1627 u28 28) u30 30),Z2482,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,Z808,(R u37 (R u1 Z1677 1) 37),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R Z296 u69 69),Z3854,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1019,Z1957,(R u56 Z2811 56)⟩,⟨⟨Z477,Z3965,Z477,Z477⟩,(R u56 Z1195 56),Z2223,(R u121 Z3132 121)⟩,⟨⟨Z674,Z4093,Z674,Z674⟩,Z1498,Z2371,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 Z868 50),(R Z1787 u36 36),(R Z2645 u123 123)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3885,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1072 u69 69),(R u100 Z2050 100),(R u56 Z2871 56)⟩,⟨⟨(R u91 Z531 91),Z3988,(R u91 Z531 91),(R u91 Z531 91)⟩,(R Z1232 u120 120),(R u124 Z2265 124),Z3198⟩,⟨⟨Z705,Z4130,Z705,Z705⟩,Z1555,Z2404,Z3432⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3760,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z917,(R u100 Z1869 100),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z366 71),Z3918,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1125,Z2112,(R u57 Z2927 57)⟩,⟨⟨Z577,Z4010,Z577,Z577⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u101 Z2317 101),Z3251⟩,⟨⟨(R u71 Z746 71),Z4167,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1588,Z2444,Z3501⟩⟩,⟨⟨⟨Z184,Z3792,Z184,Z184⟩,Z970,(R u37 Z1907 37),(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨Z440,Z3941,Z440,Z440⟩,(R u71 Z1163 71),(R Z2167 u122 122),(R u124 Z3098 124)⟩,⟨⟨Z609,Z4066,Z609,Z609⟩,(R u91 Z1428 91),Z2347,Z3317⟩,⟨Z780,(R (R Z1631 u28 28) u64 64),Z2486,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z817 1),(R u101 (R u65 Z1703 65) 101),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u7 Z314 7),Z3873,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1023,(R u37 (R u7 Z1973 7) 37),Z2824⟩,⟨⟨(R Z487 u90 90),Z3970,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1199,Z2236,(R u121 Z3142 121)⟩,⟨⟨Z679,Z4101,Z679,Z679⟩,Z1530,Z2375,Z3382⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,Z876,(R u100 Z1845 100),(R u50 Z2651 50)⟩,⟨⟨(R u7 Z338 7),Z3897,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1097 u30 30),(R u57 Z2067 57),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z546,Z3992,Z546,Z546⟩,(R u57 (R u26 Z1244 26) 57),(R u124 (R u100 Z2269 100) 124),(R Z3207 u122 122)⟩,⟨⟨(R u7 Z714 7),Z4135,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1563,Z2415,Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3764,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z943 u27 27),(R u101 Z1889 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z370 71),Z3923,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1129,Z2135,(R u121 Z2940 121)⟩,⟨⟨Z585,Z4050,Z585,Z585⟩,(R u91 Z1375 91),Z2330,(R Z3262 u123 123)⟩,⟨Z758,(R u91 Z1592 91),(R Z2456 u64 64),Z3510⟩⟩,⟨⟨⟨Z188,Z3809,Z188,Z188⟩,(R Z991 u28 28),(R u37 Z1911 37),(R u50 Z2770 50)⟩,⟨⟨(R u26 Z450 26),Z3947,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u71 Z1171 71),Z2172,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z629,Z4071,Z629,Z629⟩,(R u124 Z1438 124),Z2353,Z3322⟩,⟨Z790,Z1648,(R u57 (R u50 Z2493 50) 57),Z3610⟩⟩⟩,⟨⟨⟨⟨Z35,Z3689,Z35,Z35⟩,(R u65 Z843 65),(R u50 Z1732 50),Z2616⟩,⟨⟨(R u71 Z320 71),Z3877,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1999 71) 101),(R Z2855 u120 120)⟩,⟨⟨(R Z492 u90 90),Z3975,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1203,(R u124 Z2255 124),(R u121 Z3150 121)⟩,⟨⟨Z685,Z4116,Z685,Z685⟩,Z1540,Z2383,Z3388⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u50 Z880 50),(R u100 Z1853 100),(R u124 Z2682 124)⟩,⟨⟨(R u7 Z342 7),Z3901,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1103,(R u57 Z2080 57),(R u57 Z2919 57)⟩,⟨⟨Z559,Z4001,Z559,Z559⟩,(R u121 (R u91 Z1277 91) 121),(R u37 Z2284 37),Z3231⟩,⟨⟨(R u7 Z723 7),Z4142,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1579 u27 27),Z2430,Z3449⟩⟩,⟨⟨⟨Z158,Z3780,Z158,Z158⟩,(R u91 Z948 91),(R u101 Z1895 101),(R u56 (R u50 Z2754 50) 56)⟩,⟨⟨(R u1 Z396 1),Z3929,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1139 7),(R Z2142 u58 58),(R u121 Z2944 121)⟩,⟨⟨Z595,Z4055,Z595,Z595⟩,(R (R u91 Z1389 91) u123 123),Z2336,Z3294⟩,⟨Z770,(R u91 Z1598 91),(R Z2461 u64 64),Z3521⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3828,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z996 u28 28),(R u101 Z1933 101),Z2788⟩,⟨⟨(R u26 Z456 26),Z3952,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1177,Z2194,(R u57 Z3106 57)⟩,⟨⟨(R Z646 u69 69),Z4078,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1469 u30 30),Z2361,Z3326⟩,⟨Z797,Z1654,(R u121 Z2525 121),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3619,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z802,Z1659,(R u50 Z2557 50)⟩,⟨⟨Z290,Z3833,Z290,Z290⟩,Z1012,(R u101 Z1939 101),(R u56 Z2807 56)⟩,⟨⟨Z467,Z3960,Z467,Z467⟩,(R u56 Z1191 56),(R Z2219 u123 123),(R u57 Z3117 57)⟩,⟨⟨Z663,Z4088,Z663,Z663⟩,Z1495,Z2368,Z3337⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,Z859,Z1756,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z330 71),Z3882,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1060,(R u56 Z2031 56),(R u56 Z2865 56)⟩,⟨⟨(R u91 Z522 91),Z3984,(R u91 Z522 91),(R u91 Z522 91)⟩,Z1220,(R u124 Z2261 124),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z702,Z4123,Z702,Z702⟩,(R Z1548 u90 90),Z2392,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3757,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z902,(R u100 Z1865 100),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z362 71),Z3910,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1115,(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨⟨(R Z572 u28 28),Z4007,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u101 Z2310 101),(R Z3236 u64 64)⟩,⟨⟨(R u71 Z740 71),Z4152,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u91 Z1584 91),Z2436,Z3471⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3787,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u91 Z958 91),(R u101 (R Z1904 u69 69) 101),Z2762⟩,⟨⟨(R u65 Z428 65),Z3938,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1149 7),Z2152,(R u124 Z3095 124)⟩,⟨⟨Z602,Z4063,Z602,Z602⟩,(R u91 Z1425 91),Z2343,Z3306⟩,⟨Z776,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2483,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,Z809,(R u37 (R u1 Z1678 1) 37),(R u50 Z2564 50)⟩,⟨⟨(R u7 Z304 7),Z3861,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1020,Z1958,(R u56 Z2813 56)⟩,⟨⟨Z479,Z3966,Z479,Z479⟩,Z1196,Z2224,(R u121 Z3136 121)⟩,⟨⟨(R Z675 u30 30),Z4094,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1499,Z2372,Z3372⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z869 26),(R Z1788 u36 36),(R Z2646 u123 123)⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,(R Z1075 u69 69),(R u100 Z2055 100),(R u56 Z2875 56)⟩,⟨⟨(R u91 Z535 91),Z3989,(R u91 Z535 91),(R u91 Z535 91)⟩,(R Z1233 u120 120),(R u124 (R u100 Z2266 100) 124),Z3199⟩,⟨⟨(R u7 Z707 7),Z4131,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1556,Z2409,Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3761,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z921,(R u100 Z1870 100),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z367 71),Z3920,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1126,Z2117,(R u57 Z2928 57)⟩,⟨⟨Z578,Z4012,Z578,Z578⟩,(R u91 Z1369 91),(R u101 Z2320 101),(R Z3258 u123 123)⟩,⟨(R u71 Z748 71),Z1589,Z2446,Z3505⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3801,(R u100 Z185 100),(R u100 Z185 100)⟩,Z971,(R u37 Z1908 37),(R u56 Z2767 56)⟩,⟨⟨(R u26 Z443 26),Z3944,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u71 Z1165 71),(R Z2168 u122 122),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R Z621 u5 5),Z4068,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u124 (R u91 Z1429 91) 124),Z2348,Z3318⟩,⟨Z785,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2487,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z821 1),(R u101 (R u65 Z1704 65) 101),Z2594⟩,⟨⟨(R u7 Z316 7),Z3874,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1025,(R u37 (R u7 Z1974 7) 37),Z2847⟩,⟨⟨(R Z489 u90 90),Z3971,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u56 Z1200 56),(R u100 Z2251 100),(R u121 Z3143 121)⟩,⟨⟨Z680,Z4102,Z680,Z680⟩,Z1534,Z2376,Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u50 Z877 50),(R u100 Z1847 100),(R u56 Z2654 56)⟩,⟨⟨(R u7 Z339 7),Z3898,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1098 u30 30),(R u57 Z2070 57),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z547,Z3994,Z547,Z547⟩,(R u57 (R u26 Z1245 26) 57),Z2276,(R Z3209 u122 122)⟩,⟨⟨(R u7 Z719 7),Z4138,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1568,Z2418,Z3439⟩⟩,⟨⟨⟨Z141,Z3775,Z141,Z141⟩,Z944,(R u101 Z1890 101),(R u101 Z2745 101)⟩,⟨⟨Z386,Z3924,Z386,Z386⟩,(R u7 Z1132 7),(R Z2138 u58 58),(R u121 Z2941 121)⟩,⟨⟨Z586,Z4051,Z586,Z586⟩,(R u91 Z1378 91),Z2332,(R Z3263 u123 123)⟩,⟨Z761,Z1594,(R Z2458 u64 64),Z3512⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,(R Z992 u28 28),(R u37 Z1912 37),(R u50 Z2771 50)⟩,⟨⟨(R u26 Z452 26),Z3949,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1172 71),Z2183,(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨Z631,Z4072,Z631,Z631⟩,(R u124 Z1439 124),Z2354,Z3323⟩,⟨Z791,Z1651,(R u57 (R u50 Z2497 50) 57),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3691,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z847 65),(R Z1734 u36 36),Z2618⟩,⟨⟨(R u71 Z321 71),Z3878,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1049 u5 5),(R u101 (R u71 Z2000 71) 101),(R Z2856 u120 120)⟩,⟨⟨Z493,Z3978,Z493,Z493⟩,Z1209,(R u124 (R u100 Z2257 100) 124),Z3158⟩,⟨⟨Z689,Z4117,Z689,Z689⟩,Z1541,Z2385,Z3390⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3742,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u26 Z881 26),(R u100 Z1854 100),(R u100 Z2683 100)⟩,⟨⟨(R u7 Z343 7),Z3902,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1105,Z2086,(R u57 Z2920 57)⟩,⟨⟨(R Z567 u28 28),Z4002,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1279 121),(R u37 Z2285 37),(R Z3232 u64 64)⟩,⟨⟨(R u7 Z725 7),Z4145,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u91 Z1580 91),Z2432,Z3451⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3782,(R Z163 u36 36),(R Z163 u36 36)⟩,Z950,(R u101 Z1896 101),(R u56 Z2755 56)⟩,⟨⟨(R u65 Z415 65),Z3930,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1141 7),(R Z2143 u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z596,Z4056,Z596,Z596⟩,(R (R u91 Z1390 91) u123 123),Z2339,(R u124 Z3296 124)⟩,⟨Z771,Z1603,Z2469,Z3524⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3829,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1000,(R u101 Z1934 101),Z2799⟩,⟨⟨(R u26 Z457 26),Z3953,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1182,Z2197,(R u57 Z3110 57)⟩,⟨⟨(R Z647 u69 69),Z4082,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1470 u30 30),Z2362,Z3327⟩,⟨Z798,Z1655,(R u121 Z2529 121),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,Z803,(R u37 (R u1 Z1666 1) 37),(R u50 Z2560 50)⟩,⟨⟨Z293,Z3835,Z293,Z293⟩,Z1017,(R u101 Z1940 101),(R u56 Z2808 56)⟩,⟨⟨Z470,Z3961,Z470,Z470⟩,Z1193,(R Z2220 u123 123),(R u57 Z3118 57)⟩,⟨⟨Z665,Z4089,Z665,Z665⟩,Z1496,Z2369,Z3339⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R u1 Z41 1),(R u1 Z41 1)⟩,Z864,(R Z1763 u114 114),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z331 71),Z3883,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1064,(R Z2033 u36 36),(R u56 Z2866 56)⟩,⟨⟨(R u91 Z525 91),Z3985,(R u91 Z525 91),(R u91 Z525 91)⟩,Z1222,(R u124 (R u100 Z2263 100) 124),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z703,Z4128,Z703,Z703⟩,(R Z1549 u90 90),Z2394,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3758,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z914 u90 90) u114 114),(R u100 Z1866 100),Z2722⟩,⟨⟨(R u71 Z363 71),Z3913,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1123,(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨⟨Z575,Z4008,Z575,Z575⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3246⟩,⟨⟨(R u71 Z742 71),Z4160,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u91 Z1585 91),Z2437,Z3472⟩⟩,⟨⟨⟨Z181,Z3789,Z181,Z181⟩,(R u91 Z961 91),Z1905,(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨(R u65 Z431 65),Z3939,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1158 71),(R Z2164 u122 122),(R u124 Z3096 124)⟩,⟨⟨Z603,Z4064,Z603,Z603⟩,(R u91 Z1426 91),Z2345,(R u124 Z3309 124)⟩,⟨Z777,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2484,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,Z811,(R u101 (R u65 Z1692 65) 101),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u7 Z305 7),Z3866,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1021,(R u37 (R u7 Z1962 7) 37),(R u56 Z2815 56)⟩,⟨⟨Z481,Z3967,Z481,Z481⟩,(R u56 Z1197 56),Z2227,(R u121 Z3137 121)⟩,⟨⟨(R Z676 u30 30),Z4099,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1528,Z2373,Z3373⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u50 (R u26 Z873 26) 50),(R u100 Z1799 100),Z2647⟩,⟨⟨(R u7 Z336 7),Z3895,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1076,(R Z2061 u120 120),(R u56 Z2878 56)⟩,⟨⟨(R u91 Z538 91),Z3990,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1235,(R u100 Z2267 100),(R Z3205 u122 122)⟩,⟨⟨(R u7 Z710 7),Z4132,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1557,Z2411,Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3762,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z924,(R u37 Z1875 37),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z368 71),Z3921,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1127,Z2122,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z581,Z4015,Z581,Z581⟩,(R u91 Z1372 91),Z2325,(R Z3259 u123 123)⟩,⟨(R u71 Z749 71),(R u91 Z1590 91),Z2450,Z3508⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3803,(R u100 Z186 100),(R u100 Z186 100)⟩,Z976,(R u37 Z1909 37),(R u56 Z2768 56)⟩,⟨⟨Z444,Z3945,Z444,Z444⟩,(R u71 Z1167 71),(R Z2169 u122 122),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R Z625 u5 5),Z4069,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u124 (R u91 Z1430 91) 124),Z2349,Z3319⟩,⟨Z787,Z1641,Z2488,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3666,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z823 1),Z1712,Z2613⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3875,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1027,(R u101 (R u71 Z1988 71) 101),Z2850⟩,⟨⟨(R Z490 u90 90),Z3972,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u56 Z1201 56),(R u124 Z2252 124),(R u121 Z3144 121)⟩,⟨⟨Z682,Z4114,Z682,Z682⟩,Z1535,Z2377,Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z878 26),(R u100 Z1848 100),(R u56 (R u50 Z2660 50) 56)⟩,⟨⟨(R u7 Z340 7),Z3899,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1100 u30 30),(R u57 Z2074 57),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z548,Z3997,Z548,Z548⟩,(R u121 (R u91 Z1274 91) 121),(R u37 Z2278 37),(R Z3210 u122 122)⟩,⟨⟨(R u7 Z720 7),Z4139,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1569,Z2420,Z3443⟩⟩,⟨⟨⟨Z152,Z3776,Z152,Z152⟩,(R u91 Z945 91),(R u101 Z1891 101),Z2748⟩,⟨⟨(R u1 Z392 1),Z3925,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1135 7),(R Z2140 u58 58),(R u121 Z2942 121)⟩,⟨⟨Z593,Z4052,Z593,Z593⟩,(R u91 Z1381 91),Z2333,(R u124 Z3291 124)⟩,⟨Z764,Z1595,(R Z2459 u64 64),Z3515⟩⟩,⟨⟨⟨Z261,Z3826,Z261,Z261⟩,Z993,(R u37 Z1913 37),(R u50 Z2772 50)⟩,⟨⟨Z453,Z3950,Z453,Z453⟩,(R u71 Z1174 71),Z2191,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨Z635,Z4074,Z635,Z635⟩,(R u124 Z1440 124),Z2356,Z3324⟩,⟨Z795,Z1652,(R u57 Z2499 57),Z3612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3696,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z849 65),(R u100 Z1749 100),Z2619⟩,⟨⟨(R u71 Z322 71),Z3879,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1051,Z2011,(R Z2857 u120 120)⟩,⟨⟨Z497,Z3979,Z497,Z497⟩,Z1210,(R u100 Z2258 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z690,Z4118,Z690,Z690⟩,Z1542,Z2386,Z3397⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u50 (R u26 Z882 26) 50),(R u100 Z1856 100),(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨(R u7 Z344 7),Z3907,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1107,(R u121 Z2093 121),(R u57 Z2921 57)⟩,⟨⟨(R Z569 u28 28),Z4003,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u121 Z1280 121),(R u37 Z2291 37),(R Z3233 u64 64)⟩,⟨⟨(R u71 Z733 71),Z4146,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1581,Z2433,Z3452⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3783,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u91 Z952 91),(R u101 Z1898 101),(R u56 Z2757 56)⟩,⟨⟨(R u65 Z418 65),Z3935,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1143 7),Z2145,(R u57 Z3010 57)⟩,⟨⟨Z597,Z4057,Z597,Z597⟩,(R (R u91 Z1391 91) u123 123),Z2340,(R u124 Z3297 124)⟩,⟨Z772,Z1606,Z2475,Z3528⟩⟩,⟨⟨⟨Z285,Z3830,Z285,Z285⟩,Z1001,(R u101 Z1936 101),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R u26 Z459 26),Z3955,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u56 Z1186 56),Z2198,(R u57 Z3111 57)⟩,⟨⟨(R Z649 u69 69),Z4085,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1472 u30 30),Z2365,Z3328⟩,⟨Z799,Z1656,(R u121 Z2532 121),Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296182 ok2296182)
