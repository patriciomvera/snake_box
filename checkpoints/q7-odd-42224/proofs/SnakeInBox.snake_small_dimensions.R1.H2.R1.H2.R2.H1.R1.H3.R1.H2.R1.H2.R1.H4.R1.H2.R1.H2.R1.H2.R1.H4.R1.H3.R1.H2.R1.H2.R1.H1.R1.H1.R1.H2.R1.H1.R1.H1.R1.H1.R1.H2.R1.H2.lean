import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2450808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033491552) (lf 57349) (lf 57349)) (lf 56627600613411) (lf 6107603027) (lf 25233924214)) (node (node (lf 9731940485) (lf 15435874356) (lf 9731940485) (lf 9731940485)) (lf 16040468655) (lf 1810525) (lf 3260687)) (node (node (lf 10256632915856606773254) (lf 125358553464916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 516155) (lf 15504023779) (lf 3506497)) (node (lf 10805829783) (lf 110514274869385) (lf 8389501029) (lf 3539303))) (node (node (node (lf 1089541) (lf 109961363914776) (lf 1089541) (lf 1089541)) (lf 127005338427555) (lf 1531274456545656852) (lf 2072701)) (node (node (lf 1433735) (lf 13087752250) (lf 1433735) (lf 1433735)) (lf 3959840803) (lf 139103053766869) (lf 3522841)) (node (lf 1261021641035644936) (lf 565315) (lf 1062977070778040516) (lf 3539273)) (node (lf 2214830097) (lf 1794255) (lf 7449960495) (lf 3473779))) (node (node (node (lf 319495) (lf 10469629980) (lf 319495) (lf 319495)) (lf 128104447402121) (lf 1108007568218308758) (lf 1720442135784439870)) (node (node (lf 14027071633) (lf 14228676692) (lf 14027071633) (lf 14027071633)) (lf 101717107859607) (lf 1826911) (lf 3326247)) (node (lf 50031738707987) (lf 97926090784102505085681668) (lf 9076843046387410583718) (lf 3539285)) (node (lf 2617548835) (lf 14832771277) (lf 1007735) (lf 3506557))) (node (node (node (lf 40134926082057) (lf 116559507521576) (lf 40134926082057) (lf 40134926082057)) (lf 129205167022243) (lf 136903762026649) (lf 3326211)) (node (node (lf 15944596496389) (lf 126457259802696) (lf 15944596496389) (lf 15944596496389)) (lf 94905178124557991190806554) (lf 1585320401323032608) (lf 3359031)) (node (lf 121506572230797) (lf 8412670172895966150788) (lf 1117020815994978472) (lf 3408225)) (node (lf 55528088969221) (lf 1712209) (lf 991351) (lf 1105972)))) (node (node (node (node (lf 548883) (lf 15436144742) (lf 548883) (lf 548883)) (lf 30239724199971) (lf 14295916691) (lf 141303956185273)) (node (node (lf 13758472325) (lf 12214362166) (lf 13758472325) (lf 13758472325)) (lf 12819226791) (lf 68725718605909) (lf 3391763)) (node (node (lf 100615985504407) (lf 125359358771296) (lf 100615985504407) (lf 100615985504407)) (lf 4228341815) (lf 15504007331) (lf 3195205)) (node (lf 12819095707) (lf 8560262142083443769540) (lf 13429788191944845590604) (lf 3195245))) (node (node (node (lf 4630683653) (lf 123155503644696) (lf 4630683653) (lf 4630683653)) (lf 8486285992611741450374) (lf 118761551708356) (lf 17181941996)) (node (node (lf 927837191354318982) (lf 116560715481146) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557072917) (lf 123709890928797) (lf 3211553)) (node (lf 119307817394327) (lf 1614019) (lf 1062977070777794724) (lf 3260747)) (node (lf 6509830169) (lf 1925339) (lf 7449960551) (lf 3424633))) (node (node (node (lf 1368199) (lf 125354795368476) (lf 1368199) (lf 1368199)) (lf 8560118005452542083208) (lf 14564368537) (lf 17249042680)) (node (node (lf 1543675923) (lf 15302418532) (lf 1543675923) (lf 1543675923)) (lf 1107989974287310998) (lf 12913153249393756454942) (lf 3457321)) (node (lf 120409073885339) (lf 112713432342661) (lf 128108608659657) (lf 3178845)) (node (lf 11476967587) (lf 15906611405) (lf 1007715) (lf 3408255))) (node (node (node (lf 92918464454789) (lf 136350717116456) (lf 92918464454789) (lf 92918464454789)) (lf 15906250917) (lf 136903761928345) (lf 3482023)) (node (node (lf 46730922074117) (lf 14228774996) (lf 46730922074117) (lf 46730922074117)) (lf 12752216218) (lf 141302345474265) (lf 3506487)) (node (lf 120956816408716) (lf 15503794375) (lf 7449960547) (lf 3514795)) (node (lf 10773348927598900822020) (lf 53331750395921) (lf 974903) (lf 12483354682)))) (node (node (node (node (lf 1335429) (lf 16912539772) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 1744981) (lf 1153058410315055288)) (node (node (lf 647185) (lf 13893025846) (lf 647185) (lf 647185)) (lf 11879653521) (lf 53332555767837) (lf 3211543)) (node (node (lf 12282224791) (lf 126459138850916) (lf 12282224791) (lf 12282224791)) (lf 4228309023) (lf 59930162520101) (lf 3227975)) (node (lf 14966841503) (lf 8560262142083443769480) (lf 139104127590605) (lf 3408241))) (node (node (node (lf 13221568645) (lf 138548666662936) (lf 13221568645) (lf 13221568645)) (lf 162730472685604) (lf 14967054535) (lf 8255299679)) (node (node (lf 5436088337) (lf 136351925076026) (lf 5436088337) (lf 5436088337)) (lf 65424633159703) (lf 139103053717709) (lf 3178789)) (node (lf 119309428007049) (lf 1613893) (lf 13208400238163494748198) (lf 3211601)) (node (lf 123705863954589) (lf 6241787981) (lf 131407344681134) (lf 3539321))) (node (node (node (lf 22541129293829) (lf 11274715176) (lf 22541129293829) (lf 22541129293829)) (lf 1342104577880973346) (lf 16711885001) (lf 3162371)) (node (node (lf 82814444134824463330082835) (lf 16644595832) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101717107875993) (lf 1008928926708908190) (lf 3309867)) (node (lf 981886983952621714) (lf 125908377247941) (lf 128108608430249) (lf 3342685)) (node (lf 15235113123) (lf 663631) (lf 811059) (lf 3539327))) (node (node (node (lf 110512261111941) (lf 548916) (lf 110512261111941) (lf 110512261111941)) (lf 129754184630412) (lf 104576584825608357357961242) (lf 3178761)) (node (node (lf 83417800140907063963435012) (lf 15302516836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 483357) (lf 9445746397716005126304) (lf 3195197)) (node (lf 4228128799) (lf 40136939708425) (lf 15906726059) (lf 3424613)) (node (lf 11342749829) (lf 6510223377) (lf 16712130743) (lf 13422362631)))) (node (node (node (node (lf 1335443) (lf 100065759117336) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 1531274456545771588) (lf 8389615707)) (node (node (lf 1302673) (lf 126456051843126) (lf 1302673) (lf 1302673)) (lf 3557187603) (lf 105181121531399715726917660) (lf 3408153)) (node (node (lf 18143619768329) (lf 138553901154406) (lf 18143619768329) (lf 18143619768329)) (lf 105015575691422) (lf 1603340847750594596) (lf 3408201)) (node (lf 6509830175) (lf 12175328519692063703106) (lf 1135037413930598604) (lf 3506545))) (node (node (node (lf 882795696314450053) (lf 102265050841116) (lf 882795696314450053) (lf 882795696314450053)) (lf 101716168335525) (lf 999917878626533526) (lf 7986733119)) (node (node (lf 10805715081) (lf 1695811) (lf 10805715081) (lf 10805715081)) (lf 11437512780695877238806) (lf 9298167940976811344076) (lf 3211559)) (node (lf 972878684850667656) (lf 46734143692805) (lf 131407143526567) (lf 3391829)) (node (lf 123705863938193) (lf 5167947789) (lf 24696963180) (lf 3391869))) (node (node (node (lf 40134925950981) (lf 13087604776) (lf 40134925950981) (lf 40134925950981)) (lf 15771984035) (lf 136904298930389) (lf 3252619)) (node (node (lf 29138736029715) (lf 13893173320) (lf 29138736029715) (lf 29138736029715)) (lf 101717040758936) (lf 53332689952801) (lf 3424565)) (node (lf 6241361941) (lf 8412670172896167502018) (lf 136904835670185) (lf 3277151)) (node (lf 55528088969251) (lf 1712335) (lf 2023635) (lf 10470088732))) (node (node (node (lf 7379454313395251101828) (lf 1695796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468967) (lf 14967070931) (lf 3195149)) (node (node (lf 30238247673875) (lf 16644694136) (lf 30238247673875) (lf 30238247673875)) (lf 1024029) (lf 7181475939) (lf 3375425)) (node (lf 4228112407) (lf 1477220814650114056) (lf 1071986469458690218) (lf 3359079)) (node (lf 1026913085091496068) (lf 123709085524113) (lf 2039929) (lf 1695879))))) (node (node (node (node (node (lf 155653) (lf 15301640199) (lf 155653) (lf 155653)) (lf 30239724216359) (lf 5704933395) (lf 3080313)) (node (node (lf 10537279629) (lf 16643981364) (lf 10537279629) (lf 10537279629)) (lf 11745452199) (lf 53332555817045) (lf 3293455)) (node (node (lf 87421443301523) (lf 126458065109076) (lf 87421443301523) (lf 87421443301523)) (lf 516151) (lf 15772459235) (lf 3522881)) (node (lf 12819112095) (lf 119310502125705) (lf 7315693645) (lf 3359083))) (node (node (node (lf 1409359877) (lf 10201194520) (lf 1409359877) (lf 1409359877)) (lf 127005875298467) (lf 121510599237843) (lf 8389501021)) (node (node (lf 1433759) (lf 109963645616186) (lf 1433759) (lf 1433759)) (lf 3959840787) (lf 121510733455517) (lf 3522845)) (node (lf 1261025489527685128) (lf 581699) (lf 1062977070778040484) (lf 3162443)) (node (lf 6509830173) (lf 1925327) (lf 909415) (lf 3252619))) (node (node (node (lf 581639) (lf 13892812828) (lf 581639) (lf 581639)) (lf 6789194545579406164104) (lf 15101272277) (lf 1720442135247568958)) (node (node (lf 14027202705) (lf 15033172035) (lf 14027202705) (lf 14027202705)) (lf 105015642742935) (lf 6510338139) (lf 3375401)) (node (lf 102815008792731) (lf 97926681079912863791333380) (lf 9076870068535266164902) (lf 3359067)) (node (lf 2885984291) (lf 15906513101) (lf 974947) (lf 3539325))) (node (node (node (lf 79791760533807327459983364) (lf 123156577386536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11476967565) (lf 136904298930377) (lf 3350935)) (node (node (lf 29139004497941) (lf 136352864600136) (lf 29139004497941) (lf 29139004497941)) (lf 105015911211163) (lf 141302345490653) (lf 3408183)) (node (lf 87971467575436) (lf 1630279) (lf 1925227) (lf 3440993)) (node (lf 55528894275589) (lf 53331750395977) (lf 8121147495) (lf 12214255623)))) (node (node (node (node (lf 9518817198302440767492) (lf 16643981319) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137507) (lf 1794259) (lf 141303956054201)) (node (node (lf 13758603405) (lf 13087719478) (lf 13758603405) (lf 13758603405)) (lf 16040452263) (lf 51133398294557) (lf 3178773)) (node (node (lf 10671562903) (lf 126458870415456) (lf 10671562903) (lf 10671562903)) (lf 4228341807) (lf 15772442787) (lf 3227973)) (node (lf 14966579355) (lf 7969930299079227113608) (lf 139104127639781) (lf 3309933))) (node (node (node (lf 4630814725) (lf 125354526933016) (lf 4630814725) (lf 4630814725)) (lf 8486322024707295297670) (lf 120960574963908) (lf 17181941980)) (node (node (lf 1187857) (lf 123157785346106) (lf 1187857) (lf 1187857)) (lf 1387137825643986964) (lf 139103322218701) (lf 3244321)) (node (lf 101715094462601) (lf 1630403) (lf 1892455) (lf 3293515)) (node (lf 6509830161) (lf 1053962173398220994) (lf 7449960495) (lf 3449251))) (node (node (node (lf 1630343) (lf 126454307012636) (lf 1630343) (lf 1630343)) (lf 8560118009301034123400) (lf 15101272265) (lf 141304157634784)) (node (node (lf 3422724115) (lf 15435874371) (lf 3422724115) (lf 3422724115)) (lf 1107986675685179542) (lf 15101321435) (lf 3506473)) (node (lf 102815008776339) (lf 125908377215173) (lf 128108608659625) (lf 3195229)) (node (lf 15235063971) (lf 14832738445) (lf 1007699) (lf 3441023))) (node (node (node (lf 110510650499205) (lf 138549740404776) (lf 110510650499205) (lf 110510650499205)) (lf 15906152589) (lf 1794139) (lf 3514795)) (node (node (lf 46732801155093) (lf 15033172047) (lf 46732801155093) (lf 46732801155093)) (lf 12550750362) (lf 141302345441441) (lf 3522871)) (node (lf 120957017759884) (lf 8486430125394151096454) (lf 109412288176133265261609002) (lf 3539297)) (node (lf 10773348927599102173188) (lf 6510223433) (lf 7986798647) (lf 1597447)))) (node (node (node (node (lf 1597573) (lf 85772107743256) (lf 1597573) (lf 1597573)) (lf 88859811120685952352403462) (lf 51132995624981) (lf 1121531562716496056)) (node (node (lf 385055) (lf 116560447045686) (lf 385055) (lf 385055)) (lf 97318457376912) (lf 68725987057741) (lf 3227927)) (node (node (lf 6715326495144419672198) (lf 136354743648356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015911309487) (lf 55531981545509) (lf 3260743)) (node (lf 1318945) (lf 8560262142083443753096) (lf 16980484325) (lf 3441009))) (node (node (node (lf 11074117765) (lf 92369446043676) (lf 11074117765) (lf 11074117765)) (lf 1333088032240467976) (lf 14564253847) (lf 8255168575)) (node (node (lf 10035389081661512712200) (lf 138550948364346) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 11437260579116744491030) (lf 121510330736797) (lf 3195173)) (node (lf 828750302635278472) (lf 46734412161093) (lf 13208400242012120989734) (lf 3244369)) (node (lf 123705863954585) (lf 7315529805) (lf 131407076245678) (lf 3187075))) (node (node (node (lf 40133315338245) (lf 100066832859176) (lf 40133315338245) (lf 40133315338245)) (lf 1342130966160039970) (lf 14564270233) (lf 3187075)) (node (node (lf 10403111059) (lf 16912449603) (lf 10403111059) (lf 10403111059)) (lf 136901614297257) (lf 1843297) (lf 3457327)) (node (lf 1286173) (lf 117111747289221) (lf 136904835899593) (lf 3162463)) (node (lf 1017906985415508131) (lf 647239) (lf 679987) (lf 10200743943))) (node (node (node (lf 92919001391241) (lf 1597492) (lf 92919001391241) (lf 92919001391241)) (lf 129753781928076) (lf 14967087323) (lf 3211529)) (node (node (lf 83418980732527781374738436) (lf 15435874383) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1024059) (lf 9445746397715736690848) (lf 3277117)) (node (lf 6375612447) (lf 44535120437257) (lf 16040943843) (lf 3457381)) (node (lf 15369314469) (lf 101553310987325458780586000) (lf 2023655) (lf 13422878792)))) (node (node (node (node (lf 1597587) (lf 102264782405656) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 1531274456545771540) (lf 1007723)) (node (node (lf 1433745) (lf 136351656640566) (lf 1433745) (lf 1433745)) (lf 3959873587) (lf 105181121517887267174711324) (lf 3424537)) (node (node (lf 18143619751945) (lf 138555109113976) (lf 18143619751945) (lf 18143619751945)) (lf 516129) (lf 1603336999258325028) (lf 3424585)) (node (lf 18143888220177) (lf 1695949) (lf 1957999) (lf 3539313))) (node (node (node (lf 1105927) (lf 10469531676) (lf 1105927) (lf 1105927)) (lf 101716705222823) (lf 1108007568621060246) (lf 7449862207)) (node (node (lf 11879456905) (lf 1597519) (lf 11879456905) (lf 11879456905)) (lf 11437512784544503480342) (lf 8265136760400524181660) (lf 3227943)) (node (lf 7969822190145161576584) (lf 55530236715013) (lf 9076870068535266394310) (lf 3424597)) (node (lf 123705863905425) (lf 7315628109) (lf 202317522370640) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 109962437656616) (lf 22541666230281) (lf 22541666230281)) (lf 15772115115) (lf 123709622493337) (lf 3260675)) (node (node (lf 46730922074131) (lf 116561655005256) (lf 46730922074131) (lf 46730922074131)) (lf 136351858475176) (lf 1585320401457348688) (lf 3473717)) (node (lf 85837127537679366701088780) (lf 7822338331541218279556) (lf 1117020816129425576) (lf 3318163)) (node (lf 55528894275619) (lf 1695943) (lf 1859795) (lf 11274616839))) (node (node (node (lf 1155085) (lf 14227767348) (lf 1155085) (lf 1155085)) (lf 11142328850567594852390) (lf 14967070875) (lf 3162383)) (node (node (lf 30238650343447) (lf 16912449615) (lf 30238650343447) (lf 30238650343447)) (lf 1423205655862738972) (lf 6778806307) (lf 3408193)) (node (lf 6375596055) (lf 1477224663142154248) (lf 1941613) (lf 3408231)) (node (lf 1368103) (lf 1008921229322190992) (lf 25233924214) (lf 14227767303))))) (node (node (node (node (node (lf 286725) (lf 15301927012) (lf 286725) (lf 286725)) (lf 56628003282983) (lf 1745107) (lf 141303956299961)) (node (node (lf 10537246853) (lf 16912449588) (lf 10537246853) (lf 10537246853)) (lf 12819226795) (lf 68725987057755) (lf 3326223)) (node (node (lf 100615582834835) (lf 136353669906516) (lf 100615582834835) (lf 100615582834835)) (lf 516143) (lf 15369789603) (lf 3547567)) (node (lf 14966595743) (lf 128106595147913) (lf 8389501005) (lf 3391851))) (node (node (node (lf 2483101701) (lf 13892780056) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 990910679573217476) (lf 1711436586065690716)) (node (node (lf 1695903) (lf 12482895930) (lf 1695903) (lf 1695903)) (lf 3557187621) (lf 139103053766813) (lf 3359007)) (node (lf 1261025489527668744) (lf 680003) (lf 1044961022799544484) (lf 3195211)) (node (lf 2214797329) (lf 1794243) (lf 7449927727) (lf 3375481))) (node (node (node (lf 1122439) (lf 116558702215196) (lf 1122439) (lf 1122439)) (lf 8560118009301034123428) (lf 14564368585) (lf 1720439936224313406)) (node (node (lf 7674638256168252833928) (lf 15033983072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 855785096552431766) (lf 6510338079) (lf 3408169)) (node (lf 102814874558611) (lf 117111747322053) (lf 9076870067985174806694) (lf 3440987)) (node (lf 3422871587) (lf 14832738501) (lf 974931) (lf 3359103))) (node (node (node (lf 79791760605864921497911300) (lf 125355600674856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906201765) (lf 123709622395033) (lf 3416479)) (node (node (lf 46731190542357) (lf 138551887888456) (lf 46731190542357) (lf 46731190542357)) (lf 104466155389082) (lf 141302345490641) (lf 3424567)) (node (lf 120957017759898) (lf 12027628456416746422278) (lf 7449976939) (lf 3473761)) (node (lf 10773132748219717271556) (lf 5436448841) (lf 8121147447) (lf 12214919222)))) (node (node (node (node (lf 1106053) (lf 16644104312) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 1728659) (lf 1153058410315186392)) (node (node (lf 253969) (lf 109963377180726) (lf 253969) (lf 253969)) (lf 16040583343) (lf 53332555767885) (lf 3195157)) (node (node (lf 12282175639) (lf 136354475212896) (lf 12282175639) (lf 12282175639)) (lf 4228341791) (lf 8634112179769926238370) (lf 3162439)) (node (lf 12819095703) (lf 8560226109437932765320) (lf 15906726117) (lf 3285391))) (node (node (node (lf 9463472261) (lf 126454038577176) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 120960776315076) (lf 16980476124)) (node (node (lf 2214731785) (lf 125356808634426) (lf 2214731785) (lf 2214731785)) (lf 1499191) (lf 123709890863261) (lf 3277089)) (node (lf 119309428007063) (lf 1728707) (lf 13208400242012121219142) (lf 3342667)) (node (lf 87046200935750735069642768) (lf 1679437) (lf 7449927727) (lf 3473785))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 16711950553) (lf 17249042656)) (node (node (lf 3422740499) (lf 15436636262) (lf 3422740499) (lf 3422740499)) (lf 9076653869361651826838) (lf 15101321375) (lf 3522857)) (node (lf 120409073901723) (lf 117111478853765) (lf 136904835915977) (lf 3244381)) (node (lf 11476983971) (lf 8707854109071898083468) (lf 1007667) (lf 3473791))) (node (node (node (lf 92919001325701) (lf 12214255668) (lf 92919001325701) (lf 92919001325701)) (lf 96768433094796) (lf 6376104027) (lf 3547567)) (node (node (lf 46731190509573) (lf 15034081376) (lf 46731190509573) (lf 46731190509573)) (lf 104466155389082) (lf 8302034753247350751392) (lf 3359035)) (node (lf 2214846491) (lf 1646665) (lf 16040960235) (lf 3375461)) (node (lf 11342749859) (lf 53331750363153) (lf 16712130791) (lf 1105987)))) (node (node (node (node (lf 1204359) (lf 92369177608216) (lf 1204359) (lf 1204359)) (lf 100616656707747) (lf 46734814781461) (lf 1153058409375531192)) (node (node (lf 9961593105864873607174) (lf 123157516910646) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691421747) (lf 68725718556749) (lf 3277079)) (node (node (lf 1253401) (lf 138553766936676) (lf 1253401) (lf 1253401)) (lf 105015911309471) (lf 59930162274341) (lf 3342663)) (node (lf 2214846493) (lf 745549) (lf 15906676941) (lf 3457393))) (node (node (node (lf 13221601413) (lf 10469408796) (lf 13221601413) (lf 13221601413)) (lf 162730472685576) (lf 14161600663) (lf 7986864223)) (node (node (lf 9731940489) (lf 13422362691) (lf 9731940489) (lf 9731940489)) (lf 11437512784544503578662) (lf 139103053717661) (lf 3227941)) (node (lf 972865490711134344) (lf 55530505183301) (lf 131407277777095) (lf 3342673)) (node (lf 88521223381137) (lf 6241755205) (lf 7449976913) (lf 3219847))) (node (node (node (lf 22541666164741) (lf 102265856147496) (lf 22541666164741) (lf 22541666164741)) (lf 12550791339) (lf 16711884953) (lf 3195139)) (node (node (lf 14161240211) (lf 16913031292) (lf 14161240211) (lf 14161240211)) (lf 136901614297241) (lf 53332690051153) (lf 3375413)) (node (lf 2214830101) (lf 125907840311429) (lf 136904835899561) (lf 3211615)) (node (lf 1351717) (lf 778319) (lf 13651140118577370775602) (lf 10201653272))) (node (node (node (lf 110511187435657) (lf 13422362676) (lf 110511187435657) (lf 110511187435657)) (lf 129754184581260) (lf 14832853203) (lf 3227913)) (node (node (lf 1237015) (lf 15436734566) (lf 1237015) (lf 1237015)) (lf 434205) (lf 1859683) (lf 3326269)) (node (lf 2080595991) (lf 1477224663142154308) (lf 16040943787) (lf 3506533)) (node (lf 125905424130181) (lf 123709085556937) (lf 16577781943) (lf 1695751)))) (node (node (node (node (lf 1597603) (lf 10201096216) (lf 1597603) (lf 1597603)) (lf 127005875314855) (lf 1531270608053633044) (lf 1007707)) (node (node (lf 1695889) (lf 138550679928886) (lf 1695889) (lf 1695889)) (lf 3691405347) (lf 139103322218715) (lf 3473689)) (node (lf 10330320810210796666888) (lf 21475344416) (lf 13134568224772871192612) (lf 3457353)) (node (lf 2214830105) (lf 1794253) (lf 7449960551) (lf 3359091))) (node (node (node (lf 73735) (lf 13087506460) (lf 73735) (lf 73735)) (lf 101716168335497) (lf 1108004269683425430) (lf 1720442135784570974)) (node (node (lf 14026940553) (lf 1695939) (lf 14026940553) (lf 14026940553)) (lf 105015777091751) (lf 9298167940976811278492) (lf 3260711)) (node (lf 972878685320454280) (lf 55531042086981) (lf 9076870068535266394278) (lf 3473749)) (node (lf 1008894837821472912) (lf 7315496973) (lf 24696963152) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 11274936360) (lf 40133852274697) (lf 40133852274697)) (lf 102816082649251) (lf 136903762026697) (lf 3285391)) (node (node (lf 46731190509587) (lf 123158724870216) (lf 46731190509587) (lf 46731190509587)) (lf 136351858360472) (lf 1585320401457348640) (lf 3506485)) (node (lf 88521223397517) (lf 8412634141899923931268) (lf 1049465172316979368) (lf 3342687)) (node (lf 29139809902597) (lf 1827023) (lf 16510632146) (lf 11275395112))) (node (node (node (lf 1207006482650996740) (lf 15033172020) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 11879702695) (lf 14698569883) (lf 3211535)) (node (node (lf 84022336846697872777953286) (lf 16913129596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1564735) (lf 7181492323) (lf 3440961)) (node (lf 86441664369572614550798358) (lf 1477224663142137864) (lf 7315742821) (lf 3424615)) (node (lf 25841275035683) (lf 1008921229322158224) (lf 25233924214) (lf 14228185172))))) (node (node (node (node (node (lf 286739) (lf 15435874311) (lf 286739) (lf 286739)) (lf 56628540153895) (lf 14698586323) (lf 141303956185305)) (node (node (lf 112710479093893) (lf 102266795671606) (lf 112710479093893) (lf 112710479093893)) (lf 16040452267) (lf 53332555816989) (lf 3490065)) (node (node (lf 10268893331) (lf 138552693194836) (lf 10268893331) (lf 10268893331)) (lf 516127) (lf 15772475619) (lf 3178821)) (node (lf 10671579287) (lf 128106595131529) (lf 68726792429645) (lf 3178861))) (node (node (node (lf 4630585349) (lf 116558433779736) (lf 4630585349) (lf 4630585349)) (lf 6715398561535624495238) (lf 120960776315090) (lf 140754468831452)) (node (node (lf 1695919) (lf 13893058618) (lf 1695919) (lf 1695919)) (lf 3557187605) (lf 139103322218709) (lf 3178785)) (node (lf 101715631349911) (lf 811075) (lf 1062975421309026468) (lf 3244363)) (node (lf 53328528744465) (lf 1925315) (lf 909359) (lf 3408249))) (node (node (node (lf 1237127) (lf 123155772080156) (lf 1237127) (lf 1237127)) (lf 8560081976655523119240) (lf 16711885013) (lf 141304224751841)) (node (node (lf 1204243) (lf 15301640259) (lf 1204243) (lf 1204243)) (lf 1107989974287311014) (lf 6376087583) (lf 3424553)) (node (lf 120407060603027) (lf 125907840344261) (lf 136904835916005) (lf 3490139)) (node (lf 11208532131) (lf 15906480325) (lf 974899) (lf 3383707))) (node (node (node (lf 84122371432581) (lf 126455112319016) (lf 84122371432581) (lf 84122371432581)) (lf 15906201741) (lf 136904298930329) (lf 3449251)) (node (node (lf 29138736029701) (lf 14227767375) (lf 29138736029701) (lf 29138736029701)) (lf 12752216234) (lf 141302345490593) (lf 3473719)) (node (lf 990879889489084556) (lf 12027736546106338197510) (lf 7315742763) (lf 3490145)) (node (lf 10773348921001831055364) (lf 6510223437) (lf 974951) (lf 12482723847)))) (node (node (node (node (lf 1204357) (lf 16912449543) (lf 1204357) (lf 1204357)) (lf 88858040197222780681601030) (lf 14698569875) (lf 1153058410315186360)) (node (node (lf 385041) (lf 12214460470) (lf 385041) (lf 385041)) (lf 11879702697) (lf 68725987057749) (lf 3277077)) (node (node (lf 12282159251) (lf 138553498501216) (lf 12282159251) (lf 12282159251)) (lf 4228309039) (lf 1876069) (lf 3211591)) (node (lf 14966579351) (lf 8560262138234951729288) (lf 16980484331) (lf 3375473))) (node (node (node (lf 11074084997) (lf 136349643374616) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 14564352199) (lf 140754468831452)) (node (node (lf 5435957257) (lf 126456320278586) (lf 5435957257) (lf 5435957257)) (lf 34638307581975) (lf 139103322218653) (lf 3326241)) (node (lf 119309428072601) (lf 1859779) (lf 13208400242012121219110) (lf 3178833)) (node (lf 88521357631641) (lf 5436448837) (lf 131407411994799) (lf 3506553))) (node (node (node (lf 13745036271621) (lf 138548935098396) (lf 13745036271621) (lf 13745036271621)) (lf 1400875) (lf 15101272217) (lf 17249009888)) (node (node (lf 5570224147) (lf 16643981379) (lf 5570224147) (lf 5570224147)) (lf 1107989974220062870) (lf 14967070879) (lf 3195179)) (node (lf 981871590655615122) (lf 125907571875973) (lf 136904835915945) (lf 3277149)) (node (lf 15235080355) (lf 1695823) (lf 811091) (lf 3506559))) (node (node (node (lf 110511187370117) (lf 12482723892) (lf 110511187370117) (lf 110511187370117)) (lf 129754184630436) (lf 6376087579) (lf 3383707)) (node (node (lf 46732801122309) (lf 15301640271) (lf 46732801122309) (lf 46732801122309)) (lf 483381) (lf 9445746397716005191840) (lf 3391803)) (node (lf 2214846487) (lf 44535120453701) (lf 15906726115) (lf 3391845)) (node (lf 15369281699) (lf 5436416017) (lf 2040055) (lf 1597575)))) (node (node (node (node (lf 1335431) (lf 10200973336) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 51132995510293) (lf 1024123)) (node (node (lf 1187975) (lf 125356540198966) (lf 1187975) (lf 1187975)) (lf 3557187619) (lf 51132995575837) (lf 3375385)) (node (node (lf 18143619768341) (lf 136354877866086) (lf 18143619768341) (lf 18143619768341)) (lf 105015844126878) (lf 1603340847750594628) (lf 3375433)) (node (lf 2214846489) (lf 876635) (lf 16980484301) (lf 3482023))) (node (node (node (lf 13221798021) (lf 100066027552796) (lf 13221798021) (lf 13221798021)) (lf 162730472669192) (lf 1108007568621060294) (lf 7986864191)) (node (node (lf 10805715085) (lf 13423370312) (lf 10805715085) (lf 10805715085)) (lf 11437512784544503578646) (lf 139103053652125) (lf 3309861)) (node (lf 972878685320454294) (lf 55531042054213) (lf 128108608413863) (lf 3375445)) (node (lf 123705863938201) (lf 7315497029) (lf 202317522370640) (lf 3375485))) (node (node (node (lf 40133852209157) (lf 11274838056) (lf 40133852209157) (lf 40133852209157)) (lf 12550758563) (lf 123709622493385) (lf 3227907)) (node (node (lf 115459056910483) (lf 13422420040) (lf 115459056910483) (lf 115459056910483)) (lf 136901614182553) (lf 53332690051105) (lf 3391797)) (node (lf 6241394717) (lf 125908377182341) (lf 128108474212521) (lf 3244383)) (node (lf 29139809902627) (lf 909391) (lf 2023651) (lf 10469212167))) (node (node (node (lf 110512261243017) (lf 647220) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 14832853147) (lf 3260681)) (node (node (lf 17044108140563) (lf 16643981391) (lf 17044108140563) (lf 17044108140563)) (lf 1024053) (lf 6913040483) (lf 3350935)) (node (lf 6375596059) (lf 12101424440460528091144) (lf 15772442795) (lf 3539301)) (node (lf 15369281669) (lf 123709085556881) (lf 2023607) (lf 1105999)))) (node (node (node (node (lf 873787397950718084) (lf 13087473688) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059360931) (lf 12544200348022960848916) (lf 1007675)) (node (node (lf 1302663) (lf 12482797626) (lf 1302663) (lf 1302663)) (lf 3691405331) (lf 123709890977949) (lf 3490073)) (node (lf 1261025489527685140) (lf 1597507) (lf 1603340847750348836) (lf 3490121)) (node (lf 53328528777241) (lf 1925325) (lf 909419) (lf 3391859))) (node (node (node (lf 188423) (lf 109961632350236) (lf 188423) (lf 188423)) (lf 128105521160359) (lf 1108007568620961942) (lf 1720442135784570942)) (node (node (lf 11879587985) (lf 14227767363) (lf 11879587985) (lf 11879587985)) (lf 105015777091735) (lf 9298154428528259072156) (lf 3309863)) (node (lf 1269787) (lf 55531042021381) (lf 8781695141208057757862) (lf 3490133)) (node (lf 1335331) (lf 14027432133) (lf 24696946768) (lf 3473789))) (node (node (node (lf 40134926016521) (lf 13892911144) (lf 40134926016521) (lf 40134926016521)) (lf 129205167055019) (lf 119311307448473) (lf 3293443)) (node (node (lf 46732801122323) (lf 125357748158536) (lf 46732801122323) (lf 46732801122323)) (lf 1531963) (lf 1585320401457250336) (lf 3522869)) (node (lf 121506840682651) (lf 8412670170696942895236) (lf 1117020816129196200) (lf 3375457)) (node (lf 55528894308389) (lf 1958095) (lf 2023543) (lf 425991))) (node (node (node (lf 86321394720901) (lf 15301640244) (lf 86321394720901) (lf 86321394720901)) (lf 12819243183) (lf 999920078253867162) (lf 3244303)) (node (node (lf 10256524826167014998022) (lf 123159530176596) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4228341815) (lf 6913024035) (lf 3473729)) (node (lf 10805829787) (lf 128106595147973) (lf 8389501035) (lf 3457383)) (node (lf 30239321546787) (lf 1728595) (lf 25233924214) (lf 15033171975))))))
set_option maxRecDepth 524288 in
private def p2450808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151c29e4a1f840e08ca50ec4a114391a2e23b814e849315540fa824881e7002c07986510f661a2a50ec4070855286e280834b0a92149250cc1f506ae149250bc4cb081610da391c4070849194e32987230731285608683690879284e27b851894231ed432a4a0f87e216fa506c56d0b620a3414382e694170da42328a038bb615024fec5e90606168c49049f9815a0c722b4c5650ad2145a4f4c18b08f61342322c379015e0dd2321c6450b82190a4ecc5c70b9a190239dc5e10bfd19be44181df1225092e14582810495014e3d5873a80a317a418482b6809f0a3c12140018cde00040288851009e2054029885b01ea02ac02689d905ea20cc42885f90fba217c16d82ef10aa274e50080a90dc30954370466f80a200040138023004a02ac05680af00a6216c027866f1029273e17b886a8cdf21a442887dd10be273c16a8853052a0bd441982ab0dae0bbc33288550df60c7417e82e705d2095433749cf88d2272c2a6855310ce219427b851b0ede19943c8894e88bf168c2db415d86d21102000c04f0002008c01280ab015a014c410815d105e117c40b49a9936616fa392c7250731117e41287d505ea204c177881b08be050c054825512562064370c31305cd117e3ea882505d60ba44e982550df602a433283150dae271440c415d902e15640ae82d313d1057622889ca800326a407a805301560094011804d0042000443a82f5107e0574168892b1119057617788a3116e1fcc46c815d0265000622989a908be00840268023004a02ac05680f5139e0004370886e82bb06bc054828f04aa276c0a2815d13f11b8609c82d110da179409a88730fc221e40d789db0152051400f825d13f919be0a180a8800326a422f804d0046009405580ad01ea273c028804f011e023409c82d110da179414d82ff063a1be433786e100020ad24f3c64f0c55273e4ec82d108a6273c4f387e4939f27641688a03139e24ac44849cf941602a412a82e70bc2273a505c1af0269282612b82ea93f327e400f4a0385de280a503c4b5140b10142134a0393b20b444f388869403050c18a82e888bf26a407a80af015a02ac0128023004e0134010845e8cc7198c396494f8b4616f222fc9d905a2117c41e87d9108620d441b89c50dae199437d82ef1072280405489ff05ce0ba412b894e9403095417389ff85fa0c7222fc9d905ea117c178886f026a1f84168886d0bca21e44ed817f015209544fec9cf05cd276e17482eb0306276a4fdc28f015126a607a8053009a26a447182d708aa04e24d4c0f5015a0094011804d135227ec168889b13ce220a4fdc04d01ea27624fcc1ed04d927de10c83130589278616b855913c127d643a89f385ea20fa4d4c2d7135127c62ed842693a70c7417789d293df17942ff49ed92e61eda4cbc48f09c11de64cb877893d7256420e49e99032279e14a830305562286450831c93cb0bdc41849e38be2184a4f0c4690c29277e44189dd85ee246a4edc2850151276622981389257179449549d78a021482495c5fd125627124eac5930a45274e17e82e91035274633287a70bfd273e17e894c8c4f0f1c1e286268e271e3438949ab8cd21eb2232c3690be610f222fc46508be21f44d5887a939b24b42fe49cb8bde184a4e4c7970f7d271e10a82ca938b0a5415549c389ee146a4e0c01f137f0ca4195838e937b1dcc3cb873c937709fc4dcc183015126de33486da8d4719b435149b58e721eec3c8492d925a1dba4d9c79105631eec3b742af880e109a000c00105620abc4a643bf87220e3c1df8360935726ac24889a68ccf13843338762936324fc18e49af8cce1ea42fe494d863a1c0e4a68702935b0da42a049ab892210824d4c4690271269e270897f92fe1ce24d2c76f0cca268e37d831c9183164c31448a192521bea367c7b50d9d1dc6460801e8d7b1ff447480a881fb1eac3b8400591421fa400f4001800a000c00080fd041e1a543c686bc934317b42a3860c933f25cc3af499d92821b0a4cdc18b029d26662f784470c21265e3e3878e932b047c4c9c6e10f8e1a5a4c8c095073219f44c7c7b50e4912f61d484bc931b0cc4214498b8952109a4c4c4b50c55261e2538426930b17b42a3860e93071c043b3c7690ecd26063dc897f8f761d824bec405087925ee4a5879092f316e431e897792e61e3a4b0c31d0f8b25843e2477d8f561df2375c66d0dd525d624881a309b925ce3e387c492e31df43d587ca92df1eac3d4496d8a02152c29e496b830e034c08949698b4616e24b3c4b50c5925963e586e58f561b924b1c1a9063925863e386f88dbf19b436f495f880a10da4aec6d712b71eec34c49598e7e1b720ddc1bb01511e763ce85d492af07542914671812a019433d87b30ce12556041827492a71c54342c0950cc61a124a8c0830151253e0a5801e929b180433687b0926b24d420d473f8cd61cfa4a5c7bb0f7125264a087a4928f103c2ee49458f8e1de24a1c6f912831f1c370493f8f5224f63d586fc8cb3002c04a86550f6a19f232bc00b0cb2195a49dc7970ee524e62058440926f19b438149358df624ce3dd87389263002c1cc86570f461c9a36cc6670db124be3dc892d8f761e9a495c7a712531eec36b4927837206c40544925914622b44548923866e10621d3c3a7003d2486103852f0ba20ad248fc20d0b4a14ba48ec34b0849) (ReplayFast.packedGroup 6 0xeae3fc83aa8e8b1fdc3a246f780761bda195c04b06550c7e3f6831e8f2f0a3453a436b87b60daa3a3c7f90e8d0d9e1e9836686cb0f4c1b2436786460d9a1b2c32306c90eae3f783aa803b00741d5401380260eaa00dc01b0755007e462801e8f2b235400f478d903e007a3c4c8d1003d1e16445801e8f0721cc00f477f919a007a3b4c83d003d1d6e464801e8ea7216400f474b916e007a3a3c8bd003d1d1645d801e8def1fac00f43a5874a007a195c32b003d0c7e18f801e865b0cb400f43298652007a197c32f003d198637b86608deb1bdc37a46c18dee1b02357c6f70d5d0e663ad8398812b1d6c04a400b8eb6002a32dc78d0cb519de3c686768d771e8c35d46b58f461ad2349c7a30d251c463d187108e4b1ed439246558f6a19523a1c7b50f111cae3da874a8e131ed438446f18f6a1bc2346c7b50d1919e63da86788cf71ecc33d470d8f661d4a382c7b30e191b3638286cc8e371eac38d46898f761a22343c7bb0d0d03463dd80d08ddf1eec377467f8ed219fa059c76901651c7e3b4871e84f71e5c13d471d8f2e1e52369c7970efd1a963cb871c8ad71f1c2b546838f8e1a0a0bec7c702f917563d085d48d131e7c2ea456b8f0615aa343c7850ad511c63a284708d071d0c238467f8e8e11c21ccc72b073109ee369827a82fb1a940be40d18d120342059c6870165025634180948cf719ec04a465f8cfe0252005c65f0015196e32d800a8cc319840054a758ada16c2506c03f14e91996075866489ff0c9c27f49bf87be28321dfc9bf077d19c601e8670941717cc505491f8bd6247a549c5ef152528a62288a288377163c0dd405185360142109c0410425083e020820e84230104108434386420d0a264c3d509910d06190834080cb00f40324063807a018a1b3c04306cd0d96021836487e70f441f94101807e040207fc03f01fd2b1e1ec8ac686b70ca41ad4079808a01e21fec3d907f90fee1ec83fa8227011c0894229809208a2113c049044d08ae024822a89a30f74268435986520d621aec32906b90d7e194835e8b630f7c2d845b387be16ca286c32f0a190dae195836a93d30f744f4496b808e25aa583c5a3160b13dc2974b038be60da429d4b018d2a1a0634080949423002c508869095ff13244c7c399131e1d5232ac65500152bf6034824295f717d42ee4af9866e0dd257bc7ad1276147a331c3990cc61b02376c7c70dd926ee05f89ba95eb14140e947b98f721892579c5190ba20aaa578c29101511e763e3879c95df095c173425984b2074a576c43b0bb614f2575ca9d15d325cc3d24ae785c609b2572c5f702220b221e5c3c9079609c2571c10d08712b861548a4d02792b7e0548add808e01241624aa5914e2a9256dc10d02692b6612d82e6925f185c39d892f0c492a3e40a81df10551b5e07586d70f761e9c2ff85c70b8a2a3c1554ad7882a106256ac3990cc61aba2ecc5d901292b4e2cd85448bb319ec3d986a6887f07cc29444398872176421f4ad18d721ace3da86b2959f17cc1b4843e959b194c3834acb81ea2b2602681348d031e343404ac787820fea562c3c909712b0e14a8a26958311dc1744abf8106058a1b0c32906c12af615586c904612aee04281f104e510562e784150a352ae6083843a956f043421d4ab587be0f6c2a14ab38b3618fa558c473086d2abe1988388955b172c20c4aab875212e2554c3eb0b7d2a9e280853a954b1fa40544aa381ea130421d4665866e1992550c1ed04ae09b254fc25703a52a7630b86409537020c0da816a8ca31ecc328800a8e171e8c3854a998b7a1ea63d487ab0f251ce63dd83310e72106233ac7a30ce92a5e0b2816308ea0f2c25c4a95887a10fc20584d09527113421d4a91928a1b0a547c95908352a36202842a8e5b1cb41cc4a8b8c9a1842544c1df046d2a1e27b8a2314ae1462542c57b0c592a0e25a842693a30fb41bd49b985960b2414489b88f7327443dc438388760e0c2204a818bb61512333c3eb0c06199c3d44a7f81d604924dec9bd0a2d29f62ce893089ff13f427f893094f7123c20d4a798722150c026877294ef172c20d4a7581f603e432c4a7383be2712538c1fb0595295619b8a548daf1b5c39c89b78556174c20d46c9936e1b224e4c44d0c211dce0fd82348d4318944e487728d371eac34d466d8cda1a8233ec67d012929be27b852c94db15343064a6b811609ca4d5c9ab0d9119a633486c894d3025439787b30cf5299e2cb8a368d8f1eac3634a659306138234fc1fb0cd71a7c11a866b0d9524f611b831d127a1b1a531c3eb03520df418e8a61927a1c6a3b7c3eb09c119963b786650f4e18042e185c50a3626f420e4a5f821e0b2a393c72707311dbe39c876f1491269e4d38a4694bb06a4030823714b7049452cc6c90f2e1a724adc95b0e71295e15886c494ab13dc28b4a53821a10f2528c3370a3d293e16982c8949b013411b4a4b8352047a524c51b0b9e1072523c3370841291608682c89487154c3064a4180c2049251fc10d05a20b2251ec08b02d528ee075841c9473178c3004729842a0b1a32ec3990cba1ca251bc08b04e928d6301811f0f5e28ce3b4869e946324f434d41bb84b609ca0d9c1b3037528be1f5837a945b04341654a2b8a0217cc1b485490a8128a62f6854d1415289e2f582070569289601f80410571288e10382309443)) (q (ReplayFast.packedGroup 6 0x2efc4584bc18b46179c31e4bbf85de220a5dec57d09f214625ddc4010906106a5dcc5bd09b2190a5dbc59f0afa16e2186c30d0c812ed63b386ca97670d1c2a4852092f3168c4bc4bb18a3208c427a81fb0a792ebe051809905252eb64bb85b8975701340924ba98b1618b217fc2ff159b253c45447a380261e8a4a7c2ef10f51f16566834085ff0bfc5b6894f0f892e9e28d87770eea1b7c39f82ab0ba628ea5d2c43305952e8e0fd80f5059d2c4e0098b12974300fc01e8120973b0184544494f929e18aa5c2cb850879253e32382ef129e22aa52ec6f912e6190a4a7c1a9114a227c3f380eb129e2e7445681df14b6297402a805b1146153445784f70b46179c5cf8b95063a1be437d897312522d442e682aa973f1c443ec8365055614b436986da973b154c2a388a3115e2e6e2d18b32929f253c5cccb931159253e0d488a5113e1f9c0758a5b00aa016c4a785c70b9a0a5c14c87d90cb61a545ca831d0df21bf44b9869b0c82292c5cbc4c502012e5618283070cbd253e07581a914b601340ef8a5d114611441558abd0dba1b6c0fd8a330e7e24ec38e8a4b149203d41988a29072622bc1f0894e94b7296c5444b938b2618b25c8c51b171f0ac438c47c58f8a18aa5c6c5910b162ce25c5c5830b7d2ce643c8b38971306a40ce8846970f224400e801300361e1259ac1a9166a0c72594c5ef16511f163e2886e96670fac2de879b0f261e643368b328f8b0bfc3e24b8582222e0e268843696b72d6c2de4b818ece1e625bfc0e50922106a3e2c64716da1f142f685f1113222540d4830112c22de23e2c7c516d92df6144822894f314042a385228f8b29e43e24b798c3e2d425bbc55308a2184a3e2c8810bce168c30f83010c7e1f145bb4a798c8e21f45bc8b3510ea153453c4b358e021d9c37e871b0d362cd253cc64708a20da443e81a906020c7437e86ff0d8e1c7453c4b7b858210f25bcc30116ef191c18e81a910f92dd62a3850116aa11441b48a2b0a7601241608225044611942d8840d074e15b41a7852094f32a1453c4b738a76150414585b094f316e42df859b07c229e25b8c231046e07ec0268541071e13d4198851a96df0da42808a2b0a760a2c2d882270ada071c2914b6d90362dae177881696d3037c077893096cf0cdc28d4b65883219845b1c483091a1cb25b0c3e109e12d7e158879112d12d761f683e316852d6e3cc876709c12d662cf872496af1404352871d0b7e16f42bd859b0a4214ec198836306e92d562288b538a9a184a5a8c5e70b4618fa5a7c71b0f252d361038b4b89ee14c25a4c45114852d1e19b8a48962b004c58a4b0f80262c3a5a2c57b0c5d2d0e26184c513212d0602d81a702492cfe030823695032a042204b3d8806106a59cc01d0036004c3c14b378d9a1c82377c5e90406169c15a89650c7d0bfe17f88b105de220c17fc2ff0dde2cae17788b28ddf0bbc37742ff85fe2212594c54d163b114430648bd80c2298a38bc44d121d0bfe58c82ff0ddf22a440d862b0c8e22ac0d485e906060c7437c86fd0e0225044a289730d361c6c3b389fd165222bc45185ed165615342e689d90c7e13042cd8451165d0bfe17f88168da3163c2bc42ff8c560bfc237c08502d50bfe323846f10fa06a417f831d10f61bf4380869b0e361d9c594845110e911be323846f0e2e0f741ed88bc88df1b8c37389410dca1bbc33486f90f960bfc2f4861f0c7e19044b183d70c3e0bfc3ff85a70b3e0c740cb81a5012a1a04368875909920a6c23782e104a607fc0e182308e2f0bfc14d8a270c8e17a430f8051056a03d40fd8b371672258c14d82ff0bd20ad410181fb00a203ec07a8a250c3e289c46188eb121628a446e831d00c2069408b8b1d0d020f4c19c875906f21c5c38c897312661904210846d09912ce637c89730c82130431685ef0b1e165c59c4b3b87ce264259cc4390876012c205840d003a0cb259bc8ff120606a4514831d11b61be437e806112e61c6c3208a2f09820d8c21c4a6d8bda29b259ac1a916512cce38d876716512cc65148874965f0da429d8b2d8bb610da595c2b5118a0ada594c06107d62904593c37d164b105c2704b238af616fa590c06114a2295c11b4b1f933a08c258ec3090bd20a6c0288b0905692c6658c886e963711444514b1985e220d258bc36907152c5600e801b00092c4e00e801b0ed12c460308a2e8f4700743d14b0984062c22587c01d00361e22586c7370ebe2c2e21084e106620f841c94b0983fe283253ac5bf0d8e1e4a1e9c3d312a60d9a46ac54d109522f645e843891a315ec28c48cd8a8e1404464c5250a460f1c1ad48c581ea07ec51448bd81ea014245dc5e9056922de041826c9117230c47587ff0cb121ce148828f15bd21661ab80370b3209d241ec2c5059217d417382570451207e56c801a900b051417447fd92521b8a3f7c439087617cc1b547eb8a0617723eec26704ca00e23ecc2970532195a3eac58110c91f1e224813c8f7720cc0ef88488f6b0a5415b47b3852a0ad229fc53f0bae150a3d5c8e904ae096c00987a380361dc23d0c32908551e7e12a82570e8e02a22c3c6510cae1ac4393858703cd007e400801e8f2b20443ca478d8faa1e323c4c80d0f111e163f287848f071f843c147718ffa1dc23bfc8090efd1da63ec87688eb720143ad47538fba1d4a3a5c7f30e95) (ReplayFast.packedGroup 6 0x332e01b835a998333044374cc98bda153c3074cc185ea330441c4cb7996e16f2663c31d12861ed24c1c983063933161f585bc998712843154cc18c52163c453862b0b2e32c21e4c3c90c5532fe240862a997b24cc20d4cbb8af618a265cc791056232d265bc7790a5932d628c89a783be21ba0cfc0e5033e12444d34cb3996622b258ec5ef163932ce0ea859314f132c62528b14995f0cdc5d34cad895e18aa650cca1195a229c255849d0b1e2c52656c6470c512e9e0758ba6857318a4315858f057132ae0d4806107d6049434e869b0e3a1bf43b185bd063a18ec26f4ca98c8e319215cc8a709420ae2653ca27194b250c18e4b9b83522e6a63bc5a318ed328e2538ca18c8e18aa64fc23714b2048a5c0cb810b7d32763528764993707bc0fb83a69933229c2c5859116292f6632689a0944b03d426087ee857312c458a417992822f6451282b9056a196c0bc8c978d2a03fa635c2f318d5325638e86fe992717bc223895e99231954647c70f06c931fe0738c7f024a1a644948933055600ac51d4c8d83c60aaa63fc025004e31fa645c80515de1e52644c1a901f21954339831d0dfa1c0434d8767024a137c05783eb00c9321e14a8303056d3216198838a99070c7436986fe94fb13fc53e4c819826145a5d3c1df174e17442e78c7f93d60aaa63ec1d918252e9e0ef8ba692a714bc296820512a531ee17a888498f3160c2be893094fb14c4296820114f9254e4a9836498ef081c51385330da61b9a070c05501c2049263ac5cd0c7d31ce2fb810d12f931c614e829f0ca931be4bb85b698db1c742df4c6b85ee21ba634c42117760ccc4c84c678bda150429d828b8516089a632c5ef089a18324adc95b0241318e19b85170b9e1062630c0e5033a290262fc9770b792dde2f78b7698bb043c206846498b71a9439e4c5990ea1534440496585360c24513896516f1315e1b488dc98ab020c0b54c5395d21902628c16f02f61372150c2a109f61a22151c2a308061a22627c2790461313627c8516989713f43ce4c278ca2309a624c231188f07ec1634c458e4e13ec32b4bd58e4a0c3c5ea899098871c9c3888364988317d428482230a7930fe1588933067e07845244c3d892a16143124c3b87a20f5426d4c39864a0c8420c4bf597ea0d0a61bca250fc530d65208125084201541a14c338e5e0fca607c4fb181d30c628085490a4530be5d08bed132130b647788c7100626420a0c14117a130ae20585dc98530174092415d8be605722cec59d0a592c2615a8b09056d309e35881e8828305045e24c25834a197a5d1cba30245308e282832e98430bbc4424c1f80aa078411b4c1d810a00e249fc93f0e75306e11b81c10469306602d8c17842608d22d0c5a10b712e8e5d1823497a72ef45e98c158b061c92609c5830afa145439686610806036c20e4c118b7216fc13c8a6994d20fca3d1c5b90e93166c2bc42ff8e9212620a3c8fd003a004c00d879482830bfc0a38827028218aa376c4c10c810506454862d0282164c48042e187c213b20a0c57b11ce22fc3fd814084a723a43d141418bc217f43d2897306161eb438e87a705621ec436689370dda187c2fc83010c9e25345f486410b7e2edc26981970cf61cbc0a08b3f0a3e0ebc1f941418d021d6433e86cf0cbe187c0f081d90cae094c15182e1028213220a3c1470c5529c607a8a708337016c0cd812496d7158429d43118b1e2ce20a3c2ff028e2daa187c311061e19f2607c1d90a312dae40d886f01d62daa606c67d0de20bea5b5c73b0f6219b45f287ad0e3a1e9c49987a512e6229444f87e70bf2193c2698b6b17fa065c54285e10b7e16e45ff859f0b4e19f45f18725181718743204b6b8e761ec43368be50f5a1c743d389330d9a22943f38a85060a16fc2dc8bff0b460c1c1818b950d0a1aec39a83f300c22cfc11a81c10425051e0a38b6a96b316fc5ac83f10cf930265f0841b17e30ed45f84c078462009411a4c0589061372601c03f007a048a600c3d107ae16f25ffc3b1075e10825fec9b10c052fee196832f0bb92fe62de85bf04f214541184bf787a20f5426f4bf580aa00ac11b4bf387ce123426d43b588360ed420e4bf18cba1d3c24c4be397c22f8a5f7cbe109912fb6192832108392fae2f9854916dd2f9602d81a502491d5632a87550991051e17f85e10bfe1ec449b87a512e60c0417882ef0fbe21c441a8be917ca036c074816b02ca022c04281470caa2fac0cb831c97d71f7c30f8bdb061619f20a3c1bf0f06051c59c858f0c592f962f085ff0f6224dc1808be90c3e1e944b986410cda2f9c5f24be9834a0c725f3c19702f6047a5f2c5e10bfe1e9c499861f0f4a25cc180864117c20bbc3ef8bdb0bf22f7c1858be38d021d642644be1880211b420d4bdf89a6193a5ebc1a717ad1a0e200848309861a0a508c403142204025eec67b0cfa1c1c32a8403083610741da834282e305c40b9864097b70f5c1ea863c97b30c94193879c97af016c1f880b2861b187c262830c96b316fc2dc83e716b10c2e30f830b17ab169c31f4bd3977a147c19e872485ff0bfc5e8cbd110a92f2e42f8bca939317bc4e44bd185de21425e7c1fb15a52f362c187269797004c00e801b0ea52f261808b7885ff0bfc5e24b5b87d62d6a5e3cb810b792d4e2318b52978b2cac4424bc38d76084a17fc2ff177f))) (q (q (ReplayFast.packedGroup 6 0xccc5f9843f92fe1062107c20f07d62c6a166c61b19e5083e26f875f0ed61d8c3b2894112e61b3438d871d145e166c2d188af059a07ec1078855046216fc0ea857b14f221bc1b8c1df11590b3629e853f0a020d8c456845111460dd422383371151083e0fd821d110e17a418189d90569071666081110c0e17bc22a8451088e206c45188a9038a0cc419b88ad041e22bc280852118563262107c337115a0ccc19888a5113e1f9c65088ab035225e453183eb0bce2e6c42a820f0f1e1e6c3788945126e0dc4593852d09fa2d0a107c5b70af610fa0e2c8a5113e1f9c65088ab1982044422888a3088e22a422a881b035217bc303897914c60fac26184c5179a2e6c67385e707d606a43f3889f114a1bfc3b287cd164e138432f867d091a1aec3928cf50c3613f417e8303110e071429789450f1e16f20e2c69d03f6083c16681c501ea1754209811e979b229444f87e714c60fac2628ce70dfe2c9c1e983750e361e4c2de4bc783e629e2593c3050639298e1f584c50b46169c2cf83d31686123419984e1193a0dd24bcc3eb0352017437885bd0b4618ec457831d14c61bfc19b8b5711591bc63cd87930f3219b438d8767164e0492088cca10bde22ac3f3889f114a184c37881111146154c2a68559115a22bc42a84f70b46179c4bc84c3178e0fc465b85bd06ca32e4388857d17992f1e2f385a309ee0c141838b9512a61c444a283650f1e32dc5db8b3a92f332842f786130222228c2ac88550a9a22bc2f385a30aa622b427b86f1060a0c1c17e8bd5110e22ac3f3889f114a2f1c65a8b3b0c3615f44bc4cb58bce187431e87cd0da6311c2974bc7994222ac5e38305060e1f9c44f88a50b7a317c3c8863d0562186c30e8cef19692f1e1f88bc699ab16fc4d3c481150904463788ca1115617bc3098111115e151c456854f10aa2f544438cd507d60bf467884df0ed61b344d38b3f0462206c0fd810d0599335618283070fce227c45286330c7633143c7879b0f221e4c36682b10e36335402f8a8910dd33561f5867d19c61b3c27c857d0ad631ce607825082230db4378830505fa2f544438ca10bde184c45588a70fd21f9c44f88a50a56168c2f3836b18e61304649843911520434088881b058e2e6c0fd88550aaa086445680a919aa13dc19b80ab168614bc2be877b05623132639c36d0fd214ac1b585e70b460fac18283070fce227c4528c5f0c7a186c30e8bc7132233143cc876709be2fcc0d48c72978f06ac517cbc709bd1bc665085ef0c2622ac3f486f110aa153c2ac8555115e0dac5174cf7880a109267ac5a316a2190c30d8b4299ab0fac27b8583066a117c4d98516945f228c1f585a30b7a1e3c3cd879112e624dc4998b510c860c742e584c109ae324c49246f197aa221c65085ef0c2622ac3f486f1115a151c2a988af06d6228c2d18cc50f1e1e6c4b989370c86258c2608ae310351bc65ea8887194217bc30988ab0c421f9c44f88a50de233542d185a70b3e22bc2a688a307d633c418e86fd0dfe1c0438d871d0ece16fc27084df0b0611b42628a2f19c533ce30e899099e332844558bd5110e06a440d819319d3043409b4ce396860f4c19a837499ab22ac32184c119aa228c1f58cc50f361e4c49b871b12c60c7440d8193021a10e409d8363009a0dea66ac4c50fce22941b6854d115e179c27b8c830b7a1e3c3cd8945126e254c642c1ab0639320e1f884d91906254a378c7d10f921f3449b86df0d9a0ac4369871d12c60c7440d81930332068c0d586f10b7a33141f088a30a9a22bc2f384f710de33540ef8a890a36013464246f18fce227c45285a30b4e22bc32f867d0a9a1bc445182fb03be2a24570805918171f641554bd5994217bc30988ab0c421f9c45285e90606338c29585470a9a153c451885507d62f543e887cd126e1bac674871d063a03d42de8199034606ac3da85a718192f5645588a307d622b418185e90fce227c4528ce50b4e167c5ea86e712821c7437c85bf063a160c0cc81ab1686302c4c84bd58b3e0fac18185e90fce227c4528cf10c8213142618bd519d203d43da886e97ab0fac2f487210f3616fc2c18bd5145f1c9c02f871106ce28ba678c59f0b4e0c0c2f487e7113e22942e686310c3a0adc07a8ce90ed61e6c26f85bf033206ac677c583132133a649b8963063a206c0c9813699cb22ac45183eb060617a43f485bd0c8618fc3c7879b0f2213042e685cb128224dc49982b7063a03d426b87ef080a2492671c3030bd217bc30988af0b463394671855910aa081c29787810efa1bac3e58a270b9a2d42671c8af0b460c0c65085ef0c2622ac3f488a306d60fac6768ce919c6324c40d84c10352190c4cf84de99db168c2f487810efa1bac3e58b510c86173426082b719d703d421c4ce99152228c1f58ce50b460c0c2f487e7113e229448f852f040e21542aa88ad066e317c5a886430b9a172c30d84c1087203d415b86e30dce250449986a50df224941be848d13f22d0a673c71d0b79339618185c909ee2d4445687d10f9a155437586d313fa2152671cca1080a25f4649810b19c333642684cdf8a0e177266ec86f19b70bd441c4cd98942109a66bc61d0c7931ce40d8c731151335645787e906c60dac296855309ee22b2669c34d08512cee1f88b3a8a3b173c28e4cd1928a14b2667c1df14253336241848d16d1) (ReplayFast.packedGroup 6 0x8745d28045043a153c55a8b9b0a82142416582c717f60634146806901512c4e4218b129a5710fc26d4d298bda14042a3854116e614ec111856d0aea177453c852105da035401b832c9a4f17b4692c54f0c25314e2f0873b0606314a691c4050886261a690c2270bea08a22a1c5f30aa20da42a14d1f87fe172c376847e9a3b0a1414481d29a37007400d801307562fea68cca770c49345e0ef829901b20aaa68ac41d1a27173c28b4d118a2a304c200841c925b171c2e8892d0c01121e24384c309b9343e24084e09a1b0fac26d4c4589f23112685c10d0bee11244be415982aa05642704d098986136a683c23113561802682c6510e0e0d02496c92d0a31340e09e818102710ede28d8519076e0d02680c6bb0cbd33fe0ef851e85171404515828b160533f605780ad09bd33ee223861299f3101422384268cb3080c0ff865896ab17b45aa4cf3866201341c74cf18fa21f3437586d313f933b6271842699cb06a424784dc99c30a24113499f8c82267c26e4cdb880a111c2f78c9312fa063c665c427198311cc2684bad975a18fa65ec235133a0aea65cc0db01d219525a7c5bf169e0df265bcb510b462eb265ac71d0b712dbe2f78b6e971f145c5c78374996715543094cb192661062650c5810a3d32262f685470c25320e2f882d3190315543074c7f85a6332263bc305060e264262dc55908ba184a623c5a70b3e2642615c5070b612f561f5845e979b25cc5a84b9b8a9e150a5bdcc5b06f92dc665e876096df11442ac8612932f16041f58a55132e1d9c3ba49818c4a260426d4b1f83be08c2572c5e70b4629ba067c0cf18d622ca4dac2fd188e08d23dcc5c30b921ee23f4c5db0bae294a332c5f504460b3a302c3c50c59071619b866503b628ec2e78401190104461f584de819f21bc6608b6f110e0c0c2f48ca10222182457288ab07d6181430587e7019e03d466387b50332068c0d586e710721a9438e8cc50b46169c45783d3140e22a45ab8375066e22b2067cae5198204440e2881b05ae21545b788870606328430488ab07d6181430587e7163e064c0cc81a3035620e406786e70d4a1c7466285a30b4e0f4c564837a819f064c14a85e906da22ac3f487e7114a1ecc3da8a2703f6080c457865f0d2603fc06380c9019e26d458d859b0a7a176c28487ef065e27a40428162936b0db43f484c109ae1fbc2ed84050a7a22a42cd841b136a331258fc295060617a445583eb06da1f9c44f88a5194e0c7445786f90dfa1bfc380894112e61b1c38d8b570ece1ecc67288ad09be080c2cf8a89098a017c67141c596de221c14a8cc1060617a4650811115ca22ac1f586050c161f9c44f811503520b641168b1f16e222a40e2899501ea10f421c83ff098231fc26f875f0ed6250436f87b3055607046444995932a1ed20e2cb6f110e0c0c572836d194222ac3f4836306d614ac1bb88ad066e06a41f581c506ea2f3438d876309bd2dc666081110c16101421384b519b52c7e66081110c162c7a5b7cca119820444572860b11560b4c16a885510de206c6558b1f81d6038c4548a071071298e53187629637190c4bb8cc495cb21bc4518cc102221814305860915ca0c0c4438b1b0f260bd441c8b1f115e0da45ba8b6f0b3614ec29f85db16f52dbe2de85b907c215ec1c883890c5a00c425a83c506c12c7e4518b9b022232844558ae50606221c16a881b16361f2c3c98305060e1f9c44f88a50b46179c2de85b907e20f9c58f867b0cbe1e043c386df0d9a2dbc5b88231046e080402a865701b22e7a5b8c57b05ea20e466081110c12188445381d503be22b42c48b930a52158c1e28cb09637228c5cd8ae50606221c07e86c7163622bc2f385a30efa1b6465088ab02220b5440d81a9060e1f9c4528b6f12a6016c5314b6f9982044430484f50ba213dc45685930a4614840ea834b055603ac4544b1f8bce168c1f883e712a6172427e8b430c792b9666088a317360444302860b0c12328445587e7114a2b9416a881b12c61be437d86fd0dfe25cc15886c70e3a2c6c45785a30bce2d4432185bd0b9213146414b1b99820444302860b0c120da458d8b7516e222b2572c22d11461f9c45288870bd20a545ea8199035630ac57287930f9631dc4578b6f115a077c5dc859b0a7e07ec58f82b4993b13642de4c778bd2168c6768b510b92254a615c5e906c60da463b88ae97ab0a542f48ca7063a22bc37e836915c92e6e66081110c16328445587e7113e215416b82d31036221c0d485e906060a545ea88a901d630ac37c86fb0dfa25044a2897312521a6c3d987b517360aac09280f50382009421c84c1191130ae181896297ab330408882d3110e0c0c2f48ca10c0a182c2028bd506c60da445785a318561f34369852d05ea13dc41c88ad096a2472615c369115e168c2f48b9b0f021bac3218aa30f692f562028bc7887a324c0c78ce097370d8c1b488af0b462c965a885c90a592c6e088886f05a621540ef8cb295cb0c0c36386e501fa1df43d989fd03f622bc2a08501115a077c5b84a638d8e1a6c09282a9046d28be21c8a9503222b924bfc501073e162c4bcca79199614821bbc593178d083e18e8c950b7507160d483eb00ba0c7437e87010d361c6c3b38125164a0dda088ccc10222181c65085ef1156071410781a908aa206a378c3050b4e317c32145d5891a)) (q (ReplayFast.packedGroup 6 0x64c54e83e109b21304278887c8e93095c577850b068a005c6cf8db713761d246dc816b0902369c2c0892e941310142ee4749802e2bbc28589bb04ae2ad4284822103a609a417e8d4d068a367c48d85e10e7625343d287ad12e61c740b584a90966243c00e87491771088657782fd156a085c2858dc11a9a0d1400b8d9f04ae36dc0fd81c70442088c139857b141206240548dc5110a245448d889d0bca2c7c4ce87b29b8b0bdc441886d0bca17f44a687a50f621e9c4a086cd12960ad415d82350b9a0464312881709022a6a285c50b15dd085e10b8a9e9b8335346d649fb802e2a8414889fa956b2ad45774dbd84e209b42bd81d50a3136e617b8882956b2ad46a683450c912ad62858017141206246dc8ab5154136e628589891b3e095c6db8db91b5a0bf46de887f110a35044404dbd83be37026dcc50b1312367c12b8db7068a36e46cf82570a1636dc6de8dc390fe370617b89149b7b0d1400b8d9f04ae142c6db8a091b7a15ec138818904fe02a406182730396160448c8a3909ee1e9c158851b066216cc2bc801d1b7f12cc1e64dbd9226160448d4db993120bf46dc85e11b76245448c89cd939a284a6dcc9171b72246a6ddcd711b73185c65b4db783de10941394db59ae22462543c86b113a245454389189b6719343064db1902e21d459f8850868b101422383449b5736ac18e44258b1a10926d5c1a91aa5142e12b80171b3e022c041801d0a160bac0c489d306323474146826b0af135c617b88809a9b367c25a862d12a3165c2c7801c884b165400e434584ae367c4a88345003a2bbc28582eb05fa06242ee85f1084a36a46d58d4d04e207542c78aa11b5609c42bd8429066217b42f88dad1ae2185c6d3851f0eda25cc17b8daf96a222026d6c9cf10a136ae0b084269b5309fc18c4d71910a245444e89190a3e0a546b88a269a9b347418c4425869610924a8c257002e367c5778d4d03de141468e842506a200742c682eb04e606244a844258a0a07bc21285270966163400e4d4d802235326d3c2f710fd369648782f710f90d161a284b308490f261e486289b47017c4e84309861222ea6d0c00d002e1d2a555c39f155512f61cf84bc9b3f05245044d9d925a0aaa688c0eb191a34441554d9b81d6106a6ccc0db167926ae30189ab167d365e07e896f0a32170c2fe4d9599c614b26c9c14902cd364604282749b1f069c02d81229a3324cc4a58d189b1b1b7c6c5c933136d362612a826c9b0f052417445718ae20b9a6c2c07f02d5360e06481229573103455c4d818d021a540804d7f8606225a6becb75120135ee0ee81d70cad35e60b782030bb317640d64d779aee245465788849aef35dc4878ad91af223f41748c8b02920d540094d7995b2204447e89d305d2322c0418149002612b42ca83f7079935de44280eb195535d652b8a509ae727645134a9f8a1207b454f4d4f884e353c6a649938246264c15d400f880a257c0c78d4d001e044a6b8c6eb0eed321e2f48c869adf05240b44d37829211fa54cca990bf930460208c1098132fb46044d1f8646347a4bcc5ed12f121661a9885899c70c8c6714a11864a284250ac5f7142915262a78548849717d41254d2f87b60f7c29f4bdd97da2f72634cd3718d130466008c1097c70f545f14c0987aa302268fc3d518852dd62fa8b7490b300d442c433b86420cea623c5c51a3d2d761ea8b5c96770f5c623492187a22cea32cc0410cb117ae2f5892096870f545a14ce387aa338a682c3211a09284601f8a10970b17dc5c249b99a9626e250ac453142915261698d2e851715241454afd85222bf26b6c2d31a4d092e169824a94a717dc5294b9b8bda2e6a341c61d0d052ece2808bb296a717b45a94c2185e630821e9c04307a5297e2fb8a5e9ab317dc6ac4b498bde2d2258ac8a716292c3e47c8b0e9a670124699436b80960daa458c0cf1161167620084030cc216722ebc1cd0451167638a872d06ca1672124c5d7119108ae0368249049a09f41154d6b99621c626b4c25b05d5359e1a58428946328c408f4d478dfa0c720c6c4370872176c206811312d62c0c5b9818d1a8d35962c7862e88f3064423c84d09ac7175c2914d618d1618b2637cc6f0c852bf60f88afc9abf2a142dc4ce38986310a4c0c3eb0c2e160431289810f7a1efc3e084c50e361c743b385b709c2167c2d381a719c534460ed8d1092f3140429d8b73073e15b44bc4d5d84320c4c1634b7b96f610626adc57b18d933ee2f78cfa9ab3103408784409a5f17c4697861287db0fb40d584e09aaf05140b4433b866a0cec4984d55859606341634d539062354617b88169a9f12cc25180129a9b10a421383c506b9352e023804905953526148806903e209323bcc7790b71351e2ba82ec9a8b179c2d185811a8216e417e878f058e25140fd8b0492f7160424785b912f618926a1c5e7060a16b431f45bb8af616ea1e1c3c307f52dc60d1849116e1350630b8581196d34fe1e383609a7b166c29f430f8bd20c3c33e8d3b898a19025b8cb7109b934e62c086170c4a179c2d187b7128a2c1269bc3250642107a69ac1a9148134ce29b836a9a6300441144af198ae20a447f8863195e242255ac27f15e1092e10e8a5f0a9e184c6978ab504960874615cc2b174b2e942a04d2f843a2e945cd4d2d866e16f43c889330562292255ac54f0c26) (ReplayFast.packedGroup 6 0x95c55a80c304da074c13e8292818707540618748956b1e8c04d809906322bba550c93305623452543c93712c52966030823514b20482511c3991b3e095c2858db710fd2696231854d0725030e0e385ed01851e8e13482f704ae367c2858db70a12088c0e981d50bea085c134862110fe21442c080c30e93220c6cb8aee87330bdc134435f8f9218fa061c1cb135a088413481d50396030c1af857b05ee1f7c438887710f621b443a86170bd20c0c5288bad0eda1ddc07e85a70b3e25cc49b86cd0f7a2a7418e82370c4a30f40b9846d015a26421afc57b135a0bdc43d887514a21ddc3668b3f133a205a061c2211b3e095c2858db703da072c0ea826904e20e642c082f710f6185c3a4827f0526030c4d6887b0b02004443a835f14a2007407e87930f451d2629581ed03aa2b641638b6905aa31042a68c591aea36c21a2c2570a160d1413846a19b520b9a1afc87b0b020d7c43a83cd14a21204350439984ae142c13881ed175e0d166d48aee84d3367c140895104ae142c1348885154221ac6db89150af60d144b48918868b095c1cc82e71b3e0a044a8850b04d209b40e581c703aa36dc11083451236241c2bd89bf0bda064c17e89150a7a153447289a514a10f2e49b831c8733095c17582e7031200446cf828112a2142c1348aa104da072c0e381d5068a246c11089070af636dc3a483cb003a15b44358885122a25a448c8a230bda14f444e83190732153404d80eb11ca01e44188a5108aa1db409a894101ea321a511c5f10a7a15344728caf133a20c24b4cb5f199d1d26285816a873321ac4428915113a2a1c53985ed0a7a1b6c2a6893b14a22392134cd9f04ae142c6db828112a215ec1348ab5122a0e6444244698ba2170c15a439984ae077c619846904620e640fd80fd03a61e4c2848969123111a60ef86c30d8a25041588ccf0a32246427a85c303a607ec11187b311390a0612b850b04e2288c58b8919050230cc6cf82570a1609cc0e58ae103aa36dc48a888503da21ac3a4889d0b4613dc1a2891b0442241c5e186c30daa1be439b876d0f1e146c2de8331066e11a44724ae18af20072234c3e1110a0c740c983cd090212b44878dab08d20b5457089b69787142c12b827303aa09c400b8d9f1b6e245444281ed10d61d2444e85e70b460d1448d88d3101e072c4a28973160a2d4432182050c36130417389d30af226ec05580c3003a0eb45a1890f089a12b4276474986061d22140c2810b652c5e285825704e6288c1a2891b0396071c2f68b17135b15344d64bb9928225cc6438aa30c812c5e58b8aee96d30a042d84b179446142c12b827303da21ac4428d9f1b6e2454110890711ca32bc4188271068a246c0e3827f052602644ce8da8944718b412b850b04e209cc0f682e704fe0a4c06180bb05d6062417e81cb038e075411080111b3e36dc0df8481095e12dc1b0801d0ac615e42cd86290632193c2d985f10bba0ffc4ce8b17144620ac46f890112122cd44324a239446205442d885110c2218c1f580eb1a59288e511881710ea21ec43e83371179288e5118b69104e2084662833719621e4258bc451162d2da64b186f90df61bf437f8973125224cc363871d0c86345c11b8c1f180216e4261803d0b06366c45f8930944723fc57888290a8232bc2a688dc933b17c416a8a2c91df30e406f86548f171bf43c98bb906391d26511899d15850e66118851903f613d40e943459b3e095c2858db7037e0d14550827104da15ec4a881d5101e23ec442891510d6178439d87a50f621e9c3d68973126e1b34158871d046e08c46de8a1319fe16fc2dc85c9182202bc2d3830317862e521a2c0171b3e095c2858db70e92072c1348345122a23bc46385e10e760b9c3d287ad05fa26ec4b9871d1b72158c2bc859b0c7e16e42de861d07660e643c58588868b088400b8d9f04ae142c3a4826903962da4483873b0f4a1ec43d682e712e624dc38e82fd13760c741a2801d0af2166c5dc88ff095e05aa5b4cb6918670bf45774b6996d21d240ea873b0f621b3411b803d0f5a1c7460082310f4e0ac449b87a512e625042f08269039606fc4a689f9032630cc2cd85a70b46370446988851b8a084c49587b501de037c0b786589b8b1ae435f8bd3012a18740b84dc18a16095c6cf85791b730d1400e4c338e761eb438e8c010f4e0ac45de87a512e617842dc8a990c7e2ee42c185c90c3a146c19083370ca630ca5b4c221002e367c12b850b1b6e1d2413481ed039607540df885d10ae21443ed886b10ca21842f085fd05ce1e943d887a70f5a0bf44dd89730dbe0ac438e8bbd068a00742bc859b0b7218fc2c185cd0c3a2da41554d4d81be19823a4cd9f04ae142c139857b12a21d2455ac86b13f6050c17547498bc2234c47d880f0bfa1e943d887ad12821b3438e85bf0b72169c2d189190a12074c0fd8223046a301c44e80af06060ad415d894d18e205bc33e4345896e05aa110cd9f04ae142c6db83451a9a2ad428482171b822bbc17e822103a607543a482710af636e444289151236178439d87a50f621e9c3d68973126e1b34158871d1b7a33fc2e48c118c820c7458f82370b7e02c40b88373075e13646084db99b3e095c2858db7156a1d241a28aef0a1208840e981d504e215ec6dc8d4d05ee21fc6cbc2fd0bc219246cb892f129a1e4c3e584810b7e)))) (q (q (q (ReplayFast.packedGroup 6 0x151654088fd013a23e41ecc64713910f3e3238610871b2a0447e83eb0b6e269c270423f998a236204ec09d10f107163278628813b0bd44218a8111fa071404e85f902f20c0c6568890838b2a0447e809d0bf21e944a082f5108626240e28891052a0adc07a83db07ba10e4221864e838b2a0447e809d05ea210c4c485f9195a193a0bcc64f1311027647485f90f4e0ac449987b10cda0e8c45c87f90fea0f6c1e783a1014a02741ec83dd05de229c0bc82fd060622442fb8d5907160b9c1748825029e03ac18d8a7f023e1e7c42f804d01ea0084478844105920b3c0e283ff047e236420e833107190e2e2fb8a3e82f317e417a884316d623a43d382b112661ec436f88b90fea0f3c0bc838b083a174c2e7840108060aac646851703b631e21c5c8e902f21e944a2894111720f3c19b833d067e23641c582a50a26076c2a2879d0b3a23d430d861d18862b922cec3a307be150c0fd821d0f6622422a2c8d9128a25041d188b90fea0f3c1ee83df07fe167447a854302ba07ec10e80f503a622421c5c8e9067e0cf43d382b112661ec436f87a512e622e43fa83cf05562ef42e687d90e4e2f84320417987460f6c1ec80eb01de037c15482a7104a05e4198833711b2114c03b838a82f31e9c15887a507460f6c1ef89c30a3623d427a85c909f617cc2a281fb043a05e44484c8188da19025b5c8f110bf2a0447e86b797262304257864e83cb002c35b81e487470e8c42f4b158c9a320257fc3a310be08742a78d2e95c702140b44a8185ee21e251ac3310a3d0e8e43c82f7074500b60b1802d00f11f762fb82c6874723f4540889115c62dac17e83a307420e6c1808b1515fe0c6c43c87dd11f2045411680a705ba20f407a8a35195a03ac4744aff85fa0e8c1d0839b06022c545b5882505ce0e841d1839b1b8a1fe4052809d095e06dc402846f0f3d2b8e47e8a8111222dac26987dd11f222e41e783a107460f641ee839b0bc22b8c412860317fa1e943d887ad0326065c0d2819d12e61b3438e8b13095e13b422588d900c208d460d8c950c7e16e42de86430c3618741d98afe992b1fd41e785a30b4e34041094ae396d6113c1ed83dd15c52dae3ee88f90c0632c464a87a512e625bc476822d07b60f741ef864f0f16168c47a810d0bee10e4220862908a6176c2c98b6a996321e41d183a107360bf41808b1505d204fc18383050fba193c47c86030f5a1c743d288ed11721fd41e782f516262624474868319762d6264ac7dd11f223b441281a90c061ec449b896305fa08b41d080a707460e6c3278301162a21e416e82f5162620f44c480f511d203ac51a4a81950221e2619c1a317f92a063ee88f90bca17f43d28941052a0c0c54047dd845a0f6c05380a507ba0f7c2fc87dd10f230cc44883191b7623d42f68cb10c0e0bbc45882e7192a365a619c8790fba373c6e4882507b60f7464988e909a61f7443c80eb1b8e0e841ef8cab0c9a23642288439170a03d42ed83ff14962ebc34c869d11ea24cc38e85a31866357a531c1a900c2298c0884dcf91da191c17b88fc9b9b33f44c84dcb981e084a6e4c3db07ba11545714dc787360e841d18dc596260bd443c4ccf8f961e2a3eec7dd10f1044e0898436992b0734113411387b602941ee81128fbb1f742d182f711fa325465d85b8992b1f7417b88fd0f220ac4314857b0b26333c47849a9992a16f23eec2f711ea17e447e89a905fa0c041828307116222e43fc87f5079e0e84052809d07460e6c17a82e905ce18a43158b13027e05143cf857b096a2f0c47488ed0fba1b0c36386830f262d623eecaa711e20e6c5448b1f009a07ec3ee8d2f0a9a0d624d4c8fd11ea0e841d1839b135223b417a8bc316252a9e2a38aa69b8319845d8c5830e5926a647e89a9112217c41d083a307360f7c17a8b13131218a4474857b0b2623c40ef8dc10d8e03f45d88a510a9a23626e0c5f10dfa1e4c4b185bf104a0fac16a88d90a9a183a4d4c22d07420e8c1cd82ad1b7623d465885470a9a23c446c81df05ee0bd447e8b1313122f0c31488e911da15ec4d44dbb86060e841d1839b0b460bdc56182f511fa1b945898bc30f961e2c4764113887210340894db9997219f2522c5f7148936de257862e9b53077c36b4d9f815a066403186750cbd32b61ed83dd088632b26cbcb2d0a8936460a28805057e035a6bac1ab0d0934fe13182ea9a5b081c0e94cff83e23642184c29b06112a061ed83dd07be289c15a82b711ea07ec07a8a8095ef0cdc57b860099630f6c05383df0bda14ec6978509044d32b62fb895e954f0f6c1ef85ed154d22ee14a8303117509161698244950317cc5404ca1896e129400e4c4180ba0df2619c481096a366c4744c11894a34da1e1cd3f07120efc05e83c29787191c65649a994a20fac4d444758bda14242ee89bf08e916be6aa8d5d015111d6284862d08ea12dc00e826105d615e42d782e702860c625d7c54d1605030e061850b9866142a5afc7a90b712c5e43f88810b022b865af8a1293f72404075882a8a17142c12b82691b3e36dc4fd4ab583260c724fdcdbb068b16046d340c38186095c17581430f460d12061c50b04ae0bac0a189fb04d2030c3a4c6211b590aee48881df1101030e06182690af62bbc17e8dba8567078419f8ca083a70aec2e382b2818709a451185810732085c28486210a16) (ReplayFast.packedGroup 6 0x210e19880d90b86210c3238b291342348c46d890100c2077c5448a570a3521e617788aa908733e447f47f99a4624123a3c09d0bd2178444d8115045a0b7406c890d0ace177c17a82ef109a22c43708d4b124e31544e9456781b217842b3867b0e8e243425788248e8f120406c85e70b8a171c226890b088e114447f88dd01d6366c38bccaf0e82242436f85010ff119ee38b891a8acf12042f485e70bc2159c33d88111236246444e82f5109e12a4256849f120e051c2838843122a32244d0854709c621e447280610e8e03d4549840d0b1a326c291487994560b04567484381d6171c2ef81df195e2af447281fb135919ee25785e70bc219ec412c2f5109919ee2ef86470c1a19ec17a88d5107d19ee030867b0feb0bd4425467b8b86268433d82370d8a0bd4158862911a2212233dc22d05ea1eea2b3c48101b208b42f485e70bc204542e285c70bbe242c486890f112a159c33d82f5108e12d447f8caf01d6366c3a087f512121b7c2ed87f98a8e0aac2c989568feb2e14578879f8a0217723a3c5c501d6256c6cd467b894a18d617a88468acf03642f488950bc224342f3890b0bbe237462b854d16ea24240ef856715622e122b3c5c70bbe176c202854111fe07ec0758abc8a770ea425083dc872f077c15586db1276146a06cc0d905ee0e5a06cc53b01b2077c0ea81a90bce178448b89051226286c4718a6307d618e431a8544872f14ec1cb85e70b4214ec1cb80d903be134c2f481150bbe19ec44b89010ace101465585dd0736237a33dc1d514f2164c1db45a199f2240a2b3ccf913f514ee0d480eb01b2075c0ee81df0b8a0e8c24684830a761bec37e86ff0e0224cc34d871d0ece2fb451d8c031a6a047c0928b4117ee0d0c11787070e16194c3288b9501ee2f742d5827b0ace168229dc1a901d603640eb81dd03be0c7418283070a761dac3b087650cda24cc38e8c031a6a2d046008bdc8a7706a418e8639060e0c1431b85e105ee03ac1cb80d903ae07740ef85e90bce2fdc26f867b0e821cf4336871d0a7519ee07585e90bce178459983f117ba202c40387e30fe22dd4401453b9a6a16e42bd862d0fea246a1d1c1a90b8a0e8a1cbc1a90b8a120417a83970747366c3a08053126e1d8c421439785ee03640ef822d0bd2179c2f0867b01c60aa465587f5104a12d442587bb16ea20fa071c89d112612d441b40d985ee1e7c07180eb0bd2179c2f08397167e1fe424080d90cf61fd441284b5107e212c41b8b751091036659f879f01b2038c07581a90e8e17842e18a89163e00f402d82f70a760e8c4b186fb0e020ac43b3851b177a138426e83af1a0a07f45a143a38c7213743b0876505621c741d18c010e162e52421c4dd0c720c723fccb3f09a617a42f385e10bbe1fe42878a89163e01340fd8843120a217e3278160908733e448188db108a224c2a6845106d215041c783bf0bb600d45c2843708f605a23fccb3f046207ec3fc8cf9104b240c46d8d7d11251fe648b88e31456244a1cbc79f01b2038c07581a90e8e1b1436586c714661d9c37e879317ee0c7417b863909ba137c1f883968f3f06a43a384d3045a17a42f385e1022a171c2ef82ef05560bdc45886dd0db61b64519873f0ece19a437e8c031a6a047c5a08bf7063a03d417e8305060e18e45ca84dd0d261aec2408101000e084c58f8bdd0f3e0b74164889a8f3f1e7c3fac919113a23945ba89148f3f1e7c2028447087627a4174479f972624023a3c5c700aa039c092895d055519ee482884d096a246a2cec4dd0762137a29dc8cf107622fc46983df888e281a1eec907109e12cc251814687b712d425084b116250ede67c89068747170c1db439787620c1c18286370352300c15885e90b862e54340867b0e161a4c3a787870202126c091839700c20d0428d85890b710e862068d908737176c1b4844512be2e1423989f082c30bdc17a891b13122132089c91705a6320c2ac89991222238448180a5866e28ea04ec09d014a23e42f385e911ea2bfc44840a58bc2027605288f9013a17fa053c2d313c5029654088fd07460f6c1d080a7014a0f741cd8c930bde23a408982d71b9211545b783190c2232cc309843911b2191c47883590a9e041c47688f507d6168c62f8bc9114e0e342bd8aef05d218b43a3814f02c207c40368038871b29544d985b682270f6c1ee8c9311d22a0447e83a307be0e34089854905a623d45b788d90a760f64476453b8b4615ec54088fd07d616dc3c882b114aa164c4784113871a15ec41285ef11220c0c089845111b2113447681a907d614ec2d1820e82270f6c1ee8112871b17bc1d183db07ba0e342ce82d30c16044a2ceca8111fa0e3432388ed07462dbc46c853b0b462a0447e864711da0e8c5b788d907d620940d485bd0f321d9c687862c8a8b26a418e453b87d620941ed83dd192623a40d485ef07460f7c47a8aa715fe2e6c2a788f1112207ec29d83370606176c22080f503a6264c37386e91282017435287670df20dd40888b27098a0f4a1c6ca810c5223f211fc337009a2dea04ec3a307b60f7c3d28941013a23e411f88f515fe2e6c0fd8891117621e211fc09d11f21eb438e87af0ece1e944a083a307b60f742d1823f05a60b5c4488879104a321c07a843908a2113446c88ed03520e3211fc09d11f2168c3d6871d074615144768b6f047d)) (q (ReplayFast.packedGroup 6 0x14a2478c4b311e129365c98896947f1afc1094a2f8cda03d40914a23808e012c21e423d847a0e4250dc915195e241a4f8c8ff014a24224f1c8ff095e21124edc62b0b1e129412949d38a0207cc29249cf80360eac0098bfa801f1014007843c8e8f10143a3409d813a328223ac09d08e916be04e85ae81870274061450b813a142a4dec09d14450e6604e83988f4702743d149bb813a353a4a8c09d12a1109604e8424850302741404269813a09a2110c09d044126e604e8d1a936702745174013813a004a00dc09d003521ce04e8872803b027400e49ad813a26ea4d4c09d15bd264e04e89b89303027454a41b3813a06ca4aec09d13b5256e04e89d2815302740544927813a249a4abc16302d611dc0a8491d93d210ea47ec5f9112123e62ca88d891eb0bdc43589071aee2392478c353085923660fb83550a51217e17a881f85ee213a3eac62b079218a45e1849d0b1e2c4a2e3c09d15b2207c0098bfa899b096c1ed43a381d6292a089c4c1022101c62f08071022627721bbc3771161044e2f088910bc201c4089837785ea2134257862d0b1e165c58784cb0ae5044e03885e1121a044c1d1818d8c9e32fa089c5e100e2241469185e100e224142f0807110bd036625084b1161d01c62f4811305ee227408985e900e21144446844d112a111c44985e71132036442985c50b860e8c240837711ea225a089c5e7031a0bdc48c85e7031a01c422888e1089a242c2238903119623cc06c88670bc217142e184cd0c0e155408983eb12221cf402983370d4a24ec3b183750a2e0d9c2bd85830afa1c3c2e3862e899b02742f3818d00e2113448584471206036443382d30bc2177c17783a311621204248862d1096352c5c9858f0a16274c2868d490bba10345fd418d80e21134266818d05a6193466444cd831a03644e7418d8bbe01c40c685e111220f0e10e82d30a92153c6ae8c2a872f15f44c8418d81b2218c06c807108a2111c43080d9074612045c988f880e303642f485e7099a2264429854f00e232a446a40718bd2133446a85e9072e133444988950bce226406c88530a9e178408a85c50b86177c1d182ef0902124445888370c5a15ec038888d06ee1f5444b407186d206344f48843078601c41c78035806a05a2421c50117522dca266c0d90bce177c266886705a6210c1e788d0908702742f384cd12160e5c48180eb01b2219c16985df108617145b788e106d60294517874101ea19b452547d5814a0cdc4de44cd8bbe03643ea84cd072e35b443088f111b212bc47448f181b235b44e748d990b617142e186471342219405283370e7a24ec5a285168fab03641cb8d6d10c2218c3ea848107451f5606c8d6d072e21842e285c311b21b242a3854d114e029419b873d1276145c3ea88f910d5236606c8d6d072e21842ef860d0c261934177885511b223e428085dd081623c247cc85b0b8a170c43288f5814a0cdc39e893b150a145a478c97f1796164431648d986d223642ed850708ca10dc16082bf13d214fc17682870b6123661b48baf16e615042ba82c1057a0bb44f48ace872f17a467c839711b212a4476c2f5106d23661cb85e901b2214c2f388990a9e177c3068cf90822193431082f501c50e5e67c85e701b210142ef839706da2364433836b05a6324c4cc847309c62e1246cccf901b235b446c84a911d30bd441948d99ada177c2f380d9072e33e446c8481080a03642f385df10ba215c3ed8863130221ac25084b119be2f2a46cc405114e029c3cf886491ab0bdc44e48d185ee246245cc2ef10a9229e2a7854710c90e5e45c86c9114e33ec30680a7072e216a45cc86711c20b4c62d48a78d9233ec053839b10b5210e433891105a632ca364c54f0a9a216a1cdc39b06d21b223a3c44512391b264be82c10a81189e2a38cfa8b8f1c942408d088b43132c24f8573881634da2b3c4471b65036617b80d8899b1534632854d089a184c1cbc44d18ba13342a68396899b02742268369142e153429f8a290a8215cc0238509065e004c1a483f507110e5e04e836918ba0124111822505822fec56784cd09ca02a4035839081b303642f485e70bc2170c2e38567072e204448d890f1232227433d82f5109e168431382ab0d921b6c472866912760da417788b10e2e153448a8a8919e6146a38bc369191228ac15e8d288c4f03ac1db45a1923607540ef891514f216342ca81470996102c69b8890872f159c06c85e70e8e0e5c48586470b4224442c9862e8b43179c1cb85a101b2242c32385c30b8e077c15586db12762d1428c45a181d616821cbc0d9045a17a408a85c7072e189c67b871711fe2254075884312122bc40ef8caf0556237436d854d071e19a4526484396ea14042a3852511ba07543644717872e03643138cf70c8e2ca44d0871705ea2f0c42446c98b8e0aac3648b3e8e2f191c2e185c703be1c5c46d80eb05ea0aac41f86db127614642bd8db68e2f32bc17a8bc31089189e226844708a223fc46e8caf1212151c2c989d6872f03642e285c706620e5c226844708a223fc46e80eb0e2e28ea1ecc54712f10e5e06c822d0bd204541cb889505b20f621cbc33101b2170c2e3884301d6189c4538b75072e2422453c4110b8a177c46e8061195e242451d85010a8e25fc39e8b730d4a0d8c1bc46278822191c59489a10c4e0d62448c2ef1161) (ReplayFast.packedGroup 6 0xbdc3ca402d821a00b26e8cdd110ea0bbc4514dd18bfe1e9c15889330bf2373e327862b0c521204252857b18c6326443f8d7d85de22b264ccb8d05de3262016c5f51a96349416582c9026608941118d7d062e02640c4802c9afb0c540548067016a35f45fd4dc980a6371e3b1876e9b8b0bd44224dbb85ee243a6dbc59f16c525e62fa89789a4b04a46924d91820a051406b8d2f152d35f60a2816295ab11544418ad513b9353e0da8d4e9aef346c6afca010151353e033807f1a9305ac01c84b706b1346e2fa822506260b3a56ac4551106043456a840d01ae0bbc458814510492b5622a88831a362b543c44d3d813a059268dc4551106346c4124d358c9e230268dc455021a021468d4d2f825e34960da89929a3717d4687816b153604bc4c94d0f968a342e2c781c495ab0bd41778ad510993426206810f01ae27a46ac491d881a043c48e80d69a0b128c2598b389a0326fc3144b33835201c44288b350c6e2cca679c9810872062c0c2816288670d8c219837b009a04ca674c14501ad32fe2cb8274933b004c00e899c996312dc54d4caf880a10ec260842709021372656c067194306d409a45c78756171a038c5e100e132561ab842897230d6c04583c502d52b7e1e284b895ab0e644584ac786ae07dc2934aa78bce2462514c2f71182246a4eac349161d273e0368c1c939307cc4ea499d80361e32071c5c50b821efc39e80e30c4920b638e8cc49043004c00d801d0eb5198e113828304fa0a24645808503ee09b230ac849094a26f42c78aa68c23153422a860c8c1704ac1df45918b3633122b0c4b508591426331821287bf20341778c791161090656a81ac80eb01d4120437780ea02a2120c1b50279038e20c857b15bd01c612080710bd2226a038c3c300e20ddc2ef845501c60b5c69240e38786038c2f482f7113a0bd45e188368787179c2f4889881c717a442983c30bd222542e285470a9a225c44681df05ee0fac17a889d01c60cdc2b0877501fa1cfc3c98cd508310f0e1e185e910a6177c038837708aa184c30685e9112a1f94326862107be225c0ef83fb111a0fac17a80e3066e15843ba80fd0e3e1e4c1ba86151989038e44980e319f10fee22a8369145214fc2a081070256141c28489c107220e3c2d883490137026c1fd43df8bd201c41bb84550bbe18343268501145616421e1c5e910a6170c0fd83c30a8e153444b888d03be0bdc118889d0d8a0ac42b0851905ea038c54243c380e20ddc22a85df0c1a07ec2f488530c9a0f0c446860b112e077c58f86c50562158417a889307be20da305c5e903f60f0c038837708aa177c306864d0a0216462ee8405081625fc5c382f50b2220dc2aecb7b0c590f0e429807106ee11542ef860d0c9a170c1b48beb112e077c58f86c50562146c28c83310af618b41c7838900ea2b1a1bbc5e91031090603885df06ee090441785e705a2245c10e8a2c8483177c2ae83c308ce35b408682d316de029c308836b0872139c4ce82410275157616985df0786115408689b30c2614de2a7855906d50f0e03885df105a14dc1e188fc8a6f01c4169882d0a9e177c30943778a6e15741bb89dc8ac3170c5b3437785de0dda2aec53713ba14dc2ae890d0bce245c4348071105e170c46089130cde182c229844911c6158448283eb066e146c3bb877501fa1b3438f8793163e0dd466281fb0c2b0d8c69e460b9182244c337890d00e220bc08685e7122e20342e185df02c20bd41778905109a22c44ad809913020d8c1b488e307d62e422aec64f0a6f14dc2ae860b0c2a3282313cc9519f51856233885f036e33a2305c55d00e220822aec5370c8e272429b86470c4d14de2ae860b139e32842ef85e711a21154086899d0c2a14dc4d94ca180e227924e7c0710c16208616a89e48c17177c2ae88210c2211542ef855d00e2182a410c55d0c4f01c42ef82d50c170bd417788131036030c31583c90c5212942c789ce8abb193430580710bbe189c410882d08aa043430989b30aba0e14025813b00e220b42f382f505de212c06781b512b5208630585df104211540868613136614dc1654c959a1614dc4ce4c799536256a4bccd4b12b5208629586270c1601c42e185df105231e44158a8f05ea0bbc17e881310362d544108d4b07d6256c05583df104e0cdc28d876d0eee1dd407e8973126e1c7c3c5831d06ea169c0cc83d28c4f182c03886270bbe20b422a810d16ee0dac4d9482d8bce20b2313c6270a02151c64485df16aa25e421785dc8c1701c42e185df05aa182c30488290bce20b417a82f705de31e4409883110360afc15e831506262604505836310420fac64a882b151e281c4138b91866e2e441ba4c958c1214043cf853d12fe16c23cfc4050f3d31e617a82f705de204c418881b05d209a456c880502921e340098c5f8b2e316e25b862c8897112c2a88369165a1502595c2f71655315e17a82ef1071310e00a800d0efd30ae174877f12b605240f8829114ce004a5d7c2f710212e6e17b8906800b0bbc0024b8f85de22a25bdc4a5096e2e1a5b5c2910b2e25525a2c4a5096e2c3a594c41107b60f7257fc21901512bc62bd8b8e952b110c54a8cf695bf0cc44eb4abd8036004c00e801e956316545d94aa78036004c3ad4a9586ae0d441d5801b003a0ca2549c01b003a004c3bf4a818a0a177252bc3510b2a))) (q (q (ReplayFast.packedGroup 6 0x11041ff841906620dbc19b80390a6214cc0fa84fd0b5a30b225cc36b051304342fb82d11a960b241658d251a120854144813300da01cc6af800486bf26bc3e5431f89fa16a4344835e80ff01fc18f845511050c7e03f831f097113fe1658b7d059112e622a89dc87430bdc472431f80fe0c7c22a886886ef0bd422a884c863f01fc18f43398caa131433e431f805a1154171c9170c9e23044898cbb12d104c612d857881972a6c054407f80fe369403f8ddf00fe00b4098873b0f4a1e9c3d789330ece2204442861712e6350c43b88710fbe054c08a85f7021a1124229887b06d621d42478c6b07da142c17184c1098613142208d590cfa0ffc3c1868d14f6106401080f10666032c625899085c72a74153c31b09b904c603f8dad00fe11245cd807f05ee203c03f82f7005a17fc5e287a711a623ec22988e5168e245448c836b089204342fb850b1a5e34243ca808503ee05ac0b18aab0262052400982cf158a1b44535413185fa1e9c499848118721ebc3b387b10d9a1e941f681310982130c262844107fe102c54b8419083612e456282e306720ccc06f8a6b09fe075411882a7040a0b343ce41318f5e1d9c1f687a512e6137426d86410c8606641f185ad059902060d7816280ff0434016808110fa18d443e85f905de01fc45540ad815a176203fc5f71a5e114c22486e10a1608a41658131074201fc00f4317813a1c32135c1f90e1909866e2887a813b0b9c130809d13cd096600a800d0ea5072e18982c505060b9a0e4c04506ed064600a8145157e02a2040c5f701020b2c01682c9051208a40e785f903890206097802d08a6180c3d389330f4a25cc1b584490bf2020442882f510660644224808108a6214417a8833005a0dac6848131025e17e43a98bd100ff17dc500870d06261ab403f4081805a114c1b58d090102072458c85f703f20c5412b893105d50726040812f005a114c30187a712661e944b9836b089217e40c8c50b0bee064416781cf038b177420589510389064668485f705fa0af418f81c903960c5c0c88189088234f42ed825883970a1413f8d1d04de176c2b7844113d234f20e4c1ef0396072413585dd0c5a0ffc240809d124a15e4516c61f156507e616781cd05cd0206016845306d6342409886030f4e11242fc81f90d4e020458c495785e2337249ccc57106902062fb8080926327a449c814e81031c3418a831301011a9e3b482f50f05020600680a901021a9c01c8d3506b2165c30246a783aa07dc2af82f510f621d4353887e8abf20d441d87d71082211441f8b47109107e6016845306d63424098812f089207e42af458b894a05922afc12f0bee157c04280048abf0c7c4ab82cf014608a218fc9570312058a0fcc36b1a12180c3d385f70bf22804386831303f201fc3c18bfb063e1d1437b87710e962d1c3ad859317262e4429384a5096e140c1d5407f86d600340548d4f00fe058c01c89e902920d5422080130bb6162c2af852283f31ab40fc470d859e0b9c368c283045107e60fc8bfb1726129425b8dd907551ab6019816302d6052425b8d0b00251a9e2488dda865f0b4410e85f505ea315c1658a9f1a9616bc0828afd0ed105b606480f2805b00b416880d1843a17d4516402d95aa17e4016887d01a223fc2fa82f7065e243a068c87d05ea211c17788ab0186378417b890f0bfe1ec449b88630bea04346978d7701a227fc1748ad9029232c455e40d185de22ac17b890f05ea211c0618de11aee02ac2ff87a712661ec436687a512e61ffc46188eb022a0c6c353817302da05bc0b8864313b2172c30d861d0b361ab415481dd03ae0ed406889308d5b030c6f08d77010617d468381fb059e2a6c0b182e3094a12dc55e85070da11a9e38681ad0c86190435686a70b96186c30e86810ca6313c15483b49bc30054006801e8e1b06b435686a70d021c34264861d17c218fc1548c4e805b114c01642b98b2e18b2016c02d0572377e42f8ddd910a0be441a4ccd860221ba58ccc5716310ae60168ad50bea0ae441a85f90b220cbc43d459190ea068c248866688472e5418e42b985721642197c9e7094212c42118cdf0bba0eac009801d00360cba2c8c2f50892211215cc5ff0f4e17e417a883f106620ec3eb8841168e34d4424402d999a0ae40168ccd0b211ea604287708b2311245cd402d999a00b415cc44910f500b656a802d199a17e4096cb8f05de193c15c402d999a2b542fc85ff0f5200b4500812d1a3605e446d86bd1536129425b82530f56141c2c785910af137462ff87a71b232f44177889f0fce229445188ad168f0cdc158893303be2d1a666cad5005a04bc0988ccd178a030c2fa84111b2217fc3d3810d0822374443a8783110a00342478d7700fe2a6c0b18aab08ee2ce41e2803903aa07dc6ed887e9ba3104417b88e510221e546bb80851536058c240847709720f1401c81d503ee376c48a4dcf8c9e18ba666cccd1ba22b52680cdcf10e9326628085dd081632640e24005800a1e0a043c08702d53336310802d025e2b5408683a104d217e42ff87a71266340415887830e961d4c18f86f70e8a34d43ad81df066e2d1e28d8ddb168e13e427d8ccc9bb70cdc158893315ae291a680c00d1aee01fc0b584a5096e004c283825b0c9e163c68085789bb3162c0e24dd7867210626eac19909b92f166358bc49ba7) (ReplayFast.packedGroup 6 0x376283813080f307ec58f4005805a001416a80dd0be2184c2a685f105aa00b408680791a660b2a06ec5f105aa184c08680dd00f2033c1b583850c3e0c0409d819305de25846d740798be20b5408689b2800b001443e8dbb000a00b443e880105ea211c17788ab14021b84061895b02a20712002c00511062774002823300f22132119c2f5110501e60028bbf005a01e2040c2f710690016002885105de21546d68851005a01e447440058bfa0204002803382a6255a002c081127202045e2802d140e020456687a501022c6408687a7056224cc4b98033005a0014440886f0c3e0c0432084c1159e3402002c081163200b408680330bee247417788af046611941b48acf19e611e40428665000908ce3d38c991b21020601980810bfa00b43d7876703460bd444085f5021a08cc657887a84671ebc3b381a312ea12442608acf04531dbc43a4081810217f210cc411043107e6055895a81031e9c019802d0102212c41a885f0bea087c0fc81c8843f1044202821999be028c21341f9821a285456781cf93d211e417441c99a6a157a040c033005a072444085f5021a247468d87a30f06003404041c9806600b403c802d0bee043448e88d11a360bdc3d188110f2a02060428cad0152050c0404079940218842fb810d123a01e44c08d1b009602a40da813500ce09a41954033805a00cc0e488ab05de21f20e4c87d100214ac17a88470a160bdc487815112b61b8450081c5836a064409e8067003d0546400895b0dc228040da8a9b0322129425b801f157a019c65082bf15b104b6412888281db0be442640dd8bee04344d984ff05960b241b5821f062a072409c40998bee043409c81370172264a019c0330132241444180dd0c96058206ec099110614ac1718868813300cc295802d0132037443d4099813203b459540dd821a0372076c099006604b206ec5f712fa10141b5843b084e10a4239838109a2061409a4099821a00b451c80990f49028e1ed8844813314ac2fb80a304d501e650085f700f2260418b804b0131028e18a80a281330c5418980a903923282019c02d0bee043401987df10e221dc42888830bfe1e943d387af128a24cc3b38099106a068c2488975090e1384260843b08720ffc1b1841b0832037407683af14f90266016810d0066220c2ff87a50f621b344288151035e02642fb810d026a0134529843908f21dcc1674151805a043444185ff0f4a17dc051c98101330d8c10c404589863012019c10d0bee14ac01988251632011418a80a3059e07e41144045821a17dc016898106c60a22019c02d01320bb40198891021a0a22019c02d0a5601e4022806f02a200cc2fb891d062a07142858788838b14ac2fb810d009a0bdc2ff87b104fa1e944a280a3005a01e416781fb0452073c0e283810a4a2d2c6be41c58bee294c20583870466071443581df122909f60518315059e09a41144151805a14ac03c804500de00cc2fb891d021a26040e4832b043e0b3c17e8d1d09ea176c1c184c10b4614b44b88642808b00cc016852b00f217dc48e810d082204d40c981af036a260402580a9008a270410f82cf062634742ed850508761304268839d06c20e4c1f084df0ec625bc21240458bee260402580a90512224418982cf04fa0a0c042826c806700b429580790bee24740868033008a01bc0a883710656071c167831509710dc608685f714a610e41968479038e0b3a0a8c06f021a17dc01689810ab60722019c1d50a5601e42fb891d021a04d40c981af036a0bbc4c0804b0152054443488b106260b3c0fd821f065600cc3b586cd0461054602580a90bee17fc3d887af126e1d9c019832b043e27fc16740338bee00dc019839307c2137c27084c1090210ec205895b02a205a2176c52b021a17dc1b18a530fd2260421c840b014606bc4f48479026a0b3c02681fb0452175c0e382ed06e210962ff889086e31ec41b88387884a148a04cc02d0a5601e42fb891d021a0264026804500de0e1c1c28a530fd2260421c840b065a028c4f48479059e07ec2eb81c705da22442ff87b10f420dc611982ef06e22152119c6cd05de08cc42a47a1884a149a04cc02d0a5601e42fb891d021a04d40d781b513020d8c02580a90132156e195821f059e0c4c25cc891051317fc10c87a4813317dc4c0837f0132307210cc5a30bee25144b9852d0a6617240fd8b5105fa0b3a04cc52b03ee156a03cc10d0bee0dac52989810872028c04c81af08f204d41678d3100f100b622a802c826717245a840b785e20bbc41a407f85a20014006806d02660a3c0f88219048500b6016807f10fa043405b407380e60a2205bc635100202dc43c413380da01cc0998289835e02a205bc2d100e627dc05b8315015102de1688073140212e2016c453016e00b42248260805b00b41b5828900fd1b4619687a080e701cc36840b788a602da386c2f50e19207e40f88348feb0bdc3c140b7816e01fc016836b0512377a386c2f9110902de22980b68da306d409946ad85de22ba25ccadd15fe0b121bbc5a30c8502de016807f097202dc1bb88828d4f18fc6a185a9168507d62e486310a5d02de03f82d1021a17dc165821503f600b41b58d0909721a9c03681330326264c05580b706de07d44fa436f8fea22020fac5fb0f4a1e9c3d7894512661d9c0c684dd09c2130426184c507c6)) (q (ReplayFast.packedGroup 6 0xa2e181873b0f4a25044ed87a7062e0a2c43888850f4621fa145c3030e761e944a089db0f621b7c4b987a705ee14c448a4137822a0e1416d893105c604dc2878881051626f45e242e38606175c09bc5ff0f4a25041818c8701ea2a5c09b413980ea001416d805905c6218443488510e761e943d382ef1282215464387e901ea0e0c492885b018604e43a94387873217f2171c66500ea001416d830300b204542ff87a5070e25044b982e3090e17cc1b486ad01ea2b3c23284c10bb627643218bcf05691ab62f981d3056e07ec2e689d90c7e13042cd8d968c2b2b3c0e78464890f22043568c870fd2142c07a877f027301bc09c42e380ea34d42ff82e307330c0c3d2894113b61ec436f8115117e21ec5668901190e1ecc3f48a7303fe0324079839900421dc2171c0751a6a04541718317860617fc3d2894113b61ec436689370f4e235c243887485c70c0c2ff87a51282276c3d38115062e185203ac0051326001441b82e306721fa4002833905fa214c3f2805905b621b44128aef0f0a01bc681813d00ea02a412a82e502be279a171c0051136016416d886d05de221c06182e30fd21e14037813d152f064c5fe42e390a6226c171889280b3112402c40ed9306044202cc0ed00b229ee53d884694fb068418e4a7b85ea21f2529c4fd0a5d03b602c80ed1066292617a885081db11540764a1f93061372096c1991ae903b602c8005025a287c076891a943f287c619830305f2227250fc73b0f5e1d9c3d3894b0f4a25cc41b87d71076211442783030c2e123c54e863f098613142298a15907e0fb43d049ff83460c0c5fe412d80b204b24fbcaad0c7d276e01f804103a5270e61c88be8b2312ec32783c8825b04b42ff87a708a6072443d85911069072617a81c8938320dc4d9c2f510d901662248058935f0bcc458499391aa21b24abc14302c9016622a80591b4a0164431887d08a6254600288950ffe243447f85ff0f62230c47588dd0f4e0ac449986df05de22ac06187e9003e008469a890903be0cdc57b8a730a36037c2e48c5315ae0eec2368c4480b3115402c4931973621ea0e3c5ed0a8e071a45cc3d7163520b61818ac30b4620b4373405980b222e46d64469938611a245cc05908a621a439d885111721e9c430885b0706249643280c30fd21d4c04289e7090212dc2528ddb179607540dd4059800a0164181886d000a114c412c3031136224c17b889d0e761e9c44788890fc622345a3889713ce37645bd47e9820e0bb23d1c48f0b59016622980588ccb343c4f3405982a6001408a8059112621ec3fd88bf120a17fc3d287b1171e250436f80c30f6a1ecc5cd80f503fe34d44808a73019203cc01082ed0ee1016602c88830cca27721f1c3ed18a20f4c1ba83e3063a0b3426c86408ccb220c002889b11c6202c46788f7022a34d4489866f066e2d1c37187610f6a1ecc0ff86650dba1b6c39f893b1492146c20a80df01de13e45b246659016233c53980df01de196c4f386950902314407f45d78e761ebc3b387a712961e944b987a28a630ac40ef833714e6376c28d80df01de123424185c9064e2f6c62244338f5e1d9c2eb4059800a016417185310cca1cec3d787670f4e252c3d2897308661e8e3ef887110ea221430b848f153a18fc1f684c3098a1e8630b8c3d167510ce39d87ad0e3a1ebc38f87a512821e9c14a82f707421ecc61b88d311f607ec5a389150a0210ca347c183063110ce2f98bfd07d633140c9843315a5199600282e30e761ec436689370f4e045433288750fe2235c69a848791be077c24346658e761e9c0a981151a6a0c5c3ef861590e221fc0c685ad866e24cc6ed8a47083207640f0840306c3196c34780f0862f1cec3d382b11266054c6e8864f0c520f24315857b0c2a120463142e38e761e9c43687e31112223c44682f7168e227469a889680b3114c00281150b5a016448283611205016600285ad022a016417189df0e760c5c6da40598cca17fc337891700b2238a332c7a7062e201c46588f3110223845a3891085c7001408a86650bfe245c17188e28ee707dc1ad46658f4a1ebc18b89410ece201c479888111c21ed43d98b93040607fc24085d787da314433e865f084a1a4c00180fe8b5b2264171888c8b1705242c5455f81621762298c4550a611506314859713b5071e2808c670a8200440e388cc88d30cdc158851f1bb6146c1dd84830b9213e427d84690e4e18fc13c86bb0421156e0a28d3f02c514c600282da8a0b02146a444b9867e146a243c31d1a0e08dc0cc81ab0406197c33a8063004630fa23cc33706ea136418e4477810a05ac0b1803908ee2b7a212c7a7126630e43d289410caa31c420182b70192106a1cec94112e635ca1c3c303062d0e1618183608707279c25b84a51bb22f2a19cc3030602221a02cc3830c0623dc467880b120a244c44d833709ee146c3b68777128225144b986cd144e17ac50f829d053e27642d6805900be0ce21c1c7a7062e0ac4449889706e30cdc4e143618bfe0c5e3d886cd0f4a25cc4a28941040e289c69684690a620a7c4ec803f0646131407f8691180e31c2176c40d19d10b8e2d18cc50f1e1e4c4a0894512de27f451c889a859709dc05442898ce6018a0a8c1f7183900b635287ac800b00b40a8800484fb06bc09b41c590920bd443f415185a2026209dca910a65) (ReplayFast.packedGroup 6 0xff4371894103ea1be404d8479863a135c2d643fd90fe1fa43f088710fbe0c0c1fe809b066e030c3c18021010a11e407a81d3056e0a7c63886590e1e06ac02f8367063a29841bc4479866e0fac08a8439195a0d8c3bf837502d61c6424085ac840f17bc18184790dce250437c831d09b207d4440854717d62d5c43a41f58dca1f2c37386d3040e07d45a844798bde0ff444085010a8e2fac2ee897f08162ce45c68c5a87fb0c0c2958a2713fa17343be87cb1b5d01be093841500ea01bc47e43bf8bde014418480f503f610e421d836b0bb6288215dc5db18cd08fe13e83e280df136c260807500b200142f787e90b2201bc11f83690c2a2d542a6812b886e04ac2ed83bf0022319a11fc303098a130c1ea823f11be1fc445a81df0e8a1fa4061874b010a368445a87f10982321c29880f5005e00c4033843b03760ff42058013096e165c1e6423f89b6131426184c106060fac11f86e712821b9435286f90f961e2c18e85a70b3e06ac1e9837508f20ccc616423f87d61fa41818c8701ea10e421d804b07fe102c0618bfb010a32b43bf816b026a0aec240823e8eff064c4ae831d02be1bfc6ad862c857702140b58135096e00bc0dd882080df1fa426d8303098a130c1ea8911100e232c15d80c30efe310c30488e100de14c43a2c6e30dce250437282b10cd21be43e5878b17a62a242d389f90cf914c601084c509860f541818115190e1ecc07a8203195a04d4298895d0f36057c5428b588b2316440e3cbeb038e1a3e0618665065511d62a385010bde1ecc0fd853d08ea26fc1958521006e29e22c8c0c30cca1dfa26dc3031586168c113c6e5199d049e03a8415024e033c181861f0c821f44375830903f6014407a829b144e276c177887110ee220426d8b30824f105403a8059000a049c347887710e21f7c30584db013722043f0887518b20da430a859116aa04ac1df8391071e00441a4809b044d1a3e43b88710fbe182c4408beb09b621d2305c3030b4633c432144db860603b41f58b1b033206ac37885a30b3e0f4c34283eb16c634343af876312e61c6c320837506660b32093c07500b200140934393828a2014175825b04aa1a3c0b181650116129400d41c9828a35a400d4127822a1fa441281150f460c0c19d8127105a0722093c0c30fd223cc46b81270e890726181833b022a1e8c06187e9039222e426d802107261d7c3b589410a62080c3d944db86561dfc5aa854d0c1618521c9c393090218b457185970b1e0524009439380de021426e84db03260f840b5813d096e12941c980129173030c3f4875b1222049e5aa8615024e22320e4c0c30fd20c0c46f874b116a077c2eb8bf3111a064c26e8045063a1bec49482b103912236042816b02c612dc252814300261a862c7825b0d4209c23d1c3030f4620b601f803d008232f23d1c82d060603b40d5819907d61bc41e98b1b0b3e22e43d1812d090212342418b630c5a30b4190832715e1222637381fb0cd22c7a412c30301862e4c24086650dee1e8c3a58beb0efe0cee19d8ac28f470c0c45c84b88ccb2e4c25284b7010a07dc318c1bb002512e618180ed07d6343458d819903561bc43af87610b3e1a044a089330d2a321c63480df01fd105603a8005112620dc02c8415000a264c43684c1098a130c25c82fd0aba0ce225cc8fd0bde2ae43f2888f11121f8c25c80c3112e1e140ef80210c12223431887770f022f4c387855d06ca2b9444c8ce10b2118c644687e5111e1f8c08a86cd0a622c7c0fd82050b222262304cb47066e0fac38c879106fa16f41ba805f0b4e168c1e945918bde2d542a683fa8abb1f9417382e904b609540a18b7b019514c649b86cd063a367c544441580b2001429888970b22264c4368305060e223c44487e303be1054240848d090618b42bd8b590f361e443cc86cd05621d9c5448bbd1b9910560ef833905fa2014153876b0ec21b7c3668933056226dc5448415009a030c20c87850662021401c82e704b609942ae4591932621b444788890fc6077c17780cf0186175c2c884810c5a165c2c78b8702922b8c3c2880505d60594142868e8b23030c26e859103261e140a282eb02ca096c5bd45d78ebe1dac3b08973126e0ac43208643063a18742d381ab17a6066433e4591810a137426d8d0d03260f84446816b00de2dec09e83938b1e06ec31480370c120e4a298c005132621b417780cf0973164c06187e90c5a1e145bd81f7010a06ea243c255015110ce1b18cea8393077c53980df01de105c622851a826f31d415a4075826e08cc03a413780ea27fc002815311360be444e8c3305fa0ce44f38ac10b2101d602c811500ea0c0c09b884d10661f5c41d88450e761e943d387af12e6252c3b381c9109e185c2478a9d0c7e0e1426084c3098a212c1718a148393016403a81371066213439d87a512821e9c181883512722b0c643884b01ea18540e443998c3618c46ca4387877e00dc1c7438383c212e219dc6e50f960dda171c97312820b8a18bc5fd0f4e0ac43d289730b9a174414e829f125a18fc28d856506750b8e1b48acf051703d4356427d89ae0c7209cc7a51282276c3d787670f4e24cc1f684330cfa0adc63885d31bad04de09c8dad0272277c09c8075000a0b6c02c8137070e04541c2830300b21cec3d2894112e60a2c24385f306d21ab407a827d1301))))) (q (q (q (q (ReplayFast.packedGroup 6 0x199c472421f88ca0da4145412d822a0e141818405106a21c443b8885110217cc2fe87a50f5e25044b9871f18d62a743f48221098213143c182e3086e10ec010887506c603d46d181d3056e0a7c32c412b81e621440798883000a000c0798059022a21b41818385025617f40d189b08257281c09540f3800a000c02c812d1b5a101446a821f05ee1c344278411022a246c469880f122a077c2fe892b0f4a2f144a087e90442321c45d8795019207fc01080f2843f045410f842708521204198834b05ee0c0c48d88d3101e23ec47286030f4a1ec43d7894112e624dc38f8767190e22ec10183e2843f0e144ee412d8006016450388e905ea00140018059140e23b408a884d070a04ae42585f3043d01d637187c90f6a1ecc31f80f503f6166c576405f838e0cea001c05f1492017c6d6805f1066001403a80590452214426085ef1572214c430811507fa135c26c822710b604ac26b830310ce000c37186e70dca24cc36987cb16a22f242e485cb019e106406187530cca219419e83988007135c0d584c50fb6217464388bb041a082c096865f05761c5434986b50e6e1d044a286df0005089e4298861044e0dd437186e712661a9420a836315f2219434788fc882b0db42f7886107b210dc43283ff12450dd642983030bde321c07a843908760d8c1ff837510ca11d45e84375866e35ac1ba422786da0c0c433836b0b4610e407a82270f690ff642984c10bde2ae426284c307fa216c20a812b8d922fac5aa836902562b3a20ac303194a219c64388bb01ea083421c836308f21f343698ae5082a2f4223cc8670b460c0c3ed885716a2186c490854487fb214c18184c1098a130c1fe8ca508f114c659d82cd0c7d11e64298861060625842f78853190e03d421d85db08720d8c45d81fb06060fac3ed88570a620cdc29a837508f21c6c2468dc68a6b0c7437e871b0c8914c62f7885310ca229c23a853d145a033a23cc303167615121fec3eb0606219c1cbc5a30a8908a602f885100ea017c002885310c208a41fe819903560c0c3ed8857072e11e437486e50ece1f2c5f985218c86190430e8b3a872f0c0c3ed885710ba0fac29087cf0ece2fcc6868481090614c459d86f1072e31ba298cb9310c9148632186410b4e172c2ea82cc87fb017c03a8229000a214c18183fd194a11e225cc6f9063911e642d8867087f321c46288ba882b1a3c43243fd90a60c0c076422980be2184002885306061f6c42e81150b46190c3e887cd126e1b7c37586d3190e22ec106820b063a06640d5812d0cbe1c5434986b50452000e07f83650006037c57281e713890fee20180fe85771f6c42e865f0d2603fc143c0df167908a62d186430f9e1d9c1f58d0d134e31ba103c7d10dd61ed204dc99f09ba172c21f405f80b2017c04d823f040e13040d1849105ea0a1c1818881063a1be438082e30ece08a2143c303038d081e103823f85ea21ea103c4910606068c50f409b8136017a0fac189029d07be2d184c5063a151437c83eb07e20f9c4a2897312a61724353409b800a26ca03cc5a314ba0c7202fc07500b2105402f8845047e01e442782f7013501e603c8834838f07d410385cd144d01e626085ef157220ec3eb830309b6212c0f78849038e20fc5aa854d159e0b8c02386c300f20fea0f7c59314f207dc0f78768847f017c20a807500b2001441a8303108a0bbc06782f7109e182c42585ed022a01bc42487a3107e2d542a6861501ea011c3da888907f501be2a385010b262e4c5f585230a420f143b9405f80be01bc498416d85ee21ea037c05f082a01d4037816d00b2026e26284c307aa0c0c32688850c2e123c103809b0fbe21c443f858112f618942d387bf0e3a2d62103c5a316a207d44b885ea82db0bdc26283d500b205b20e3c3d506060cdc5a386fb0dc61c643b087c9190e1ecc101823e82db136c32685ef11a6203c48c89a1122a184430488e480df017c20a807506060164305864d00de22144408617091e2a743e4894b13421894093c58110fd026e4d0888080df182c08a85ef00de23443088303105a0c0c04d86f90df61bfc4b9871d153a30044698915168e239204dc30305ee0c7446988fb122a23940cc860880df17bc30589a114862464479880711c2123c25c405f80ea01bc02f894f019d017e0378075082a0164002809b0982130c26287e90bde21ec47388bf0ff6136c48181c71202030c3b8805f11b60da42a682bb086d017e0ef83eb024e1b8c37382b10cd21c745de8b1f046e16fc101805f19dd049e042800d0606321c07a8cad08761dfc205813502d600bc25b8630813710540378075000a0c0c43d833b120622fc3fd81150fd2071c48080c30ee200844468193198e0c7437c86fb128224a43d98a7303fe05b2037c075082a0164002812700de026c067829b0606187c37784c509860f5410382870dce2504372871d0df21f2c18e863f035613642cf87df10e221fc5c58990850f2594181811513b6014407a84c108720d8c4408acf10e221d443f83eb066e0dd43908719126e11e2103c0cf12ca17bc2608303050e081c37389410df20c7426c83bf910221d42a38b56850f2fac4404207819e014407a843b081610e41df836b0a6a25fc4dc8b690b622e34045828704e1026e0378127098a0f542608075082a0c0c02c8005022a1f7c438820710fe) (ReplayFast.packedGroup 6 0x26e094805f046621340278003000a34d404d8481112234d4310812f04d20e4c3c4806d03e2021401c82b906b103fe077833f13d601ca04dc9130466213414a830901361be439b875f050e082407f83fd020d03fe1818c8701fe22ea104c4c51ba9041e37287cb12260c0c119884d101a1884471833708320ffc2e5864109821fbc083831d032608243c482691121082603681f10a09026e14a891306120c0c119884d128225cc64388bb04f21dac3b0893712660a1c07f84c503320c3404d88b1066e04bc47140ff9016233c47b811501fe1a4434986550412321432f4279928222ec6438973052a244c1848115057609e2184c0ef067e01cc4ac842085770c0c119884d0c42031c06f82870e820bbc36f88b1138a04bc13481d50f1201b42828193079509e662881fb01ea202c46788f7082a04e410583ed122e238c2a88a0a8273105407f8209160104a602f8005022a0f8c094818d06061cec3d2897307aa250445d8c8713b61ebc3b387a712661ec449b8c39050e314407f841507561a52094c73b0f621b7c0778425138901ce0778c8c809f013c43d804f1106017c181873b0f6224dc02782bb08a6013c43a887100be0c0c39d87a512e60f544a087a7000608b400281151a6a21fc19b839d03aa04e443783fb00da1414094807282730cdc181873b0f4a25cc1ea894113b61ebc38f87a705621ec449b861f06120c34629863f038209e42b4813916ba2d8c1be89f90d090fee310826907261e0a18bc875062e21fa078c3d501e2106c2e583fb0c7e1a5413c868081e30f5406480ff0d221a54346868101e209e401489f6809f017c3108003000a013c482873b0f4a0bbc4a088a9190e0bd407a884504d20e4c3b8866508a601ce0f8806d010a00e400680730a091056330865b0caa1a5407f8093011a3144187861b16c50ff6448812f80ee188413483930f1207c404281bb168a2b8c0a489d50071013e229804f000600141fe880d0c420bd442682ef116209a41c9878900da07c40428505007204a4039c12f00e60d641478a6687fb193c514404f88a6017c3108003000a045417a873b0f4a250464388bb01ea07ec1f18415084a0ff4177804e87fb075439d87a5128222ec64387a71266045421a83fd018e037c201841d06620cdc0e28d7d04d2273c3ad443585522fb2212c6210042078c0e28d7d04d20e4c3ad43fd86061cec3d2897307aa0ff220ac3030e761e944b983d5128222ec0fd8c8701ea1ec436f82f508a60a5417782ab01de037c20a804e87ab0f5c1ea8642809f188441f88a304d20e4c6d0874b00da07c4282812f009e01ca20ac1150e761e9c15883fd06420c9c28d88c687fb0c0c39d87a51282276c3d787670e3e1ec449b83fd098a066408843fd81fe1a4434a86930caa1c4c104820b06ce197c4fc89d087c71cec3d289411176321c181859307c607043d2894113b61ebc3b387a712660aa46e78481050e314421080ff0056109434843e38f4a250445d8c870606276c3d787670f4e24cc3d886df126e0a5415580ef01be373c2408c3b18a203fc348869511de0eae1048c850d010e76158846884330b5c2f7840d020e184c29b843c838f0b5c0e3806d010a340c09e8039036a02a45b7828f197e0d620e3ccb30aaa164c0f98d6280bf001443680050fca188400182f5106e0bbc443826907261e140f8808503762dec0b58a9b035e02a402cc28f1b11000e001887d000636ec02f8003000a016417782f511560cec423405f8006017c6d2415f8606071a02fc219000623fc0028059073a242443e85ef0c42218c44a830303be017c48582ef05ea22ac42382690fd2007c0af83ab032622321d5c303063a331c37c86fb01ea2ee415884650b922d9c46e415f8c4209a43f4801f010a2254181880108160eac0c981af036a0c74268895d0df21bec0af82e3056218b446e857b14a10eae0b1816b028612dc3508abc873b08640018005073a21f20e3c1c70c150e7643188950606164c02f890b0a8e2fac53c89d703ee18141ad421980063694001821910f908864b9894101ea10d435642198006001444a88630606243410c890b00b217f43d282f505de250442388ab190e03d430a89508433086451c418f8bde33e4214834b06d6324c21e818f198108664a48ac2800708641d580031bb903ce2f68a8a8007016400180f304320eac4428cf9094612cc59c85ef080a10a45118c6b0fd2088412d8329010a00dc1ce43ab84320eac42f43c58442101c204832d05ce23c412d80128757000c0798cf9094612cc02c85ef11fa10142148a230fd208841948085002600dc12d839d84e615bc2ee4219800a0864001805910a223a419d8bd08733337c1ed4385880e10240fa84cd04b618b42cb8b1283eb0b9c0fa82ea8677158425a862d078e2a0c203833b0b1e0eaa19dca8312ce08841c98407065a165c2c780128433000c02c8a0701e617bc2028005043221b418182bb0df20cec4408cf9080a0dd625084b119be2ce219dc941073a2a8c69642bb906a0a2e0d1831c8433001402c800301e604b426d82f5140e212c20285ef043104b650388ec825712cc25181c881e703cc428812b000603cc02c8005025908a64a08973056e289454e412d9106101408a886d070a04b40a981a305f224642f984270852120425e83c5028e11cc21b8369044f)) (q (ReplayFast.packedGroup 6 0x22ec6438c85063a06a441382871a6a0a5461d882b061204e2153c0030bfe1ebc3b3820901920bbc3d389330f6219b4153881b115206a453f83a301d6366436b84e1004a02bc210810106e61a5433b8064854f000c2ff87af0ece08243d389330f6219b41538819112606a453f83a30dae366c69a80251422076c44b42a78192280415388610dc21af4148808313ce0aee25b84a504a61eac2c78270854f17fc3d7876704121e9c49987b10cda0a1c15381a914fe0e8c07586d71b361384012842114222ffc080837303b61a443848342854f000c40a810b13cd05e60c8816b010a1e32085c62104d212dc25281c9133a1e342c7825b1575032617a80030bfe1e9c499828b0f6219b411589370192204c4228841035229fc02d818d0215054631f85650e4d042e0d48d9902a1032600185ff0f6224dc085818d05de1e9c499828b0f6219b411587af0ece1b7c49b87a5128230ec064881b06722b340d48d99190a054636b8d7b084503261048c3b051608ac0a883031176321c64282030cbe34d40bc8a730192196407380ef104d05e6145882b13f624046cc8d7b138905460a88179103236a4449410b855a0634085429b8c3a130c320428b864a0c8445f8a3b1039042e1778003021620bc47b880b120a203445880eb12b602ac0e389130cde09e43b58d8d0ec109e607581a90412108c34982790e8236644db81010dba28cc1d142798dbe19b468b81010745071e31082ef116209a45c98665096e12940e4878882170bbc00185ff0f4a1ec43d387af12e619b44998767043208ac0858c3b1386071a085c7af0ece08243d389330f6219b440d810b159908ae01f87fb07461f4a10cc61d09860a9c32041c7800617fc3d887a70f5e19b449982b10ece08240a8817903be071c114851b0a3e173c1d98419043108a619e83af0433209c0d484e0838f077c2ff87af0ece08243d382b10f621b3436f87a512e625bc001822d05ba06fc2fb8d4b12b602ac0e3861b0aca18fc0e7c2fd1891071e4c88305189e1e2a0dfc1df1b3a147c28c8029188a345c06f882682f320ac085890082a31884134866513ce12dc25281c90f1a1dc4085c6d70746366c0ee81d71421013e2a985290a460d3c6114011926e1bac18e87b3033206ac32c4003809e000c6d2400580220542001c04f10fa0014001810b02f106162d1894512e62c920bcc04f000a01de17a8179108d0016027887d009e21e402781850c6a013c002800300ee0e4c061801f03e202140dd803906922af40a484a502d10616002804f00060bd4177884711560e4c061801f00da07c4332808500720d641e38c5a82a3155416b822a80bf101c66c404f80be013c001815105ae0586326899882a30014027805f0892000c0a8886d1106221418182f9106a185c43b88710fbe1f84202822d18d61fa40618783004201b40f88085192a00e443f8331069a17fc62987a50f4e130c4b98229056218fc2e8829d053e0c5c2b485870a2d0546027800500be112400188d5080a192c20882f705ea217c59581611022030c3f4879500da07c40428039069a1cec3d28941190e03d409a87ef13d2054429d816880bf013c001810b00bd05460c284d080bf013c02f89e7094212c46858b3880bf013c001805f0217118416b8107821610142f78bc680bf013c17a89e71a160f6a027c05f10f6017c0278b9a80bf013c0a8888505f2000c02f804f020e0544001804f00be115441a888518d60b5c2f78cb3110a1fa4061887510fe1e0c03681f108ee064c69389971101054617a82f7009e017c0018455020e0b5c2f78cb3109e2cac40887e904d21e54036808503e211dc6818039036a02a41ac828f078e28da083c64d13c103c607e80530a3a106202fc04f0006001438689df132603c439d87b1126e0c0c42f8b2b00be01b40f88ab508ed03c608a8885110620d43ef8871091e17fc0788c6b0f4e174c14f87e9018624cc20c8783020e0cc4036815110fd017e3f480c31ba5013e02f887b05ea013a085c5371395013e027845500be2114001804f10f6042c5c741a396de21d2097cb6f107d017e02f8303009e000c16b812f0346124417a84551a4e17bc5b78cb310ea21fc3b783370ebe1d844b98933155a36ba097c05f0006013c16b84551a4e071c440883505ae168c43b88710fbe1f842f78b6f043232cc43a887f07d60e3419b84f70afa160c085812f019e1e0c30f829b179206fc3e487cf05620a8c344871f0a3610041be872d004a19820e3c04f11fa000c02782d70bde184c29b854f19662dbc02f830302161f5c420883b107e212442583eb0b460cdc27b838d0af6160c3168481038e03d43da86e70dd21b9436987670f96247c1f68cf4838f10f421c83ff098234aa085c5ef05ae184c29b809b0216011c10c862104d204bc19683a5170504be0f881c6813710f40e78438809f000c02f804f01362414181862110f617fc3d287b105de250449b88a9190e0bd407a88450fd209a43b8806d156a04d2078c3030e761e944b9894113b61ebc3b387a712661ec449b80f08137017c08a809b031a220c39d87af0ece1e9c49987b1126e1e944b9894110e21f7c1818d3510fe03c414f828b020d03c61818c8504120a2c078412992e621c43ef83030b9a276435384c105c62202078c2b501e20ada083c5d3053a106c20c833f06c1) (ReplayFast.packedGroup 6 0x70e01280eb04ce0c340e181c10b4e09ea09cc149027109161ea81dd0216258c4a18b08838f001c00881a905de033c0758003038e0e744b08244861b06a45fb820906190e762f880c3035202ac4ad831d002a00346a586fd05a61a6c5a08752848b06a40758245071b2fb41e58740848b06a412289a286e712341f384e0848b24a44998244838f071c115424581d606a417780cf0be20ab4061822903aa0a94085837305a6352c4ad8083052225540dd857b0b26091428685dd07fe366c51d828712220cdc5b788e0848b153c10e824486e703ac5dd83d518be06a41b98481091a2e4c31688650b1e2f2c0a481c702710dce20d842107fe172c2ee8b510c7e190443385a70b3e14045a1833d10c9042e0758bbb07aa06a40ee81d712c61bf437f87010d361c743b38a4b04ce1204246862d0af6083c2dc80f70215083e59d820f0a410a1e2d18643041f135410742678412284420d422997760aac4db85cd13b2123431f81ab898a2cea0a8cc5f02922672085c6611b6d03c628185228023001c310800305ea0bbc40980cf04d2317c00882fd100a1e3456c8d8700250046003800305ea204c17780cf02a20044547810b030503be1668991167613e4343401181de000c17a8813000e0bbc0678151105600440c981ab090203c20d5c62d0b2e163c4ce814902ce058e13382ea81e306ac0cc87d3103a0c243b087910f9203c410c852116763272008c011000d03be001800705de033c077801082a318841348b930cca12dc25281c90f1903be0d581990326188417a881304d21f4c40e882301de037c0c1858b090212dc085899d039220542b1878d0cca02144158163027e08a43af87650bae1a0c38e84d917160542114c7d3103a208c07881510c3a130c10c84010cfe1f3a0a8c9910e5a054433087d103fa1b3458f40f184520f9c2c185bf01e21e4a0a8cb3b0e4a1cb43c586730cc2182436380631835004600182ef019e054440c801111422712008c2f510261f4c40e88230306120408580111029060e31685970b1e2674064c1490b1605a40418267037a060c172401181be03bc064801107e21dac270415180060bbc06782f510260a1c240815086df0c7437d892905622bca143c28713460c264948d8a850f188417a881304d21f4c40e882301de054425b84a50216072440a878d019200340fc41518dc2280431082690c5a05e42cb858f037a26740418d6e81930c7437c86fb0dfa1c044b989330d8e1d9c10c820909c21dbc1f38b3b0c7e172c30d84190e4a1c9c339870b00c62a241a1400781922e6c064800313ca0bdc42f8b2b121e246c2ff87b1126e001c1818daa800f06a407585ff0f6219b409282f711a6203c47d8151004a1e9c4998bbb14961ebc3b38811113a0a1c1838305061a12341b0830903f20c1c5ca86930d6a079c003810086c3009407581df00b601841acc1d717b90c3601280eb1b3610842708a1106e602bc0eb8670850f17fc3d881bf926e36aa0a8c0eb0bfe1e9c4998bbb03521ec4336812514961ebc3b382b10dbe1e944b989c50dae0aac24685cd061a0a1c0df805b00aa1f645ca8150869b186c4a08973056a18fc2d48210854f186c18185ab12c218fa13ccb3b0c7d03260c680c8838f1a6c6a3413983c603ac0d4812512c61be44b98c47054d03260648003105e241448681a905de22c440682f5109a071c489813903aa0d643a0893704f2256c1a6889a84f3020c0dd827886b3078c0ed8003105e2434075880b119e23dc5dd8d990842195c19e87270ac609e65a289e68273032417a884d038e244c001882f121a241407581a9101623dc09c874100a624dc36f866d0ec627141558a4b024a08242708299015e04043498422827303ac0d4880b119e23dc6cd8421148e26dc1ff85cb067e0cf447186d50dba1b644b98a330ece1bf452581250412138426e80f5015e13040ae89171a861a9c338830304f1032606488ff031a04e2196c643062f172c30d8c08838b211c17788ab01d620043ff88c311d6271415588950b9a174c4ad83b5147602ac19f87d90e9a2e5464084988273000c41485ff0f620bbc45587a7126619b43d28973128203ac3ff88c31b321b5c6cd84210b9610040158139112a22ec64380fb18a607043aa413985ea211c40087ff118623ac001882912b602ac69a890903b6195c3ab8b950c822f9c26440c9800617fc3d3893305161ec4336822b0f5e1d9c49b82f5019204e44098845035201141968481091a0c5c0e28309069b0c0c18e432d8bfe1ec43368845074603d407581a914fe21043d787670f4e24cc3d2897304121b5c6cd84e109ba108401283ff0b9602bc1b984c1107e19c40ae8d4306dd04e60c68138864b0a6c24d874f0cba186c320863f098a16ac34043178b26373a186c5d3052e0a6451d80270caa1944348870706860dcc5cb84de861317fc3d7876703522fdc07587b10cda0e8c53f87a712661b7c3d2828700e60aac0ed8309060e284451d82a70a2633f4319879c861317fc3d886df01d60aac0ed80730f5e1d9c0d48bf70cda0e8c53f87a7126624dc3d2897313f20a9c2e58d3b14210a9e0528a3b00ca144c339879d0c361c92143c5d3052e0a640528a3b067e1954339869100ca02340804139800617fc3d3893305161ec4336822b0f5e1d9c49b87a512e6250410482a70606))) (q (q (ReplayFast.packedGroup 6 0x45c78003000e000447f806900de224c41385ef11fe06a418e8cc70df21bfc38080f5128225144b9871d0ece029c46d8559087e1144481809b0b460d8c3218ae50982240421d85db1391029e0d483eb19aa1dba037c893052a209c0d4886105b2258c65386fd12061b1c0378b5512022e7446d4069800e317c00085410be204bc3708a010d7a020c034886105a60a4415d862d0b1e094c0a4806505d602e4132824d048614dc30382c3013501a600080070006209c47f89630dfa1a6c50086e10d7a02ac0a981a911ce22fc3fd8621014e01a408f8cab01ea236c228861503de240a034c8ff12c61bfc38e86fd0d8e1bec15886f912e60aa40738b3f00d1029e38087670df225cc2ce832509b901a646d85f10186239c45f8451123a1dc43328901163e2edc0fd806916a218fc481859b0a9a0da429f40698b92187428d85190b061f12004c4810edd0006000800700120bf41818301112a033c17a812f108d002600180011052001c17a82ef019e002437d86e30f92211c62f80a7112a0a5418e8193034a162c0618801118623ac55e81c900d20e9c4318021161101a60618801157a072403481f1074d029e4238c5f018603ac40087ff118618844ad80ab01060c740c9819700ca2af40e480690ac60e9c0ea81f7004207c44848863174e0cf429080a70dba1cfc6048be10b9609e2053c2ab1a2e173414b863f0b4e222a034c0c310022af40e481bb010a0e9a012c58f04b609ba008c559014d00264998929000e000417a884705de033c62f8003105203ac4008011112a0a544e280090fa21f3449b86eb0e3a321c15a80f901f6070418e8193034a0094240862d1726163c4848abd03c601942058d371116020c26782ca804b1ffc46188eb08361084200802b1612194444586b10b4e079c60985b8801303ac49489c51266211c62f87ff118623ac0048995190e064c0d281970dd228cc0908025090218b42c78abd0292058c0324025804a03ac20d84210b96100431f85a716760d841998670801303ac49489c51266211c62f87ff1186188407a80f9001212043168b930b1e242455e81db08d6052462383b50932078c33087508013030c004808505da007a008c00700020bd442382ef019e317c001882901d620044ad808300221f4449b831d0326019455e858f037618b40ea8481061101962528d9280230bd4423880105de033c4ad8083025e24cc4948c5f01d6188400484810c5a2e4c2c78909157a07140a481d503be311c0b3886313e226b405c82d303862372004c9330612106c0ea83ff0b9606ec3208abd09823042000c001000e00440d480eb000600243e887c90f9e1f3433689330ece1c741158a4b024a0a2c07a81a917ee24cc182830706060bf417780cf05ea053c08580ef106e019441985f1149d002600082f5060e0c0c17e8007002206a417780cf01d6000c03486990d8a1d843c8822b149604945fb80f502162e543498009029e20dc2f882c9059e0b4c0fd883304d632ac58f883f1092164c5c98bb3158212ea004c0090201053e17e88050352042c5fb8045060a0c1c18180c3025e1e1433280911afd042e1f88cfd029e1382048c68516b22edc5d8406980020bd4182830706060bf4003801103520bbc06780eb000624cc1458091106e0ba44f4806907e2042c34e869b0e3a1d8c27084df029f120431d85bb0c59042e2f88a4b168203d4527883281df21043eb8933125203ac18482ab038e12042e98b9314760cfc424406985de033c17486e10be22bbc42087d7126603ac08581d500ca20cc169824b1a960b240c380d316de02a443987690d16053c1b58069049a18ac23e8607086d0246000830305fa001c17780cf012204bc3f14091800e004417780cf00020bf4402800312660a2c18180eb01de02440618c5f025e1e140108085038e07540dd8d87170d071e4998bbb12520c241558481091a17342e887d90c5a0b9c393857b049e167c34340ef85de033c17e880501d624cc5dd8305060e0c0c061810b025e1e1401086651afe076c4478933060a0c1c5ca867d0d9e304c128865701de12346cc412f98be030c2f88ad905d205242e3410b92662eec49483090556120424685cd0ba218b459d82e717b615ec1278687132101960758cab03be07741ac4001800e00440d482f500ca25840d489a3035220ec42087d701d624a44998bbb021620dc14a899501f22714097808f07e20c7437c86fd0e02250434d8767056a04945a084e10382000424686570caa1c9c35c834c825f03ac0d4899501f20a545dd824512c61be437e89410d360ad409281c1004a195c3308a0d0ca20a9c358872716c6071c0f3410b835203ac085831d0dfa1a6c0928b4100ba20cc169812e82170ab40758933125220ec3eb81a90452042c41982d30496212c2d1812f07d615120e3c33d0841070e2ac824c80cb00440d48961002206a40e3800705de033c62f806507e20c7437f87010e3a1d9c66a84e082732c8c316406581d606a40e1813900c9070e01f89950fc504e60d480eb071901960d489a307aa06a40758929126608a415282450272265407c89630df21bf438089410d361d9c15a81250382009432a8661141a19cc153806516c61dba09cc24501d62eec1ea81a912c61bf437f87010d361d9c5258125038612042468b930c5a225c2c78139170d) (ReplayFast.packedGroup 6 0x1044003819b10a2123c0e786210346000c40b81a9037e1dba0cdc411000e123c00188170336073e2088007060621b417e85f1058e01bc0018817039e214410e888103f6123c1438d3910fd0a1e2f886211629073e181886d05fa17c416480f5058e07ec1838305035221dc43887df091e188413d81cf10fd09ee0ec81ab197219f46c7805b0cd506ae24781aa839f0c0c43685f10c9a183c4c28553110221d42d18b5a8357292c34c89331a321454210406f8822001c03781ab039d00fe01f8d8084f317bc2288a8a80ab03a402a41ab910a123c001827b05fa0c0c43685f10c9a06ac1698c83058e21fc0fd821d1a7222020d5c885091e205c0d481ab049a09e213dc0030c9a093e12781bf837e1daa127c885102e123c0d488710fbe0dcc3b7824f10ea09e65a4887e84cf1034087843a839f000c003806f039d093e30b899f0986079c2c080ef13da1892126c48f0c2e1604312897b0f8218ec3b38ce4848f17dc16742458afe24820e7c817110a1f7c43b88830352123c2ff87b1126e073c11680230639073e40b81a9110617fc3d886cd10a20b745fe830310da17dc0e7424394620c72115c5d3181108a65f88a76844308dc627811b17c5071e38087670352071a10fc3d5161203842e6830e83df0c7463686fe83cf0fc4532831c83c7187c4cf84c306e630e407741c789c2011437c86fb0dfa25cc499869b1806108453b8bff064203ba070cc71161101f633686a301c201f40ad41c5860a0c1c1808c0c8387187c30d861d05f61bd4396406f838a001c037885110fa042c0e182fd06060c0443680cf0be20b4c16482e9030e034c0d183eb025e20d4345819f0c5a164c43f41c3800e21f4085806f10a207140d481c3106a260c24880e5035201144ba820909c20dcc3b784c103460fc443a845105a6156443681290d2e2eac58641c3800e21f408581a91306001c43e810b00de21440e281c70902070c43a8b9310fe078c0e08a870fa1078e43e862d0af6258c37c86fb0562284c440897312822dbc22882d310da1854110821e8387001c43e810b00de21440e281c70906123424081a910e21f7c1f5811109822e4c43f83370386033c30f831d0df21bf44b9871b188203ba0e1c62d0386317c18841c78352260c0d480450412137427083730ede13041f8887503461144169886d097204a643b88710fbe25044b9812905c614c415a820d11010716003887d021606a4441873b0f6224dc03788770fbe0c740c68023860e0c0c0d4873b0f6224dc59387af0ece1e9c499866d09c2366433383f1172a1a4c0808123023e008c33841c3894a15ca0e0c875019e187c1808b790bde114431f8daf0c8231640b1c59b06d22c0c2608b2c80df058c085822d000e21f40d4800300de20d424881ab03760bf4181830110da033c2f882e913d2070443f8451123a070c2a6836916aa185421b82c11405070e174888104d62b840c3857b1ac1070643e81a9045a12440d580e50aa617c4116887d08a22dd413580f5193e047c02686990d3624cc3b18b0a8377001c0cd887c80df058c085800710fa06ec03781a910ee21c43ef8963166a1be437e887512e61b1c04d888118b20da411881fb0a7e166c2a284d50c8506ee003887d0216058c0cd806f85fa0c0c180806f10d906ae43a8db1176a1dba0cdc1a910ee21c43ef8963166a1be437d870110ea25cc4998767008a138426e83e107ce0fc40f780ef110231642e5845106d22abc20c409d85fa0c0c180886d10de0b1404e82e705920a0c690415d8bfe1ebc3b387a712661ec433689370f4a25140d488770fbe03942488b7f18c2066c4ba811f0842366410484e107fe21d421184c101ea0ebc38587110d26057461a836502022d344404163800e21f40858883000608b416e85ff0f6224dc0d4831d05fa0c0c683886d03f61f720a7c5f71239042e0018007102d03be31f81ab0c8101a667e8122800f001c0348b9a81cf013412340a78df21bec4b9892913b20aaa02ac0550249001e0348b2b00d236ec073830300d2001c17e8307060a03bc17b889d0be2193442f80a719060b4c63f891505920b1c46880f503f6168c1d18b050da61a72053c2f71b5a23d405382f711f6203c46981a901d62d2448a8a5b00aa016c33e865f0fb20aac36e86db0e7e24ec5dd8bd281df000c4f240e780d236ec42f8003000e01a44f2864d0352039c6d680ef11aa258417b829501d606a44ca80fb01f223ec40788d3021627140ea8163122a32340ed86550cae198438786b9029e24640dd86f90df6250449982b5087e084447282a716c6291a0ddc1a9164e321433e414f96a2053c30d861d06ca1c9c5b1818507ce1d7c27041638bde2d242aa860d11ca053c48c8a7913a60f64466858d0b2a0cc4218842f0026052423f84811b9210820a7c3eb072d042e36c86fd12c503be001864d13ca039c6d68baf05ee03ac2f88c8305a6245463f88d10b4613dc07787d10f9a19b43698a4b14e214ba077c2f711f6203c46981a901d62d442e5839d12b60a4407781d5116e255412d857b0b320eb467a8287126a2c9a077cb510b9a168c15586d90f15039e17b880f11a603ac59a8dab11ca1be437d86fd12e624a4499869b168208a4053c1df16922452034c00100d2371204dc1ef00f101a6000800700d20bf41818301112601be09780ce80d3)) (q (ReplayFast.packedGroup 6 0x8d20e3c7430caa1624201831e824302cc010886b1232057c44e8885101e234c47d82d510623084067885f1022104417e8305060e2b6447a81bb075a04840fc82cc8377361c0a3412186da203c47d815f113a3084067885f01d620440fc8307060a168c03e84d3172a1a14385875d0e6a0fcc2de878f0f361e444a289730d9a24cc5e084c908da100420f895309ee2fd2059cdad1b6a008409082d50c2e01f426985a31842010c09d82f7102e21c40598b511a8232dc3e887c90f9a15fc2c28623126e1b3449986d30e3a0c742de8197034a06ac0dd8c1b046a081433e89910d6632e420081e90056107a0ddc11b045e106c2e7852e835708c411b8205037d02ce06782f705f220d42858871102e185c09d85a3008617c403e82fd06362b640d581bb0af615fc2c28623039e07540f185bd0f1e1e644b98bc1038e02ac02d80b300f607ae13a827303cf095414941c785fa2b643f0887118ee071c2358b39140229ac1fb848683c71f840fc83e110e2185c63b81c708d610045e08b390f9212b404587390799073e43888170b46073c2de878f0f3625cc3668bc11b6208dc02d8c77038e11ac1fa8b38839f0c1c18287e109a60f840df82370d8625cc5e081f9038f130443885f118ee11ac59c844d04ce12b404583cd06aa1e0a0dfc05b00c229a20ddc2fd0c2e04ec2d180430b721e3c3cd8791128a19b4366894b187a189424481bb1746016c1178a5318ed06ee18383050b4608c411b820100b631dc33e84fd0d0e1b3c12841ab90fe2c5c2c084f70b721e3c3cd8791128a19b4158894b160a145c312822f082e049209dcbdb12ee3002021c043007a010409d8234833f05140c68d5701070594041895c831b127c25681c8804336b401081219b6a057c4c940219b5a36d40cf85f100fa134c20885a31842033c0c6888501d600840df88e500c2217c0a9826909fe03d452c812103f61a5c34c82c712e624cc17e832d16a1008647d88d3101e308406785a30be2352c2698915143613dc4b481df0af6160c42f8281033607ec1028d55058e0bf4189892701520644055879500422e7c399865f07e6065c2a2418d8be201f40c681ab037e0bdc30b87df10e221dc28584ff01ea21d403081bb038236bc3e889370d9a0c7411a8c1b032e06941028db883830bf418d82c70d3e048a0dfc4630aa6184a0ddc06102421a5c34e89730cd226d46d741ab85f202020d1c4ad02d5067e03e8d5308ce02620cdcb0515222c7a0c6cd451b4d061e689841e82bb2a6c4bc412988ce3222080c47d05d503de2f88467196503be5a88ae9147103365e687a481930c8c193852c813b11346b6407d80161044003887c80df069433e4023881e0722005c411000e000c40b806f1106040420880070016221403e8003102e01bc441818d10ee1f7c011409b85d22b643f0814912b62dac59c407d80061044003881700de220c2ff87b1126e06a418e8411000e002c4428003102e01bc44185ff0f62057441a822d05ba19b443b87df06020c14183809d01ea363c606406f8822001c001800b110a205c037807d035221c43ef809b0192033c30f80cd090612344b186f90dfa25cc34d81c1185203ba069c2d30345026e208800700de000c40b800b110a01f404d81a910e21f7c06d80e90192033c30f80d30902104c5c9887f03ca0a844d140d38352079c4b186f90df61c044b989330ece078a064c411000e01bc00188170016221403e80d3106a317c07b84810c5a163c0648b3881ef002c2088007110a01bc001881700fa026c42881a903ce03dc37c87010ece011426e837304121dbc260887503461144169812910d903de4b1881681a7039424880cc81371044003800b110a000c40b806f00fa06a443b88710fbe2cd404d896310ea220462c86f90dfa1bfc0dd85ed12e61a6c38e8481090612341b480550c5a210c2bd887f03b22edc5078b63041e1984048c0db01ee090a03ec81700fa0c0c43685f110a20b4c180886f05fa0b246ae881710ee1f843ef82e9030e02a405581a3172a1ad42f8885105a60fac39482c905d2034c3c1802103d604bc0cf883480fb0c0443782fd05d227a417e830110de0c0c43682e9027e0c1c18281a910ee21c43ef812f15de20d40728491195601f43af876b0ec21d94341866d0d461b34499871d1682056c2108b9501220ee43858bf480fb0394655887509220c0c43685f1060e0c140d4887710e21f7c022837309c20fc44908451172a19f4133870b0cf21e0c03e80210e821e6c2108bb7068504062ff81a9136103360d481e7038e0c72005c411000e000c40b81a9001603344a68882819b18843268411000e000c0058621049d002e0cd80030822001c40b88770fbe123c005888305ba08b4011400b8822001c181886d0336000c40b806f05a62144005887f060621b42f881a9091e18843268b4910ea1dbc1f58b5b0eca168c1df400b90ee21c43ef81d903c2185c0668657172a196c34a83070606002c3b581010cda363a066c48f01b6100c6cc81ab0e6e014c06687bd0f3a1444312400b99ca18ec24781a909c201140ec81e106060c1418386610cb6002c32b87150d2a1afc5ca81011b1e0fb41f4827b0d2e0d946228cd10425066e0018411000e205c0d4848f0336220c2ff892f0f4a1ebc4b987670412086427089b110e21f7c18282448337) (ReplayFast.packedGroup 6 0xbd43ea403b8c8e2302018c6470c5218ac1e4858f093a2ce2011cd5701160722010c07d082200842f6803b10d620440188091011a019c2a3850110be2f14059802313ae149413285950b1a051c08085dc804709a41a3834f0f2a008c2ee40b3978a217c08a819b05b214042a385ed11ea0af4189853d0b621e5c1cf83a914f2072464d406781d6204447d88d3101e01f420889151436239417780cf10be040c5448c1f009a016c03380b3113a0a5453987fd1611040e0ef80eb0d861b14363897312520ac468b82ab0b9a174414b863f0706195c2d38d47018f065c61240b387f2256a046c091006200ec435802108220bf41808303019e2274046885f15b223d455881ba812b306c60b408d8602033c17e80eb00fa104448a8a1b11ca217c18d8ad903760fd4033804d14b5019e4d28331174d00c601d886b11f6234c40780210bda01f4208883108ce024404a82f510be2f140db826900ce227404689150a8e140463386630a7a166c01880f50f6a02cc2bd8a7903ee1e546458103051a0642018c269026a00c40fb855b0f2900c6280854714f214942ca803107020d6a059ccb50dcd023614a807d09a6041405985830afa023430e872d018e2c7c54481ff009a04d407a87b50dc624a453980731a99031e14a86c30d8a250449487b314e601cc0ff8d4c811b01f4269831d052a031c04689f915121b0c362894112521ecc3da8a7300e607fc06f865b192d041637c86fd12821b1c3da8acb151102ce0ef831d0166031c2e485190eda2504070c7b31af21ed2063c2950dde17640b8816f040d02ce18e89f9016229d4544406784d206dc233881105aa057409e818d0f2a019c4ad409588ce20442f682fd0606227416a82c7059208941118109020a06cc3ca80b301510246442803b807636b201fc717009228aa01dc61702760bdc01d80210a5600fc0638091022a01f416c819a8123185c43887df10fe16040488bad063a169c0cb81a5012a1e84244862481231be437d89410562075c04889db0fc5024637f871d0b7e1bec1588c0f05661bf43638617175a169c04a8625091230f42cf807d09a6024439687250e4e1b0439881cf18320fca04ac07d09a61f0c3de87bf126e1b3402980fd0e3a0c7460785bf032e069409082350082025435f821301c2075e19083270a2d073e37c86fb12820ac41598c0f0cae03e414f82b681c31edc3e18941126e1b3418e8c1f032e0694070867c818f008401d803f05e6033c30b82f9022a17b403e80c70a8e14040cd87e1106a049c29e844d0b3618fc3e886cd039e15ec53c81d50e2e36c20e7c6171759049e3f08225057a249c6c38ad9023b2ce425681c6818f049c15682f3019e185c17c852b00fa134c43887df106a21fc5d6859f0b4e031c61e86250912047459081e10121047643886530e5e1f7c3f081f913220fcc0cb81ee818f1f0c3de893701fa0c746078197034a025451f81d68123185c5d685a70b3e018419b8b21169e07641f283ef018e189424487271322195c0cb8090818f1f0c3de89370e360c741bc819707a500fe01d8021060621b418080cf05fa0be403e803f0af6160443f854714f2275c01b87e1106a34a40618ad91b0e0cac59c818d028a022c0e782e4807f0c04067831b060e0c1418182fd05f2047443f8547106a030c56c8d871672165453c89d7176623640ea833110ea1e0c0638061169e0fbc01f8c9e823b0c04067831b060e0c1418182fd0c2e0be42f6852b00fa134c43887e10fbe20d40ee8c3d0c4a1204244807900b6047406d80e9082e071c62289270a2e346c5178776823b016c43885ed0a56078c0fd82cf01ea047434c869d05621c746078bb70a11078e02d82350d9628cc5f241dd8f861ef40eb866d01fa07ec60782cf042603d435c86bf1972025402d811c83af1f0c3de87bf0d9a014c07e871d183e08d460785bf00b606fc33e8495067a32e432a8403083d073e12a892702cd066e2268c88824300f408d8bff037d00ee30b813b0e92008403e84d30076354417b82f305f2033c0cd8835036e071c2408120838f030c0b58165010a05143c1419b8af6160443f854714f2275c41a8037018606dc3c18129828a06340b241218c2e18945d685a70f6e1f0c3df8973126e1b3438e831d0b7e05c405885d900c700f40208234807700842f6807d05fa0c0c031803b0fa61f8c23382d505920b1c0848105044a088c37b80a9036602ce033813c80c70c0c010807d05ee21b417e86170bda205c16a8d4b05920b1c094810903f6089405480ab172a19d443f858110e2018c24a848900f30c14183867d0d9e0c0463b8b3b176e13e43c787910ad60ac463940638b0218943e187bd0d9a014c07e8c07046a318c031402180fa134c01080b310d6203c46988fb102224640af85a3113a0b5461088851062033c075885f024201e44ad80ab033617242e581cf040a071c0cb831d0a8a1bfc1d98cb4839f14bc3bd89330769071e0cd85cb072a168c342875d038e0eec1d884c918dd071e2d184c90c861f244998d9a8337168c5a88cb70f9a0ecc673407981d6168c0e385c90c3618744ad86530e4a02ac3c3819b040a19f40cb807902f6090a0cdc19b0a5e16243bc41c78b4601f42698b51196e1f443e689370d9a1c7418e85bd032e06940d581df03ba075c15281c70e6219f41f9820500c2)))) (q (q (q (ReplayFast.packedGroup 6 0x19040c984c1014a188c61c80630b4e06940cb806f0f422f8408d8c1b1971031e2878303060a0c1c18d8c0300aa031c11a8237183607a45688212818f185c61e805b00c206fc21185bf0b7a1c2c3118bf51872106420087a0811b185c0028649008617f43d887a70f5a04ec36682b112961c7461e80c7011a21fa063c6170bfa1e9c4a58c3d0f5a1c743d7871f12661ec436687a512e604ec03e8bfd0c7e19040c98197034a167c2d384c1014a160431185b5100630b4063840117c21c2c1e9841902360dec5fa407590a2185c01080050c9201f403a80430bfa1e943d887ad12e624dc38e82f9019a18fc320831d0b3613041798193014a15ec440886f106a14040e3849f095a04c459c40cd85f20bf4180881710de02ce41a8ad9036e361c08e40ad807a02b203ac61700420014324807d008617f409d87a50f621e9c3d689730d9a0ac44a5871d05f230f443f8817106a16045db81b700ea1bb4052c92f0b7e12045b0408d976e01d618283030c2e160449781d7181e16fc244872d0d82084c11a803d015e01e2021c005110500d60b580850f1100860108035110a21442d186170a1e001403e84d3008604ec44185fd01de1e943d887a70f5a0c1418389450cda1b34499894b0e3a032461e85bd0b7206fc0d58c1b0636188c02a8d99184d00d644280050c9200d2029c303019a27ba01ac5a30c2e001403e88830bfa1e943d689730e3a2f245a88bc105f216f417e84c107c2205c437883515b206dc6c384f1095a2ce2010c885000a168c441887f0bfa16045af4005800a014c03e802100ce191c04688808043001401080530aaa01f401a80751232217c59581f313a629e41e3858d0b42051a03ac2f7006b001401080530aaa01f444088850bda140417c883518d6085c0f989d314f20f1c2c68b39093e052401a804f928e1e0a002c0b300fa019c00280530042155403e80b307420bdc42f8b2b03e61684408804f0b2a16340a340058042001403a82d3022a14ac1b6836b01660084029855500fa10442f7844d18ca285c42f81f3014a176c21e843712d6139c271816480eb01f402980210aaa01d2002c0b30042001416b89e4800b033c156807d00a600842aa836d016614ac20882f7000a20c2067c36d0a560084029855500fa1044067807d00a6008405980f713c9033e40c800588ce32cc0f98005049102ce010805300fa02cc2aa8ca881670084029855500fa02cc442887505f220d463581f30b421f8402785950b1a2ce2027c529009e0d1c0e440b38a560084029855500fa10441b6836b0bde11346328a17110a0be441a81f318d602942ed843709ce138c0e340a58a4623242ca858d002501d62f7844d0c25014e03e805300ce02cc029cbc51b86008403e810100a6203c46988fb110a064406789190bda153c04e889d00ea17242e5861b0c3a0294472846314da2d4c07c80ff0242190a07fc07d09820da4597844b0a7208e411d8b730ada15d413740f98b360da4597854309ca08f2052c29501d60cdc05280ff0e6e1d0439e89410dbe24ec15b82ab0a2e03e40ed8dc080eb00842a785ed00fa01d44728463021204863e886eb087d042631f81630c8101d614a85ed01d623ec469880f066e048432084c10212113403a892912663442084c5ed089a2a8403a40cf832203ac47d88d3101e00842fc807d0b46042444e8295019e073c32187d10f9a048436f86eb0da60aac64682b715ca076c07c8c90839f187430d85cb052a168c07588fb11a601f426984c10cf6073c36a87370f1e0aac2dc82f50b06145432982ff083d073e4a0818508660ada067c29509ee23ec469880f16a21f443e487cd02421bac34486d311ca0adc1ff8ae508c603d41b180ce8213168c29580eb102223ec469880f0bf2134c2f882d30212239433d8c7b109e142c0908b510c86130418b895b04ce1cdc3ca894515fa07ec5834121866e03ac3e887c90dbe24cc15880a5024234520c8c8fb11a6203c010807d05fa0c0c44e85f105a60b1c0fd821d12322c1c3c0877b0dbe24cc158810911ca029452a81218ba63442084c4630021014e08080210c2e160408482d305ee014c3e887c90f9a24dc4a5871d0c4a1224090413d8e4a1ae4108412185a621b418187df10e2160418e8197034a1e842dc405385ee21b4181812105f220d443b87df10e2160430b863f153a166c2cf85a70982014c61e862509021224392806f06062204010807d063a1bec37f82b10e3a153c2f687e10b7e11341f084ed124e086c14782550a7a13d42ed85071b7a34dc0458b3880df065c03740538982169c43683030f8624dc18e87bd01fa014c3db886d0606220443b87df10e201f40cb81a5027a19f419b85171a2a13ec65c413d90da21d423182e28243160430b802100fa168c27b82f710da0c0c5a887c90f9a0ac4369871d14aa145c57285b710ea0cc41b183e10ab2118c1c44109804201f408482f705f2220441a8cc91a4e13ac27481c68213350417b830310da17c46a241018042040416b8d528203008403e8101106222142338d2710be041628581b7027a01b409487948203008403e810505ee205c0808880820b14ac17b82f9102e20d4233850b036e04f40e3806d031a1e0a080c4671a4d033e2f7843c804301f40108067004202ce018807c812312ac2cb862e811b11344d040678c8e) (ReplayFast.packedGroup 6 0xaa428c83710b06347a09cc5f5027105462f3815e82770b54313403d807a0d8207cc61701f104e6222839a807f114401f41358bee2e92099c3d10abd04862f38184820f111c083411d8bc62732084c4a5172503de03887b481bf02cc01080870c42001403e8075018a17f43d287b10f4e25cc49b86df0d9a0ac4020810501aa01cc41984af04d2096463c40d58c4203542578269172631e400a813a819b04cc06640d58dc2046c42484ab093a164c589825b0a060bac0fa857901aa2bec2d9407383be01cc19083270a3501ce18e83d500fa134c0ef8b1f151227e408482ab00e6037c07b81710b92187428d8bd3066e0a22084c5cd0ba20a640b8838301ed041641a84af036e071a080c87f0b160412062c84d095e02ee4068c7880eb1884002807d105e204c25785fd0f6224dc18e81930dc209a403a40b58a022722059c0b30042001403e82f5110617f43d6871d0dc21f840d9844f021a0314255849d1672163c12d8ad9062a02a409a80bb016a09c2062c62d0af6165c2c785bf16720f8426584ec81670bd440b408780420bf41808303018a021c059888681d311bc3c240b3906e157440c4087810e02cc180881b05a20bf452240b3810e031401082fd0716204c4028d8715de2b643c6899d001a07c42cb895b052228da043c0c501660c04010807d010e17f441c87b10f4e1eb425786cd05621c74180886f10aa2e4c4568a8902420c044378b1f0fce22941828303172a1aec0804087818a02cc17e8021010e20cc6c380e8810f01f417e85fd0f621b343d6871d0082021c08e8109015604e408d880515de2e4c4ad813b801a1d6a09cca89024302bc09c410980fa0bf408e85fd0f5a1c746008b950d76042208ec4af0956127456c8b1282130bf4084811b1b0e2b645c98c5f1041046e5c98848821317f43d382b10f621b341828303163e040654289691b95021e60082fd05ce188408087e1106a12bc0db8d87100a28040e280ab0152097412f8783010e004a082cb8d0c5904061748813095e18b42b8815081d32b6462f8bca818b031418189b2818b0bd40624041807a010411a87da818b031417e838b102d0316180886f01660bf4010807d0fc203140558ad90dc22bbc17480a9029605343c1801309560ae2062c2fd102e1f8443b87df060a0c0c03e8b950d761b840d988510bfa1ec4366844f021a17dc135852b15920252031c6810eb2018c5f7863d018a2cec24b8bff02b60ef42df40c58802122c23840b38042001441783031136220c03e806d109a12bc1ef406d800a08ca031c5cb01650086002807d09a60084031880f11a623ec48d806d0bfe1e943d887a712e624dc336893301d203ac0628be905ea038607c864117ce0382062c005123617fc3d882ef116619b4408807d05fa0c0c44e82f5109e0c6c56c8a7f0376013404586e112b6249c14883f7018903fe07585ff0f6219b418d811e81d3018c44240db88021322059c3b5059901b600280631236008403e8831110a217c5958269016622740db844f0bfa1fa43d28795128201b464380f5026902ce134881105a202cc48c821d0bea05742d7818d15fa1e52059c52b089e0412031c2f70c2e008403180b3008617fc3d287b10f4e25044b989370cda24cc158894b17b62a7431f8c3d0b36167c2d38be901fe036c07488711b5e04040fd821d10da074c15a829d141904062f987df10e208b42a1896d10ea21fc19b858114a2145c27d81e481ff2f9c5f08c2e814b030c4068d8705ce201412a825b0f12249c0528b0e81670c04437802105f20bf403e883501862b646c38b39095a022c05981f11aae1e0a059cad91b0e2ce404584ad0fc2071c02c8926814b02140d1406380c6205c5e2807d000a0be444186170bfa1e943d3897312962d4431f859b106a22040db81c70902127c2568625167215ec06e407592ae05e2031c2fd05f201f45e280b3102d0086002864900fa134c01080a510d6203c46988fb123617f43d287b10f4e25cc49b82f512660bbc4598075063a018c0758197034a038407cc61b0c3a033a070c63f0c82169c5f1406390d6203c47d88d3000a246c2fe87b105ea24dc17788b300fa1e9c499807510620c740c986cd0f4a250426980630c36187406782a9046e01344fc80e1113a113c56d40f7815a06b40fe86570d55033e2e58228819b168c29786430b7a08140b9855e80c7001448d85fd0f6224dc03e87a712660bbc4598075063a23ec17a86cd0f4a25cc2698b510c7e05c448c85a7015a2a24031891480eb203c47d88d305ea19b436f8305060e01d407580c797ca0c6c5ca805514fe1f641b082aa80eb0bf44278831036e2b6403a40a585ee0082046c5fd0f6224dc18e81a5032e06743d6871d0f4e0ac449986cd0f4a25cc03e84d3011a18fc32085a717c6088403781d9197101d60dd84ad14790086010888480c71404002891b0bfa1ec449b831d10621eb438e87af0e3e1b343d2897311f6203c03e84d30c7e19040b885a700c6157c05685bf046e15ec0ea852718620cc403a408d811a160c0e1408d8b9216fc28b83af038501d61be88e480c713040c988fb101e134c208815314fa1a143ae844f099213bc279846b078212fa010c85100ea185c01080050c9201f4269808d008617f43d287b10f4e1eb409d8973126e19b4366893312961c740638bfd0c7e)) (q (ReplayFast.packedGroup 6 0x1fc07d817c80d7178401985ff0f4e24cc3d8866d17422fb401985e10bfe1ec449b8be90f4a25cc1ea87a7126619b403e84d300421884070404580aa0dcc0228bb70e4a1ae4035851718fa146a035c331071e0e2402683e117f2025201ac0330b8a03945bf8b710e8218e45434021804201c42f385e90bc2220c4368881006a214463f809d0c9900fe169821d0a92153c6ae85b10a0e04d46934035978a00840388033110a0be441a822d0bce22042f4886d0bc2220c2ef8115082200d4036806b0a8e00fc28083d910ea0d8c599806110fa1134093853d0b3601cc2dc857b14f2275c0ea83311b622cdc1bc40738f1e1e6c3c9871d12e624dc38d80e30c860c741bd84810982064c170406b804201c444282f9106a01b406185e711021f842f4886d0bc2220c208887f0b0201cc62c887508a20da462e878312b601ac1c8838707f2030423b40738066179c2e1806100e501b601a802100e217a44368033110a0be441a822d0bce22042f0888305fa01b443f8547007e21d4599887d01862b640938d87048e2ce408788f90f0501b61828307004218dc17e803300e21f7c43b88710bd221b444285e70b8617042ef8581049a16e418d879b0f22077433682b1187a189428b8489082e2f9403c4035804201c42f388810bc2220c01a806d006608b401085e700e222042f08883110a170c599806110fa066c43f858100e70cdc28b8b4f0eee1dd407e83ef126e1c7c3c9831d06f216e40cb85a707a500d601085e700e222042f08883006a01b65aa8874806b00842ef80710bd221b417e82c901ea00cc03081c0806700cc2f08071110601b401985e900e221b416a803480db00cc0388816808711341e7403588aa0262019c03500661bf44b7873b016500ce0108005010e01f42698043006a24e45df84af0e761e943d689730e3a0f545c98033011e024c1858b270b4e06b444f88ad0c7e16e43548bb7019900ce03e8087006a00cc002802109a6010c5df873b0f4a25044b989db127212bc0364033806600d444382ef10d901b6056831c806b010c0198021000a01f401a893f0042021c03e84d300860014019803500e601b439d87a512e60f543d6871d0f4e24cc4a08621063a032c058808f0b4e06b431f85b90b7a1aa4357861b0c3a0ecc395872d093230e2058c08700fa134c0218005004200cc01a873b0f4a25cc039894113b612bc056ca85015901b6039807d000a00840438033008601b401a873b0f4a250441987ad0e3a25cc4a2883b1082134c18e80cb0162212c05a8849176e033c269873b0f5a1c743d2894512e602c4425894101961f5c05681330af616f42cd862d0956127406e8b12819f023c2d381ad0c7e16e435480cd8c3a3052056c73b0f4a1eb44a0871d019604cc2df407380fa00840198043106e20640db84af0726030c074406d808601f42698087004201cc03680ad0e761e943d887ad128225cc06289370e3a276c18e80cb026616fc49c84af150902b60598073845a010c019807d09a6021c010800500da054401a873b0f4a1ec43d387ad128225cc06289370dbe1b34158871d13b60f5418e8193019604cc05685bd0b7e08dc2cd857b019a01cc06784af0726030c5c9846f0eb5033e425811b0f7612ac24e850102622c4a066c835095e071a065c16f02e2173415b4035905e21340db84af0726030c01a406d8042010c0198087000a01f441b889b0fc617fc25787a50f621e9c4b989370dbe1b34158886d00e62932021c0430dfa25bc2ff806c818b25cc4a085a7040604da03ac973128205dc0ba89d9056d010e17a804306be021c18e81a100e901fe0bd807f056e160c19e85d10a2d01fe1ea84c702f60adc0e985cd053a18fc5a8859f027901d6021803300fa134c0438021063a05540ab819500fe1cec03a87a70f5a169c499871d019501d639d87a70f5a24cc38e80cb0b4601d44288881016a21fa03ac73b0f4e0ac449987a512820f5403a886d13b621c434285210eba031203fc195010e0f5403e84d3045a1cec3d887a70f5a1b34499871d0082032c2d386850eba01fa065c3d50c8618fc2dc85bd0b96186c30e83b3083e1324190898e818b24cc5f7407f97de29dc3204075867a160c0c34033818a01d40668033004201f426980870196315c17784af019e01fa05ac54b0169033e44f88b1114a18840678b9880ff22bc10e85f505a2043452f89c700fd032e0628075019a0b440438005110621bc30f85fd0f4a25cc0688dae818b01f40028021010e01d401980cd018a0b4406f80d50dc204142578a0101950416197884a81ab17f43d2897307aa251431084d30b46032406780d48197057440480ca81630f542d18b510b7a16e406486430c3618741d980b102e6090206fc07d004201d40198104819b054c381815301be00cc03e80870042033462b82ef17a212bc3f385fd0f4a1ec43d389730dbe1b3415880731731033606f8087063a2f44010807d006620d425780df10de187c4388153055a188426980870bfa1e943d887a70f5a25144b986cd0e3a0f5402080cd061618fc0b8859f026602b42df82371836025435c874302b621fc2c48ba902120eb459c415b83c21444151865482a7037c059c005177d00ce059803280eb2db401080b3010e01d2067c73b0f4e0ac449987a512e6168c27b8b510242190c30d861d019e) (ReplayFast.packedGroup 6 0x21e2028a170fd62a52036c03d00da01fe63582f9010e20d2036c9af007a11640078025022a01b46d6886d05b232240a8888080db01b401e406b8982324a01ec2f70069003e0128055011a00f4435806b022a01fc22385ef001d01fe169816080d702340358055007a21ac448845905ea213c25488110112030c4c584090f2a07c4042807f02d5024e049885e807b01ac04688e5004a0154030803d121e06a417782f51162111c48a81df01320bf449e4099909e204456c83c51375025617a898b109d024e254881101120c54189892718aa02a2047c2fd06020224458408d85ee01aa044c3c5131501ae035888480eb018438d898d06f101ae02a8025022a0bcc17c88b100ea111c2f78851106a021c0b082d3001f01ac007408781861f8422c84a9131610241e2878303e202140e3807f82d226b4573407585f201540128115045a01d42238405001e0dac16c8835131603ca03ccb1114c2258a03ac2f311620be402a85f1088e101451188351316018c1b580f300de0c5415f8ccb0fdd01be67c8ad91a0901b617c87e1106a12a43708927038d01ae29b8db2801f111c2f7800e80c7111c2028c93170a11cc2134055806a01c40028b9a80a3165c2c782af161d0096012888300c6014402a882f00e2000c22d82ef11620bd419d884c80c70094441889100aa0094028888300e220bc00184a705ea02ec4264055804a277a01bc03706510146012804d80022412022c151113900f642f841109520eda012c025007a0114038800300ce217c2548cf8808b013400180451946221201fc03f10a101362f385e9110204ec436404598d60be441a81b70952071a01fc15110d900f6012803500e2001400182f700ce241a01ac00110f500ce2d18ae50f021df437587cb01ee2a8c3214025902e35444188071000a209c01282ef1036019c17a81831025009625a802480632624012c2f5102500060198001006203ac01282f500d500960188025112100c60008025004218840198115082221c443b87df10de187c01885e10bfe01f407787a50f621e9c2698881128225cc49b830b0c7e19045f482f10b3620d403584af006a00f40cb811700de1a140288cb90eba21b42fa821d12da21fc06d82a0807b00045fe8030806b2ad40a04031800200cc44180050bce17a4440886d00620274069854910fa0fac2cd81a90a8900c644180050bd221b42f388810b861f7c43b8871000200cc428803110fa06a4599896318b221d437d86fd0dfe1c042288b7506d224cc158869b0d8e1c743b3804510fd00c644180310041000601280210066104417e8307060a0c0419c886f1162227c3f388a500e203ac00085ff05ea03fc269831b0f4a1ec43d387ad01ea25cc33689330e3a29fc07c8063115e00d40398bd0806b009418088b1060e0c14437831b006601c42ff87b10cda29fc3d389330dbe24dc07588a50fce227c5f2803d00aa302c21140258042188401982df006a00942f085ff00fa1e943d887a7128225cc49b82b1007e01ac1ea8be901d61f8443887df106a12bc026822d038e2e4c493819310fe09dc370886d00da0bea026c021004a178403e8035006600fc03580eb106a12bc3ef88710bfe1e944b983d50f6224dc3108851063a02340c98100807f00942f080330bfe1eb438e87a712661ec433687a512e601f401a8021022a104417e8303060e0c1401f80eb05162e84026831b023e29fc07a8075106e20145778785010a12bc3f282e704aa249c0b5407589a601cc5778ad9180203e4031884b1012201461540738bea087416740638b462f042de80af17c5013601980250bc217fc3d8866d007e03ac5d0811508221e9c499828b060a0c1c18186df0bf20b74026888f018e214a026c2fd05ce1f7414181cd1a420b2407a80fe807f0c0c17e8035004220d44368805007e030c04d81f10f0500fe01280210bc201f401a8835095e0bf4181886d05ce201450087e1006617e408a82dd0fba0a0c0e68927135236143c14025804a177c03885e70bd2220c4368881007e00cc0128071004200d441a8883178621f42f388810bd221b4599887516aa114430a82bf025d009601a802100fa0014426804d095e203406180630f1202140128291051e02a449380658286059a031c80d033d009640681f1010a0094136827504aa165c4938065161d0136010807d006a001442684af0066220c07584d3009a18844348b93122619bc031831d06de1bec053857d125224cc11582aa80c700144348883004201f401a884d095e00cc075804d1726244c40588cf11ee040c544811900c6226c07b87fd14e5018e002802100fa00d442684af0326203462a895a809b00d401082fd060601340388883106a04bc436404d85fa00d403e8005014a213201ac033033a01cc2f085ff0f6224dc18e82f5060e0bf40198073033a03942f085ff0f6219b4092804d180624dc593807d09a600d43f082e705d2095412d8257027e018c055805d015221d40a5814d0f062ce40f88349011200e2031c8770bc217fc3d3893317da1eb438e87b10d461e944b9896f00c501ce01a82f5110600142f385e910da092c4404035806606740398bfd006901ce01980e5033a045417e8303006a17e42f085ff05ba1ec4336811f01ea0bd443681cb107900d60108233000a01c401a803110f901b6379868100ea))) (q (q (ReplayFast.packedGroup 6 0x2414a87e08013005c006801500f2019c22287f3010601242f280170bfe1ebc3b3800d002a007c004807f002e00540068049006617942ff808300ce11143f984050f5e1d9c3d28941003e021c024804b0fda1fdc023800f101217cc0898440810f005c00a800d00ce11143f980490bca17fc3d7871f003e2a3419883eb06f9020e00b8033001a00540d4801e80d3069c034402b823a00ac28b4067809217942ff8017001a005403c804b008e10e426087a512e625f4033807f86060122001c00300931f94050809f012e012c024804700fe0b3c17e80070bc2020c40880010d7a1014220873b09822baa041c047000e17e4050809f012e012c00086bd12fa1014221844109a211cc4f3407f8bee1f9203dc017001a005403cc0010ee1019e2f98377001701ec4258d7112320004481888105de22bc005890b094e18b42cb858f15262024033400b800e35c448c800b120601ec03c884a80fb01c403e400b89a62204038800a80f70bd444040038bca000a03cc4b500eb134c2fc89e680df1864242862480db15ec51a406b8f721462033c1490049018e2d282050a650176385873280af17cc50440558002209a002c5f9000901462218cf6809b10140364045894635ba021c0850072216412d826c807b1634078400f80ba015c007403b85ba0b2201ac47b133500960418168802300440008827004a21140db8035095e21ec5c780c302d604a43d44035800224c2019c015001a1e32012c001047d004600385e10215003e15a82b7041a082c5064007800e0044007800500cd001e00280070022003c22b84a700a218b2008c00513bd003e0268005800e114401a8405001e348c66d8369031e001c012800508a200d4008800f1a46336c1b48363080a00ec01e82f500662a0c42440338bde10140198a83109500ce1818032807b0094003800508a200d4008800f1a46336c1b18369025a00ee43b87df10e2220443f886d10fa0c0c0d4803c801f001c002800f0ab20112007c007000a00d42288405001e0bdc04a4035800a001c2ac8055000232a4046400f80fe2212002c007004a003c01d845d080a00d466d836306d2001443188530606063c0d4886710ae1f6c42e8865007b2b94090877d0df21e3c3e58be9164e33d41f3858308bd00160038025022a003c01d803519b60da41b1800508ba00f416c8b7719f60dfc67b84b5008602dc45840438352010c18189c080870f0c4b186f90dfa1bfc380894112e60484363871d1196201c44c8911183e031410f80ab00b62f5c507893d00f615ec0ea81ea806b00ec2028007000a17bc22e800f008600d442880630e8e12c425087eb1795018e03788908087010c5aa403580761014003845d001e063c012800f000e001401d84050bde1174035806300de22c430f89630df225cc01a406f880a1774541806f0a1a00640e8805f03e901be1d48577029e07d2035c2fd060201e44584063921621f448489690af60bd44b38846807b242c0a88894807700ec007c075000b001c012811508a200f4408888500e200144838405001e09e416c8b2b05ea217c03180c319a60afc1768794801f00f44428071000a241c003845100d6003c0498b2a807b001c2288025022a00f401d840504f20b6417b8c6b05f220d40618cd300de1e0c15f82ec80f32bbc2ee82e704b6143201ec00708a217bc01e8405144601e403582f705f2220443f8835011e350203cc40508a2359a035c54d06d20222031cad9078a2ca421340458c9a2c72021c54d0271003e43580451231001e007800700c6010c033c9e71a160362031c007001e00043fc4043809a001e00780071a46111c66d836b0bde010c20282f507322812021c40506ea281201ac2ef1b5d001e003800f0bde010c2f4800500c621ec2698647089a32a429b8a1705ea278c0488d6504a5001e003800f006a00040338860806b001c0078067006900ee000808c806b00940078007007600d4043800111fe0fac03c81a90a8a0d8c2d183d91205001e007806b013221440388007088e0bd450388328133214403880051a462182046c87b00e2018a035c025006a003c0468099088e281c4fa8b89063a1c043b38a7b00f204441b1806a8133021c030800112021fec45f88ff12c606a41f588bd0dfe24f40768545066a145438e84c50986283c59d408d80ea003a043c00111b501d63238ca30c560f243148001093a163c1294063800e21ea01ac025001e0c044588063006a019e20284470bde1774280836b0132129c043403580ce01c401a4067800a21ec01d800680c70c0c0318043088e10144c3810705a604b443640438bde00d40388007000a010c169889280c7018c43a8071000a236c2238a0713e5018e2f7830300ce111c2028a23130e281c5c4806305ea023441987bb14c601845128c9e80c71014223886d10a221f441a806307d632ac1b1815900ea1d8a033c03500e2019c003408d908e0e1422c898680db110c4c5400f93be01b4046800f0bde026c2a3809d0ace241a04ec00500e2221204dcaa7000a241c2238098811b01b40078001120e02342aa85ef01121e7c1b5408d80da0004483800f10d6023444e85ef02a21e7c48c408d80da30844588001120e1164049888480db01b401e800f011a2f6404cc405031d0236223803c80db0bdc036408988b210146498ced18c9) (ReplayFast.packedGroup 6 0xa202bc0a7014202b46264045808a015c033401d8c061e9c4a5806f05621ec4336806b0a3e146424984f9003a009a01ec2f9006f001400dc00311090016003805d0bf200dc5ef8089007a001400d8407013d00ee00385f905fa0c0c01d886c809f000c43f403d8b1e020a01bc0050c52330c2c7801a802b07cc52b803d167200542508b92802b07cc52b803d167200dc01a800d143200540274037910a07cc52b803d1672185c20380070bc2168c39d87a512e618f417c84c1009600dc23f405f809210b200cc257003200dc175404782ca011a02bc1af008d01560428046808b06d40234043896a011a01cc4b3008d00de0a48046805f0514023402b8bce018a012c4f70055008e19080ae8043314c00340138a0601b2008c037008d001625882b88007001c00185f900ba0bd402386b7000a12d43158bdf18be006c02f8087007100162c7896700b9000e17a82f71656000c0028011113a0c0c17b800516560bd40238071002602c40a3808b02d6064c18e86fd12de02da009c2f705ea001401083dc8023011c01083dd0089001659582f5008e000c17b80c3101e234c038839f0752096c6b48ad90392050c17e8795010a015c00280ab1536001c2fe80210f4a1ec43d6896f004a25cc49b871d0026024418e8915199e0a6c0cc85a701722cea002c2f5008e2cac06182f7073e0ea40e4879504b6000c6b48143010a015c56c82fd022a01c4033807300aa0014017800700220b6c4a681930f8d004e0fb801280070bd40238b2b05ee030c05180230f2a02144f2806508de05a40bf8029013202fc06180230f2a02140b4846f02fe000c136804304aa02d2001ccf912361e540ea800303e210b46d6844513562392032cb2b05ee028c20882f507ba096c4f28047012206a424080c300461e54202808d00060194214408d8352101404282730af6019466988e50ede0fac5c04065888e1114113891a80bb000402c405b83e6095c059405982da009643d8095129e22a4483809b00b62184046887b012600940458a6700b201f401b8064804b253c454890710f60094061805b10c21eac00d858f00b900964a780251151026e48380070bf209845ef8540812b0bd4023409383da07c400f82f5008e0514175825504c600dc0b3405d85ce0bac0c482f500fa011c67f8145003d016e43d80070bf2024c2f085fd0f620bd4023890103be1b343d68011120e26ac5448c1f0a82016c5ef809b150a0172049c007120e17e443d82f50d6e011a040c16b008d01b62c68ac680a3043c202805101ad012e2518046807717dc025803a80af01f40f8826c807300e402f40498122011e41a82f7000a213439d884f0092000442287a7056200140528849008e13dc5ef809500ad011e0528849106a0014426873b008e0bbc41c87a7056200044228081109e0e14024806d17be026a036c62d00da10aa024c0010c5202743154047817620cc00a8005109a20d439d87a70562000442280491092217c62b8385008e17741ed84f50c5a0ae42bd80931625012641a804910bd02ee41a822d0f76029640f8001108a001405d40a38002241a04ec58f01450156142827f04d900c640b8d511062027400385f900aa2f7c018409d9aa60154041858f01120ae400d8055080e0224213809500a9024e28b83311439023e2fb808e80af022404182b90af6163c00d85170662015a029c053000d020e044862c80ef178c53740638b460fac1f3894512e601dc031863d0b92186c29680a5191d018e2d183eb07e20f9c262808309fa2d0c671806280d303d4034408f812a257a03bc4c319ad00de01b808e8053101404f4027868200a4013812480af12843914045953601ca01cc089143a02741ae809308dd004e1ab80850072011403b80130b2a015c5358a37017a079a011c12b0162008a05dc8c117262f7c044405d8e3a24ec28f805d0b7d02e62c180a8811f023c03340b78bfa001a026c04d153900960a48acd10f62e6c6b48025094a12dc12940b58172019a059c21515e902c60a48024806700542028032815f0d0400ec70b003902b638483408107020c4a940a981062d62053c0831321029604187248143020c33e401d81061c9a00dc01b003a004c00f405188fa1772019c03300a1027e04a84268107020c43b409d811218aa04dc08913c5026626981bc812f134c2684037836200da04ac443006d024e2758036812312a401b408f837200da046c4af006d02262538036810f115c01b4083800a23dc1eb83d100e22a62016c06106f600b4300407d85220a3c0334037806e21f203bc25b0b1a09ca01bc2f7006d01761d7834100ba0fca01bc87d006e001403b890e806f01f447f40198032095c06181f48007000c01b40258006009203fc0030da101ee001832880f3000c1d2407580060e9a039c00312b5019e00180a880af0d4c6df4051888a10da00fc007003e1fd43ca401f8f060bd4001862100021dc419483a71652015c028801e80af000c00087710c420e9c5948074809b1784003400b80ae002a025c0730015012605a800a808f337c0054035842e002a019c3690015005e10e800a802b17cc005400f8aa2002a006c50100150026295836a8007001c00180970142027c00486bd08860054026804b008e10e401a84c100920ab462983190c3e0ba45524009882201ea001c0030092)) (q (ReplayFast.packedGroup 4 0x601e80070002000c4384001800a00dc17b8033006e00840008059001e24bc179848110de112400b400f801e00dc0188029035200cc49784850926013c39d87a70562009427b851700321eb438e8bd48033013c39d87b10cda1e944a280010046009c2d4870700ee1c141b2400f805200dc007800100b2008401985e10bfa1eb438e87a512e617dc49787df090a011c18383050151005e00c86e10089003e019803700020164007803100521cec3d8866d126e06a400b8061024603d401d8daa802f00c402780290e761e9c1588c0f03521ec43368c030f5e1d9c3d28973125e124c2428001003a00bc0f08307060a00ec016806900ad003e01980370052008439d87ad0e3a24bc24082f300020164428801710de00d400f8aa90062013c014873b0f6219b43d289730352000400e887503aa003c017803b01ea0604091807d01cd00be02684c1005d011e02684c1080a112455b40218066000c01b86170052178443683030bfa24bc3d88021126e09f2019c345006d00b63ef85e1005217ec3d8866d0982135c016802f0e1e01845208d830ca900b62f08029098213541b3802d005f00cc43a40298052017200cc019010210b40238055005e01ea014c0370052001a008c01f0dc2004200fc047010200bc02a801e8053013c2c0892f0902) (q (ReplayFast.packedGroup 3 0xc020802510a1000600280150036185c0038001009203bc0018053199a21b401180108003001400a801b0c2e000c0298bc510da000400685f7080a007c00285f70012006401c804b1672005c009800b00e9006600285f7080a002400c8a8d00fe0074005810f1ab2005c23d80d6804b00ac2de4021807e0012007c00f010e017a00bc01713710016002805c802b010c010400b880a00540878d590016035a00cc01915190056028807880030054000401380260002011c05b000100865c98000803f2a04000401d86a2000200cc3570001005e2818000801f0d2c000400d8aae0002005c18b012d0016000800d0015) (ReplayFast.packedGroup 1 0x7a01740028015000e006c30b80010e761e943d887ad12e61b3438e8bc10982002c00780090006023c010400b800a179c2d189450192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2450808 : (runProg 6 (evenMask 217) (s2450808,get4 s2450808 0) p2450808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h28 h30 h32 h43 h44 h52 h56 h58 h63 h74 h86 h89 h90 h107 h122 h125
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2450808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3926,(R u1 Z3 1),(R u1 Z3 1)⟩,Z921,(R u57 Z2070 57),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58)⟩,⟨⟨(R u86 Z285 86),(R Z4029 u90 90),(R u86 Z285 86),(R u86 Z285 86)⟩,(R u71 Z1165 71),Z2329,Z3386⟩,⟨⟨(R Z519 u43 43),Z4134,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u63 (R u32 Z1557 32) 63),(R u121 Z2516 121),Z3618⟩,⟨(R u71 Z736 71),Z1848,(R u56 Z2764 56),Z3792⟩⟩,⟨⟨⟨Z35,Z3948,Z35,Z35⟩,Z956,(R (R Z2143 u44 44) u58 58),Z3158⟩,⟨⟨(R u71 Z328 71),Z4052,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1253 57),Z2361,Z3439⟩,⟨(R (R Z570 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R Z2588 u122 122),Z3660⟩,⟨(R u32 Z772 32),(R u101 Z1895 101),(R u56 Z2810 56),Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3969,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1006,(R u107 Z2222 107),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4086,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1375,Z2382,Z3506⟩,⟨Z618,Z1734,Z2644,Z3715⟩,⟨(R u1 Z814 1),(R u101 Z1933 101),(R u57 Z2919 57),Z3878⟩⟩,⟨⟨⟨Z161,Z3990,Z161,Z161⟩,Z1067,Z2265,Z3327⟩,⟨⟨Z451,Z4109,Z451,Z451⟩,Z1473,(R (R Z2461 u44 44) u64 64),Z3572⟩,⟨Z687,Z1763,(R Z2699 u120 120),Z3759⟩,⟨Z880,Z2011,(R u63 (R u57 Z3000 57) 63),(R Z3904 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3930,(R u1 Z16 1),(R u1 Z16 1)⟩,Z928,(R u121 Z2100 121),Z3096⟩,⟨⟨(R u86 Z292 86),Z4036,(R u86 Z292 86),(R u86 Z292 86)⟩,(R u71 Z1172 71),Z2335,Z3403⟩,⟨⟨Z525,Z4147,Z525,Z525⟩,(R u63 Z1566 63),(R u121 Z2529 121),Z3633⟩,⟨(R u71 Z745 71),Z1865,(R Z2778 u22 22),Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3953,(R u1 Z44 1),(R u1 Z44 1)⟩,Z966,(R (R Z2167 u74 74) u122 122),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4056,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u30 Z1305 30),Z2368,Z3470⟩,⟨Z579,(R u101 (R u65 Z1692 65) 101),(R Z2593 u122 122),Z3666⟩,⟨(R u32 Z777 32),(R u101 Z1901 101),(R u63 Z2817 63),Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3974,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1020,(R u107 Z2253 107),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨(R u1 Z389 1),Z4092,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1390 u89 89),(R Z2404 u43 43),Z3512⟩,⟨Z635,Z1751,Z2676,Z3742⟩,⟨(R u65 Z843 65),(R u101 Z1939 101),(R u57 Z2923 57),Z3882⟩⟩,⟨⟨⟨Z179,Z3996,Z179,Z179⟩,(R u86 Z1115 86),Z2269,Z3335⟩,⟨⟨Z455,Z4115,Z455,Z455⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2473,Z3578⟩,⟨(R (R Z703 u74 74) u94 94),(R u107 Z1799 107),(R u37 Z2712 37),Z3763⟩,⟨(R Z889 u22 22),Z2026,(R u63 (R u57 Z3012 57) 63),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3936,(R u65 Z22 65),(R u65 Z22 65)⟩,Z940,Z2117,(R Z3101 u122 122)⟩,⟨⟨(R u7 Z306 7),Z4040,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u86 Z1220 86),Z2342,Z3424⟩,⟨⟨(R u107 Z538 107),Z4153,(R u107 Z538 107),(R u107 Z538 107)⟩,(R u63 Z1572 63),Z2548,Z3645⟩,⟨(R u71 Z751 71),Z1869,Z2796,Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3958,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z992 u24 24) u28 28) u52 52),(R u107 Z2201 107),(R u63 Z3225 63)⟩,⟨⟨(R u7 Z343 7),Z4062,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1361,Z2372,Z3488⟩,⟨Z592,Z1712,(R Z2618 u52 52),Z3690⟩,⟨Z788,(R u37 Z1907 37),(R (R Z2856 u120 120) u127 127),Z3864⟩⟩,⟨⟨⟨Z153,(R Z3981 u90 90),Z153,Z153⟩,(R (R Z1044 u5 5) u22 22),(R u107 Z2257 107),Z3317⟩,⟨⟨Z410,Z4098,Z410,Z410⟩,Z1428,(R Z2432 u127 127),Z3524⟩,⟨(R Z651 u69 69),Z1755,Z2683,Z3749⟩,⟨(R u65 Z856 65),(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57),Z3886⟩⟩,⟨⟨⟨Z183,(R Z4020 u90 90),Z183,Z183⟩,(R (R u86 Z1126 86) u94 94),Z2299,Z3351⟩,⟨⟨Z461,Z4121,Z461,Z461⟩,(R u32 (R u30 Z1503 30) 32),Z2485,Z3599⟩,⟨(R u7 Z713 7),Z1822,(R u101 Z2736 101),Z3778⟩,⟨(R u86 Z902 86),(R u56 Z2031 56),(R u121 Z3029 121),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3943,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,(R (R Z2138 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z320 71),Z4045,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1245 57),Z2353,Z3433⟩,⟨⟨Z551,Z4160,Z551,Z551⟩,(R (R Z1604 u96 96) u127 127),(R (R Z2563 u52 52) u58 58),Z3653⟩,⟨(R u32 Z768 32),(R u37 (R Z1888 u5 5) 37),(R Z2800 u120 120),Z3831⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3964,(R Z87 u74 74),(R Z87 u74 74)⟩,Z998,(R u107 Z2218 107),(R u63 Z3230 63)⟩,⟨⟨(R u71 Z365 71),Z4082,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1365 u28 28),Z2376,Z3500⟩,⟨(R Z596 u74 74),Z1727,Z2633,Z3708⟩,⟨Z799,(R u37 Z1912 37),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3874⟩⟩,⟨⟨⟨Z157,Z3986,Z157,Z157⟩,(R u86 Z1056 86),Z2261,Z3322⟩,⟨⟨Z443,Z4104,Z443,Z443⟩,(R (R Z1441 u90 90) u96 96),Z2444,Z3566⟩,⟨(R u30 Z671 30),Z1759,Z2693,Z3754⟩,⟨Z868,(R u101 (R u71 Z1988 71) 101),(R u121 Z2937 121),Z3898⟩⟩,⟨⟨⟨Z190,(R Z4024 u90 90),Z190,Z190⟩,(R u7 Z1148 7),(R u101 Z2313 101),Z3373⟩,⟨⟨Z496,Z4127,Z496,Z496⟩,(R u32 (R u30 Z1516 30) 32),(R u57 Z2493 57),Z3614⟩,⟨(R u7 Z722 7),(R (R Z1842 u44 44) u52 52),(R Z2748 u125 125),Z3784⟩,⟨(R Z914 u90 90),Z2055,Z3052,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3927,(R u1 Z5 1),(R u1 Z5 1)⟩,Z922,(R u57 Z2074 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u86 Z287 86),(R Z4031 u90 90),(R u86 Z287 86),(R u86 Z287 86)⟩,(R u71 Z1167 71),Z2330,Z3388⟩,⟨⟨Z520,Z4135,Z520,Z520⟩,(R u63 (R u32 Z1560 32) 63),(R u121 Z2519 121),Z3619⟩,⟨(R u71 Z739 71),Z1853,(R u56 Z2765 56),Z3801⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3949,(R u1 Z37 1),(R u1 Z37 1)⟩,Z958,Z2144,(R u30 Z3178 30)⟩,⟨⟨(R u71 Z330 71),Z4053,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1254 57),Z2362,Z3458⟩,⟨(R (R Z571 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R Z2589 u122 122),Z3661⟩,⟨(R u32 Z774 32),(R u101 Z1896 101),(R u63 (R u56 Z2811 56) 63),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3970,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1017,(R u107 Z2250 107),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4089,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1384,(R u63 Z2385 63),Z3508⟩,⟨Z628,Z1735,Z2645,Z3733⟩,⟨(R u1 Z817 1),(R u101 Z1934 101),(R u57 Z2920 57),Z3879⟩⟩,⟨⟨⟨Z163,Z3992,Z163,Z163⟩,(R u86 Z1108 86),Z2266,Z3328⟩,⟨⟨Z452,Z4111,Z452,Z452⟩,Z1487,Z2464,Z3574⟩,⟨(R (R Z699 u74 74) u94 94),Z1765,Z2700,Z3760⟩,⟨Z884,Z2022,(R u57 Z3001 57),Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3933,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z932,(R u121 (R u107 Z2102 107) 121),Z3097⟩,⟨⟨(R u86 Z293 86),Z4037,(R u86 Z293 86),(R u86 Z293 86)⟩,(R u71 Z1174 71),Z2336,Z3412⟩,⟨⟨(R u107 Z526 107),Z4148,(R u107 Z526 107),(R u107 Z526 107)⟩,(R u63 Z1568 63),(R u121 Z2532 121),Z3635⟩,⟨(R u71 Z746 71),Z1866,Z2784,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3954,(R u1 Z45 1),(R u1 Z45 1)⟩,Z969,(R (R Z2168 u74 74) u122 122),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z334,Z4058,Z334,Z334⟩,(R (R Z1312 u28 28) u58 58),Z2369,Z3471⟩,⟨Z580,(R u101 (R u65 Z1698 65) 101),Z2594,Z3668⟩,⟨(R u32 Z778 32),(R u101 (R Z1904 u69 69) 101),(R u63 Z2821 63),Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3975,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1021,(R u107 Z2254 107),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R u1 Z395 1),Z4093,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1391 u89 89),(R u107 Z2409 107),Z3514⟩,⟨Z637,Z1752,Z2677,Z3743⟩,⟨(R u65 Z847 65),(R u101 Z1940 101),(R u57 Z2924 57),Z3883⟩⟩,⟨⟨⟨Z180,Z3997,Z180,Z180⟩,(R u86 Z1121 86),Z2276,Z3337⟩,⟨⟨Z456,Z4118,Z456,Z456⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2480,Z3579⟩,⟨(R (R Z704 u74 74) u94 94),Z1814,Z2722,Z3764⟩,⟨(R Z890 u22 22),(R u56 Z2028 56),(R u57 Z3014 57),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3939,(R u65 Z23 65),(R u65 Z23 65)⟩,Z943,Z2124,(R Z3102 u122 122)⟩,⟨⟨(R u7 Z314 7),Z4041,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1233 u96 96) u120 120),Z2343,Z3425⟩,⟨⟨Z540,Z4155,Z540,Z540⟩,Z1590,Z2551,Z3647⟩,⟨Z758,Z1870,(R u86 Z2797 86),Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3960,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z994 u28 28) u52 52),(R u107 Z2205 107),(R u63 Z3227 63)⟩,⟨⟨(R Z360 u24 24),Z4063,(R Z360 u24 24),(R Z360 u24 24)⟩,(R Z1362 u28 28),Z2373,Z3489⟩,⟨(R Z593 u74 74),Z1723,(R Z2619 u52 52),Z3691⟩,⟨Z791,(R u37 Z1908 37),(R (R Z2857 u120 120) u127 127),Z3866⟩⟩,⟨⟨⟨Z154,Z3982,Z154,Z154⟩,(R (R Z1046 u5 5) u22 22),(R u107 Z2258 107),Z3318⟩,⟨⟨(R u65 Z424 65),Z4099,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1429,Z2435,Z3540⟩,⟨Z652,Z1756,Z2687,Z3750⟩,⟨(R Z859 u89 89),(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57),Z3895⟩⟩,⟨⟨⟨Z184,(R Z4021 u90 90),Z184,Z184⟩,(R (R u86 Z1127 86) u94 94),(R u101 Z2304 101),Z3352⟩,⟨⟨Z462,Z4122,Z462,Z462⟩,(R u32 (R u30 Z1504 30) 32),Z2486,Z3602⟩,⟨(R u7 Z714 7),Z1831,(R u101 Z2738 101),Z3780⟩,⟨(R u86 Z903 86),Z2033,(R u121 (R u107 Z3039 107) 121),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3944,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,(R (R Z2140 u44 44) u58 58),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u71 Z321 71),Z4047,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1248 57),Z2354,Z3434⟩,⟨⟨Z557,Z4165,Z557,Z557⟩,(R u32 (R u30 Z1609 30) 32),(R (R Z2565 u52 52) u58 58),Z3654⟩,⟨Z769,(R u101 Z1889 101),Z2806,Z3832⟩⟩,⟨⟨⟨Z88,Z3966,Z88,Z88⟩,Z1001,(R u107 Z2219 107),(R u63 Z3231 63)⟩,⟨⟨(R u71 Z366 71),Z4083,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1366 u28 28),Z2377,Z3501⟩,⟨Z597,Z1728,Z2641,Z3710⟩,⟨Z802,(R u37 Z1913 37),(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3875⟩⟩,⟨⟨⟨Z158,Z3987,Z158,Z158⟩,(R u86 Z1058 86),Z2262,Z3323⟩,⟨⟨Z444,Z4105,Z444,Z444⟩,(R (R Z1442 u90 90) u96 96),(R (R Z2456 u44 44) u64 64),Z3568⟩,⟨Z674,Z1760,(R Z2695 u120 120),Z3756⟩,⟨Z873,(R u101 (R u71 Z1997 71) 101),(R u121 Z2942 121),Z3899⟩⟩,⟨⟨⟨Z247,(R Z4025 u90 90),Z247,Z247⟩,(R Z1151 u24 24),(R u101 Z2317 101),Z3382⟩,⟨⟨Z499,Z4128,Z499,Z499⟩,(R u30 (R Z1525 u22 22) 30),(R u57 Z2497 57),Z3615⟩,⟨(R u7 Z723 7),(R (R Z1843 u44 44) u52 52),Z2753,Z3786⟩,⟨Z917,(R Z2061 u120 120),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3928,(R u1 Z6 1),(R u1 Z6 1)⟩,Z924,(R u121 (R u107 Z2093 107) 121),Z3085⟩,⟨⟨(R u86 Z290 86),(R Z4032 u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,(R u71 Z1169 71),Z2332,Z3390⟩,⟨⟨Z522,Z4137,Z522,Z522⟩,(R u63 (R u32 Z1562 32) 63),(R u121 Z2523 121),Z3620⟩,⟨(R u71 Z740 71),Z1854,(R u56 Z2767 56),Z3803⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3950,(R u1 Z38 1),(R u1 Z38 1)⟩,Z961,(R Z2164 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z331 71),Z4054,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u30 Z1293 30),Z2365,Z3460⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),(R Z2591 u122 122),Z3663⟩,⟨(R u32 Z775 32),(R u101 Z1898 101),(R u56 Z2813 56),Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3971,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1018,(R u107 Z2251 107),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z386,Z4090,Z386,Z386⟩,(R Z1388 u89 89),(R u63 Z2392 63),Z3509⟩,⟨Z631,Z1749,Z2646,Z3737⟩,⟨(R u1 Z825 1),(R u101 Z1936 101),(R u57 Z2921 57),Z3880⟩⟩,⟨⟨⟨Z164,Z3993,Z164,Z164⟩,(R u86 Z1109 86),Z2267,Z3331⟩,⟨⟨Z453,Z4112,Z453,Z453⟩,(R (R Z1494 u89 89) u94 94),Z2469,Z3575⟩,⟨(R (R Z701 u74 74) u94 94),(R Z1787 u43 43),(R u37 Z2703 37),Z3761⟩,⟨(R Z885 u22 22),(R u56 Z2023 56),(R u57 Z3003 57),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3934,(R u65 Z19 65),(R u65 Z19 65)⟩,Z935,(R u121 (R u107 Z2106 107) 121),(R Z3099 u122 122)⟩,⟨⟨(R u7 Z304 7),Z4038,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1175 71),Z2340,Z3413⟩,⟨⟨(R u107 Z529 107),Z4150,(R u107 Z529 107),(R u107 Z529 107)⟩,(R u63 Z1569 63),Z2537,Z3642⟩,⟨(R u71 Z748 71),Z1867,(R u86 Z2786 86),Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3955,(R u65 Z62 65),(R u65 Z62 65)⟩,Z970,(R (R Z2169 u74 74) u122 122),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u7 Z339 7),Z4059,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1341,Z2370,Z3472⟩,⟨Z582,(R u101 (R u65 Z1703 65) 101),(R Z2615 u52 52),Z3670⟩,⟨Z780,Z1905,(R u63 Z2824 63),Z3862⟩⟩,⟨⟨⟨Z141,Z3977,Z141,Z141⟩,Z1022,(R u107 Z2255 107),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨(R u1 Z401 1),Z4094,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1392,(R u107 Z2415 107),Z3515⟩,⟨Z641,Z1753,Z2681,Z3745⟩,⟨(R u65 Z849 65),Z1957,(R u57 Z2925 57),Z3884⟩⟩,⟨⟨⟨Z181,(R Z4017 u90 90),Z181,Z181⟩,(R (R u86 Z1123 86) u94 94),(R u37 Z2278 37),Z3339⟩,⟨⟨Z458,Z4119,Z458,Z458⟩,(R (R Z1499 u89 89) u125 125),Z2483,Z3589⟩,⟨(R u7 Z707 7),Z1818,(R u101 Z2729 101),Z3775⟩,⟨(R u86 Z891 86),Z2029,(R u121 Z3027 121),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3940,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,Z2126,(R Z3104 u122 122)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4043,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1239 57),Z2346,Z3427⟩,⟨⟨Z546,Z4156,Z546,Z546⟩,Z1591,Z2560,Z3651⟩,⟨(R u32 Z761 32),(R u37 Z1875 37),(R u86 Z2798 86),Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3962 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z995 u24 24) u28 28) u52 52),(R u107 Z2211 107),(R u63 Z3228 63)⟩,⟨⟨(R u71 Z361 71),Z4079,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1363 u28 28),Z2374,Z3491⟩,⟨(R Z594 u74 74),Z1724,Z2626,Z3696⟩,⟨Z795,(R u37 Z1910 37),(R u56 Z2862 56),Z3868⟩⟩,⟨⟨⟨Z155,Z3983,Z155,Z155⟩,(R u86 Z1051 86),(R u107 Z2259 107),Z3319⟩,⟨⟨(R u65 Z431 65),Z4100,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1430,Z2437,Z3563⟩,⟨(R u30 Z664 30),Z1757,Z2688,Z3752⟩,⟨Z864,(R u37 (R u7 Z1973 7) 37),(R (R u57 Z2929 57) u58 58),Z3896⟩⟩,⟨⟨⟨Z185,(R Z4022 u90 90),Z185,Z185⟩,(R (R u86 Z1128 86) u94 94),(R u101 Z2307 101),Z3353⟩,⟨⟨Z493,Z4123,Z493,Z493⟩,(R u32 (R u30 Z1512 30) 32),Z2488,Z3604⟩,⟨(R u7 Z716 7),(R (R Z1839 u44 44) u52 52),(R u101 Z2742 101),Z3782⟩,⟨Z906,Z2048,(R u121 Z3040 121),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3946,(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,(R (R Z2141 u44 44) u58 58),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u71 Z322 71),Z4048,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1250 57),Z2358,Z3436⟩,⟨(R Z567 u28 28),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),(R Z2566 u58 58),Z3656⟩,⟨(R u32 Z770 32),(R u101 Z1891 101),(R u56 Z2807 56),Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3967,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1004,(R u107 Z2220 107),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4084,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1372,Z2379,Z3503⟩,⟨(R Z598 u74 74),Z1729,Z2642,Z3712⟩,⟨(R Z809 u96 96),(R u37 Z1915 37),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z3876⟩⟩,⟨⟨⟨Z159,Z3988,Z159,Z159⟩,Z1060,Z2263,Z3324⟩,⟨⟨Z447,Z4107,Z447,Z447⟩,(R (R Z1446 u90 90) u96 96),(R (R Z2458 u44 44) u64 64),Z3569⟩,⟨Z680,Z1761,(R Z2696 u120 120),Z3757⟩,⟨Z878,(R u101 (R u71 Z1999 71) 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z3900⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R Z4027 u90 90),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u71 Z1161 71),(R u101 Z2320 101),Z3384⟩,⟨⟨Z514,Z4129,Z514,Z514⟩,Z1553,(R u57 Z2499 57),Z3616⟩,⟨Z728,(R (R Z1844 u44 44) u52 52),(R u56 Z2754 56),Z3787⟩,⟨Z918,(R Z2062 u120 120),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3929,(R u1 Z15 1),(R u1 Z15 1)⟩,Z926,(R u121 Z2096 121),Z3095⟩,⟨⟨Z291,Z4034,Z291,Z291⟩,(R u71 Z1171 71),Z2333,Z3397⟩,⟨⟨(R u107 Z523 107),Z4138,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u63 (R u32 Z1563 32) 63),(R u121 Z2525 121),Z3632⟩,⟨(R u71 Z742 71),Z1860,Z2770,Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3951,(R u1 Z39 1),(R u1 Z39 1)⟩,Z964,(R (R Z2166 u74 74) u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z332 71),Z4055,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u30 Z1294 30),Z2367,Z3469⟩,⟨Z578,(R u37 (R u1 Z1678 1) 37),(R Z2592 u122 122),Z3665⟩,⟨Z776,(R u101 Z1899 101),(R u63 (R u56 Z2815 56) 63),Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3973,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1019,(R u107 Z2252 107),Z3302⟩,⟨⟨Z387,Z4091,Z387,Z387⟩,(R Z1389 u89 89),(R u63 Z2398 63),Z3510⟩,⟨Z632,Z1750,Z2675,Z3739⟩,⟨(R u65 Z840 65),(R u101 Z1937 101),(R u57 Z2922 57),Z3881⟩⟩,⟨⟨⟨Z178,Z3994,Z178,Z178⟩,(R u86 Z1112 86),Z2268,Z3333⟩,⟨⟨Z454,Z4114,Z454,Z454⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2471,Z3577⟩,⟨(R Z702 u94 94),(R Z1791 u43 43),(R u37 Z2710 37),Z3762⟩,⟨(R Z887 u22 22),(R u56 Z2025 56),(R u63 (R u57 Z3010 57) 63),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3935,(R u65 Z21 65),(R u65 Z21 65)⟩,Z938,(R u121 Z2109 121),(R Z3100 u122 122)⟩,⟨⟨(R u7 Z305 7),Z4039,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u86 Z1209 86),Z2341,Z3417⟩,⟨⟨(R u107 Z535 107),Z4151,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u63 Z1571 63),Z2541,Z3644⟩,⟨(R u71 Z749 71),Z1868,(R u86 Z2788 86),Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3957,(R u65 Z64 65),(R u65 Z64 65)⟩,Z973,(R u107 Z2198 107),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u7 Z341 7),Z4060,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1358,Z2371,Z3475⟩,⟨Z591,(R u101 (R u65 Z1704 65) 101),(R Z2616 u52 52),Z3689⟩,⟨Z785,(R u37 Z1906 37),Z2845,Z3863⟩⟩,⟨⟨⟨Z152,Z3978,Z152,Z152⟩,Z1023,(R u107 Z2256 107),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R u1 Z402 1),Z4097,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1393 u89 89),(R u107 Z2421 107),Z3519⟩,⟨(R Z647 u69 69),Z1754,Z2682,Z3746⟩,⟨(R u65 Z853 65),Z1958,(R u57 Z2926 57),Z3885⟩⟩,⟨⟨⟨Z182,(R Z4018 u90 90),Z182,Z182⟩,(R (R u86 Z1124 86) u94 94),(R u37 Z2291 37),Z3341⟩,⟨⟨Z460,Z4120,Z460,Z460⟩,(R u32 (R u30 Z1501 30) 32),Z2484,Z3591⟩,⟨(R u7 Z710 7),Z1819,(R u101 Z2732 101),Z3776⟩,⟨(R u86 Z897 86),(R u56 Z2030 56),(R u121 (R u107 Z3028 107) 121),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3942 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,Z947,Z2135,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u71 Z319 71),Z4044,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1244 57),Z2347,Z3432⟩,⟨⟨Z547,Z4159,Z547,Z547⟩,(R (R Z1603 u96 96) u127 127),(R (R Z2562 u52 52) u58 58),Z3652⟩,⟨(R u32 Z764 32),(R u37 Z1885 37),(R u86 Z2799 86),Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3963,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z996 u24 24) u28 28) u52 52),(R u107 Z2217 107),(R u63 Z3229 63)⟩,⟨⟨(R u71 Z362 71),Z4080,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1364 u28 28),Z2375,Z3495⟩,⟨(R Z595 u74 74),Z1726,Z2630,Z3707⟩,⟨Z797,(R u37 Z1911 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3873⟩⟩,⟨⟨⟨Z156,Z3985,Z156,Z156⟩,(R u86 Z1054 86),Z2260,Z3321⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z4103,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,Z1440,Z2439,Z3564⟩,⟨(R u30 Z668 30),Z1758,Z2689,Z3753⟩,⟨Z866,(R u37 (R u7 Z1974 7) 37),(R u121 Z2936 121),Z3897⟩⟩,⟨⟨⟨Z187,(R Z4023 u90 90),Z187,Z187⟩,Z1129,(R u101 Z2311 101),Z3355⟩,⟨⟨Z494,Z4126,Z494,Z494⟩,(R u32 (R u30 Z1513 30) 32),(R u57 Z2490 57),Z3613⟩,⟨(R u7 Z720 7),(R Z1840 u44 44),(R u101 Z2745 101),Z3783⟩,⟨(R u86 Z909 86),Z2052,(R u121 (R u107 Z3041 107) 121),Z3919⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3947,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z954,(R Z2142 u58 58),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u71 Z327 71),Z4051,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1251 57),Z2359,Z3437⟩,⟨(R (R Z569 u28 28) u44 44),Z1659,(R (R Z2567 u52 52) u58 58),Z3658⟩,⟨Z771,(R u101 Z1892 101),(R u63 (R u56 Z2808 56) 63),Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3968,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1005,(R u107 Z2221 107),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4085,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1373,Z2380,Z3505⟩,⟨Z599,Z1732,Z2643,Z3713⟩,⟨Z811,(R u101 Z1932 101),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z3877⟩⟩,⟨⟨⟨Z160,Z3989,Z160,Z160⟩,Z1064,Z2264,Z3325⟩,⟨⟨Z450,Z4108,Z450,Z450⟩,Z1447,(R (R Z2460 u44 44) u64 64),Z3570⟩,⟨Z682,Z1762,(R Z2698 u120 120),Z3758⟩,⟨Z879,(R u101 (R u71 Z2000 71) 101),Z2999,(R Z3903 u90 90)⟩⟩,⟨⟨⟨Z284,(R Z4028 u90 90),Z284,Z284⟩,(R u71 Z1163 71),(R Z2325 u125 125),Z3385⟩,⟨⟨(R Z515 u43 43),Z4133,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u32 Z1554 32),(R u57 Z2503 57),Z3617⟩,⟨(R u71 Z733 71),Z1847,(R u56 Z2755 56),Z3789⟩,⟨Z919,Z2064,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3925⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2450808 ok2450808)
