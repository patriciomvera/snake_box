import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369177608216) (lf 57349) (lf 57349)) (lf 468400752277372936) (lf 972891882211803272) (lf 132507057823949)) (node (node (lf 5436088337) (lf 123156845821996) (lf 5436088337) (lf 5436088337)) (lf 91882494582086001678942224) (lf 46734814781461) (lf 8523849851)) (node (node (lf 119309428007061) (lf 1695811) (lf 119309428007061) (lf 119309428007061)) (lf 106115288703129) (lf 121510733455517) (lf 3260675)) (node (lf 35736342700049) (lf 140200551833759) (lf 495453140528414790) (lf 3342673))) (node (node (node (lf 73735) (lf 136349643374616) (lf 73735) (lf 73735)) (lf 128654538801323) (lf 7315529805) (lf 69826572574767)) (node (node (lf 46731190509587) (lf 125356405981236) (lf 46731190509587) (lf 46731190509587)) (lf 3959857203) (lf 6375923735) (lf 16846250171)) (node (node (lf 119857371906203) (lf 16913031292) (lf 119857371906203) (lf 119857371906203)) (lf 67074169126938) (lf 1826911) (lf 3326223)) (node (lf 123708011454617) (lf 106115288670369) (lf 66527500754985) (lf 3309935))) (node (node (node (lf 79791760533807327459983364) (lf 126454307012636) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1062952877763674252) (lf 663631) (lf 508967238281003088)) (node (node (lf 117108525703317) (lf 126456051843126) (lf 117108525703317) (lf 117108525703317)) (lf 29140413874196) (lf 1117015867454554264) (lf 17114718399)) (node (node (lf 6936696433977169445004) (lf 15435874383) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399665325) (lf 53332622835744) (lf 3178789)) (node (lf 24741763391493) (lf 55531042054213) (lf 7449960547) (lf 12214255623))) (node (node (node (lf 253969) (lf 123156577386536) (lf 253969) (lf 253969)) (lf 26941189365801) (lf 132506252353737) (lf 2023635)) (node (node (lf 86871620378758) (lf 138550948364346) (lf 86871620378758) (lf 86871620378758)) (lf 7010591510958326464662) (lf 68725718605853) (lf 16980517057)) (node (node (lf 12819095707) (lf 138553498501216) (lf 12819095707) (lf 12819095707)) (lf 9298023808194401632412) (lf 59930162520101) (lf 3195205)) (node (lf 56628540153895) (lf 1035941177349128326) (lf 68727060930637) (lf 14228185172)))) (node (node (node (node (lf 286739) (lf 102264782405656) (lf 286739) (lf 286739)) (lf 828759099802173576) (lf 12175328519692063703106) (lf 132507057627309)) (node (node (lf 1543675923) (lf 136350985551916) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 46734747664404) (lf 8523833451)) (node (node (lf 7969822190145161576596) (lf 14228676692) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280857) (lf 123709890863261) (lf 3350935)) (node (lf 87045020344130017658339344) (lf 4362469408) (lf 135255904018598) (lf 3211615))) (node (node (node (lf 1122439) (lf 94568469331996) (lf 1122439) (lf 1122439)) (lf 59926672416811) (lf 3984911095072614285324) (lf 110620845065368920025317422)) (node (node (lf 46731190542357) (lf 138550545711156) (lf 46731190542357) (lf 46731190542357)) (lf 3691405347) (lf 6308806678) (lf 68727664902236)) (node (node (lf 51129505521691) (lf 116561655005256) (lf 51129505521691) (lf 51129505521691)) (lf 138001528610971) (lf 6510338079) (lf 3326229)) (node (lf 6644080675) (lf 7121298999747529801888) (lf 62129454227497) (lf 3219847))) (node (node (node (lf 110512261177481) (lf 139648446742556) (lf 110512261177481) (lf 110512261177481)) (lf 7449485359) (lf 1712335) (lf 16175194349)) (node (node (lf 116560313385109) (lf 139650191573046) (lf 116560313385109) (lf 116560313385109)) (lf 101167217918100) (lf 6241869907) (lf 17114833121)) (node (node (lf 1302559) (lf 17046683727) (lf 1302559) (lf 1302559)) (lf 139100906021037) (lf 123709890961617) (lf 3211559)) (node (lf 55528088969221) (lf 55531042021381) (lf 16040960235) (lf 12885426183))) (node (node (node (lf 9961593105864873607174) (lf 136350717116456) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446959) (lf 8855378520966094717072) (lf 1728691)) (node (node (lf 13745439023113) (lf 109964048269376) (lf 13745439023113) (lf 13745439023113)) (lf 9076653869361651826838) (lf 68725987057741) (lf 16711950529)) (node (node (lf 1318945) (lf 138553766936676) (lf 1318945) (lf 1318945)) (lf 140200686117051) (lf 486445941139456036) (lf 3211591)) (node (lf 88859811120685952352403462) (lf 57729796874309) (lf 59930162339885) (lf 15301927012)))) (node (node (node (node (lf 1409359877) (lf 109961363914776) (lf 1409359877) (lf 1409359877)) (lf 828759099802173576) (lf 1925325) (lf 9298240007368016167116)) (node (node (lf 1812127763) (lf 102266661453876) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 121510330785989) (lf 114248139091603012690067514)) (node (node (lf 1269787) (lf 15302418532) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 139103053717661) (lf 3293449)) (node (lf 106113677910173) (lf 4362469408) (lf 62129454243941) (lf 3195235))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (lf 486415151055323148) (lf 14027432077) (lf 140203773485287)) (node (node (lf 29139004465157) (lf 12214362166) (lf 29139004465157) (lf 29139004465157)) (lf 12282405043) (lf 136903762026697) (lf 8389492828)) (node (node (lf 121506840682651) (lf 131954818023496) (lf 121506840682651) (lf 121506840682651)) (lf 9224227824150620029082) (lf 105785658228184424664121374) (lf 3195163)) (node (lf 6644129827) (lf 680003) (lf 66528037642313) (lf 10469212167))) (node (node (node (lf 24740957888517) (lf 102265856147496) (lf 24740957888517) (lf 24740957888517)) (lf 12819243183) (lf 53331750395977) (lf 1007715)) (node (node (lf 30238247673875) (lf 109963645616186) (lf 30238247673875) (lf 30238247673875)) (lf 3691397158) (lf 14832853147) (lf 17114800321)) (node (node (lf 2080595991) (lf 131955623329876) (lf 2080595991) (lf 2080595991)) (lf 139101174472885) (lf 6913040483) (lf 3244331)) (node (lf 55528894275589) (lf 125908377215173) (lf 68727060930667) (lf 1105987))) (node (node (node (lf 1433735) (lf 100067101294636) (lf 1433735) (lf 1433735)) (lf 35737416605713) (lf 6107603027) (lf 16712130743)) (node (node (lf 17593863946248) (lf 125357211287616) (lf 17593863946248) (lf 17593863946248)) (lf 101717107974297) (lf 51132995575837) (lf 1144052859925168320)) (node (node (lf 53328528793625) (lf 138553901154406) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117039) (lf 1933541) (lf 3195211)) (node (lf 819750800968704134) (lf 468418346611163144) (lf 110016824868412175078228012) (lf 16107233392)))) (node (node (node (node (lf 4630683653) (lf 123155503644696) (lf 4630683653) (lf 4630683653)) (lf 10994736874783114616866) (lf 1925339) (lf 69826572574827)) (node (node (lf 15944596496403) (lf 109963242962996) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607913) (lf 972894631594852500) (lf 16980598971)) (node (node (lf 10404369013426501156891) (lf 16107724912) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9150449853405299277976) (lf 9298167940976811344028) (lf 3211535)) (node (lf 123705863938201) (lf 12953575601) (lf 66528037642343) (lf 3244397))) (node (node (node (lf 22541666230281) (lf 10469629980) (lf 22541666230281) (lf 22541666230281)) (lf 130303739125901) (lf 15906611405) (lf 62129856946225)) (node (node (lf 83417800140907063963435012) (lf 13893025846) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1482805) (lf 123709622395033) (lf 69827176546398)) (node (node (lf 121506840682645) (lf 14227767375) (lf 121506840682645) (lf 121506840682645)) (lf 106115557187765) (lf 53332689952801) (lf 3178785)) (node (lf 29140078338083) (lf 1728707) (lf 1925227) (lf 11543085063))) (node (node (node (lf 112711552966797) (lf 109962437656616) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 53331750363153) (lf 811059)) (node (node (lf 3691175955) (lf 123157785346106) (lf 3691175955) (lf 3691175955)) (lf 30239925518358) (lf 68725987057755) (lf 16980582641)) (node (node (lf 10805829787) (lf 125359358771296) (lf 10805829787) (lf 10805829787)) (lf 103915996946589) (lf 6913024035) (lf 3260721)) (node (lf 1368103) (lf 1630279) (lf 68726792478765) (lf 1695751))) (node (node (node (lf 2214731785) (lf 13087637548) (lf 2214731785) (lf 2214731785)) (lf 62126769446953) (lf 14698586323) (lf 2039929)) (node (node (lf 88520954929289) (lf 138551351017536) (lf 88520954929289) (lf 88520954929289)) (lf 101717107875993) (lf 105181121531399715726917660) (lf 3187075)) (node (node (lf 53328528777241) (lf 139654083887216) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866551) (lf 15839568068) (lf 3342667)) (node (lf 22542605918217) (lf 7969930299079227113608) (lf 139104127639781) (lf 16912539772))))) (node (node (node (node (node (lf 155653) (lf 94568200896536) (lf 155653) (lf 155653)) (lf 468400752277356552) (lf 630851) (lf 132507057823917)) (node (node (lf 5436219409) (lf 125355869110316) (lf 5436219409) (lf 5436219409)) (lf 97318524526761) (lf 51132995510293) (lf 8389615723)) (node (node (lf 119309428072601) (lf 1597519) (lf 119309428072601) (lf 119309428072601)) (lf 136902151184565) (lf 139103053766813) (lf 3285391)) (node (lf 53328528744465) (lf 9371810785588751483038) (lf 495453140528414758) (lf 3178845))) (node (node (node (lf 188423) (lf 138548666662936) (lf 188423) (lf 188423)) (lf 128655344124075) (lf 6241755205) (lf 69826438324327)) (node (node (lf 46732801122323) (lf 126455917625396) (lf 46732801122323) (lf 46732801122323)) (lf 3557187619) (lf 6308905030) (lf 16846119099)) (node (node (lf 119859250970779) (lf 17046683715) (lf 119859250970779) (lf 119859250970779)) (lf 67074169061402) (lf 6510338139) (lf 3178773)) (node (lf 8265006124671624773776) (lf 12953526449) (lf 57731273269289) (lf 3342703))) (node (node (node (lf 79791760605864921497911300) (lf 131951865233436) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1062952877965025420) (lf 647239) (lf 508967238281003056)) (node (node (lf 117110136316053) (lf 131953610063926) (lf 117110136316053) (lf 117110136316053)) (lf 3557064724) (lf 1117012018828214424) (lf 9408965512754617893054)) (node (node (lf 8117414157133615939732) (lf 16107044943) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665309) (lf 53332488618016) (lf 3227941)) (node (lf 55528357437477) (lf 46734143692805) (lf 8255299691) (lf 12214919222))) (node (node (node (lf 385041) (lf 125355600674856) (lf 385041) (lf 385041)) (lf 35737416622125) (lf 123709085524113) (lf 2023603)) (node (node (lf 100066162565254) (lf 139650460008506) (lf 100066162565254) (lf 100066162565254)) (lf 9076653869361651925158) (lf 53332555767885) (lf 16980385985)) (node (node (lf 12819095703) (lf 139653010145376) (lf 12819095703) (lf 12819095703)) (lf 106115691405495) (lf 55531981545509) (lf 3227973)) (node (lf 56628540203047) (lf 1646665) (lf 68727060930605) (lf 15033171975)))) (node (node (node (node (lf 548899) (lf 105563317338136) (lf 548899) (lf 548899)) (lf 101166882300070) (lf 1695949) (lf 139104127590605)) (node (node (lf 1812111379) (lf 138550008840236) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 414377900465750036) (lf 8523833435)) (node (node (lf 7969822186296669536392) (lf 15033172035) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288604825) (lf 139103322218653) (lf 3178761)) (node (lf 87046200935750735069642768) (lf 532528) (lf 130857387475110) (lf 3277151))) (node (node (node (lf 1237127) (lf 98966515908636) (lf 1237127) (lf 1237127)) (lf 59926403964965) (lf 14027432133) (lf 110621361578709332567638062)) (node (node (lf 29138736029701) (lf 139650057355316) (lf 29138736029701) (lf 29138736029701)) (lf 3691405331) (lf 123709622493385) (lf 8389607532)) (node (node (lf 51129505521685) (lf 123158724870216) (lf 51129505521685) (lf 51129505521685)) (lf 138001260044443) (lf 69825498701855) (lf 3211543)) (node (lf 2886000675) (lf 1597507) (lf 66527500738633) (lf 3277179))) (node (node (node (lf 110512261243017) (lf 94569274638376) (lf 110512261243017) (lf 110512261243017)) (lf 3154468903) (lf 1695943) (lf 16175194289)) (node (node (lf 116560313417877) (lf 105565599039546) (lf 116560313417877) (lf 116560313417877)) (lf 103366241173652) (lf 6241869851) (lf 17114833089)) (node (node (lf 2214846491) (lf 17047347326) (lf 2214846491) (lf 2214846491)) (lf 139100906021021) (lf 15101305049) (lf 3227943)) (node (lf 29140078338053) (lf 97926090784102505085681668) (lf 15906726059) (lf 12886007872))) (node (node (node (lf 1187975) (lf 138549740404776) (lf 1187975) (lf 1187975)) (lf 35737416605737) (lf 8855446076609906966672) (lf 137455463973042)) (node (node (lf 18143619751945) (lf 12885549120) (lf 18143619751945) (lf 18143619751945)) (lf 9076653868811560468630) (lf 53332555702301) (lf 16175079617)) (node (node (lf 18144022470681) (lf 139653278580836) (lf 18144022470681) (lf 18144022470681)) (lf 106115691372719) (lf 468429893160960036) (lf 3227975)) (node (lf 100617059377319) (lf 44535120437257) (lf 68726792233005) (lf 15435874311)))) (node (node (node (node (lf 2483101701) (lf 10201194520) (lf 2483101701) (lf 2483101701)) (lf 101166882300040) (lf 1794255) (lf 9298240007368015970476)) (node (node (lf 3422740499) (lf 105565196386356) (lf 3422740499) (lf 3422740499)) (lf 132504104607917) (lf 121510599237781) (lf 17114833147)) (node (node (lf 32437539397651) (lf 15435874371) (lf 32437539397651) (lf 32437539397651)) (lf 9150449853405433594024) (lf 139103053652125) (lf 3326217)) (node (lf 106113677910169) (lf 4362469408) (lf 66527500755045) (lf 3228003))) (node (node (node (lf 22541666164741) (lf 10469531676) (lf 22541666164741) (lf 22541666164741)) (lf 486415151055273996) (lf 14832738501) (lf 9372026984762365821102)) (node (node (lf 46731190509573) (lf 13087719478) (lf 46731190509573) (lf 46731190509573)) (lf 12550840499) (lf 119311307448473) (lf 1139548160517701820)) (node (node (lf 121506572230805) (lf 136352864600136) (lf 121506572230805) (lf 121506572230805)) (lf 9224227824150619963546) (lf 1843297) (lf 3244315)) (node (lf 3615787041520735256611) (lf 811075) (lf 66528037642281) (lf 10470088732))) (node (node (node (lf 42334217805837) (lf 105564391079976) (lf 42334217805837) (lf 42334217805837)) (lf 11745452199) (lf 62128917192781) (lf 1007699)) (node (node (lf 1677910035) (lf 12482895930) (lf 1677910035) (lf 1677910035)) (lf 3691397142) (lf 9224371956933029675162) (lf 17114734817)) (node (node (lf 6375596059) (lf 136353669906516) (lf 6375596059) (lf 6375596059)) (lf 106115557073053) (lf 7181475939) (lf 3309867)) (node (lf 88253503491431971867082756) (lf 125908377247941) (lf 62129722712109) (lf 1597575))) (node (node (node (lf 1695903) (lf 102266124582956) (lf 1695903) (lf 1695903)) (lf 62126769446957) (lf 5704933395) (lf 17114783975)) (node (node (lf 17593863929864) (lf 126456722931776) (lf 17593863929864) (lf 17593863929864)) (lf 136901614297269) (lf 68725718556701) (lf 1144050660901912768)) (node (node (lf 53330676293663) (lf 139653412798566) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117023) (lf 15839568068) (lf 3244363)) (node (lf 1035923583082487942) (lf 468418346611146760) (lf 132507057873125) (lf 16643981319)))) (node (node (node (node (lf 4630814725) (lf 125354526933016) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318601250) (lf 1053962173398220994) (lf 62129856929839)) (node (node (lf 29138736029715) (lf 12080242740) (lf 29138736029715) (lf 29138736029715)) (lf 132503030800529) (lf 990909030104334484) (lf 17114816747)) (node (node (lf 10404369013426501148690) (lf 16643981379) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1531963) (lf 9298167940976811278492) (lf 3244303)) (node (lf 106113677893777) (lf 12953575585) (lf 62129454243913) (lf 3309933))) (node (node (node (lf 40134926016521) (lf 116558702215196) (lf 40134926016521) (lf 40134926016521)) (lf 846773498580123788) (lf 14832738445) (lf 62129856913457)) (node (node (lf 83418980732527781374738436) (lf 116560447045686) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557179428) (lf 136904298930329) (lf 8523825262)) (node (node (lf 121506840682637) (lf 14228774996) (lf 121506840682637) (lf 121506840682637)) (lf 106115557187757) (lf 53332555735073) (lf 3211553)) (node (lf 55528357404707) (lf 1613893) (lf 7449976939) (lf 11543830572))) (node (node (node (lf 112160656195725) (lf 11274936360) (lf 112160656195725) (lf 112160656195725)) (lf 16040583343) (lf 62128917192721) (lf 679987)) (node (node (lf 3691241495) (lf 125356808634426) (lf 3691241495) (lf 3691241495)) (lf 135802505339063) (lf 53332555816989) (lf 16980582625)) (node (node (lf 10805829783) (lf 126458870415456) (lf 10805829783) (lf 10805829783)) (lf 139100905971885) (lf 106993846205060452603936802) (lf 3326257)) (node (lf 25841275035683) (lf 6912811079) (lf 68727060930661) (lf 1105999))) (node (node (node (lf 3288473609) (lf 109962706092076) (lf 3288473609) (lf 3288473609)) (lf 62125695639569) (lf 119860996235458) (lf 16711884985)) (node (node (lf 119307817394327) (lf 139650862661696) (lf 119307817394327) (lf 119307817394327)) (lf 136901614297257) (lf 105181121517887267174711324) (lf 3195139)) (node (node (lf 35736342732817) (lf 138555109113976) (lf 35736342732817) (lf 35736342732817)) (lf 140200551866543) (lf 1892455) (lf 3178833)) (node (lf 26940786647049) (lf 936859236700815496) (lf 130307900350637) (lf 17046683655))))) (node (node (node (node (node (lf 548869) (lf 98966247473176) (lf 548869) (lf 548869)) (lf 97318121824393) (lf 745549) (lf 139104396091597)) (node (node (lf 10805715081) (lf 126455380754476) (lf 10805715081) (lf 10805715081)) (lf 106114751783085) (lf 50583239802948) (lf 8389615707)) (node (node (lf 6789122479188201341064) (lf 1695939) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973658265) (lf 139103322218709) (lf 3293443)) (node (lf 53330676293657) (lf 9371806279240076607646) (lf 468430992672604198) (lf 3195229))) (node (node (node (lf 319495) (lf 139648178307096) (lf 319495) (lf 319495)) (lf 1417261) (lf 7315497029) (lf 69826438324271)) (node (node (lf 15944596496389) (lf 131953475846196) (lf 15944596496389) (lf 15944596496389)) (lf 3557187603) (lf 6308904982) (lf 2072701)) (node (node (lf 1286173) (lf 17047249022) (lf 1286173) (lf 1286173)) (lf 549471593488007194) (lf 69825498701915) (lf 3227925)) (node (lf 2617548835) (lf 12953526433) (lf 66528037642341) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 136349911810076) (lf 92919001391241) (lf 92919001391241)) (lf 3288719403) (lf 778319) (lf 508967238012370992)) (node (node (lf 117110136348821) (lf 136351656640566) (lf 117110136348821) (lf 117110136348821)) (lf 103366442524850) (lf 1117015867454455960) (lf 17114833145)) (node (node (lf 8117414157133615939724) (lf 16107823216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021045) (lf 15101321437) (lf 3309861)) (node (lf 29139809902597) (lf 55530236715013) (lf 7449960491) (lf 12482723847))) (node (node (node (lf 385055) (lf 126455112319016) (lf 385055) (lf 385055)) (lf 35737416622121) (lf 132505178546321) (lf 2056403)) (node (node (lf 1253401) (lf 12885450816) (lf 1253401) (lf 1253401)) (lf 9076653869361651925142) (lf 68725987057749) (lf 16712081633)) (node (node (lf 14966841503) (lf 126459138850916) (lf 14966841503) (lf 14966841503)) (lf 106115691405487) (lf 59930162274341) (lf 3293509)) (node (lf 88858040197222780681601030) (lf 44535120453701) (lf 68726792429645) (lf 15033491552)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201096216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96768366002312) (lf 1679555) (lf 139104127590573)) (node (node (lf 3422724115) (lf 139649520484396) (lf 3422724115) (lf 3422724115)) (lf 106114751766697) (lf 50583239688212) (lf 8523833403)) (node (node (lf 7969822190145161576584) (lf 15033983072) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184553) (lf 139103053717709) (lf 3211529)) (node (lf 87046201075363972919820304) (lf 532512) (lf 135255433986214) (lf 3318163))) (node (node (node (lf 1368199) (lf 100066027552796) (lf 1368199) (lf 1368199)) (lf 59926672416805) (lf 14832771277) (lf 110621361574202983892762670)) (node (node (lf 46730922074117) (lf 102266795671606) (lf 46730922074117) (lf 46730922074117)) (lf 3959840803) (lf 136904298930389) (lf 8389607516)) (node (node (lf 414348759850500108) (lf 125357748158536) (lf 414348759850500108) (lf 414348759850500108)) (lf 7010609527555859234970) (lf 8523604059) (lf 3227927)) (node (lf 6644097059) (lf 565315) (lf 66527500738601) (lf 10200743943))) (node (node (node (lf 900812294115631238) (lf 98967321215016) (lf 900812294115631238) (lf 900812294115631238)) (lf 7449468971) (lf 1958095) (lf 16175177905)) (node (node (lf 1237015) (lf 12482797626) (lf 1237015) (lf 1237015)) (lf 103366442524820) (lf 4501428942933745877018) (lf 17114800369)) (node (node (lf 2214846487) (lf 123159530176596) (lf 2214846487) (lf 2214846487)) (lf 106115557138605) (lf 15101305041) (lf 3309863)) (node (lf 55528894341157) (lf 97926681079912863791333380) (lf 1941613) (lf 548871))) (node (node (node (lf 1302673) (lf 139649252048936) (lf 1302673) (lf 1302673)) (lf 26941055115281) (lf 1728595) (lf 17114800375)) (node (node (lf 17593863946260) (lf 116561118134336) (lf 17593863946260) (lf 17593863946260)) (lf 106115288719541) (lf 68725987057693) (lf 1144052860462170336)) (node (node (lf 35736342749213) (lf 131956831289446) (lf 35736342749213) (lf 35736342749213)) (lf 106115691372703) (lf 486445941139210276) (lf 3260743)) (node (lf 127005875314855) (lf 468418346611163204) (lf 110016382146554406048989228) (lf 15436144742)))) (node (node (node (node (lf 4630585349) (lf 13892780056) (lf 4630585349) (lf 4630585349)) (lf 32438747488291) (lf 1794243) (lf 1957999)) (node (node (lf 3025491222364862709779) (lf 12080144436) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030833297) (lf 990910679573217476) (lf 16980599019)) (node (node (lf 50031738724379) (lf 15436636262) (lf 50031738724379) (lf 50031738724379)) (lf 9150418326558640242840) (lf 9298167940976811344076) (lf 3178765)) (node (lf 88521223381137) (lf 12953575613) (lf 57731273498697) (lf 3342691))) (node (node (node (lf 40133852209157) (lf 13087506460) (lf 40133852209157) (lf 40133852209157)) (lf 97318390292621) (lf 15906480325) (lf 1974385)) (node (node (lf 46732801187861) (lf 109963377180726) (lf 46732801187861) (lf 46732801187861)) (lf 12550856883) (lf 136903762026649) (lf 2089087)) (node (node (lf 121506572230797) (lf 138551887888456) (lf 121506572230797) (lf 121506572230797)) (lf 9224218816401005428890) (lf 53332690051153) (lf 3277083)) (node (lf 29139809902627) (lf 1614019) (lf 62129453998121) (lf 11274616839))) (node (node (node (lf 9887797112474236461060) (lf 11274838056) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12819226795) (lf 53331750395921) (lf 1007667)) (node (node (lf 30238650343447) (lf 13893058618) (lf 30238650343447) (lf 30238650343447)) (lf 30239925518358) (lf 1810525) (lf 17114734785)) (node (node (lf 6375596055) (lf 138552693194836) (lf 6375596055) (lf 6375596055)) (lf 139101174472877) (lf 6778806307) (lf 3326251)) (node (lf 88255274378863047984037892) (lf 954875284611965122) (lf 68726792478821) (lf 13422362631))) (node (node (node (lf 927837191354318982) (lf 105564659515436) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695672337) (lf 745555) (lf 17114783927)) (node (node (lf 88520954929301) (lf 131954281152576) (lf 88520954929301) (lf 88520954929301)) (lf 106115288719529) (lf 68725718491165) (lf 1135043461647171776)) (node (node (lf 18143888220177) (lf 136355548954736) (lf 18143888220177) (lf 18143888220177)) (lf 105015911309487) (lf 1876164) (lf 3260747)) (node (lf 1384489) (lf 114912455614601) (lf 139104396091627) (lf 16644104312)))) (node (node (node (node (lf 2508919334607006007301) (lf 126454038577176) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 102816082665643) (lf 5436448837) (lf 69826572574823)) (node (node (lf 46730922074131) (lf 116560312827956) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 990910679573102740) (lf 17114816731)) (node (node (lf 102815008792731) (lf 16644595832) (lf 102815008792731) (lf 102815008792731)) (lf 32438948806682) (lf 9298154428528259072156) (lf 3260687)) (node (lf 123708011454621) (lf 106115557171361) (lf 62129454243881) (lf 3211631))) (node (node (node (lf 40134926082057) (lf 123155772080156) (lf 40134926082057) (lf 40134926082057)) (lf 1062952877965025450) (lf 15906480269) (lf 62129856716849)) (node (node (lf 83418980840616371454885892) (lf 123157516910646) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3557179412) (lf 136903761928345) (lf 8523825246)) (node (node (lf 121508719763613) (lf 15033172047) (lf 121508719763613) (lf 121508719763613)) (lf 106115557187741) (lf 53332622934096) (lf 3277089)) (node (lf 55528894275619) (lf 46734412161093) (lf 7315742819) (lf 12080021511))) (node (node (node (lf 112161729937549) (lf 13892911144) (lf 112161729937549) (lf 112161729937549)) (lf 8781505959783715651750) (lf 101553310987325458780586000) (lf 67076786634802)) (node (node (lf 84022336846697872777953286) (lf 126456320278586) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015642841255) (lf 68725718605909) (lf 16980582593)) (node (node (lf 12819112095) (lf 131956428636256) (lf 12819112095) (lf 12819112095)) (lf 139100905971869) (lf 1876069) (lf 3350935)) (node (lf 30239321546787) (lf 98531217785703672605851654) (lf 62129722662989) (lf 1695879))) (node (node (node (lf 5435957257) (lf 11543371820) (lf 5435957257) (lf 5435957257)) (lf 62126769446929) (lf 1744981) (lf 136905708208312)) (node (node (lf 119307280507017) (lf 13422362691) (lf 119307280507017) (lf 119307280507017)) (lf 136901614297241) (lf 123709890977949) (lf 3227907)) (node (node (lf 53328528777233) (lf 139654889193596) (lf 53328528777233) (lf 53328528777233)) (lf 140200551866527) (lf 61029808365607) (lf 3211601)) (node (lf 468400752277372964) (lf 972888033719779464) (lf 139104127639725) (lf 17046757502))))) (node (node (node (node (node (lf 155655) (lf 100065759117336) (lf 155655) (lf 155655)) (lf 101716168335497) (lf 876611) (lf 139104396091565)) (node (node (lf 7674638256168252833928) (lf 131952938975276) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849709) (lf 50583239802900) (lf 8389615675)) (node (node (lf 7969714099905612644488) (lf 14227767363) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280873) (lf 123709890928797) (lf 3326211)) (node (lf 53330676293649) (lf 1581121) (lf 135255904018630) (lf 3277149))) (node (node (node (lf 581639) (lf 92369446043676) (lf 581639) (lf 581639)) (lf 26941055131685) (lf 7315628109) (lf 69826438291503)) (node (node (lf 29139004497941) (lf 136351522422836) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 5503500310) (lf 68727732019293)) (node (node (lf 18143888236565) (lf 13422420040) (lf 18143888236565) (lf 18143888236565)) (lf 105015911211163) (lf 8523620447) (lf 3277077)) (node (lf 2885984291) (lf 12953460897) (lf 62129454227529) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 138548935098396) (lf 110511187435657) (lf 110511187435657)) (lf 3288719399) (lf 909391) (lf 508966138500743216)) (node (node (lf 116558702772373) (lf 138550679928886) (lf 116558702772373) (lf 116558702772373)) (lf 846777897163571348) (lf 6376104027) (lf 17114833137)) (node (node (lf 8117414157133615890572) (lf 16912449615) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399599773) (lf 15101321377) (lf 3326245)) (node (lf 55528894308389) (lf 55531042086981) (lf 7181459499) (lf 12483354682))) (node (node (node (lf 647199) (lf 131952670539816) (lf 647199) (lf 647199)) (lf 62125695688745) (lf 8855446076609906966728) (lf 2056371)) (node (node (lf 18143619768341) (lf 13087801408) (lf 18143619768341) (lf 18143619768341)) (lf 9076626847213796245654) (lf 53332555767837) (lf 16712081601)) (node (node (lf 8191210140627843104918) (lf 131956697071716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405471) (lf 486445941139456068) (lf 3342661)) (node (lf 88859811084653856798556166) (lf 40136939708425) (lf 68726792429613) (lf 15301640199)))) (node (node (node (node (lf 1589382) (lf 13087473688) (lf 1589382) (lf 1589382)) (lf 101166412513416) (lf 1794253) (lf 139104127393965)) (node (node (lf 5570207763) (lf 100067638165556) (lf 5570207763) (lf 5570207763)) (lf 132503030833321) (lf 121510599237843) (lf 8255266875)) (node (node (lf 7969822190145161560200) (lf 15301640259) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184537) (lf 121510330736797) (lf 3227913)) (node (lf 88521357631641) (lf 4362469408) (lf 1108016365720617126) (lf 3342687))) (node (node (node (lf 1630343) (lf 102265050841116) (lf 1630343) (lf 1630343)) (lf 216197523944275980) (lf 15906513101) (lf 140203907735783)) (node (node (lf 46732801155093) (lf 105565330604086) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 123709622493337) (lf 68727664902236)) (node (node (lf 88521223397517) (lf 126457259802696) (lf 88521223397517) (lf 88521223397517)) (lf 9224227824150620029098) (lf 8523603999) (lf 3277079)) (node (lf 3422904355) (lf 581699) (lf 57731139051561) (lf 10201653272))) (node (node (node (lf 1155085) (lf 100066832859176) (lf 1155085) (lf 1155085)) (lf 7449468967) (lf 1712209) (lf 1085498367919390896)) (node (node (lf 17044108140563) (lf 13087752250) (lf 17044108140563) (lf 17044108140563)) (lf 1499191) (lf 16846135515) (lf 17114800353)) (node (node (lf 6375612447) (lf 126458065109076) (lf 6375612447) (lf 6375612447)) (lf 106115557138589) (lf 8302034753247350751392) (lf 3326247)) (node (lf 55528357404677) (lf 117111747322053) (lf 62129722712165) (lf 1597447))) (node (node (node (lf 1302663) (lf 98967589650476) (lf 1302663) (lf 1302663)) (lf 62125695672361) (lf 696403) (lf 16712130791)) (node (node (lf 13745371906056) (lf 123158187999296) (lf 13745371906056) (lf 13745371906056)) (lf 101717107974313) (lf 68725718556749) (lf 1144052860462039232)) (node (node (lf 35736342749209) (lf 136354877866086) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117047) (lf 15839568068) (lf 3162443)) (node (lf 127005875364007) (lf 468414498119122952) (lf 110016824881924623630434348) (lf 16107044871)))) (node (node (node (node (lf 2483200005) (lf 116558433779736) (lf 2483200005) (lf 2483200005)) (lf 58827831861283) (lf 1925315) (lf 62129856929895)) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 990910679573217428) (lf 16980599003)) (node (node (lf 10404368998033204142098) (lf 16107044931) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9150449853405433495704) (lf 8265136760400524181660) (lf 3162383)) (node (lf 106113677893785) (lf 12953575609) (lf 57731273498665) (lf 3195245))) (node (node (node (lf 40134925950981) (lf 109961632350236) (lf 40134925950981) (lf 40134925950981)) (lf 130304007577771) (lf 13758931085) (lf 62129856946257)) (node (node (lf 46732801122309) (lf 12214460470) (lf 46732801122309) (lf 46732801122309)) (lf 102266796671155) (lf 136904298930377) (lf 69827243663455)) (node (node (lf 103914654638229) (lf 139651399532616) (lf 103914654638229) (lf 103914654638229)) (lf 9224227823600260169882) (lf 53332690051105) (lf 3326235)) (node (lf 55528088969251) (lf 1630403) (lf 66527500509225) (lf 11275395112))) (node (node (node (lf 95118293082253) (lf 13087604776) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 62128917192777) (lf 811091)) (node (node (lf 3691192343) (lf 116560715481146) (lf 3691192343) (lf 3691192343)) (lf 3691298838) (lf 53332555817045) (lf 17114603713)) (node (node (lf 423355959239458838) (lf 139652204838996) (lf 423355959239458838) (lf 423355959239458838)) (lf 139101174472861) (lf 7181492323) (lf 3178801)) (node (lf 88255274414894044026257412) (lf 1026932878649893058) (lf 59930565189677) (lf 13422878792))) (node (node (node (lf 1187857) (lf 11543273516) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 679955) (lf 16577781943)) (node (node (lf 84122774184073) (lf 136352327729216) (lf 84122774184073) (lf 84122774184073)) (lf 106115288719513) (lf 105180088500219139439820828) (lf 3162371)) (node (node (lf 35736342732825) (lf 138554572243056) (lf 35736342732825) (lf 35736342732825)) (lf 105015911309471) (lf 15839568068) (lf 3293515)) (node (lf 26940786663461) (lf 972891882211819716) (lf 132507057873069) (lf 16912449543)))) (node (node (node (node (lf 1105927) (lf 131951596797976) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 6241787981) (lf 62129856897071)) (node (node (lf 29139004465171) (lf 123157382692916) (lf 29139004465171) (lf 29139004465171)) (lf 3691421747) (lf 6376022039) (lf 17114816699)) (node (node (lf 120409073885339) (lf 16912449603) (lf 120409073885339) (lf 120409073885339)) (lf 67074169126954) (lf 9298167940976408625308) (lf 3293455)) (node (lf 106113677861009) (lf 12953559217) (lf 66527500755017) (lf 3285391))) (node (node (node (lf 79790579942186610048679940) (lf 125354795368476) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8707709976289488486540) (lf 1695823) (lf 62129722499121)) (node (node (lf 99516339658901) (lf 125356540198966) (lf 99516339658901) (lf 99516339658901)) (lf 29140413874196) (lf 1117015867454554312) (lf 8523726942)) (node (node (lf 121506572181645) (lf 15301640271) (lf 121506572181645) (lf 121506572181645)) (lf 139101174472891) (lf 53332622934048) (lf 3326241)) (node (lf 29140078370853) (lf 55530505183301) (lf 7315742763) (lf 12080701492))) (node (node (node (lf 139271) (lf 116559507521576) (lf 139271) (lf 139271)) (lf 1450033) (lf 101553901283135817486237712) (lf 2056439)) (node (node (lf 100615985504407) (lf 131953878499386) (lf 100615985504407) (lf 100615985504407)) (lf 135802505322663) (lf 51133398294557) (lf 16980517089)) (node (node (lf 10671579287) (lf 136354475212896) (lf 10671579287) (lf 10671579287)) (lf 139100905906333) (lf 59930162520133) (lf 3178821)) (node (lf 30239724216359) (lf 927851487757353094) (lf 62129722662957) (lf 14227767303))) (node (node (node (lf 3288604689) (lf 116559775957036) (lf 3288604689) (lf 3288604689)) (lf 91880723694654925561987088) (lf 51132995624981) (lf 2056315)) (node (node (lf 119307280490633) (lf 13423370312) (lf 119307280490633) (lf 119307280490633)) (lf 106115288703145) (lf 139103053766869) (lf 3252619)) (node (lf 53330676293661) (lf 140200551833775) (lf 61029808136231) (lf 3244369)) (node (lf 468396903785332744) (lf 972891882211819656) (lf 139104396091621) (lf 85772107743256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe2a4bfc6630589 0x164c4b6498184e6 0x16644b349838b4a 0x14fa4c1c98312ca) (w 0x150a26dc4db0a46 0xb4a4c2c45309d6 0x14a44c3c4a50cb6 0x187c2c1498981b6)) (q (w 0xc14162498b83c6 0x263e32c82d0931b 0x8424c8c3070cf9 0xd34162499383da) (w 0x1c5c3d38756932b 0x265e03482810eaf 0x1c24383499980fe 0x1a1c355499b801a))) (q (q (w 0x267e2e68570933b 0x1dca4d0c3050591 0x3420486fd0f4a 0x269604b82ca9347) (w 0x8324d3c29f0579 0x1bfc37e49a984be 0x1c624d5c00d0dff 0x3403486fb0f52)) (q (w 0x26be17882c8935b 0x23fe3eb88ff001d 0xb224d8c0450425 0x2fc16449b38186) (w 0x26de0c2838c936b 0x19724dcc2a10579 0x71c15d49bb88de 0x26fe3018570937b)))) (q (q (q (w 0xc7c35582290715 0xb440ec820a9383 0x27160e682ba9387 0xaea4e3c057010d) (w 0x13b429f49c9837e 0x1a438487209397 0x273618282cc8e43 0xb2a4e7c0570485)) (q (w 0x1e9c38549d1818a 0x274e03480430e2e 0x106a4eac4f30d59 0x16324ebc50909fa) (w 0x144435949d983da 0x27760bb839293b7 0x19aa4efc5270a7d 0xac416249e18d32))) (q (q (w 0x279625a867c93c7 0x14fa4f3c1110641 0x27ae27389e982fe 0xb224f6c04f0485) (w 0x27c624b89ef8cd2 0xb124f9c6710cf9 0x27de15889f5868a 0x125a4fcc5c90b0d)) (q (w 0xbcc16449fb8a0e 0x1ea43b849fd8562 0x27fe03484090e32 0x83a2bec57d0d75) (w 0xc144294a01860a 0x6840864a038602 0x30c1664a058972 0x28261e8856e940f))))) (q (q (q (q (w 0x3a505c6c911dd 0x1d2506c8cf0f8e 0x254a49dc7e11276 0xffa507c4bd0966) (w 0xacc1624a1188c2 0x28561e883fc9427 0x285e42b87b7001d 0x82250cc60d0ae1)) (q (w 0xf442ba4a1b851a 0x286e1858a1a943b 0x287e14682ff0411 0x24763fa891d001d) (w 0x28863f88919001d 0x3a398c7a90e61 0x11aa473c7cb11ce 0x10ae1ff83fd0856))) (q (q (w 0x41a511c46f0911 0x11e424b4a258342 0x28a61da8574944f 0x3a515c2a705a1) (w 0x1d243cc7bb10f2 0x1f2c0074a2d8512 0x112422583fe945f 0x28c60f5821087ff)) (q (w 0xb82519c02d041d 0x19bc2c44a3586d6 0x28e60ae8074946f 0xdac51dc66305d1) (w 0x1d251ac1eb146a 0xedc1fe436786ce 0x43251ec00f076a 0x15aa51fc1a10976)))) (q (q (q (w 0xafa520c5510b26 0x203c0074a43853e 0xcc2523c7af148b 0xf82524c2e50cbe) (w 0x1a1c3564a4b8cde 0x293e514800e949b 0x294634085e70d55 0x1db244bc897001d)) (q (w 0xb123b6c72f0f3e 0x7b41074a5386b6 0x19d41c082e494ab 0x2966147821294af) (w 0x15e2327c5cd0c9d 0x18342b74a5b8bfe 0x297e12a807494bb 0x1d23f0c7e1001d))) (q (q (w 0x13942a14a6183d6 0xdc41b9807494c7 0x299e3d9800e94cb 0x299a44bc7bf112d) (w 0x24243f04a67906a 0x2472484c4b30fc3 0x20d40074a69897a 0x29ae486800e906b)) (q (w 0x29be0cc8a6d8fca 0x86a538c0c50591 0x86e11782330b7e 0xb82117c0c1020d) (w 0xb92539c1eb06ea 0x57452f4a7586f2 0x5760ac8331066a 0xd9a52fc5270d79)))))) (q (q (q (q (q (w 0x1c243bc436786ca 0x29de467800e8e13 0xad408e83771491 0x29e60cc81069493) (w 0x228253dc8b3001d 0xa0c5184a7d9432 0x1a6434f86ec9463 0x2416482800e94ff)) (q (w 0x2a061bd837d00e9 0xb02541c5c70649 0x19d417242c18542 0x2a1e11c8144950b) (w 0xcc2544c375065d 0x1dc42044a8b8682 0x2a3e06382ca951b 0x84a548c61d0c81))) (q (q (w 0x8745444a938532 0x4741bb83309513 0x2a5e5448075152b 0x29e254cc6550d59) (w 0x19442b54a9b8972 0x2a7e32a86bc953b 0x1222550c68d063d 0x2bc551c2bd0cb6)) (q (w 0xfbc03e83ec954b 0x2aa623784a4954f 0x2aae2dd85c10acd 0x2ab603d80790721) (w 0x1aaa557c3b50aed 0x116c3234ab18d02 0x1bea55ac27d1567 0x15442b44ab78f52)))) (q (q (q (w 0x2aee15082ba9573 0x2af630e85270d7d 0x1be637c876f0811 0xf343b787a70ebd) (w 0x121420480b70edf 0x194c3428683090e 0x12c1094abf8d52 0xa64561c30b1583)) (q (w 0x2b1e0f68588958b 0xe32145c28b00e9 0x37c03a4ac982d2 0x2b362fc85709597) (w 0x1c8a567c4790935 0x3405d86f70f4e 0x2b462ed86aa8e47 0x106a509c3391425))) (q (q (w 0xcc2569c4390b96 0xb0a56ac2b506c6 0x13fc5674ad7815e 0x7842d181fe959f) (w 0x165c0f081fc95b3 0x15a432886aa95b7 0x8c01282d495bb 0x2b862f1899c95bf)) (q (w 0x2722571c1e105a1 0x87c1204ae58542 0x19442b44ae78692 0x15ca575c6af15d3) (w 0xf407745738c06 0x2bb60af81228c07 0x2bbe49287fd001d 0x90a578c1df05a1))))) (q (q (q (q (w 0x1c0c3ba4af380b2 0x1dd63c387038812 0xea207cc0f90411 0x1a4c5774af584be) (w 0x2be6057848895ef 0x18ca57dc097028d 0xf40794afd84b2 0x2c061e0848c95ff)) (q (w 0xe4a581c3c11445 0x195c2444b0584f2 0x6140764b078ad6 0xf042d3856c9613) (w 0x2c3625e867c9617 0x161c2c686d915f9 0x2bf634a86930cbe 0xe32587c5510acd))) (q (q (w 0x1dcc2044b1182ee 0x2c5622b85429627 0xb2a58bc45707e5 0xbfc1624b19817e) (w 0x2c7623784869637 0xb8a58fc17f0721 0x1e9c38b4b2183da 0x2c8e22f80690ef6)) (q (w 0x126a120c0590481 0x2c9633284950202 0xb1a593c0c5058d 0x9ac1c84b298186) (w 0x2cb604b82bc9657 0x1a2597c71900d1 0x1d213fc27f0eae 0x16123abc291050a)))) (q (q (q (w 0x35c1694b3187b6 0x2cd632d84869667 0xf045874b37857e 0x2ce60e38a42961f) (w 0x2cee06a80d11359 0x121a59ec29f0575 0x13942434b3f8ca6 0x155c2ac89a29683)) (q (w 0x12f402583fc8ab3 0x2d1605780f29687 0x12625a3c34f0599 0xb2a5a4c2c90cd2) (w 0x2d3624c8b4b8cd2 0xb9c17282571471 0xfc622c83f09473 0x2d3e28384ab0939))) (q (q (w 0xb525a8c511092d 0x17343594b53853e 0x71c2d4820296ab 0xacc1a082ca96af) (w 0x76412f820a96b3 0x1de63bc840896b7 0x1ab25aec2ff0599 0x2d863438b5f89da)) (q (w 0x2cd605a8b350579 0x19f25b1c43b00b5 0xc1c1664b658cde 0x28d617a8a3496cf) (w 0x161a5b4c0d70949 0x1c3a5b5c6730c5e 0x107455f470f8f4a 0x2afe272864708ae))))))) (q (q (q (q (q (q (w 0x2db60f6804b0421 0x323b1c7a50ec5 0x51a37bc7a70dee 0x1af25b7c057032a) (w 0x148c2514b718d02 0x2a6415e4b7388ea 0x2dde2b888be96eb 0x1ab25bcc7c700e9)) (q (w 0x103c28c4b7b8d02 0x2a644e445198a3e 0x2df622b86468a3f 0x10e430984190a29) (w 0x103420a851496ff 0x179c2f189669703 0x2e1623784a69707 0x1ac25c3c04b041d))) (q (q (w 0x194c2424b839706 0xeec5c5c6ad1713 0x2dfc26a8b830af2 0x2dfe352847d044a) (w 0x28ba5c1c5e30d61 0x1a945c08b7f0daa 0x1140434a2f88fa 0x2e363698a2e96ff)) (q (w 0x2e3436b8b8311e9 0x1d2517ca2f09aa 0x28b21bfc37f0702 0x16dc3eb4381852e) (w 0x16844974a2d8f6e 0xedc1fb4b8d90b2 0x167c4324b8f876a 0x209a5c6cb8d0b6e)))) (q (q (q (w 0x218a5c8c85713ae 0x1d25c9c1cd037e 0x14621b5c36d06d6 0x2a4a5cac1970342) (w 0x37c5304a938096 0x3a530c2e505c6 0x2e040074b97922a 0x29ee3e18a7a9733)) (q (w 0x2bba5cdc4d516f5 0x28be51784d516f6 0x120632b84810ad5 0x1ac45c585650575) (w 0x1d743b34b9d853e 0x342128707079a 0x2e7e23784848ecf 0x1eba5d0c29f1379))) (q (q (w 0xac01487b31536 0x233c4eb882e9747 0xf343b18798974b 0x10942af80b70bda) (w 0x11bc5cf865d090e 0x105620a800e8f33 0x2dc43fe836711c5 0x1ecc1b3882e974f)) (q (w 0x271e23289c68f67 0x2ea646c852711c5 0x2eae20584130a29 0x133e26784d10661) (w 0x2eb6352847d1731 0x1aa432e85bd0f31 0x1f0c340829f08de 0x1b545d687d10ffa))))) (q (q (q (q (w 0x1bac31a83e309aa 0x2ebe14f8ae28f33 0x2ec60a0843b00b9 0x8325d9c1c71105) (w 0xb41064bb583b2 0x90c2e686a8976f 0x25c09f84870ca6 0x199c196413f89aa)) (q (w 0x15e446d432d8666 0x90a199c5cd0aca 0xc541d44bb98b9a 0x502024c19b0092) (w 0x10b428a84d1027e 0x11c02b8bbb810e 0x14641a98b950522 0x11aa5dec6a508fa))) (q (q (w 0x10e4121442d885a 0x11ae0a084d10a2a 0x1c72268c4a10b09 0xeec1fd471d8f3e) (w 0x2eb4014802f173e 0x2eac5de842d09aa 0x239c3cc86a508fa 0x1eec007442d945e)) (q (w 0x1a9423e8b81145e 0x2efe0188106977b 0x11aa216c42d1779 0x66c1488057027e) (w 0x1a9423e851906a6 0x298c0c18b3a88d7 0x69435486370c42 0x123434086bb0036)))) (q (q (q (w 0xb4c4718a63966e 0x2994057829f05a2 0x236446687c511a6 0x1f1c40488df115a) (w 0x2bc5314bbd949a 0x1ff414f82d105a6 0x1f943f887c30f5e 0xda400f87db0fa2)) (q (w 0x13542358bbd06ce 0x11ae352847d1756 0xa4402b80491775 0xd4c33c82b90336) (w 0x126352847d0a32 0x2eb4531c029176d 0x19e415c83a9062a 0x1a9423e851906a6))) (q (q (w 0x1d9c55f4bb788d6 0x1f0c14f8adf173a 0x123400d81b508e6 0x2bc2d98b37090e) (w 0x1f943f887af0f6e 0x3c3b3c7db0fa2 0xf8c5db825f051a 0x1354352847d1702)) (q (w 0x1d9c0fd8b36957f 0x298c3db80af168a 0xf8c26a8bad0f5e 0x1d2531cabf02d2) (w 0x97c14682850ece 0x12455f819114c6 0x14641f184d508d6 0x126352847d1756)))))) (q (q (q (q (q (w 0x17442f0876f0811 0x11c400d86a90aca 0x290c243848d0ca6 0x21c44438803015e) (w 0x10b4024887710fa 0x239c3cc83e309aa 0x32c0874049945e 0x11c0438057072e)) (q (w 0x32e25c8b9508c6 0xb4c1cb80cd0211 0x118e45c842d853e 0x22b21fac3f50b15) (w 0x4fc2318367085a 0x32c25c8b9506a6 0x293415c86a508fa 0x104c28e442d89aa))) (q (q (w 0x4fc5d1440b8816 0x2cd40728353085a 0x102c3d9413f89aa 0x13545268b35027e) (w 0xae4352847d0196 0x4fe5c7800e8197 0x238a205c54d0972 0x1354209ca4d16f6)) (q (w 0x87c196442d8dae 0x118e5d189d70266 0x10b420587d30fba 0x32c072812506a6) (w 0x212405a82bc8197 0x2322205c29f1736 0x135436b840b16f6 0x11ae05a89b88817)))) (q (q (q (w 0x162a065c0cb0815 0x244228cc1d90c2a 0x1aa42ed851d955e 0x24641968681046e) (w 0x1d4007811d124a 0x4943e98462846f 0x118c36b823688c7 0xe641a980e509aa)) (q (w 0x1e6406582850522 0x8de5bd894a8197 0x32c21644638dae 0x21e420584d508c6) (w 0x152c2a6813e8197 0x102e193823a827f 0x1ebc216c0af16e9 0x50209fc4d5027e))) (q (q (w 0x47419682350192 0xd4c0ce807506ce 0x4fa2a6c291050a 0x28bc47380490196) (w 0x1a943e58b988093 0x1e9c39c40cb88fa 0x1a40c4813f8e2e 0x1d9e1ea85788313)) (q (w 0x1dbe28a843915e5 0x1e66057846f1681 0x12fc58e8097020d 0xa4015867908fa) (w 0x11f43528b95175a 0x2bc58e47b389aa 0x13543d9800f0f5e 0x32c352847d1702))))) (q (q (q (q (w 0xf9425147b38092 0x4fc03448b98a7a 0x298e0ec8588827f 0x25aa557c4810909) (w 0x24941e089d70bf6 0x1aa43298681090a 0x24422fdc4d50b9a 0x1aa42ed8abf8af2)) (q (w 0xed448c89250d02 0x8dc26a85fb001e 0x8de36b86eb09aa 0x17ee297852d13fd) (w 0x6d423984711345 0x2e3e59b8487038a 0x8dc26a8b351069 0x2dec36b87fc846f))) (q (q (w 0x239c3d984d5046e 0x2bba024c04911fe 0x17242b8423786d2 0x2dec36b888c906b) (w 0x13543d9804910ea 0x12c52c4049945e 0xad4267876e8f67 0x1a9423e835306c6)) (q (w 0x2cdc0e389668edf 0x4740a080970aee 0xa4443380750322 0x1dbc149828d050a) (w 0x10e42198bab09aa 0xad426785150876 0x1a9423e835306c6 0x1fc41498af28877)))) (q (q (q (w 0x133c28a84390876 0x11f435282b506c6 0x29343e3443b86a6 0x135421d800f0edf) (w 0x1a9423e8b810092 0x17445c7443b8196 0xbac33a86ec94b3 0xb401582b506c6)) (q (w 0x19e43528bad0ede 0x18d4065804909aa 0x1a0435740cb8876 0x1a8410f832e8877) (w 0x1dba579c2b50edf 0x2b1a3b7c2b5068e 0x2b4c11d4ac78cee 0x233c1b580570486))) (q (q (w 0xd4c27e88d50f8e 0x1f1e26a8a4d06c6 0x237c5c0caf313ad 0x203c5c04b959232) (w 0x10ec4924b819012 0x90c11d85cd15a6 0x71c28e4ad389aa 0x275c5c882390a3b)) (q (w 0x4d40928af3065a 0x10ec2f08b8e826b 0x238c4288ba50b72 0x135446687c511a6) (w 0x2cdc56981350b73 0x13545ca8b81015e 0x296209ac4fd024a 0x2174057843b0bc2)))))))) (q (q (q (q (q (q (q (w 0x24044a2894b102a 0x4d221fc43f0fb2 0xbd417b843f149a 0x1f1c1d486d70dd6) (w 0x4d61a9819d09aa 0x293421fc8d516f1 0x4223e3c36306da 0x59e06f81670266)) (q (w 0xad4015802d05c1 0x16e23ecc43f00ea 0x59c2a68809015e 0x152c2a287d900de) (w 0x49423e82b90dae 0xa1414887c7172a 0x67409a8293051a 0x4d41d1835309aa))) (q (q (w 0x4d426a8462826b 0x59e26a8a4c826b 0x12406588e7026a 0x32e05a8b748093) (w 0x12426a8b3514cd 0x1d52024ca2f10f2 0x4d610c84090e12 0xe8e3ac879f0e79)) (q (w 0x15c1a3840b0289 0x1dc43d4879c8817 0x1cca231c4090c52 0x151608b800d0dfe) (w 0x69c0488151016e 0xc7c19089b90576 0x152e343829f05a6 0x152a2a6c4e51499)))) (q (q (q (w 0x271a2a5ca4d09ba 0x1a8419745b9808e 0x47c543832c8dff 0xd1c30485f70836) (w 0x182605189ac8bef 0xa1e14a828700e9 0x268a384c0c9028d 0x1aac15d81a90b7a)) (q (w 0x11fc34382a10cba 0xa8415e80b70146 0x15a239ec4ef09ba 0x1cf45bd47558cb2) (w 0x1f1e2728b368eb3 0x48a205c40b06cd 0x1f6602b8145082a 0x2056205835300da))) (q (q (w 0x8fc0b082550709 0xa7c4e1423f828a 0xc2c2728a4d115a 0xe1412a823a90bb) (w 0x82a12ac14502c2 0x11a42a7425784ae 0x50c109804b01fe 0x95c03a816502c2)) (q (w 0x29ac375825500b2 0x2054532830b10ba 0x15b207fc3530816 0x176c2d2843b0906) (w 0x58647188df11b6 0x23620b2c4e50825 0x1f8c48588bd0a96 0x102c092816504af))))) (q (q (q (q (w 0x124473881514ca 0xf240e2801c82cb 0x3403e855b016e 0x11bc06c86470cba) (w 0x1e4c38c806904f6 0x1dc43d287a90dfa 0x55430c84090ee6 0x2e9c35d81df03ba)) (q (w 0x13bc16882d315c6 0x13c2d9843b09ba 0x1a04375825511be 0x1f144698851053e) (w 0x267445688e3119a 0x299420583530b9a 0x50a12ac0ff102a 0x153a1c2c09713ce))) (q (q (w 0x1d9c25c8a0507ea 0x233c0e388db072e 0x1e542ad89ba872f 0x342ae87070eba) (w 0x290c05b80a302c2 0x148430a8619072e 0x7640ee80cd11ba 0xb4c5718ba70d76)) (q (w 0x237c14f868105a2 0x238c46687c510a2 0x8fc02c847d115a 0x299407f82550dd6) (w 0x3fe1a9840b102a 0x1a1c0b0c3851371 0x1240b280ff0542 0x8f207fc8e706a6)))) (q (q (q (w 0x50c08e8075043a 0x14743e38165812e 0x139421d85cd139e 0x3c486892510ae) (w 0x3fc1d4830b0092 0x1aa211fc8e706a6 0x1484361425589ca 0x105c5148610870b)) (q (w 0xe5e00786a5081a 0x22cc2728b9d157d 0xe5c00783b5121a 0x8fe473823f0daa) (w 0x8fc2728a4d14ed 0x8fe11f812504ae 0x191c30c827b13fd 0x2ac449242578c82))) (q (q (w 0x259a1cbc5cd001e 0x290a1fac5ad0b66 0x215c4e7851d02ca 0x5961cb800f1166) (w 0xe5e491854b11c5 0x11fc205c3b30cb9 0x29dc52689b90a96 0x49456f83970d02)) (q (w 0x1d644564397853e 0x1f0445b88b11192 0x8fc36b8165072e 0x12407f83a90616) (w 0xdaa07fc8e706a6 0xea41b1836d0fb2 0xd4c02480ff05ee 0xf041f740ff91ce)))))) (q (q (q (q (q (w 0x8fe277840882cb 0x95207fc90501fd 0x17dc48689250d02 0x173412a43978b9a) (w 0x1d410e8653047a 0x50c2438057023a 0x32427280af028e 0xae4007890d101e)) (q (w 0x1c22209c35308fa 0x1534456443b80ae 0x24f439e45f7917a 0x2b7c2a68a4d1216) (w 0xccc12a4707853e 0x2d0424686530776 0x236405784e50f8e 0x17dc38383339012))) (q (q (w 0x3fc47380490826 0x8f42ba86108827 0x15c08e8075043a 0x105c06481470286) (w 0x1a9400783b5081a 0x12447380ff06a6 0x239c37582b908fa 0x2bc40645f78826)) (q (w 0x322a5c9b90a96 0x152c53b46fb8df6 0xa7c07f812515be 0x1b5c464454b8bee) (w 0x22dc45888ad0eb2 0x104c2fb854b0f82 0x1472209c90511ce 0x243453f87c7072e)))) (q (q (q (w 0x24521cbc69f0cf2 0x185430e825d03de 0xe5c37589190d76 0x19fc34f832b124a) (w 0x15c08e8a9700ea 0x2bc42b81470286 0xea440782f50192 0xae41b1800f056a)) (q (w 0x239c1a9804908fa 0x2062064c41301fe 0x29344dc84e5015e 0x97606480ff0666) (w 0xcae1a9843b06d5 0x2094199c0af1371 0x11cc32e439791c6 0x6d40e3800d0ab6))) (q (q (w 0x1e4c37e82bf038a 0xcc00d81fe8877 0xa8c57c800d03d2 0x1d2c21d865b054a) (w 0x8fa21dc0af0dfa 0x10945c7423f89ba 0x1dcc11f848d0d52 0x188430e843b0f4a)) (q (w 0x1aec05786810c32 0x202446f88510b66 0x1a0446687c511a6 0x26e40578a44847f) (w 0x1bac1678397047e 0xea417a825d0dae 0x12407f80c90656 0x239c1a982b908fa))))) (q (q (q (q (w 0x1a7c36140c98826 0x241406440ff8cea 0x3455b872a8193 0x97638e8068847f) (w 0x20f2195c5bb0d71 0x11bc5b443978dd6 0x3260648a668827 0x324065c4f30195)) (q (w 0x10ee59f86ac8193 0x160a28ec911001d 0x17de30e854b8aa2 0xf821efc3b707bd) (w 0x113431943e1876e 0xf5e1da83d6889b 0x7c223dc3b908f5 0xb40f941f1805a))) (q (q (w 0x38e01580e283e7 0x119a070c02b01c1 0x112423444678892 0x136014804c8893) (w 0x292a1eac3b507a9 0xde407f4469876e 0x1176220845c81ff 0xfa1eec02707b9)) (q (w 0x84020403f8042 0x10e01080428083 0x14c21e5c3ad0795 0x111c3164531888a) (w 0x18a622386288c5b 0x117a1e6c3ad0799 0x111c315445f8882 0x156e1d9855a8c57)))) (q (q (q (w 0x3720f3c02503cd 0x940f240dd8046 0x7a601281e883cb 0x28fa319c04b1401) (w 0xa9c16946fd861e 0x1c2615a8a728e0f 0x2ae238cc2b51511 0x17f4573471d8b26)) (q (w 0x1d6601089d28e7b 0x1562039c07302b9 0x111c231415d8766 0x156615a8a9688c7) (w 0x29823b3c0231675 0x1924226477185f2 0x322e4c6c10b92 0x1c1400646c18e02))) (q (q (w 0x1c0638d8068801b 0x1a2382c71700d1 0x1ddc20440698e3e 0x1c5e3c8855a8813) (w 0x1a422adc7930ab5 0x1e9c38246918f56 0x1c6e3d487608e0b 0x1e5a38fc7a90f09)) (q (w 0x1ea437d47618f52 0x1dce3d48a8c8df7 0x1daa38bc7a90e2d 0x1e94392476b8f4a) (w 0x1cb63d2872c8e4b 0x1d2a3a1c7a50e85 0x1e942ad474b8f4a 0x1b063cf86c08ab7))))))) (q (q (q (q (q (q (w 0x1d92388c78d0e21 0x1e3400647658f1a 0x1a63c68068801b 0x1c4a204c78d0811) (w 0x1d7439447138eba 0x1cde3ae87368e53 0x1d1a39fc75d0e7d 0x1d743a747478eba)) (q (w 0x1d6e3ae875a8e9f 0x3a1dac3b5001d 0xee4007440d881a 0x105e20b800e8773) (w 0x3a1d5c3ab001d 0x1f3c00743b7876e 0x1dde481800e8ebb 0x106a007c921001d))) (q (q (w 0xebc1ee441b8fa6 0x1f7448243dd8886 0xf7e22583de8f0b 0x11a21f0c44b07c1) (w 0x96c2e4444b8896 0xeae3e883aa88d3 0x1d721dbc02f076d 0x1f6c3bb45c9803e)) (q (w 0x106e3ee841a8ebb 0x2e5a28ec7e90a39 0x1fe400747778fda 0x1ce0378072801f) (w 0x27622acc3470ab1 0x17940ea478d8cee 0x1bdc4d587411626 0x1e4e3c280748f23)))) (q (q (q (w 0x19a43cac3b50935 0x1e7e14f82d08f2f 0x126a3d2c29f05a5 0x38c08247a78cd2) (w 0x13d43418b128f53 0x1eae35886ab09c2 0xd9c03a811d0659 0x1f3e2aa865c8f8f)) (q (w 0x1f1a3e9c5530cb9 0x1f1e19d82850522 0x1f6615182a51355 0x21e0238465010d) (w 0x7ca232c6a309a5 0xad417082e50cee 0xa3418583a889a7 0x1d5c06f84d28fbb))) (q (q (w 0xbdc3ee83a9050a 0x26b2142c3630676 0x1e3a407c3ab0eba 0xd1c4e7478f8e42) (w 0x41c1038108902b 0x81e0ec82d5019a 0x206613485d113fd 0x218242bc665092d)) (q (w 0x2bc242ec9590b5a 0x9ac1c548b3854e 0xb42467c8031193 0x10d41ea48d583ba) (w 0x209a480c5750ae2 0x191a481c8291192 0x7743b3490584e6 0x1b7436d88ee921b))))) (q (q (q (q (w 0xe260c283889223 0x5e448ac0d701d9 0xb440ef890c9233 0x24865888a66921b) (w 0x2436153890d0e0d 0xe22492c1851609 0x16343f6494584d6 0x26ee30a85889297)) (q (w 0x21ba4e1c8c910f1 0x1d4c10c49c79192 0x273e2e28219801a 0x2cca4e9c45313fd) (w 0x9e451049d7854e 0x275c52349e78722 0x1a43d086289403 0x28a605782bc940b))) (q (q (w 0x1b644214a2f853e 0x291636c8886947f 0xb32525c8c910fd 0x1b744734a59812e) (w 0x1b7436288fa94c3 0x29ae239848694cb 0x252539c65f0b11 0x1d9a53bc47301a2)) (q (w 0x29fe07980ed0072 0x2a1e01c818301e5 0x2a26292852b13fd 0x2a362d783c1160d) (w 0x78454bc5510b09 0x2afe3b583dc956f 0x187435d4ad38e02 0x2bc60bf854295cf)))) (q (q (q (w 0x1dca59dc3b90cd5 0x7143044b698c32 0x138c3bc4609836a 0x15b25c0c4d716f3) (w 0xd5c0a34b8f8bbe 0x28c05b89a29723 0x161c12c81f0972b 0x163412c844c83e3)) (q (w 0x61453642598b0e 0x1aea5cbc6db0722 0x2e7630e8b998d1a 0x19f25cbc279172d) (w 0x1a3452f4ba585e6 0x2e5e5cb8a46974f 0x2eae05484e7090d 0x24464888a5f14c9))) (q (q (w 0x18745d6c5270d71 0x29943468910976f 0x249446c4911972e 0x1b7452389111196) (w 0x244636c8a210db6 0x1734492c1c30ad1 0x266c3c04a6590de 0x117c37c877a8f03)) (q (w 0x8c01080ee8ef7 0x2eee50c8878972f 0x28825d9c1bf1765 0x17e43594bbd8c0e) (w 0x298c0fe4bc18d2a 0x2f0e17682c494c7 0x173c3214bc586a2 0x135c2434bc78c32)))))) (q (q (q (q (q (w 0x154c2b44bc988e2 0x187435c4bcb8b9e 0x2446488891c979b 0x3a5e7c4b70cf9) (w 0x177458949119222 0x24464888a1697a3 0x1dca5e9c4e30799 0x2f2c2b68bd5878e)) (q (w 0x19742b1848897af 0x6dc0e486fb08e6 0x2f2c5ea8b0697b3 0xf2437d4bd597b2) (w 0x196c15682af0912 0x188435d4bd597aa 0x114c5b44bdb8d1a 0x1af25b4c6470c86))) (q (q (w 0x102a5eec68d0a56 0x111435c440b8762 0x53c35e4bdf888e 0x2f8e21183cc97c3) (w 0x1bec23984870912 0x2f963828b2f0ebe 0x2f9e34681550d79 0x11c426b85250999)) (q (w 0xcce199889697d3 0x121a5f5cbc917a9 0x3b25f6c471098e 0xe425f7c16f02aa) (w 0x3b25f8c2770302 0x2fce3468be117ce 0x2fd645786e31179 0x2f9437d80d30c05)))) (q (q (q (w 0x2f962058b97165e 0x25e25fbc60d0d65 0x23d25fcc6cb0dc2 0x2fee5fc88fb0d8e) (w 0xe325fec2650715 0x2bc44b4bff82de 0x300e08b83209803 0xcac3b94c058012)) (q (w 0x14ec29b83ad04ae 0x2f7c243848909c6 0x11cc60142579792 0x16cc0bc82570cb6) (w 0x2f7c5ed8b2f0e62 0x2f245cb8bf30d1a 0x2c745e98a2284af 0x2cbc2d9868d17d6))) (q (q (w 0x2bfc5cb87050ebe 0x1222195c0f30066 0xcaa5e9c3b1075a 0x2fcc3468bdf04ae) (w 0x197212bcbdb17a6 0x2f4c5ea855508e2 0x2f0e1588bc28657 0x45426f8bed0999)) (q (w 0x2a0c3b944cd88e2 0x1974278812909bf 0x2f7c266846f163a 0x16025eac68d17a6) (w 0x18640f486b90942 0xcc3b981ff01de 0x122437d84f10036 0xa9c15682af090e))))) (q (q (q (q (w 0x13345ea86590cb6 0x2cbc2d98bd3031a 0x1a43a687050e72 0x1a345ef8b9717b6) (w 0xac45e2418d97e6 0x288c1958be2899b 0x2f4c06986fb163a 0x1c143af8b2f0b66)) (q (w 0xab415786fa8657 0x2bfc07980330656 0x2cbc12b818d01da 0x2e5c3468bdf17b6) (w 0x2de20c6cbd317e6 0x1b844ae42579336 0x1b7c47a432b8dc6 0x2e9c39cc32b11de))) (q (q (w 0x1c5c3a4418d831a 0x122432e81e90aca 0x1c5e0d2847301a2 0x2de63a48b3303d1) (w 0x70424684270be1 0x1d845ec86fb0036 0x2f4c346871716f2 0x1bec3a441c1834a)) (q (w 0xabc24481e90036 0x6940e0865b054e 0x191410185bb0c3a 0x2e5c2d986470402) (w 0x1fc077806317a6 0x1ce401c80f30102 0x13e20c6c18d150e 0x11bc51184870846)))) (q (q (q (w 0x7065f687050f06 0x17c6381878709f1 0x11bc51184870846 0x108c244471797a6) (w 0x189438b4423890e 0x2c445f68ba70382 0x63435e86bb17e2 0x1a345ef8b9717e6)) (q (w 0xc1578be4831b 0x45c26f46258012 0x2f4c5d5865d0846 0x14f226fc7311792) (w 0x137a38bc45309c6 0x16fc19144df88de 0x7a429d86170c82 0x1dcc01981ff01e6))) (q (q (w 0x108c37d801b022e 0xab424384891756 0x189426f865b054e 0x16cc5e48bd317d6) (w 0x2cbc39880690e9a 0x108c3b944df972e 0x2cbc26f86530d1e 0x137e5cb8bc917a6)) (q (w 0x18964a486cb11d5 0x93c2ad856303f9 0xf322adc2670c3e 0x191432184570abe) (w 0x1be4589875f0ab6 0x16f4321455b84ce 0x19742adc55b0b82 0x99c0048003055e))))))))) (q (q (q (q (q (q (q (q (w 0x76c0d481fc8007 0xcc00d82028013 0x99c004855a8353 0x115c2e783cc8013) (w 0x1d7c30d86450c86 0xab44d586f71626 0xc0d480090cba 0x2f245e984890846)) (q (w 0x21d2001c267172e 0x174c359835106b6 0x2630d86430b9a 0xe2d9846f0005) (w 0x159432385350945 0x187c12783dd03fa 0x99c0d483cd090e 0x1be43af84890b66))) (q (q (w 0x156e5e48bd30846 0x7f4048824b0639 0x190c29d856501da 0x121c1e6855b0c8a) (w 0x16cc13384890352 0x2f4c21186f90ebe 0x93c322424b9792 0x99c01e84570402)) (q (w 0x8540ed81b28abf 0x92c321899b0aca 0x1be43af83cd0ab6 0x122421181a90ef2) (w 0xc32a86510ca6 0x2e5c5e48bd30ed2 0xe2d9855f04ce 0x138c32384250919)))) (q (q (q (w 0x24001877308a6 0x2fec2d984df04ce 0x2f245e98af70c4a 0x34c15689aa8007) (w 0x1dcc1e685530cba 0x2f245e984890846 0x2434787728013 0x1c043af846f0846)) (q (w 0x2f245e98705165e 0x110422285408013 0x2c245cb8008842b 0x854079803315fe) (w 0x9941c84009830a 0xe00181850012 0x1d7c15687cf0799 0x263bc86f91336))) (q (q (w 0x190a125ca830cb9 0x173c19181fb0b8a 0x1bdc3af83cd1796 0x1224004824b055a) (w 0x196c190424b97a6 0x6ac18e424b8496 0x6dc2b4863f03fa 0x1be44cd875f079a)) (q (w 0x194c34784890ef2 0x16cc12586550ca2 0xc92125cbd317f6 0x1dcc156868f042e) (w 0x117c3bf877d1356 0x138c125839104f2 0x54401985410a7e 0x3b40798155019e))))) (q (q (q (q (w 0xc033817115fe 0xe5e48bd3172e 0x972033c60d12cd 0xd74414421797fa) (w 0x9e41c5424b86b6 0x137e0b78b04864b 0x156e22084470c89 0x157e36486c712b9)) (q (w 0x157c4bc86df12c5 0x158e50588fa8abf 0x174e36586e312c5 0x157c2e983250ac5) (w 0x60407940038006 0xe454385d30ac6 0xccc488818d0006 0xb3415883168007))) (q (q (w 0xc5e1ae818d8596 0x25c1c3867914ce 0xbb4163455f8152 0x1b2c57745638562) (w 0x189633c818d0c3f 0x18fe1a8835d1061 0x157c31f80970c49 0x135c29f455f8152)) (q (w 0x102c15388b08c4b 0xab45f48c048e73 0x50c39886fb0222 0x24343e0882d165e) (w 0x1ce45ed8bdf17ba 0x446346863f0ac6 0x694292861904ad 0x8042a086450a86)))) (q (q (q (w 0x60c13d845b0406 0x1ce4088805f0072 0x18d42d986f30ac6 0x2f7c35a85330cf2) (w 0x230a02fc63f0d1a 0x1b842b18917121a 0x2b404b8679031a 0x2a431f868d17be)) (q (w 0x95e31f818c8223 0x1b842b180d71185 0xe40c180f104ae 0x26dc31f805f0222) (w 0x2a404b86790abe 0x212202fc0ad013a 0x174c18b883d0d92 0xe1c0c641118cf2))) (q (q (w 0x2fd218bc0970cf2 0x1b8c2b1890b121a 0x25c33c831704ae 0x18fa12bc68d17be) (w 0x256a2afc24b1192 0x173457186431376 0xac437186b317ea 0x63414e86630cce)) (q (w 0x9ec10081d90596 0x16cc18b82570072 0x63212bc0970cf2 0x4442af82570656) (w 0x25c05480ad00be 0x244433c83330006 0x2cbc30d8b128007 0x80202fc6fb1356)))))) (q (q (q (q (q (w 0x17c2088c1fd0026 0x5fc1c642578846 0x2da422d8b2e862f 0x5f42a1432b8c8e) (w 0xe0018a4682fb 0x2c4a2afc1b70ad1 0xc50645d38fb2 0x221c2ff88828007)) (q (w 0x19e30380668be3 0x3ca30dc5ff1441 0x14720bac03902ea 0xc3f0463f8c36) (w 0x2742444003801e 0x15943bc899b08e6 0x18b23b0c5dd0b9e 0x33c076477d8f3a))) (q (q (w 0x17743b940cf813a 0x24465e58bd7121b 0x222a505c1e90401 0x6941004a8384d6) (w 0x7241014aff8406 0x6043804b098066 0x2eae50c884a96d3 0x27fa001c003142d)) (q (w 0x2f1649f890f0fce 0x21f43dc887713fd 0x2e5c5e989fe97ab 0x1c043a181d697af) (w 0x8041018025034a 0x156c5eb80ad01d6 0x178c2f085d109ba 0x6045fe86ab0d5a)))) (q (q (q (w 0x1a1c56884df0722 0x3ae15c87e104f2 0x1f0226fc5550abd 0xa74165455b95be) (w 0xec41d684848abf 0x2f7c36b89488e87 0x235453d4bd9927a 0x1aa25f1c7791336)) (q (w 0x2fae2778be58bc2 0x1874244865b16f1 0x2040eb86450352 0x3cc57f82030402) (w 0x2fcc5e2803904f6 0x1b5c3a3896b17b6 0x24fc4ac87790ee6 0x20a20d4cbd311e2))) (q (q (w 0x6a20ebc34f069a 0x2f8a0d4c2b90ae2 0x157c39c8bd90ab6 0x2b447381d71786) (w 0x13740d48097013a 0x178c2e884f309ca 0x2b4435586ad0b9a 0x2a120d4c68717d6)) (q (w 0x1dd427b41d786de 0x1d1e30c86ba89ef 0x1dd60b880d501e1 0x1f82542c2ed168d) (w 0x3ae00180eb0352 0x2bbc0d4c6d31441 0xd644404b4794da 0xd644434b79907a))))) (q (q (q (q (w 0x1aec5a34bd99086 0x25225f1c6870b76 0x24f44a186bb0da6 0x245c4ff4bed888e) (w 0xebc25347ef8fde 0x9c2534bf393fe 0x11fc1c680e717e6 0x2ffc5f68bf117ae)) (q (w 0x139421384dd17c6 0x1a1c5fe86ab0d5a 0x22f25f6c8e717c7 0x230a5f9cbc313ae) (w 0x2fcc3758bc313ae 0x2fd63758a6c97e7 0x10262f684090f35 0x2fcc1a783971085))) (q (q (w 0x2fb435684f309ca 0xa9c57143978d0e 0x3ac1cb87e08bdb 0x6d437d40eb8006) (w 0xe5a5f6cb2f072f 0xaec597809b0156 0x2ff45ff8bf11372 0xccc3f04bf18542)) (q (w 0x72458340eb81d6 0x3ac52343338792 0x1d745eb40eb941a 0x1ec441989fe97e7) (w 0x2c4c2aa89aa97f7 0x2f162b88bc49807 0xb4a602c6570b09 0x1602603c2a701aa)))) (q (q (q (w 0x154c2b34c098c46 0x303612484629817 0x27520a5c14b0641 0x9240fe4c0f8d0e) (w 0xab43e74c11849e 0x52e0a5838c855b 0x1f3e0a681550a7d 0x1222609c5531249)) (q (w 0x1b4c5364c1588e6 0x306627286ac982f 0x26744cf8be311e1 0xc07585ad0b66) (w 0x202c4df88ce97c7 0x16b45f1881b103e 0x1aaa405c0eb0b66 0x1bac2a6885d133e))) (q (q (w 0x21762d98a210d0e 0x202a467c4e516f5 0x1f8400180eb10ba 0x3ae2798b7a8007) (w 0x952001c0031419 0x170432e480b8bb6 0x217613c89dc8b83 0x2e924eec2b10591)) (q (w 0x13743564ba58ce2 0x45c39b877897c7 0x16fe18f83210b7e 0x1cde2b386570909) (w 0x163260dc3c10b5e 0x24920f8c66f03e2 0x19442b34c1d8bce 0x176c40583c1183f))))))) (q (q (q (q (q (q (w 0x308e0618b589843 0x2b8a612c1e10b09 0x30962d18c250cb2 0x1c6e1e5871b0e19) (w 0x309e15482ab0df5 0x2b6e0e1826f15b5 0x30a623a84771345 0x30ae15882f105cd)) (q (w 0x2b2a609c5d71825 0xdac17182e503de 0x195435d4acb85ee 0x30be05382bc985b) (w 0x30c601980a501e5 0x30ce28380c1092d 0x2c4a200c4610801 0x7145f6476b8ed6))) (q (q (w 0x30d61dd83f897db 0x30de15983410589 0xafa145c29b0515 0x94c110429b83a2) (w 0x30ee0b9838c9873 0x30f64568687118d 0x126261fc3b50aed 0x19a424b4c418966)) (q (w 0x31161da8b489887 0x30924fcc9f90ae1 0x262c3b34c2587b6 0x139c22b8af0988f) (w 0x31262738b1c95e3 0x312e22b85b50c89 0x2e5626b84e31729 0x35c599865b0949)))) (q (q (q (w 0x274e22d89d2989b 0xb1a627c4ff092d 0x1a2c4ff4c51817e 0x31561e287d898a7) (w 0xe425e8c5cf17a1 0x2a7c1684c5784d2 0x316e23784a298b3 0x152629c68918a5)) (q (w 0x14f202ac7050e2a 0x27fc19589d3084e 0x61c31086190d16 0xe4435f8a5f02e6) (w 0x2b9c32885808657 0x317629c86448e2b 0x2f0a62fc4570a81 0xeec2b34c61869a))) (q (q (w 0x2d260618b4898c7 0x1aba632c5c30cb9 0xc2458646af8ca2 0x31160618c4498cf) (w 0x3722fbc5910bed 0x12ec33e4c698112 0x115c2cd8a9098d7 0x188430c89fe9523)) (q (w 0x31be258867c98db 0x27fc638c6830d55 0x31c2639c2691032 0x71c0fe4c718ba2) (w 0x71c2b64c758b52 0x1abe357856698ef 0x2ae62ed81c71571 0xaf263cc7550575))))) (q (q (q (q (w 0x1c0437d87d90136 0x2ac3ec4c7b965e 0x27fa63ec2c30576 0x41263fc5290a46) (w 0x61c1c94c8182d2 0x61c4ff4c8384ee 0xf0454e8c18990b 0x2dc254ec5af038e)) (q (w 0x7dc15d4c878a6e 0x13645894c8985a2 0x322e35686ab084e 0x1364646c6850d59) (w 0x3246146820a991f 0x322614f8c890715 0x27ea649cc2705a9 0x3ba64ac0c51696))) (q (q (w 0x2b437d4c97813a 0x326e0778c99813a 0x157a64ec66f0b19 0x3144fd455f812e) (w 0x35c1ed8b8493f7 0x328632d84a6993f 0xb52651cc27165d 0x35c1ed84a70cb6)) (q (w 0x26561818994994b 0x26b20fcc1f901dd 0x2062653c1df03ba 0xaea40cc27d0bc2) (w 0xa7c5994ca9837a 0x21cc2f388da9957 0x1a0c2ec86aa995b 0x32c632a8b32995f)))) (q (q (q (w 0x1e603e80790a81 0x32ce03d807d0c8d 0x1d25d8cbb10285 0xbfc1054cb58322) (w 0x66c65a4cb78532 0x32e60de89aa996b 0x32ee15d86590ad5 0x1bec04fc09f0579)) (q (w 0x32f60de81d10fb2 0x42a65fc6591379 0x29520adc10f02b6 0x139c59a4a5585f2) (w 0x330654c82ba966b 0x1d7e37b875f0795 0x1aaa565c6771595 0x179c661c2bb0caa))) (q (q (w 0x13846464cc5839a 0x13b40538b7489c3 0x1d406f82e8991b 0xc2c14b828906d6) (w 0xa26332849a80eb 0x14f2174c5531805 0x11c42444c0388ae 0x159a663c5650ec2)) (q (w 0x31e2664c4890cae 0x17543554ccb839a 0x26c15f4ccd8d06 0x2742667c1c7054a) (w 0x2cfc3544cd186b2 0x7e60fc82d499a7 0xade20d82b71675 0x149c2c086510d71)))))) (q (q (q (q (q (w 0x28ec1704cd587b6 0x19bc4fc825885c3 0x28ee57e86b293f3 0x2762545c2b31515) (w 0x1a045af49d9876e 0x335e2798b1c95fb 0x26b2070c15f01c1 0x61c18f81a7048a)) (q (w 0x3366139880282bf 0x21e216cc2a705b1 0xd641664cdb86b2 0x337e3738a2099bb) (w 0x16442b44ce191ce 0xb41084ce38aa2 0xed424a4ce58052 0x1d6e3ad877899cf))) (q (q (w 0x33a647a86d911f1 0x33a437386dd12ed 0x23cc139888499d3 0x255436c895099d7) (w 0xacc1a2833099db 0x2e9c5064cef8d32 0x2dda679c34519e3 0x29b25bbc5cd0bb6)) (q (w 0xd0c1634cf58d9e 0x33e63688aee99ef 0x1aea67dc68115cd 0x178c5584cfd8c4e) (w 0x301660284a699ff 0xb9a680c0e105c9 0x1262681c02b005a 0xf6c2c04c6398c6)))) (q (q (q (w 0x177c0e68ce29a0b 0x11ee23d866a9a0f 0xb8a684c6810d71 0x128a0b1c2e702c6) (w 0x342e2938a5f0ca6 0x322a686c99f1561 0x15445984d0f999a 0x61c2a14b318b2a)) (q (w 0x192c105445988b2 0x34462ba851c8c97 0x192e0f6864b0b15 0x283254bc595152d) (w 0x11f44804d138566 0x166c30e8cd49a2b 0x338e2ef8ce29a2f 0xb8a68cc67113b1))) (q (q (w 0x346e15a81eb06ea 0x331a1efc02f07bd 0x176c3544cc7837a 0xad41714d1d8d02) (w 0x345c44c4d1f86c6 0x30ce3308c329a43 0x15aa336c66d15dd 0x3292691c3c503a2)) (q (w 0x194c3554ca583c2 0x349e4d280ec9a4b 0xaf415d80b1072d 0x267e4cf896a872f) (w 0x34a633183070591 0xcd2695c0110e45 0x56c0714d2d843e 0x56e04b810a81c7))))) (q (q (q (q (w 0x328e01c80331945 0xf82200c4b90801 0xbc22543e1805e 0x19e03385f08897) (w 0x1f822f8c0bf148d 0x12bc6194d2f818a 0x1ce03680729867 0x2fa2698cbbd10f1)) (q (w 0x16545874be98d16 0x29de1558a76961f 0x2f8a699c2a1185d 0x340c51c4be38d0a) (w 0x2fee41c8bfa9473 0x30a23f7c9430fdd 0xeb43af4c298762 0x16762ce8ab88ebf))) (q (q (w 0x2a221ffc3ff0855 0x1724407442b888a 0x17ee22285fa901f 0x31fa544c025194d) (w 0x11044e94ab9888a 0x31b62238c6c93a7 0x2e3a63fc0211945 0x111c02f4b8f8b6a)) (q (w 0x70622281c080bf 0x22639c27d18e5 0x149c1954009875a 0xb4017858a8657) (w 0x329e33b89d89947 0x308253bc09d14ed 0x70c5c74c218b4e 0x34d61588a7a971f)))) (q (q (q (w 0x2b8a232c11f08c9 0x25c5ac4d37953e 0x4fe09f818a9a73 0x26aa492c5511249) (w 0x33da69dc1c5036a 0x19c46354cf7817e 0x34f627486b098d7 0xacc4e84d3f8bca)) (q (w 0x172c37f4d418686 0x1a8c08f83308b97 0x350e10e823a8dff 0xb2a6a2c2b30595) (w 0xe40784d479a26 0x1e9c1654d498306 0x353608f81449a97 0x33262d583c11991))) (q (q (w 0xcb25c7c3c1171d 0x60c215436586ca 0x18dc31085430a7a 0x9ec133842a8c6f) (w 0x353e04e8a6a8857 0xafa6a8c0ad0665 0x331e057829b198e 0x1aca6a9c755057d)) (q (w 0x35561af860d0d2e 0xb1a058c0b10fb1 0x345c4364d578566 0xec1f84d5990ce) (w 0xfc625e83de8077 0x24c26adc5db0ad9 0x24b26aec9670b5e 0x16d66ae85a90b6a)))))))) (q (q (q (q (q (q (q (w 0x35764528ae71145 0x218442c8d5910c9 0x357e2938b709ab3 0x9e44264d6190d6) (w 0x2ebc4614d63914a 0x28c11f8c689acb 0x28c37d423f816e 0x16b44534d678e86)) (q (w 0x1ac26b4c8a1109a 0x12dc1ef4d6b89ca 0x31be63783de9adb 0x35be15580d105a9) (w 0xb126b8c14714cd 0xf441fb4d7385de 0x98c1388b2e87ef 0x9c44ff4d758ee6))) (q (q (w 0x35e612381fe9aef 0xb5a542c0c51509 0xf045c54d7b83c2 0x1c826bfc4e51afb) (w 0x97c1c54d81830e 0x1f6465489aa9b07 0x361601b82029953 0x2c626c3c345058d)) (q (w 0xbc41634b198566 0xbc41624d898562 0x30453342c58562 0x363615889ae9b17) (w 0x12126c7c4c70d59 0x34ec5894d918782 0x365634c86b29b27 0xb0a6cbc0bf1b11)))) (q (q (q (w 0x71c6a940b18162 0x36662938aa89aa7 0x366e17b81970751 0xb52070c0e105c1) (w 0x13d43584d9d9512 0xf1c2b34d9f8bc2 0x368e2f086b09b43 0x128a4d6c1a51359)) (q (w 0x1d140e94da587b6 0x65c3ee400d801a 0x369e22b864483a7 0xe4a0bec45b02f9) (w 0x36ae0c38da984fa 0x4b26d6c6770b1d 0xd746cb412d93da 0x365e17d89f293db))) (q (q (w 0x36be337831113c9 0x299a6d8c2b505cd 0x107c2a04db38a22 0x183443c441f8a7e) (w 0x36de2d485689b6b 0x36526dcc6490ae1 0x340c59d4d958692 0x36f60de87909b77)) (q (w 0x2cea6dfc6c515dd 0x370e2678dc18836 0x37163bb83b703e1 0xd9a6e3c69f15dd) (w 0x1e142ac43678f0a 0x28e63c28a388ab3 0x1dc2143c785050d 0x1e1454047718f0a))))) (q (q (q (q (w 0xdfe3c2837e9503 0xa121b5c78506d5 0x1e143e342858f0a 0x1d5e3c287568f8f) (w 0x2b2a145c7850515 0x1e1465a4acb8f0a 0x28ee3c28a3a996b 0xe0203ac78500e9)) (q (w 0x2ecc42543818f0a 0x18fc2b747859726 0x2e4e13983888c7f 0xb826e4c02d0769) (w 0x2fda6e5c02b005a 0xad43354dcd86be 0x3340784dcf8d3e 0x374e0e38aba9ba3))) (q (q (w 0xed253ac2b514e9 0xf4e1e98dd58836 0x24b234ec69d0aea 0xcc26ebc5b70b5a) (w 0x7ac3c94dd98696 0x37766d9800e9bb7 0x377e2d885a51259 0x37861bc82b505d5)) (q (w 0x24c26f1cbbd0d65 0x377e6ef89670b56 0x88234dc69b0cd5 0x18c42c742218c1e) (w 0x37965b785588c63 0x20526dccdb90b0d 0x163240ac559052a 0x9e46254de787e2)))) (q (q (q (w 0x11e02387929897 0x12620afc17302bd 0xdfc3b84de9876a 0xd1c6f2437f9a06) (w 0x6542dc4de58d3e 0xa2c10945b9852a 0x37ae28083d28517 0xe2a6f6c1950f25)) (q (w 0xed41fe4def84d2 0x67c0c987929be3 0x16421981468327 0x1d41084df387aa) (w 0x37c52b4df583da 0x37de6d589fe94af 0x29526fcc08b02bd 0x2a9c01f4dfb8096))) (q (q (w 0x65451c403f87de 0x57a6fec103154f 0xdc3ec415f8146 0x38066dc89f89bff) (w 0x380e25a88cf0fc1 0x19dc702c6991675 0x380c0078e07856a 0xbf433b82b51a06)) (q (w 0x2a9e07d8aa69c07 0x1e4c19481ef05c5 0x19dc15a8d030ab2 0x380c6784329823a) (w 0x28ec2e68b0a9c07 0x23c40e3853d09aa 0x1b6447a845713f2 0x2c2e476852711d2)))))) (q (q (q (q (q (w 0x135451d85fd04b1 0x22845c7853d10de 0x1b6445289f908ae 0x227444c884d1152) (w 0x380e7018a6c9477 0x71c7038abb1419 0x1ff436c89f912d6 0x2a74700896a9c13)) (q (w 0x24dc4ab8e0912fa 0x380c455896310da 0x12d41f884bd0cee 0x380e1a58cf09c03) (w 0x38261a388c91115 0x23c2705c8cf10bd 0x21d447a89f9171e 0x233c47c835f0db2))) (q (q (w 0x214c47788ed11d2 0x149c4f54e0d91f6 0x217c708c8271c1f 0x3856707883e9c27) (w 0xb0a707ce0f106d 0x3ac4b04e17838e 0x386e46788f89c33 0x379a700ce011239)) (q (w 0x380448e81ed0cee 0x380605f89fc9bcf 0x2cec70ec67f14bd 0xbc433b82b11a06) (w 0x212457889789c3f 0x12d470f893712ae 0x2bc67008a6d097a 0x23d429384e71805)))) (q (q (q (w 0x23bc47688e91062 0x12d425e8af111f6 0x357c4aa48f59c02 0x36e633b8db895e3) (w 0x387e46789eb108d 0x1b6425a8af10a4e 0x36e46c8896a9c43 0x255c424846f09ce)) (q (w 0xfc425e8e21126e 0x19242c34db9896a 0x253470c883c9c43 0x1b6425a8db912c6) (w 0x23bc70d88ec9b73 0x23d436c8db911f6 0x26d247ac4b51c02 0x24724dac2f10562))) (q (q (w 0x13247acde711ea 0x7bc702838300da 0x2a9c17382e5020a 0x296a036c6771a06) (w 0x11f425f41ef87aa 0x23d46f3c6791b73 0x3866467800e9c03 0x1bca52ecdf314b9)) (q (w 0x2abc5804e2394b6 0x15545ca4aaf8782 0x15ac5578a8d0aa6 0x2c064dc8a0c951b) (w 0x71c5464b95912e 0x2dc1614a8d8782 0x359c5974e25838a 0x38a646488729c4f))))) (q (q (q (q (w 0x6d43dc85371c4d 0x26e45ef86bd030e 0xe3455d88c917ba 0x38945fe8e290d1a) (w 0xc7c113838a9c4b 0x212c150868d1576 0x2132712ce2510a2 0x389671289c7938e)) (q (w 0x389e4468ae511c5 0xd2c71288ab10da 0x7140af4e2586be 0xe3455d89b90716) (w 0x1bcc31a8d3082bf 0x1a643f085110d66 0x38b606087e09c57 0x1acc717c6070de5))) (q (q (w 0x285c4648e2a9c63 0x38ce70088f50cf2 0xc841c581c51bf1 0x1a341c68abb1372) (w 0x241c3ef88d70542 0x32fc2b44e359272 0x17fc0338dd71766 0x1bcc2e686350c0e)) (q (w 0x19e28886790d66 0xf4c21bc43707ad 0x51c34a8697164a 0x8ca34ac5110182) (w 0x19c2e6826b037e 0x51c02786950d66 0x8ce28880c10206 0x2a9c0368aed0285)))) (q (q (q (w 0x1b633b86670d2e 0x894576cae51c51 0x1444119806d00ce 0x38cc7008e350182) (w 0x2e9c4284b2591ea 0x2c967198b251767 0x2c94714cba71121 0x19245314b259c66)) (q (w 0x38ac359826b037e 0x144443686770d32 0x19a324c9570de6 0x238c572823300da) (w 0x16dc06085110c92 0x22ac436893712ae 0x380447a8679164a 0x1b65d3887280cf))) (q (q (w 0x21b2119ce2715da 0x271c119c2331766 0x19e033835f0696 0x222a324c5370d79) (w 0x2dec00749c79abe 0x357c3fc4a6389aa 0x1564332879495db 0x15660608b6f15da)) (q (w 0x1a4576c0010175 0x86c3a887530e4a 0x61c5ef8147009e 0xa8c152816902e6) (w 0x27241c982c30caa 0x15644e3826b037e 0x2ff43f080c114c6 0x2bbc18d812501ca))))))) (q (q (q (q (q (q (w 0x13c6b0886c809f 0x22a2027c0671c02 0x13c455821b9abe 0x38d442f404f80ce) (w 0x1d4e5d388e08ea3 0x298e5bd8c870719 0x71c4cf4b258ea6 0x238c3438abb0d56)) (q (w 0x267e592886d12fa 0x267e4cf8e291155 0x1a045bd86491655 0x38243248b7a990f) (w 0x9ac4e483930caa 0x19266b08347138e 0x13642748dff1625 0x9ac0df89c90406))) (q (q (w 0x22342db851f195e 0x2524436893712fa 0xd1c32487fb1246 0x22a4643886e8a3f) (w 0xd1c28f88ab109a 0x23d4033899f009e 0x19e18b883a809f 0x19aa28fc3171051)) (q (w 0x3884379448f891e 0x19c1ef848f0d66 0x19e34c86791bce 0x2fdc711843303dd) (w 0x10ce1358b1e83df 0x23d433b82b500cd 0x2e9c4174067809e 0x2122324c317091f)))) (q (q (q (w 0x1926324866b862e 0x20aa4cfc317104d 0x19c32449c7862e 0x2cd44814067809e) (w 0x16dc6c287229207 0x5fc41b88330f62 0xe4c16182a3054a 0x147c13581bf1392)) (q (w 0x2c605882ba8a3f 0xd24481851f133d 0x13c47a864901ca 0x19e02789c700ce) (w 0x2cd428fc8cf108d 0x16ec19284628c93 0x2eb447ac4d909d2 0x211c3408b7b1562))) (q (q (w 0x15ec5fe83171066 0x21ac57e88269207 0x240e3358903190f 0x36164548afd1055) (w 0x19c4814de79156 0x10743b5404f809e 0x14f4344868b07ba 0x149c52f8d0b173e)) (q (w 0x1dae0138b8480cf 0xebc68549038046 0x2b4e2218ad29bff 0xaf2700c52718b5) (w 0x382663480dd0126 0x380455483dd0eda 0xb3c072876d8a4e 0x1f8461d83e30af6))))) (q (q (q (q (w 0x1ff47034e218966 0x2ff430489b89c47 0x61c71188e31576 0x252449187fb02e6) (w 0x3884436838d12ae 0x118a304c04f0966 0x136427485bb1bee 0x2ff45bd8ab11a12)) (q (w 0x1f7c42f89550a4e 0x30ec3b68939120e 0x10946c982ba9bef 0x1ac434186850146) (w 0x30645ba8b8b1532 0x25f44ab8e2189ca 0x1fec491894910da 0xb3c07286091bee))) (q (q (w 0x13c25983e30af6 0x1db661d876c8c13 0x107c2a082771645 0x2c8e0bf8391160a) (w 0x24e43ef883b0a4e 0x30ec7098bfd0eda 0x388e3448a5e9bef 0x14fc20f84d70ee5)) (q (w 0x61c5fe8ad29c4f 0x1da47118e2702e6 0x22742938e0107ba 0x225444d88ab109a) (w 0xf8c25986090f7a 0x2fda027c57b009e 0xa9404f46098692 0x388e69d80b0813f)))) (q (q (q (w 0x389e0b6817b0e01 0x13e473804f14d9 0xaec0e281b50e45 0x71632d8477057a) (w 0x1af4340868b09f5 0x38ae704872b0e3e 0xe5c252872b18d1 0x27c32a8653057a)) (q (w 0x329c02743978d7a 0xac467b404f936a 0x382e705886a936b 0x20a2719c31714cd) (w 0xe2c1c6826b02fe 0x13e0278e329c6b 0x22361ad8b2b1119 0x1de40b6817b0e41))) (q (q (w 0x38de2708caf1656 0x13e473804f14d9 0x7ca12dc25b0b11 0xbac1978e3984a6) (w 0x38f628181429c77 0x20ec41b8a8d107d 0x20ac41987b11072 0xcd408f847a9c7f)) (q (w 0x370223dc34b0d32 0x87c0a185030a26 0xc9e1a58699064e 0x24ec55e85b912a1) (w 0xc9c23d4e41929e 0x16e43c9432785b6 0x1acc28986f30836 0x190c30e877688f7)))))) (q (q (q (q (q (w 0x18345de83f504f2 0x47c23d85cd0c0e 0x19e41938dd90ede 0xd2c34c8a950e32) (w 0x9e42d9832a864f 0x40c19389c287eb 0x13c33c84bf0202 0x11e0148046864f)) (q (w 0x107c2a082770ef5 0x94c197447b8722 0x27fa1bac37505c2 0x25c21187770c4e) (w 0x5a40b98187020a 0x9c22183f508f6 0x1afc32986890d16 0x149c52f8d0b1c82))) (q (q (w 0xdd40238dff1386 0x12fc1f1804f064e 0x1a641a58a950cf2 0x189c0c3825c864f) (w 0x1cbc61d86bf071a 0x285a2dccc3b1c12 0x1cbc6344327864e 0x1dbe629825d0846)) (q (w 0x11ec0b9818717fa 0x1a2c2218aa907ea 0x342c293846f0d12 0x292c4818dff14be) (w 0x2ef62dc8aa89497 0x390e0b981870edd 0x33c2722c65f1c61 0xf6c2314327864e)))) (q (q (q (w 0xe4420f847b04ca 0x181c4e14e478886 0x1a641a586b30de6 0x232403646078a22) (w 0x41434a8e309c93 0x2dbc7228dfd009a 0x144406084b306be 0x19e43038e48809b)) (q (w 0x149c2dc84a89bfb 0x216c3da885907b6 0x1346fe8865109a 0xb3c07283270966) (w 0x391a026c679009e 0x1a2434586271c86 0x149c55e8a5f0d7e 0xc9e22183af08de))) (q (q (w 0x390e2938aa9059e 0x3804721876d1145 0xe5a721c2cf1206 0x1f7c4838e499876) (w 0x149c721889d1076 0x19e416784bf07c6 0x8c01384a89c87 0x39361ed88369c97)) (q (w 0x391c0bf8e4f9082 0x1a24345844307ea 0x37fc52f8d0b0d7e 0x7142514e518a4e) (w 0x392c7284e5387b6 0x390c72ac4b30a4e 0x267c026804f01ca 0xd7c718404d809a))))) (q (q (q (q (w 0x13415a8cf0933f 0x292a026ca6d15de 0x3946fe84bf07c6 0x3902525c679059e) (w 0x1a6438c85271552 0x13c25f8cf106be 0x181c6784dfd8cf2 0x3345258dfd0cf2)) (q (w 0x2262525c04d01be 0x2aa41ed889d0966 0x37f645185270952 0x292e5778a4b142d) (w 0x2aa41d78e491075 0x149c72585270952 0x292c06680e51caa 0x37f4167804f009a))) (q (q (w 0x37f602680cd009e 0x12cc42c83db0951 0x37f44328e130a4e 0x292c02680cd009e) (w 0x1c0429484a89bfb 0x12cc49b8e2307b6 0x2c7c4ab827704ca 0x25cc4248b35013e)) (q (w 0x1fec491894910da 0x13c5258dfd1156 0x136536804d019a 0x17fe35985ff0de5) (w 0x2caa026c04d11cd 0x25f2525ccaf190a 0x386449189491c42 0x1cac7044c859206)))) (q (q (q (w 0x136425286230ee6 0x71461d8bad09d2 0x241c3408b7b0a4e 0x37f64a789551272) (w 0x714709c5b90949 0x394a710c91f0a4e 0x292c43d8e418a4e 0x38845bd84d909d2)) (q (w 0x292e61d8bfd1bfe 0x292e52588c91109 0x38866ff8e411269 0x9dc720c0790405) (w 0x188c20489ff038e 0x390e3408d09179a 0x392627484d90a4e 0x2ac45bd8bfd1876))) (q (q (w 0x37fc09280e51c42 0x23d46844e21844a 0x149c5588b7b17fa 0x37fc5258e2112e2) (w 0x4946428dfd0966 0x23d607282cf009e 0x111c4a08cd5124d 0x12cc5c688f51497)) (q (w 0x49416780e51bfa 0x23d6027804d190a 0x23d647a85271c95 0x14a470482170e5d) (w 0xf6c25184a70076 0x16840e284b3126e 0x248c4a4897312ae 0x39464288f50ff6)))))))))) (q (q (q (q (q (w 0x134092804f059e 0x322c3968e08842f 0xf6c31184a90ff7 0x12cc42c8527175a) (w 0x30ec34088cf10be 0x219442d885510d6 0xb3c072821710da 0x85e44b804d009e)) (q (w 0x23d641d8afd12a9 0xe5e2938397108d 0x13a426c8e431081 0xe5c57e8b7b1562) (w 0x149c7258bfd1876 0x39471a82251496 0x23d42598b8d1bfe 0x379c3358c870c92))) (q (q (w 0x13402782cf042e 0xe3413b813e809b 0x13453642178716 0x345c522404d91ce) (w 0x334554439790f6 0xad438c81f305ce 0xbf433883970a4e 0x7ce23e8699097e)) (q (w 0x25bc17e86711b75 0x38ea1cbc2b50d32 0xf6c7004649856a 0x23241a581f291eb) (w 0x13c5348cf1072e 0x345c67641f3809a 0x247425a894f1252 0x7cc50786a5072f)))) (q (q (q (w 0x21120f9c04d009e 0x345c51f4949966a 0x383c29389eb1082 0x20ea4a4c949097a) (w 0xe5a422c845096a 0x13c0f98949141e 0x35620f9c6a5009a 0x7cc43484bd0db2)) (q (w 0x7ce577804d009e 0x25c21cbc8cf12f5 0x233c49a4869919e 0x12f4434c86911ea) (w 0x12d43f04949872e 0x2bbc4a4891d12e7 0x7ce026804f03e6 0x229436c88cf1151))) (q (q (w 0x12f425a8d21113a 0x7cc45388ab1146 0x7ce536804d009e 0x23b468b88cf19d1) (w 0x23cc25e84b511d2 0x7cc47b88fb11de 0x27da026c04f009a 0x10cc24741f385e2)) (q (w 0xd6c1a2843380da 0x229e02689ed058a 0x22ae1c583591505 0x2aa46af832712e1) (w 0xb3c0728e011206 0x229e02788a70a4e 0x299a47bc0c30fc1 0x9ac036494993da))))) (q (q (w 0x36241ad8345163e 0xe3247bc94911ee 0x320c4ff49f78a6e 0x2dec31184e909b2) (w 0x253c4aa89391a12 0x136401d89fe941f 0x2e9c1a18a0c8077 0x188c274803a947f)) (q (w 0x20dc6848b7b07b6 0x149c42388411072 0x222c1a087528077 0xec0bf8b2b1396) (w 0x30c5c68d89147e 0x2ff461d8a0f0966 0xee2938dff1c96 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,544757697216952384430357291049),(4,1360489751789420792851608668341622488193613828),(6,1338767792904755849467804898082820),(7,2064508),(29,23021215669055056232679611319935498708426456309801),(31,653663775507530689626870317060),(32,9740205143287027277828),(33,9740205152083120300036),(35,905319193217540233),(36,8154023897059201384501),(38,628941247809623318618334101657),(39,76775312950216632835694745),(42,1582216129874555527191914881269764),(47,153826074712310752356334116195437035700228),(51,314467601165969491068182921282),(52,14942214005766452543494),(54,837764097214521388),(57,9224218816401005355167),(58,609124836751509062139663032454),(60,53332622319625),(67,72845197015620544632070284),(79,3557007379),(88,14647012061240264728582),(100,3570132465858263811203232050970677),(101,68725181423645),(103,382823562593116179),(110,10256632915856673923090),(112,7010591510957521068184),(113,65288783480748355504734344),(117,69827377668125),(124,55617081717386495095152791),(127,1148548761762881719),(136,468400752277372933),(150,584364524550254464584577687578),(154,2150158270771006118235230364327970),(159,1947304454500553425822304321011718),(165,549474892626935839),(173,7969822186296669437973),(174,255045572327589054522597621764),(175,166073913671064817181280638558191462195206),(176,544750442702754444329548685362),(177,9076626847213796245663),(178,3837377677628094857224),(179,14832083003),(186,184663529318678545),(190,508960090381066257),(196,1582186419313723367543556622385158),(198,74960485212607560323104916),(201,869290396399902854),(212,17114603632),(224,20604981281222445425494349635869868038),(226,207999014245909820790207086598),(233,58337681405925716353327257),(235,9408708773487305965718),(242,10846928735012546469922),(243,10847144907794660253730),(244,10847144912193109418018),(247,2832539047512118631316706002060620541329899693),(248,1121523314097307816),(249,1139513522344337561),(252,16624574878776449472577556),(259,534841180249096177520994607154),(266,6510207008),(267,1947304460243430733878405030412294),(268,2150098839976533167854894152990724),(269,1135006070667485236),(272,9335119983065339117739),(279,65289853292827638014066824),(281,76773652509035873941594165),(283,106115691405438),(287,14124386227962115924295612256487645190),(288,8707786544080223551645),(293,1139514621720625180),(298,563017030879158357),(299,168797668211071234014984479319514989953044),(300,9372054006909886062790),(301,1108012514745376934),(302,14794640053176776130566),(319,1582186420220897410657437207363590),(322,58337570702943275355152518),(323,1085464828586475654),(324,1130524467044843668),(325,8892159398778776912006),(333,454892702778163205),(342,549494685379813411),(347,619044377214654560521313239220),(352,32439150084116),(354,103366375415961),(364,32439284318230),(368,855785096552431766),(372,2048768509300306193827614299308036),(395,6510092317),(402,7583834153),(403,172880558173886673052980100967027156639750),(404,571984822221138743892529864848),(405,2576145825548290969431145491857414),(406,855787295844155546),(409,3837377677625946963973),(434,7121289991997915218074),(435,869299743993495686),(437,869299743725060230),(442,619026846056123071536842530966),(447,631423775762676315617599103120),(448,869292046204256390),(450,9408965512754617630815),(452,53330676416537),(459,9298275975684244119637),(465,2498849),(469,67),(474,1613958),(475,199),(476,1728646),(485,11953868503918762827780),(486,11953940561512800755716),(489,1053968221517553861),(490,116561924391109),(491,125358017413317),(494,179227241021511),(495,1638599),(496,1884359),(504,136903761911961),(506,2576165635309002629648459520876550),(507,8449581680390435315910),(511,72543814291110806080848008),(512,8892344063958235422856),(516,2271899778577775274351287710793772),(517,8187830322),(518,1679494),(521,51682751209497),(522,1794182),(523,1925254),(525,128657491853447),(527,53332622811168),(529,46734747738132),(533,21103786607843360405955800021114101766),(534,563000536660877337),(537,56221396994672980077846569),(539,125357748953229),(541,68725651447828),(543,837765198806908986),(548,1080978823225868432),(549,16712130759),(550,1144046262788374702),(556,436899746289295377),(558,12396644407632368042000),(559,12396716465226405969936),(561,277332120402588647808542720046),(562,8191345281055680061597),(563,1080987069898653896),(564,16040960191),(565,46733204037661),(573,152464114619151073252214439887661821141024),(576,3837377677628765667349),(583,837755301121499164),(614,139101174423733),(615,8154447273364238590130),(616,3837386691975651311639),(617,57430876342741401599279254),(621,53332421115933),(623,486445941138989091),(624,8389353501),(635,2150173130585465956269840052797468),(652,127006881472551),(654,1867876),(655,9297861644516982431772),(664,12913288357932669026334),(674,1825580282690812405835944039596036),(677,495453140528439334),(678,68725986992187),(684,343041183946808823914197916793455741231201),(685,12214222855),(687,103366240133141),(689,869298094457921684),(697,132506520682669),(702,572024229798371367),(718,4612194981816908029993),(730,1080989268317118505),(732,172880558173908958089307422144173466378246),(735,166075907614470545595699788911587885285394),(736,549500184615862322),(740,7),(741,8744815141316982169778),(745,2150158270771006118239079124484100),(758,56628808704041),(760,99516339626008),(763,572019281996062758),(765,314468810017930061360973086726),(767,5152358512554417032524058875920572),(769,328785314464317460),(771,42208120929886770027937937745823408169),(772,9335178527112722604205),(781,139104127590512),(783,16980123774),(786,436900847009046560),(788,13503521126143666995246),(789,13503584177088541573166),(790,13503584176538450182190),(792,9408947492308324499622),(793,905323042246541465),(795,172882219992894570350111999319061985173510),(799,1139536612960370788),(804,5071211536932491250450796930990230),(805,8892371083905927143593),(807,1085498366040080493),(821,1144000075715584065),(822,16712130686),(840,120897231099483473150951482),(842,5132071140006273317043586819399833),(845,1148553160681996466),(846,1148555909394112725),(855,4612172464368527310916),(864,14794586003383372529668),(891,14351864145614343290884),(892,14352044320389790793794),(893,14499438098204019703812),(894,9187491964736656031880),(895,8080529691580627828893),(896,14610172612439680614406),(897,14794766178158820032578),(898,14351918195407746891782),(899,3959873558),(900,6899911046515867852950),(903,3252489),(904,3318025),(905,3350793),(906,4685981961960238669894),(907,508960090515742797),(908,9224218816401341014189),(909,9777152703221035737092),(910,544994935452770340),(911,3219805),(912,15089787958356128956422),(913,1703885825068828578298268649308164),(914,3252501),(916,3350805),(918,3252503),(920,3219739),(923,3984965149814021595204),(924,100063745957947),(926,1139539910891774092),(927,3350817),(929,6174711875),(931,69827176570987),(933,3252519),(935,3350823),(936,524942797906291336064889528373),(937,1135009369202589793),(938,486445941139071012),(939,869292046472691846),(940,193140408490553001469529890820),(941,11252991316006586122306),(942,79),(943,207996898847158477818741964804),(944,1260140483612286810789112826616193675690033156),(945,3252549),(946,3318085),(947,1582191373794443236556237485244420),(949,5704433671),(950,2576118588751363757859579367956504),(951,11602040857853382468832199263815658529552574054406),(952,609123930057148854766536884358),(953,14499618272979467206722),(954,436879402505281544),(955,1884262),(956,15053020595190753755202),(957,2271892346101135253292025345753104),(958,14462814868371346866222),(960,12433402761948549922820),(962,1026915284315185189),(966,127006882062505),(967,12949965645805820968966),(968,11419197076555677939049360733958707010131013451780),(969,95668115996806),(970,990909030103941254),(971,990909028023566470),(972,563003285439946777),(975,3691421734),(978,3691421718),(979,990909029164671124),(980,55617303037778584380014728),(981,14610384315710249123869),(985,8892235968219786322073),(995,58337570675921678262050950),(999,53332488216599),(1001,549497985189953586),(1004,14647012061241271173124),(1006,58337681405925716353351833),(1008,1736788),(1015,594245072691046850945888796688),(1021,170161456337580553629936211411809964589079),(1029,4612235519711112863829),(1031,1697253593662491852804),(1034,619042866131027395395489865862),(1036,20771479616322655426023469252228661254),(1050,16040943845),(1058,8006589573652508475420),(1067,1130524467246309524),(1070,508942494772469785),(1076,9298194951023595626581),(1084,1409068),(1094,628950011488748285612414804000),(1099,1474612),(1107,2832499569273354361284878485660457236162945065),(1109,76169300320219352755871785),(1113,32439284391977),(1116,3579091739247664242757),(1124,4362444841),(1127,69827377766485),(1130,30239925542947),(1139,1572928),(1146,572013784035139657),(1147,5131902770487789679698277560754217),(1151,1638472),(1152,15369666760),(1153,696327),(1154,4169450606598088564781),(1156,119310501748820),(1158,973055027054580654505458253890),(1160,7971266780119782930207345771823140),(1162,30238717452308),(1164,436879402371063828),(1166,2031736),(1168,10469515289),(1170,3984965150914136875049),(1181,954858789118541908),(1186,436884901003075609),(1188,1139511323186634780),(1189,1107994371125469286),(1209,136903761535060),(1215,135802304004277),(1216,7583834157),(1217,1080990369707925609),(1218,508960089374457885),(1219,6308683798),(1220,6510010399),(1221,4169432591651031146543),(1222,846776247694729369),(1223,6644228134),(1224,1121531561642467497),(1225,8523224525002375504008),(1226,1121502422235496621),(1227,2271823009066154195719340926566406),(1228,2271823009066154195719341128007686),(1229,15089733908562725355524),(1230,8389492795),(1231,5152358512554417010003859836608669),(1232,815249400431583380),(1233,2150158270771006118228631549427716),(1234,103366241173525),(1235,3691421716),(1236,92919873732657),(1237,14647012050793696116740),(1238,12961311711839042777250506621497425924),(1239,824258249557745812),(1240,828759099802067089),(1241,959367887847833753),(1242,6899911046516270407833),(1243,6510092313),(1244,3959857172),(1245,135255433724015),(1246,55528894382121),(1247,16175112365),(1248,4612235493320014839853),(1249,11543257129),(1250,55528894382125),(1251,810733701343748148),(1252,29140413947945),(1253,563003286043754525),(1254,846776247090618516),(1255,2251510887994791519974630409420804),(1256,959370086871089309),(1257,2292174757820739162940200003551238),(1258,68727664713757),(1259,3959873561),(1260,135255433863337),(1261,9335178530960543547549),(1262,101167352160404),(1263,69825498677280),(1264,1139545959749345458),(1265,103366442541237),(1266,1121531561441165465),(1267,131945757745184),(1268,436900847075991581),(1269,436900846606229533),(1270,1139511323186667673),(1271,116010826244244),(1272,8117540287062052610196),(1273,136903694680247),(1274,1139513522411446450),(1275,53332690051137),(1276,9372067517708566831302),(1277,8302007727800892956829),(1278,136901480063124),(1279,2150158270771006118235229424582662),(1280,10201030711),(1281,833265447134036008),(1282,2271904730338006148787891343589382),(1283,959370087072440473),(1284,129757741752521),(1285,5963285945831363328468749115473928),(1286,1523770),(1288,8892344072204908544136),(1289,106115422945461),(1290,8449581680389965529224),(1291,1376296),(1292,16980418733),(1293,7121222428107295891592),(1294,15369674953),(1295,7121258459103539544200),(1296,1966192),(1297,5704810516),(1298,68010047216041584393093256),(1299,990912329042010260),(1300,46732801359897),(1301,3959873574),(1302,900812293511520361),(1303,46732935602201),(1304,6789226074075802443912),(1305,101166412267655),(1306,869295345141883030),(1307,136905171460262),(1308,74355727132375418508853392),(1309,190088112294146340438117804021512505120415957880913972),(1310,118760745795718),(1311,851279845912469601),(1312,544992186539212836),(1313,30240126828564),(1315,1245208),(1316,56826413432934086005203094),(1318,8389361723),(1319,1876102),(1320,69827377799213),(1321,1139511872942653613),(1322,1040432130579177608),(1323,9408668240540568117401),(1324,103366442524693),(1325,139104396026052),(1326,5132016670342313305401236894490772),(1327,8523825249),(1328,16980582464),(1329,69827377766465),(1330,586837986629301299864293244969),(1331,1277980),(1333,50583239294995),(1334,1835104),(1335,88521223381088),(1336,959367887847833757),(1337,138004683088038),(1338,9408947465916891193494),(1339,382836206641291283),(1340,68010047053911997807755400),(1341,1490998),(1342,1139509673381888052),(1343,12961311734124079252163651856108781572),(1344,1148522920890466438),(1346,959372835784401053),(1347,436871705521192977),(1348,1582191373794258791636246970105860),(1349,9224227823600461521050),(1350,17282012708759935339513769215345893382),(1351,7822266263500544508056),(1352,4685981960860659884105),(1353,8892235973168326844569),(1354,75564800543959785789448349),(1355,463926291855884326),(1356,8389361715),(1357,68009493651589786521206920),(1358,37782658542155949037494313),(1359,8523595827),(1360,69822948196394),(1361,46733808017428),(1362,46733808017433),(1363,609132090343347264607361409177),(1364,6308929558),(1365,499958389490360388),(1366,4362215433),(1367,3837377681477190885412),(1368,8523849836),(1369,4169450606599229276177),(1370,4169450606599229415441),(1371,3837386693623241170985),(1372,262472608284849956899566780422),(1373,3959857188),(1374,69826572509281),(1375,218259903807559),(1376,905324691983769753),(1377,905329639786094745),(1378,1085478024068276377),(1379,130857387352233),(1380,1318977),(1381,69822587350213885338714246),(1382,16980467941),(1383,1139531116543770772),(1384,68727664943205),(1385,30830265051100522454581254),(1386,9224241334949502181530),(1387,46732801245209),(1388,3800358072196287201288),(1389,4169428086949006385193),(1390,563009334029361188),(1391,3691397127),(1392,68727060521005),(1393,56628540227625),(1394,32439150157865),(1395,69827176570983),(1396,554002134774620196),(1397,4612172464368527310884),(1398,83418980732527781374738439),(1399,2080894),(1400,1135023662853529684),(1401,8670825501939333521581),(1402,7121298999747529670705),(1403,16980598910),(1404,382851052867067929),(1405,8117414157133615824917),(1406,69827377766429),(1407,468400752277348360),(1408,12482682900),(1409,55531042054164),(1410,62126769381408),(1411,3837377677627759034388),(1412,3837377657284981891077),(1413,190088477703006790961643289656233482383000792306458665),(1414,1121531560635859097),(1415,486445391383535689),(1416,4362313753),(1417,14610298737421724516418),(1418,508960090381426720),(1419,4169432588350818648072),(1420,846779546430840985),(1421,869298094323679401),(1422,6174711828),(1423,53330676416541),(1424,74357461157846844609806505),(1425,16118796188535257407534815564030779398),(1426,1135009369202368577),(1427,7859159753297432559773),(1428,7859159753297432559769),(1429,35737148137504),(1430,9999654962),(1431,14462598659850004201478),(1432,56631627423782),(1433,3691397145),(1434,53332018634781),(1435,414377898519330836),(1436,454893802491289620),(1437,137455463710854),(1438,3691421732),(1439,67626139820052),(1440,563003285440184340),(1441,9187383881097264046233),(1442,382835107532316680),(1443,8456634464),(1444,7969952814327645249689),(1445,116011094679700),(1446,7969952814327913685140),(1447,8301994210404001357972),(1448,9335025395928627650708),(1449,30240126844950),(1450,1139548159443697773),(1451,4169419053361002782728),(1452,102816485318804),(1453,101166411554855),(1454,869298094323605652),(1455,68727664812061),(1456,68725986779165),(1457,121506505031821),(1458,136904701575352),(1459,1121499673456353428),(1460,980472087565787576298069237766),(1461,140203907670214),(1462,69822882502625414641688729),(1463,66497856833785376866992273),(1464,8523849822),(1465,6510305350),(1466,68725651185684),(1467,819723859242360886),(1468,8264992624863697272860),(1469,8523849820),(1470,4169450606599229481008),(1471,62870636635070971071570060),(1472,123314344747336099095494722),(1473,68727060791341),(1474,5704826902),(1475,905324691513983129),(1476,67626139820100),(1477,68725651447876),(1479,4169419070954866581545),(1480,76472675527300427052908684),(1481,508960088569258009),(1482,12483723284),(1483,1677885447),(1484,8523726907),(1485,14832099453),(1486,69826572509243),(1487,6174711876),(1488,55529028624425),(1489,8301940138067320078360),(1490,136903694672053),(1491,8523620411),(1492,1144037463137443898),(1493,1139536611080765480),(1494,69827176546401),(1495,56628540252201),(1496,56825859922511189674983568),(1497,837761898191265832),(1498,96768365756455),(1499,572024230469492833),(1500,846773498579877997),(1501,16980418604),(1502,172880558173908960205407271355838573510662),(1503,7969714099905612644361),(1504,1139539913710731452),(1505,106115490046133),(1506,584339738766673457918419124240),(1507,4685981960310971211824),(1508,53332421550100),(1509,508965588745101348),(1510,572024230469492830),(1511,1121531562246611128),(1512,119687825596956837415600194),(1513,5704802324),(1514,425883413369146834369548369936),(1515,17614096571487847502423012084151386128),(1516,8855288435223476666396),(1517,69826572148783),(1518,69825498406943),(1519,8523825231),(1520,69827175915551),(1521,8389353557),(1522,563017031214661709),(1523,69822948040727),(1524,572010485097603098),(1525,563017031214604365),(1526,12961311729172319095035640455412973574),(1527,427877700808679444),(1528,193138595802885435365712404486),(1529,2150158272886626212480041504374800),(1530,16174817376),(1531,9335178527112722612397),(1532,139101173956720),(1533,386269332112014665571836854288),(1534,4362461225),(1535,4362330137),(1536,98961750958101),(1537,508960090515800137),(1538,468430990793293846),(1539,32439284260889),(1540,4685954937063872413766),(1541,486447590608248900),(1542,277332120402588647808542720049),(1543,68725181472797),(1544,499956736397221924),(1545,481942341511651369),(1546,46733807747091),(1547,17114734688),(1548,68727664812117),(1549,3984951634066867298345),(1550,4612154448320548675625),(1551,554002134774620228),(1552,4612194980717128228937),(1553,959369537115234457),(1554,56629748228137),(1555,14499438109751106387972),(1556,32039596730626463573786628),(1557,9076622342513851834518),(1558,8523726899),(1559,29140413816857),(1560,184665178854596613),(1561,1112512817314111641),(1562,7969930299079226622021),(1563,102816686710957),(1564,128654404575399),(1565,6510092319),(1566,1135009372893569078),(1567,15839568006),(1568,7859258841836089974932),(1569,990910679572963476),(1570,7969952807730373927046),(1571,1260133678297417632908114007417335278865612804),(1572,53332018438164),(1573,4169459609948582846505),(1574,6308683801),(1575,9335038908376978964628),(1576,6936804533563976556697),(1577,2576170576490284032236265043787782),(1578,982954919263072627079889969158),(1579,62126769430560),(1580,69825297047590),(1581,6308929606),(1582,34156213156237184223019041),(1583,508960090515644448),(1584,106115154485421),(1585,534854480019477860843445330018),(1586,499958389087551538),(1587,1121531560635834521),(1588,10256632915856673923093),(1589,1121520014622908569),(1590,2576145827663652890332513010057222),(1591,1121531561441288376),(1592,8389533803),(1593,20771479569277307081933198623699615750),(1594,4169419053361002782758),(1595,3984965149812410720297),(1596,486445941139087396),(1597,12961311729172318836749695477174288388),(1598,14647012061240264695814),(1599,1582191373794627758048966672064521),(1600,6789090952341407989793),(1601,53330676359185),(1603,9297915703657442844712),(1604,35737819324457),(1605,119688268377364150849486914),(1606,563003283292266521),(1607,8389402715),(1608,869295894763479206),(1609,118779396995073917778444292),(1610,8302007727799416561821),(1611,382819713698390024),(1612,118780098020886115820675078),(1613,973046562987099060803037364230),(1614,136904701427878),(1615,463917495762739225),(1616,4698038294),(1617,15973802119),(1618,463910897484898329),(1619,15503646889),(1620,119989614136321548591611908),(1621,3691421721),(1622,8412553061708635938874),(1623,8389484589),(1624,8254840857),(1625,508966138500227081),(1626,869290396399935622),(1627,1085473625216458918),(1628,982954919004746136508650536964),(1629,468429891147571236),(1630,983043171880908645190596796422),(1631,55531981414441),(1632,68725651185700),(1633,68726724927524),(1634,68726255165485),(1635,18777556473198315224145453590945931270),(1636,4464598510128509558804),(1637,486445941139087405),(1638,8389484645),(1639,454892702174224403),(1640,959366238379024541),(1641,563009333223923732),(1642,4685968447862754517065),(1643,68725181227028),(1644,6346364570626215518232),(1645,103915996815404),(1646,828761848849604756),(1647,16711688304),(1648,16711024704),(1649,508963389520060452),(1650,101166882300039),(1651,990910679573217414),(1653,8486367059600433004593),(1655,1139515171880214682),(1656,12483289185),(1657,1139514621721305185),(1658,17114800224),(1659,6899911045416557453465),(1660,16711688318),(1661,69827377897575),(1662,69827176489007),(1663,69827377897517),(1664,74355948497810652570804376),(1665,1107986675685277831),(1666,495453140528414793),(1667,508963389520125997),(1668,69827377872990),(1669,8523620422),(1670,15368970365),(1671,119688268377361402070417474),(1672,1605732),(1673,12148170810),(1674,15369568341),(1675,572019281996030025),(1676,136904701305001),(1677,9076640358562769789097),(1678,572025879736918108),(1679,9076667381809868628134),(1680,60452932380617276169920564),(1681,3837377684774920298501),(1682,8389492819),(1683,6936791021106028027926),(1684,1121532109049372820),(1685,1703885825068828578298268649332742),(1686,75566534542408513138040986),(1687,99516339626068),(1688,139104126631980),(1689,32439150026777),(1690,12148170806),(1691,572013783833567273),(1692,102816485318677),(1693,119988322805682997972582406),(1694,68726725288013),(1695,68726255525965),(1696,117110539198621),(1697,6936818041613878403212),(1698,103366643851412),(1699,103366240927802),(1700,436871705521209361),(1701,8117526766917590098068),(1702,66499000599488434414002316),(1703,50583239335955),(1704,3837377677625947004933),(1705,3984965149811403989012),(1706,9335083946572678275229),(1707,846779546632364180),(1709,4612194982366663966756),(1710,8855473082259450314804),(1711,8523849825),(1712,1134999473597718568),(1713,8855247895676850700337),(1714,8855256872092330008617),(1715,973048679308345234545711300612),(1716,9150611980242299723828),(1717,68726725288021),(1718,136904298930375),(1719,30239120105491),(1720,8117414157133011845148),(1721,846777347407757481),(1722,17614096554156082120668578286408024070),(1723,144294678971646624732516993322805295824902),(1724,3837143469554602901512),(1725,56628540153878),(1726,563005484933226569),(1727,563005485268770889),(1728,1012664271464551554390421651462),(1729,1450049),(1730,9297969746852971290676),(1731,9334894775594569318548),(1732,846777347407552660),(1733,117108257234972),(1734,100617461899412),(1735,68727664795739),(1736,454914145604223049),(1737,17614096554156082120614530692296097798),(1738,1139540462862295213),(1739,136903694672041),(1740,69825498619926),(1741,58337681405931214381228185),(1742,12961311734125288177965246588746072068),(1743,68727060668445),(1744,3984965149814424248397),(1745,68727060791373),(1746,56631157735497),(1747,4169459613798484222000),(1748,62126769307665),(1749,62128917061649),(1750,1071983718196240550),(1751,1121523315103834265),(1752,9076640358562769715350),(1753,139103053717532),(1754,139104127590444),(1755,4169450604950028886052),(1756,1117015867454455893),(1758,93546062451159088094922321490890741462446933677228036),(1759,16980582526),(1760,9224480051020600803506),(1761,5071211538142560840257239738966194),(1762,136901412847718),(1763,16845856894),(1764,1613991),(1765,104465954168967),(1766,9335178527112722489501),(1767,1148553159004086455),(1768,83015275585544),(1769,55529297059881),(1770,128657491853509),(1771,1026930674324283433),(1772,76473782318448895560229018),(1773,6752269531134546804870),(1774,121510330073116),(1775,1080989268317249641),(1776,9408947465916823945366),(1777,9335178522162772680816),(1778,5172559199072495879951453772742790),(1780,972894631594459270),(1781,8634107672321068671133),(1782,6420192104062886551686),(1783,7583834159),(1784,972888033719287942),(1785,524947030216845904905967476884),(1786,4990044749133920792454660816437382),(1787,288587364101237666021099112594255439634456),(1788,91300099497732746570352261232207139469689956929159172),(1789,1040442027123482777),(1790,23021215662240102594359940407155857980448785498118),(1791,8523620419),(1792,69825498619974),(1793,1139514620110692449),(1794,1139545958205767814),(1795,1139537711868600454),(1796,10256632928501460303895),(1797,9298113868638116913192),(1798,2832533599836844556672339799765153250807095360),(1800,50780640379975907412549672),(1801,172880558173908959298712906644866692481030),(1802,68914527674196995106054209),(1803,55528894308372),(1804,138546988720213),(1805,9298023774103567769664),(1806,16845365345),(1807,76168082591883120685523009),(1809,119988322805682997435711494),(1810,5152358494115789251450520298233921),(1811,119686534126683053747314694),(1812,837768495261032500),(1813,172879062711259302238689273366763723227159),(1814,86321931657300),(1815,76776124715053264376692909),(1816,5152358512554417010003859836731565),(1817,10469777473),(1818,774704904324784169),(1819,20770769650275230990100416275394306054),(1820,126455314186407),(1822,76472638611294281497002132),(1823,4624914336662170369113247680110620),(1824,31435650401695414199025681),(1826,5152358511949917206708397830275245),(1827,152464945569197554107104287833047729250336),(1828,6378301692496284885912444892122189618372100091617301621882886),(1829,770055),(1830,900805694293860380),(1831,1035937875927556124),(1832,4665449432008391332571973073313798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x362451f8b5f1089 0x25ec4a986810186 0x13c45388f70076 0x7cc678403b809a) (w 0xac467b8cf0908b 0x211443448a785e2 0x2d7c41d4845897a 0x33cc4aa8681114e)) (q (w 0xec25a8845058a 0x384201dc04d009e 0x382c01d804d13da 0x321a162c03b08fa) (w 0x2e9c42883450686 0xb1442f80c31b12 0x369201dc03b009a 0xec53642c588de))) (q (q (w 0x1dcc34486bc8077 0x49c20e872b17d2 0x121c24287cf18d2 0x11bc554853f0a7a) (w 0x27b441884e70a4e 0x239447582cf01ca 0xec477804d1c36 0x49c4d988ec824f)) (q (w 0xec02682f10562 0x25c44682c68077 0x21240bf84e7090e 0x49e17882b113da) (w 0x238c418c3430599 0x25f417886ad0d0e 0x13945a080970cd6 0x134237812712fa)))) (q (q (q (w 0xec43688fb12c6 0x49c4d98956824f 0xec02682f10562 0x13604b8b408077) (w 0x2834093c68d0d79 0x211609388dc8cd7 0x21a64518b351081 0x1ade32886b70b05)) (q (w 0x41404b8e051729 0x384a436cd03154e 0x149c41587b11072 0x299a446c53f09ce) (w 0x21b4453c52713d6 0x842436c04b05f2 0xb74108c38304a2 0x376c1704251856a))) (q (q (w 0x63c12882dd9b96 0xec02582f9032a 0x41404b8b9484a3 0xec02582f904a2) (w 0xec43688a7056a 0x149c5de42519b72 0x1e4c00f87db112e 0x844436c2cf0e12)) (q (w 0x6540c782dd05be 0x36e402582f901ca 0x3912108c2510076 0xcbc6ec8c390266) (w 0x198c01682df082e 0x944107834b0cbe 0x36e40258211020a 0x25c5ca803b05f2))))) (q (q (q (q (w 0x12c17c8211020a 0x2592099c03b1b72 0x17fc54f8885138a 0x211426a834b1c8a) (w 0x244c4a0852700ce 0xf8c02781331146 0x4ce128865f1b72 0x2232108c0971901)) (q (w 0x1dba128c46f0a4e 0x129435e86bf0c4e 0x5fc41987b11072 0x149c1288173030e) (w 0x394099886908de 0x3662099c04f059e 0x4ce70c8133019a 0x94602281950209))) (q (q (w 0x1bcc3c9864d19c9 0x1a641a58a490d66 0x1e5216fc5110e12 0xf6c1f746278772) (w 0x1dbe1ed8d0a8c9b 0x13544f4486991fe 0x238e3b78898911b 0xbe4060825105bd)) (q (w 0xb7c18b884085bf 0x13c434894f108a 0xe2a16fc1330076 0x1a34190838d1bf2) (w 0xaf415d80170542 0x242429382de9083 0x194c25241338266 0xa8442042df8d7a)))) (q (q (q (w 0xb7e29382de9083 0xb7a422c6530d79 0x4ce09982df819a 0xcdc1a384171871) (w 0xb9408e8a490cbe 0x9446e582e105ba 0x1bba19bc2b505f2 0x128a099c8e70266)) (q (w 0x26cc25f4845908a 0x4cc158803b05f2 0x299c4f587e091cb 0x1d4a475c2f9136a) (w 0x235a476c9ed16e2 0x23b42478ba713d6 0xec29384b311d6 0x4ce473813311ca))) (q (q (w 0x123e37d874903c9 0xe2c03f8263027d 0x4cc53648e5871a 0xddc68187928267) (w 0x94415a8709066e 0xec3388cf105f2 0x229c3f043378266 0xcde09984b5066e)) (q (w 0x239a453cd211149 0xa2c5104337866e 0x12f417c88ff1a2e 0xec07e80df0056) (w 0x13c3bb83370266 0x1b64272800e8077 0x23fc68b8a21163a 0x12d425e80970fc2)))))) (q (q (q (q (q (w 0x4cc027803b0eee 0x189201dcaef14da 0x392c193404f8a4a 0x4ce70085271552) (w 0xa2e2a080830721 0x392c16780e50b71 0x380422185271552 0xcdc193884c866f)) (q (w 0x380472582cf01ca 0xcde17885271552 0x19220afc2a102bd 0x1c022dcc6990692) (w 0xcdc473462584ee 0x3941678132866f 0x23ae30387e08c93 0x1aaa476c169177d))) (q (q (w 0x23de3408b7b1c92 0x168444587b910fa 0x23ee6ff8c3b17fa 0x6fc59588ed0405) (w 0x168447d88ed84d6 0x258e3ef8dfc9213 0x15660078b9b0ab1 0x24244b189b5868e)) (q (w 0x15ec01d82cf01ca 0xcdc4758909824a 0x27a65648106938b 0x1a2c7238169020d) (w 0x342c35f80470d12 0xddc7288a5f157a 0x20ea1bbc5270af6 0x16e4722888d1b66)))) (q (q (q (w 0x37fc2938e4b06ee 0x1c6419b857b0076 0x271471a83490d32 0xe340bf88468b73) (w 0x23dc423488d96e2 0xc5c41987b11072 0x27142dc8bfd1876 0x16e62d0803b11da)) (q (w 0xa8c15280211a55 0x6fc4e482030586 0x26d447d426b84d6 0x3946ff896304d6) (w 0x4942d0857b059e 0xad470248eb91d6 0x23de0e284a491db 0xc5c41987b10a4e))) (q (q (w 0x3942dc80cd11d6 0x38b471945b9866e 0x16e619b85b911d7 0x188c4ff81870515) (w 0x136467e8d091876 0x1a042938b7b09d2 0x225c2dc8a168517 0x215c4cf45b985e2)) (q (w 0x9aa036c51100da 0x4940368ae5119a 0x16843a88e3301ca 0x16e419b803b1766) (w 0xbc471485b9164a 0x25c580426b8b72 0x227406089c691f7 0xbc42dc826b11f6))))) (q (q (q (q (w 0x10943af426b866e 0x239c135891c866f 0xd7c42b86b284d7 0x39409945b98a22) (w 0x42c1ba804690af 0x2aa41ed80cd10b2 0xd2c54a85271c02 0xad434c8649104e)) (q (w 0xdd40428792808f 0x21615a810b0212 0x1f8401d826b008d 0x4cc5d94047862e) (w 0x11c3a882cf01ca 0xa40c78084808f 0x20ac08581090696 0x149c55489eb019a))) (q (q (w 0xad46c3889d0d32 0xd6c2198bb2831f 0x38a415889ed058e 0x9ac01d8047031e) (w 0x233c099886a808f 0x4cc4b1885e8267 0x387a099c57b062e 0x86c15a852719ee)) (q (w 0x241c1458954831f 0x4cc0c789390fbe 0x1d4a099c2cf01ca 0x9ac02381331abe) (w 0xb3c42b8a16808f 0xc5c716883a8267 0x134a023c0470266 0xd2438c80cd06ee)))) (q (q (q (w 0x3940e28e35094a 0x149c7258dff0d32 0x1dbc5914133862e 0x30ec099889b1056) (w 0x181c2938e4b17fa 0x361c01d804708fa 0x4ce50b826b056a 0x39448480cd11ed)) (q (w 0x392c6ff812508fa 0x226c145418f8a4e 0x149c725818f1152 0x20e4145418f9bfe) (w 0x392c18b821b908e 0x63e0c78dff0a4e 0x5fc4e58b2b1115 0x37fc2938e4b0436))) (q (q (w 0x63c1638cf70682 0x216c145418f856a 0x63c43587b510aa 0x247413580470266) (w 0x15442cb8c1c8267 0x11c23e88ea831f 0x3902023ccf10266 0x11c473413384da)) (q (w 0x2ff4713838c808f 0x9ae04f8e228437 0x11c536421b8436 0x7be0f786f2808f) (w 0x9b641b85b71c7e 0x297c35f86891819 0x107c0278391160a 0x381c014810702d2))))))) (q (q (q (q (q (q (w 0x1f82027c7e10a4e 0xec02780cd1552 0x181c3bb8dff0a4e 0x1fec252404f808e) (w 0x30ec145c1c50b76 0xdde3408ab11a12 0x233c558828b1a11 0x392c445887d0d02)) (q (w 0x30ec4648dff0a4e 0x2552145c2cf01ca 0x10ce2938e1916e2 0x225c14583470ab2) (w 0xfd46f1404f809e 0x20e41a486991b66 0xf8c3b6428b9052 0xd24145883b04da))) (q (q (w 0x149c72582cf0d32 0x9b6414882b1bfe 0x9b428f8377108d 0x13c41588391192) (w 0x3942938e4b1bfe 0x86a027c047059e 0x9b649c87df120e 0x222a027c317009d)) (q (w 0x26bc027428b8682 0x1d4444e404f856a 0x1ec441c884086ef 0x134e415882f1066) (w 0x382228fcb711151 0x2ea412e8aa90e5e 0x57a2acc90311a6 0x320c2ac868d17be)))) (q (q (q (w 0x37fc1678c3b17fa 0x1b20afc3771206 0x3940af806d9192 0x2c940278e290076) (w 0x363418b804f09a6 0x11bc45c8b9e809f 0x13e0278a1686ef 0x225c04b8e170a39)) (q (w 0x11bc24384d50bfe 0x1f841a58699012e 0x31b413c8da689a7 0x37dc61d8c830b66) (w 0x385c70a8a5b1086 0x27ac21183bb1056 0x37fc5e4846f1446 0x20ea211c5271c96))) (q (q (w 0x134c211889d04da 0x25c02382cf01ca 0x85410d4047809e 0x392c6ff8d8b02fe) (w 0x13c02388970a4e 0x30410d8a66808f 0x57c46987c5119a 0x25c0728e291372)) (q (w 0x10ca023c047009e 0x13c02383171b16 0x11c05f8e32808f 0x239c48e8a17009e) (w 0x30471785b8808f 0x11e0238a6c809f 0x19c417e803b0cf9 0x345c41b4047808e))))) (q (q (q (q (w 0xf6c422415f9086 0x372c6d88382842b 0xac016806f00e2 0x108e0258a3c84db) (w 0x33c2269c8e31145 0x11c17c826d11da 0x4341ba8dec8ab3 0x16e632f8663152a)) (q (w 0x2aa425483db1251 0xdd4436893a8c0f 0x198c072834b152a 0xec08681950cbe) (w 0x236a1bac04705f2 0x4e41ba81370bfe 0x181c066810b021a 0xbe401d8527174e))) (q (q (w 0x181a09bc65f008e 0x1e4c38480cd0a4e 0x198c17c834b152a 0x4e602280290cbe) (w 0x2e9c46b88f511a1 0x4de02381370272 0x237426a834b0bfd 0x24bc420852706ee)) (q (w 0x1fac4a0894f12ca 0x15646ff865f026e 0x19260608b50826f 0x1984324813709a5) (w 0x28f209bc03b0ab2 0x11c02583750056 0x234c5de47098076 0xb3c072870911ae)))) (q (q (q (w 0x1cbe5d385271c96 0x1d4601d86610c92 0x1ddc3a887bf1be1 0x11c01d81370096) (w 0xdd209bc55907c2 0x3341ed88d10272 0x149c3038ba7108a 0xa40854139808e)) (q (w 0x292404b808506eb 0x237451180cd0696 0x24bc42083c11b32 0x4e43f58941129e) (w 0x134c32f803b1bfe 0x1cbc042c04705f2 0xd2c3f685b88273 0x21046cc88dd019a))) (q (q (w 0x4e43f58941129e 0x12c17c803b1bfe 0x38a209cc047010a 0x21409c88a30e12) (w 0x198401d8649026e 0x393c42240858ab2 0x4e60258a14826f 0x11c65380851c65)) (q (w 0x96e12d8792810b 0x37a2042c08511cd 0x4241288a390cd2 0x10cc16f80c105f2) (w 0x11c17c803b04da 0x2142194251810a 0x42c01583b484db 0x1984060849905f2)))))) (q (q (q (q (q (w 0xb7c01483b485bf 0x198413680c10932 0x946023803b04a2 0x944136c5271119) (w 0x108c4744085810a 0x2144734215842a 0x11c17c89f314da 0x19c44f240858076)) (q (w 0x288c066815a84a3 0x4da0adc3c11552 0x2e9c4f588d119ee 0x1dbc29382b11252) (w 0x56c497413785f2 0x240409b8965129e 0x21453682f90a4e 0x2f3209bc03b008e))) (q (q (w 0x18ca0adc5830ca2 0x4dc1f083fd1b92 0x295401d8047010a 0xac402382f91366) (w 0x12c4804137810a 0x12c434877685bf 0x164c1ed81648847 0x256c4a6892b12b2)) (q (w 0xc416f842312be 0x59602381370096 0x7b43b8816304b5 0x1144d981650cee) (w 0x11c17c81370052 0x85209bc0850562 0x23cc47787cb0a4e 0x329c01d8047026e)))) (q (q (q (w 0xec0428ba5008e 0x2ff45f6403b95de 0x2161398390808f 0x1c8a09bc2fd04a1) (w 0x29020b1c017034a 0xc9c45d41658782 0x2a7c3298ae3094a 0x149c7258a5f1a16)) (q (w 0x38042bf86be842b 0x94635e865505a2 0x96e01d80e50429 0x149c427825110bd) (w 0x96e01d825b05bf 0x232c193c3431a89 0x22bc42981e11456 0xec189810104b6))) (q (q (w 0xb440ef846284b7 0x1a2434584e30d7e 0x1af403383f50caa 0x2194479894f1182) (w 0x25bc3f589131282 0x149c25f83e304b6 0xf242b5425b8076 0x156c2238a048847)) (q (w 0x1af454f86bf0d12 0x1da427187728867 0xf74344868b00ce 0x37fc7008a5f0886) (w 0xf8c2bd87e100cf 0xb4c06c8a8889a7 0x134c12d455985a2 0x16bc546425b897e))))) (q (q (q (q (w 0x96e33d825a89a7 0x34dc6bd898f09a1 0x4fa268c1e10b42 0x47c71e45838102) (w 0x2e7c213856c8b73 0x96c5364607878e 0x18ce10a806684b7 0xf8c3198215129d)) (q (w 0x85601d80e5097e 0x22fc712869903dd 0x2a3446388ad10e2 0x233c42088c90b6e) (w 0x1f0445888b7116a 0x322444b41ef911e 0x247401d81ef0c93 0x15ec03341ef8fc2))) (q (q (w 0x61c219470987c6 0x1e7c4c4847b03be 0x1af41fa86890d16 0x241c49c89530a4e) (w 0x1c2445d889d0fbe 0x8542bd81ef07c6 0xb320f7c8e70076 0x22ac166421586ba)) (q (w 0x11ee05f8215119e 0x11ec4648cdd10fd 0x7be12d81ef017e 0x361a23dc0bf1061) (w 0x7bc47347098566 0x1b644fc41ef942e 0x25b426a8c028e5f 0x309444286d917ee)))) (q (q (q (w 0x24ba3a8c8c90a4e 0x1cbe3978751175e 0xfb2269c4d30a39 0xebc1d6891708ae) (w 0x1d4622386be87db 0x16d43a883ed09a5 0xa7c56f85270db2 0x16d413c832a87db)) (q (w 0x249c36c89310657 0x1cbc56f83ed11fa 0x19bc51d43ed853e 0x134e44c8c251146) (w 0x149c2698e1d07d9 0x25421f6ce030d4a 0x253c36c89f90656 0x241c49c8929184a))) (q (q (w 0x852195c3ed0fbe 0x12f419583ed817e 0x3a195ca7b07e2 0x2c2a195c32b1abe) (w 0x2ebc47944d39c1a 0xfb444944d389a6 0xcac45783f109a6 0x7bc25e803b04b6)) (q (w 0xfb46af88f887db 0x7bc12d803b0656 0xee20f7ca6d142e 0xf5c567849b0836) (w 0x17fc21e86f30bea 0xd7434a86b3028e 0x12cc25a81030626 0x126a12dc5110182)))))))) (q (q (q (q (q (q (q (w 0x2f04332869707a6 0x375c574432b8bfe 0x222444185cd0d7a 0x232471886b30f0a) (w 0x1aca1f6c5271c3a 0x19fc3288e3114ca 0xfb46b488a10d7a 0x38a2195c5270656)) (q (w 0xcac1a5835f0466 0x12d425980c10a22 0x96c10a8a1703de 0x8ce0f780c10076) (w 0x13a42528c3b1c55 0x149c0e2832b96f6 0x1f04458888f118e 0x61c72341c581ca))) (q (q (w 0xfd41f6c1df0866 0x149c644851e87e3 0x22b20e2c47d038a 0xb42269cba71a82) (w 0x251c344868b07e2 0x297c6858a9f0d7e 0x134472589891abe 0x25ea1f8c5271bfe)) (q (w 0x134c1f8851f9abe 0x358425a8125038a 0x239c0f7803b0466 0x854644889e838b) (w 0x22f40f780c104b6 0x71447788610076 0x236445982168467 0x14bc440889f1846)))) (q (q (q (w 0x25845b888c91912 0x22f443088ef0466 0x7bc0e2893d0fc6 0x71601d80e5024a) (w 0xb5a0f7c03b14f5 0x38ca119c023004a 0x5cc6c041c5838a 0x134e05a89a684b7)) (q (w 0x27d22dac3090e11 0x5ec1c845f58566 0xfb416845ff84ee 0x2a7c35f86890d16) (w 0xfd44c48d0b14be 0x1a560f08b3087db 0x71653681c511cd 0x192650b864903dd))) (q (q (w 0x10236cc4e308c5 0x72421141118222 0x1bce13883908847 0x18cc1fa86d906ed) (w 0x111c35e868b0d12 0x2a7c16881df0d7e 0x149c1198dff1a6e 0x247401d80e506ef)) (q (w 0x351446b43f583de 0x2fc1ae83f5174e 0xddc1cb43f58c92 0xec07283f515e2) (w 0xf7c28c437783de 0x19541f186bf05a2 0xb7c35e886500ce 0xec1bb885f0a4e))))) (q (q (q (q (w 0xb7e18b8a6703de 0x9241bbcc2d05a1 0xb7c4734397848e 0x19741e382e885bf) (w 0x28c05b8481090a 0xfd614f81c71672 0x20c228cc1e10a95 0x19122a5c0bf0612)) (q (w 0xc2433e463393a6 0x1b6650c88be8c93 0xec16f8baf1b89 0x225c05f85b48e13) (w 0x1c260f782df0e12 0x19aa397c3090599 0x22a2335c5270e12 0x152c44b46498c92))) (q (q (w 0x1c262f68a0d0a97 0x233c4b8866f0c91 0xb7c0e28c890e12 0x337216fc66b03de) (w 0xb7c57846498612 0x195457142df8cd6 0xb7c533466b95ce 0x1c260bf8b0485bf)) (q (w 0xb7a3a8c30916c9 0x28c53542df862e 0x1dc6629865c8edb 0x314a16fc2df142d) (w 0x1afc35e86210e2e 0x1af43458c6c8f0b 0x314c35d47fb8d7e 0xb7c473483198da)))) (q (q (q (w 0x56e30e815a85bf 0x20b40608b9b092d 0x21c2420c8c715fa 0x86c416804f1192) (w 0xec3e088b1116e 0x13e0e282df1912 0x15fc30a858b10c9 0x128c35f81d907b2)) (q (w 0x149c35e86530f3e 0x13e01d804f109e 0x2bf423685270655 0x11f407288c71082) (w 0xec0278d611912 0x15c2027c2df038a 0xd146a2432b8c36 0xec5d388ad08db))) (q (q (w 0xb7c01d888f0186 0x149c1f6461b809e 0xfb63de88951136 0x1b2236c0c308d9) (w 0xfb42368e330186 0x13c16f81c509a2 0x1c82027c03b0c36 0x18a423187a308aa)) (q (w 0x13c48e406d93a6 0x93c2bf806c809f 0x262425186bf0a82 0x194c344868b05a2) (w 0x1b629386bd0caa 0x231a027c04f142d 0x147c1f883ed9abe 0x13e01d804f1ac2)))))) (q (q (q (q (q (w 0x14721f8c5fd0835 0x32240f7445597ee 0x225c06185b488c7 0x13c16f846319e2) (w 0x32241f64463942e 0x3112236c4630076 0x147e3e1888f0612 0x17b443787511109)) (q (w 0x16d43248e288b6b 0x304464854b141a 0x11b401d82df0a3e 0x118c13681c5009e) (w 0x13c2318d60809f 0x185451b404f91ce 0x13c53641c583b2 0x1f640dc82ba809f))) (q (q (w 0xa0e1418d4284db 0xe2a16fc34b0b71 0x2cf2231c79f16b6 0x111435f446d839a) (w 0x28c60a451f888e 0x16d61828c508a97 0x16e62b3822d0715 0xd7430dc0bf1399)) (q (w 0x149c12880668c93 0x94605b829a80cf 0x61c1c880830a85 0x93c3c284328ea3) (w 0x380435f818707b6 0x149c03680671312 0x37fc033c51f0466 0x10ce0f7803b0f3e)))) (q (q (q (w 0x19e293806718b1 0x19a219c433112d 0x192453340678e86 0x13c03384e70c93) (w 0x239c0f784330076 0x115c48240678fc2 0x299a219c5a70bbe 0x19c70c45a7817e)) (q (w 0x32f405840678fc2 0x58a3c2cb2f0e02 0x1e9418b8b3d0112 0x2b7c15e8dff0f3e) (w 0x19c23e80e5053e 0x8520b1c89703de 0x19c0b180c1060a 0x19e18b8a67009e))) (q (q (w 0x5fc423847b0ea5 0x247c3fb894700da 0x58c1f68a63060a 0x239c027803b00ce) (w 0x19e2d58aaa8077 0x4fa036c479189d 0xec5364163816a 0x7be30e87148077)) (q (w 0x37bc03f816d0f09 0x1e7a10ac38b071a 0xfb614f865d0afa 0x127c5b8447b8d02) (w 0xfb634083ed0f4a 0x189201dc03b15dd 0x26b224fc39304d6 0xe343cf807f048e))))) (q (q (q (q (w 0x61c379457d8716 0x18960dc86fb165e 0x5c3d280890af9 0x32bc6bb838a8afb) (w 0x35d41c547159876 0x1e1605f8cdc8ea7 0x20323a9cc3b0ea5 0xec41d6890715f2)) (q (w 0x1a2c29286bc9083 0x215e01d8a46908b 0x144c42cc60f0d65 0x21b61e3848c90d3) (w 0x353242bc9b710ad 0x215c53648858a06 0xaf426e85d290af 0x32bc6bb45d396ea))) (q (q (w 0x17e229805e9113 0x1f6242bc85711cd 0x182c359488d8792 0x22ae66c838a8c17) (w 0x22e615882ef13e9 0x2aba469c9bf10f1 0xbbc52945af8b5e 0xbbc16348d98562)) (q (w 0x3a416b48dd8562 0x238e13c8a1681d3 0x2cfa0f6c1ed0eed 0x77c63f425784ae) (w 0x182e289860a91d3 0x23ae01e85b70405 0x21e2476c5f10599 0xe1c42b48ef986e)))) (q (q (q (w 0x23bc50648f38d6a 0xb4432d848491eb 0x123600d848c91ef 0x265a47dc181165d) (w 0xd1414549058492 0x241e33b8b208517 0x31a484c1c319c5 0xac423e82c90be2)) (q (w 0x24a62d382c8924f 0x12c5088ae712ed 0x15ec1f089350972 0x24e60bd86f287c3) (w 0x50a4a6c78d0eed 0x43a194cb6f0652 0x35b45b2494f808a 0xd400e495393f2))) (q (q (w 0x21ea00ec051039e 0x120c16140358bc6 0xf0c63885d280a3 0x10b427780af154a) (w 0xe340a782168787 0x5342be442d97fa 0x257e00d87d88ba7 0x225a4b1c325142d)) (q (w 0xecc2b3496f85e6 0x8cc3e0499f875a 0xc7c0d581e6935b 0x26be31c838a8357) (w 0x2882194c3470651 0x1e1444549b392c6 0x26fe57f8a0a936b 0x4fa4e2c16f16d1))))))) (q (q (q (q (q (q (w 0x1b944d949c7829e 0x1b9447949b391e6 0x27ae3408ad093a7 0x3a4faccfb1269) (w 0x288428e89f993d6 0x31ec4e28da8940b 0x5bc47d4a0b8fb2 0x283e25b8d9691f7)) (q (w 0x23cc36d89d31409 0x28161f18d1513a7 0x28de4118cfb103d 0x288a51dccfb118d) (w 0x34a42ba80970776 0x23cc67d8935179e 0x28f64d989d3060e 0x274c51e8d0d12ed))) (q (q (w 0x22a43408d5c947b 0x28f6502857b147a 0x28f251fc307112d 0x23cc37288f30db6) (w 0x230c635881e947b 0x11ee237847a9483 0x2902522ccfb001d 0x23cc522897708f6)) (q (w 0xc4451b447b947a 0x28ea23dc9b308f6 0x27d425b8d971956 0x365c65588c293eb) (w 0x23cc4fa8931096e 0x11ec5028a3d1366 0x23cc37288f30db6 0x27d6188895288f7)))) (q (q (q (w 0x25c2502cd0d13a5 0x1ad4502882313ea 0x11ec4e989b311e6 0x1ad44a9877692e3) (w 0x23cc4e9847b147e 0xf0c4b649539366 0x24bc4a087eb1226 0x26cc4798a0f1a32)) (q (w 0xf0e4a9897108f6 0x269c4618b771561 0x25c44a980af0786 0x1b9447986db001e) (w 0x179435443c391e6 0xf0c48e447b89de 0x10b621686bc9227 0x95a497c4d5173d))) (q (q (w 0x18840e042578ca6 0x95a0e0c6bb0d7a 0x1dda12bc6890d16 0xbbc47649418cee) (w 0x225a476c8050ffe 0x23b647682f913c6 0x1a0435d89af0d55 0x1aec31d838a92a7)) (q (w 0x25b633b82e28c77 0x282a4b8c1811b51 0x185456349af8546 0x92444489989367) (w 0x1aec1c5838d0a5e 0x1374277868116e2 0x254c510452f96f6 0x195425082d29113))))) (q (q (q (q (w 0x3a250c6bf03de 0x58c15e48899112 0x19540a7827d04d2 0x1aec35f838b071a) (w 0x58e47985330c3a 0xe344d385d31679 0xeec49745d38f4a 0x254e61382d2925f)) (q (w 0xe346f788fb01ce 0x26bc00d848881cf 0x2bc15e8ad70cb6 0x1af45f781c08913) (w 0x2c44af82bc8383 0x23ee0f988968163 0x17d24ccc8b91009 0x16cc10049af85f2))) (q (q (w 0x943da827913a7 0xa9415e49e38042 0x285a502c0a313eb 0x115443c4a0b8b66) (w 0x20ac1a588ec946f 0x1dda415c999135e 0x200a476c2f9120e 0x86a4ccc80511b2)) (q (w 0x21bc43e88770f72 0xd141a489811096 0x2fdc26a848a935f 0xaf4431865b1477) (w 0x358c05a82150162 0x21544258e2703e6 0xe344f1827904d2 0x260448e851f0716)))) (q (q (q (w 0x22244d786990786 0x122e32b848a935f 0x85232bcac719d5 0xfcc4964a3d933e) (w 0x243c4b280b11bf6 0x2c400d8a3a8163 0x1d1451e81d50026 0x9cc0fa80691c4e)) (q (w 0x5b41c5826904fa 0xa8c32d82c3071a 0xd2448180b5057a 0x185431c863d0cae) (w 0xaf432a8ae70d76 0x147c1c588fb016a 0x291c4d78699070e 0x26045d540b19112))) (q (q (w 0x24742d985a510c6 0x2864455463d8786 0xf0c41085a51036 0x33ac5b6887a8caf) (w 0x377a3a2c25f05f2 0x22ae17c898316da 0x1d14455860d187d 0x166417c825f19ca)) (q (w 0x26041c587458b62 0xe1c31e8657123a 0x2c605888890786 0x26ac2b383c71625) (w 0xaec1288639037a 0x1a2434586bf140a 0x213443186550ca2 0xd2c5fb8be1029e)))))) (q (q (q (q (q (w 0x212c09f850b13da 0x9f41348855104e 0xe2c1c6827904e6 0x278c28f86990a66) (w 0x23cc1e18a47123a 0x18f64a48896829f 0x1a64533850b08a9 0x2c40a7888888ab)) (q (w 0x112e2258c6e829f 0x2d7232bc2b514f5 0x19cc31848ab869a 0x23ee33a8a748c63) (w 0x29b24a4c6751bc1 0x2fc44b45058a0a 0x140e2818d5492cb 0x27624d7c6751b9d))) (q (q (w 0x1a646ec49d98cc6 0x28ee15a8a9493db 0x221251ec02715a5 0xd7c43448858696) (w 0xdfe17c837e90d3 0xa28cc5970a31 0xecc174400383ea 0x1106220858285d3)) (q (w 0x37d22c1c5971249 0xf1400e492585ea 0x95e3408256803b 0x20c231bc6190c6d) (w 0x19d41bf48318a3e 0x249633b892486ff 0x7251fc0b71acd 0x72c312401d814a)))) (q (q (q (w 0xe2c03f89c6814b 0xac45294625871a 0x11ac6b149c785e2 0x9cc428884b138e) (w 0x18d4444863504f2 0x18d452380b10716 0x1aec4d98d5c88d7 0x21e446c88910d1a)) (q (w 0x26ce13986351112 0xe2c4d980b51601 0x2c623586350162 0xf0c0a78a0b1239) (w 0x18f4444414f8c6a 0x11ae0588a470c6a 0x214431ec625024d 0xc94134885b0f6a))) (q (q (w 0x2c447985330716 0x2c4415414f829e 0x20ae0a786351112 0xd261a583491051) (w 0x58c35f80250d6d 0x58e28f861d15ce 0x189409f814d1551 0x9f41c687b90d6f)) (q (w 0x2dba42dc38b04d2 0x18943c98a9f165a 0x1fae28f87eb0fda 0xca404b8b0311fd) (w 0x115438c87eb1bf6 0x299c2858a3b10b6 0x1d140b4851f02c6 0xe1c1c5838d04d2))))) (q (q (q (q (w 0x247434c82f90a66 0x23cc1e18a47029e 0x2c441589810692 0x29f20a7c6351112) (w 0x1ee431e41638b4a 0x20ba194c51f10e6 0xd2628f87b10c7a 0x14cc1c687c50d6d)) (q (w 0x58222ac51f11e6 0xd7c22a868d0542 0x222419483490a16 0x9a41c681691302) (w 0x53c235838b04fa 0x18d447985330162 0x18742508ae68163 0x58618288ee829f))) (q (q (w 0x20c427883c7173d 0xd2611988950a5a 0x1fec32886391b41 0x22841a486bd0d7e) (w 0x58c44a82331432 0x238c53d816110de 0x2224139826904fa 0x5b448e8a470c6a)) (q (w 0x2c41e1838b071a 0x1f0410a86d882c3 0x22244d388711162 0x147c05a80b10c6a) (w 0xb4a0b0c1611302 0x5460a98151153e 0x58e31081df06ed 0x28aa10ac0b114f5)))) (q (q (q (w 0x2e74153868d0356 0x8cc28f8e270e96 0x37bc5068325042a 0xb4a0b0c161071a) (w 0x6ae0a68be10caa 0xd260d584410c8d 0x1eb422089bb0c89 0x1106345890c86ef)) (q (w 0x6940d686070ee1 0x1d340a7846f03ce 0x204c3d6814f80d2 0x299a0d6c5a5101a) (w 0x2c64426445582c2 0x1884321446b8696 0x9cc1c88b550692 0x163c3bb44a18466))) (q (q (w 0x1a645aa834889e3 0x854119834b0a16 0x23cc29981611112 0x13e43a1463d8c6a) (w 0x1a2c210871f0ef2 0x191439d873f0d12 0x18840c586bb0c86 0xe440d5863d00c6)) (q (w 0x85422a851f0d4a 0x2224479853302c2 0xacc2da44f98c6a 0x11ae1a5889708d6) (w 0xeac28e80db029d 0x1e943cf887917ee 0x9f4134846b053e 0x8cc28f84a109f2))))))))) (q (q (q (q (q (q (q (q (w 0x58419286990a66 0x23cc2858a47042a 0x18d444484550696 0x16944c08a3688d7) (w 0x1154285834b08d6 0x18d4444891d0d32 0xca222ac8f30786 0xca61af838b04d2)) (q (w 0x1734359865f06ed 0x6b413e83910692 0x2f9c40e8a191036 0x1c1c5ed8b9d03b2) (w 0x1eb4194850b1456 0x58453389811006 0x222419288f30a66 0xa9c1e188210c6a))) (q (q (w 0x115440480b1100e 0x169450c881a8163 0x260441088030162 0x2c631a88890786) (w 0x8cc43b85d310dd 0x29cc35941ad8a3e 0x9f41c883490b9a 0x185450c88a1029e)) (q (w 0x1aec6ae81d917ce 0x1a34515870717b6 0x142c4488895054e 0x186c0d6851f0466) (w 0x85419480b112c6 0x14cc0b08a671302 0x1154444832511e6 0x102c2e9414f8c6a)))) (q (q (q (w 0xa7c28f82330cfe 0x9f40d5813e8693 0x147c119838b071a 0x23cc10a853302c2) (w 0x1cec5e38440827f 0x233446d86bb0c86 0x2f6c62b86210316 0x4fc031806504d2)) (q (w 0x6b40a7834917ee 0x186c10a850b0a3e 0x260419480b112c6 0x14cc0b0845514ce) (w 0x18e31a888911e6 0x18c506868d0c75 0x18d4444406388aa 0x2c66168b3280cb))) (q (q (w 0x39423e8125151d 0x1941a282b300c6 0x1a9412b81c0827f 0x147c479853300ca) (w 0x2e5c5e9806312e2 0x16942b5414f80c6 0x5861d683b3121e 0xd1409f89a5029d)) (q (w 0x18a09fc0650566 0x260412541ad9622 0x85646e8a7a8383 0xca6466868d0e71) (w 0x2b428f80e70429 0x25c0e088dd0652 0x1944b181ad029e 0x23744d68063027e))))) (q (q (q (q (w 0x258c0a780970382 0x19644b8065035a 0x1940578b11029d 0x1d3c3d1406380c6) (w 0x9c012858480cb 0x4fe075800e81cf 0x249c09f82b11251 0x6b606289dc829f)) (q (w 0x7062cb85510ad5 0x1f8210ac4270b7d 0x1fc462243499226 0x291c1a484b5064a) (w 0x1ad41c3804f0dca 0x3112027c1f5148e 0x34a433e43778f6e 0x13c06184b506ee))) (q (q (w 0x13e48e8a470692 0x13c48e8309148d 0xdde04b89a6809f 0x2792220c4bb0075) (w 0x27ac510445585fa 0xe1c01d846b8dca 0x128628e8a470d6a 0xe1c01d86db001d)) (q (w 0x12862508a470d6a 0x4dc19286e51ac9 0x225c35a83870076 0x13e60278a470692) (w 0x13e409b83ed109d 0x13c5238349112e 0x4dc5d788c689f3 0xd2444b84f910d6)))) (q (q (q (w 0xec36d804f148e 0x13e652386b5070e 0x225c1928c891185 0xe1c35a803b0dca) (w 0x1e7c0e286ba8b6b 0x219436d886b0d02 0x13e409b85b5109e 0x13c52388970076)) (q (w 0x4de1a483870d6a 0x166c0e2c3db03dd 0x166e452889909f3 0x16d667d84f91269) (w 0x16d452083ed12ed 0x118c46043ed8b36 0x1b6c09c83ed1146 0x112c6cb803b0dca))) (q (q (w 0x128409b83111b5e 0xe1c52384410692 0x13e48e804f0d6a 0x3ca09bc6990c11) (w 0x13c0bb89fd012e 0xd2669782cc8273 0x1f821f6c3c31139 0x9a44e244418786)) (q (w 0x188c2fd8b708897 0x9dc5bd84f50b02 0x165c2a8820304ca 0x128a13bc3db007a) (w 0x159a231c4c708ea 0x13da250c3bf0bca 0x13d623185810c46 0x19c4256896f0cf9)))))) (q (q (q (q (q (w 0x154407382768b37 0x335449e45b58b2e 0xeb40e045bf888e 0xd6459341c18b6a) (w 0xac41798b268b6b 0x26dc44f883d16f2 0x7060c781c10bf7 0xbcc5af85b5106d)) (q (w 0x226443d892b0562 0x1a040c7859b0382 0x26ac06984a68383 0x13842f28b131852) (w 0x6dc0e486ab199a 0x1b9445240d387b6 0x12b433e82f30393 0x34a2cdc67113d6))) (q (q (w 0x1a0457e87e31216 0x17ec2cb85bf009e 0x11040e0818f0b36 0xc5c49541c1809e) (w 0xac466886e5106e 0x704498889910f6 0x7064f5818f0882 0x2b6445887c104ed)) (q (w 0x1f040694277807a 0x34e13b8681194a 0x22c213bc4471a09 0x111e2cb83af156e) (w 0xd6445e84ad1929 0x223c438882d136e 0x9dc22380d3194a 0x13c0c785970aa2)))) (q (q (q (w 0x22d406b8d7a81a7 0x13c22081c101a6 0x1b946c2889e81a7 0x49401e8139114a) (w 0x299a09cc04f10ba 0x225c4fe81c1818a 0x227a09cc4410272 0x10dc0a34277936e)) (q (w 0x5a4464849d17b2 0x210c1c680c50a0e 0x12b43728325114a 0x26dc4ad41479622) (w 0x111c0fa81f0888f 0x210a0a3c3df028e 0x51a223c8a513f6 0x34c02784410272))) (q (q (w 0x4e64db892a81a7 0x34c19289310dca 0x1b9443340d3809e 0x210c3348a70828f) (w 0x51c18386e5088e 0xe340bb81c9095a 0x26dc536414793d6 0x51c2cbc04f088f)) (q (w 0x34e0698441009e 0x51e1dc850719cd 0x14722cdcca11665 0x32c452f40d381a6) (w 0x34e069800e8b6b 0x3ca2cbc46b0b2d 0x51c41f8177014e 0x12b4027803d0fd2))))) (q (q (q (q (w 0x26dc4ac45bf925a 0x11042cb85bf0bf7 0x230a2cbc0d3009e 0x182665585bf8dca) (w 0x186e4db8cab1179 0x209a310ccab117d 0x13d20a3c7b7028e 0xf6c2ca8b7b0942)) (q (w 0x12864db8b110aa2 0xbec250864b12b5 0x11f44db886112ba 0xbee3408bdf13d6) (w 0x13c17d89b71215 0x12860ec8b3085f7 0x110423582fb0271 0x4e62cb83df009e))) (q (q (w 0x4e430d89eb0c11 0x365a09cc0d3009e 0x13c43185fb095a 0x13c2cb81390c42) (w 0x34e00780d30882 0x34a09cc0d70b35 0x34e48e800f1a1a 0xbee2f585d90ef1)) (q (w 0x3342235c42709ed 0x266c17d44ad8562 0x1b6c42b44f58372 0x165e35a83870b2b) (w 0x34a2cdc3c312a1 0x18c51040d38b2e 0x17ee57387768b2f 0x247231dccab1149)))) (q (q (q (w 0x2c4402740d381a6 0xd0c1a088288c7b 0xd6467f887e8c97 0xf0c4aa883b12a2) (w 0xfb402786e51622 0x29444b343ed8db6 0x216372808512ee 0xa2c44189eb110d)) (q (w 0x13c3728177010a 0x260442140858682 0x1b941a180850c96 0x26044648866810b) (w 0xd844fd86611322 0x1b9425b8387044a 0x212a042c08501a6 0x18f4192882706b2))) (q (q (w 0x2c444f5883e844b 0x8944c8866113f6 0x89606984b7009e 0x222c1ac8b11108d) (w 0x896042804f044a 0x2141128b1117b1 0x34c50e804f0dca 0x22a44f588a0810b)) (q (w 0x287406941c98392 0x1b6c1f680850392 0x283c65588ba810b 0x13c069832510be) (w 0x25420e4c0850786 0x7261e181c90dca 0x1a041928ad110c5 0x894192886a844b))))))) (q (q (q (q (q (q (w 0x72450e86e51442 0x2b44310422581a6 0x894507804f010a 0x13a145c68101a6) (w 0x283c042828b0c12 0x287400780d3044a 0x23cc36d80d30392 0x7266e98a0c810b)) (q (w 0x896419834710ed 0x217a13bc61b04ed 0x1b942cd83c3064a 0xd861928a208517) (w 0x51a1e1c3b919cd 0x1b9425b83611622 0x23cc069804f0516 0x12541e78dd4828f))) (q (q (w 0x51c50788f28517 0x25fc4c843cf81a6 0x12c40a38085060e 0x1884450408581a6) (w 0x13c1e7808513f2 0x1b9431d41478882 0x21402781470b7e 0x110450e83cf0882)) (q (w 0x21413b40d381a6 0x11041e7804f01a6 0x34e1e78a7a810b 0x13c06985b514d9) (w 0x13e48e80850db6 0x2742042c6651675 0x53a069c2b106ba 0x32fc2b5414785e2)))) (q (q (q (w 0x1460e38051038e 0x1a04031842d0a5d 0x225c0a38a46829f 0x16b40288b7a828f) (w 0x62a028c00f009e 0x1fc5f082810746 0x1aec1c5838d0492 0x3c031868114a2)) (q (w 0x23cc299814700a2 0x9243124051827e 0x24fc0a78968828f 0x4fc02887e7121e) (w 0x592028c8f30a66 0x165a0a7cb0f045a 0x1440b2c8f30dbe 0x62e613855880a3))) (q (q (w 0x2ff41c681ab042d 0x13a10bc2330a3e 0x14cc10b427789a2 0x62a09fc13f14f6) (w 0x18a420385530846 0x5b40348b2f0f42 0x147c0318bfd071a 0x13c2d682330bfe)) (q (w 0x100c2f7899e8317 0x77c034879b0ab2 0xb4c168842302aa 0x1afc32a86510d12) (w 0x8cc13b818b0d76 0x18c46485ff14f6 0x1a9402785ad0a3e 0x29ea09fc8f3027e))))) (q (q (q (q (w 0x23cc299813f042e 0x62e0288a7a827f 0x19720a7c14f07c1 0x2aac1e4846f184e) (w 0x247c0a786290aa6 0xf1c2f48566829f 0x1aea10bc65118a6 0x2cbc3d08217029e)) (q (w 0xe34131816d00d2 0x8cc03189390716 0x13c075891f0a3e 0x5b41cb8996829f) (w 0x8cc1c5838d02f6 0x3ac435814f0a3e 0x4ac511414f80c6 0x12c20083bb173e))) (q (q (w 0xe34075886b126a 0x3ae027814f0b56 0x2dc435d81470715 0x14cc34082330a3e) (w 0xc1447289b4828f 0x251c2e988a90356 0xe3442387f7123e 0x3ac299814710d6)) (q (w 0x4fc52388f31112 0x23ca028c18b00a2 0x14742cb80510dbe 0x9b44d540518fc2) (w 0x2dc0e582c281d7 0x3c6868050827f 0x37420a7c165028f 0x1a84696417b8062)))) (q (q (q (w 0x1af45f789048317 0xba42b541ab8d76 0x85e0b2800e8397 0x9b65ef8681128d) (w 0x2d1213bc95f15ad 0x31ec4e2839300f6 0x2a8c151801b04ee 0x247c0578ad71452)) (q (w 0x59413687f71152 0x2fec04b832680f7 0x13bc12485bb17ae 0x2dec55886bb09ba) (w 0x1fc0b2826d0d02 0xe340b781770716 0x2f5a183c165001e 0x13bc12485bb1802))) (q (q (w 0x2dec55886bb09ba 0x1fc0b2826d0d02 0xc1c1c6816f0716 0x98c12b81aa864f) (w 0x247c03d80af04ca 0xc1c19387f71152 0xe3403f817702de 0x23cc29980630716)) (q (w 0x1d6a03dc16504da 0x6ae4cb82810f9a 0xc0d58a511789 0x13bc2e682490b76) (w 0x2ac435d84d509ba 0x11f4072868116f6 0x1ec0b2826d00c6 0x5bc0b4838b00fe)))))) (q (q (q (q (q (w 0xe10b804f071a 0x1ac203dc4ef1b45 0x299a0b2c4ef0bd6 0xc57741ab8686) (w 0x223c3cc88bc842f 0x9b65f189a284af 0xa062d481c303f9 0x3702183c6c51239)) (q (w 0x18541c2432790d2 0x150a1c2c6450a82 0x2a4624439788b6 0xaf414f8a7a8747) (w 0x1ec5f18c72879f 0x6a60d48a6c87c3 0x59465782630fdd 0xf82139cbe304e6))) (q (q (w 0x1e3a1f6c38b17fe 0xb5c2218531048e 0x240c06b81390826 0x5bc0c0818514f6) (w 0xc1c6838b17c6 0xbbc3db4003801e 0x285a09cc2b11a06 0x1b4c1b082b11ae6)) (q (w 0xe00189b714da 0x2882200c6d3088d 0x1ee41f644039302 0x100c5ec887710fa) (w 0x3c53383590802 0x1b3c22340038006 0x101e0aa85308803 0x2292220c1b70df5)))) (q (q (q (w 0x28bc44d889507c2 0x9a424443e18466 0x22c43e088b71186 0xf861c583e1111e) (w 0x26dc44f8a2f04ad 0xe340b783e084af 0x14c212bc2570da6 0xc12b43e18f16)) (q (w 0x236c34f881484af 0x15c441f87e91106 0x1aac2b285cd045a 0x19541508ad71546) (w 0x225c0578a290716 0x22541f688a4845b 0x27121f6c89b0f7a 0x75413c82651286))) (q (q (w 0x9dc2b286f70e82 0x210435582730036 0x60456b8b971546 0xa8c152838d02de) (w 0x2bc514838b0caa 0x11f4072822d07da 0x8b65b5877683ab 0x3c12b800303a9)) (q (w 0xbbc16440038d92 0xc22341d58562 0xa7c15088ac8007 0x9ce271886c84af) (w 0x335a001cb110005 0x91c1c542778152 0xfb655f8b128593 0x85a22fc78108bd))))) (q (q (q (q (w 0x13f420d40038006 0x120c0e542178a12 0x21420e5c4e309ae 0x32e2244c87311b2) (w 0xc3f0449583a2 0x2c4c3428c8a896f 0x69c265854489a3 0x12646f5849689bb)) (q (w 0x1426200891c89fb 0xedc014806b07fd 0x9741f084a48a3f 0x12921f0c83901ae) (w 0x35c34284751b1e 0x34941f0452f97f6 0x32bc29784050bd6 0x98c1c543e18f62))) (q (q (w 0x1a1429884a4880b 0x131c252452f8ca6 0x1aac17d847588ea 0x1c843c5852f0d5a) (w 0xa9c4e042fb84ba 0x260446f45318d0e 0x10146a083e08a8b 0x14cc35a85310a8a)) (q (w 0xf860c0816f02ee 0x178c6a08c3d0d55 0x5dc1f088c3105a 0xec425343e1871a) (w 0x111425443b1875e 0x2b7a17dc2fb0886 0x101417d87bd053e 0x5bc0c080d70762)))) (q (q (q (w 0x604379416f871a 0x1f8c06b82fa8303 0x10140c089b71216 0x26dc440418197fe) (w 0xf840b742fb8302 0x1ad40c085330da6 0x11d45ea416f896e 0x14bc35586ad0bc2)) (q (w 0x37bc638825d0f16 0x14cc369888712e2 0x1ee435a82fb17fe 0x29ec0b780d710fa) (w 0x6060e3820282df 0xbee1ed859f0b09 0x23e21f0c1550f49 0xde41b1897d009e))) (q (q (w 0x30c257810e8887 0x9141148996888b 0x1aac18f814b0716 0x179c4ce42298d0e) (w 0x21d446588f1048b 0xac44e8447591f2 0x14be4a28822896f 0x1ab435886871959)) (q (w 0xd640928ddd0a63 0x151626a84b70686 0x151434d869d1b81 0x143c28086750562) (w 0x2cec1798d028a8b 0x199433a82b1123a 0x14bc43542f38a8a 0x11d429889611116)))))))) (q (q (q (q (q (q (q (w 0x15dc2f986f488eb 0x6b417782f108ea 0x12446e082f30cf2 0xd0c1ac85450cca) (w 0x141c280850f096e 0x2a1415884d50a22 0xac404241ad8cea 0x6b406287950cea)) (q (w 0x4e44e187ca810b 0x2a142568675010a 0x6b601e864c810b 0xdd2179c0291465) (w 0x38c08543758056 0x42e2f38adc81c7 0x2aba23ac6730b19 0x2c1c05180b70396))) (q (q (w 0x48a248c3c10b56 0x3ca25bc6990d2e 0x23432e40998132 0x3c400880bd011e) (w 0x9bc140408d81da 0xc7c12686ba8503 0x14be2d28d5a849b 0xd1c65a821d06c9)) (q (w 0xe340b68c7286cb 0x1ffa0b6c4e10716 0x54c35e45319a82 0xad44b641538642) (w 0x12a629384a88a8b 0x1aa22acc7630efd 0x319a2c6c6830baa 0x99c4ff45978cde)))) (q (q (q (w 0x9ec100459b84f6 0x17be3308dc08b7f 0x21e21e1c41b0785 0x169466545f386b6) (w 0x5b66cf816c8c13 0x1aec04481a5139d 0x5c3838a2b1542 0x22c10c461b849a)) (q (w 0xc8435d85c5034e 0x22e12680171542 0x241a0d3c4ed1705 0x1a3432e421993b2) (w 0x2ce450b46218542 0x2f8c5894625812e 0x19720b2ccaf02ca 0x109c27b85610992))) (q (q (w 0xa845268ccd0d56 0x13261508a290d0e 0x27d2136ca0504d9 0xf445a746298136) (w 0x16f62de865c87a3 0xbee0f0898f05f5 0x112e1c6844b0715 0x18a4225849518f9)) (q (w 0x42e0e1810a8897 0x16f231dc0c11721 0x1ab4213826d08fe 0x53a23fc9b90542) (w 0x192e23e863d8006 0x5161a383650289 0x8521b2c5db1985 0x1ab404884cb0252))))) (q (q (q (q (w 0xc840a5838d0d56 0x24634382a705a6 0x42a094cc3b0af9 0x38e407042158b5a) (w 0x1a64677832f1172 0x3b20f9c2b103e6 0x324a0b5c0d502d6 0xf7451e876903be)) (q (w 0x196c23b8d9c83bf 0x3bc01981df094e 0x35c0ba816b0c06 0x118425583f68067) (w 0x1a1426c86a882d7 0x77e2028e3682eb 0x27b2023cc83008d 0x1b1401d43dd823a))) (q (q (w 0x31b435f43f78dba 0x132e0f3879e880b 0x2f2a326c4951625 0x3ac0b2468b892a) (w 0x2a8c00d82c281d7 0xf4c1444165816e 0xa265e0850317ee 0x28d21e9c35517ed)) (q (w 0x1df207dc19301f6 0x2ac435884e90ee6 0x27fa34bc17518e2 0x334a345c7010d16) (w 0x1a76272869b8bb6 0x139434fc5db0d61 0xc9c2fe89da8d6f 0x9ec323432786be)))) (q (q (q (w 0xad419746d388b6 0x1c640c946d986c6 0x1b6e1aa8699050a 0x3aa30dc68d0c35) (w 0x1b9615e80b70146 0x11fa032c0650c59 0x1a1c55d86ab036a 0x3ae50280ea88ff)) (q (w 0x1ae43f686151b59 0x1ae6017802d179a 0x1ff433b8abd0eed 0x1ac038843f1292) (w 0x1f0c015802d00de 0x1bde4db88e68de7 0x1b843f8471f94da 0x29b438f86f30e43))) (q (q (w 0x1bcc5b887f88de7 0x25243fe8a6d0a4e 0x1bc0358071087e 0x1bce3e1802b005a) (w 0x1bcc3d782f70075 0x1ac038843f1292 0x372c015802d00de 0x53c3f046f38f86)) (q (w 0x86c5338c33029f 0xbe447387bf0f6e 0x7c3d782f705e2 0x25243fe87d10fb6) (w 0x1c7e6e5802b005a 0x1bfc2e582210835 0x1c41a589db065e 0x13dc2ab8c088443)))))) (q (q (q (q (q (w 0x1f6c2cf83db08c6 0x112c3f445578fa2 0x12ac5088a150fe2 0x2dec21385570fae) (w 0x49411087f91562 0xa43e887db003e 0xc49d8533005e 0x1efc035807100de)) (q (w 0x239c3fa892111ce 0x1fe45dc8ab08443 0xe4c3f8825f0dbe 0x5dc595887910ba) (w 0x2a2c090840f00b6 0x5dc59588790682 0x16e037806b14ce 0x126c3eb83bb0359))) (q (q (w 0x141c4fd8d2f0956 0xbbc3db85a100b6 0x239c001893b0442 0xad4038806f00d6) (w 0xac01689490ffa 0x19dc3bb865f0cc2 0x19c43fa871f1b96 0x6b633b85fa80b7)) (q (w 0x10fc4a487fd0d02 0xb4037806b00e2 0x1bac3f887c30056 0x1f0c02d86e30ff2) (w 0x1ac038843f0de6 0x1b8c3fc405b80de 0xe4e31e87e08443 0xac2578ac90219)))) (q (q (q (w 0x2c44523444b8052 0x16861c9844b0aaf 0x239c2d0803b0aad 0x26dc52345a18ffa) (w 0x119443483f08b97 0x1afc4c0852110f2 0x1b7c4ed87f10c3a 0xd2c42b83930a16)) (q (w 0x197c33085a114ce 0xfc63fe88e70eee 0x2ac4296862308d5 0x192c5bd86bd0d76) (w 0x14cc34087d10fb6 0x112c0a3450b824a 0x142c533855701ca 0x29b2285c7f90eee))) (q (q (w 0x1fe428585a19abe 0xd8c16d88e707e2 0x25243fe867700b6 0x1bc0358071087e) (w 0x16e3e1802b005a 0x4945bd846b1561 0x297c00187d10fb6 0x1aec31186bd0a5a)) (q (w 0xbac340836311ce 0xb44a487fd056a 0x162c3f642db8056 0x18542ab8a6705b6) (w 0x1a040178a470d76 0xad4175836311ce 0xac01689490ffa 0x1edc10d842c85b7))))) (q (q (q (q (w 0x30ac17c85330f7e 0x1a0416d80e50076 0x36c43e887db003e 0xad4175836311ce) (w 0xac01689490ffa 0x299c0cc822e85b7 0x1efc3db84af0436 0xec61582f90726)) (q (w 0xa43e887db003e 0xbac1b188e71b62 0xb44a487fd056a 0x8e4442421b8056) (w 0x47c23283350a8e 0x260443c832708f2 0xd2c35986df0fe2 0x291c001893b0a22))) (q (q (w 0xbac1b188e70436 0x1bc15a802b005a 0x1fe434c806b00e2 0x86c523844705b6) (w 0xb4175836311ce 0x291c49082b50056 0xbac1b188e70436 0x16c015802d056a)) (q (w 0x1c4037806b087e 0xbe43db405b8f86 0x2dc0cc847f020a 0x32c15e8a67012e) (w 0x1f443ed801f0056 0x16c15087c30052 0x2ff424f8a66823f 0x41c0b481990296)))) (q (q (q (w 0x7c01582bd012e 0xa8401487d10fb6 0x112a10dc4af0d0e 0x24ec10d87b705f2) (w 0xac61587bf023e 0x1fe402d802d0f86 0x47e035807100de 0x2ff44ff808f0b79)) (q (w 0x1f6c00f8c83008e 0xa840a582bd0fa2 0xbe46c18208808f 0x109c26c80470f6e) (w 0x29b455d86ab0d5a 0x16c3438029023e 0x1f0c0158c2b0f7e 0x26e2023c7f9005a))) (q (q (w 0xa4015838d0422 0x11c2008a46823f 0x52e33c804f15de 0x1f443ed801f17e1) (w 0x13c3678aee8423 0x5742dd85808437 0xf6c2cf846309ee 0x1e341e887770fae)) (q (w 0x7c29984c90fd2 0x1f0c01787d10fb6 0x1ac038806f1276 0x16c6998a67084e) (w 0x29b44d48388845f 0x1edc04b80ab045e 0x84415e86291576 0xc01680290542))))))) (q (q (w 0x1fd452386ad0d56 0x2482108c05b0d0e 0x34d41758383010a 0x24ec0a582110f7e) (w 0xe1c0238a470006 0x1bc035802d0056 0x16c18d87c300e2 0xbb468140478ff2)) (q (w 0x1fa2042c7c31a6a 0x71c2e6814b8ae2 0xbd43db8abb0d56 0x84602d86870f86) (w 0xc840a984dd1575 0x29c055809b063e 0x7c52382bd16f6 0x54e15086870fa2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,5704785945),(4,1360489751789420792851608668341622488193613828),(6,1338767792904755849467804898082820),(7,2064508),(14,3726571090403085459461),(25,2068998918167904252718522646560774),(26,7379472317346789302344),(29,139653010686105),(31,653663775507530689626870317060),(32,9740205143287027277828),(33,9740205152083120300036),(35,1135042355087810614),(36,8154023897059201384501),(38,671105070465196114),(39,8523808833),(40,1026937271796375576),(42,1582216129874555527191914881269764),(45,9060171830),(47,1260143205206608170497214324796108801478541316),(49,69826572361793),(50,10884146518071693852718),(51,4464612024227000295492),(52,14942214005766452543494),(54,1139531116745236628),(57,9224218816401005355167),(58,609124836751509062139663032454),(60,53332622319625),(61,68727060734029),(66,1107991623353032758),(67,72845197015620544632070284),(69,2576168096982800741274628516913158),(70,5598247137599228537564089414787094),(72,4612037335486569078839),(76,144131132672335880),(79,3557007379),(82,132042519677083008819631920249563324235782),(88,69826370789401),(100,3570132465858263811203232050970677),(101,68725181423645),(103,382823562593116179),(105,1139527815995498653),(110,10256632915856673923090),(112,7010591510957521068184),(113,7969822202239789465736),(115,57181517660167),(116,247718871904198665),(117,309510702373001221808918151172),(124,55617081717386495095152791),(125,65591346981557735961862278),(127,1148548761762881719),(133,563007134804320297),(136,5354813648654648176182131672875017),(143,6789090944089500114997),(147,8523595835),(148,1967586870150014898543850309197830),(150,584364524550254464584577687578),(153,31435650401693764931584017),(154,2150158270771006118235230364327970),(155,1139536614571597997),(156,1107986125794893864),(159,46732801318917),(162,544751954856225219438200324230),(163,1135023662853267480),(165,15838797924),(167,116556755902488),(168,69822679605275),(169,5608418254184776163381),(173,4685981958661636603942),(174,255045572327589054522597621764),(175,72542928577138602074185756),(176,1026887243077804068),(177,572019278774394921),(178,5704687621),(179,14832083003),(181,8892362091552025682118),(182,37783101178434879249162246),(183,77078318979195458072092697),(186,68726725288027),(189,83022322073625),(190,508960090381066257),(192,3837377660034230853640),(196,1582186419313723367543556622385158),(197,8670816494189718904986),(198,74960485212607560323104916),(199,563006585048506409),(201,869290396399902854),(211,563012082338209821),(212,17113677920),(213,103916399665180),(214,1112489721798279281),(224,117110136283164),(226,572019282063188041),(228,102261359812649),(229,141574248110181199457729880137267545161732),(233,58337681405925716353327257),(234,100617462030484),(235,9408708773487305965718),(239,2535494342074613157970692196769798),(242,10846928735012546469922),(243,10847144907794660253730),(244,10847144912193109418018),(246,100616656707686),(247,572019282063188038),(248,1121523314097307816),(249,626467180123639787832764457141),(252,16624574878776449472577556),(259,534841180249096177520994607154),(264,7121276452608374390837),(266,563016480653156393),(267,1053966022695166087),(268,1040435979876753577),(269,136904298135617),(272,123708011241596),(274,851283138406875164),(276,2535578522601710553129703453097990),(278,140203907399782),(281,450567),(283,106115691405438),(287,14124386227962115924295612256487645190),(288,8707786544080223551645),(290,68726255214637),(293,1139514621720625180),(294,572024226845179951),(296,454910295165779973),(298,563017030879158357),(299,102266795630643),(300,9372054006909886062790),(301,123616244075262640916799494),(302,14794640053176776130566),(309,14647012061240600272902),(310,20771337580030681127386421645872775172),(313,454916894383251476),(315,68725181227033),(319,1582186420220897410657437207363590),(320,508962286250303526),(321,6936818041063988338828),(322,58337570702943275355152518),(323,1085464828586475654),(324,626466878999102119137745543316),(325,70730277996751719241498825),(333,454892702778163205),(342,549494685379813411),(347,619044377214654560521313239220),(352,32439150084116),(354,56631157760073),(356,4362461223),(364,32439284318230),(366,57430765657765662059315344),(367,9335038892430503157908),(368,855785096552431766),(372,250093812170447533423001124868),(377,12349415559),(381,544992184660058153),(387,17114833016),(395,6510092317),(402,7583834153),(404,102266796236867),(405,16980418672),(406,855787295844155546),(409,3837377677625946963973),(411,269896318663066720822047588356),(420,846777897163399252),(432,16106659881),(434,563012082606710820),(435,869299743993495686),(437,869299743725060230),(442,972878684850651271),(443,9999671349),(447,9408663734191557648528),(448,869292046204256390),(450,42374213577169033840686215346713395232),(457,14228119617),(459,508960090381090833),(465,53332018438169),(469,67),(472,548886),(474,1613958),(475,199),(476,1728646),(481,8634067138275356352716),(485,11953868503918762827780),(486,11953940561512800755716),(487,12214247444),(489,9335178527112722653357),(490,116561924391109),(491,125358017413317),(494,9334908288042517389469),(495,1638599),(496,52230493741087),(502,262474119257666047147497807938),(506,1360487031358376773357478050582412616626675718),(507,139104932855961),(511,72543814291110806080848008),(513,16106659885),(514,2576145822525718156970339017555974),(515,12913288357932669026327),(516,2271899778577775274351287710793772),(517,8187830322),(518,1679494),(521,51682751209497),(522,1794182),(523,1925254),(525,128657491853447),(527,53332622811168),(529,3837377684775725506565),(533,21103786607843360405955800021114101766),(537,4169419077551936512045),(539,125357748953229),(541,68725651447828),(543,837765198806908986),(544,973051398690409051113929097220),(545,9298019303495060914296),(546,68009936495060139323367560),(548,1080978823225868432),(550,1144046262788374702),(554,1121531561441157273),(556,436899746289295377),(558,12396644407632368042000),(559,18610835004355367077211853694760435716),(561,6241869894),(563,1080987069898653896),(564,16040960191),(566,55529028624429),(570,140203236311206),(573,563017030409297997),(575,2535511673839626036084655653961732),(576,3837377677628765667349),(580,76471421103678956757155880),(581,445906946349367316),(582,414377897445457925),(583,1338772745269375909803418336673796),(584,2454421655249375191581341805477894),(586,119989614136321549866778630),(592,91816133959753),(596,69825498497046),(598,959367338091978909),(603,139105066533019),(613,88859811125193400740282402),(614,139101174423733),(615,8154447273364238590130),(616,119688268305301607734149186),(617,46732935602205),(621,53332421115933),(623,486445941138989091),(624,8389353501),(632,1108016363505762406),(634,170159296017521804134466056760737304461316),(635,2150173130585465956269840052797468),(636,69826572509257),(638,70730610029136197289484436),(641,1139536614504374429),(642,139103053717600),(644,140195786137625),(652,495452590638030889),(654,1867876),(655,1080987070368391303),(663,4612231016111485255716),(664,7859155248046590361624),(674,8523251548799699968166),(677,46733808017427),(678,68725986992187),(684,2761029),(685,12214222855),(687,103366240133141),(689,869298094457921684),(697,132506520682669),(702,1582191376817089912561127653548038),(705,486445391383207977),(710,68726658211932),(714,139654957310144),(715,1121523314298626201),(717,18777495598732707710884511605890203654),(718,4612194981816908029993),(720,15033426045),(723,99516071190556),(727,3726656680789190975524),(730,69825498374169),(732,31435797993673399111884837),(735,4169432557562143842312),(736,549500184615862322),(740,7),(741,10201342017),(745,2877989348811915829254),(758,56628808704041),(759,9224425999028509573298),(760,99516339626008),(761,139100905971756),(762,139100771778741),(763,572019281996062758),(767,35736879603729),(769,328785314464317460),(771,468429892288618532),(772,4464621031976010686509),(773,9335178527111715979421),(781,2576029445582633020405649082851334),(783,16980123774),(784,572011034249224245),(786,756686657792958517),(787,120960574455942),(788,3556974611),(789,13503584177088541573166),(790,13503584176538450182190),(792,1148547113099509926),(793,153825908883399166913718010793817719160838),(795,21103786620226387650127486045204455430),(797,626464158657663481803384758412),(798,116556756066369),(799,1139536612960370788),(804,1139510222869700636),(805,8523522113),(806,17614319690372888063741562890643193862),(807,1085498366040080493),(811,12550823990),(821,572019281995685929),(822,16712130686),(837,10323015089888857085444739451215692337922449735686),(840,120897231099483473150951482),(842,463926291855761449),(843,2535581008457013749381908014841902),(845,4612194980716792684564),(846,4612194980717128228884),(847,68727060865116),(855,4612172464368527310916),(859,563012082607071317),(860,6752116386754567479390),(864,14794586003383372529668),(873,4169450606599229218833),(876,9224241334949502181546),(877,76471679376111494430400646),(882,309510702373001221809254014982),(891,12885696537),(892,14352044320389790793794),(893,14499438098204019703812),(894,9187491964736656031880),(896,14610172612439680614406),(897,14794766178158820032578),(898,14351918195407746891782),(899,3959873558),(900,508960088569225245),(903,3252489),(904,3318025),(905,3350793),(906,20771155050723648655206415467477835782),(907,508960090515742797),(908,9224218816401341014189),(909,9777152703221035737092),(910,544994935452770340),(912,139101174030448),(913,1703885825068828578298268649308164),(914,3252501),(916,3350805),(918,3252503),(919,1121499673456222356),(920,3219739),(923,3984965149814021595204),(926,1139539910891774092),(929,6174711875),(931,69827176570987),(933,3252519),(936,53332488495121),(937,2150175605558407404426254113677318),(938,486445941139071012),(939,869292046472691846),(940,193140408490553001469529890820),(942,79),(943,207996898847158477818741964804),(944,1260140483612286810789112826616193675690033156),(945,3252549),(946,3318085),(947,1582191373794443236556237485244420),(949,5704433671),(950,50583239565331),(951,69825901371465),(953,14499618272979467206722),(954,436879402505281544),(955,1884262),(956,15053020595190753755202),(957,2271892346101135253292025345753104),(962,828761848849604761),(968,11419197076555677939049360733958707010131013451780),(969,95668115996806),(971,990909028023566470),(975,3691421734),(978,3691421718),(979,990909029164671124),(980,55617303037778584380014728),(981,14610384315710249123869),(985,8892235968219786322073),(995,58337570675921678262050950),(999,53332488216599),(1001,549497985189953586),(1004,14647012061241271173124),(1006,58337681405925716353351833),(1008,1736788),(1029,4612235519711112863829),(1031,1697253593662491852804),(1034,619042866131027395395489865862),(1036,20771479616322655426023469252228661254),(1050,16040943845),(1056,116558433640501),(1058,8523620443),(1067,17047486656),(1068,9335178522163913654445),(1084,1409068),(1094,982954919705794484848919207942),(1099,1474612),(1107,72542928685224993131077684),(1109,869294245496037524),(1113,32439284391977),(1124,4362444841),(1127,69827377766485),(1129,16175112236),(1130,30239925542947),(1132,1139511323186798761),(1139,1572928),(1140,1582191373794627735529869023584265),(1141,4464440855001540362265),(1142,7010587004609315938406),(1146,101167216934956),(1147,414377899526119462),(1149,1148520721666203798),(1151,1638472),(1152,15369666760),(1153,696327),(1156,508963389520060457),(1160,7971266780119782930207345771823140),(1162,30238717452308),(1164,436879402371063828),(1166,2031736),(1168,10469515289),(1170,69822587350208937536323718),(1175,14832672853),(1181,954858789118541908),(1184,16577388646),(1189,1107994371125469286),(1190,108863933456486),(1191,65288783422205408773832849),(1193,14499438109749160230916),(1202,86321931657268),(1208,62126769250321),(1209,136903761535060),(1216,7583834157),(1217,1080990369707925609),(1218,508960089374457885),(1219,6308683798),(1220,6510010399),(1221,4169432591651031146543),(1222,846776247694729369),(1225,8523224525002375504008),(1226,1121502422235496621),(1227,2271823009066154195719340926566406),(1228,76471310360148176395403288),(1229,15089733908562725355524),(1230,8389492795),(1231,59380608049219),(1232,815249400431583380),(1233,2150158270771006118228631549427716),(1235,3691421716),(1236,92919873732657),(1237,14647012050793696116740),(1239,140201826934967),(1240,828759099802067089),(1243,6510092313),(1244,3959857172),(1246,55528894382121),(1247,727940178934492593807220350984),(1251,1139511323186798745),(1252,29140413947945),(1253,563003286043754525),(1254,846776247090618516),(1256,959370086871089309),(1257,4464620998986635198472),(1258,68727664713757),(1259,3959873561),(1261,9335178530960543547549),(1263,69825498677280),(1264,1139545959749345458),(1265,756671265435557895),(1266,1121531561441165465),(1267,131945757745184),(1268,7969682573058819293249),(1271,116010826244244),(1272,8117540287062052610196),(1273,136903694680247),(1275,53332690051137),(1279,2150158270771006118235229424582662),(1280,10201030711),(1281,833265447134036008),(1282,5704687635),(1283,959370087072440473),(1284,129757741752521),(1286,1523770),(1289,106115422945461),(1291,1376296),(1293,7121222428107295891592),(1295,7121258459103539544200),(1296,1966192),(1298,68010047216041584393093256),(1299,990912329042010260),(1300,46732801359897),(1301,3959873574),(1302,900812293511520361),(1303,46732935602201),(1304,6789226074075802443912),(1306,869295345141883030),(1307,9335178522162772082732),(1308,74355727132375418508853392),(1311,118780356360881986638880774),(1313,30240126828564),(1315,1245208),(1318,8389361723),(1319,1876102),(1320,69827377799213),(1321,1139511872942653613),(1323,9408668240540568117401),(1324,103366442524693),(1326,5132016670342313305401236894490772),(1327,8523825249),(1328,16980582464),(1331,1277980),(1334,1835104),(1335,88521223381088),(1339,382836206641291283),(1340,68010047053911997807755400),(1341,1490998),(1343,12961311734124079252163651856108781572),(1344,1148522920890466438),(1347,436871705521192977),(1348,1582191373794258791636246970105860),(1352,4685981960860659884105),(1353,8892235973168326844569),(1355,463926291855884326),(1356,8389361715),(1357,68009493651589786521206920),(1358,37782658542155949037494313),(1359,8523595827),(1360,69822948196394),(1364,6308929558),(1366,4362215433),(1367,3837377681477190885412),(1368,8523849836),(1369,4169450606599229276177),(1370,4169450606599229415441),(1372,262472608284849956899566780422),(1373,3959857188),(1374,69826572509281),(1376,905324691983769753),(1377,905329639786094745),(1378,1085478024068276377),(1380,1318977),(1381,69822587350213885338714246),(1382,16980467941),(1383,1139531116543770772),(1384,68727664943205),(1386,9224241334949502181530),(1387,46732801245209),(1389,4169428086949006385193),(1391,3691397127),(1392,68727060521005),(1393,56628540227625),(1394,32439150157865),(1395,69827176570983),(1396,554002134774620196),(1397,4612172464368527310884),(1398,83418980732527781374738439),(1399,2080894),(1401,8670825501939333521581),(1402,7121298999747529670705),(1403,16980598910),(1404,382851052867067929),(1405,8117414157133615824917),(1406,69827377766429),(1408,12482682900),(1409,55531042054164),(1410,62126769381408),(1411,3837377677627759034388),(1412,3837377657284981891077),(1414,1121531560635859097),(1416,4362313753),(1417,14610298737421724516418),(1418,508960090381426720),(1419,4169432588350818648072),(1421,869298094323679401),(1422,6174711828),(1423,53330676416541),(1428,7859159753297432559769),(1429,35737148137504),(1430,9999654962),(1431,14462598659850004201478),(1432,56631627423782),(1433,3691397145),(1434,53332018634781),(1435,414377898519330836),(1436,454893802491289620),(1438,3691421732),(1441,9187383881097264046233),(1442,382835107532316680),(1443,8456634464),(1444,7969952814327645249689),(1445,116011094679700),(1446,7969952814327913685140),(1449,30240126844950),(1451,4169419053361002782728),(1452,102816485318804),(1454,869298094323605652),(1455,68727664812061),(1456,68725986779165),(1457,121506505031821),(1459,1121499673456353428),(1461,140203907670214),(1463,66497856833785376866992273),(1465,6510305350),(1466,68725651185684),(1469,8523849820),(1470,4169450606599229481008),(1471,62870636635070971071570060),(1472,123314344747336099095494722),(1473,68727060791341),(1474,5704826902),(1475,905324691513983129),(1476,67626139820100),(1477,68725651447876),(1479,4169419070954866581545),(1481,508960088569258009),(1483,1677885447),(1484,8523726907),(1485,14832099453),(1487,6174711876),(1488,55529028624425),(1489,8301940138067320078360),(1491,8523620411),(1494,69827176546401),(1495,56628540252201),(1496,56825859922511189674983568),(1498,96768365756455),(1499,572024230469492833),(1501,16980418604),(1504,1139539913710731452),(1505,106115490046133),(1507,4685981960310971211824),(1508,53332421550100),(1509,508965588745101348),(1512,119687825596956837415600194),(1513,5704802324),(1516,8855288435223476666396),(1517,69826572148783),(1518,69825498406943),(1521,8389353557),(1522,563017031214661709),(1525,563017031214604365),(1529,2150158272886626212480041504374800),(1530,16174817376),(1532,139101173956720),(1535,4362330137),(1538,468430990793293846),(1539,32439284260889),(1541,486447590608248900),(1543,68725181472797),(1544,499956736397221924),(1545,481942341511651369),(1547,17114734688),(1548,68727664812117),(1549,3984951634066867298345),(1551,554002134774620228),(1552,4612194980717128228937),(1553,959369537115234457),(1555,14499438109751106387972),(1557,9076622342513851834518),(1559,29140413816857),(1560,184665178854596613),(1562,7969930299079226622021),(1564,128654404575399),(1565,6510092319),(1568,7859258841836089974932),(1569,990910679572963476),(1571,1260133678297417632908114007417335278865612804),(1572,53332018438164),(1573,4169459609948582846505),(1574,6308683801),(1578,982954919263072627079889969158),(1579,62126769430560),(1581,6308929606),(1582,34156213156237184223019041),(1583,508960090515644448),(1584,106115154485421),(1585,534854480019477860843445330018),(1586,499958389087551538),(1588,10256632915856673923093),(1590,2576145827663652890332513010057222),(1592,8389533803),(1594,4169419053361002782758),(1595,3984965149812410720297),(1596,486445941139087396),(1600,6789090952341407989793),(1601,53330676359185),(1604,35737819324457),(1605,119688268377364150849486914),(1606,563003283292266521),(1607,8389402715),(1608,869295894763479206),(1611,382819713698390024),(1612,118780098020886115820675078),(1613,973046562987099060803037364230),(1614,136904701427878),(1615,463917495762739225),(1617,15973802119),(1618,463910897484898329),(1620,119989614136321548591611908),(1621,3691421721),(1623,8389484589),(1624,8254840857),(1625,508966138500227081),(1626,869290396399935622),(1627,1085473625216458918),(1629,468429891147571236),(1632,68725651185700),(1633,68726724927524),(1634,68726255165485),(1635,18777556473198315224145453590945931270),(1636,4464598510128509558804),(1638,8389484645),(1639,454892702174224403),(1640,959366238379024541),(1643,68725181227028),(1645,103915996815404),(1647,16711688304),(1648,16711024704),(1651,990910679573217414),(1655,1139515171880214682),(1656,12483289185),(1658,17114800224),(1660,16711688318),(1661,69827377897575),(1664,74355948497810652570804376),(1667,508963389520125997),(1669,8523620422),(1671,119688268377361402070417474),(1672,1605732),(1673,12148170810),(1674,15369568341),(1675,572019281996030025),(1677,9076640358562769789097),(1678,572025879736918108),(1679,9076667381809868628134),(1681,3837377684774920298501),(1683,6936791021106028027926),(1687,99516339626068),(1688,139104126631980),(1689,32439150026777),(1690,12148170806),(1692,102816485318677),(1693,119988322805682997972582406),(1694,68726725288013),(1695,68726255525965),(1696,117110539198621),(1699,103366240927802),(1700,436871705521209361),(1701,8117526766917590098068),(1703,50583239335955),(1704,3837377677625947004933),(1705,3984965149811403989012),(1707,846779546632364180),(1711,8523849825),(1717,68726725288021),(1719,30239120105491),(1720,8117414157133011845148),(1724,3837143469554602901512),(1725,56628540153878),(1726,563005484933226569),(1727,563005485268770889),(1732,846777347407552660),(1733,117108257234972),(1734,100617461899412),(1736,454914145604223049),(1737,17614096554156082120614530692296097798),(1738,1139540462862295213),(1741,58337681405931214381228185),(1743,68727060668445),(1746,56631157735497),(1747,4169459613798484222000),(1749,62128917061649),(1751,1121523315103834265),(1753,139103053717532),(1754,139104127590444),(1755,4169450604950028886052),(1758,93546062451159088094922321490890741462446933677228036),(1759,16980582526),(1760,9224480051020600803506),(1761,5071211538142560840257239738966194),(1763,16845856894),(1765,104465954168967),(1766,9335178527112722489501),(1769,55529297059881),(1774,121510330073116),(1778,5172559199072495879951453772742790),(1783,7583834159),(1785,524947030216845904905967476884),(1803,55528894308372),(1814,86321931657300),(1817,10469777473),(1829,770055),(1830,900805694293860380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d2117c1a10b41 0x171c16086ab0456 0x188418f824d0362 0xa8434387d10fb6) (w 0x11bc5f186ad09de 0x357c3f284af0fc2 0x8bc082810d012e 0x1a1c014802b02a6)) (q (w 0x844170836f0ffa 0x1efc3e1802d0056 0x1fe402387cb010a 0x1b143fa404780b6) (w 0x38ca09acaef008e 0x11c3e1831901a6 0x34e09a867911ce 0x34c6158dd30f7d))) (q (q (w 0x16c3e1802d0056 0xc943db413583ea 0xc3d782f902a7 0x14446e641b18f86) (w 0x2c7c0df8a6710f2 0x30ac3df82a10576 0x4d413c87e901a6 0x1f0c016802b03ea)) (q (w 0x6c449d869300b6 0x11c57786c70fe2 0x1ac038806f11ce 0x1c0424a87e881a7) (w 0x14445ff8abb1b9a 0x26c1c88a6704d2 0x25c40c28879014e 0x291c1508b93057a)))) (q (q (q (w 0x1edc09c82f90f7e 0x1fc40d8893b01a6 0x1f443ed801f0d8e 0x1f0c038806f00d6) (w 0x2bbc34988e700b6 0x1b243f240d3808e 0x11c57780d3026b 0x291c0c2813481a7)) (q (w 0xac43df811f071a 0xac57780d305ce 0x11c02d87c3005a 0x89c04540d391ce) (w 0xaf4550838b1576 0x22e34687d1003e 0xbac14e82b10f7e 0x239c06986b50706))) (q (q (w 0x1c4037802d0056 0x34e02d831b0f86 0x47e17b8a29148d 0x16c1508a290fc1) (w 0x4d606980850f7e 0x41409cc19714cd 0x1ebc15e8097016a 0x1f8408f8029026a)) (q (w 0x2143df805b0542 0x47e3e1802b01a6 0x2b9c234858f0fd9 0x41408684930d66) (w 0xbc01680290056 0x276c234858e826b 0x30bc5738a670fda 0xe6c3f88135148e))))) (q (q (q (q (w 0xb8433386e1072a 0xbc016802b05ce 0xa243f441358f7e 0xaec57281c710f2) (w 0x144415082bd012e 0x291c6178a6706ae 0x4d417a82f70f6e 0xa8402387c3023e)) (q (w 0x1a3406980850f7e 0x183c20d408580b6 0x2bbc3658046823f 0x1ae2023c08501a6) (w 0x1b8453687f10a4e 0x19d43fe868d0dc6 0x21602d87c3008e 0x1ff404285a10ff1))) (q (q (w 0x2163e180470cea 0x1ff402d868d0359 0x1fc43e180470cea 0x22a042c0850dd6) (w 0x16c04288e70542 0x1f0c02386750ffa 0x299c25688788117 0xc58888c91276)) (q (w 0xbc41778a470f6e 0x239c035808b0f7e 0x1bc04283831b96 0x16c18d80470cea) (w 0x1fb2023c7c300e2 0xc141ba405b9946 0x269c3df40858186 0xc4c4d483908117)))) (q (q (q (w 0xb3c016819711ce 0x41c0b483750cf2 0x11c014802b012e 0x46c2e6812c81a7) (w 0x2d8427687ab0a52 0x1ccc36587f91396 0x1edc4e4826b10f2 0x136c185839d0742)) (q (w 0x34c53381a3013e 0x1ac3e887db003e 0x1efc14f8a6d00de 0x41c0b48375008e) (w 0xaf4014802b012e 0x34e02387bf053e 0x14345b1873d0835 0x17f408f411b80d6))) (q (q (w 0x11a08dc11b1b2a 0xe94083411f934e 0xac08f809706ea 0x1efc069803b0052) (w 0x47e59587ba81a7 0x1edc24b866919a2 0x10fc689818a825b 0x106c31887770bda)) (q (w 0x4f42808131023e 0xec0d1812d0a1e 0x1edc180816911ce 0x30c0428375020e) (w 0xb4014802b01a6 0x1c4037806b005e 0x1b1c3f84085808e 0x344c2a687f9160a)))))) (q (q (q (q (q (w 0x1edc47383590596 0xae44b28375060a 0xdd418287b7023e 0x1ac0b481a312ca) (w 0xae404287e100de 0x34e53688e70076 0x259408fcc4914cd 0xac0698107012e)) (q (w 0x2143f08a6d0052 0x25c08f40d38572 0xc040868375032e 0x29b4014802b01a6) (w 0x239a069c0850fc2 0x299c0cb812d871a 0x2143f08a6d09ce 0x31943a9413182d2))) (q (q (w 0x1ddc3dd815d0b02 0x1fa43f88b6b0ae6 0xf0458a83e907ca 0xeec20e83f90fae) (w 0xec2378b9f0a46 0x113c533819711ce 0x14fc2a180b7016a 0x5a4098876d163a)) (q (w 0xa43e887db003e 0x1efc14f8a6d005e 0x11c04287e101a6 0x88c120841a810b) (w 0x2f0409b85030c1a 0x18940df87e910f2 0x4c602380710f6e 0x1efc0428377020d)))) (q (q (q (w 0x11c014802b01a6 0x34e2d98720810b 0x4d606a817101d9 0x35c0768537130d) (w 0xd4c43c415d808e 0x106c2fe805c8317 0x1b2c3fc405d887a 0xc27287cb035b)) (q (w 0xda43e541b194da 0x4843fc838d19de 0x2f4513812509da 0x1b0439381b11276) (w 0x1efc21f80f10022 0xaac153853715de 0x31342da8cab0552 0x1ac3e8801f1666))) (q (q (w 0x35c26a807100de 0x5745368097008e 0x2f60428a4714da 0x125a0aeca991665) (w 0x22ac43c41b19696 0xb2c5268d128423 0x88e05e86cb0ff2 0x28343fc8b6114cd)) (q (w 0x8ae19c8351069e 0x8ac11185b50ff9 0x214523804714da 0x18542bf805a8447) (w 0x2ac14d405b975a 0x88c65587be845f 0x21452380470f96 0xe441238b2e8447))))) (q (q (q (q (w 0x4403e82d712a6 0x262407680f10a86 0x7c06b8223030a 0x291c53687d10fb6) (w 0x88e05e8047010a 0x8e604b808b008d 0x246458e8d2f14cd 0x29b411c8097008e)) (q (w 0x88c05e8085148e 0x194c02d82d4810b 0x149c25484a50cb6 0x1fb202dc04701ae) (w 0xbc01680bd88ea 0x1f2c1158b5c8447 0x3b452181850f7e 0x4602380110026))) (q (q (w 0x2cca009c5a50c89 0x23a211cc0470cb6 0x90602387d10fb6 0x78e02381e30445) (w 0x2343e584ed0359 0x2ab403e87270a86 0x4440786c10306 0xaac12087b703c6)) (q (w 0xb5c32a86590552 0x1f4400f8b331956 0x14a402d8aef08fa 0x2142608239094a) (w 0x11c52380d70cf2 0x574023401194da 0x1f2c36587f90a6e 0x440788aef030a)))) (q (q (q (w 0x16c06b8239094a 0x460238a6d148e 0x24645338d2f0115 0x130423e8011012e) (w 0x291c0428a6d0cf2 0xbfc2fa4011808e 0x30c18082cc80b7 0x1f6536822b0022)) (q (w 0xd7450680910ff1 0xe340bf8a670686 0x29b447387d10fb6 0x191a045c04700fa) (w 0x2362e6845704f2 0x1a4c36386b30fe2 0x24418b87f91bba 0x11c47387d10fb6))) (q (q (w 0x1f5c3db8a2d1a8e 0xec06180850966 0x22c03e8a6d0022 0x44061808b139a) (w 0xaf42be82ba80fb 0xa7c3e887db003e 0x1efc045c8e71312 0x576536804700fa)) (q (w 0x1f443ed801f09e9 0x1fb45b587f0830b 0x1e444d182fb1b3e 0xbc3e887db003e) (w 0x1ab43418afd15de 0x27c27686b1030a 0xaec15e801709c2 0x32420d6c047053e))))))) (q (q (q (q (q (q (w 0x6b40da87b70616 0x27c358818510f2 0x29b401684ed09c2 0x21400884b30fae) (w 0xaf415d801702ba 0x11c03e87bf053e 0x1fc430a8da6813f 0x2bbc3398b6b0b12)) (q (w 0xb5425281f70a4e 0x1fb4391808f0112 0x1edc51682fb036a 0x299c0cb87a90616) (w 0xaec04b8017013e 0xa43e8801f057a 0xb3c037802f005a 0x1f5c23e80e514da))) (q (q (w 0xa7c04280110966 0x574023807d0f7e 0x276c16f805c802f 0x50c5d384b7087e) (w 0x1b2c288863b0ffa 0x1bc03580c1032e 0x4dc1eb405d80e2 0x46c20784ff159e)) (q (w 0x28345d3861e813f 0xc2c107409f813e 0x27c3dd89c90f6e 0x29b40168029024a) (w 0x57404280110966 0xaf404b80170ff2 0x11c03e87bf053e 0x299c1ab805c80fb)))) (q (q (q (w 0x57400b87f900fa 0x106a00bc01114da 0xfd202ec60b159a 0x149c29187030d22) (w 0x11c3e887db003e 0x2a2413081fc80fb 0x14fc09980db0312 0x181c0e5807d1552)) (q (w 0x28c02e87e91826 0x10fc52182df016e 0x1edc0698ae5037e 0x4145d8830b096e) (w 0x1f443ed801f0056 0x1c4037806b0052 0x1a943f080e514da 0xd5c0088197070e))) (q (q (w 0x1eec023801714ce 0x1354107813080fb 0x25c0808b1d1486 0x44016802900fa) (w 0x21453383570fc2 0x33c203ec047002e 0x1b2c02e87fd0d32 0x286a02ec3570a06)) (q (w 0x1eda042c02d0052 0x1743f480851742 0x11c533801114da 0xc04082405d80fa) (w 0xa401587bf12ca 0x4402e807d832e 0x4a415d405d94ce 0xc143df829f057a))))) (q (q (q (q (w 0x239c3e887db003e 0xac082804714da 0x252a04fc0110052 0xb2c14e866315c6) (w 0x27c3db831306ba 0xb4014802b020a 0xb3c33c8011005e 0x239c5338ac9008e)) (q (w 0xddc023405d80ba 0x299c02e801112ca 0x22e045804680bb 0x344c00889650595) (w 0x10fc04587bf0686 0x5c3f08a6d0a9a 0x1ac038805d0ff2 0x2e2a045ca6700de))) (q (q (w 0x34ec3db409f89ca 0x109443c8b13010a 0x1ac415d80eb0d06 0x59460c8b8b17c6) (w 0xa7c3e887db003e 0x1fe427280470eda 0x22c03e8a6d00ba 0x5c3f0801114ce)) (q (w 0x17418b88e680bb 0x296458e408594da 0xc0400b87e109ce 0x29b4042822b0022) (w 0x134c3df401180ba 0x1f8402e80470022 0x9dc1104011802e 0x335c11040178022)))) (q (q (q (w 0xac1808105012e 0x1ebc00881a10052 0x20d42c54017802e 0x327c1e087ed0fd2) (w 0x176023802f005a 0x1f5c1fd854907f9 0x85c5cf83bb00ba 0x44017802909aa)) (q (w 0x5c533807d148e 0x2d6443c405d8572 0x186430e83ec810b 0x11c05887d10fb6) (w 0x14b423784a70fe2 0x1bac3f88beb0826 0x35c37187f90d02 0x11c15c807d148e))) (q (q (w 0x22e008801714ce 0x1edc2188afb0c05 0x130c2a78b1b0892 0x344c375808b07c6) (w 0x11f433c806b0e0e 0x1742098521033a 0xae403e8a4701ae 0x4400b8a67008e)) (q (w 0x5c36b8aee802f 0x17c454d40178022 0x1763d780290056 0x1fc45c584611869) (w 0x174533816d09e6 0x1f443ed801f0972 0xc3d7802f0052 0x26340ef87b680bb)))))) (q (q (q (q (q (w 0x1a0c1e083bd0812 0x344c5c58be30d62 0x303c0b689d509e6 0x1ebc3e887db003e) (w 0x4402e87d70006 0x4402e8d1480fb 0x1a5405e408b91ce 0xbc016808b0fd2)) (q (w 0xc143db805d0fae 0xac0088199020a 0x1f453385f10052 0x239c00187af008e) (w 0x51a03ecaef002e 0x1f4352800308fa 0x2bba03ec01711ce 0x1f43fc80110d92))) (q (q (w 0x11f400b88e70c7a 0x1edc1828208802f 0x1eec1c588c904be 0x1f6016802906b6) (w 0x10240ef89a10f6d 0x2e7c35883c1077a 0x13cc6898683012e 0x303c0b689d519ae)) (q (w 0x2f8c3e887db003e 0x1f43fc805d0fae 0x4400b80030f5e 0xc1446487b680bb) (w 0x6641ac81050f76 0x1ebc02e8a670be2 0x44014802b0006 0x303c533405d802e)))) (q (q (q (w 0xd3c50687f900fb 0x1743e5833906a2 0x2ccc5234017802e 0x684180844480bb) (w 0x5c49d805d0117 0x44035807100de 0x17602382a70052 0x180c01e812b01e1)) (q (w 0x5ac65b87d70f6e 0x178c2f387f10fd2 0x291c06b802f005a 0x1bc00b893b0116) (w 0xa4008806b00e2 0x35ec01940b1808e 0x1f6c00f8b59012e 0x22c52380d70fa2))) (q (q (w 0x1c403780171276 0x1edc023801100d6 0x21e4014802d143e 0x10fc35686ab0162) (w 0x1bc035807100ba 0x22c5238cb114ce 0x1c403780171276 0x11c014801100d6)) (q (w 0x350421f40338f96 0x1bc00b893b0066 0x291c4eb806b00e2 0x5c49d87cb0116) (w 0x44035807100de 0x1f2c11080470052 0x5dc69340338022 0x274449d405d94ce))))) (q (q (q (q (w 0x174035807100de 0x11c06b89d71a26 0x248202ec0170066 0x275c21f805d0686) (w 0xcc035807100de 0x30c4f4405d808e 0xcc02e87af095e 0xa401580171276)) (q (w 0x44038806f00d6 0x5a40d0812c802f 0xaf42578097020e 0xa40158d330f5e) (w 0x5c3df829f0022 0xac53c4033808e 0x11c500805d8052 0x44506803314ce))) (q (q (w 0x12bc6558a468067 0x11c00b87bf0022 0x22c1bb80328117 0xce02380170f7e) (w 0x11c00b83770f7d 0x186c30f87f88117 0xc2c3db8ae508fe 0x59415d87af020a)) (q (w 0x7c0158a2f057a 0xa7c01487d10fb6 0x283402380170f7e 0x440ce80330fc2) (w 0x5341c6408b8116 0x2aec4dc857d0f4a 0x1efc3e887db003e 0x2c65068047002e)))) (q (q (q (w 0x1f2c04584d314cd 0x1efc01987e10162 0x2892019c047002e 0x29c49d87af095e) (w 0x1ac014802b016a 0x22e04b807100de 0x11a02ec4af00b9 0x299c02e8a471956)) (q (w 0xa7c15e80970116 0x4400b87bf008e 0x1ec589405d8f96 0x29743fc8be318e2) (w 0x1f843e887db0fe2 0x1fa443c8df30ae6 0x1edc5d089c91a76 0x1ebc5d181050616))) (q (q (w 0x1743f08a2f140a 0x22c533819d067a 0xac15e82bb012e 0x4401487d1003e) (w 0x11c00b87bf053e 0x174a008c7cb0066 0x1efc3e887db003e 0x460088047002e)) (q (w 0x5e00886cd0fe9 0x12f400fc003148d 0x32743f640338fc2 0xbc0168c9c80bb) (w 0x3382045c0110fea 0x1fd400b87fd009e 0x172058c6350022 0x1fd4017802d0b46)))))))) (q (q (q (q (q (q (q (w 0x7842fb405d8022 0x345c53640b5808e 0x1fd4014802b0dfa 0x52a05ec7fd0022) (w 0xb42c58777016a 0x104422687fd005e 0x1b4405887f100e2 0x21e205ac0110fea)) (q (w 0x1b443fa40d3932a 0xc9447340db8022 0x2c605887f1016a 0x2d6008821b0fe9) (w 0x1fd405a86e90f95 0xc3417940b58022 0x443fa80b10f6e 0x1fd4186820e81d7))) (q (q (w 0xb601680290022 0x12c401941018f6e 0x1ac017802907fe 0x2bba019c0110fea) (w 0x4408dc04f0a12 0x1fd418882f28253 0x4a43d7812b8022 0x1edc075812d91ce)) (q (w 0x2f43bb40b18162 0x1ff457e87f8817b 0x1fd453686d107ee 0x1c243f840eb8022) (w 0x3ac473803b002e 0x12d424e80c114ce 0x10d421c80110fea 0x4ac3db8a6d0162)))) (q (q (q (w 0x1fc404680b081d7 0x13c577805d002e 0xfe200bc01111ce 0x1fd40178029097a) (w 0x2c421784350022 0x1fa42728d9080bb 0x2c430286010ff2 0x36c0f880bc811b)) (q (w 0x5c237808d0fe2 0x3ac3f0805d0fae 0xbc3d7812b0f6e 0x443fa8047059e) (w 0x3294080401794da 0x5c023808b0eee 0x17409488e680bb 0xfec3eb4017802e))) (q (q (w 0x10d40178029002e 0x5e05a80b1085e 0x1dda02ec9930eed 0x15ec4c1408d8c5e) (w 0x2f62c387768163 0x1dda06dc5890eed 0x19bc3bb40eb8b16 0x4a633987768203)) (q (w 0x1dda095cacb0eed 0x36bc3bb413184b2 0x4de49287768267 0x1dda0a1c2190eed) (w 0x15143bb41478b2e 0x5362bd81f28297 0x1fd2045c08b0eed 0x36d42bc415d8022))))) (q (q (q (q (w 0x2bbc366803282d7 0x2d40ae8011009e 0x61605a851e82db 0x61425e85b5148d) (w 0x239c36886e715de 0x29b40ae804702da 0x17345484047816a 0x308428e808b0ade)) (q (w 0x2d4536838719c2 0x1b4457786dd001e 0x345c045416d82ba 0x6160b48b148117) (w 0x29b4014802b020e 0x1345364107816a 0x412026c00f016a 0x134083867b030a))) (q (q (w 0x3c51084e508de 0x2bbc52386c50d9a 0x5b4473804f0006 0x24ec02388ff07aa) (w 0x1bc03580290056 0x57400b801100e2 0x2bba00bc0b514da 0x54c47386d10116)) (q (w 0xae0ae80b514da 0x1b34023c04f15dd 0x5740088a2119c2 0xcc473402b8056) (w 0x2d457786d10d9a 0xce0ae802b11fe 0xbc01486e707fd 0xac47f84b100d6)))) (q (q (q (w 0x239c05a801702ba 0x460088033009e 0x46008802d025a 0x1ab42f2846309ed) (w 0x1b7c00786811562 0x15442c086231622 0xc3ae83ab07b6 0x7ba00bc5ab0a66)) (q (w 0x189a014c3db0b3e 0x4404b80a71bba 0xb613786428057 0x195c4f081c51281) (w 0x23fc2d88cab14f6 0x1b242558a2115de 0x339c37b8a6d0dbe 0xc3f083b91bba))) (q (q (w 0xbe00886a511ce 0xba019c9af079d 0x2c0444b88e71622 0x239c00187e10056) (w 0x1b2c015c8970d4a 0x34bc490402f860e 0x1f84035c627009b 0xbc36588e70006)) (q (w 0x14141e1402f8022 0xca037c533095e 0x225c50680970772 0xc3f08011018a) (w 0x245453d4033948e 0xcc5338177135e 0x25c57783b9141a 0x2532019c011148e)))))) (q (q (q (q (q (w 0x385c5108a17002e 0x15dc47f851d15a2 0x25c4db8a6d0956 0x29ec26a83c30c4e) (w 0x2ac465585cd16f6 0xed420a8417076e 0x1a0400187e1081a 0x135403540178022)) (q (w 0x225c00187e116f6 0x5e0078011002e 0x1412035c0030099 0x1ac3138071936e) (w 0x5c00187e10056 0x2bba00bc011070e 0x1f8400b8071005e 0x2d640b7402b8006))) (q (q (w 0x28341dc89af001e 0x2e846de402f8022 0x17342bb851d0bce 0x1ac405586830d0a) (w 0x2dd459e86290d5a 0x135453d802f112e 0xeac1da8627135e 0x1f841dc875d0b92)) (q (w 0xac0078aef0006 0xca017c011141a 0x189c07280971372 0x135400187e1002e) (w 0xba019c11b0022 0x5c5ba8097149a 0xba019c0330236 0xc3f0862702ce)))) (q (q (q (w 0xc0268011002e 0x5e08d8033112e 0x3c33c804f1b7d 0xac48e402f802e) (w 0x5e00b800f005e 0x144031855d0c7d 0x105420b806f0fc2 0x1ad401d840d076a)) (q (w 0x441c38017148e 0x377471686268057 0xbe008847d14ce 0x1e4a019c4ed0d61) (w 0x441b3403b8022 0x18e0088286809b 0x2a02035c0110829 0x441b5406f8022))) (q (q (w 0x22e00880c880e3 0x1032055c0110509 0x443e340b58022 0x41e00883b88193) (w 0xed208dc011082d 0x443cb412d8022 0x576008875682a7 0x32d2095c0110255)) (q (w 0x4467341678022 0x1d6008807482db 0x4da0b7c0110701 0x440c941378022) (w 0x6160088de482ef 0x20520c4c0110c4d 0x4452741938022 0x51600881448333))))) (q (q (q (q (w 0x1b6a07dc01101f5 0x15fc07540118022 0xa5c5bf40eb87b2 0x68606f803a833b) (w 0x6b617c81ed170d 0xea4198811d02dd 0x5bc06f82e0836b 0x13c20dfc30b0732)) (q (w 0x11403841c583b2 0x3e209bc1370286 0xc2c0bb8a3503d6 0x136026833081f3) (w 0x2b3a0a1c9b100e1 0x7b410541df812e 0x78e1848a0683c3 0x57411a811d0289))) (q (q (w 0x67c09540c98192 0x5160cf894e8257 0x10741e5855908b9 0x7ce096849883e3) (w 0x364a104c9411a3d 0x2cf45f1807b18e2 0x71c661420f940a 0xd3416342178bb6)) (q (w 0x102210cc2ed0562 0x5c473421b8c9a 0x297a111ca470443 0x8ae05382bd0caa) (w 0x21aa11ac10702d9 0x8e64b488e11ba6 0x90636286dd0b29 0x96636386df10ad)))) (q (q (q (w 0x29b2130c6e314d9 0x1ba4536426b8dae 0xa163648a6c84ef 0x29b2143c4bb14d9) (w 0x141c5364289895e 0xae625c8a6c8537 0x1bd2160c53308cd 0x14cc26242c78a66)) (q (w 0xb5e299851485ab 0x146a16dc5330a2d 0x14cc0d142df8a66 0xb8629984be8347) (w 0x1bb2173c5330ddd 0x14cc37842eb8a66 0x966370825885db 0x5120cec19f0339))) (q (q (w 0x177c30441458616 0xbbe012848e833f 0x932179c75d0921 0x4b424e424d8d1a) (w 0x239c05f801e85f7 0xc1e01588e6803f 0xafa186c04f11cd 0x1d743ac4313815e)) (q (w 0xc6e3ae87668633 0x29fa18fc75d1031 0x1d7438043278eba 0xce63ae8b12866b) (w 0x1a21a1c75d0e09 0x1d7459740698eba 0x9763ae825c8697 0x1dca1a8c75d0ef1))))))) (q (q (q (q (q (q (w 0x1d7438143578eba 0xd763ae86f886b7 0x221b3c75d1221 0x1d744ff40098eba) (w 0xdd63ae876086d7 0x1521bbc75d188d 0x1d7454440558eba 0xe0e3ae8c8a8703)) (q (w 0x343a1c4c75d1701 0x1d7413f43958eba 0xe6e3ae8cc684ff 0xba212dc75d04b5) (w 0x1d7438a42e98eba 0xe863ae8752873b 0x2921d2c75d132d 0x1d744d140a58eba))) (q (q (w 0x72e3ae81ca876b 0x1dea114c75d0451 0x1d742cd43b98eba 0xf0e3ae8bd0877b) (w 0x1a2a136c75d04d9 0x1d7404843cf8eba 0xf463ae86968123 0x174a1eac75d0dc9)) (q (w 0x1d7410743d98eba 0x86e3ae821a841f 0x77a1f2c75d09a1 0x1c6c02141df8776) (w 0xfb63b1833887d3 0xa1c33e43f18796 0x23c15e42878cda 0x12542b082a50cba)))) (q (q (q (w 0xe3403f8228811f 0x179c38e407f8716 0x13ec1ae87828453 0x1aa43288db686bb) (w 0x34bc06343f58bb6 0x541f581f087ef 0x80c2b686471966 0x16942ef81c304de)) (q (w 0x44c08a83b483e3 0xf2c3b287a08227 0x115c22980150c5a 0x80c6088c130ada) (w 0x177c0f886470c86 0x2b6c13781c30b4a 0x7c61588a56822b 0x86a06dc1d901b5))) (q (q (w 0x1a0c21282bb07aa 0x1ab45c586b11532 0xb0a10dca0517c6 0x1ac200dc01b0032) (w 0x366c070426f8bce 0x24da1f5c36315aa 0x325c1c043f98096 0x99c13d81dd0636)) (q (w 0xfee3ba820303fe 0xd2a1fec0390b7d 0x6dc133831b1936 0x35443ba83fb0402) (w 0xef2100c5a907fa 0x3a45e48273026a 0x8042d481fb1796 0x191c02f864283f7))))) (q (q (q (q (w 0x3a45e4405f86ea 0x35bc10083fd00be 0x35440fd81fd036e 0xf1c1da405f8b52) (w 0x1aa432885670846 0x6ca074c58d09be 0xba40db82a903ba 0x122c21141b39356)) (q (w 0x23520fdc0b30792 0xce41da81b3035e 0x3a62c680e90bca 0x6be17a81ed0411) (w 0xaec65d8c5507c9 0x14f20d9ccc30baa 0x76407540818102 0x194c30a82d10946))) (q (q (w 0x149c52f86bf153e 0x8060618a4681d7 0x43e02584b3021d 0x14fa104c4fb0a7d) (w 0x87443c40818102 0x2f61db80bc843b 0x205a154c2990751 0x91c1d242e98a62)) (q (w 0xfee14482fa874b 0xe2c13882630669 0x30ec0dc89ab04c7 0x53c57b43fd9576) (w 0x86a0a7c00308fa 0x23c1c1421b89ca 0x13a435585d50366 0x4da0d9c6ad0b56)))) (q (q (q (w 0x23fc27c813785f2 0xd4c30943838096 0x2d7c28e8a670aee 0x1b2c007868715a2) (w 0x28841c18aef04d6 0x283405a811b025a 0x1c407c83a9056a 0x2bba022c2f9008a)) (q (w 0x1b545fa80f98ede 0x12c47f8137008a 0x1141028074808b 0x341c28e40458cc6) (w 0xa64510889710f2 0x4dc0968575051a 0xa449a40758562 0x84a14cc97712fa))) (q (q (w 0x11617c804500ea 0x255c4aa8cfb12a1 0x19e40eb82eb0512 0x3e607c88fe80eb) (w 0x24c449685f7126d 0x75c07c81368707 0xffe14482f9008a 0xb845fa826100e9)) (q (w 0xbe433c813707fe 0x3f410943ff808a 0xffe17c839f07fe 0xd5c5c28789080d) (w 0xb141ed807b18e2 0xb165f189791246 0x4dc014c0291441 0x4dc14c82c50803)))))) (q (q (q (q (q (w 0x2ac41a980348533 0x1ab40f784f31c9a 0x24dc49a85990d02 0x2fd413082991262) (w 0xffc23e82e104d6 0xe7c56181370cf2 0x149c0ad8a20806b 0xcac058415b95de)) (q (w 0xbac09b815b0b32 0x6fc1bf81d90cf2 0x2a4c0228ac3052e 0x50c1d441ef85f2) (w 0xd407d82f90287 0xa5c1bf80f88533 0x11409b81ef0532 0x2c0c200896a81f3))) (q (q (w 0x25c48081370706 0x764102810500ea 0xbe40b781bf01be 0x9ac07d8045026e) (w 0x98414482b917ea 0xbe401a814301f2 0x19c448e403581f6 0x11417c803505ca)) (q (w 0x1d60b78212806b 0xbe401a80df01fa 0x1c41cc89b0806b 0x98201ac2f9006a) (w 0x6fc10540f98ede 0x68408440fb85f2 0x3f60bb82f9028a 0x4dc3b78bf50051)))) (q (q (q (w 0xbe4086804b11fe 0xd407d81eb02ee 0x37c07b80748053 0x3f417c802900eb) (w 0xa601a80fb03d6 0x37e1ed859f1809 0x37c06681d715dd 0x3ec0ec804505f2)) (q (w 0x43206fc029026e 0x1d417c81d707f2 0x5dc02282f901be 0xd407d81eb01fa) (w 0x27cc17540298052 0xd601a82f90c6a 0xa401a8cdf1239 0x11636e891c806b))) (q (q (w 0x247201ac029006a 0xd6014803504ee 0xa401a86d11239 0xd60af88488053) (w 0xc8a03acc810a7d 0x1aca06fc31d0caa 0x7c457740f7886a 0x30c1c940fb85e2)) (q (w 0x211a07dc0fb1b1a 0x6c19b40fd8496 0x32ec63c82a3054a 0x93c0f2401b8576) (w 0x9fa082c5810b0a 0x94c1f541098106 0x43636c83a702ce 0x42632181090c81))))) (q (q (q (q (w 0x4de34186850671 0x9fa0a1c3ed0799 0x6ca0a2c6410492 0xc028415f8d0e) (w 0x2e40d28aba80a3 0x121c00c80891356 0xcd4392846f090a 0x2e600187510f9e)) (q (w 0x59e0618305021d 0xf2c00c801501e5 0x54429581568343 0x4444e940d581aa) (w 0x5460c383968223 0x1bec51f848d1485 0x1bc1c241578eda 0x1dc13e818708b6))) (q (q (w 0x75e2e185c0837f 0x1aaa041c0830771 0x7962ed85a5183e 0x3520f5c1791629) (w 0x2bc66440d582e2 0x98447341ef8736 0x816288818883e3 0xf8c08382d502d9)) (q (w 0x1b7406081f10a22 0x41c24d41f191ce 0x7c60f882048427 0x4341b182b50369) (w 0x7c43f0410d85ea 0x7c613a8ab2836b 0x41401f87110e99 0x11cc23883b4840b)))) (q (q (q (w 0x16e42b5424b890a 0xe3a129c5510b56 0x15213ac35104b6 0x1564c48391030e) (w 0x11dc0eb8093094d 0x8c40dd805505de 0x9d42eb85c50e3a 0xf141df83ad01ce)) (q (w 0x16041278b7304a6 0x16ac598855107b6 0x129c0aa8da480ab 0xbbc3a6847700d2) (w 0x160412780e7020a 0x11dc0eb406987b6 0xe841a586fb184e 0x2dcc07380691312))) (q (q (w 0x1a61ed8581049e 0x2ae43c3825b0411 0x1c742eb835b06a2 0x1541388069034a) (w 0xefc1e083ad01ce 0x93c5b98253078a 0x2cc42a883db0b02 0x342c31540558b56)) (q (w 0x152034c3570f3a 0xeb421980691826 0x93c5b98253077e 0x2cc42a883db0b02) (w 0x2dcc127839d0b56 0x39c1ed8b310b02 0xefc1d685510b56 0x61c1a5405584a6))))))))) (q (q (q (q (q (q (q (q (w 0x131c2a0406982e6 0xc5c02a40938a86 0x4161a2814c80ab 0x133c1d481590241) (w 0xad41b18ad5021a 0x4861e9828d05ea 0x2474058815b04c1 0x76436586dd035e)) (q (w 0xd8c34c8ad501c2 0x2c6370802905ea 0x229c07c822b1021 0x7ac49b40f98dc2) (w 0xd407c882517f2 0x2f0426a82db1412 0x30e420884190bf2 0x43407080b10242))) (q (q (w 0x1b8408286d915aa 0xa41b181af0d32 0xd613082f50d96 0xcba058c35510f1) (w 0xcec43c40e186f6 0x416149887881f3 0x1afa086c4e917c9 0x159447586390856)) (q (w 0x16cc22b803d07e6 0xe8201ec5dd0b9e 0x35ac2f585d9191e 0x5362d88b7c8243) (w 0x55605a806b05ad 0x1ae05a806b05bd 0xd2433d812d1699 0x1ac23e8359018a)))) (q (q (q (w 0x66428e406b90f2 0x17441de8632818b 0x109400c814282b3 0x1ac45c5843b0d06) (w 0x19020a1cbe30d5a 0x11ea0adc6470492 0x6a0c3c3c71712 0x6be2c98055039a)) (q (w 0xcd203fc2a700fd 0x36ac61d838b04d2 0xd619f803483d7 0x1041a58d7916ad) (w 0x2dc19942098e1a 0x66428c851c8463 0x92634487468333 0x2ea11dc23b10f1))) (q (q (w 0x93c3cf42538e52 0x74e1a981d284b7 0x80a138cc6110f1 0x150c034804104ca) (w 0x15941e483570e1e 0x320c5f183e50772 0x61c6bf86b11716 0x3a213ac4e50b1a)) (q (w 0x7ec66b80a117c6 0xa4e1a6887881d3 0x21e214bc34710f1 0xa3c43c42918522) (w 0xa661a08878851f 0x21e2121c24310f1 0x16443c423d847a 0xa36146887880b3))))) (q (q (q (q (w 0x21e215cc35f10f1 0x87c43c42c58bfa 0xa5614a8878843f 0x21e202bc05710f1) (w 0x294c43c42d58e32 0xb6e5b7887885af 0x21e216fcaf310f1 0x22c43c406380c6)) (q (w 0x2ae05588788117 0x21e20aec15d10f1 0x308c43c42e18fba 0x6160c2887885cb) (w 0x21e2177c8d910f1 0x64c43c431d8f0a 0xc8e6ca88788327 0x21e2195c9c710f1))) (q (q (w 0x373443c42838506 0x460088878866f 0x21e210cc21910f1 0x34e443c40c98192) (w 0xcfe42c88788677 0x21e21a0c7b310f1 0x74c43c43459462 0x9dc33c830c83a7)) (q (w 0x19e4023434795de 0xd1a1a4c8e7008f 0x176c4ce434d99ea 0x3f45ec883f06a7) (w 0x1ac4f8435599b6 0x78c18484b50be6 0x208a1acc34d0186 0x19e41ac86c50a12)))) (q (q (q (w 0x5c100818886b3 0xd6e00b8a468403 0xd64352806b0401 0xb146e0406b869a) (w 0x13c0358aee8403 0xd66473806b8cf2 0xd345068ba715dd 0xacc06988e686bf)) (q (w 0xd62035c06b06be 0x92a035c06b0da2 0x15ac2ee81cb0aaa 0x34e5e5856d160e) (w 0xd345b086cd06a9 0xd5614c8a0d008e 0x336c1aa831701f9 0x291a07ec55d069a))) (q (q (w 0x3f607e80030e5e 0xd565b3872f1001 0x1f8207ec0fd11cd 0x3f43f0435980d6) (w 0x2c3448040fd80d6 0x19e4027866d00d6 0x303c4b4435f8612 0x336c2f9835f107e)) (q (w 0x2bba1afc299141a 0x3f41af43638d9a 0x239c1ac800306aa 0x239c1ac8003148e) (w 0x239c469836086ab 0x3f607e851d06aa 0x3f418182930599 0x15d468e851c81fb)))))) (q (q (q (q (q (w 0x1b74577800f09ca 0x4b400f8ce10da2 0xd340638d2f06b6 0xd5607280fd00d6) (w 0x17c43f0807d001d 0xd5407e806b0dba 0xd342a6800e80fb 0x1f447380470d8a)) (q (w 0x11e47a806b0fc2 0x22bc45d8003100d 0x3f400f80c680fb 0x1ac02383090606) (w 0x7c18483f6803f 0x7e03580fd008e 0x1f8404b80bf023d 0x273450b40478186))) (q (q (w 0x185429d801280d7 0x28842788279160a 0xb4c36381d90172 0x17b418b8aef05a2) (w 0x198c45988e7060e 0xb2c5068301053a 0xeac1db8085059a 0x362453d806b0b92)) (q (w 0x11c00f891d0be6 0x31043f0816b0a3a 0x1ae083812d008e 0x13940428a4d1419) (w 0x4b40238c410fc2 0x23fc035800f020e 0x11cc0508486808f 0x208c001895480d7)))) (q (q (q (w 0x13c37388e68143 0x4da05cc67906c6 0x29ea05fc3951a7e 0x1cc41a540c7899a) (w 0x1b5457740fd822e 0x2ac15a812a822f 0x4ae34787d2823f 0xb2e1348c5d18ad)) (q (w 0x9d62d6800304e9 0x1d7a169c3bb1a95 0x15a42b381cf0376 0x12cc1828b488607) (w 0x190c123879e8613 0x280c426434d84b6 0x7a21aac3870616 0x304460984df00ca))) (q (q (w 0x1962ef81c30502 0x2c520f4c29b14cd 0xd5c0a18def00d2 0x35ac2f085d1191e) (w 0x176c10d414389ca 0xe2412542819ad6 0xcd21acc5cf0bba 0xd6455a834d1876)) (q (w 0x34c0de84951336 0xa7c12885a50a96 0x12544c4833486b3 0x30ec6f780a486bf) (w 0x3ca052c29f0576 0x2d12079c1831966 0x3ba1b0c1831966 0xd8418d80ef8632))))) (q (q (q (q (w 0x7bc1cd81bd069a 0xc4414341ef845e 0x62e0c58a66850f 0x1272188c5e11a79) (w 0x1aa426a84ed1b16 0x159c2ed86810776 0xc662ed85510b22 0x41c08d84fd0a39)) (q (w 0x2bbc57e8a670182 0xd8e05c8a208183 0x2bbc18c810113c9 0x1a9405c82ed061e) (w 0x1f8405c8a210182 0x3c4b9834904ee 0x19e402788e70dba 0x17840ac40c195de))) (q (q (w 0x3c340880a8203 0x3140608aef068e 0x2bbc33c804f14c2 0x1b44060c0b91442) (w 0x56667a80c0818b 0x5b2116c22d15dd 0x316a0b6c29b0512 0x3ac53d4277875e)) (q (w 0x2814052429b856a 0xa6c57786cb11ce 0x17241d583d5001e 0xacc44b82b514f6) (w 0x96451040a5853a 0xf5400780a50537 0x225c2e483ab053a 0x37bc1af40a58566)))) (q (q (q (w 0x16940df82bb140a 0x1b2c510851d11ce 0xeac09686c702d6 0x50c10d41bf8b92) (w 0xda40e941438502 0x6fc007814311ce 0x29ec3338663053a 0xeac1598897056a)) (q (w 0x2bba052c0a50b92 0xad453d80a501d6 0x17241d583d8814b 0x74c5c18a208287) (w 0xcf41b4830b0552 0x2bbc0a188e7032e 0x62401784d501d6 0x49405287e11c5a))) (q (q (w 0xacc44b82b514f6 0x19041338100814b 0x148c36186150c8a 0x115c29e852107c2) (w 0x2bbc1b486d51442 0x23fc26a85b701d6 0x38b46208189005e 0x199c33181250fc2)) (q (w 0x17241d5812d0cd2 0xacc44b82b514f6 0x22a017c0a5142e 0xe1c02483d50192) (w 0x288433581308093 0xedc36586e115de 0x29450b86630236 0x65c0178049001e))))))) (q (q (q (q (q (q (w 0xeac2e482b514f6 0xbe14e82b3112e 0x4b40e3816b0a39 0xad40a18a7a8117) (w 0xacc44b802f11ce 0x296362800e805f 0x326017891d0182 0x28842e483ab041d)) (q (w 0x12d424c41018172 0x4c609687e11c5a 0xad453d81010191 0x247409882b3112e) (w 0x3442064c669005e 0x2e4510812d1842 0x285c5a188ff014a 0x247406081310192))) (q (q (w 0x4b41db8669005e 0x6a2052c159005f 0x6f468840c1805e 0x2cf403d8c7104da) (w 0xa7406082bd016e 0x29ec2e483ab025a 0x1f841598897056a 0x1ee017866902da)) (q (w 0xbc03d8285001d 0x3c130830680f7 0xeac14e80488183 0x5b43f08a6f0b92) (w 0x30415988970cd2 0x247403d8aef005e 0x18f44734049814a 0x1f8403d8aef0092)))) (q (q (q (w 0xbe334802f02da 0x29ea024c029142d 0x175c2b4407b9672 0xf2400440a58aa6) (w 0x1f82004c3c1078e 0x28447c405180a2 0x3062808a668143 0x3261c5826506d5)) (q (w 0xc82080c31d14cd 0x299a07ec24d01fa 0x29e05380af036a 0x86010802503fd) (w 0x382098cc1715dd 0xa5c53340e1843a 0xb4412380688287 0x86c44b415995be))) (q (q (w 0x31a43b58173063e 0xd5c0b9872b02b2 0xeb4212838d0716 0x2e2c32a86830876) (w 0xc3568c8f1ad6 0xf720acc7e109ca 0x3a037c03b00de 0x18f45778a210d8e)) (q (w 0x24bc0b5416d8fc2 0x6e40de851d066e 0x53c55d8b3514ce 0x26ac63483b082d7) (w 0x5ac48181eb0e5a 0x30ec4dc8003059e 0x1d0a0cbc165140a 0x2eec45f41a993ee))))) (q (q (q (q (w 0x26ac24a81a505a2 0x156c0f581a907fa 0x5940b6800f032e 0x1f841508abb140a) (w 0x65e5dd851c82db 0xa8c15d81bd0372 0x6d63258aee8353 0x2520dfc25b0595)) (q (w 0x28c26b811901b2 0x26ac398815708e6 0x25614f83350696 0x2ad424185651485) (w 0x9440df809502a2 0xf8459a85a506b2 0xae451b4095853e 0x1f8404a819681b3))) (q (q (w 0x38416d806e812b 0x2334017809709aa 0x2544068bd30e86 0xae453d829f0ab6) (w 0x6a412c8a211302 0x5b459a8a670006 0x225c0da814f02b2 0x13540c2402f8fc2)) (q (w 0x2f4c3a188cd012e 0xa940eb864080df 0x9f455c83cf0b9e 0x11bc294839104d2) (w 0x14dc29a80d90b4a 0x53c26a84d709c6 0x6d40018a4700de 0x2563f08b3514ce)))) (q (q (q (w 0x9a419a81651951 0x185407f8a0c81c3 0x150c0b980e10026 0x2cd4533806f0a42) (w 0xe32009c76d02a2 0x291c04a80130a72 0x5b40da802f0006 0x4e3f0889702b2)) (q (w 0xad41bc82df1b85 0x4c06c8513141a 0x19d40a7815902da 0x299c15c81b5005e) (w 0x26043f08897166a 0x3c14d87e11206 0x564007401382b2 0xaec3ec8262805f))) (q (q (w 0x1cac06e8aa8812b 0xb3c04a81b90df6 0x9dc502813f0006 0x2563f08e4b1876) (w 0x37617c88fb1419 0x1f840da8003148e 0x26e40b5823e81c3 0xb3c3f0800301c2)) (q (w 0x392c5548277019a 0x285a070cc3b0fc2 0xbc07080950116 0x28fa045c8970026) (w 0xd0c1c48bc903b6 0x824385871306ce 0x60403c82310082 0x2f2c001827903fa)))))) (q (q (q (q (q (w 0x2c1c446833880f3 0x1d2070cbc9057e 0x25c05b80a30396 0x23ec468804b01c2) (w 0x285c17c8aa9019a 0x240c5e582f300f2 0x36451085a50e2e 0x1bc61d814f0d8e)) (q (w 0x6d40018a471576 0x1f8459a8a67012a 0x2aa406680dc80eb 0x1bec0ed834280f3) (w 0x80c020870d0e16 0x115c2d9827903fa 0x2832020c0031206 0x1045108d310326))) (q (q (w 0x2cdc05b8079142e 0x1354040853d0eda 0x22c55d806f00ea 0xc52380951876) (w 0x53c0098b3514ce 0x1f8444b802f036a 0x1be59e8a7a8083 0x1b1c06c83591441)) (q (w 0x2cd453384d50906 0x1d63f081b5029e 0x1be020806f112d 0x269a03cc2770fc1) (w 0x29ec14f855b00ea 0x4c017804100f2 0xb240344075912e 0x156c3cf81a502ae)))) (q (q (q (w 0x1d453d853f053e 0x1f8444b801300f2 0x1f02009c06f0082 0x106011802516a6) (w 0x6d400986c70805 0x322009c7e1005e 0x2bba037cd3f191e 0x143419f4075850a)) (q (w 0x208405c881e80f3 0x333461d806e8103 0x24cc05c893080df 0x25600f891c8117) (w 0xfc200ac01507d1 0x16c458b40c9875a 0x3662778186819b 0x254a016c5b30059))) (q (q (w 0x1d0c12540dd8466 0x3fe2d9811081c3 0x2bba088c67515dd 0x1b1c57741298252) (w 0x53e1bc8aee827f 0x2bba046c08d15dd 0xdc4577415786de 0x5ae1b98aee82cb)) (q (w 0x2bba0b6c37d15dd 0x33d4577417386f6 0x61e1358aee830b 0xbaa0c9c6b505cd) (w 0x4bc53341978d6a 0x47608e8a66825f 0x299a0d2c50f14cd 0xd3c533405980b2))))) (q (q (q (q (w 0x6d619e8a668353 0x299a0cac19514cd 0x4f4533419b8336 0x4ee09d8a66827b) (w 0x299a02bc05714cd 0xae453341918322 0x6fe66d8a668373 0x68a0a0c14114cd)) (q (w 0x53c4764125824a 0x2dc15183b48347 0xf5a05bc2c30576 0xefc21440f781ee) (w 0x14e2f484eb00a6 0x2f604681290179 0xea0e5c05111cd 0x2320b2c16b02ca))) (q (q (w 0xc02888010a32 0x41c0f9416b8c2a 0x225a0e9c2890186 0xac00741d7812a) (w 0x76e2d28a208057 0x3220f5c307001d 0x6d41d441f3883a 0x82610e832e8407)) (q (w 0x7fa029c45100a5 0x34436081dd036e 0x7fe12e8d490072 0xe2a107c0570075) (w 0x86e644879f074a 0x8ce0a1811d0661 0x82211fc1bf1b11 0x8ca0b9cdc702e6)))) (q (q (q (w 0xb320b6cdc702da 0x7046ab42098356 0x13408e803a848f 0x92e0cd83a8809b) (w 0x6960d280591ae1 0x232126c2b302e5 0x3da046c6150332 0xea20cccacf0966)) (q (w 0x8ea128c28d05ea 0xec10e832d025e 0x15c0aa8d70825f 0x66c0c8812e82ab) (w 0x5040608122825f 0x44422a40c19ae2 0x50615a81a28247 0xee20a5c14f0295))) (q (q (w 0x1ab42a186830842 0x13b40198c83191e 0x83c6b841a382fe 0xea107c16d02e6) (w 0x9360df824d02da 0x38212ec1c7112d 0x4a406d40e18bba 0x5c10b808081b7)) (q (w 0x98e279869e8103 0x2d1a132cba1112d 0x318a135c8e7064a 0x20444b4107820e) (w 0x9ae1358a1684db 0x9de2d38a030599 0xed2126c2b30499 0x1aa41e481bb0d0a)))))))) (q (q (q (q (q (q (w 0x353c39b8aeb0b1a 0x40213ec0d90bce 0x13bc09b4281860a 0x31e435886ab092a) (w 0xea142ca05133e 0x5b60a1816d02e6 0x225c2d285db0509 0x5cc131828082e7)) (q (w 0x291c48e8903001e 0xc0c281311442 0x147413588e70fc2 0x9ac143891c8007) (w 0x5ce1b1891c8263 0x6164738981168d 0xa131c24511a1 0x88a001c075030a))) (q (q (w 0x74c00141318262 0x1354596849c830b 0x2b4434f83bb0caa 0x4c428e8b4703ca) (w 0x225c00780030512 0x239c00b8a47030a 0x4c60cf88968007 0x2472001c0750005)) (q (w 0x2a434d407599f2 0x164c05e40a989e6 0x2f451041859442 0x76e0ed851c83a7) (w 0x1ba001c1870005 0xbc47341879906 0x16a4085426b8006 0x93c0348b04850b)))) (q (q (q (w 0x4dc1ab870f01fe 0x9540ba81510c86 0x3644f187430b1a 0xa1461085db012a) (w 0x3fe13c85a909ca 0x9340aa85a7148d 0x36c5154151837e 0x542127c8e10bda)) (q (w 0x48403f8851062e 0x21543da886b109e 0x231c56d814680ff 0x2e3c07f89350142) (w 0x2e450b801f1442 0x2a642ad41218fc2 0x9d2074c74301d2 0x3a40a882858f8a))) (q (q (w 0x2542d6854d0e86 0x139413784e50c6a 0x22c413a88c481d3 0x3a631a80e90f82) (w 0x16bc1e081f711ed 0x137c1e3845e83ef 0x97c0fb864f0e6e 0x1fdc31a85ff0722)) (q (w 0x7ec035817f123e 0x3a0fbc44f09ce 0x14743f0800301d2 0x484163863500fe) (w 0x239c28e87e10006 0x15c043407f84d6 0x371c119816d00c6 0x2041b189750196))))) (q (q (q (q (w 0x2aec50682b5029e 0x85c54e808b038e 0x31d2031c4e504de 0x110c15a82e303b2) (w 0x2e44bb82fd0222 0x25dc13c823912f6 0x18c050897b0172 0x239c3f080030a3a)) (q (w 0x1394137406380fe 0x51a043c0950103 0x28845c789351212 0x21c050897b0172) (w 0x14740318897012a 0x542031c7e10006 0xf0414280130346 0x1d0c2a68215013e))) (q (q (w 0x21e00980ff09ca 0x22e17883170201 0x4c04380a11192 0x1f84001851d00c6) (w 0x18e50b807f11ce 0x2e8446280b91185 0x21e0eb807f842e 0x6542708d7d0771)) (q (w 0x49204fc58d00ee 0xacc14c824d00e6 0x27c14280739b8e 0x15343a180d90102) (w 0x2e60b484e50a86 0x1cc35882950c9d 0x2e4404807d02d6 0x28842a68543089e)))) (q (q (q (w 0x204043801301fe 0x14743f0800309ca 0x1f6473806302d2 0x150a043c16913cd) (w 0x1cc0ca84e703ee 0x93c04685ad02d2 0x9940508087011a 0x2cac4bd87e1118e)) (q (w 0x1f446382650242 0x5a428e800311ce 0x6540b6407380c6 0x49407a823e80fb) (w 0xbc407d809f1472 0x1d0c06c82b10222 0x291c0b484e50a86 0x1f84040815901fe))) (q (q (w 0x2360178002810f 0x234595808b0141 0x5a4001851d010e 0x285c03988e700c6) (w 0x1ce03f889680c7 0x1dc2e483ab00dd 0x1cc2d6810b02da 0x26f444a806e80e7)) (q (w 0x1be14e855b1906 0x1be037831700e5 0x9944478dd31159 0x48c48e406f80de) (w 0xd44276825280e7 0xa9454c8019075a 0x26f41618cbb191e 0x71c66185d50bca)))))) (q (q (q (q (q (w 0x1cc44b80778b5a 0x1ce001851d08fa 0x1cc402807704d9 0x11f4001851d00de) (w 0xe82037c8e700c6 0x179c65781751a7e 0x6ac0f1891b0fe6 0x2832039c5e70066)) (q (w 0x179c0398077933a 0x23340c34073812a 0x40c080407f8f8a 0x126c25984371ae2) (w 0x6fc0618b4b0362 0x1fe526807e810f 0xc10a808709aa 0x13b403f408b8a3a))) (q (q (w 0x1cc10a82e50116 0x239c03180030a3a 0x285c0078a4700de 0x154c1f681a080c7) (w 0x2bac2b6856909d2 0x7cc357406f82ea 0x1ce0ba85430b1a 0x83a031c22100c5)) (q (w 0x36fc48e407d80fa 0xc23e801300ff 0x11a045c8e700c6 0x9e42d685cd16fa) (w 0xdc0db80e0811b 0x306c62580cd00ce 0x11c2d683c1155e 0x17cc04686b309aa)))) (q (q (q (w 0x4fc51088e713c6 0x18c57b808b012a 0x239c1ad851d0006 0x1c7406d81fc806f) (w 0x190c30a825d0b5a 0x1fc51082790b5a 0x36cc359813f0b9a 0x11e57b851d0372)) (q (w 0x2882033c7090005 0x11c033807f827e 0x18c01b87e111ce 0x704043818c808f) (w 0xc5c2f9801f1b66 0xc01b87e1008e 0x239c46488e700c6 0x31dc0ef8d52803f))) (q (q (w 0x7c50b40378b5a 0x11e04780be803f 0x6ca031c1450c8d 0x35ac3f040678d4e) (w 0x41a045c5db010f 0x147409984b50aa2 0xd5c034838c811b 0x176c0ba8311199a)) (q (w 0x23448e406984d2 0x362c621807c811b 0x23400f40958286 0x22c6c5851d0bb6) (w 0x191a045c51d0006 0x1a622b85db00d2 0x176c019808b148d 0x2472045c51d0006))))) (q (q (q (q (w 0xc35b87e10266 0x14740458591003e 0x1a2045c8e706b6 0xaf439280bb000e) (w 0x195434181370192 0x13b426c83ad03a2 0x7941b286ab09d2 0x16942ed86b70d3e)) (q (w 0x236140889680d3 0x1a404684ed0d3d 0x2024048880680d3 0x20340e082e903aa) (w 0x1a4523409188fa 0xc00f851d0116 0x323c041406991ce 0x1d0c0bf8b1f0a86))) (q (q (w 0x15c126408389ca 0xa040df88090486 0xa3c2a68d7f0106 0x17342ea85e51442) (w 0x20e3f0802f010e 0x2ec04489f70949 0x5d44cf83390e4a 0x194c66181d109d2)) (q (w 0x33343558655057a 0xa0423e86b1112e 0x86a043ca470066 0x5b2044cc3b15be) (w 0x50c12180570cae 0xbe41ed81e08117 0x1c3c01f808b115a 0x50204fc28f03ea)))) (q (w 0xebc45888cd040a 0x6f4044809f017e 0x194415d8d230aca 0x7d452686ad1532) (w 0x27e22c85cd1442 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15301853280),(4,20272877121229046041751966401144438790),(6,1338767792904755849467804898082820),(7,2064508),(8,9334921798841734996012),(9,954862085170012225),(10,25390246441303525526994953),(11,532505),(13,31435797930625202546573318),(14,3726571090403085459461),(15,125357211844734),(16,57177356402695),(20,106115154387097),(21,8523841601),(22,4464621033075992010793),(23,1135023666410299457),(25,68726725287965),(26,1139516821147672745),(27,626463856425884290381859168297),(29,11678236816),(30,172883549261455172962130883881838143807494),(31,653663775507530689626870317060),(32,12214247431),(33,9740205152083120300036),(34,16980123768),(35,2535603290772999699467467432960006),(36,106115154255912),(38,619028357250304586020564369436),(39,8523808833),(40,125358553686081),(41,3726679194389281349661),(42,36573806527538610280341549),(43,79724055724060),(44,112709404557340),(45,1139516821147656361),(46,6789226074625289551974),(47,153824413319315171358536629050878386708486),(49,18777536198214840134304872602783580166),(50,2555863418060517845855463002185769),(51,20771641875602809886488677450558906374),(52,68915855835280447535153176),(53,50583239368723),(54,1139531116745236628),(55,170159130148033020083231378971841809088537),(56,106115691372688),(57,20771378191898562021914865835390009348),(58,12953043064),(59,12483272812),(60,9335178518315622957100),(61,819710661075738644),(62,4462595634781988593258027175739420),(63,16979574896),(64,563005485268770861),(65,343039853826233493131810161201245522853912),(66,102816485113900),(67,35394123424514056904217858002557173784),(68,277327887649375293037051478032),(69,71333523232249495953965084),(70,761192453155160092),(71,982961267451935292378220634118),(72,527417166864593671858210177048),(73,53332421509152),(74,544758907138981743582731665436),(76,144131132672335880),(79,8487579527809615174710270858467097057860235146159363344007192),(82,481942341511651364),(83,9334381299257760227349),(84,4612194980716322463769),(85,7121285486198257819692),(88,139101174472748),(90,205),(91,2150158272886626302564679173685254),(94,16174268518),(95,1783494178694242370),(96,527419283112003342909922443292),(98,16711688345),(99,139101174407222),(100,32039855012065095822385156),(103,382823562593116179),(105,153824911860972945420415869905207971332100),(106,572010482681241625),(110,1769950941131489284),(111,3959767066),(113,7969822202239789465736),(115,57181517660167),(117,8523620407),(119,1460447394036899638902293786656772),(121,34156139369260884686962705),(123,76473782489603824818888892),(124,106115557187628),(126,21103969109904225558156954662923796486),(128,828761847506501660),(130,132504104607788),(132,18777576772944821306855459870476582918),(134,563017031214702669),(135,64382716314351885700243604),(136,16577388670),(137,2150123604822501335320604474130436),(138,311997464075378242211016974377),(139,16174817406),(141,235),(142,102815008776220),(143,7121285486197787639852),(147,8523595835),(148,16576921702),(149,481940690969255986),(150,197),(151,477902286077406522609798316060),(152,810714460964298797),(154,436879402505281556),(156,106113677860892),(157,121506840551452),(158,121508719763484),(159,16980516990),(165,6899911046515263520870),(166,4464621031975742414896),(169,120960574709908),(170,5111692163522295094674888774221852),(171,106115691372670),(173,508966138500743215),(174,106114751643692),(175,2535600812474921807438678954778630),(176,1026887243077804068),(177,572019278774394921),(178,106115691053182),(179,7859218298442515480729),(182,6899884003474337529884),(183,106114751733918),(185,983152),(186,68726725288027),(187,106114550341785),(189,83022322073625),(190,508960090381066257),(192,3837377660034230853640),(194,567520081019215973),(196,14765695124),(197,106115556016156),(199,563006585048506409),(200,106113677910044),(201,1135043458425151585),(203,1135043461646377057),(204,42041906533666034313052397567325970580),(205,106113677795356),(206,7674714822310257369228),(207,544997684097228845),(210,64382863906313925277614108),(211,563012082338209821),(212,106115557138460),(214,905324141758062694),(215,2454426608218900901592039323705350),(218,106115557187612),(220,139100904849436),(224,117110136283164),(226,1108016363505238055),(228,102261359812649),(229,125358554218623),(233,8456634470),(237,131956697145449),(242,563016481458921540),(243,10847144907794660253730),(244,121510329843740),(245,12885942396),(246,100616656707686),(247,6076927245670044356540441148437234196095125328890348204883974),(248,4169450606599229251601),(252,16624574878776449472577556),(255,4471440986553500054219538997919391415128866820),(256,626473226818993890659621290028),(257,58337681401428164509696028),(258,141574580437413033154937683940890032406532),(259,534841180249096177520994607154),(260,842274297535954972),(264,869294245227429932),(265,120960574849172),(267,563012082606710825),(268,869295345544364076),(270,102816082649132),(271,129205167022124),(273,1573016),(274,851283138406875164),(276,4612231010613926928420),(277,572010482547007513),(278,132504439734374),(279,454892702778204165),(280,3837377677626752442373),(282,14765719765),(283,106115691405438),(285,846773498378551340),(286,1062952877965000748),(288,2072825),(289,1062952877964754988),(290,68726255214637),(291,7859159754946901352476),(292,8523751531),(293,58337681405931764136943644),(294,6899897514273219641372),(296,58337681405931213911490604),(298,563017030879158357),(299,102266795630643),(300,2072817),(301,61026586763311),(304,16980123744),(305,7379535367740766879789),(312,106115154485292),(313,454916894383251476),(315,6936791007364280287260),(318,2535558722513401691111789877731334),(319,158471136067117589551607054342),(320,815244451554623516),(321,6936818041063719665708),(324,119311307055200),(325,70730277996751719241498825),(326,106114751733804),(327,132503030800428),(328,106114751537196),(329,106115557138476),(342,549494685379813411),(347,619044377214654560521313239220),(352,1080978823225868385),(354,139104127639596),(361,8117526762519073554501),(362,9224218816401341014060),(363,1139511872942653484),(364,32439284318230),(366,57430765657765662059315344),(368,58337681405923516726059052),(375,1139511323186765868),(381,120960776315028),(385,17946687563788653775548177312645267462),(387,16980115583),(388,7859218306689658069145),(390,12885942392),(392,68727060832333),(393,382835108740366361),(395,6510092317),(397,163424709612943488351884935172),(401,1139540462862295084),(403,1338775221149491351533018375421956),(404,102266796236867),(405,1139511323186634796),(409,3837377677625946963973),(410,1783450743219552262),(412,1783483732595408962),(413,102816484261909),(416,8892235968219517755436),(418,6789226074075533738028),(421,1765436344710070278),(422,4169450606596410744879),(425,68727060865083),(426,869296443176157224),(427,1769972933713297474),(429,1245249),(430,307041169708493863709141647388),(432,279807093712985200343161970705),(434,563012082606710820),(435,973055026870090689722576289828),(437,262470491963644309505084358662),(442,153825742628452979832212521878988984991748),(443,153824911901540234764920378877012189773828),(448,163424709428498568361369796612),(461,2292182186669716159834600509743110),(465,53332018438169),(469,67),(474,262470491963644302907209203716),(475,199),(481,14610330273066020192322),(485,11953868503918762827780),(488,309519166071412811203846094894),(492,297273313225777158),(495,1638599),(496,52230493741087),(506,4612194980716792324132),(509,990909026278735968),(514,2576145822525718156970339017555974),(517,8187830322),(527,53332622811168),(539,125357748953229),(544,973051398690409051113929097220),(556,436899746289295377),(566,55529028624429),(576,3837377677628765667349),(580,76471421103678956757155880),(592,91816133959753),(613,88859811125193400740282402),(614,139101174423733),(654,1867876),(663,4612231016111485255716),(685,12214222855),(687,103366240133141),(689,869298094457921684),(705,486445391383207977),(718,4612194981816908029993),(723,99516071190556),(741,10201342017),(759,9224425999028509573298),(783,16980123774),(790,13503584176538450182190),(795,21103786620226387650127486045204455430),(804,1139510222869700636),(846,4612194980717128228884),(847,68727060865116),(859,563012082607071317),(873,4169450606599229218833),(893,14499438098204019703812),(899,3959873558),(903,3252489),(910,544994935452770340),(914,3252501),(929,6174711875),(933,3252519),(938,486445941139071012),(945,3252549),(951,69825901371465),(954,436879402505281544),(979,990909029164671124),(999,53332488216599),(1008,1736788),(1029,4612235519711112863829),(1056,116558433640501),(1058,8523620443),(1099,1474612),(1113,32439284391977),(1127,69827377766485),(1139,1572928),(1153,696327),(1156,508963389520060457),(1166,2031736),(1216,7583834157),(1218,508960089374457885),(1221,4169432591651031146543),(1228,76471310360148176395403288),(1230,8389492795),(1231,59380608049219),(1237,14647012050793696116740),(1247,727940178934492593807220350984),(1263,69825498677280),(1271,116010826244244),(1286,1523770),(1289,106115422945461),(1291,1376296),(1296,1966192),(1301,3959873574),(1313,30240126828564),(1315,1245208),(1318,8389361723),(1320,69827377799213),(1328,16980582464),(1339,382836206641291283),(1341,1490998),(1347,436871705521192977),(1355,463926291855884326),(1356,8389361715),(1364,6308929558),(1368,8523849836),(1373,3959857188),(1374,69826572509281),(1376,905324691983769753),(1378,1085478024068276377),(1383,1139531116543770772),(1386,9224241334949502181530),(1387,46732801245209),(1391,3691397127),(1392,68727060521005),(1396,554002134774620196),(1397,4612172464368527310884),(1398,83418980732527781374738439),(1402,7121298999747529670705),(1403,16980598910),(1404,382851052867067929),(1406,69827377766429),(1412,3837377657284981891077),(1416,4362313753),(1418,508960090381426720),(1422,6174711828),(1428,7859159753297432559769),(1438,3691421732),(1454,869298094323605652),(1483,1677885447),(1484,8523726907),(1485,14832099453),(1491,8523620411),(1494,69827176546401),(1495,56628540252201),(1498,96768365756455),(1499,572024230469492833),(1505,106115490046133),(1507,4685981960310971211824),(1508,53332421550100),(1509,508965588745101348),(1513,5704802324),(1517,69826572148783),(1518,69825498406943),(1529,2150158272886626212480041504374800),(1530,16174817376),(1539,32439284260889),(1541,486447590608248900),(1552,4612194980717128228937),(1560,184665178854596613),(1583,508960090515644448),(1590,2576145827663652890332513010057222),(1595,3984965149812410720297),(1596,486445941139087396),(1606,563003283292266521),(1612,118780098020886115820675078),(1625,508966138500227081),(1632,68725651185700),(1633,68726724927524),(1634,68726255165485),(1638,8389484645),(1639,454892702174224403),(1656,12483289185),(1660,16711688318),(1664,74355948497810652570804376),(1667,508963389520125997),(1677,9076640358562769789097),(1690,12148170806),(1699,103366240927802),(1704,3837377677625947004933),(1711,8523849825),(1717,68726725288021),(1719,30239120105491),(1720,8117414157133011845148),(1733,117108257234972),(1753,139103053717532),(1763,16845856894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa7c56f840b00cd 0x159416140a18d4e 0x4003803f0176 0x19c3878725004e) (w 0xc402e4001817e 0x22c41f7820505f2 0x1400583ad0766 0x27c0508001075e)) (q (w 0x288414781f5112e 0xc5c140808708fa 0x2024044808a8003 0x19c0af8a9908b2) (w 0x1eb440683170b9a 0x1e0488804800b 0x21c18b8001000a 0x159a000ca21051e))) (q (q (w 0x136432886830192 0x1ac435581d109d2 0xcc04640059986 0x242005c47d000a) (w 0x1400588050066 0x2b7c1ec400588fa 0x4ec103400b9532 0x12c1218095041a)) (q (w 0x23f446682250966 0x29346c5828f0016 0x173414088971532 0xbe41a04027800a) (w 0x9c04588ad11a2 0x142e6828f149a 0x2b7c2058046804f 0x2bb201fc29f167a)))) (q (q (q (w 0xaec00d82c3054a 0x1f5407381ac808f 0x11c2b0808f0082 0x2b02023c0bf0e4a) (w 0x11c47e88b105f2 0x225c01386a7007e 0x1423e828f0502 0x28840b98001062e)) (q (w 0x2024005808a804f 0x2fc04786870d4e 0x1eb440685cd0036 0x9c18b847d000e) (w 0x28841478001000a 0x1f2000c08302e6 0x6140b9400582a6 0xc28e80690002))) (q (q (w 0x5c00788e7003e 0x14a4554400191ce 0x4d40f740078f9e 0x2bc2d2829f1486) (w 0x5e120891c8017 0x1b2002cd8b0009 0x362c00282b70332 0x1acc16280790502)) (q (w 0x160dc8af71b66 0x2b3c3d385ef0935 0x140d680f6804f 0xeec2b385510252) (w 0x1acc2e682c5004e 0x4c6d980791b16 0x6e457b80030502 0x24742d2835b0a3a))))) (q (q (q (q (w 0x400f851d0482 0x239c001831711ce 0x239a000c00100fe 0x5cc002c0011302) (w 0x34d409e8b288027 0x9e0b384b3092e 0x238201fc46d112d 0xbe40f68abb0296)) (q (w 0x1fdc0d7803f118e 0x225c23e81cd198a 0xf7c116402f805e 0xc14104826300aa) (w 0x2884473802f0b4e 0xc0008013000a 0x38a002c01f0a3a 0xb3c002804b0966))) (q (q (w 0x169c18280810fc2 0x400988e7005e 0xfe00f851d0006 0x27bc01f80270009) (w 0xc142d380810fc2 0x400988e7005e 0x3c00f851d0006 0x1600188e70b96)) (q (w 0x4fc0024013802e 0x9e25982fa802f 0x147400b81311441 0x7c32480130002) (w 0x3ba000c223000a 0x10c3ba4005826a 0x1464c870d0696 0x2002c98b06ee)))) (q (q (q (w 0x64738003062e 0x262009c5e70065 0x7c41d18303002a 0x177c0bc8567130a) (w 0x9da00bc5510b4a 0x341c44b801f8352 0x7d408b8a21070e 0xce6c5810e805f)) (q (w 0x201fcac50001 0x341c44b404380ea 0x11e28e803f1442 0xd2a025c61f0001) (w 0x1ac0be86fb000e 0x1fdc48f88c71316 0x1c7400981bb039e 0x16442ef855109ce))) (q (q (w 0x288402580290fc2 0x1474000802f007e 0xc22003c0430006 0x1e0238007025a) (w 0x2884017c1170001 0x11e062891c807f 0x3a003c007142d 0x1c30f85830bce)) (q (w 0x29ea003c0010a3a 0x8dc10140558ac6 0x11e023800080bb 0x25da033c1171441) (w 0x4e402e4069822e 0x4c12f889106aa 0x22a40a68ae11212 0x19c2ef8d071132)))))) (q (q (q (q (q (w 0xc28e80470096 0x7a02ec0070002 0x4c000801f870e 0x12c02e8007126a) (w 0x82a003c0030a3a 0x115c323825f0942 0xbc51085df000e 0x402e83010006)) (q (w 0x285c023851d0b26 0xbe67c8000800f 0x1a2023c18f12f5 0x11c02ec9090452) (w 0x12c00381c3005e 0x6a003c51d0002 0x2b5c16180e7014e 0x15441c381cd148e))) (q (q (w 0x1c02188970b26 0x1a2017c0010a3a 0x12023cd07198a 0x162c985511842) (w 0x1cc07884e90029 0x1b606e834a80d3 0xc41f38bb5152d 0x5c43ba816f00d2)) (q (w 0xddc002806d0292 0x159c00180011316 0x288428e85930aa2 0x1340b7824a800b) (w 0x346c56a82b5023a 0x8dc6e3811105ea 0x11c44b4031836a 0xbe000851d005e)))) (q (q (q (w 0x2d72023c4e504f9 0x20046b588170382 0x1450b404d8352 0x1344cf855101ce) (w 0x14742c980030002 0x70401888d6800b 0x6a45ae8d6b14f6 0x73c0f88005142e)) (q (w 0x3c11482450376 0x45c51085df0b26 0x4003802f0096 0x1600180430a3a) (w 0x185c113811301bd 0x284c320864711c2 0x115c00e81bb00a6 0x21ac00b82ff0e3a))) (q (q (w 0x164c3fb8823123e 0x288400280130bbe 0x1c0008003022e 0x10c28e804b005e) (w 0x140e1805c800b 0x428e804b0086 0x2882003c0bd000b 0x147400086e1033e)) (q (w 0x1c51040138086 0x1474662800e802f 0x14ec03740138026 0x56c1a5401d95d6) (w 0x74086835702e2 0x5d457480a500de 0x7602385e703e2 0x79466683110191))))) (q (q (q (q (w 0x179c0ba801d039e 0x4c44b401d808e 0xb408a80648027 0x70c2f383f509ca) (w 0x7c009402d8b5a 0x91c3e2401f8002 0xf44320402f8fbe 0xbc00e845702b6)) (q (w 0x35ac026899d133e 0x76c2ef801f001e 0xc0d481171442 0xbfc28e80430096) (w 0x4e00080050026 0x1c51081a7001d 0x285c009804b0006 0x4e025800e800f))) (q (q (w 0xc0028017005a 0x1600380430a3a 0xf0a003c0410015 0x26ac079845b0126) (w 0x5e07680d10636 0x2fcc18d81f91795 0x7654382731792 0x288200fc19b02a9)) (q (w 0x1394016c1170d3e 0x147400980010006 0x41858a16805f 0x8dc0c5812e8063) (w 0xc60188a46808f 0x69416080570339 0xb846c5803302ca 0x235c11b82e08067)))) (q (q (q (w 0x62c019404b90be 0x62c0258a170272 0xce51083530272 0x62c11b80470751) (w 0x11c1a98808808f 0x28840198801051a 0x14740178031022e 0x4c00280010006)) (q (w 0xb6276802c805f 0x4c00080030a3a 0x2ebc0e9402f805e 0xbc00082f714f6) (w 0x99c31686408063 0x641e5814d08ae 0xce415f879d0ec6 0x5d4274865906ae))) (q (q (w 0x16745e581610ad2 0x1adc2ed852f07ea 0x16b400181c70062 0x1474009802f0086) (w 0x2bd2018ca47112e 0x32402b814d02ca 0xafc04b80191ae2 0x15a426a84e90cb2)) (q (w 0xfd42978bcb02ea 0x4e403386b70bb6 0x291c0c581c70b5a 0x642768cc08033) (w 0x10c0188897038e 0x4001851d005e 0x10200cc013000a 0x5b2017c7b505ea))))))) (q (q (q (q (q (q (w 0xa4408288df056a 0xce18d806c8063 0x60c65980d701e1 0x540f240338066) (w 0x5c43ba841f18be 0x6f4019806107c2 0x95c1a6822f18f2 0x267c35b8353115a)) (q (w 0xca00ac5db0b4a 0x12e0a48a7b069a 0x8f402c811b0c21 0x12c01d821d0506) (w 0xa741178c79037a 0x18d40c586a502da 0xa342ed85a5133e 0xc0008013002a))) (q (q (w 0x1842025c0050a3a 0x90c11d821f016a 0xa3400a804b00ae 0x62c07286a5062a) (w 0x19c01786350cf2 0x640218001000a 0xbe28e80030026 0x401782f5142d)) (q (w 0x14740008067042e 0x96c019402f8026 0x574321884f0292 0x11c020825f051a) (w 0x541b281d1037a 0x28842ed899f0082 0x5ec1a24015822e 0x6440cd803b05ba)))) (q (q (q (w 0x62c428825102d2 0x340456a403386a6 0x55c0198dc7056a 0x39451080150222) (w 0xe0200ac1170316 0x2c240a48a7b0072 0x57401881fd0302 0x245c46f804704be)) (q (w 0x2aec1b281c7022e 0x76c00a81c7199e 0xc021802f022e 0x147400980050002) (w 0xc0098c8d0032 0x14ec03140158032 0x225a00cc1710306 0xc040804015802a))) (q (q (w 0x1400a8001148e 0x14740098003005a 0xbfc50b402d8002 0x176c5098076805f) (w 0x147401781171442 0xbe00080150026 0x1f8200fc01f0499 0xc604b81c10d3a)) (q (w 0x176c34382550fc1 0xcc00f88d68067 0x176c6b582930d4a 0xb4c605401f8062) (w 0x1aa42ad836b09aa 0xa9c4598c07021a 0x176c0ba899f0d0e 0x176c3698d47059e))))) (q (q (q (q (w 0xa4c018801f0b5a 0x7c0188054803f 0x1400a8293007e 0xbc28e80130002) (w 0x1601680030086 0x176c0548b1500e5 0x13b40bc8c3100ce 0xbc02185ad000a)) (q (w 0xc0008013005a 0xe0f580018a3a 0xc002c6e1001d 0x294428e40139442) (w 0x4c00fc001002b 0xb61158a468027 0xc9a017c11914ed 0x298200ec01d02e2))) (q (q (w 0x24740078001009e 0x67c28e401f803e 0x4e44b801f0026 0x200fc7550625) (w 0x31c001403181d6 0x98400780310026 0x3a009c00f0006 0x79c6b7403384c2)) (q (w 0xd2c19a86fb0e96 0x400a80128077 0x560e081888027 0xfe2ed8ab10001) (w 0x239a021c8cf0001 0x40288a21000a 0x2882021c043000b 0xfc019404797ea)))) (q (q (q (w 0x1a8c14540338a3a 0x25c03d403f8cca 0xcc023404b8a3a 0x225c06182188067) (w 0xe0198002808f 0x8d2026c03311cd 0xe00180011736 0xa245238b110099)) (q (w 0xd6c02640038006 0xfe350803e809b 0x7a40268d8b07f5 0xe00081cb0006) (w 0x13606782490769 0x154430e898b0211 0x13e00980010a3a 0xa029c0b30665))) (q (q (w 0x159456b40038066 0x14741cd865b15f2 0x147440580428067 0x4340847d0006) (w 0x15626688968087 0x1b7402cc043001d 0x11f402888e7123a 0xf1c05b405d8002)) (q (w 0x5844228bcb01a6 0x174000851d0b4a 0x28c15f40618006 0x240694063854a) (w 0xa004cbcb0902 0x182018ca7b0062 0x71c11880630042 0x18602e851d0b4a)))))) (q (q (q (q (q (w 0x239c52380310092 0x126000847d00a2 0xc40c58bc3112d 0x14447380130092) (w 0xd9a031c00108fa 0x21141a580658882 0x139c0be874300d6 0x16945ee8bdb00a6)) (q (w 0x402e851d0006 0x1640088a0d1206 0x239c01880630026 0x291c000847d00a2) (w 0xa4195884c80a7 0xc4024801300b2 0x11f402888e700a6 0x266440040638002))) (q (q (w 0xc402980631046 0x12602180130092 0xe044d583c30da5 0x14e0ee80030a3a) (w 0x14c04e82ab0039 0x3540b1805f03ba 0x247c463801d908a 0x1246a880430fee)) (q (w 0x17428e80030b4a 0x7444740638002 0x16940248d51112a 0x402e851d0006) (w 0xbc029401d80c2 0x58c0ff805f0e6a 0x21140248d5101aa 0x17428e85a50002)))) (q (q (q (w 0x14a017ca7b0006 0x3544515870701a2 0x16945ee88450092 0x402e851d0006) (w 0xe413d89be80a7 0x2fca01cc7490696 0xabc369812b04e6 0x6dc1ba8473013a)) (q (w 0x14c01c836700ca 0x21146a88bdb17ba 0xc2d28049157a 0xe6000805d0a3a) (w 0x12401c83a3005d 0xcec5e9402f8006 0x4c00e802f0652 0x157c2ad401d8002))) (q (q (w 0x2c400e8b970f7a 0x18c03080490026 0x423e805111ce 0xc0cb8000803b) (w 0x154017c05d0cf2 0x239c00e80610c6a 0x76000847d00a2 0xc02e800b14f5)) (q (w 0x2e00e851d0092 0x16c50b4039912e 0x7401c8a0d00a7 0x3ac447403980b2) (w 0x285a02dc0010006 0x18740e2405f803a 0x28ac33183b70c2a 0xbfc53d82d71732))))) (q (q (q (q (w 0x4c01c805b00be 0x2e00580590002 0xca442080531129 0x4021847d123e) (w 0xe600e804901ca 0x1c3e280530f79 0x943fb87c105b2 0x10c01c800b0046)) (q (w 0x12402e851d0006 0x11f402888e7003a 0x18d401740078002 0x9601a8a168017) (w 0x442285270809 0x5c4026402f8006 0xc13988450092 0xbc01ac51d0002))) (q (q (w 0xd8400f81bd03a2 0x124057803304e6 0xc02e851d0b4a 0x225c0298488805f) (w 0x169442280088073 0x1a34001805d0a3a 0x12404e80ad0002 0x3423782ac8013)) (q (w 0x124056809d0012 0x1c00580390d1a 0x74000851d0026 0x149c2a04009805e) (w 0x2f1c1b5400d8306 0x11f4028801304fe 0x2f745ed8845003a 0x17428e80030b4a)))) (q (q (q (w 0x116c006404d8002 0x1240048273009a 0x1c005802f0072 0x14740018013003a) (w 0x2252004c9030002 0x247c42a884105de 0x190429a8b1c8017 0x74401a8c6d080a)) (q (w 0xcc1b0801f037a 0x2bc13987c9108a 0x23e442982ef1126 0x1c005800900a2) (w 0x11f402180e5003a 0xc2d280490026 0x1428e800100ba 0x2882002c47d0086))) (q (q (w 0x143f040078dc2 0x362c6d980268013 0x2c21b82128017 0x62c09c8d8b1ae2) (w 0x302005cdb30026 0xea4038836d00ae 0x22006c197020a 0x32005ca470016)) (q (w 0x2ac00480c51b16 0xc000813905ee 0x291c01880130316 0x135401f400b8016) (w 0x760e08896801b 0x7e0008d5f0005 0xc40098271112d 0x3e00f800e804f)))))))) (q (q (q (q (q (w 0x109c2e7884506b9 0xc00386a5000a 0x7e00780010a3a 0x16c0e08211142d) (w 0x31e428e402f8026 0x1bec3a484ca8067 0x16941a680170136 0x14740e881bd0006)) (q (w 0xcc53d80d5009e 0x1c2d28041070e 0x14740058003001e 0x10400c80178002) (w 0xe1c009801f005e 0xc00780070b4a 0x2eb200cc51d0016 0x177435986370cfe))) (q (q (w 0x36cc009818b0b9a 0x2c0018041001e 0xea00fc0010a3a 0x5c453d834d009e) (w 0x5c0de81d10306 0x169402083870066 0x7c28e800b0006 0x3c0038019005e)) (q (w 0x3ac45640178012 0x7e00080030033 0x2e64292835d0c6d 0xc3528005024e) (w 0x14742e785dd0002 0x8c38387c0805f 0x7c510802f0047 0x1b8400585cd0646)))) (q (q (q (w 0x7e00780131b66 0x4c00e8085112d 0x6600180010032 0x16b400c81c70065) (w 0x6600f851d002e 0x3f2003c007001d 0xa9c383852501a2 0xc5ee868d024e)) (q (w 0x54447401d8002 0x36cc00386d3003a 0x8c2d6801f001e 0x5c28e80030032) (w 0x80435940078016 0x1e9c330866500f2 0x12c63b83bb0936 0x36cc00f8007006e))) (q (q (w 0x16b400780130316 0x114004851d002e 0x945064007801e 0xc5d3800f000e) (w 0xf400d40098002 0x28840e380210066 0x1b840ed800500aa 0x428e8003001e)) (q (w 0x1e003800b0012 0xeac0038045001d 0x40c98002800f 0x418380070cf2) (w 0x277c0004009800e 0x24186400b8006 0x239a003c0070002 0xb40004009804e))))) (q (q (w 0x2600480070006 0x33c2007c013008d 0xc0008013023e 0xb5200ac0090062) (w 0x5a40bb800b001a 0x72425980f90156 0x1dbc57e886b126a 0xc00080070026)) (q (w 0x2e007851d0052 0x9643468bb71441 0x540058011141a 0x2400180010026) (w 0x143f088e70062 0x1c57e802a800b 0x15d400280030002 0x25a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h43 h44 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3940,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z995 u28 28) u148 148),(R Z1870 u116 116),Z2791⟩,⟨⟨(R u7 Z343 7),Z4010,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1205,Z2126,(R u57 Z3106 57)⟩,⟨⟨Z588,Z4082,Z588,Z588⟩,Z1432,Z2362,Z3323⟩,⟨Z775,Z1598,(R (R Z2615 u59 59) u179 179),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3957,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1072 u69 69) u81 81),(R u37 Z1908 37),Z2815⟩,⟨⟨Z447,Z4028,Z447,Z447⟩,(R u57 Z1242 57),(R u43 Z2188 43),(R u121 Z3149 121)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4100,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R (R (R Z1470 u30 30) u31 31) u157 157),Z2382,Z3390⟩,⟨Z803,Z1649,Z2656,Z3824⟩⟩,⟨⟨⟨Z163,Z3975,Z163,Z163⟩,(R Z1127 u82 82),(R u37 (R u7 Z1962 7) 37),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z479,Z4045,Z479,Z479⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z2272 u107 107),(R u128 Z3246 128)⟩,⟨⟨Z699,Z4122,Z699,Z699⟩,Z1531,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3488⟩,⟨Z876,Z1726,(R u37 Z2712 37),Z3905⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3992,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1183,Z2054,(R u121 Z2937 121)⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4063,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,Z1388,Z2339,(R u128 Z3305 128)⟩,⟨⟨(R u71 Z745 71),Z4151,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1550,Z2548,Z3633⟩,⟨Z926,(R Z1817 u107 107),Z2767,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3944,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1017 u82 82),(R u37 (R Z1888 u5 5) 37),Z2795⟩,⟨⟨(R u1 Z389 1),Z4014,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1213,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨⟨Z595,Z4086,Z595,Z595⟩,Z1436,Z2370,Z3328⟩,⟨Z779,(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),(R (R Z2642 u113 113) u116 116),Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3961,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1080,(R Z1931 u166 166),Z2829⟩,⟨⟨Z453,Z4032,Z453,Z453⟩,(R u57 Z1250 57),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z656,Z4105,Z656,Z656⟩,Z1489,(R u43 Z2389 43),Z3420⟩,⟨(R u1 Z821 1),Z1653,Z2660,Z3868⟩⟩,⟨⟨⟨Z186,Z3979,Z186,Z186⟩,(R u7 Z1139 7),(R u101 (R u71 Z1988 71) 101),(R u128 Z2887 128)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4049,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R (R Z1338 u82 82) u122 122),(R u37 Z2281 37),(R u128 Z3293 128)⟩,⟨⟨Z705,Z4130,Z705,Z705⟩,Z1535,Z2472,Z3500⟩,⟨Z880,Z1732,(R u101 Z2729 101),Z3909⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3996,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1191,Z2060,(R u121 Z2944 121)⟩,⟨⟨Z548,Z4067,Z548,Z548⟩,Z1392,Z2343,(R u128 Z3309 128)⟩,⟨⟨Z758,Z4156,Z758,Z758⟩,Z1583,(R (R Z2563 u58 58) u178 178),Z3644⟩,⟨Z943,Z1830,Z2772,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3948,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1021 u116 116),(R u101 Z1892 101),Z2800⟩,⟨⟨(R u1 Z398 1),Z4018,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1222,Z2148,Z3129⟩,⟨⟨Z599,Z4092,Z599,Z599⟩,Z1440,Z2374,Z3357⟩,⟨Z787,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2648,Z3767⟩⟩,⟨⟨⟨Z141,Z3965,Z141,Z141⟩,(R (R Z1100 u30 30) u150 150),(R u101 Z1935 101),Z2843⟩,⟨⟨Z457,Z4036,Z457,Z457⟩,(R u121 Z1265 121),Z2263,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z682,Z4110,Z682,Z682⟩,Z1496,Z2406,Z3443⟩,⟨(R u1 Z830 1),(R u37 (R u1 Z1677 1) 37),Z2664,Z3897⟩⟩,⟨⟨⟨Z264,Z3983,Z264,Z264⟩,(R u71 Z1163 71),Z2022,(R u57 Z2923 57)⟩,⟨⟨Z496,Z4053,Z496,Z496⟩,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R u101 Z2311 101),(R u128 Z3297 128)⟩,⟨⟨(R u7 Z716 7),Z4136,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1539,(R u57 Z2490 57),Z3521⟩,⟨Z884,Z1752,Z2755,Z3913⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4000,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1196,(R u57 Z2070 57),(R u121 Z3029 121)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4073,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1423,Z2347,(R u128 Z3314 128)⟩,⟨⟨Z765,Z4160,Z765,Z765⟩,Z1588,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3663⟩,⟨(R Z964 u81 81),(R (R Z1843 u44 44) u164 164),Z2778,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3953,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1046 u5 5),(R u101 Z1901 101),Z2808⟩,⟨⟨Z441,Z4022,Z441,Z441⟩,Z1226,(R Z2167 u122 122),(R u121 Z3138 121)⟩,⟨⟨(R Z623 u5 5),Z4096,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1446,Z2378,Z3384⟩,⟨Z797,(R u128 Z1641 128),Z2652,Z3813⟩⟩,⟨⟨⟨Z158,Z3969,Z158,Z158⟩,Z1112,(R u101 Z1939 101),Z2863⟩,⟨⟨Z461,Z4040,Z461,Z461⟩,Z1288,Z2267,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z691,Z4114,Z691,Z691⟩,Z1527,Z2444,Z3469⟩,⟨Z869,(R u101 (R u65 Z1703 65) 101),Z2700,Z3901⟩⟩,⟨⟨⟨Z293,Z3987,Z293,Z293⟩,(R u71 Z1174 71),Z2029,(R u57 Z2927 57)⟩,⟨⟨(R u43 Z509 43),Z4058,(R u43 Z509 43),(R u43 Z509 43)⟩,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2332,(R u128 Z3301 128)⟩,⟨⟨(R u71 Z733 71),Z4147,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1543,(R u57 Z2503 57),Z3548⟩,⟨Z917,Z1765,Z2762,Z3918⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4004,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1200,(R u121 Z2096 121),Z3052⟩,⟨⟨Z577,Z4077,Z577,Z577⟩,Z1428,Z2353,Z3318⟩,⟨⟨Z771,Z4164,Z771,Z771⟩,Z1592,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3670⟩,⟨Z973,Z1866,Z2784,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3941,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1874 37),Z2792⟩,⟨⟨(R u7 Z344 7),Z4011,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1209,Z2135,(R u57 Z3110 57)⟩,⟨⟨Z591,Z4083,Z591,Z591⟩,Z1433,Z2365,Z3324⟩,⟨Z776,Z1603,(R (R Z2616 u59 59) u179 179),Z3742⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1075 u69 69) u81 81),(R u37 Z1910 37),Z2817⟩,⟨⟨Z450,Z4029,Z450,Z450⟩,(R u57 Z1244 57),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4101,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R (R (R Z1471 u30 30) u31 31) u157 157),(R u43 Z2383 43),Z3412⟩,⟨Z808,(R u128 Z1650 128),Z2657,Z3825⟩⟩,⟨⟨⟨Z164,Z3976,Z164,Z164⟩,(R Z1128 u82 82),(R u37 (R u7 Z1971 7) 37),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z482,Z4046,Z482,Z482⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2273 u107 107),Z3263⟩,⟨⟨Z701,Z4124,Z701,Z701⟩,Z1532,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3491⟩,⟨Z877,Z1727,(R u37 Z2714 37),Z3906⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3993,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1184,Z2055,(R u121 Z2938 121)⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z4064,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,Z1389,Z2340,(R u128 Z3306 128)⟩,⟨⟨(R u71 Z748 71),Z4152,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1580,Z2551,Z3635⟩,⟨Z935,Z1818,Z2768,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3945,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1018 u82 82) u116 116),(R u101 Z1889 101),Z2796⟩,⟨⟨(R u1 Z392 1),Z4015,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1215,(R (R Z2142 u58 58) u170 170),(R u57 Z3117 57)⟩,⟨⟨Z596,Z4089,Z596,Z596⟩,Z1437,Z2371,Z3351⟩,⟨Z780,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R Z2643 u113 113) u116 116),Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3962,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1083,(R u101 Z1932 101),Z2830⟩,⟨⟨Z454,Z4033,Z454,Z454⟩,(R u57 Z1251 57),Z2260,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z665,Z4107,Z665,Z665⟩,Z1493,Z2392,Z3424⟩,⟨(R u1 Z823 1),Z1659,Z2661,Z3870⟩⟩,⟨⟨⟨Z187,Z3980,Z187,Z187⟩,(R u7 Z1141 7),(R u101 (R u71 Z1997 71) 101),(R u128 Z2894 128)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4050,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R (R Z1339 u82 82) u122 122),(R u37 Z2285 37),(R u128 Z3294 128)⟩,⟨⟨(R u7 Z707 7),Z4131,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1536,(R u128 Z2473 128),Z3501⟩,⟨Z881,Z1734,(R u101 Z2736 101),Z3910⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3997,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1193,Z2061,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z557,Z4068,Z557,Z557⟩,Z1393,Z2344,(R u128 Z3310 128)⟩,⟨⟨Z759,Z4157,Z759,Z759⟩,Z1584,(R (R Z2565 u58 58) u178 178),Z3645⟩,⟨Z948,Z1831,Z2773,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3949,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1022 u82 82) u116 116),(R u101 Z1895 101),Z2803⟩,⟨⟨(R u1 Z401 1),Z4019,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1223,Z2156,(R u121 Z3132 121)⟩,⟨⟨Z605,Z4093,Z605,Z605⟩,Z1442,Z2375,Z3359⟩,⟨Z790,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2649,Z3769⟩⟩,⟨⟨⟨Z155,Z3966,Z155,Z155⟩,(R (R Z1102 u30 30) u150 150),(R u101 Z1936 101),Z2856⟩,⟨⟨Z458,Z4037,Z458,Z458⟩,(R u121 Z1268 121),Z2264,(R Z3209 u122 122)⟩,⟨⟨Z685,Z4111,Z685,Z685⟩,Z1497,Z2435,Z3445⟩,⟨(R Z833 u145 145),(R u37 (R u1 Z1678 1) 37),Z2665,Z3898⟩⟩,⟨⟨⟨Z267,Z3984,Z267,Z267⟩,(R u71 Z1167 71),Z2025,(R u57 Z2924 57)⟩,⟨⟨(R u43 Z497 43),Z4054,(R u43 Z497 43),(R u43 Z497 43)⟩,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2325,(R u128 Z3298 128)⟩,⟨⟨(R u7 Z720 7),Z4137,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1540,(R u57 Z2493 57),Z3524⟩,⟨Z885,Z1755,Z2757,Z3914⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4001,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1197,(R u57 Z2074 57),(R u121 Z3036 121)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4074,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1424,Z2348,(R u128 Z3315 128)⟩,⟨⟨Z768,Z4161,Z768,Z768⟩,Z1589,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3665⟩,⟨(R Z966 u81 81),(R (R Z1844 u44 44) u164 164),Z2780,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3954,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1049 u5 5),(R u101 (R Z1904 u69 69) 101),Z2810⟩,⟨⟨Z443,Z4023,Z443,Z443⟩,Z1227,(R Z2168 u122 122),(R u121 Z3142 121)⟩,⟨⟨(R Z625 u5 5),Z4097,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1447,Z2379,Z3385⟩,⟨Z798,(R u128 Z1642 128),Z2653,Z3816⟩⟩,⟨⟨⟨Z160,Z3971,Z160,Z160⟩,(R Z1123 u82 82),(R u101 Z1940 101),Z2866⟩,⟨⟨Z462,Z4041,Z462,Z462⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2268,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨⟨Z693,Z4115,Z693,Z693⟩,Z1528,Z2450,Z3470⟩,⟨Z871,Z1712,(R u37 Z2703 37),Z3902⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3988,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u71 Z1175 71),Z2031,(R u57 Z2928 57)⟩,⟨⟨(R u43 Z512 43),Z4059,(R u43 Z512 43),(R u43 Z512 43)⟩,Z1374,Z2333,(R u128 Z3302 128)⟩,⟨⟨(R u71 Z736 71),Z4148,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1544,Z2511,Z3551⟩,⟨Z918,(R u43 Z1773 43),Z2764,Z3919⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4005,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1201,(R (R Z2112 u73 73) u107 107),(R u128 Z3097 128)⟩,⟨⟨Z579,Z4078,Z579,Z579⟩,Z1429,Z2354,Z3319⟩,⟨⟨Z772,Z4165,Z772,Z772⟩,Z1594,Z2594,Z3689⟩,⟨Z982,(R Z1867 u116 116),Z2786,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3942,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1002,(R u37 Z1875 37),Z2793⟩,⟨⟨(R u71 Z365 71),Z4012,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1210,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨⟨Z593,Z4084,Z593,Z593⟩,Z1434,Z2367,Z3325⟩,⟨Z777,Z1605,(R (R Z2618 u59 59) u179 179),Z3743⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3959,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1076,(R u37 Z1911 37),Z2821⟩,⟨⟨Z451,Z4030,Z451,Z451⟩,(R u57 Z1245 57),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3158⟩,⟨⟨Z652,Z4102,Z652,Z652⟩,(R (R Z1473 u31 31) u157 157),Z2385,Z3415⟩,⟨(R u1 Z814 1),(R u128 Z1651 128),Z2658,Z3854⟩⟩,⟨⟨⟨Z184,Z3977,Z184,Z184⟩,(R u7 Z1132 7),(R u37 (R u7 Z1973 7) 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z485,Z4047,Z485,Z485⟩,(R (R Z1336 u82 82) u122 122),(R Z2274 u107 107),(R u128 Z3291 128)⟩,⟨⟨Z702,Z4125,Z702,Z702⟩,Z1533,(R u128 Z2464 128),Z3495⟩,⟨Z878,Z1728,(R u37 Z2716 37),Z3907⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3994,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1187,Z2056,(R u121 Z2940 121)⟩,⟨⟨Z546,Z4065,Z546,Z546⟩,Z1390,Z2341,(R u128 Z3307 128)⟩,⟨⟨(R u71 Z751 71),Z4153,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1581,Z2560,Z3639⟩,⟨Z938,Z1819,Z2770,Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1019 u82 82) u116 116),(R u101 Z1890 101),Z2797⟩,⟨⟨(R u1 Z395 1),Z4016,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1219,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨⟨Z597,Z4090,Z597,Z597⟩,Z1438,Z2372,Z3352⟩,⟨Z782,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R Z2644 u113 113) u116 116),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3963,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1089,(R u101 Z1933 101),Z2832⟩,⟨⟨Z455,Z4034,Z455,Z455⟩,(R u57 Z1253 57),Z2261,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4108,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,Z1494,(R u43 Z2394 43),Z3425⟩,⟨(R u1 Z827 1),(R u37 (R u1 Z1666 1) 37),Z2662,Z3895⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3981,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u7 Z1145 7),(R u101 (R u71 Z2000 71) 101),(R u128 Z2900 128)⟩,⟨⟨Z493,Z4051,Z493,Z493⟩,(R (R Z1340 u82 82) u122 122),(R Z2299 u173 173),(R u128 Z3295 128)⟩,⟨⟨(R u7 Z710 7),Z4133,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1537,(R u128 Z2475 128),Z3505⟩,⟨Z882,Z1735,Z2753,Z3911⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3998,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1194,Z2064,(R u121 Z3026 121)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4070,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1421,Z2345,(R u128 Z3311 128)⟩,⟨⟨Z761,Z4158,Z761,Z761⟩,Z1585,(R (R Z2567 u58 58) u178 178),Z3647⟩,⟨Z952,(R (R Z1839 u44 44) u164 164),Z2776,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3950,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1034,(R u101 Z1898 101),Z2806⟩,⟨⟨(R Z410 u137 137),Z4020,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1224,(R Z2164 u122 122),(R u121 Z3136 121)⟩,⟨⟨Z609,Z4094,Z609,Z609⟩,Z1444,Z2376,Z3372⟩,⟨Z795,(R u128 Z1636 128),Z2650,Z3774⟩⟩,⟨⟨⟨Z156,Z3967,Z156,Z156⟩,Z1105,(R u101 Z1937 101),Z2859⟩,⟨⟨Z459,Z4038,Z459,Z459⟩,(R u121 Z1274 121),Z2265,Z3211⟩,⟨⟨Z687,Z4112,Z687,Z687⟩,Z1498,Z2437,Z3446⟩,⟨Z866,(R u101 (R u65 Z1692 65) 101),Z2666,Z3899⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3985,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1169 71),Z2026,(R u57 Z2925 57)⟩,⟨⟨Z499,Z4055,Z499,Z499⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2329,(R u128 Z3299 128)⟩,⟨⟨(R u7 Z723 7),Z4138,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1541,(R u57 Z2497 57),Z3525⟩,⟨Z887,(R Z1760 u66 66),Z2758,Z3915⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4002,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1198,(R u57 (R u43 Z2076 43) 57),(R u121 Z3038 121)⟩,⟨⟨Z573,Z4075,Z573,Z573⟩,Z1425,Z2349,(R u128 Z3316 128)⟩,⟨⟨Z769,Z4162,Z769,Z769⟩,Z1590,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3666⟩,⟨Z970,Z1851,Z2781,Z3934⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3955,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1051,(R u37 Z1906 37),Z2811⟩,⟨⟨Z444,Z4025,Z444,Z444⟩,Z1235,(R Z2169 u122 122),(R u121 Z3143 121)⟩,⟨⟨Z628,Z4098,Z628,Z628⟩,(R (R (R Z1468 u30 30) u31 31) u157 157),Z2380,Z3386⟩,⟨Z800,Z1644,Z2654,Z3820⟩⟩,⟨⟨⟨Z161,Z3973,Z161,Z161⟩,(R Z1124 u82 82),(R u101 Z1941 101),Z2869⟩,⟨⟨Z465,Z4043,Z465,Z465⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2269,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨⟨Z694,Z4118,Z694,Z694⟩,Z1529,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3472⟩,⟨Z873,Z1723,(R u37 Z2706 37),Z3903⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3989,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1177,Z2033,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z514,Z4060,Z514,Z514⟩,Z1378,Z2335,(R u128 Z3303 128)⟩,⟨⟨(R u71 Z739 71),Z4149,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1545,Z2541,Z3613⟩,⟨Z919,Z1788,Z2765,Z3920⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4006,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1202,Z2117,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z581,Z4079,Z581,Z581⟩,Z1430,Z2359,Z3321⟩,⟨⟨Z773,Z4167,Z773,Z773⟩,Z1595,Z2607,Z3690⟩,⟨(R (R Z992 u28 28) u148 148),(R Z1868 u116 116),Z2788,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3943,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1004,(R u37 Z1883 37),Z2794⟩,⟨⟨Z386,Z4013,Z386,Z386⟩,Z1212,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨⟨Z594,Z4085,Z594,Z594⟩,Z1435,Z2368,Z3327⟩,⟨Z778,Z1606,(R (R Z2641 u113 113) u116 116),Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3960,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1077,(R u37 Z1913 37),Z2824⟩,⟨⟨Z452,Z4031,Z452,Z452⟩,(R u57 Z1248 57),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3166⟩,⟨⟨Z653,Z4103,Z653,Z653⟩,Z1487,(R u43 Z2388 43),Z3417⟩,⟨(R u1 Z817 1),(R u128 Z1652 128),Z2659,Z3866⟩⟩,⟨⟨⟨Z185,Z3978,Z185,Z185⟩,(R u7 Z1135 7),(R u37 (R u7 Z1974 7) 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4048,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R Z1337 u122 122),(R u37 Z2278 37),(R u128 Z3292 128)⟩,⟨⟨Z704,Z4128,Z704,Z704⟩,Z1534,(R u128 Z2471 128),Z3496⟩,⟨Z879,Z1729,(R u37 Z2719 37),Z3908⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3995,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1189,Z2058,(R u121 Z2941 121)⟩,⟨⟨Z547,Z4066,Z547,Z547⟩,Z1391,Z2342,(R u128 Z3308 128)⟩,⟨⟨Z754,Z4154,Z754,Z754⟩,Z1582,(R (R Z2562 u58 58) u178 178),Z3641⟩,⟨Z940,Z1822,Z2771,Z3927⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3947,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R (R Z1020 u82 82) u116 116),(R u101 Z1891 101),Z2799⟩,⟨⟨(R u1 Z396 1),Z4017,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1221,Z2144,(R u57 Z3123 57)⟩,⟨⟨Z598,Z4091,Z598,Z598⟩,Z1439,Z2373,Z3353⟩,⟨Z785,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R Z2646 u113 113),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3964,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1934 101),Z2837⟩,⟨⟨Z456,Z4035,Z456,Z456⟩,(R u57 Z1254 57),Z2262,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨Z680,Z4109,Z680,Z680⟩,Z1495,(R u43 Z2401 43),Z3427⟩,⟨(R u1 Z828 1),(R u37 (R u1 Z1672 1) 37),Z2663,Z3896⟩⟩,⟨⟨⟨Z247,Z3982,Z247,Z247⟩,(R u7 Z1148 7),Z2011,(R Z2908 u116 116)⟩,⟨⟨Z494,Z4052,Z494,Z494⟩,Z1341,(R u101 Z2310 101),(R u128 Z3296 128)⟩,⟨⟨(R u7 Z714 7),Z4135,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1538,Z2483,Z3506⟩,⟨Z883,Z1749,Z2754,Z3912⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3999,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1195,(R u57 (R u43 Z2067 43) 57),(R u121 Z3027 121)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4072,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1422,Z2346,(R u128 Z3313 128)⟩,⟨⟨Z764,Z4159,Z764,Z764⟩,Z1586,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3661⟩,⟨Z961,(R (R Z1842 u44 44) u164 164),Z2777,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1041,(R u101 Z1899 101),Z2807⟩,⟨⟨Z440,Z4021,Z440,Z440⟩,Z1225,(R Z2166 u122 122),(R u121 Z3137 121)⟩,⟨⟨(R Z621 u5 5),Z4095,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1445,Z2377,Z3382⟩,⟨Z796,(R u128 Z1639 128),Z2651,Z3811⟩⟩,⟨⟨⟨Z157,Z3968,Z157,Z157⟩,Z1106,(R u101 Z1938 101),Z2862⟩,⟨⟨Z460,Z4039,Z460,Z460⟩,(R (R Z1282 u73 73) u81 81),Z2266,Z3225⟩,⟨⟨Z690,Z4113,Z690,Z690⟩,Z1499,Z2439,Z3449⟩,⟨Z868,(R u101 (R u65 Z1698 65) 101),Z2667,Z3900⟩⟩,⟨⟨⟨Z287,Z3986,Z287,Z287⟩,(R u71 Z1172 71),Z2028,(R u57 Z2926 57)⟩,⟨⟨(R u43 Z503 43),Z4056,(R u43 Z503 43),(R u43 Z503 43)⟩,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2330,(R u128 Z3300 128)⟩,⟨⟨(R (R Z728 u31 31) u143 143),Z4139,(R (R Z728 u31 31) u143 143),(R (R Z728 u31 31) u143 143)⟩,Z1542,(R u57 Z2499 57),Z3545⟩,⟨Z889,(R Z1761 u66 66),Z2760,Z3916⟩⟩,⟨⟨⟨Z334,Z4003,Z334,Z334⟩,Z1199,(R u57 (R u43 Z2080 43) 57),(R u121 Z3040 121)⟩,⟨⟨Z574,Z4076,Z574,Z574⟩,Z1426,Z2351,Z3317⟩,⟨⟨Z770,Z4163,Z770,Z770⟩,Z1591,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3668⟩,⟨Z971,(R Z1865 u116 116),Z2783,Z3935⟩⟩⟩,⟨⟨⟨⟨Z88,Z3956,Z88,Z88⟩,Z1058,(R u37 Z1907 37),Z2813⟩,⟨⟨Z446,Z4027,Z446,Z446⟩,(R u57 Z1239 57),(R u43 Z2183 43),(R u121 Z3144 121)⟩,⟨⟨Z635,Z4099,Z635,Z635⟩,(R (R (R Z1469 u30 30) u31 31) u157 157),Z2381,Z3388⟩,⟨Z801,(R u128 Z1647 128),Z2655,Z3823⟩⟩,⟨⟨⟨Z162,Z3974,Z162,Z162⟩,Z1126,Z1958,Z2875⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2270 u107 107),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨⟨Z696,Z4120,Z696,Z696⟩,Z1530,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3475⟩,⟨Z875,Z1724,(R u37 Z2710 37),Z3904⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3990,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1182,Z2034,(R u121 Z2935 121)⟩,⟨⟨Z525,Z4061,Z525,Z525⟩,Z1385,Z2336,(R u128 Z3304 128)⟩,⟨⟨(R u71 Z742 71),Z4150,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1546,Z2547,Z3632⟩,⟨Z922,(R Z1813 u107 107),Z2766,Z3921⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4008,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1203,Z2124,Z3105⟩,⟨⟨Z587,Z4080,Z587,Z587⟩,Z1431,Z2361,Z3322⟩,⟨Z774,Z1597,Z2613,Z3691⟩,⟨(R (R Z994 u28 28) u148 148),(R Z1869 u116 116),Z2790,Z3939⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
