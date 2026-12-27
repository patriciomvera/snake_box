import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2264376 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506557) (lf 286725) (lf 286725)) (lf 123708011454617) (lf 680003) (lf 15638257833)) (node (node (lf 9887797121270329483268) (lf 139648446742556) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 89464347826477860678565896) (lf 14832771277) (lf 811059)) (node (node (lf 30238247673875) (lf 15033983072) (lf 30238247673875) (lf 30238247673875)) (lf 97318524526761) (lf 122060220711062) (lf 3211535)) (node (lf 88521223397517) (lf 106115557187757) (lf 140202699579551) (lf 3375433))) (node (node (node (lf 1409359877) (lf 12214919222) (lf 1409359877) (lf 1409359877)) (lf 2751766563) (lf 56630687899719) (lf 130857723322538)) (node (node (lf 1433759) (lf 102266124582956) (lf 1433759) (lf 1433759)) (lf 102816082665643) (lf 1712209) (lf 8523833451)) (node (node (lf 100615985488019) (lf 15033172047) (lf 100615985488019) (lf 100615985488019)) (lf 7084346957107568115856) (lf 119311441666201) (lf 3326235)) (node (lf 6375612447) (lf 69823350956079) (lf 123709890961617) (lf 3539285))) (node (node (node (lf 7231862348606289805445) (lf 15436144742) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 94569275629700) (lf 128107132035271) (lf 132507192090855)) (node (node (lf 11879456905) (lf 117659958689846) (lf 11879456905) (lf 11879456905)) (lf 8707709976289488486540) (lf 712787) (lf 115457101795695841518534718)) (node (node (lf 84628054252200188107210760) (lf 139653412798566) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1499191) (lf 6510321755) (lf 3326251)) (node (lf 1318945) (lf 140200686117047) (lf 7315726373) (lf 3375461))) (node (node (node (lf 79791760533807327459983364) (lf 117657945423896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 100617059360931) (lf 1925325) (lf 132507057856721)) (node (node (lf 1946329107) (lf 12885450816) (lf 1946329107) (lf 1946329107)) (lf 16040468655) (lf 1531274456344330260) (lf 3416479)) (node (lf 1269787) (lf 3825655849) (lf 53332690034719) (lf 3506487)) (node (lf 87046200935750735069642768) (lf 35737953509409) (lf 131407277777063) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (lf 8265006124671624773776) (lf 1613893) (lf 132506789159081)) (node (node (lf 112710479126669) (lf 105564391079976) (lf 112710479126669) (lf 112710479126669)) (lf 792726454291169416) (lf 15906611405) (lf 8523800663)) (node (node (lf 47832447000599) (lf 1966275) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849705) (lf 5973401625) (lf 3326223)) (node (lf 121508719763613) (lf 105565801365676) (lf 1843297) (lf 3162443))) (node (node (node (lf 2483200005) (lf 12886007872) (lf 2483200005) (lf 2483200005)) (lf 3020234789) (lf 7896134315035445444742) (lf 7315742765)) (node (node (lf 2214731789) (lf 117659287601196) (lf 2214731789) (lf 2214731789)) (lf 1053944579064422562) (lf 132505178579145) (lf 25502367852)) (node (node (lf 7895918115861830975622) (lf 1966159) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 417827) (lf 15101272217) (lf 3178785)) (node (lf 6375596055) (lf 69823216705591) (lf 1013431976714698912) (lf 3473751))) (node (node (node (lf 319495) (lf 17046757502) (lf 319495) (lf 319495)) (lf 30239724216359) (lf 119311039013001) (lf 140203907735727)) (node (node (lf 14027202705) (lf 139650191573046) (lf 14027202705) (lf 14027202705)) (lf 3288719403) (lf 5839151123) (lf 17114579134)) (node (lf 119307280507029) (lf 93696104730989123407855638) (lf 6510321693) (lf 3178801)) (node (lf 53328528793625) (lf 105015911309471) (lf 1603340847951921188) (lf 3506533))) (node (node (node (lf 92919001325701) (lf 139648178307096) (lf 92919001325701) (lf 92919001325701)) (lf 8486285992611741450374) (lf 1925339) (lf 8892402629997261095088)) (node (node (lf 1677893637) (lf 13893107776) (lf 1677893637) (lf 1677893637)) (lf 12819226791) (lf 103367511432038939215151126) (lf 3514795)) (node (lf 87421711769747) (lf 4362543145) (lf 69825364451415) (lf 3522875)) (node (lf 123705863954589) (lf 1441187619047604256) (lf 127558852591782) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 10200743943) (lf 1204359) (lf 1204359)) (lf 6644129827) (lf 4899512325) (lf 7315742819)) (node (node (lf 918828891648401540) (lf 11274936360) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044931881915941000) (lf 663631) (lf 7986667575)) (node (node (lf 84022336846697872777953286) (lf 13893173320) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030833321) (lf 6510288969) (lf 3375385)) (node (lf 8117288054694580748428) (lf 1564735) (lf 12986944728738600517712) (lf 3342667))) (node (node (node (lf 10000343173) (lf 1695751) (lf 10000343173) (lf 10000343173)) (lf 3020201989) (lf 44535120453701) (lf 132507057873069)) (node (node (lf 3288604689) (lf 139649520484396) (lf 3288604689) (lf 3288604689)) (lf 11068532859376786292772) (lf 132506252353737) (lf 2089087)) (node (node (lf 31337759301653) (lf 123159664394326) (lf 31337759301653) (lf 31337759301653)) (lf 3825623077) (lf 6376104027) (lf 3309863)) (node (lf 12819112095) (lf 69823216672799) (lf 876643) (lf 3277151))) (node (node (node (lf 1368199) (lf 100065759117336) (lf 1368199) (lf 1368199)) (lf 56628540203047) (lf 8560226109437932765320) (lf 9372026984762366017742)) (node (node (lf 3422724115) (lf 109963645616186) (lf 3422724115) (lf 3422724115)) (lf 4228243499) (lf 6241804309) (lf 3195139)) (node (lf 119307280490633) (lf 105015642742935) (lf 761885) (lf 3424565)) (node (lf 53328528777241) (lf 140200551833775) (lf 1892455) (lf 3457383))) (node (node (node (lf 110511187435657) (lf 102265050841116) (lf 110511187435657) (lf 110511187435657)) (lf 22542605918217) (lf 7315529805) (lf 1007735)) (node (node (lf 1946329093) (lf 16107700288) (lf 1946329093) (lf 1946329093)) (lf 1450033) (lf 122610110881991) (lf 3211529)) (node (lf 120409073885339) (lf 11585104751532957909034) (lf 105785658223678075989245982) (lf 3408193)) (node (lf 88521223381137) (lf 869299194305052832) (lf 7047274569) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 11275395112) (lf 1597603) (lf 1597603)) (lf 11476983971) (lf 112163609419970) (lf 7181459499)) (node (node (lf 1187975) (lf 126455112319016) (lf 1187975) (lf 1187975)) (lf 32438747488291) (lf 1712335) (lf 1040507)) (node (node (lf 118207768879251) (lf 16107765832) (lf 118207768879251) (lf 118207768879251)) (lf 106114751733905) (lf 123709622509769) (lf 3522841)) (node (lf 1302559) (lf 69823350956091) (lf 12986944727638820388896) (lf 3391829))) (node (node (node (lf 11074117765) (lf 14362402902) (lf 11074117765) (lf 11074117765)) (lf 95119098552453) (lf 99135754527523827993837576) (lf 69826438324327)) (node (node (lf 10805715085) (lf 13087719478) (lf 10805715085) (lf 10805715085)) (lf 130304812884133) (lf 8855446076609906966728) (lf 14093884496544902529086)) (node (node (lf 31338296188937) (lf 126458870415456) (lf 31338296188937) (lf 31338296188937)) (lf 169328549183508) (lf 14967070875) (lf 3457321)) (node (lf 14966579355) (lf 106115691405471) (lf 7315726435) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 13087473688) (lf 22541666230281) (lf 22541666230281)) (lf 127004935774371) (lf 630851) (lf 9372022478413690945710)) (node (node (lf 84672462880915) (lf 123157785346106) (lf 84672462880915) (lf 84672462880915)) (lf 7449600047) (lf 6241689621) (lf 3285391)) (node (lf 972865490711134356) (lf 12282282134) (lf 121510666272924) (lf 3359031)) (node (lf 53328528744465) (lf 9371806279240076607646) (lf 108203214782563847118798886) (lf 3211631))) (node (node (node (lf 7379382255801213173892) (lf 117658213859356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 57727112224777) (lf 5167947789) (lf 1007715)) (node (node (lf 86321931657349) (lf 1695811) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605713) (lf 122060287959238) (lf 3195149)) (node (lf 981886983952621714) (lf 104466222637210) (lf 123710025162911) (lf 3547567)) (node (lf 123705863938193) (lf 106115624206496) (lf 16175145191) (lf 3391869))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (lf 123708011454609) (lf 811075) (lf 128108608430249)) (node (node (lf 9887797121271134814221) (lf 94569274638376) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 92919941079177) (lf 15906513101) (lf 679987)) (node (node (lf 47830433718291) (lf 15435874371) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783085) (lf 1777753) (lf 3244303)) (node (lf 121506572230805) (lf 106115557187741) (lf 8265145767599913156766) (lf 3408201))) (node (node (node (lf 2483101701) (lf 12482723847) (lf 2483101701) (lf 2483101701)) (lf 3020202019) (lf 98530627489893313900199942) (lf 1941613)) (node (node (lf 1695903) (lf 105564659515436) (lf 1695903) (lf 1695903)) (lf 102815948431523) (lf 53331750395977) (lf 8523833435)) (node (node (lf 118209782145171) (lf 15034081376) (lf 118209782145171) (lf 118209782145171)) (lf 8855234388183685070992) (lf 14564384921) (lf 3440925)) (node (lf 4228112411) (lf 69823350956063) (lf 123709622460577) (lf 3359063))) (node (node (node (lf 1105927) (lf 1966087) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 119310502125705) (lf 140203907735787)) (node (node (lf 14026940553) (lf 123157516910646) (lf 14026940553) (lf 14026940553)) (lf 8707709974640019669132) (lf 745555) (lf 140203773386943)) (node (node (lf 84628054252200188107194376) (lf 17047617662) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339772698647) (lf 761947) (lf 3440941)) (node (lf 18144022470681) (lf 140200686117039) (lf 7046996005) (lf 3391845))) (node (node (node (lf 79791760605864921497911300) (lf 123155503644696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005875298467) (lf 1794255) (lf 132506789224625)) (node (node (lf 172051) (lf 13087801408) (lf 172051) (lf 172051)) (lf 11745452199) (lf 1531274456746983444) (lf 3449251)) (node (lf 32437673631771) (lf 3825655833) (lf 69825498701911) (lf 3522871)) (node (lf 87046201075363972919820304) (lf 11806208975238511067168) (lf 128108608413863) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (lf 2617548835) (lf 5167980613) (lf 15638012073)) (node (node (lf 112711552868493) (lf 11274838056) (lf 112711552868493) (lf 112711552868493)) (lf 1044931881915957412) (lf 14832738445) (lf 8523800631)) (node (node (lf 47830836371475) (lf 17046683715) (lf 47830836371475) (lf 47830836371475)) (lf 132504104607919) (lf 53332287348809) (lf 3211543)) (node (lf 121508719730837) (lf 105565801365660) (lf 53332690051153) (lf 3195211))) (node (node (node (lf 4630814725) (lf 1597575) (lf 4630814725) (lf 4630814725)) (lf 2751766533) (lf 8486430125394151096454) (lf 893005)) (node (node (lf 2214731785) (lf 123156845821996) (lf 2214731785) (lf 2214731785)) (lf 1417261) (lf 132506252353741) (lf 25502367836)) (node (node (lf 7896026205551422750854) (lf 1966287) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 417811) (lf 14564270233) (lf 3457315)) (node (lf 6375858207) (lf 69823216705583) (lf 1013431976446263456) (lf 3490135))) (node (node (node (lf 581639) (lf 85772107743256) (lf 581639) (lf 581639)) (lf 56628540153895) (lf 128107132035209) (lf 140203773485287)) (node (node (lf 7674638256168252833928) (lf 105565599039546) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 5973368901) (lf 140203706269886)) (node (lf 88520954929289) (lf 93696104703966975552176150) (lf 6510321741) (lf 3309873)) (node (lf 53330676293663) (lf 140200551866551) (lf 1603338648525766692) (lf 3539301))) (node (node (node (lf 110511187370117) (lf 92369446043676) (lf 110511187370117) (lf 110511187370117)) (lf 8486322024707295297670) (lf 1053962173398220994) (lf 1085498367919390896)) (node (node (lf 1677893637) (lf 117660629778496) (lf 1677893637) (lf 1677893637)) (lf 16040452263) (lf 103367511405016791359471638) (lf 3547567)) (node (lf 102815008792731) (lf 4362543129) (lf 69825364418591) (lf 3277119)) (node (lf 106113677910169) (lf 11806208975238511067168) (lf 1071984270166769830) (lf 3539315)))) (node (node (node (node (lf 1335431) (lf 10201653272) (lf 1335431) (lf 1335431)) (lf 87650737709102135901454371) (lf 4899512325) (lf 7315742763)) (node (node (lf 253969) (lf 13892911144) (lf 253969) (lf 253969)) (lf 1400875) (lf 647239) (lf 13798732086115580952630)) (node (node (lf 84023517438318590189256710) (lf 117661166649416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766673) (lf 6510288921) (lf 3408153)) (node (lf 8117414157133615939732) (lf 35738356244535) (lf 12986944728738600517664) (lf 3178833))) (node (node (node (lf 11074084997) (lf 1105999) (lf 11074084997) (lf 11074084997)) (lf 368677) (lf 40136939708425) (lf 132507057627309)) (node (node (lf 5436088337) (lf 102266795671606) (lf 5436088337) (lf 5436088337)) (lf 11068532859376786243596) (lf 123709085524113) (lf 69827243663455)) (node (node (lf 18143619768329) (lf 126458199326806) (lf 18143619768329) (lf 18143619768329)) (lf 3825623061) (lf 6376087579) (lf 3375401)) (node (lf 14966595743) (lf 96114251522628260181950494) (lf 811043) (lf 3318163))) (node (node (node (lf 1630343) (lf 102264782405656) (lf 1630343) (lf 1630343)) (lf 88858040197222780681601030) (lf 8560262138234951729288) (lf 8855513644349823500462)) (node (node (lf 1812127763) (lf 12482895930) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 5570600981) (lf 3227907)) (node (lf 119307817394313) (lf 104465886920854) (lf 123709890977949) (lf 3473717)) (node (lf 35736342732817) (lf 140200551833759) (lf 61029808365639) (lf 3506535))) (node (node (node (lf 110512261177481) (lf 105563585773596) (lf 110512261177481) (lf 110512261177481)) (lf 57727112241189) (lf 5436448781) (lf 974947)) (node (node (lf 237589) (lf 139650862661696) (lf 237589) (lf 237589)) (lf 35737416622125) (lf 122610110881943) (lf 3227913)) (node (lf 102815008776339) (lf 11585104751532957909018) (lf 123710025195735) (lf 3440961)) (node (lf 106113677893785) (lf 106115624304816) (lf 7047274537) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 11543085063) (lf 873787397950718084) (lf 873787397950718084)) (lf 93469629776035) (lf 109964384813188) (lf 109412288176133265261609002)) (node (node (lf 1302673) (lf 16107503656) (lf 1302673) (lf 1302673)) (lf 10994736874783114616866) (lf 1695943) (lf 1007723)) (node (node (lf 100615985504407) (lf 139651399532616) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607913) (lf 15101272279) (lf 3195163)) (node (lf 2214846491) (lf 35738356211759) (lf 123710025212121) (lf 3424597))) (node (node (node (lf 11074183301) (lf 15033171975) (lf 11074183301) (lf 11074183301)) (lf 94569275629730) (lf 99135754527527676485877768) (lf 69826438291503)) (node (node (lf 11879456909) (lf 109963377180726) (lf 11879456909) (lf 11879456909)) (lf 130303739076749) (lf 8265082710607389065360) (lf 14093884496544902398014)) (node (node (lf 84626873552489231146975240) (lf 16107962464) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1387139474911428628) (lf 122060556427418) (lf 3522857)) (node (lf 12819095703) (lf 140200686117051) (lf 7047241797) (lf 3440993))) (node (node (node (lf 40134926016521) (lf 109961363914776) (lf 40134926016521) (lf 40134926016521)) (lf 100617059377319) (lf 12175328519692063703106) (lf 132507192107241)) (node (node (lf 1220629) (lf 126456320278586) (lf 1220629) (lf 1220629)) (lf 11879702699) (lf 1531274456747098180) (lf 3293443)) (node (lf 972861642219094152) (lf 104465886920854) (lf 1826911) (lf 3408183)) (node (lf 53330676293657) (lf 1581121) (lf 108203214755541699262988326) (lf 3285391))) (node (node (node (lf 7379454313395251101828) (lf 123155772080156) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 89462576903014139050622984) (lf 7315628109) (lf 1007699)) (node (node (lf 83572884127876) (lf 14362001475) (lf 83572884127876) (lf 83572884127876)) (lf 35737416572945) (lf 122060287959190) (lf 3244301)) (node (lf 1286173) (lf 855787295844155546) (lf 140202833862815) (lf 3211591)) (node (lf 123708011454621) (lf 106115489988768) (lf 132506789404873) (lf 3416479))))) (node (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (lf 7084274890716363292816) (lf 1614019) (lf 16175145161)) (node (node (lf 86321394720901) (lf 100066832859176) (lf 86321394720901) (lf 86321394720901)) (lf 128104984289447) (lf 14832738501) (lf 13651140118577370775602)) (node (node (lf 30238650343447) (lf 15436636262) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849709) (lf 6510288983) (lf 3260687)) (node (lf 121508719730843) (lf 103916399599773) (lf 9371954918371161129118) (lf 3457353))) (node (node (node (lf 4630585349) (lf 12483354682) (lf 4630585349) (lf 4630585349)) (lf 303139) (lf 98531217785703672605851654) (lf 893035)) (node (node (lf 927837191354318982) (lf 109962706092076) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167038635) (lf 53331750363153) (lf 8523833403)) (node (node (lf 118209782210711) (lf 15435874383) (lf 118209782210711) (lf 118209782210711)) (lf 450611) (lf 15101272265) (lf 3490077)) (node (lf 6375596059) (lf 34638576148527) (lf 1013431976714764496) (lf 3408215))) (node (node (node (lf 73735) (lf 1966215) (lf 73735) (lf 73735)) (lf 30239321546787) (lf 128106595147913) (lf 140203907735783)) (node (node (lf 11879587985) (lf 126456051843126) (lf 11879587985) (lf 11879587985)) (lf 8707709976289488437388) (lf 679955) (lf 17114710238)) (node (lf 88520954929301) (lf 93694038668630720082395158) (lf 6510321741) (lf 3457325)) (node (lf 35736342749213) (lf 140200686117023) (lf 7315431461) (lf 3424613))) (node (node (node (lf 84122371432581) (lf 126454038577176) (lf 84122371432581) (lf 84122371432581)) (lf 127005875364007) (lf 1925327) (lf 1085498367919587536)) (node (node (lf 1946361877) (lf 109964048269376) (lf 1946361877) (lf 1946361877)) (lf 12819226795) (lf 1761367) (lf 3457285)) (node (lf 10404368998033204142098) (lf 35737953558569) (lf 53332690001951) (lf 3359035)) (node (lf 88521357631641) (lf 1441187619047669808) (lf 130857454854342) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (lf 2885984291) (lf 5167980613) (lf 1080992019110232232)) (node (node (lf 95118293049477) (lf 13087604776) (lf 95118293049477) (lf 95118293049477)) (lf 1044928033423917192) (lf 8707854109071898083468) (lf 7986798679)) (node (node (lf 47832446984211) (lf 17047249022) (lf 47832446984211) (lf 47832446984211)) (lf 106114751766697) (lf 53332287348761) (lf 3227927)) (node (lf 121508719730829) (lf 103916332482716) (lf 53332690051105) (lf 3244363))) (node (node (node (lf 78582687194285503361908741) (lf 13422362631) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 335909) (lf 8486466157489704943750) (lf 892973)) (node (node (lf 3288473609) (lf 126455380754476) (lf 3288473609) (lf 3288473609)) (lf 59926672416781) (lf 123709085556881) (lf 208915397443676)) (node (node (lf 1253401) (lf 17046683727) (lf 1253401) (lf 1253401)) (lf 3959873587) (lf 1008925627905540248) (lf 3227943)) (node (lf 10805829787) (lf 69823216705567) (lf 1013430876934635680) (lf 3539287))) (node (node (node (lf 1122439) (lf 92369177608216) (lf 1122439) (lf 1122439)) (lf 30239724199971) (lf 8560262142083443769540) (lf 140203773485231)) (node (node (lf 1204243) (lf 12482797626) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 5973368853) (lf 140203706269886)) (node (lf 119307817394327) (lf 93696104730989123407757334) (lf 6510321693) (lf 3375413)) (node (lf 18143888220177) (lf 140200551866543) (lf 1603340847549022244) (lf 3359079))) (node (node (node (lf 110512261111941) (lf 94568469331996) (lf 110512261111941) (lf 110512261111941)) (lf 1384489) (lf 1679437) (lf 1085498367650955440)) (node (node (lf 204821) (lf 123158187999296) (lf 204821) (lf 204821)) (lf 16040583343) (lf 103367511432038939215052822) (lf 3383707)) (node (lf 102814874558611) (lf 3825541145) (lf 105784551419033653416149022) (lf 3350935)) (node (lf 123705863954585) (lf 1441187618644951072) (lf 130857387475110) (lf 3228023)))) (node (node (node (node (lf 1335443) (lf 10470088732) (lf 1335443) (lf 1335443)) (lf 11208532131) (lf 630853) (lf 7449960547)) (node (node (lf 385055) (lf 117659019165736) (lf 385055) (lf 385055)) (lf 32438747504683) (lf 778319) (lf 1908953)) (node (node (lf 84023517546408279781031942) (lf 123158724870216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132504104607917) (lf 5973286937) (lf 3424537)) (node (lf 8117414157133615939724) (lf 35738356244527) (lf 12986944728738600452128) (lf 3342673))) (node (node (node (lf 13221568645) (lf 1695879) (lf 13221568645) (lf 13221568645)) (lf 303109) (lf 57729796874309) (lf 130307833036972)) (node (node (lf 5436219409) (lf 105565330604086) (lf 5436219409) (lf 5436219409)) (lf 103915728511147) (lf 132505178546321) (lf 69826438225983)) (node (node (lf 31338296188951) (lf 16107880534) (lf 31338296188951) (lf 31338296188951)) (lf 3825508373) (lf 14967087323) (lf 3408169)) (node (lf 10671579287) (lf 106115691405495) (lf 7181492323) (lf 3342687))) (node (node (node (lf 1122313) (lf 105563317338136) (lf 1122313) (lf 1122313)) (lf 88859811084653856798556166) (lf 8560262142083443769480) (lf 9372026984762365821102)) (node (node (lf 10134659219) (lf 13893058618) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 6241853509) (lf 3252619)) (node (lf 720660063086346376) (lf 12752183462) (lf 123709890863261) (lf 3506485)) (node (lf 53330676293661) (lf 7084410014100092207262) (lf 61029808365607) (lf 3539303))) (node (node (node (lf 110512261243017) (lf 13087506460) (lf 110512261243017) (lf 110512261243017)) (lf 57728185999399) (lf 6241755205) (lf 974931)) (node (node (lf 172037) (lf 13422362691) (lf 172037) (lf 172037)) (lf 35737416622121) (lf 119311441649815) (lf 3293449)) (node (lf 120409073868947) (lf 855787295844155546) (lf 140202833862875) (lf 3506497)) (node (lf 123705863938201) (lf 106115624304800) (lf 57731273269289) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 11543830572) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 112163408068740) (lf 16040960235)) (node (node (lf 1433745) (lf 139649252048936) (lf 1433745) (lf 1433745)) (lf 10994736881380318609451) (lf 1827023) (lf 1007707)) (node (node (lf 118208171548823) (lf 14362001487) (lf 118208171548823) (lf 118208171548823)) (lf 132503030800529) (lf 123709622509721) (lf 3244315)) (node (lf 2214846487) (lf 35738356211743) (lf 123710025179345) (lf 3473749))) (node (node (node (lf 13221666949) (lf 15033491552) (lf 13221666949) (lf 13221666949)) (lf 92370051022980) (lf 99135754527527676485861384) (lf 13503516619794991923246)) (node (node (lf 14026940557) (lf 12214460470) (lf 14026940557) (lf 14026940557)) (lf 6936768500368374268044) (lf 8855378520966094717072) (lf 14093884496544365527102)) (node (node (lf 84628054252200188107210772) (lf 139653010145376) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 169328146415636) (lf 1810525) (lf 3195179)) (node (lf 14966579351) (lf 106115691372719) (lf 7315677221) (lf 3490145))) (node (node (node (lf 40134926082057) (lf 10201194520) (lf 40134926082057) (lf 40134926082057)) (lf 127005338443943) (lf 1695949) (lf 132507192107217)) (node (node (lf 1677893651) (lf 16107651130) (lf 1677893651) (lf 1677893651)) (lf 11879702695) (lf 1531274456747098132) (lf 3326211)) (node (lf 972865490711134344) (lf 104465886920854) (lf 53332690034775) (lf 3424567)) (node (lf 53330676293649) (lf 35738356228129) (lf 108203214782563297027211302) (lf 3309935))) (node (node (node (lf 1155085) (lf 126454307012636) (lf 1155085) (lf 1155085)) (lf 89464347826477860678582308) (lf 7315496973) (lf 1007667)) (node (node (lf 85771907383428) (lf 14362894422) (lf 85771907383428) (lf 85771907383428)) (lf 11215841098488869093392) (lf 118761685827734) (lf 3326221)) (node (lf 10478164982626875818004) (lf 103366643761306) (lf 140202699612375) (lf 3227975)) (node (lf 106113677861009) (lf 565315) (lf 132506789404841) (lf 3441021))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8264866511433774596240) (lf 1630403) (lf 16175145129)) (node (node (lf 95118293082253) (lf 102265856147496) (lf 95118293082253) (lf 95118293082253)) (lf 128104984289417) (lf 15906480325) (lf 8523800679)) (node (node (lf 47830836387863) (lf 1966147) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 5973401673) (lf 3293455)) (node (lf 121506840682645) (lf 106115557073053) (lf 9371950412022486253726) (lf 3490121))) (node (node (node (lf 4630618117) (lf 12885426183) (lf 4630618117) (lf 4630618117)) (lf 3020234789) (lf 127008023060679) (lf 7315742765)) (node (node (lf 1187857) (lf 13892943916) (lf 1187857) (lf 1187857)) (lf 1053937981860438178) (lf 12396576851988690042896) (lf 208915397443676)) (node (node (lf 6715326495144419672198) (lf 15436734566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 483379) (lf 123709622395033) (lf 3522845)) (node (lf 4228112407) (lf 34638576148511) (lf 1013431976714764448) (lf 3424599))) (node (node (node (lf 188423) (lf 17046683655) (lf 188423) (lf 188423)) (lf 56627600613411) (lf 119311039013061) (lf 132507192058031)) (node (node (lf 14027071633) (lf 16107618358) (lf 14027071633) (lf 14027071633)) (lf 1433647) (lf 6107619411) (lf 17114710206)) (node (lf 84122774184073) (lf 93696104730989123407855654) (lf 794717) (lf 3522861)) (node (lf 35736342749209) (lf 105015911309487) (lf 1603340847951921220) (lf 3457381))) (node (node (node (lf 92918464454789) (lf 16107372568) (lf 92918464454789) (lf 92918464454789)) (lf 6715398561535624495238) (lf 1794243) (lf 1085498367919587504)) (node (node (lf 1946361877) (lf 12885549120) (lf 1946361877) (lf 1946361877)) (lf 16040452267) (lf 103367511432038939215151174) (lf 3482023)) (node (lf 10404369013426501148690) (lf 31339772715033) (lf 69825498701855) (lf 3391803)) (node (lf 106113677910173) (lf 1441187619047669792) (lf 130857454854310) (lf 3473779)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (lf 2886000675) (lf 598085) (lf 7449976939)) (node (node (lf 112711552966797) (lf 109962437656616) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881915957384) (lf 1695823) (lf 7986798647)) (node (node (lf 47832447049751) (lf 13422420040) (lf 47832447049751) (lf 47832447049751)) (lf 97318390276241) (lf 48934106505241) (lf 3277079)) (node (lf 6936696433977169445004) (lf 105565801250972) (lf 53332690018337) (lf 3260747))) (node (node (node (lf 9463472261) (lf 13422878792) (lf 9463472261) (lf 9463472261)) (lf 2751766533) (lf 1646665) (lf 7315497005)) (node (node (lf 5435957257) (lf 16107536428) (lf 5435957257) (lf 5435957257)) (lf 11068262641749675245580) (lf 132505178579089) (lf 25502253148)) (node (node (lf 18143619768341) (lf 17047347326) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 1794139) (lf 3260711)) (node (lf 10805829783) (lf 69823216672815) (lf 843875) (lf 3211615))) (node (node (node (lf 1237127) (lf 94568200896536) (lf 1237127) (lf 1237127)) (lf 56628540137507) (lf 7969930299079227113608) (lf 140203773452463)) (node (node (lf 1543675923) (lf 13087752250) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 6241804357) (lf 3187075)) (node (lf 119307280507017) (lf 93696104730988573316399126) (lf 761933) (lf 3391797)) (node (lf 35736342732825) (lf 140200551866527) (lf 1603340847951675428) (lf 3408231))) (node (node (node (lf 92919001391241) (lf 100066027552796) (lf 92919001391241) (lf 92919001391241)) (lf 26940786663461) (lf 5436448837) (lf 1085497268139327664)) (node (node (lf 1946329093) (lf 126456722931776) (lf 1946329093) (lf 1946329093)) (lf 8781505959783715651750) (lf 103367511432038389123694614) (lf 3178761)) (node (lf 120407060603027) (lf 35737953443865) (lf 105785658228184424664121374) (lf 3375425)) (node (lf 123708011454623) (lf 106115691421873) (lf 1908841) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 11274616839) (lf 1597587) (lf 1597587)) (lf 11476967587) (lf 565253) (lf 7449960491)) (node (node (lf 9961593105864873607174) (lf 123156577386536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438613270563) (lf 909391) (lf 1900760)) (node (node (lf 100615582834835) (lf 126457259802696) (lf 100615582834835) (lf 100615582834835)) (lf 132503030833297) (lf 53332287234073) (lf 3490073)) (node (lf 8117414157133615890572) (lf 35738356244511) (lf 12986944728738332016672) (lf 3375445))) (node (node (node (lf 10000375941) (lf 14362001415) (lf 10000375941) (lf 10000375941)) (lf 95119098552483) (lf 99135754527527676485877828) (lf 1957999)) (node (node (lf 9731940489) (lf 12214362166) (lf 9731940489) (lf 9731940489)) (lf 130304007577765) (lf 132506252353681) (lf 14093884496544902529118)) (node (node (lf 31338296188949) (lf 139652339056726) (lf 31338296188949) (lf 31338296188949)) (lf 169328549183524) (lf 14832853147) (lf 3424553)) (node (lf 12819095707) (lf 106115691405487) (lf 6913024035) (lf 3375457))) (node (node (node (lf 40134925950981) (lf 10201096216) (lf 40134925950981) (lf 40134925950981)) (lf 100616656707747) (lf 8560262142083443753096) (lf 9372026984762097385646)) (node (node (lf 10403111059) (lf 117660227125306) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 6241853461) (lf 3260675)) (node (lf 7969714099905612644488) (lf 12752183446) (lf 123160135155916) (lf 3522869)) (node (lf 35736342700049) (lf 9371810785588483047582) (lf 108203214782563847118798918) (lf 3359083))) (node (node (node (lf 6198790635083801870468) (lf 109961632350236) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727112241161) (lf 7315497029) (lf 974899)) (node (node (lf 86321931657363) (lf 13423370312) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 122609976533143) (lf 3178765)) (node (lf 981871590655615122) (lf 104466222637226) (lf 140202833862871) (lf 3522881)) (node (lf 106113677893777) (lf 869299194305052832) (lf 7047028777) (lf 3375485)))) (node (node (node (node (lf 872488965) (lf 12214255623) (lf 872488965) (lf 872488965)) (lf 2751766563) (lf 1630279) (lf 16040943787)) (node (node (lf 1302663) (lf 100067101294636) (lf 1302663) (lf 1302663)) (lf 10994736881380318601250) (lf 1958095) (lf 1007675)) (node (node (lf 118209782161559) (lf 14362992726) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607889) (lf 14564384969) (lf 3277083)) (node (lf 4228128799) (lf 69823350956087) (lf 123710025179297) (lf 3490133))) (node (node (node (lf 13221798021) (lf 15435874311) (lf 13221798021) (lf 13221798021)) (lf 94569074278532) (lf 119311039013063) (lf 13503584176538449985582)) (node (node (lf 10805715081) (lf 13893025846) (lf 10805715081) (lf 10805715081)) (lf 8707655931444491223180) (lf 8855446076609906966672) (lf 14093884494345342271550)) (node (node (lf 84628054252196339615170568) (lf 16108011622) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 169328549068820) (lf 6510321755) (lf 3309867)) (node (lf 14966841503) (lf 106115691372703) (lf 7315726405) (lf 3514795))) (node (node (node (lf 79790579942186610048679940) (lf 13892780056) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005875314855) (lf 1794253) (lf 132507192074417)) (node (node (lf 1677893651) (lf 139650460008506) (lf 1677893651) (lf 1677893651)) (lf 12819243183) (lf 1531272257321074708) (lf 3350935)) (node (lf 972865490711117960) (lf 4362543159) (lf 69825498701915) (lf 3473719)) (node (lf 87045020344130017658339344) (lf 35738356162593) (lf 131407277777095) (lf 3482023))) (node (node (node (lf 9887797112474236461060) (lf 16107405340) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 89464347826474012186542088) (lf 14027432133) (lf 811091)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 11215908654132681342992) (lf 999917878962077846) (lf 3162383)) (node (lf 10478164982626875768844) (lf 104466155389082) (lf 140202699612319) (lf 3342663)) (node (lf 123705863905425) (lf 581699) (lf 15638257865) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p2264376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29560f981f511d9294e17582e1051d1ba6374833d0cfa1a0c35584e114131ff43cdc7f10f351ba63a887550dc61ba43fe879f141129061868a4094a31a2c1d48348949f19f43554a4d948e0294525c16b07920de2523c2a1148d29263c5845a948f0f1c1bb47258dd21c92370c6e10f32137a522c3cd079e0292521c5770d91290611b8288947f0a8c1be49fb876e27ea51ec5630d75286e0d6837906fa06c450d4a3b8602029251cc5af122d28de1e58356946b096c1e383529467182c50f42b383e6055214fc2af0566184c14f4a31877e0fc2517c4b10a4e16b2516c6bb145726f43fb4a2987860f140524a27851e08541484a25876a0d5a511c25b014928864d984de943f14ac34b4a1d93660cf250dc2e5014928661f689d5067d285e1888290942b0f4c1ab4a13884e13f2508c6990c5a1aa2507c97b0bb5283634f86aa941725ec2e54a0989c219ec35549e9856627a43544a078fbe1ffa502c25706b1280e100852902b928061e086c693ff1014203845293fb259c2e549fb877202924fcc7c70fbe1e724fbc25b077a0d6a4fac25706a527ce3df880093e30b7c4f7c1b1014927b6183825b051d27ae37387528e4f1bac39349e98ffe1d163ef874493cf0c1c05247c38ff61f0a4f2c291051e085411f49e388aa114c23f841c93c31b8c3dd49df8982137a4eec5510d59276e2d7886493b31c2c38dc7f50e351d0e3a887f10e85275e4eb830d062223c24ebc8a3063622ba4eac9530ee11cf63fa873c8f8b1fc43e248cf919e209400d49d386360a3a2eac5d50d711cbe3ed872e936b26d41f249d1937a1eda4e7c9750e6527360dc817693970ea435d47598eb2201c38849c9812e116c38087f50f15271e0de86c8938b0d541ac81bb0251270e4c283ec93831dd43dec7bf0f791fe62c987f90ff61ee24dac6b9136a20123b1c6eb0ec526fe2a481d50b2526f640388049377042448949b990161d763f8875c936f202c3f887a6936b201c3b747578dd61d5a4d2c13f12d71d3c2e1c7fb0e25041e08385ef0d8a191448b8649134a239434b86c90a06148c2948913122a13042d7868d0a8e25ac2df835f11760f2c468869f0b831a1435587e1100e1fda2dfc5bf0ffa1b8c3a8879b066e170c26d45bf8d561abc33e85c10b7e0cdc26d89b393321d524d8c5510d5526be10e8290935b07fc05249ab8be6245a4d2c5ef122e20bc48889a50be6223a4d2c31b0dda1bbc4d283f88ddb0f0437649a98fc21a12377c31b03d60fe2031c09700c61bfc3f986ee934f05ac1bc4709810e0b1236fc0970dbe1c224d2c1fd0149268e1138336932b021c065495b84660cda4a3c1f701491f360f7820301491bb61e2831b12b60292083c10711761b143228917105e244447b842b0c9218dc36483910f9a23941e283bb014a234418f869f065a251c44786070dda0d8c42d895b80de256a376c32d122e1a3c417891111ee10ac37683470692090c07f828f0a0201bc489810910b51bb63ac875b0dda1b843a687e306722654076885a928f1a3c1b089468f9b0d7c1c8868f0f9a216c19289a30dda1d641a480ff0212140448949a38e9a263607683388f9b26343e6494784960d1c3ac86ed0e9a265a3e6c3910d1e20bc48886970a06148c2948913122a16bc19284c10a8e268c37687590f9a1f841a389470d0a090c447869f11a20f3c052831d00de0a3a4d1c74d0f2e1fdc19b84db13431714357498d87221a3c303888f0b5e092c2ec87d10dce1d7c4c0c325068d041e3628645122e20bc48886430c921b241c883c107960f4c47288d1014a1a7c4c08107122a1aac3fb87f90ffa1bb437086e30fc21dc43a883e310b62654303888f131a267e1938997845a0cda4cac6970a46244c2d783270d1a263e2608684931b181c1b4888e8e47148c48943e383b60ab61b583e6820f2394468869f014e20bc488890f105a12dc4c9885b06d626344bf85a5038203144a785030a3621dc48980e7131e1e643cd86e10dc61c4c3b887230ffa04f40a183e302fe1ab4083801f055a11f431180810cde1bdc30386cf111e1bfc17a8096931b239425b899310b6244447b899508d6154c43b81cf132e26324cec3270d5a0ce44cdc9590ff9263643b80e711ca073c1b588d10d3e2634311865b0d5a1a5c400898f13331ba43cf49979326216c073807d017205fc2d58727131e1bac3d0499591ca0dac244848b0aaa21dc0e7898c932707fc29485aa931b21dc46880e7131a1b843a78991864e0ce24c7c5030a3613742608912931b12dc472877107c60bc43378607111e0bdc452821787160b141608217055126260ed8988931726141f3498987ce261e35589858ee2260e3fd87f8930314f441789110a8e154448a8877129e25fe25b85a892fb1a3c2d78229049617242ec897b8f8225e640387cc92ef1dbc4bac8070eb125ce1488971818619ba4b7c7f10ee525b600380970da21fd4380496b864e0c9446883cb11751b5600386d38daa1b4a4b4c5c912cf1d4c4b2c7df0f8d258e19283388eef1bac3bb49618ff61e624afc00708b61b4c3f7878c92bb11a42ac495b851e0a4410a826a92b31b8c3a849578d3e1aa24aac4b7063a19b24a9c7fb0e9d254637f87f30e91253e0fc81e9014925362fe825f051d252e4688949881e136a4a3c24b06ca17643408346928b1a44084850d09d5) (ReplayFast.packedGroup 6 0x4ae027812a824f013c093426980a209a2329c49f0ca5099e028826684d701441354585893a161220cc4050831106e202841a8ca3127c3284655893e195232bc49f0cad161e24e85868b0712742c1442d880e10b2214c4070851196624f86588857101c21542e785ce2c9a5e3c4b301492f162d785d897872b843554bc187820fe25dfc5770b4d2ef621385e49777130408484e88e0b1c3c382809694db001c536870a965b15445964bb986560ca411586d48da31b440034bb780ce0a225dac40f087129060378a408ed31de43b44765900e1d924f8c0c513e126a60918356932b201c4d4478b862e0c14052471d85460dda369c071132918f607a8165000e1b4c38e445b88b618f43c587f50fb12ece17680a49763156c27c4baf824a0d5a5d6c35504b61f325d5c5350d9127ae4f583389753122424582c0974f266c19f4ba5807a03f25d1cacf0d552e8608f84fe973f02941a9c04f00a20d4a5cec38517370a941bb4b998c861b1a5cbc22d10992df624084890cd5269e1c189a716f92e562b5856913912e4e5b984da934f0eec1c189a714ed1ca639480969723164421884e683bf025c0ef87298dfe1fcc3944b8f813a026c1ec4b2d81e62cb25c6c49d093216aa5c5c6990d552e2621384fe970f117423185588e0b1f6c3824b858912155a54cc3251531265625a89949707021c0c74b818c6619aa5b4c0f311012a5604d8203152a0e041fd4b4d969a2da220ec40508392dfe1c08b7d87760fda5bdc5fb0c8a19b25bcc6430c6219aa5bbc33b0e7209f25bac67b0d4d2dce33f84d30b952dc608c84fa96df130426e45eb893e126c2f54b6d86ae0d5408d8a2296b3107c5ac4b6b84b60d523a8c6990ea12da6336866f091218742354b67807603f25b2c1bb01492d8e03a815c96c303fc2744b5f87ea0fec0dd89e696bb03e40af4b5b877e0ef40524b59881211325abc38310dd2d5657686e3066d2d4e02880530bd52d4619289a2969f15dc27c4b4d880a101c2264b4b945215ec3654b4981e6212a5a3c31913cd2d1608d835696870f441e980a49683047c0ae4b3f80de032a4aec46112b92cf624f84990cd92cee355867b09b52ce618c80a4966f107c59ac4c109d52cce23485569663097432785e6965f19dc33a8b00965b1d4419c4a698c8a1b123a8c75114d21aaa595c0ff0ab613ea594c6830666137a593c61f054d2c9611b82a305792c8e11b82590546086a590c25d0c8e179a58fc31d00e60a3a58ec32706792c6e32285fb0bcd131e263855d09cd2c6634c86ba962b021c58a4b17949a297c58ac1f1032d2c4e0e085989623097c14784430bd12c3e07f84ea8de71fbc3794b0d8a56182c03a84568f3f136c3cf87bf10021aba585c6450bc9278621b84e70f461e023d3c9e10f4d2c264a0868f11912c1e49b869111912c1628d84fa960725e43fb4b0186722bfe4d984dc95fb1a7c3c8c54d0d551d3e3c8845a8b87144c07685470286170c3a74afb84860d7257cc5af0be62a3456085c895ef050c4b5833895eb0c941a54af3894a10ea4f7c35906ae0ba44f74af195d22bbe50486aa95db19f434086ad0e321722575c52b0c1601d422945b78b6a16dc4af4ae98a8e1372573c97715952b963028ae38a4a1a5a570c67b09b92b7e192833695bb0414080896c95b708b456cc32506751e663cc84390ff61e0a56bc24306b12b561b5833e931f103c4c7474f8e9e1e64569c33b13d71a0c26e47338f461cca39cc9eb0e712b463568acf94121372566c25713892b2e084869106910dd60b58374940f10842ed49f386260c0c052495192a2025a3e3c6a70e33281c3e3471793e61c5a375c6eb0e311c063808096959325ac0a14ac7837205e2373c6e70e711cde3f8873692df25bc39b4ac58486107c2f4478d8f1a116a561c5c30f312b063e18734957f130426d498f8b5e171a3f0c5af09821a3426f898f0f2e201c3f04abd823e13f22c6c58d02792aee02a8280957303cc55bc54915652ad62e5867f09bd2ace2888aae9563103c4ef4aaf881e138a556c39106a92aae28a805d02852aa608f8356954f03b426f414b82960a22552c6090cdd1e3e12b83548db3116c36c878e9547090c2ed4aa1811e0b1254fc7bf0e2d1c564b787148dc71d443a986e30dce1ff43e386ad0cf2172254ec327134526b60f689ac9537047c1ac4a998d1e092c1a34a978bde171c2e785af046608b4456860111052a5604e831307b20fe24a3c38707e60fec1e289469527011c024834a95231a2434c85630a8e28ae35d8a2b0d552a3e2e486790d512a362f9824b04f926d633e867713692a2e12585f504fd2a261fc857b14ed2a1e076833e8f47201c3d14241876a0de211dc23b001a09023b5c1fd06320fe21d9c09707661c143ed876a950b06cc541c0c501492a062b984f894ff046c0524a7d873e0f92402c805100e1d3253dc309014929e612f85e894ef0c7c18580a494eb12d40524a73896e16aa3c4c0c505c20292367c6cf0f12116a538c11f142529be193833694db1fd43684603885a180c2144a6b8d321aa2534c7f10ff9299e30e865505da0b9c1bb46158c1e18542e34a65898213a2531c439015e10da35fc0ed0a2a0ce434184de8d7b1afc33886bc94c31a941b84a5f810e293252ec6790cfa296e2e58a5992ce0cda52bc649061219b2374c5470dd1)) (q (ReplayFast.packedGroup 6 0x150c63886aa977f146c5df4c838f561d82640c4c10a12151c63fc6a70ffa1e6c07684dc98fb22ac1c3887a93bf14244ef4c758a26151c63a86a68f3314541ff840107fa1e6455341c38a122dba0b1c163038605f263dcb5b07e931e61b68c2298ef144c57449898a8e262263ac7fd0f36138a639c2e5055131c63fe879b09b531564908c5498df2454213893098db131426f419d833a06a42c9419b872e066c1f34c6b85ae0b3c13e4c698d3e26c20cdc19b06e5319e167845a98cb18e42eb43a7865a04141d34c638c861b12630c78d0b661b5262fc2f507420f9262ec2630bcd1d2e380821f0da10bfe04b874b05fd316e26184da98b3211c48589c898af210c48389c898ab20ec47f89c898a70bec0eb83ec83930724082814098a30fc45d789f2989f0f041ab4c4d892212542c84c4b88020ff426d4c499526207a623cbff18522722622c1d70db5310e21185da9883023c24643a7874e0d2261fc22d150d2b5e07f8ad6987b090c2ec4c3b81fe0d5a61cc3b1075e1c0261bc82b0f1930d6194832b045630d257dc39115f530d636a8bf4986701640eb8142986307541f34c2f873229323fac74f0dba0cbc3fa4c2d892212542cb4c2b8ef211d626e847509bd30a620083fd09bd309e17a839507c930960e381a9027914c6261853109b9308e07689909843067c0d086ba83c71ca40f14c1f892e125435b4c1d8802100c4ca4c138d4a159c6094c1b844216cc5b989949833224c0078019002e1eca603c0ed045a301a60bc01502513056261853f09b9304e1d686ba9823275419b4c0f8b961f2c3e4875713320cec3418aa6981b0fec1fa83bf13e5300649c8c011265302e27a83589813090c07f835c980f145455a4c0591ba18144684c03950e25ac5554c0189822f725ffc047008a04fa23cc5150a12244a013caa7004e11e403f4bfd883e2fee31b85e497f31f443a94bf7844e28625fac3a107461b6a5f9c5af0be617225f8c4a70d9e1e4a5f7c7c30f052fb63ce8beb92ca172a5f4c6a5073228f25f3c2290b912f9607f813e97c703540944be183b6073c43d4bdf917e006400780170fc91c463d1871097bb144c073854909b92f6e174826897b31a9451e4bd781c603d44af4bd58d6e26dc2734bd3881e172a5e8c53f0a8a1d3a251c4a509462eea51ec6891479163608484c10a261d343aa87a3153e26642c64bcf84962f362d785da868b17fc213851f0bd213f412180ff068916363f5858d09b92ad62fb840f1569233e00788ce979717fc2f34bc990ea0cea5ddc55f0ace27225dac05903b2050a5c8c4c509b926e64dc86b896bf1dc44a989a28e7f17dc5da429b8c2e001c39f829a968b17e42f349d981a605944ec8112949b0bdc1f248cf8032005c4674a4995961fac1c8855b0d91243604d832292131a2c1a349059122222c4b64901870a021c15e48fd896e16b247bc4b70cdd1c261c2870891c71b7c3da464b8c96188245cc3b507020fc45a289f2911b0c943f8833910eb254c3ad485987960dfa41ac071096a032a415c32906561b5240ac16b07920dea403c3cb06ed1fee03380ca86eb0e04181831306e91fd62d9899486eb27ec1ba80a48fe708b443547f1864a0d220bac17508cd1fbe36a862b0f191fb616082bd0c620064007823c8ddb0f0c37640a3870a293204fc09f01451fae3488bba8037211400d47e9907a1fa23f3c8130fcd1f9641087e48fc720a43f147df90721f7a3edc8410fb51f5e40a87d68f7f21243df47b390321eca3b6c82f0ed9180e24d860288d720d4235440780a6101a216c49b085910a624d84288857126c215442589261092211c493084510961ff842488470ffc211446b905611aa00cc01908d5003e007846a802f005c235401b9212006a3f4c90100351f9e42c801a8fcb22e400d47e391c6006a3efc8fd00351f6e482801a8faf21d400d47bf921a006a3d9c88d00351db647b801a88cf119c00d4407880e006a202c40500351b763b686dc8e831db43a047218eda1c8237ec76d0df9025e3d98096800f1ecc00346f58f661bd236bc7db0dad1a4e3f786928e5b1fbc396470d8fde1c323bec7ef0ef91de63fa8a488da31fd436846f98fea1be2372c7f30dc91cee3bc873a8e8f1de43a347038fe21c0a37fc7fb0dfd1d9e3fd87668f571efc3d547878f7e1e1a109c7df042500b63ef802c8fa31f7c3e847858fbe1e1230dc8070c351a4e3f686928d0b1f9c342472b8fd21a12383c7eb0d091c0e3f286848dff1f8c342461b8fae186a109c72b0425025e38380968dcb1bfc04b46db8e06025a016c6e50059001e36d80068daf1b5c00346dd8dba001a5a6c50b17212c5e1c28b1695bb013c5af4a95967a2d32533c04715b9297e1898a9488b7125c22d45b7880616da50dc38514bd27fe24f8a668147028c50d49e393fe278a4bec5f312f9018e0228062977714245dd4b1f8c122c7a593c51f1425180e203860294a30cb452842538092094a088c0470221095602482548c7f125c31f44a78922129a2b8c4950ae115b624a856c8adf12542b74061808a018202fc04500bd109602584248847012c2114115808e0452089c04702252c862fe8b208d9b0f2c3664789893e1e22542c49d150901ee026807a80ef013403b4079809a01e225ec499097912ee24c84ba897f126425f44b9893212e2094c04f0251) (ReplayFast.packedGroup 6 0x258426d4d358d1e092c54584330bb521c643888529a6717dc116840f14ba306a698c3e507da32dc1cd81dd139121c643888d70a461a5c2f7822d081e34c43e585cb0b5e23742fc88da9a63131c4598d2f86c21d5c671487190e2236c66388dd1a5b17e434b4cc7885e209427284290a5223642a38cc70f2e23744de85f90bca2c2c31b88df0d323242695c2fb03ba0fb24f0c411081616da438c42f098e22cc12585f5084221c426388b30d2234aa438c4210bea14f42a3855111b221c429481f50a0e130426388b30d22169c2d6855b0942103c4f047a78f4e1642695c5af198e176c693c7d10f3932fe2ad8cbe9a4b0f0450085e106a9344e2a38cc696072c0c2ed40e995aa0cdc074882a81bb1c0436d86d11056037419c4c058cbe2802551c1af06ad202e0fb81e716b6202a263c4c711b927063008a78929719e435344c79546140c4128823119a234c4e088530a56148c29488d111ae10a446c84c10a8e252c3cb879d0f4625e43c289650216236c2fc8a79180a221a085c40f0be216bc3468421131e172c2638a630bae176c3158625046a089416b810a980b103c41188cd11a608b42fb85cb0cf2306a4e0caa30a06344c465836b13822bfe0768aff10061ff43ab879b13d52bfe0768a4f0d56263433d8afe93830dac60280ed1046233446985430a9e2704468840f1a461e843cd87570ffa2b5419c82350cfa20ac35486250f19344e55188d5104a344c450862d046634943578a6b0a8e237c54488d89a4b3014076850310061ff43ab879b067a348c341840f09ba27044684d13980a03b40968aa311aa209418a8d251a260e441e088df0d32349c606838710e2154435587fd0f36348c0e18d29881e235c28f88d09a4f1a6410180c711b219bc548862311ae31d428f840f11a1344e18a80ed07f20fcc10180bf018e236433785470c460ae435782911006221c3ab836d1a25349618a8b5b06ae0fe41aa83f3035e0e1c052820705d6168c3364d238a06277c27188d70a8e146c46c4c0f881e303a602c607110e0db46024a8987821b242cf8a889a430f0468dc6c909e60d5a665c68d09d1270629e85470aa2236443889c1199530161168a870eaa1d4c4cc8965180e3012551c6971a3e1a5c2f788db0b5e237430386051a36221c46888d7045a103c34685070842172c66f8b350f8203fc4bc8aa306b134063e287fd1a01347e2fc88dc9a3b1f143fe8a6a9a371a5c2f78607110e181441288d10856103c55e88530a2a303a68cc60511b9345e1aa8c3d8c6e30f268ac369045a173c52e8c929a2708b419f4d1194420cfa687c3a1074627225dcc33f17720ce2686c4c115e3151c5784d0b898203b457447f98ff21aaa670cce10f712c0e5818a6a9a13033c0884d078f7a2d3426d47a78f4e139a682c22d0b9d33561b38cd49a0729ac1cf898a9a03151c3574cfd888a07f40ae4ccb8a7a149425887210b4a06cc2ad8ccb0aa221c2665c8d5104a253c67e866d14f61e2c4f882dd110e22842f388db0be633fc34c8cca99ff16bc64a4cfd8c6e191c32488db11be1a6434386b719cf20244c18a6a9383209431188dd0962181439086650cde07a43c445c58e0e26543ab87970fee0cf427085c50d59202e4f983f28ebb1d843ae87ab1016339a2cbc9c10b2d33ee216851f085533e637286f700fd33ce3508cf299ef13042734cf5886e175c4bc878099e71a8c4e44cf18cfe175a677c80f0ec61fc2676c67f0b9933ae16883b2980703b46014ce98cde1994170865897e708b45f94ce789d219ec51e4bd78a7e15145eb4cdf8be216bc66f4ce5864a03b42c6898c99c70c944cb4ce192c2137266fc7a50f521f0c3c287d10b9610e413885da98f726cc55949e799ba31ec5ad81e713ce0fca66ec1f706320fea3acc34b0eb204fa66dc54919b3130426e84e719af25843d24cd581da163456d4cd38f561d52668c9990ec12236076888c999f27e426d4ccd84660cfa665c6c711bd303e0768c0e9587073c26e8ac3027933264ca874c998f1304468850712953316270867f0b95330e2748711027933063d587d2997f32643624cbd8d3e22ca65dc37f06ee0e0c0bb4cb98e061ff265bc39d196b072c1f34cb382ba056c0f880fc996326cc19c4caf85d20bac3634cad881e17dc5598cab93f2173a653c2e3194d0096074802502861c4c4a98961067600ac55341a3846a0cea012c023004a068a654c16d06f1320e5658c830fd5329e10c82a694f70c7453d4ca58a2a039c0e7836b027a32843894bad975a0fe2651c325073e0d225a7c51b169d32864a989610d7d1d2e115874a981f0db41168c0f0d0219fc0d1ca21067502060be817f0346020437c8700993f259c5434c0f845a303a64ec4b108ad326e3e8875e978f169c2d6857b178d29fe5ad835506ae099453f410b93921e342b286d5021629925c0c317095e2e024e1c9c30d5d193632686c6993318dc2eb4c97862a0e1c1fb4c95991a18b4649c9650ffe1aa2648c6890ac61ada644c99b066d2ff634487a3137a139c5fe86b6983714442a386ab0ffa1f143cd87f7081e17dc5598c89190a136c31586250d0619d42628b730e9e306c11786dc98f331e4647c99b141932363168be6991717a42f282eb04cd322620785f7190f171c33f84da8e4312c429285ac8c270dc41b9861302ca1c843a74c858986))) (q (q (ReplayFast.packedGroup 6 0x37066de885506be214412b8a1502421f9a640c66f0c4636e443486990ac61a9c5fe87f691a736a430582f1052201b41458da30d2e149428f844911a601441b18c81167a19b46e782eb1b96230c6de8669119132064958dcf118d234e6e08db504be36e46e946698d32320431186691a1618dc46987969bab1a2434c85630a8e28f44e88809026e25840e14dd386d623c26e8c36b11d5373e028825b1b9b2d6c0528aa307f1372e1b188c09b930d8c45f4dab96b636aa6e3c36b11e537066e08dc586d623a26e0cdb504b601446e080a49b6b0dac6da4dc386d61f8a6e0c25706d6285409087e29b5736ac0524dbf893e12743624dbd814a28a41fc81b30d9136ee1b188c69b7319bc33682eb1b6f187432c4db59b5a22d26d9c32d07520d3a6d7cdaf1b63144c28489309b5f218c28288609b5b0d8c42a4da98c1636a26d5c12106ad36a628186969b4f182c6d2c0750521368e30582c980e60a42106c1dd07be0dc410682c912d936860da81289b3f15d43644d9d80f605726cdc159006205726ccc5e30855365e6cb888906d621326cbc36906da21526cacd9311120d7c4424d9386d20d8445a4035806a10726c8c88f06d22392567c0f30aa22f0c19e8683159e293a5e1c75512b226643fe8bc29b1f15440e14d8d912e303e28a85f7181d362643c8d0b10952d9e0058015047917ae300825f0bd629e42f3835906aa014c17681bb014a362c6c48117023e01bc214828f0a5627c45b3815e9b170a2c060828c9b13180412f8a7906aa179c17685eb00a60d640dd80a50d2e110e029835909ea110c4e2828d051e002c00a830f047d2bf619380f3067a25643fe8afc950707542b18a829b0f0754541c6990a9a1fe23c8c6990f21110e2218428835b06b45414d8585ca0ba410d4d83802e006420387df0aee140427c851d024d301e603834a9b032b843534d7f87820fca6bec69b0c4a1aa26bdc4df0cfe171a6bcc243051131862d88c609aef0c641838b5b014a35d608d835a9ae708cc31683370cfa1aa26b8c64f07861b1a6b7c11b02b935b60af81af02b535ae16685990b2602d40d586da9ad30e6c36d4d5f859e0b2c2ec4d5d844a08d441586d101c3038419c4d53866e1a042e54d3d844a1b52154c2c5057a18c41544b4b83ee2d2a694c6411779348e32085e69a070c445504b75850611425a5c1e7014902460c9818f0916024253acb7b098e29d246ec1f307f51e261e083f507e62a8c3c448878aee1b12263c6450d8a06fc363434d863e29dc32f8b4a82672dd426d410b8a7a1ab2075c4c71166042c1b184c71166348c34586991aa601540758887021634a4465839f1aba25d469e88dd1a061aa40998803069a1ddc1218a7d05e20a3a46ec0eb110e348c34c84c7116634a4465839f0d1635744de86b91a7a18dc311862d1142237418886669abb348c26388b31a52232c1cf868b1aa6042c3b783e702662232694c0eb110e34a418d88dc9a53354c02a80eb110e357c1478243098e22cc1928d230d16354c02a80eb110e042c34b8291043a2b7c3a689750696042446b851b1ab9348e46f84c711660c9408580ed131a1d343aa89750f4626646af86971a4629246944d678d3618a43544d6583b60fb26aecd5d11b131d620a8c749ac7151c57f4a8586320c1c51483f5150a1b226b0c03300f1354e6a988d71aba236428d86971abf03ac69e88869abb042c6adc5471ab3144c57f4d538216131c45989a58a12042419280ed134a26326a6c6391391347e1128336958b1ebc2b740eb81d6236c68f8ac499a315042a58778848b0924122896c980f09c409f4ac5898e22cc0858c0702121a446a980eb11b60d9c28480ed15b61d344ba87a306962b1459a4c0781d6236c08584c711660d9c136812d11ae03b456d87550ea626644b28c0711a217fc28f84271426322c27c8015104b06f409340eb8216131c45983670d1e092c07588250a06149428f88d911ae04241928d0b19a20d2a412c5f311ba131c459832501d6092c34785d102160d9c136812d104a18146ac88d7085a042403b834b11b21d6c2868d4c9ab3131c459832504961a3c08583670b5e03b456d874d12ea25e41a585db1aaf03fc20f84fc81d703ac4684d55897619ba6a9c4c7064a22ca6a8c68f0212143c2108d5109d61a0c33f834b1936176a6a8c68f0f5a1ea43b187d106961a042ed4d4f8bf22c2a6a6c9611a152516260894499df03fc67786ba9a97076c28985470b2501de29284b1089a115401a8077017e030439085ab0a6a2a526a4c68309d5274635d89d10b2503ae2fa80ea84431894110895e9a331a3c0848421166903ae0858515181d037e06f80eb0da1344e2a189c889ff15dc28d84fe998f09bc40186aa97df092c1cf868b06ca26043ad895319c509be19283650eee1d5c3b1826f07c926e634585e90bca090c31b89b91301214e30286968217042c4688d1910a6042c50f88d091a726f464848cd81e60cf2438c5230d2d042e42988710216221a411c5c717de10da085c42f1046233446988dd0c0e1a5c28185230a52344c46b88d90f2e1e7466387a312f21e144b2810b11b5351e30386969a8b090c10e828a9a87148c6a0c6010d2d34fe2a386aa9a7b181c46e4d138a4614a446b8d1311b134ee2a0869d0d5534e635586a908f615043c6426f868e09bc19b4d378f9e) (ReplayFast.packedGroup 6 0x12d4228413580da03341f0860b1b6a372409a866919c236ea09ac31b1b75033634c806d0c1603342ca8363026a230435ec51f0d2d04d628981348b2b0334358806d0c161a5c281851f0b2a1af206bc0d71b411af609a8dd08b2b0fa40768d0d12690fa6305831b0cd22cf41f48355163e2d6a1f4c31b088e182c59e866904b636e425a8dcc819b0fa4036860b019a2b8c2ca46b586d623ba2cac93906d623b449d831b088d0fa6036860b15c63622066c06d0a1a0332120c3b507060d5c1aa825b16c20c6405281b50481033634385af06d623b40768923107a182c49d86970636140c28f89310982033438189950ffa1e5c0e1855110f6279c5088c7c819b24c4260836b11da20f419380eb026e247c43d406d9bd2219c03688690c16033442886970a06147c6d440cd80da21a430586990a8e033442a831b0d2e140c28f88610ac613044ed40cd80da21a42c4885f1026204442e80cd0d7a36bc1f48865084e27021f4c5470d321aac40187770e5a141440087bd0ffa1f143fb89bd12f210bc34385af0c760fa41c8859506aa2ebc315841504b629ec2e680a5043a368a1f4cb190b1e0fa22cac68707220f741d18bf506aa1b943be82430f26108c2ee84a70d6a1652396c0a703ba0fa41c88355175e288a35ec54700da21a434c86ab10021ef440187770fee26f43fe834110ae217c409881110ba0334305826d1522218428f86bd0ab6157c2b384f909f6107c213812510ca16bc588863b0c36029c0ee80a507d2096c556461b8b5e1a1c4bc869913921b6c31286390c361cb42ee820f04a518ee34383a10c761ae2588c7c50f3618ac20a85cd066a138a35ec59307ba1af2548c5470ac62a441ee859280db01b443349c584be110a223c60b16221a5a036c85f1026182c2a38ce110aa0d7c428833300da2cc453a4333863a29ec5a1844680db182c34b85031902204c30586970a3e10b442f8ce110aa0d7c4288333001601b401f89c508a2096c25a89c796860294223c9c706ad0cce43285af0c161a5c28f88610d1a204c216885f19c221541af88510982111c199866f096a11246e0828e8667087430586970a06188c35787fd0f36137419984d30d3e03ac1e586c706aa19745ba4447888e10746f5c4870cdd338630586970a3e379418d8dbd14ea01cc25a8da3085a1144337803f1ba9234e0ea854919c104d634481348a1b182c57141358ac604d209bc0e70aa22e8a09ac4c10a1a04dc09a88d315d137a64338ae510c51fe61ee87f88a1b14342a385930f6e1ee43d1896114ca04c40e14dd5890e1072665c9990ffa36025b0c38316960fc2567c69915dd234e66b8a6487c30d8c46442ef87e20bbc5a540cd8c160bc433483e111a6087434b85030a4a147c56780cd16c203ac2818ccb1b130d8c4614ccb8a8e03b45eecbc316392d866da891f870633741f98391077627ec497891f1baa248a334c04d00a20a3a066c60b0d2e147c292850307c2234c17880cd01d62f746e8836b11da23c42a38d0b09821e5c3cd87a30f762d8447985630cd212842c84b6187960d541ab86c904be03fc2ad8ccb11dd03361f0836b01992bf612f8cfa819b182c34b8acf0a3e149428183e111a6087417880ed064e2c743a68755133203342a38bc2819b30a434f883d1246248441d893111da378426081c313be24f423a8543082e1a244ca85b10b5e1fd449c80cd04be2712567c60b0d2e147c292850307c2234c10e82f1159e17ac57e893110f613041b580ed0aa223b426e8bdd0f4203ac3ab8b1c95fb1a5c28f821d05e22d8457e80eb17ba13046e84afd8d2e147c2608afd10f12d8610e8b6097bb0ed41aa835707f20fcc10a81af02520e04005823e96c31a5c2818bdd1b1221f443c87970f420dac076868d0f461d5c4398b1d1bbe03ac44083b50ac62d841ab4bdd81ce2f743d0879b0eae1ff469f867d0679373e1da83f2959f2b3c437860b0d2e149446183e10a3e23042608bdd0f361ff43d0875701ce151c469821d149e0cf2567c36307c3373c42a83e11306234c42f8813043a0bc430586970a0614941af8863159e21442a3884b141a1abc07586230c5a219c427866f096a028a6e7c3e1130625846e7886905e2182c34b85030a4a147c43188610a8e130457480f31096379c6f288669bcf217c4098dbd128e337442783830c5a03ac34f86ac9bc30f041aa83f904b62d2a1f0cdcf10d2217c40982f10c161e943dc886715ca218c34b85470a06147c43084c107c221546f28a751bc221943468dde9bcb0f0c6f1c6490d8d37866de80731bae2c7a6efc3c119731b241ab855b16c10f8634b851f10c2140c572886305e20f841af85930b3221442ad84a10d9219bc5bd83cb0c46219407586af0b5e1a3434f8327197137763458c390e02376e2b386ba89a71a9c3fe87c50b9a134c2e046bd96321af43438637177a21926e7c2f10c161a5c28185250a3e218c43084c10ac6151c34c886713b7373c4ed83331a1936a66d488609bb30d7c42a4ce199c2164a6ebca2704d52d265a4833c9b9f1edc3fb85910d4e1284311866e9b53158c26085470d320c944ed87f70d55276e3448bfd13b62652469c8d31b52219a6e0c85f00a232bc6e080a49b53234c6d4860b05e23206148828b1b462b94431806d0c161a5c28f844910c2217c028866d05d6029426085471902)) (q (ReplayFast.packedGroup 6 0x134c42d886910c60c6443244d39b8e1c0c06686b506331a6420785470be22cea099c61d0cba19646dc809d14a6358414541278d321ada05bc6070d2e021403681270266146c05b83e11b121a642a3836301da22ec5778ab2816f181c34b81330a3601b404281270a060c6c42d886910a2218c3458699064a151c18c83330c6e1aac34587f70ffa26f43cd86b915720e441d4884b016e0fca199c6670cda120c06384ba8633151c207869907f20e443558a910ffa20243cd86b91566136c31b83350cfe199c31184d2826701b404281270c0e0c6c3348b3d0d2e14b421481330bca17a4590864104b21f341fc8319014a27ec0df81b701d60ccc25585a10a762f7c007801706c61f9a199c3fb0d2e140c33785a90c4614f42448635070e0ccc434886110961a9426080f315a10cce1f08dcb0d4a130463f43198136297c25b866f0c6a117c24485870b5104ce18d813305160a3c0198079013a255425b86590c3a19ba099c31b1b72168c25b83f905d209ac0068079144d049e303831b0cd22cf434b81270a362eb42148b5b13820c6425b8db906b1049e303831b0cd22cf434b852d024e04cc27a8319024a27041fc83551b72096c06380a486330c6c3348b3d077a2d6c1a8828f0bd2030c337816f9b6e19b2099c35915fa1402093c607063619a459e869709e613c44fb835706b227041df8b5b1b72161406184af018e11a414883fb0cb2199c15c8634810b02140938dd3010a049c4bd806d0c0e1a5c6e28db50e06288c06685030712247c4e383330d6a151c20785f10b5e04cc31186670cde18dc0618291051e087412185cb0f821f244bc89990bb219d426d4133810a049c0368a230c0e1a5c1c486b50b5e1c0c2f8840f12f603342a385030b8e1f243e289990ffa04ca093c97b00da05bc303831b1bca1a5c3348dbf1b7a0e242968b1108560c64337866d1a42049c135828b051e0ae4019823e824f026c00a8a27024e02fc28086c307f10c6618d80c3018e0a3c5138bc104d505be4bd808500da36ec49d8845125624641e08517123e0d5c1aa8a010d9206f412f8653081e029449f861f0c3a05bc18c85f10b5e263c2e583f90c5a087405c82bf115d25ee4bd8085151236ec422892b0782247c1aa8bad16720a1434b4a898c0e0c6c6f286970cd236fc3e68dbd0a062a2428d83f912aa12dc47b8dcb07761b0c2d48623098203ac29e869f18fd25ee042806d1b8a36d43818a231ba6181c34b83890a36247c19986b51ba2271c47b85f10b5e1a3421089550c4618dc4c7897b0bad33061e586c6993313ac395c7ab0e55321e1fd83f307862d2a640c4c10aa2039c5684bbf8f561f2259cc3c10d9212742cf857b16722f025bac2bf07192d861c886c896771ab4594c7fd0f361f14643497190de0e1c44f416f810a03b41b1836b1b7e01b43e587c90eae26644ef8b2909c614f42a3855112e205bc4b98b3b07e60fec1e083c31b1220843e64b3b861a2074542416f82de25ce119833c92e336fc04288ed1b6a288c6e88873123e253c5df416f98fa05bc28d8b4f0aee1a5c029842b0717177c362416f90f20e1c454408580da204c042885106be36b40b786010d2e219c1c4cb0b0c8a10a4154c4f10d8905be42d840f10be204c43285f10b5e1a3c4338607063637946de816f131e172c311821d12e505be18d881310be37946de86070d2e16bc42d85f10f821f243e2897913321ff40b7851b10c6151c55c8de7109505be42d88610a5a108464c8954816f0e0c0754085810a01b4433891f10b6217c40986070666271c05b8b6107820f2c1a8838905160a3c15c8970816f204c42f891f0c0e271c34b833310b60d641ab825f04ae0f041e5842b07160e2459d83e9010e1f9c05b80c30cda19bc5bc86c30c66005c280816f0a5a154c29d40b78522032c15c84b70cce14b43618500810b01b442d840f10be204c43386070d2e2c4442a835f10a2247c1998b3b138e2dd41ac835704be095c1c883cb10ca10ac07585f10b5e1a7c19380b7052208742e587c10f961d943ab8373163a058406d80f301b2212c3f38085031d02de14180b701860aa4336866f0c861b0c31a8501091225fc2964b759026217c303891f138e0ccc59d8697081e2d841c883cb06a203ac221828b051e1a7c19389c1043a02dc06188650cde17c42d786230b961f043e587c50eca1d5c3fe8373163a1ab40b080f30a7a06544254b6181fe1a5c28186c90d8e0d5427986370c8a090c43088650d1a108459a85f10b5e33042ec4b3b90be204c59d89ef035e029259dc607018e02fc336866f051e253431b8623048621942f885af131e1f043e289790ffa176433886a89623181c5428d7f1bca0fec6de80c7017e19b41478a270c8a09aa556cdd910a12a464b089831675288e00880090026370a4edc04f00a20d6248fc25b07a20d52396cd01131d1c0e1b588e48b2b0a2c019828e87d30c3c033813584720a42066c36b11d901b609a80cd00da182c1b583e90e062b8c47686970782147c2ca47038a1a24f21f4c60b0d2e04d403680cd0e06371c1f489428e07147c281858900da0dac09a860b1b7e16541e083cb07a60f4441488f11ba203ac05280ed09820ccc25a866f0c46151c34f8ad08b2b182c3648dbf06a60d541ab86c7195e097c0de80a5085a04a42c180730016117c234841d0ca6) (ReplayFast.packedGroup 6 0x1a9433586670c0a181c25d8da9011e0b026e5c54718f136e633684830ccd356603e8821117e079c53b83f280fb36e403e831f07f52d96118882a955725640c3c7fd1421060e2a38dbc80fb227c0c18821117e061c4648d59116627ec55583f1032a0bc418d807d110a1a645b24d599ab20fea6e4c32712e5356645f8821030e2324352889f03060bc418d8a77110a0fd40db819500fa2d96316822913d12aae4fd816b14ee0fc20c3cc87030e079c53b48d58d760b6435b414180b205023eec0970fb9061e1fd83f5063e28a20c1caab030614f46e188d516ca372442885a1030e35644614dc9904222fc6da83fb07ea1a5c4618a77078a148c6d5c8c9197b11bc4604b659b86221441088bf0bde181445d840f181e21441fd83f514ee0c546d583b9113e140c65e862d167523565558dc3110a060c45f846108d2155c46a86051176303c428852902b22d940af48d588c211a42ab8dc3110a14f46da885101da16846e4852509622a541168315150e235444f4dc99b6a21446e188851b83303c45d4db58a521a5a6c0c62d081e2cea599c46116652aae41088bf1696079c53b81fb118607cc42881c10a7a144c0768dc10c46360438987b90b3212845558db50cd92aae07686050c0e22ec44285a1155536064b089831b0137060fd8821117e2d2c0f38a7703ee37046da866b0cce181425d4dc1904222fc5a581e714ee12043358db585da0fca46ac7550ea626644b281c311aa23020c3c5530aaa2f7a0c1cdb5113e061c0c180db1b8137164b08ad29b870c6c1fd4dc18a7a208445f8dbd11660de41dc8a7707f536f631682331b7923563168c0f17e622ec46a88c49b7b1a7c58e899b0d5936e618a83fa9b6b0c540c383fa9b670a8415e4dad82e20de220cc23b083201025b2c04d07f60fd416f80c116c936ae0af8159009a06ec53b4da98b5e221444f85f31929368e3158da18a961aba223c447026704cc34b4d998aa213042838ba28e5308ac10f86d483c31ca40f04bcd86c208b42d783250d1e092c1a5875b0ebe1f0c37387d1179a172a55dc5f30b5e08b4373896517e6172c31184090cde115c1788aba9ad7109c6454bf98be62fe2651c68b19452fe62d7868f04962b6c5fc85da9ac3152407984c10a0a2c02672c5291a8d338e0378154944702745114ac381ce2b0a446c363111932461b18ce4969b0d84671479386d6308a237c5470d321aac3fb89bd192214143d184c10d12158c3fe879b09b620043de8b4d147a0b6453281a7092e011c2c98591016611bc3728793094d1fd61fe87f49447014c5114c0786ce301a69acdbf1b7930b66168d6a979b17d469a4bc78d1a2f32251c49509451cb62f8872c90170e1c4054245809209125cac49517292e365c68bc697ab1a245ea4bbb892a2eea5e4c363179125ee346897a9aa300446d54d0d8a0a3432601c36d180531664968c5898af24a462b4905902e24124f7c9db13dd29c62908a7089e7004c27949a586c6269268cc5071a3134e61e98aa29a0718cc6814d0b8a26342a03bc60500ed2b6e1b08ada990b1a746424c5386de314a619c36f18652a261b38a888fa70c3c3e9498f8be2263a694c68b1b65027e04d809e91ab17ec69448cf91aa233a693c0511b3133ee0298cfa8c07014c301442d80a610b2215c053085534061f283ed072a077436d4a5f925e003c52f4cf1843209a25e4c32501da2f241a54ce195961d8c3834ac38aa22b0a65dc2a106ed31fe29a85868e7309f439c8336981716bc26084210a0e103c2ed8d2709bd2f362838421098216bc2f8840f0b961f043e487a30f0e2664275843909be2ede07f805501b6056a5d6c2430a752ce639d827c962326543e04b039a8e250a57ec9790a752bbe152837c959b1ff45064a8984962a22556c99b0d5d104e20982350b952a262fa8d5094bf24bc00c80170f7d288e329842b096616ac2d281f912b9281e2d785f10b9106d61bf81b5197525ee3d1897919e213aa4aac40f09bd208e1da83548fa708e45db470393da096c183870300660a2a214c05308511c0e04e807913d91ad65ad8baf01490f1e12d83c706a919a61b6888e8cbb0fcc1fa8307169516861b1836d110914ee2f88bcc89e7005456644d38be216bc5e944a5894a07742cc43dd8be216bc50343439afa34e2098c3430bb5033605b8139019a0c4430386970a0602dc042806d02660f742798a7b09a613d4121813110b621a44308865109e17c42d78689084218b458141318d6a37446e38703081e17c42d78687084204c42ed44f586b206ec1aa41318f9e1f4c4b087ab13be04c459a44f39446204a269c42b14f604945d781bf0a010f766e2885e8267270412f8053026503363038697016e01b433480cd0272270412f8133981610a2066c607010a01b409984a1019904e66da8aac826719bc099866c819b181c34b80cd0a36140c05b808500da04e431b86670c46134c42d886107ba2192269cdd10e061ad41eec40f08420c662f885af104504e618c8dd11b8e1c0c09c86b48633216c434886110ca04e62078689084217c42d78cf4819b181c34b8503016e021403683190cce19bc31b84a107ba1c0c06686b5081e151c2f88a910f061ee421e81390b310f7642d886910c6219442a8699081e151c3438a910f7220242cc83dd0d710c6603686070d2e021428180b70c46)))) (q (q (q (ReplayFast.packedGroup 6 0x3b4607833b122a1d544cc8c769257303c489492786da19d433b851f15ca24c4076822d18ee248e4d9833a922317fc28d869691f32b042e548e987320f9a45fc40f154d229e303893e8ebb158c3ae48938212223242fc42109cd20c62608994893f082c4b6449983e60fc2077c0ef067d123e394882b01c60ce2231c32d068d117629e8b8a85df24ac24f849905de123c47486650c0e224c3358315114e08a42fc892705e218b422e8463117d1176495849f09320bbc24788e90cca17e449385af0cd60c544538607112617bc22e8c94891f0bbc4958499093e123c3038664893b103c26085630842337c273448f891e224c45f892b093e126417786650bf2249c33582f1093a2fbc6e88b61125d123e44982ef125623e4418848f0932127c22e86650c0a244442f8c1b1245217e495849f09320bbc332860512221274607885f0a5216ac2d281f5170d2d4607f84ec967b089c19f46f380c21bcc36d4b2585ee2a32591cd1f0da92be61d1856c94770bdc6b2498583ba1b7a24dc32d1b99118e1b08af885df118c495849b093e0bbc4c2892685df188c1774a0f845a0d8413f48cf8b5e1084507898e88cb151c3e3898e85df0bbc23246cd86c22a62232cdbf125d118e495889314760c443038b3c88bb118c232849d08ba127c34f8699119e1b344974a3f85f22722484c35f064a0e7c4844a3b88ca117431a49ff8ef20bcc17c870093870bdc11382b0930f0d845a849858bf21792480c53d0b4920561168bf312ce29ba403c22d14b22fca32bc38319ba27ec32e4655864a0d7c19b46518a4a146c21446218a8e270a161c3e5130a2842160c3b701f50aee0d3813c81f70e1400982a30576188407d88150582380c161464b90ce0dd66ad893a85831e2c31982c085870e1415d82a301f6205451d88070c4211b423080130ca20b0c1c2864b11360dd431182c105e223c41b489291086241c4c386250a861e341f2877112a60cdc19f80f51055192e1c2821d057a08b432a4375913624fc4a182ef9a3a2fca161c3b505dd03ee3108461070a004c00682a30576005416183751ab22c9416082bd1752188c3198483043a1944177839113f607dc065819701b603ec03888c7113637bc1b08adb0e9a1d4c4ba89651532173c207891685df0a8c1c282bb00260dd415e821505dd0b0e310838500260a8c15d864b0cae24044f889ff046e28ec161816b1c0d27fe0098657070a0aec310864b120227c417883911112221444d878b02d6063c06d8d9507ca27544b1490185462c9416086331135195e1c2871c8cab1e2c44d464b870a1954325871c8cab09b4310838505460aec16082bd0c4618cc10e8def11e2364c5aa464b84da18841c282a305760bc432582c30c4618cc478893f118e0da46fa8af88c970bc41c8821d1b2624045914621870a004c51f82a30576006438e837d072205ac32a82c30582188410e82f106ea1e2c16f89ff0c96195c4038d93164724fc4e7c9cf118d192e32a82a3070a0df40b582b70c9527fe151838500260df40b582bb0caa0b043c58a3b1135195632a8a3f003218c46084655947e0064318838505760a8c1be816b1476226c1b486550c460edc6f78b548cab28fc00c8631070a0aec151837d02d628ec6fa43b793fe08b41db82b7164636544ff890118ba19543118b550bde379c4638b4d12b21ff4357854715c624ea5aacb551a2a2a3c26c833e951f1d4c4ac89650ffa2a3a32ac2bb05460e1416182150ca931764808c11876e23c24ffc9011646226a4dac41d08ad0ade1c282a3102a004c4da878b04c6086c15b8b230caa226a4dac2a3070a2c8c51f82bb0fda26d44ff842904c62a6c60849ff85460aec1c282c1147e098c59187ed100e27fc2f64c11964637f444d49b5870a28fc151826316460aec3f682c1100e26d21dbc3b700260a8c1c2837507f52e6e40486b8876f0e140098b4b076e1c72569c0ed0a8e144c35388030ffa1d5c3cd8ad292d725ac09e49b58bfe27fc2f34655870a004c15182bb05820dd44808de90546087416082a3100e0bc4478894306d2317431b865517360e441f289b51821317662e85ed0bfe10a448c8a9b181e219a6f4c2a305760e14160801306ea240417888f1118e0ddc1c88dd08c970a8c15d83850582004c51f80190e3a192c6f44e0789120652702c6810ce60d1a701c3910e3938064d98ada9bff25d44de8ca316572cac35d465585c219526fec8671bf7303c48c4df99896038c36849cf951a273c54c4a6d94da34226fbc53d032d261e4a18699130e0f9215dc38505761c7251dc013164a0c3c51d4df5845a226a6f9c93f17de231a22bc457089e17fc216490185460e141bb837d036e0aec0098a3f0f1624043f64a3d8d3228f26f8c8b507af0c9456542bb8546004c51f8385011e021c00c89fb148a0df40db80a307ae361417682bb0c4124061518013070a08dc480837d1b0a06dc05247ed858218cc3f64de985be37a26f7c89b1bdb17cc49f4de986ea0f5a6f3c5f712313766291852b085137461b283e513aa2d32579c05b15e537361d489089b53254c4c18a4f067103be077882a947f0e140b88a3e9ab30eec1bb40b7876e0dea03ec8bf00fa07dc4108d5913f622cc51488c90d4a2d2c17682e905ca07ec0f9885103ce29dc5a288c51b52188c35488030eae308c05b85a09b53) (ReplayFast.packedGroup 6 0x2bec13d4e518ce617dc5e94d279536349c55e4e479c8e394429486971cbe396c4a14e5f8a522b942fc842b157a387a72dc5290d0e1a2472d8e1f157a10ac72ecae5127d396e2fc89350bc72a6c2f18abc9caf0da444d4e558ce619dc6f3822d066e1d4c4b285cb081e2462728c37510d2392434488610a3634b44334e4d90d21a244304beb8ea6103c5f54e479c8e394472b8e4d1ca9394670f85231ca5393633886771cae39347284e5999121aaa726c6891c99395e291811f15361a5c2f184fc9cab23cc34488ea9ca7047c27e805308562a6c1ab84fb05d206fc13480a51967005400680711965394644e893d1c9f151c1b486ab132f200c3ab89969c9b225449883691c97151c116896c9c8f0dd443188691b2e391a70fce1f0d0e1a244994e4990d21a1c4324e478a8e2e5c4b64e179c2e200a721c62d0dc5180e2f686030bcd09061208051104538fe02a84389c63259c2e6435d87960d72717c25b0149388e007801700321f7a70ac017001e00643f444a7894e1642708c6451401378600b8019001e1f6a35ac645110d17ee5478336888f19142fd8664888717ec58543e180321db21bac443025a0dd41f080cd010a250a1f0c12d08860f841ba836d1c5e111c33a86710b4222744ed8d2107822804076869714861b241aa88970afa32bc1348cf10a26151c35a821515a2188c44d862d0c86197c4418c1901160afa5d4cde11131111e221812d06ea390c6cb437586ea111c1f086750cee388c2c48ba91c29111e1f08375085619d433b8e11088e2d3c5d48e0c888f388c1bac3750c161af42234e1186ea351c71f444786ea182c1f08d5b15c637a21bac3e11c620dd42158447169e0dd4711444787c238421bac4470a3e214c1ba4e45809e014c27e4e4196861b2436385811c6b1924052444786ea0f84096842d00ee356c6f4437587c2380c1ba851b1c620f841ba844714862d3c2bb8053160a1b140dd82ed14460292223ce0307c3110c09684471c6a180434b851f0266390404283e09c83111c71a86011c821a5a721c0851b8d2d4e5a983889c83147c28d8e229c7f110c4a14e239ab6388c48a4e35888e110c0968e3506da16846cb889d1a4a38f669086969c6b111c7188e351c7317e43228b0b05521a5a71ac4471c6a1a5c28d83749c6b38c422383751b5f2d3c2bb838a965f389c48d4447888604b45978daf010a111c6e34daf965e0db4221889d1c76226a223c60110922c1c2f5825f088e279c1f78354965f2cbc300812d1b5e2cc471d8dcd138b180434b89db138e27144e04daf965e180434b8443160e356c4e0865112792cbe71a8e3b113638d471d8e39025a36bc597893a9c7717e43228b0b098e1a5c3628429087e14942c18b7b0cca117c234863516a61e2a71ccdfb1c6f17fc5714e35888619dc49b889d1c4e08b4076891b0676250c3aa8ae51332342c49e4e33929e2e32718c4431c4e246c4a18d5b15ca24f2717ce1f010a37f2597c0ed0a8e2cba716c80b181938ae48d860b113938a64c789f9117d389e607889c8f131e245004e25936622fa711c6750cee2ea270ace15122a146c7064e218bfe17e448c4e119c2237f270fc9410d1a24da70ec68f122d386e2be85009c3324e434788c29c2f1d5c4d14e158a3e14946f44e138c8a179a45fc515117d38466078e0c9bc31a3c4424d839b063782707c8eb0d1a23ba706c9170d1a244a705c5830d91382645d86911225381e4d5888f0be222624d5c5f71355380e49f868d126937f644c868d112937a649c868d1261165e0ed859707cd360e3478d829bc3231434889329b9b231c34889349b7f231c347893e9b071a344604d77846608b44414825904a13e232bcd7d13910bbe177865685830bbc16040fb85de03ea1dbc2ef076d0ade17782b6968f0bbc5a347ed85de1fb2643c2ef190d06b617781ac9aa30bbc6bb465d85de197268fc2ef1b05090617782409a3b0bbc6a846b585de1ad24e3c2ef138d279e17789e698a30bbc6f0480b85de202a542c2ef150929d61778a74869b0bbc1a64b4b85de2d2a606c2ef181929fe1778a7e94f70bbc53d4c1185de3142007c2ef001d005e177801693e70bbc4f9401985de006245cc2ef11712d6e1778b5a93e30bbc4f84b4385de2d0a522c2ef148928a61778a2895bb0bbc56e49a785de269a5b6c2ef16d92e7e1778b9e8f170bbc3c549ef85de27ba58bc2ef162d29de1778a7694370bbc50d49ad85de26b23e6c2ef0f99251e177894681470bbc05149fb85de27ea376c2ef0dd9029617780a4929f0bbc4a7496992d20cda5d9c18f032e14dc0bc4ba98a2a2ea25aacd7d122308943f744438d16110c6088689118203b428d88c30a062442578c9650b8d110e60885030d121a1c22189330a3624e407689118cea19c457844439822244434484430a3619444e0889488870bbc608812d16aa180412f8a790bce276c1aa84f508862eca608c9110d0e304444c8c779a8e24fa62ec0cd1ab530466a089111a5a226a5d4c92f117d2e1e289851512292d5648886750ce2225c076851315e12b0606180c9051d25b633b87518ea20cda497c9b3131924463448687122224cc49f8c0f122e249e28f885292231a241b6826d0cea19dc493893501da37d4607833b12321d54488899918ee24ea493c6890bf21a5c493892b0a3608b41b686750cee)) (q (ReplayFast.packedGroup 6 0x34634c85470d56200c3ab87f7137a0cdc19f80d1065203d436886d50e022fd42b38b18910f038c106478986d229bc4ea8c2e8d1326cc19f467583e227ba339c91b0d12244a2f1c16d01b1017e21c8a6300bd0d361a686c888cf01a4144445781e6234a220c4a1086d106633280a286eb12d45bd434d8b020292142c25f1aa20a3a133c1fd03d6029205dc26706ea02ec20c845708ce14a46da8201050a360c2bb8b4f0b56110421542858a5208046da83c11c1e2f044ed835714020d54142834d05c2046c306865304d202942598461001a01c44da446784ce115c1ba80bb0832119c2918d830782148c6c18357009e053408d83f914ee380a233c45706ea02ec20c869708ce38642a385e3110e19d46df879d0c0e25945d4822d1ca1178e3028dbe88cf0f044ed835714020d54364811f02360bac2c180a508d207f43298c0507f1115e1ba80bb0832296c69383c114860dd405d8d2714b610644318d2106ea1a5c2a3845710b619d4433879d0c0e25944b644578c0a219a20cce491c3e1a1c291811f0d2e276c1ab8abd16b633f421540bb8bc6115c05d85230d2e36bc22b80bb0a461a5c2ff85f90c02388444d8df5127639cc2a389f88177178c22b84190bf2119c6e68529078235c450086c90bc2208c1ad804f0292053408d878907f202942c189f3017614d429c8191071910f6250843c88cf178c33984190bf2373220cc4570bc638ec6e686971bb217a40288d71143e36d41e089c5138e098c3648357013607f408b8149029e160c1fc845f08ce27cc05d841888af178c1ba8457145e18042ff884d172e216c72887cb0eae34945a68850945f1a5c6f484f088af0dd42f184571c22219a504cc930b9119ce69286968bc70dd433985e30a36148c28f88631cc2216c2a3867510ce1e742fc8965026625b64268b971ca1178e33986970bf22c242f18a2e8ce70dd43398b071c9a2824294852b1bb225b44e08dfd123622742078547045a17dc2e589f993f219d26fec6710d1220dc48e88fb1226306c44a4a098d2e17e44a186891269265e08f8a2492db24f4344893089e31b1427885e4868715f43624267868625b41ba8267132e360c52d8a330856221c5a78a091c31296e428868f10c9265e1338601068625b44cb887114b6265c1ba885b1412218c2bb86c51bd319144334d1f82b2057c08e806f0149296e4cb86010d79265e300837508ae265c70486970a5238ec5048e0d118d265e1ba8a3308ad19de0f880a488af2144348886084cf0d0c6ca845704ce2ea44438e070ced221e70e88ba8cef08b473a426788ae25b41a182670cee226c4478645110e282444b467784ce365433b89970c8a221c48a840f0bee08b452d49979232379c6fa8e748cef365433b89971cc51b4e0078d1e88af25b41a186d304ce148c22b88531b7d115e4b6834304ce1b4c2ff887084cf099c6c18dfd1b062c6c6e642679b0637f43698de900a2360c6e68caf098e099c53a80a5001a030406484571baa111a706c691126137a66c18dd91bd137f62148de99a9e37326b4c7291ad11b4e1ba88510d2221843478865161217e46f44665862e07c4369438b8cca0324333434392da0d0c1c58e6907160dd46f4860b1cca216c5a78a0910c537a61ba86970a36147c4318a0910b50e2e1ba838b1a4e37a46728e029bd30dd41c58d271bd228cc5048e0c9663276c5a18b6c87170e2c4e2c6011cbd0e2e3008b3113890d0e4b683431bfa0e2c707c51b0aee047c27d438b87162c24534cb4f15ca10aa1c5c57714d22c2428d85771cb20e2c34b4dfd86860dd471b8dfd1c1e349c1b485290d2e17bc701822d0c0a296c2078e0c9c6f25b41a18cb311e225b41a18cb31cae38dc72a889a996717e46598429161532ce2fc8ae2868725b41a18e471c9e3964659842a9cb3148c55e4cb3823e148c54d89db06ae0f445a18cb304d1393e1ba86710cee365c4318b971cb1391e33886771bfa383c7278de88d970e4431b855b0d95349e430868d10c90d0e72383430bf217fc58485231a4d1a4e29185e286870d044b686b10ba2391c272869310e20dd4338867710ba215c6cb8863172e0cdc4cd83429c8f39b42fc8e4711e139d62078a5b8ce619dc52d4e739ca22462736c96d06ea391c42a88f116a7191434b8a1f16a5391e4b68e3b12da39b472b8e469ce3141428889129cdf03e4032815e9cdb2c2473786710a5639b41b48895112e343407980db1c9621aa737c9db16860d541ab826502360292725c0711c9539b63388677127637d472cc5471cb108360e5820c9cd701c40524e4b83e2057a723c93b1136210c49489071a662462584c37510cd25b6723896c945f231c345894292db1a1c4b6860106ea39844388b069413151c7318a090ceb19d4207851109b525b61ba8e61160e148c343896d0d2e17e44a1496d9c9636541ba8e610ce219dc3458885045a2cb44b68337118e21bc29e875303ea28bc4b28e5111751a1e58486870d162312725ce4b113a24f44648b4d1336398e3388d3e9c97365434588851c96230a583cb070d161a244604e6190d21a2c4284e479cc2391a5b1ca9b157a096c21589ad16c539861ba8e611cc639a6291811f09fa399e34b8e658c02182c2154e6386ea398472486011cc6147c0994e6386ea35047244e619c3e18047268e5f9a82376453c4e5b87ca) (ReplayFast.packedGroup 6 0xf9a069c96f01f605fc49e89410a4624dc479852b123610842818341025a034c440814f029203e407b8a050f7d053e295891b0842140c21a80ff029e2cd43d287a90f861f440b385af0be2103c1ee85cb0486337a0b3c6071285034e26081d501e6152422b84dd0aba15943cb87a10f361e8c39387fd166a05f406981110e161c6c5068166886b28144248cf114b601a421a87be946b132406784ea881708dc1448301061e02920bfc0fb02fe25bc49c8a35140a148c498852b122a102c06d8e111a2221ea205c17f01f625bc49c8a350a4624c42958915081621ec0798d10946b148c498852b122a108441e850301fe046c0a78b350f521f4456b8a3514f624ea51aca35051d2b5e303893a881705fc41e80fb19e2102c21ac35904b62b5a205c0fb140a05fc3f4806914b505fe295852301f625bc281817f0292281421a88ef11d623942b18b9b0842102c43944358a46140c21a89330982158c22b887d01f22eb607b87da886b11bc21a4b9b8ac6036c07c80f70eda10842a38cd8886b036c29585230a0620dc47d8913145e21e4218c54903aa1a646c38b8b17461fdc3fe88010cfe25e44de879b0f7a18ec2718599094610d42188c64900b181c2b184c108ae21fa0bfc52312de05fc237893282ff05fc07d846f100928d612183dc900b053c08d8117009e14ac291869513a21e3c40287de830f08e40c3480596da0fa40c388050521061e4548913043a16bc2f8840f0b961f140c349d1809e0d44147880594f624d20bfc52b0a4625bc281817f11de23ac47284211aa21ea43e88473975a0d62205c0f319b505fe29180fb12de140c51a8357072238740bf893317d221f20bfc46f0a4638741ab8391002221e40ea840b02aa27bc4f880a702fd102e1ab835904b6004403780a5036e03620bfc50302fe0a44303840b0ac6274443f440b8a4624d20bfc52b0a4608742378503106e23ec489887913a203cc2a4817f09c6137420586830cf60cf44028b9a82ff1e5c3d0879b137a1d5c39387bb067a05fc2cc867d08e62e6a70ec35904b600446788ad7814a05a60b480d8946b03ec502852312de140c51a8e1900d22b5c4998a8310f938663ef8a830fad2b5e07d8155146a276c1ab89f115ad2fa62b189d095af2b5c34a829095af0874237852b0a46244c43c85f1081e2ae42d78bec946b03ec502852312de140c51a80eb0d4a0e6470c883f1206249449987db064e13044db856317d2007456b880f1012151429f87690dfe0dcc1b886190422034c4af4e1981f628d40758a050a56148c2818a5b00d21f7c3b68be9084220343d58d5094b7296c0aa4a3599e228d41ab83c913b60292708c0f91c212bee4de8afa9c2303dc3f44afb8f4625e4273867b0cfe1aec57d85da9bf301a407c8cf102aa07940524cf180de07c40aa467783ca19da66fc21d0519333e1a98e2f06b52e6e35c863b0c722eea359c6790d6617624e8c54903aa274433d845695af236c3ed80690d4a0e640aa81c113a1234e2d7840f199e172a07dc96f0a0603ec47388e1104e23cc44488ed11de148c29588eb11ca158c26084210bea139c5c987a481f725bc56b893d1272225c291852b06d224c448a84c1084217d434c80fb01d60c9c66f47338b6a18e437f8b9a81f7140c44b836908ba21ec39980fb115511762a888d281f7140c07d838514b61cdc07f811702922cd43f487a5011a260c22e819699bf08b42d78c2f999229ba5edc40f19bd2b5e4b78ad7108e242c496889d0a5630ba574c0f31ac219f4686473786b22f6c1ab473386d20bdc1138737149a0e441ab835501fe090c59a873304f92b5e56b83690a462c2256bc5231612140c291852b043f11bc41b891d11f6244c49986990a8e2e2c3fb88030ffa20044de87770f361ef431d8d71094a034438086db043e08ac3948df9098a2ba239bc76f0ee61e8c39b8b3515ae09f24f5c95312c227aa610c37706aa0b8e1718cf083bf23542c98591184202ce05981de9c1f0f941f382fb03c138360f2818e91d31a9419388e9184e066c0f0839901620f92704c87d084221da701c04d1cd52e0e008816d170602925d9cbb3036e063a6fec2f707d937a62a480f316dd36fe17d8bf4838b07140e986da9b5f1ca40774d71874632d26a8c56319ed349e16089350cca028c00880090fbd2f66023804b166a20da5ebc32b022103be0778336910f29bc4c883e50456221a5c9c40f0f86258411685cb17262ad42d885b317ad2e4e20787c312c22e4c55949b78ac62f644db8a6492df25bc692cdd9138125be291896e9a4303cc6834d118d323662683c22d081e344267ec895150621aa649cc8517ee1894315845b0d7125be295896f18d7211c485892d127a23cc44e8c2f923627e61b48d3292df27e4498889711da1a641b4852b122a20ec47f85d10a06276c11685f7081e345464286250c562fdc5fd845b0d720e441d0835706aa2e5408d8265014e029222dc45b18be25bc6354bfb91aa116c35b4bf7901e20243ab87c31aa527e66ec852b0a0627e447588e50ac6151c47885f917522fec0934ba98982202440689610f56341a4fcc9f9161311bc44a4a5b829a19d2517c0f701f21f7a4fcc52b13ab11bc1b48837123a23ec6998912938f089c2fb89b586d2325431686810bf525b617b8bf691a703cc34c8b2d0d062e8a3c4c2270f11))) (q (q (ReplayFast.packedGroup 6 0x317c3ab86db091e0342515c0c51b2629323fcc6990ff21a645154a4d818a151c34c88bd116e207c35587f7100626f43bb88d5045a34ac06849d5898a2c024e8c24b17891d2e0ce80b288a7278c01f8452845f08bc3a540af815e16622f1c0f70bc5261612583dc83bf077c28180c5130a23b443d85230a5624c42608915112e230c1b28d20930b077c28180c5130a21cc29188eb111222d46f480f31c0126160ef8503130a148c67e498583be140c06285230a5626144e8898b873e0d944c549d1950623024c5c1d50a92164a4c2c50310de21e443b839f136d252607989628ebb072c4c2459393162e2a0efc0c503be230c44b88ed1bb20d945f78939127617e44e841df8a56148c28180c503be2224442839f111e26dc44a41df8a56148c0bd8503025a164c473882711d6239426085630d32151c5d481df0f7225844a445938a56148c4ea4047808e1d7454940b38b2602cc2c845e38232178a50bc6990a8e331a4f4cb5f149927461cf8699137126de2b18547175228f2402c79d0cf22bc23dac34706920434122474b882e172a26fc40f11490a761cf83991165034e6688700818b061c069829d1a82250448588470682031402a8075123610ac1e48abd126d03160698187053a09b406282c39c561a5a062c18701a60a746a080c5126e25045e3821d046622c41848942853b034c161829c888b1114215429d853a061c0698e53126e061c069805509be1d2c34b47698d3e296a26fc9411216211c1a083c912350a76069829d05870b0c26f467584ca191c5e544df830e31aa14ec187113a23cc49e892d108e034c1a0829d1102137c2828e53126d137e2a480f303aa0da44f587710f720fb41f389bf05f60bd40d586df07661ed41938d611602130c2b8429d913a250449e829d09be10b42a389370a0a13041b4867501b603e426e87bf0f421d5c4c888df05822cf44584675926e14140ad80ff0cea246c49b84c10ed21ee44b084db08121d2c229476982be07042cc84a108aa1d2e30289428ceb10845ed8b3489bf047c33a4465984e1d2a218c58b086d101e06d8ab0841308240ae421f94f60c7408d89ef1add061e10f80d3068235040c388ef11c2209c203805500ea10ac4728abd079223aa203ca331a82031447588ef11e223945e3821d04660c2445143c9884217c409684c10a0e103c5e38439044a08d43c087830f46258459a84e709be06a40678a6c830f034c10f8d41030e2b5c34b43098c0e285a0c3c0d3043e061c03a842b157a01bc034840713b639c41e480ff022e046c70c80a50f1e0f1c184839113d203aa1e4c0751ce201bc1ac89ef06ae096c0ac80a501b60f2407586a51a1a10c20c3c21f01a6061c0628a331ce1061e10f8a33043e034c20380c513b6119408b811b030e1a5c4028934830f181c3a08a7b04ae0a4470c846f030e24ca232c21f01a6101c062815b01b611bc218c879106e23ec49984311225031608f8abd02ba399421589ef09f6026c06280c70b0a0a44586845f007e1072203c21f01a6101c3b4806900de01d473880d3043e101c4ed89d101fe045c08d80a5078e03ac1cc89e906130f1c07583990d4a096c3038309051626dc49989130fbe08dc232862d1151274650289d113de05624e8c0f7145e2e6c3ed476981a6087c20387691ce2182c34b476981a6087c4ed84070ed2046c07f8a71014a07c40af846f13a129c612d83c701d60e643a089e9936e24d23a0c6070e81274608d8a2f0f1e27444b7c60712691da614e842d02b6281407c8a2f0fb610145758b9a8c0718dc30146758cea0572203c17f01ee101a3a0ca7b051d1a16026815a883318243b44407823e05fc55e8a0501f2101a14ec11701ee056a10fc21f01a6106414e82c38bfe1a5a0f0ca6f0e9a25643b2877311d102a634c82f7142218b44f482c310060e8c1d0877707da02a40f0429d912e08b447683690d3220ec47f8921122a17dc4e3840f127634545fb85f90c5618944b789310852130428385e50bd23214683863704861e343a780e301ea1ae436a874118c220ac1cc83a1053a084c342496f823e13ec1ab855b07221aea20cc21f11da225c1b48699107a20ec47f892101a624e44b78e53045a17cc4da85af126222ac49d84c114b6236420c887b01c3154407088031715296e1938c2e92df087c49c889701a624542158abd0aca24c2070c36901c125a633e867912d1221e34c8895126633fc45447278f462d4457d421f843e2224393888711ca29c422b48878d32209c47088e718351c9e10f80d31ca6115e23788ea843f087c584821f13aa0da434c846f0a8e247441b88fb1716157440188790eee053c62f80eb02ce115a10fc0d3043e047c55e842702fe0d5c27d83910ab61c9c44785471632103c2888a9110111c9e06d83690a8e2c646d48808843f034c7298b0901a6394c10f846f0e4d1da625a84548e4f24cc48e883711f61a642ae85470b5e17cc64a8879171622a44018d27029e03aa38dc46f1269087e7388369043d15961168bc68abb0da43c8880301c31ddc3ab80e0829f0da41cc814e88af349c45441c582d63832070c1c51b5e0cac07041c598be07141f38dbf07d910d62d785f3191905fe08f815b02b202fc4f7417d8012028a0b3c6990a8e1aac4018777044e37f40ee80d0829f0c9c3bb87570ed2221c1f340fb8b1e) (ReplayFast.packedGroup 6 0x2d9454343fd92a20bf2161c41509c509be300825f051509364a98dc482270cac0894209984a15b20eec6a30abe1aea062c40107fa2a9c42b401d803a24f42a388f3018a2324496890b108e0d7c0ee877112a6260c6d486550d561abc07a80e30d361a7448841dd803a24f40ee85111236141449b8503018a2324479835f125a242c423820910061d5c32a896301c609bc1614209927a2324479835f196e151c496890b108e283435586af11be1a6c34e85d3116218ac698894305e2128c302889d1b4e01d411c8237051e350c3df826b0bc6046404e80a10411077600e893d0a8e23cc06288c903ba1dc44a989831522268432a41dd86be0c942a3824d022624b44858847196e16fc3fb8803100225d43ab87bd0caa258c11280470daa0e6c36d81dd185a0fb22dfc35f196e0c942a3824d022624b448588471afa1aac357867b0d3a18ac58085bf0e9e34c406d86dd044a195452e87550812103c3de891b0a56128c44e8b0d00ea1284589815e89470bec251426f86be32dc6958d6904dd174e65b85470d5e359c31789ff1a61163e4ad862d1559011e01487f1019e011a251c2f518b1127e0718cb1012909664fe86548163180412c404786be0f941f3898101620b2c24f401d803a011c06288c311da1a641cf883b11fe24841af84a30b1e115c49c86011372174c21485d50e9a1dbc32a8a7d043a0bc46d345d5873e25d44de89090d72090c30145d386be0c9434c883b11fe248427280b318de1d343cb87f70602103c2dbc655034629ac6be8095190a24422c7c35f064a1a641cf883b11fe248426084c3098a24c4152874d0fee35f40d18655122229aa251c35f0d320e7c41d88ff1242148c6ec89310982115c49c86011371115e1af8699064a0e7c39984570e9a1fdc32a896314d62e2c01480e30a86153c3f785b704161c1c3b1890888af0c941cf8975137a26542ea890886031d343fb896309ae2e2a098c4210be216bc37f8c990f9e04c20b2caab12b503be38086db1aba03ba049c23104461b42023c047003a024c28881648127011c22b801d008e024c3c887fd0f362ae40b24093808e0074049816594662392049c04710e6007406288b501260c942a3869911c2239c20784a30b1e174c46583a9141a2a4464287f70ffa20243b2879b0f8a1ae46098a6106e6285c26d8ab30c2e059433f8301066a1c7c2e6862b0db1174e2f182c10fc5163e0348239061223c2251c8a3046618b450883eb87d61ff2049c52308ad011e06280930946011c1cf835f0a8e2e2c07dc7f7100626f43bb80fb1631011e0628093094604b41af86990a8e011c5c580b30fed128e062801d0946144451988ba8947031400e8cbd1466031400e854717161fdc3fe88010f7a1e6c50b88030eae26f445e88b7103e22ec2078ab3094a136c07a86830946156c58c87f916462fd2251ce6709f10fae3e2879b19da136a049c5230a0604b465e80478a8e0e7c192835f08de011c089891d11f62e2c3fb8803100225d44de87770eae1ef46518909016a32dc4b180f501250ec61058254875f03d420b8a2103450c0633d82a4849b03d420b81a31366138a089c0e313a9024e0498113049a1c1205ac1dd07d602d42cc41a381ea068a04ac0e318d9024e36e86d70da21c3c0898095012606746ee86a117a1096612c85e885ff0c046d9401d803a031434c88ed112e230c1cf88ff04de2fbc401880f14d62e2c35c860f08f6150c6338dd0854b25d44de8b2b0fe1077e152800e82ef1a6460e414f86ee05dc1be40b3873e37fa00ec14f11e2151c34c80c5116a163c1d783b1104e239c09683251b2a2cb400e88eb0ac6141426080b30f6e1e8c4de89951aa2049c2e988ef0bf22ff200ec14f018a22d419286991b2a2cb4439858f0752232c44485470e960b0415588f1075e0ec441388e111ce077c09685e30fc6007411686b311de17e46b588e50a2217dc207875f101a1cd43c1855b05fe13e420f843715e6128c122862501c632b217fc27d04fe016c17f480d8a221d7c3dc80b28d670c9412585f30d661d6c3e7834b1aae2f3a359c5f30b5e08b419289530f861acc37f474b9146385c35546b396e62b6a2c7c14f03be151c478858f11d6158c28284c1147a26dc404880d11ca25843d587bd0c0a29322c7c14f03be03142a38699111222d441388e111ce04b41928d950b1e156c2af86b3045a1d2c4a987c313062b6c35380e301ea18ac63086ff16e613e42fb842711c91d2e3ad87f101fe13ea359c6b311dd163e34c8325165a151c41388e71632203c40687630f7a1fc454c898101fe23bc1248b2711ca14443a5414f818a053c09685470d3222141cf8d950d561fdc40187fd12ea26f43bb87570f36328c4848b190d720f9c6b8865505ae07742c7820b102e224436d870d142e241408980f516dd285e0718b9093171e5c26d455d8cf633bc27e414f829e262c2ae814e82ef06dc0bb455d818a22f445b881f0ab9053e0a7839f142d29362c884db1aa212845ac4a2b873e09bc4078b188ebf14445c946b3845a0c941258a990be616bc3ad875f12a61f0c3e88adb0d662dcc37f4047808e20da0b3c16d15de005a0a7c0c510de364c0ef8a2b0ab603142b188c116e2159c2a38699117a22dc40f86ab10061ddc0a78c5f01d6059c44f82c10fca0074695848f8d32151c35588030eee)) (q (ReplayFast.packedGroup 6 0x8b45c581e10a7a03ac3708b168e1b1a64198839107320d5c07580ff18421c34283845d0a0e08b44e38bc70e4e0e14456470d8dca0e14443429d8ab628ac58c88b70539178e34c87510d561a043fe87c50b950a76116839f053a231440f889f0b5e03842e5886f0f8a07d42f1838505821ff43f28b8b011a03e46fb44d78d320cc44328b970b5e103c2e587cb0f8a1d5c3fe8337067e2e2c34184d70e911a862498497092a2f52088c699066208b4703840f1a2a2fdc3158625183e1a8458c86b90ad604442018259116d044634c822d0662103c5fb8c1f1a2a189431585070982341c0718c850f1a116c386842117de044438f46a1881e141c260839f0742231440f88b708422f6c27586a109cd1d2642e885710222e5c2fb840f1a0e345464280f501c618ac3128c610f1a172c4158b108e6b0d0443284210bea141c260885d10ae204434c8331172e234c2078bdb0a9e34545fb85c309d6189431d86a08e670f9c39781c10aa61c82397c4b10a4a18141f283e705e2070454a87208e4f130443e88771c121c7e5ed84ea8dff073c07386ff13611b5e29e87208caf22ec460886f0c73103c2b34265838e31120c9c6d70662226c4218929120e064c13280d11bea2a1a132c9071252210c44d83a107461c1c2a7854304c7241c4948843113637d454389590ee61ff462986568327241c494884311361a64198847b0b12219c29480e110fe07d413181a10d5614f443f89291086226c6fa80a9115e18e40f080eb070a0edc0c9819702da023400d41a18fee200c4de877703422c62131c391073e231c4ed835506ae0994131811b022e0294737801a8e2f1d5c3c980ea84ab083c12a470f945622f2382c16d0e0a064a015c02b10551c265f28e5a8e0f03b434c86ab1b52200c3b8875718a6263461a8a868e0b154c2aa81668daf226c36b8df28343317c1f381a11c1d1b5e36b889a8dff1c5c09e46d78dae03b434c89071252210c1988def1bea0cfc4ac8a8f01a21dcc3fe86250c560e841d18c530d56150c62b4123839e048a372c91d11f620dc07088788dc3247447d883701c221e41608a2e8daf226c49f86991bde0cc423d858910ce210c49489071bea14a407089b510fe22bc0fa863902b2057c08b86d7023e24d236bc5af09822f1c3b4891901d601ac160801a8c7321fc494884310ce036c07c80f7067e006c3a6895905821d943b988e901d5174e0358b5c82d3182453d82c904b60a2a090c12102d10b263048a7b05920292198c36b0661159e26085070ba50cc631c8567066211ec672835f118d1ace508862d0ffa1f144c7463986620f6c09c456786620f6c6ca43318c72159c4e286390ace11ec1988ce513b61a8c21689190c2f14a4305807515d6114c4f18da7051a00f416e86168d4714a408f8b62866b16bc21084c1068225e44de8995066a14ec31d83290e1e1cbc129447392f211ca350c56b0ad213043bc8b950e16298c68486e10f050cd626083410f461c9c4ca8b350ad62f5a198c42f0856159c23d83310a522af2198c47b0ace18e4672893f08f6159c31c8ce50a521a6420789350a0e2f1c19a83308c73159c23d85290c7234b472b46398c720da444c463988f618e41ed83691b222b9444d46398ace10bc215847b0a522af41b48895178e0cd434c8369112a103c2838bc706630cc43f046178a4e26b40ac815f0236380a301c87f081e174e2a88c7113610ffe1ff84030bad170e260850710bd16fe2a186aa8b2717c4605456787b6365c0668866894f16bc2f98be688f71ac41ed806687d7075c38042fd881e0fac353422b966a1c4409f41d980b60a02033c01d00ce215447685130456358a057c0ed0a26151c12687b903b202bc2e1426f8dbe2eec3ca84a6845721546cb80cd1ba5024e6b38a3e80cf019c049893b04560e441cf8399118603ac137821d045a225c17e823311550bf61ab80ff01da0dac184805505fa21ec5f08551027636a438942fd870a2e746818dad1c2909be1cf88c3072203b41b58a870eaa2a7c13781d7143202b461d813a84df25643fe8b8b0a8629ac23d83a1074635f462a422b8d3224ec41e883b11fe2484076836b04560bf444b85670f262a1c4b180eb043a230c2c988ab062209bc49c848f055a0f940eb81c707fa18ec404898314d6188c07d448f8d321dbc3b889bd1b521ae42a78639046a123a2c9c36b0ace08cc54345678d320dac3a68959137a1dcc3fe86b9055a0f945358b8b059e075c0e3847b0c1e150c62a42fd86d620ec47f892101a230fa115c87b17c2048e2a8859281f7028c18b870881a31a641b5874d12b226f43b987fd0d720ab462f8c5314d62e2c0e3870108f6183c05ac5430ef1024e2b68067803a218c433809307220e7c1d183a110a202d430380cd13b6019c1cc80ea80cf1e3c23788611022215c42e83c706ae2ebc09180a514f61f9c0538067135e034205ac5471716200c3bb881110ae21744268d971a5608aa049c547171620043de87fd0f36200c3bb87f7137a1a64433881110ae217458c86b90ace16fc13680cd01f60f9450b80b5059e034438086e50e92024c17e45bf8a8e2e2c3fb89bd1632159c40087bd10061ddc408885710ba21346cb8c5f01f602d4115448f92a636a419c8543186d08ae068822b091d15b61b58d5a89471804099404792c6011c32a4401931a) (q (ReplayFast.packedGroup 6 0x227c188866f0cda18cc318865917be027405085730b5616942a982048347174421584f909fa156c07f81a311760e7c44641a381da1a641988515081e2bfc6428ca10a9e1d6c3898809194604f45ff8c1f0c761adc45b81c703ae35320cac175016611ec57284790d320cc407081a3032a22ec104c39f112506561988aff0a8603b434c840f0b262ac43f08049056e0c9445b41758b5e02cc07681a10d3202a4303847b19ca0cc435889db15ca351c281851b08ba2bfc279853d034613040f48877114a05d407583271992308a0bac3c7070a286c051894f149625fc1f4819502ea161a0f4c4c1156203443cb41a395fe150c34c80e10b5e244c41b88fb0be2103c1f041a1942208cc1f588028267146c6a340d188421e8c587847281671a64054860708f63394198881110ae2174068886501ba214419281a10ca202ca06ec60715ca04ca068c47b0152339442e885710221a6419880d110a20e7c22b84c110c2146c152820881a316bc23d80a919ca217442b88110d3209b45728d4710b6140c28d85f1081e218464283350f2e1f043fb809507bd02d6054833108f61a6406880ed034603744638407016a24fa06ec0ed06620e7c4498963053a24d205ac699120e24a442180a9066203741cc874d12b226f43b987fd0c760f9c5358b8b1afa07a431580b487330cc405480dd024621fc4ed80ed0d32241c49488430f26263454380eb06520cac10e8233046a123c36a88af07ca0f9c50d838505e20994162863b0c46339a0d1c0ed120e24a442185030a4a146c57f8919126a150c15b8ab081bb276c34c89071252210c1c8839907420e8c1ab835501d603fc12d80dd12b21ff44d88a1114d62e2c6be887f115e18ac2a180a3014e343a06ec9071252210c4c68a87065208cc11a88af01ba029c5cf80a3175e21fc49a85090dfd034634c89071252210c054833108f6219c29480d1127e27144638325016702cc3a687f712c619540d18a6b171635f407182250a861fba068c0a910ce11ec2948699120e210c13685d1076e231c4ed86a3126a10b42608617123217c41e4850700aa0cd40688602880f18044ed825f06aa13d42f3839105da029431b86b91b16203c10e83eb8eae2b52059c0b30ba90f8615b86bf012a1d4c4ac89650ffa0f7e4c7841316aa172a1dbc47b10ce14a434c89071252210c1988457098224d405982098e9a1fdc4b184d1171507a60e383ea83c30c944c641938a0e2ac209dc017001e0f8208ac55b120102a623d819306621a6405481e1025a08240f4807700a6045433a8427112a142422e8aff02fa21aa08ac47b0d3208240f4812d00ee12c430280ed1122222c40b8331113210b42728115024621ac399877112a6123c543411586821a64358839107320e841d180eb022a200c4d88a6b142221ac3118883173a33a208ac0ed1122222c40b87770eae1bac4c68a8706520cac11a882b0da22414132870b07da0454056813a841303b4198847b110a0e7c4498963112a1d3428d80b283d30cc4447851515fe150c2a780ed1122222c40b869908f616242078ca10e2620240f485d1056e2ac435f89590ffa35f436c8bfb0f62082215bc7a10f361d5c3fe898d150e29ac6be8329065608d43f741e9911e0cc42078ca110121e0c3d287710682145457f85430a9e14f422e886b01da224444588170d3211ec44c842b1c0e1acc31d8883056e225428d8a8103d20ab41f281c70603075c1fe41e987220e640758385173a306431984ab011e12342d6841b03d2002401f878b15410ade207851513be10842e1879714c615ac30d41e1815211ec0c98ae5111e11ec42685291122222c40b86990662103c0f08885064a0adc2fc81a1085202cc3a687970fee0c042db42b7873e11ec42685291122222c40b8331113210ac22b84c1112a13e42ad855c83c3223c207847b109a14a444588170d320d046da85ef0bf222642158abd112a141c2b383c9066a21ac02a80d18f2e07d4203815e8153064c06880a882fb253c36b40d195ca11ea054c0a9181e243c47a882d066208b4543895901a21dcc3fe83a107461c1c6298d7d0a9e344a088c05d0a2a03b45438c030eaa1d4c4ac83df153e1b9c3b9870881c3247426086a0815311ec0c983310b12044442d890f11ea20b4070822d10ee02a40f088a501d605f42fc8db4853b0a943a6417d85820e140fa891717de22ec5258a4713b61cdc3c580a51436045c25b876d00ca032a088c1930d320cc423d8589022217442fc817d053a146c1db82b7116e02cc3a68b4c876f125438742b789ca1a64198847b0b1208b42fb840f1a2a2fdc2f1862b0c4a150c22d8bfb0db21ae43d88af8853b1a642148c8b034222f440f88b70cae038411689c703c2227c1db80ea83430e7c4dc417d8bf2174434c847b066216246da881110ae21745cb80e103c202a42fb840f109603ac4278d1517ee178c15b83850c5618942a1845b0d720e446878ca9014e05f43f341118d320cc423d842b09ae14a40d0822d1c0e103c4e3811117ee307c2b2829d09f115964608bef1265068623d84d70a5210ac55e81a089af21942fa84d6834311ec37085291b6a1b940d089030aca23ea372c9250aca2472370c73510c106862f7869509ae276c38681a10a0e1a64198822d081e2f1c6498d1483430cc423d85890dca20dc443817b0342) (ReplayFast.packedGroup 6 0x1c445ff4263835611b20cfc50d094505e60cf82ba801b03b41b580bb026e0e440068a430d9224d42ad84c10a1211b457f853d0a86153c0bc889b181e246429282631bea0b1c1668a1903820d4c5c641798a1a128c48c893f0223064c044ccd704110036076836b026e0e440968d9f14861b24363855b0af619243228643085a1c1c260850915fe14f42a8859d00ee0224006886b1a0e21da044c12d001e005c00c81290fb609a43b6820906ba00f638b87ac801b0e4409b836b0a122bfc29e855114861b1c322842d025a167403b86490d9215ec6cf80ed095600f4447882f0e1a253c044800d091a186c4d5822d0c462a3a01ec391026e0d4c1c8813706d6142457f853d0aa2290c3638645085a04b42ce80770c921b242bd855b1b3e1c344a78089001a15ac6bb8a870e9a1e8c10481111131003620d800b001a00f4094826903220d740bc459d8d8e190c364857b0ab6290c6cf80bb0c0e1a5c1a9859d0e3e0d5c07f812914ca005c3d687a50b3e18cc3ab89831ae621b2383c6c70c861b245218d9f025a388c37f86070d2e140c2cd8aff0b3e154443c46ff94861b1c322842d025a1b4e03b875e8b3f1b242bd8a430c0e1a5c1a9859f0e1a0d5c04480d717c60642102c077027314941024137872204dc1c983270e4e0f6c0968139118e1bfc2608706826f04dc36987278ada230a369c13707220e6c1ce812d07b604e4325856d064a0784490883d11fe20ec3a6895912ea1e8c3fe86c90d8e292432489310b02029405386e0805703b440187fd0eae1e6c4c6802b13bd11b60cf81a7198504de09b867d0cf61a6c34e874b07b604b409c83910d921b1c6cf857b0c861c1c23686d28e0f290c3638645085a190c364855b1b3e1bfc5ef88c5131a1424255874d0eaa1e8c4cc8209154e22ec20485250c0a1132369c3910d92156c52183db025a04e41cd839d0e921c9c383446d88da153c369850915fd1c1e39b891d0e0d1da607681e10a121cce084896a8e3f29ec0fcc6070cdd04de1c8871f05aa0e6c46388210dfe03b438684c10a122e8c36381370a7a191443788c503f21c8415b88ba8e3f0e4438f85150a12290c3a58ae512251c7e1ed812d02720e443a58a430d921b1c2ad86451b061c7c1ce819f034e1bfc07684c119851c7e3a583db025a04e41c880a90e3e1da445e881f0e651da6364855b14862b940f087350ebf24ac44a474b87b604b409c8391118e290c0768b61126a258c2ad87358e9a1e8c3f5471f8722290c1ed812d027202a4364855b0e3e1aa4311873510421d26008800900261f7c39bc0ed0fd6334c4b147358d9215ec3868a7b0c0e23da38fc39114861b1c3228d830d92156c3fb87a317b21c3c38f873390420ecc393c0a70e191c7e401875703c11c562f9843504522ce43e5470f892633dc48e470d8d921b1c2bd8e348e171e1421d436f86de28ea2e3ca7b0b8d1c2629c89cc8e0f23ec41b89c88c5f153c317470585ce1b1a37fca43118118be31786ae8dcb22ac52188a88dc316fc6be89c90a9e1b6631586ae8daf156c3f546d598661c5462946d1930616fc4b086ab0d5e2a44625869b08ee1b622dfc69d0b7d00ae0158a868d7f0f842e545c780e6032a110c6a107c2172c11085c68d6f0c9c66489908d470b043ed4231844603d4118833e84471b544158223066d1a862a18c5a8d1f03cc19f4675802200243f3424f868e0d24128824f14cd195e1148b248ca31a042e64401855a0f940e381d705e6024c36d88030eae100231dc2c101d5186e1168ad482cf22b416081670fb5185e3c880e5174d180e2608e250f25178e07285d595920cfa2a0c5410b8b18bc314874e8b2704244ba87a30b25019e05d80668b8718cc33745b7983a1d322c9cd49159515ae2558633188103a605d80e910563322206c5f7081a18ac68a4567848625d40ca40e185f60382202c03f0809076617d81d88acb2d3443a86cc8abb10ac55e450b8a5202ec00e44f3809601242ed44d790ea2b6a054c0bb0151024e1798092893f02ec3b4448f8be2234a23dc36912d90f2634683c8873f1a3c1cf44798a0a37a2137cc4d04dd11ce34887b482631a34098445b8bee1d7a22bc0bb0b8910663488ce08817142c5d440e986d603a2203c35318210fae1b489e887c3100c63043df870a2e0a1eec36910290f262f888ce876f0e14382432b8656127a1d1c0091bf10e7e2f989d087331a444c243358026102a198c69111250c062fa8bcc856f1a342c942a581762f2214ec0bb1119082634685c2840b01cc20c41d38d1a0f720b3c38502cd068e0fe8ce2834302ec3f84195817626020bec06f051105d633f84e08267038c19583388247013c09280a481c3074c1f640b58a0e258c4d98ab081670c9c07540a9815202d423d8175026611ec19880a90166068c076869904da03840ca817d073e258c091889312b221e43b9873282fb208446288c109821424590813715fe05f443740e18a2a03820cac8bb0412244a070c69901c203b40d08331081e32843b8875b0f4a20245ec8195073e29f465183e70d720b3c0828300832b2bfc2a1869901c203b445b81951181068e07680dd15ca351c492883f1206245c281851b081e32144998195856e277a0bac0b301da068434c80a90c0e11ec67283310d620f6c2e88175032a146c0d184b1040a0e7c14e8962840b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc30d874d01271e8c4bc84e918121762015c0ed0176071c0968093196610b409c84c100560f2c075860301d216bc4208917040a164a015c1c7196610b4096824f00ee00ac48b8c0f113100ae0e38cb3085a04b412780770d92156c0768111111e186c4ac87730055093e36386430d9215ec2ad8d9f0a12130407680bb025a351c28683570b3603fc0948ac314ca005c3d2859f12c2064c43b4139996620e42b5859307a60f2c25b80eb0c2204b421689330da620e438f850d0c46263c4894093838e0034127809309820cc4659882101da02ec096842d0a6616bc07480eb079e291409c888500ee370209cc4b710421c7c3118e29027222ea049c1c7001a23040f0874d12ea065412180930c8a2d12049c1c7118200340498532806b37ac01a4093838e00342b2891d11f620dc04981e0849f03b409686c90d8e156c322842d0a66093c1988111104222ec102870c849f1b1c32285330b5e367c321841909561b242bd80bb1182247441c88fb03c20c942b2870d0e9a1d4c44a80a712ea259438f824f0c4608d420b85cc84a303443e041db814a29146f141c7825a071c32581c70aee290c5a7851b160a06ec02986c505da029451185df0d2d071e35a81c6839f13ec67d8500838f09443648e3909ca00340ed856d07fa0f2c47f8921127202ec07682ad01d616bc20081cf038e1a7c3c9832701d218ac3a684c3098a1d9430942519c720942200c0ed0802225c5f989670c351006303859d0d2e0f2c28f80eb0c322452128c57d0b0213940ed856d107a24e472083fd04a22bfc2818853170d0ff63b889530f861e4c33886e484a3154443d854f0a86029c41d892111fe003415683e5080207040e382f11156021c12883fd0c0a12d42e18b791c290ff62d780bb107624842b8891504da103c1fe8ca10f9e357a128c83d0be217cc48a8897096a171a0edc00d0e4e076c2b6856503c223fc490883b01271d344ac89750ee61ff40ca825101251ad635a8a688d6f002c20e4671879603aa2b7c56f118514ce299893283b724e40ed88c48c9f039c6c74619931e18464b387928bbb12d45524597814a2d0c32786c68b272d0c38645719b1a24522b7c33112610b0e2a282c288332f7c1988e228823231c1988934859f0c9419388b284cb1a442c9412f8e9a1d543d18787133204ba0ebc07308a103a634f86b68057142457f854f0a8602ec07682bb001a0f9c1f281c703ae03a447a890f111e0bd413289c9005635f2074c50901760b3c07484910926249424688910bea1ea402e870a81d313040748961117d0b3e481888b0bea01743cc40e98e2600341f381d7038e0f942848aff0a9e150c05d80ed0576130420082cf00ba0bd409f82651392040c5dc802b0d361ca43aa86a913321844553841101d10b3e3e780bb01da0aec44c83fd08420b3c16585af0bb9076e0ed84188a670cc4462412f838213043468421041213ac21d855b025e12840e1853d0b51037e34880de8833144c0068571092212542cb421187960d5206fc69f0a1213042728109065a0d2464184190eb61d8424a84030ece25843d5837106e62f6406f4093801a0f9c1f281c703ae024c1fe40df8a66069430c82110ade1ebc06f8c2a83b700340ed898907ce19f45734571801a02a40ed854713120f9c33e86710d3a1dbc3b8877512ea1b443de83490f62352c0828570812718bc2df80928b6b0c9c58044dd856e2462131c8d90726230a012c4c309b9003605483db001a211c4968dc7121615b449e8263072a0e5c4a1847b126e14243c989590ffa1dcc193802484c702a400685b5128602a4006839101da15b449e83db1b8e1c3c4648711113a02ec260850904c62124496884715fe1b5429e855107662204163894f0e422cba388c0dd15ca0d544a0891b04860ada387c0a9001a02ec1ed8dc701da130428482630ada24b4423839b064a07840848b010e9a1d542a187a3153e1fac09e856f03ae238a2dac00d015224dc054800d0ada24f41ed8dc7128611ee28d80ed015204b46a3889d165e186c25880770c0a109c3a98abb128104de5728b2e814712ac33786230c66121c4588c9d0466246c013c40f19da22fa012c0ed0dc2075c1f680ad15ed003600683910e22130428480bb06d615b407689211076098c013869f072a1e4c19386b70e9a1d5458087a31332150c2a789df12761b24363855b0c8a299449c81030b6a1fd462a81d70049009e006856d072204dc38884e5098214241b588d90d8e1bfc44b86c9017603b4131883b11fe20f4490834101522bfc36a8551076621ec16682d1004e22ac0518385013636b42c1402786d62bfc2a8854301da1b54113847b0b8a2a1c37e87550ea626643a28027055d1bfe096878f146e03fc06b8ac310b20de443d838505cd1b962b68931107a0dac096864b0d8e191432186c91c82167449c857d112e385438785c3086a1b9223dc0ed015211ec37f81c703ae33aa388c00d026e15b4498883d06d60e44096864b0d8e191432186c91c8224e42be8e150b3a225c38785c30dca089c543875312ca10d22e1c4af062e170a387c6050e0f303c48a46ff86d6089c4e18743150d16763038d1b0d2d15ae36386c91486367c09689350dfe190c3038e230d2e2b8c2cd891306ae167c20780ff194a21e2246c4950e1d11b642c80d7146d0aee28484e517b2) (ReplayFast.packedGroup 6 0x10a42f480510a52140c26d84e3098203cc43c85d9055a24d22ecc0bb003a0bbc50680ea867707442f142718982141c683424f9ace18bc2df878c812f16c42d7824e80c714e45634023821203b419280bb0f2e1e844ba87a30eae1bac1eb834b166a0cec09f813d02f20b5460380230156018c04b84210e6209c22cdc0bb064e1a944ca4597823213f227dc3c1022e0d5a21ec43d086913c61fd83f303fa27ea276cd9b1b390d4e1a9869706ae053408d8a7707f1116e3028a1e866b0cd421ec62d0f8d10ce1b08432876324cc49c887d147a20244c1879085a736e4199866d07f22e3c25d429b87e60fec13382ed0665033e16980290752294424d8a610d72033c105829a84e309c41d844318bf625a43408a0887c7047c51b42a98b5e103c2fb88f9151507a634f8994825f1914660406791e220a409786070d2e140c0f485970a46146c472885511da03b4207854700ce2acc1c4879d11de1e144b285f10b5e263c2e586230c5a167c4eb8055087907a6478812f0c0e1a5c28188eb0552239421480bb086221541f189c111de03b40f4443181760aa447288f1025e181c34b85030a52154c47688ef098210842a3840f0be2136c247879d0b3e1e1471f43e391d622d415488f1025e181c34b812d0a5a03b427d42a991e204bc30386970a062b9450f8855019a23b405d806701da342c3cb87a109da1e8c3ab855b132229943f588cb01fe28dc45a412f825e0aa4477888911e223941f184f1045a23ac6078bc710a90f8e47288f1055223bc44484f111d6166c210822d0176140c2fa882711ce238429488ed0982103c5ed845b091e139c3c18430825f0aa4477888911e2181450f83e3025d0aa644488f10bf21a5c2ec8525143e23b403388550b8e0aa22ecc5f9105223941c48c0f0a162152278c5af081e22242fb80bb181e08b442a85cb09b2148c3e588b51b2a092c27845c7810a365a2cfc21d0466275c1484597924e23c2278c3250eae1d8c39d8ad906962edc13f42a991e2303c47286050d2e0aa428f89611a1623aa154c58900ce04bc47787a509e222d434b88f10c8a353c20f8945055223aa278c58911e2019c3228cc11196308c3aa899911e2019c32280ed017604b434b85031052131c36285970ab613c4475852d0982139c4ef8375096a107c20480c108a113c632284f08b2712a4674412f845a04ba21ec43d0cdd04be34b859311ca167c2e3852910aa03b409745c78d2e164c472859f0a0623b42dac4c10a8e123a2cfc8eb0a46166e60788548b271a5c29585250a3e215447588ed0adf2a1c3aa89991a150ad61bc82b506fd15b61c2856b03e22c542e180870aae05c40c7456b948a076c36481b906f113b63cb87a112ea1d5c27686c907220f2c6f8455d97da064a276c9911195099608487a304ca25ec36584ec8aa7181c5a9801c8a8b090c3638391032910ce56d875312ca1b9c2fb822d0b5e2fe454584330b9504be2fa805d0a0e0cfc0978c028a7f14943028c9c8a0327f419e44fb8a52149428d83e311ca02d4475406780ce23ca26cc5230d2e17e4302855c88f71c6421a446b8d3618943534419896a19b2208c28d051e0c4411f43ad844e0c941b0824b0e7106961d68373034a1aea200c62d05f90ff6193895a816f0e145a582a1016d07560ea83ec87c703346cb435d90b20b8c1ae43d38d12070a1d5c0a9001a21a2169c3ab06e20b4c35c43af88be11a431a436b864a2cb219ac5f719190cc612b8334855b17f4585429d809e1a12140c60d1b6906a60d481a0840b07fc133801c838f08b4140419f892e1f7431f41398e0a216209bcafd0f010456506899b132103a63168233140d0376399896281af0f9c4bb81a0814708d469e40938a8a14fc26c86be80ef15542a9846a805718dc1cf400d81520f6c0158dc7015200ac4a1802b015200342b6893c801b003401580a9025a02ec076847b126e1424049889d165e186c29284b100ee1d343aa841f0f46266467b81150385024e28480ed01760374572894103d2246a006c0a90056003446481e112b21dcc04983e31279024e01580a9026e00ac054800d11920cc449b829d01fe2c142bc85730a3607843a68975032a090c3a989650eaa26643038093109229ec5908d23014a297c25b80a30cde02fc24485ac812702a4015800d11920cc449b829d01fe2c142b9851b09fa07844ac87730e5e10aa015c36b005500f63c08438805704b4015864b005603b405d81c7027224d42608509057600f42e8819f01ae1e8c2468093040a0f2c075869f064e03a42da8c1d075e16c42a1854f049f0f843c6810382061df42128b34840b142426080bb1971024e607889a807b02ec07681c7126a1424260803d1bde035c04983d1079603ac30180e90b6a24642d7853d0aa214944208e3310f9024e28484c101761b24363855b0c6e24fc2d7809281af03b43a6861b113500f626080ed0176143401e83cb01d6180c51c80e8807b247c28480bb025a1b2436383570ab6194c07f80d70c3e299442c803c827300ac0e3800d082100ae2b680ed0176071c006802b1b6215bc49889211076130409c83cb01d61e4c193860301d216d43a683af122a16bc2a1854f0f460f84302893902062cdc5854139805615b40e38931098200342b78db101da02ec36486c70ab618dc32289390b5e03a407586ff112e)) (q (ReplayFast.packedGroup 6 0x303c43241538706054c0fb8b4b13f618d20a9c3f507f60c7c4fd409f808e23bc43e809f070222b4316854d014e226411681531c0e2bb437188cc82a7029c44c8153031b0db40c6415382a6063622d886482a7029c44c822d0b12039419f87550c0a266430d8696813f21f404f804711de0c54456884114ee0ee418582f1014e226411683f5035a099c0d7837b10ca0d5c14980e5118a2b6c3a987450c5a0ac204fc87d014e2264116804711de210404f89411b9e13c4462886506c2185a04fc0a7008e23bc2c483bb07ee21042b58d5906f2027c6f286c70d9202e430f85390e12160c00a8b67054e184416240dd8636181c34b8dc307e606340d88a2913f6029417482ed0e8219b422482d2814f029c02388ef0636162442088a701ba0fe40a988710dda24cc237894082a7011c477831b0b12029c45380dd07f20e4434b886502a6147c2994153819a219405388c5064a245c2a380ed125e2aca06ec6970a06231418d88410382063406e815310ca03340d98439066601e417585948367147c3b4893282a71a5c5198153087103760e088411696099c052887d10ca03340d981af01ca03740e78932831b027404d80bf1bae1d020b7ca290699029e453804711de0c6c0e683f9077a2f040c680a70b120b2c0b78589008e029c0c688ef063607345e083f907f60b2c1da88db10822d6c43280c305220ae445680ed03050b2e47783bf077a21045ad831b0cde199c560865906a211a42c28697039e14b20e6c0a7031a011c477831b0b12210416581cd114e0ccc1bf80a51a721964230861d1aa90dfe477831b06660b2c0e680c70cde187432c83c10d2e167429642cb90822d2c4538702831b011c477831b108206344a08c510b12011c47780a7031a250418d8bc11afe0f0469c884102d2081c2ee82b9075e1674705418d808e23bc18d86b1031a0b2c02383f911dd0b2e05386b1059606342c4837f1546081a1bfc04711de029c42082ef1016236c4568327019a0592165c04711de0c6c077c4b5013a1824077418d8c12011c477831b10822d6c1de84b501df19b46db85dc814f011c47785890176210405380ef07220f045ad83bd12820814037818d122e2c7c1a8815d0a420ec20c6c8a7014e21f402388ef01de0ed446d832710822d6c03780bb07820ef4102831b0b3e0a3c1a8815501b60cf43aa8999157103be02388ef114e0d4a053c8a7008e23bc18d8841014e27b4513828f01de2d6c1a881a307462eb2077c04706a623ba053c04711de21040378b5b06a5024e1c183b50931011e0068865008e21f40498925120620fc053854901e6144455c89eb0f421dc43dc875703aa30c44df84a5059a06ac0774093808e21f4054894107b60d7c2e3836908b6231444c8917114e103c0798b3100de0c744d786e8808f011c46d800d10ca024c2a38a0d0ffa1e6c22d8697122e140c291840f157e24ca0c4cd2b08c9024e02388db124a20fc2f788a70c0a226448b840f045a0da4288832b14de1d543a9899912ca2ad407a8b730126136a023c00d10ca151c023845b122e14440c48899114e21c4499840f0982136c3cd87fd0d5e188c316866f062222b20c4c00d10ca116c48b8925120620fc4fc4047801a219402380a788b6245a023c511081e12840548941008e151c42081851522156c3dc86c918c616641e58a450382231425780bd06be0c940538de0830b151c2c88a910f71029e0b8819101b6151c5e18338808f16240548941014e0e1445680470902155c5d583cb118a0d7c0b3c3250bf9011e0538385115a06240c681850b1202a44a080471666059c420839107960f3c462871f064a0fac44c4167801a2194054894110820b2c0b3835f06d2231444c8b6d063a2cfa165c32506fe2314653821082cf17f445640a78b1202a44a080470a7a210405385570902059c462835f108202a44a08167118a0c94165809b0ad50b2e0068865015225044928903108220fc0ed871f1132163c69988ad0cca245a0b3ca4b07961c7c61040a781522504023853d001a2194420853717560e441e583cd148a0f3c4628677014e0d7c0b3874d12b225d43b987fd032a32dc1f286ab0596152a0b3c3251082258c06d818f017a023c38f89a31131011e29e858901762494481883f0c462e143578bab0fee200c1c883cb12ea1ddc3ab88c506be32dc023408f915a0e14420808d010e023c0b38a451b591a1635289ca839b02740508206828307340a046718a6a1562325c69f0d32236c1dd89408c6b0c2c1f9462f87f60fd41df8b468c3714ac28f8c0110c905f612b817d1661186608b8cf11661184631886331bc215f43644603815225022fec5470b1d17ee10e88990bf6369c11988ad062224fa2fdc00d10c9178e29580751ad9152e41f89250d36240c34e89c90a9625643fe86d88a831aac2a086a88bb30c6c37686ef0ed60fe405282010b73054c2a9ca53066510e618d8a27051e09ac52982e906660fe2146c7a50a0602ec5ec848d0d2a14a421487830f9e245449884c10aa624e40e985f10842123c1218439043a015414645538a06130426d879b0ffa1e744b287a10eae1e5c294883d01761a54404875b1a4a17942f488c30c6e0bac12183251276154c6a78267063624f41fc86990722265435686c1069e16f42dc862b0ad2043419e80f50d7d0ab64c189610c02) (ReplayFast.packedGroup 6 0x11c11682588343014402680130012181c208413d8c0e014402689d280ef014c255819b107204f46a7800703b220bc0e2881900ee3394042407780ee156c0d041d980a601343028454838b011c0d6c3991a5e1f520d0c053027a353c0038047033620e43488ae51a8e20bc40c82090a0e10845ed413d833620e40238051009a004c29485250cea20bc0068829027a001c54488190636181c147413d80a6353a03bc19b107212ac23080470026002400881a10a0614a42928675105e0034084882900ee16a40e081fb0fae039c09e871312c2064a03bc0130022002429486750a06011c419804300ee1f5c011864e8343011c0cd88390d2212ac029804d1a9e1694003853d090a14fc260882f0842141c20784db0f2e25e413283991026339440c419b80a6013c27f4197864a03cc58040258a860092065c0db01e605540f987d6811f303c40c4065801a19d2023c9db104100c628087550cfe26642704007835a011c49c8db50062066c46d80650196001a032c69f032e019447786a918d221f41c3862d1159001e03288ef008e24e40d6820107f20e440cd88db0d3e0c9c0cb8db5011e1fdc40189750eca1d5c1b88293000e22b41c3887d01e62c7410e81a11406057c06a80fd006e0afc330893e8343065c03288ef011e066c46d87f712ea200c3ab869f064e0e443b28371000e22b41c3887d01e626f40d68047127236d405d88410186112c2228b5b1452245c46289411b321a145d88932800f0e4419381ad00ca23bc0238939040202ec4818841107e0a5414b8dc901b603d4071815902be001c07f80c30e622d6c46281a1069e0d8412a419b832e06b4023893900ca23bc6da820107060e0443e88ad0aa203cc06583f90c960ed435588c510060c943ab89728197198c49f4031832e06b4023893900ca23bc6da808f040216b42d5853d0ab6032c0188381038a0fe40cd8287018202840de832308b613b20e2c06511de02ec1c8864b07761aac51689408063032c0238939035a01944778201011e16b42d585350ab614f40cb80bb1082236c50687f7100625d44de87570062056407f81bd038a0fe41c88b1912820f0451488c500de06841b08898838b236c0d6806511de011c49c884113e62d1c53b88ad071a226454e8361118a0984140403191b606b403288ef008e24e410080db0062062c58e80fd12ba15641c6821d002a122424581c5061a08b444c41c587f231cc15f40cb808e24e40d6806511de080404785ad0b5614d40cb88411406057c0de80d5031603f42ac803b006e12240e2838d13e60fe406582bf05ca02920e2c047127206b403288ef0402023c2d58a03037a21040cd83f9019627ea0cdc06511de21040cd4197835a0194477808f008e24e4100884107f6065c0cdca77127d065e10083f507f636d404d81bf037616ac5018d9b050e112c03d408f835a011c294893880cb06b4023893900ca0da40cb889880cb06b40238939011e01940cbcce5127d019648b806511b61a7c1938925120620fc44c8e07133e08b43a6875312b21d9437387730ffa066c61381d90dc1023e0238939035a019446d869f064e2cb443e81f5057224fc537872112b214f456640658c0606b40238939127e339449f8047127206b403281f5108222641b4822d0a52116c703808f014e14f447e8a450e19029e31686e315da268a047c047127206b40fa8841115a023c1c280a70582063c0e283b7032e05c43c587db0aaa077c3f64065847a0f6c032838f035a011c49c8841015214a44a083cf148a24fc0238939035a07fc420878b096e0ec447e8b790d8615d45be8de0847b0f6c032838f10fa06b40238939108224fc11e88c5015214a46728941113208b4521870d1b3e1b1c5a6893303fe0c5c32187550ea623f46f0899912ca122c41a891701e6141c55a423d927e06b40238939015214a46a3835506ae250436482e3022e1c2442c4065835a02a44a0887d0aa201944568047127208f41e588c506be252449f8ce5113208b422d89ab1c8508f636386c9047a0b9c1bb423d802a1c241bc4065872a01940d68047127221040548941148a14a449f81ff095a16ac3618b8080cb06b40238939108202a44a0871d127e339431984ab0e1a0c5c0ff808b01960b14032823c876307fc5394395815225040238939035a14a4420893f0ad607fc25b88fd0ce2264a1bfc40f19890dee1768658835b0dec4328047127221040d68899001a23bc2868917076221f41ca855111b60dfc3d0875703c22a1c46283b5078e1f3411989d707f10ec60d6889910ca0034477884105de236c1cac1ad113221941bd80471272143448b80ed18461d544cc81931266146c63b437f8a2a03b455741ad835a011c72e893886f721941b68899019a24fa1a6c075023e06cc4fb826686672bb4547833c8617158c3d189bd09d228f407f839106ad098642081f31c96057c0ac8b5b00d6045c08d87db04c2029217fcbc312c50b4e2a38a0c859701bc598426184c20d5215cc22d0bf50a9e11c82fe81a70e5c1ca80d314190536133814d13ed0736051878c836714845a0418d87f60fd418989fa814f03dc07c86a2808f011c49f409f93662c72023c04711b60c9c0538899045a151c04f8c8f066d027e02388db0d3e029c44c8925120620fc0c68c1b122d011e02388ef1082054c04f41ad922e))) (q (q (ReplayFast.packedGroup 6 0x1b1c3628667071606fc0eb82df03b20f5203bc25f00ee0d6402a8be48ad315a41f983bd04cd179e03782548bcb09541fc456987ea0fec18f82548933105c056406180c201fc37c86f088ef071436444238a0e1304352832701761d343aa87a3132a266410484db142e15a44f042d9801a23b449e80bb0d2e140c28f89310982377c4618d89064a2922166c863150e0db40368896834f025407a83e0820b37d444d8929108612640828c0f00b1041644d84990b5e0d846fa89291086041456c84330e9a1d4c4ba86e712ca08bc056410591362d343a681050ea502b61258361064a02ec1a586cd034e2a3450782cd015a1bca082c89b12ea1b344bc839f05b2092c1b0832501760d2c0d384990b5e37d44948843120e1b9c4b28a8d141e2fcc2e58b73015a183c23b899519e6067a02cc24b0b5e0d8419280bb01da0a9456c8bf916ee0424082874d0ea6108c4bc86e70efe357c50780590dbd13c60c684f103d610720a7c01505460b040a74009801218ba1a6c00906990536004814c831b00240c645e1801238b20a9c00902a5037600480dc82df00240b742ad80120ab2102c009040915ae004856a816f002405b456d801215b22efc0090ced1016004840489e30024278429b80120a6a0edc00903b51766004871e859300241644169801205a207dc00901f5087e004821e8ba300243a042678012099a2d4c0091a3d0a16004828485df002417745a580122d1a2cec009190d1656004865c871300241c44593801234d22c2c00913cd155e0048c508a9b00245424465801211922a5c009169514fe0048c0c8823002420844bf801229ea20ec00913e50a7600488b884ab00245ad423d801227c20ecc0091685075e0048a44838b0024514419b8012269a065c00916d90296004878a8133002453b407d8012251a029c00913f50146004829c809f0024052404d916a21bc03e88c6808f182425a81d68087209427e40138aa203cc009833d0eaa256466540138cfa1a0c568400984aa0022008c00d0fcd002600980110012010c3f380510eda011c02687df0a463912026c013002200243f180130012004405487bf0f66014c0e2842d0035011e00980090022010c3f387b30026002400880510eda08f429187df008e01340098009009e00440658e010325014602880090a5610740ec40438026004400484bf0fbe02643d9804300a2014c026841d181e1db428f819b13c512fe00980110012010c3f4804719aa1eca0ecc04300a20264029804d0d2e066e2278605097d010e00980110012066c29487e70a4a1db428d87df0982140c023883300860d8c01188be8337095402680130012013c00887b30336280c3f3801b15ca303c3b6419b8012004c00887b303361db400d84b103b1066e00980110012006c009801100121f8c05487bf03361f7c02981c508590dee2e8837a81bb174406e40ef8ba203ba156c5d10bb1001e1568006825f04bc003435d8ba20d7229bce13000d073e2e881ce816302c400345338ba23082290c5d11c0d0dd61ba800689ff174434344c78ba2387a223c447000d12b634980068887110c0034285850a001a171c5d105c5128e5c48006893b128c00344998ba237b2245c5d11bdd12265a2800687130e2400344858bd6001a241c5d119f5119653a800688932ef400344459a46001a21cc4c7000d10b66a7800688572ff400344279916001a208ca7f000d0d161a2800687d72c8400343c796f6001a1dcca79000d0ede585800687632c6c0034395964e001a1c7ca13000d097612e800686e3109c003434f8c8e001a18bc5e1000d0b9e320800684bf097c00342c58ba2183215cc5df000d0a762e886ec852f180400342958bfe001a134c5d104d10a4e2e8865284d7174413542878bda001a140c5e7000d09862f4800683bf179400341a18c8a001a09ec5d10859023e2e8842a80ef253400340658bf2001a028c013001200440328051105e21140d088190bee01dc09e80650026013c0268a030cea0144607882e80a301940288483090e014c0268525089d01960288483090e011c029804d0026002400887e900ca023c417844f08a2147c305883919aa2062047c065108a068404740658026002400887e91026095440c80650a4620e4130882f0982077c4224265900a136a0efc5110bee01443118633103a151c20782291956136a032c8130012004412a881904c220bc032804d009e077a130c0510906121c029804d0a56113a032c013001200443f180a90f7e17dc032884484ab0684422405180a2211211ec04d0012013c00881df82ba0a740f980fc80a3011c0098009002201440d088190bee20bc25481d90a3e14ac29288390cea33543f4413d8fc602a4424405180a6014409e88410bf217a209ec1df109202a441485d104aa20bc09e80db01da08f4409413d827a2064219804684ab11843028592847b21240548829027a2064023801100260024345804d009e280c14e87e90a06148c24e883883bf014c0d088191a9e001c03281df105e08f4023804d002600240278011019610ca11ec01300ca077c41781a11032303c33a41df8342206402380531a9e001c12580130c0a116c25486750cde0d9c17883150e2a2072032c013001200443f181df105e12a40ec852b00c9077e02981a11a9e001c40c85af081e004c00880090fc6) (ReplayFast.packedGroup 6 0x3cc2a88041112e17ac22d8697122a10cc032408d81e601e4020889708b6136448a8271126101e60208897004e0aac1b0836d06d2230c43188ed00f224ec22d856909b208b448a8c7d070224c407988d9013e064a03cc041112e0d84461836911da0db44318027083a046c1df8356808303740b6887b00f2009c15580d90082230c1af88ed14aa31f41fd404181b205b443d8027017605f40c08237003a07643c787e91c2208e4034808d00820e546d3828904b6177c02787fb08fe12e20ecc16d10f6009c05d8237003a05f40c083d103b201bc19887e907460d443e9423782da21ec01380bb02fa060406c82ab18fa07cc04983f104c609543f482571481060608b80f719e218640278ccf077a00720bec0d902da21ec01380bb055602840f2811b074605f43f48e110c32007463e8a3082fb046c11b89f502fa0efc00e40d9804e02ec03c830f061a23b406c801c82db009c05d80dd030200740b68463017603740c0801d02f605b42428027046e08e43f481510b5e236434f83270aa203cc22b893b09821364498418182da0374013830d0302099c0a589f7046e08e408b87e8830305ec0b6848501ba009c490883b053a23640c0821d046e08e43f4811709f627dc1ac893d1a3a0a0c0d1815d01b614ac2918551163a245421189308303009c0b680dd1276181c1a985e70611052e133825b029627da0b6c0dd02da0a5c2a880f314661a5c43889150bd6103c4b0828c82db230c03c835f11da03740b68a331276181c156869682db24f406e8a33122a1a6449d860710e218e449840dd80f2033449d40d996620d7c46140b79bca05ba03cc07910f602dc46c869f064e2cb205bc0b701b223b40138381061a373a05bc07910f60364476802707020c3446183f3077624f4043c69906d501e601380d911da0c341c3807911b20fec01382c1070e152c05b816d03020a9c3f44079804e036447683870b2a03644768027070e1614461832d061a0e4405d8079043a29bc3a68975068e090c1fd854b05da24ec06e848880f3119406c88ed004e0e1c1db830d057a023404383fb0a960ba414582890c1601e2232c0d911da009c1c3830d05ca152c1fd43b7804e03644768387061a2372067c3270d3e02ec50681150ea21fdc4ba8765137a033a131c00b01f202345d940d981b224ea0b0c3850a56178c725804f03ae32ea0a8c117146d036605d83db001a218c00e860708b61a5c43889150a060e24498840f098216bc2f880d9043a172c12c87c101a2230a06cc00d10c602ec1ed801d0c0e1a5c06c802706120e540a888c30ada0c940b040d9801a218c01380d9015224f405d846512760c24188860700ea0a2c34b8871122a090c6ec8931076e098c64d81d288cb0034054893d10c60364013846392760e56165830884c72364461826308c50b663048da481b323640068863064e24ec06c816190f6181c34b88710a0624c426083d681b3003443188d90d3e009c10e8a6f0e9a1d944ba832701760f6c00e8239046e1fa407b86191186098c1a4837301fe058406c425184d20d520f4c32d03d1061e04c8464812f036c6e44027812e009c46180bb115624ec26c823308b624c421489150c5a141c2608187127a10b41288a06830f08cc31684d91262116c48a8507002621ec260840f0176248441d86b10d32061c0a988d9064e0b3424e88970bee34146c087c10f961f242a1854f0b361d5c4cc81a71b910b362d78b11140d025e01388ab1276230c4318553072a02c411980bb124223fc41d862d0b7210bc28f893101da003400982cd098223b443d874d0eaa054c4ba87a31332236416c802513be11d42cd8417012d16e6316823310c624543838897019a127464f8a068aa7140c1cac6970163181c3028570804f22ac013893b072a225c4c3875312ca02c42a9843500c902c61ca8897130e1d4c373836101620e4405d88ed003a195c2fc4553872a225c4c3874d06c202c419280bb0d2e140c6ec8523126213041eb887b02a6236434f83a9132a24f41f5c5af08590f5e079855116010e5605883910c0e28cc34b839506be23b418d86ef0ed60fe42dc804e872b02c43038871126228cc48a80b50162181c43889310d2e13042818a33122a0c94490883b0c5a08cc4ad840f0eaa1d4c4cc896509b61a842e6854f034d02c6192886306c6256c3a98965072218b411980b1112e10d42fc8165127902c61b1800d0c0e23b418d869707f2140c0e0876901da004c49885d510f6147c02a85530a95009e4558027016224ea098c4d10d5902c61af88ed06c6218c22d8361112e181c11988711262130434b8503122a10a418d8325068218b4009887b03e60bbc1fc88d90d3e04c405883eb1c2210b41ec81bb036e0e8c06c87e8868719241a1864d0c9236e470a402791560c942fd895b0ea6259431682330bfe009c503893b122a181c34b8a330a3e218c1eb8930804f08cc316832501760d240ca895b0ea625943aa8999048603fc14b860110c60f5c4988395004e24521a2c325068a218a2ffc8ab0bf60c944ad875312ca225c21a862d0bfe0a5454b840f122917fe0ca82430bfe218c300c6971bb209822ffc897064a0d161eb8931068a1c1a2fdc32511561d6c4a9895a8bf3068436345ed827a2baa2f5c5030a462dbc49845e98aa23602173c2e70ccd0f56133815c8717)) (q (ReplayFast.packedGroup 6 0x68c1f78935060e052c144856d8a4605722b4c52b0e450fbe144831b0c0e0a42127c075060a05720d1ca33060e093c121814b00120a142b4825507de01bc0d1829101b6181c26e456986ae0c1e127825b060d093e0a58009049e16941f78d74860f046c1a8876b009d052e183814a88230fe46b785a4851301bc065c25501950a16142806f08210a1614b8284849f0a240a5806f0bc907b60ff81ed009d04ce4c18133049d0bce17984b285f30ab402742f385f20bcc23143df870a03dc65481d7079a0f3c0f883de8a83023425184e9848603fc15344c9899204342744307860e099a0e3c20107f1016e02d82fb038d098e14a8a1e84bb23cc2d7867f0cf21a0414b81790a8e2c0c281852b1bb2246c130840f04ba136c4a182670f421e6c6e187570ffa1ab431685bd11620cf41c38b6882eb0dac1a583470536098c052817485cf18b42a0422f84be208a0bac2e714bd03c6078841702ea08ba2aac6e31699154e289854701da2b4c33e892315c115161b68d5a8a8308cc21842a781762bd2118c62d0d5d08161538a94836706cc08f820513dd048608b80f719e204840274133826608c2296c223049d14a6138852783b213e226bc4d71b41149630582370d2d0e5e1cb8cb48a3b0c445524203814a19aa0f7c1ef0406013a176c2bd05da179228dc3870bc1146660b8268877f30145e043a78d3e26721d2c381031a0fcc101805283c708dc0ec8428839b047c100815d00e2095455440ab81760c9c19c874d12ea0e9c2c68acb077e26941d280ab03c5001e00381cc82fb001c0be41a7800e069a056c0070159016600380588a1b001c2a040d3800e034a0c4c0070311008e0038022849f001c12744f1800e2fc2110c0070441135e00385c48977001c4af44b9800e1b821f0c00707c111ce0038472896f001c3ae44b3800e3402106c0070419091600382448963001c67c44ab800e34c224dc0070c25020600380808933001c60d41e3800e078a24bc0071871125600389c88927001c6234491800e1b3a246c0070ef11226003874e88ff001c3804465800e1e32231c0070db5113e00387ee8767001c1d94215842a09a2224c20304a90286050890c88770ab42274427801a228a211c2ad04060072068c68d01a10fc60038d3280b317cc02c402386c6008a053c227014d069635281a4832f0d7c0cb40d786be035a1e8c35f129104e61e58138877f0d8c3b443bd86d2267a0f0c36303c1081604e8204840f162410343b78b1214b21d1c58909750e562c48582803b16ac00e436b8b4e00721a5c5ad003907fe0ff801c8407080c00e41ed83da00720f7c1ef00390d1e2b9801c8403080400e43458a3a00721a1c51900390c16293801c85db168c00e42bd896e0072156c4b300390a9e258801c853715e400e428d8af60072145c575003909c62bb801c84c712ac00e42398aaa00720fac1f5003907ee294801c83b3146c00e419b83f60072058c19b1bca152a046c37104c1010e14a851f0085001e0ec885d000e22440468697181e02c448782378a4a0072046c007112202340ec885d052a303c48741d9811a24a40328181125a36d434b801d08de148c48e418180ca10b46ec869681bb01940d085450501001e04682970176001c42e86970a0603b4058801d0a4a146c487891d091a335c0c940b181da1a5c0468495092e02ec2a38181121e2acc4948797071226f4093892c800f023414b80bb14661a5c438890f0a0614a4207848d003a1e942a38006811b24a4058808d112202ec30381d90d2d023606e890f0bea02ec2d7808d045a103c50541d9892a124c24885030a4614a448e801d0a8e13043d341799b6a007206ec0b10a5605e434b40b181ba007442e8493092202ec058889103b2243c28b85f500ba10ec3c089790119076642e80dd003a06040bcc605125102c600e81790162243c0c0c495092602ec289854701da336435e891c82f3181c49440b1803a145c05d80b081bb217405d80dd11221434487851501610376607890f15ca24a2058c497092612442d785f1081e33d2046c5af0be2124c24b85d680f308b42f98430808305e46ed4027870213c200ec93b0162023443d8041004e02ec06e801d00f223641c28181025e0f2c2994181811a21ec058802700f223641608e110176037400e88ed025a010444b89211076230c0be80650ad905f65a687530dce1d344ba822d0b5e03642f9849904b103662d7822d0bea103c12c407981b201e4020889708b624542fa85af045a2fac4cf40dd90f6009c155831518fa237206cc87b004e0aac03280d9062a31f422d829a81b3009c05d80d9003a03740b6c06507121a5a06ec6650872013a06cc065013a0c141a7866d1b72116c25d40b1811a21ec03c8041004e0aac431800d11da31f4058806501b217840e0854b0ae2230c1a78769089224c206cc0b1004e0aac0468863001a23b463e831500f2010444b853f07ee230c076839109ae0d12058c02705560234431800d11da31f443d85e101da02c446180d902a6236206cc3250082225c12580bb004e0c5403c89910e9a25d4366849b06960e4449e8109192e24c41a1854a813f091c3bd8c42811b023443180b1013d010e1b88427002a010a04fc08d10c603cc03c8041112e15c4116833f0d2e1d5428f89990c9e24c2046c079011a230c4a487551332) (q (ReplayFast.packedGroup 6 0xfe45b5854a87ab19b46dc83a387462b0404e80c304d7289c13540cf87b6151c43380cd1a8e140c22e80cf10960e1c1c1808901d60c9c2c740cf90aa0f54067884a87ab151c34c80f308de1aac43087fd0f362acc42d851f10a6219a067c5850a8e2144433832510ae204406681530b1e03ac04480cf070e0b5c434434d801a2132182c1fb02ba13b400e844b0d2d096e1828201009e380c0ae843b054e03545d241b384b60d343644071823e0d5c62781b300e209521c4c32d0752298209bc1370e7d0d6e34684210f4625e465f820886b306f4627424f849e0e520c3c0651bca10e40c38388862b0c540444289834210b414486c486a30e04044434d851a169218ec60710e107ae04d81eb037a13b2187c2f70e290c2e2e180888613192433682df0d8d0c1e211847684531a6428885470452100217cc3f507f62e3c0dd82df009d0b5e2a6859c80bf1e143e8805e83bf131426184ba80bf077c02f86f50e61067e2d784f30a76175c16b8bbb0c7e067c3ec856109190b2e403888e859308cc2e742a7860a08040af429383de0dac1a5828d05f10a461ce8348851309c4214427f804200a413f428582120a9a129c19b07f5077e2eb85db05ae094a044c1df011204b4457828518ba220a141c51305050a16044836d04da22bc0ef8d77181e229430286970a3e15bc45442838046342a12fc023117d077e45781df1152076434b88a903b2351c4418605114a303c04441df915e077c044881b04be220c18d86070d2e149428188a509820a0c142849d113e137c0118aa6850b077c34b850301121a342108b351a3203fc44f835705da0f040ff428383be022409680cd0f5a1e943ab89610c9e21b41778c231141097e45780890506181412f428381121a5c11b825f981e22920efc4270111074e1e086c8824f0a5434b4089909e0224457812703a6227c0fd85470a4622a426085030a56137c26d8797114a376405d8d77091e10b418588b083a7213c093852b0a4622a40fd85471bb2140c45780891106074c26088a509be34dc1cc41d3915213042a38065085a137c45884db0d32158c2158796824f22bc4278089110635dc09380650d2d06763a6897501b9049e4278127113e1a5c1b08605114a10cc1808bb70551049e26c88a90d2e116c0328bc7114902260e98179024e06744588547115e116c45284df10e2144445484c10ac6022426d4127824e28cc4524127852e05e42a388af030222c405488a300121a5c4388b071bb222a40ef85630c6e102c093419d833a0604457419d833a22a443881d38c0e22ba0cec0bb146622942f885af09be1ac440d84210a0e130445786070d2e07ec2a384db0f2e1e743cd87a312f21e144b287bb09d6074c2eb8a63033a0b5c30a819e84b707bc1fc424f88d20a4a11fc2330a0108f631282178c56001a0ffc66d0cde18741bd41fd87f20fcc0cd838c834714243168c8082d31d543a9899912ca35ea0aac47901e628720a6ccaf0429052e5e382b7043a35e2090c4750a6201be2468ac4807f011c01f82c8807300e42918039157a00e408f806f02fe2a6c12f808f13de031c06d8121047a052c6d38b0d043a1024374406f824200e408f815d00ea01bc54d825b04be0534027414b824200e408f83451536096c12f814b13de013c127814d837e023c5d0414b80de07fc0ae4121955200e60a5803904ae0b2c27a85d1126900e60a682ab024225bc01c412182962cc404d812102aa10140b441558242052c0058117142a055420d816982d224d20aac00b029a0aac11f414d8242052c00488a902aa05440a68b31123e0c3c35b8461090e022c10b415582421014454814b05960c2449a412192de04820a6c14d029504860a5815512262cc448f809b00de068c2d785f100720cc418783e905221f7c10e815111ae0c9c207850101e6048443c40398346052c598806f013622a401c8935097e279201cc06f0136244c49a84bf052200e4316872c834710a41dc415582962cc42f6825f15822c320a6ca2f0c31052e00488eb015224da09ac3a30cd5032e361810680730c740ff82bd007101a603481348127095415e834a807300e43fd403b90f211bc44040098512002408f852313ee0f52004c0cb0012244c01d80930eda05345024093850a16bc26080cb0012045c27d89f7144a024c48d826711a203dc0ae859b10ee07ec3cb84788077032c004814b0076024c0a6c91902361744303835106a5032e0a5828500ea0d34305852b027a114a049c9f704ce0552004c009023e27dc14182670ad900260d1811b0012053414285a51782131c28180ff029608740498421166a2efc26940938012068c08d85a503f6052c10e8285081e16bc2f885cb0f921f144cc87fd157221e404982d301d50026144800903fa032a004c0091a8e052c0af80db0346046c2d2821d050a2f041838bc7126d0c1e1838563126900260af81a3023616942088351051e181c0a5803b01b6068c08b8285001203f40c5836b0ab60c1e0888934834727dc133828302ba140c14181a303f50a0e0a5828300de09541ad41a3829627dc1338a2501d6281410e828502aa036c01d81a30636181c11f828f0a36090c15b88790a922f720d1cc4f06b2090c06d8a05050a068c15b893683470a140a5803b034621fc2a484c701b624d4210856319b1068e07b801a8297) (ReplayFast.packedGroup 6 0x16bc49a835b0a0e108401e40b580da01140e5887f11e2003443380db01ee03e400d80b5118e00e45028183166205240a281470a7a151c1a58525019224640a5849c816b01b44788045001a219c0e5887f01ee03e400d80db06be0c9419c89590ffa067c0fd85250d2e246473280b50391067e2fe82d30c7602220c1c0db04ae281427a8211028e03ac1988dbd011105ee288854700da23c44838843081e136c3d0879b0eae1ff4235835f0caa3214357832b042d02462d7840f0a22151c1af81130e5a321411e8258810b108428284c10a8e103c2f884db0f2e1e743cd87a312f21e144b287fd0412298c21b898f08d611c40cf406d87b601b44338091006221fa036c18300da03b4042864f156e24d448c860b0d790216036818302f603b409683db120e210c3d0879b0eae1ff40f08791118e250c24280850b5e333454389d70351060e0c180eb00da149448c851501da103c2a884e30f421e743cd875712ca1ff40f081ab118e0224074822e830701b429289190a2a03b44838843081e057634f855109c61e843cd87570ffa057458e406d81da0f6c421887f00da1494177891901d60c9c0db88c71b760744055893503b2060a0e8c3db0112275c1c38252836f0bbc0758919093a146c04485af081e17c4016406d81da04b40db80eb03a201b448c854705a61ff43cd8ab283a306dc07580ed0a8e04520dbc51301da151c12088c71b760bfa048c091070603ac34f83870112219c00488c7064a28cc48c81830a0607ec2a381a58c5a08cc17e41838d3e02ec34b862d0bde0a5c119840f0b5e0b3401684cd09a23602048c867030607cc0fd8cdd0b2a2b746cd809083070b5c4a188670012231c0bd83db03060bbc07541838a8e1a6419288670176241c42183a905a611bc3fb88030ffa25d43b289bd0eae1e6c1b98389034a07744ec8d29041e06dc0c1833d1566275c10e8da7123106de071863c812307cc1ed82ef19ba237451980eb061a16944eb81b7037e024406d818302b307ec00e836b090212f208cc1f301ee148c08c8158806323c40e888c700621e6c3fe81d2806300c423c8ab90ad2246434b860b020a098a0e9c32501e6241c42187a10eae0cf41198089004e03ac34f815d82ba16f44ee41d191e2002444d822d006203cc0e887a10eae2c740758997004e24d40448505002718b4009403181e605ec0fd86970bde00c4004889b03aa1e843ce8df50aa21d5c4b281d3067a24643408bd28063231c0fd86970bde080407980310b5e04145198919081e077c49a81930222141c210879d0ab61e14220801c83bf07ec34b8e65118e0c942f782010b2e14a427e811d0a02169410e823307f60fe4044838107b236141748467003500c619285ef01e60a5c14a889b1bea246456d840f0aa200c20eac89b01e605ec2a881d103f61a5c0e98919058a064c256893483a707ec34b8201039a0a5449a85af0982074c4a18699087a115c0448327053a03aa0e9c1fb0d2e0a540e6813d04020f040e98bc106aa0a3416e825a83a302ec55c8479123201c449a41cb91e2003443380f302f609b40e587a10f3a1d5c1e888c70072121451985af12ca02ec48c84dd081e134c2f885070842104c105805e8397003443380f3146624640e58ab7052e05e20e5c919011e2adc0c981c98a5224d20d5c30d07020e943c8894307760fca0d4c2330112057407583811b9d05763cd87fd0f2e089411a80bb0d3e0c9c4ee89950c4a18ac0ef41438542022209fc1ab035103560ae80d502bd02b6125839f045a1f543ab87630e762b6c13f80ac8203099c1fc40d38e56139a062c211198211b4175821904d1023612a83f28107247c0d9407f8cfe132c26284c3000e1402030c5af131e01261ad87c0805b0c9c11f4003800603b4030827504e62b643a989650eaa266454f8003025a09dc12480490a2630540a1813f058603140e48bb503a20404249847f048a16c437c84170b9a00b4313808280c3000c139827501da2b643aa8a9f000609dc13a85f700c2140c11b81d9137604fa030c5ef0d2d01164a180a900cd000e2f786970006090c12585ef0c0221a428186990bde18042fb82610502216c20f837103c618dc430856309822f52010c6990c5a1ab200fcc8f14dd00161458306800717dc125827704ea17bc121834100060ec4130808d083e24d46e6800504c6219a002c10901da142411540038a6e2462000c2f70eee0fb40e58d2b07ca1cec3ab8a9d044e00044c3827b00920eca000c3691a56089c17b8005004200043a28a6f0f12266c001400585ee0da46b28d2b07ca075411382d505a20e8400287ff0ea60cdc2a38a4e800b011411386e70e8a09f415782b100c217d400f847d0c5201fc37d86f70dfa034c4158c890009034e42b89070302242a002c4910d3a1432000c04505ee0da41f681cb1a560f940ea8227004211fc23187450e7a0004002882b066e25643fe80a9000500861b48d2b05ee0fb40e58045044e0f943a98adf14de02a41d9400387ca0fb40e5804508fe1cf400084b703aa359c00183b3000a143434e84d70955001623f873d000a1164258829e800702ec537869f064e16dc0694001808a000c0008021003e0cfc3a989590e8a1ff414f8d6701a5018615782b1003e11f4030440b885e15a4202c00d10c10e3e28f8371052a0e3c274826087df))))) (q (q (q (ReplayFast.packedGroup 6 0x221202cc6b1008d005600a8de5000a181402881a107b61ac42c984b50cde188c5f987c112f2005c02340058c0a08dc1498005040900962f9804b102202b200ac26d00a2068431b8049004a244c00a88bb04960e7c3ea80550ec6216c1b3828480ab014402480cb01dd00561e080ef0029009602881a10092009405c88ba80a3012450086c707220f140e2809900b222ec02a82bd0cda181c032804900a1015636381c5078a026402c8a0100920154447860707aa049202ac04914021b1c0e283c50132016445d826d00aa009403b40598c0a106202ac6c71402012445d805510b620b402c40558722012422d8181024622ec028c565111d012621780510852012411685f7085a01540b4816f11820f040c380ee82df134c3e487870f821e8c2078421178e141c260820903f610dc2c5848e82d305a402a8051009209b400a885080ab10bc0288429009210b40d680551256218202ac051009210bc214842d035a10cc06d830101fe0d8411682a901e60154159887882d30144607804880a310bc092808f00a20f6c6f2816f063e009435880470a51014618d8d470c0e04946f2816f0a06148c0ec8e3d0be2026c066840f00a203b403e80c3017e17641fc8623077605a4167898c80fb09ac1474051819a351c281831b10a2014407582ef10962ae44d9894880a3151c207809b0be2181c217869f1b022cec185862307461762024c42f00920c6c6a38607024a37942c985f1081e01f40d4805101dd06a604d85f1085e0edc43082bd00c2188c2ec407d9bca0c6c2c9809b1a8e140c09680ed019a0edc0d982bd07761764075862302d2308a024c049110a00540248885078201f40c3cc0506a501262178429085a14842d78895030e213403e8315046601242694187902e04a628784c104bd01f644a842f085210b407783c30a0e10bc290813700c21544316807d10d50096012845b030203bc047852107220eec1e180eb0a52159434f8547102e222c447840f0a22360403e886b016303cc0ae404b81da2fe40258058804b0d0409285af124e148405885a1004a20b44478059845a0162012c0ed064a303c28a840f102e222c19589630a021d540b489990c4a18ac0128006816321345cb80b110b5049603281870d2d02c61b0843309a603cc3e5884b0eae02c453780ea82470604303805081df37940804077885a0dd4214404780ce011c03b80ef0782048c50080150c920d4c13383be824738f403280b9989e38f40928099178235fc50086490cb6048c2a580b9078226a4364870906aa0b8c10a885916e900560aa83c1085228042168649002a313c09483590d91005600a825082ab0f0422d885306ae1b2468d818706b20d546f2851881df2274116805d08b6214c434851f06da03b42a383d3126d0176116891b0bee017403286970a06151c607886909b20d4c49b83b511be1a7c1938d8102aa081a02ec91b045a017443484d9126e39c42da405d845a0db428b805d0676220411381530c5a205446f407780ce011c004831b1a8e0334281854703a221a4423890b01da27ac38980770b5e06bc077891b15661e843ce875712ca2a1c07481a9040f089c44041af801209541ab83ef07f206bc10341d19a8e0c6c00483c1030e2f046f28d1b0aae120c69c8207007e0eda023c0671192091418d8d470c0e061c6f285030906164c2a3803f117617c409b88c10a46214406681d0807f026c2ee8047007e37520e8c0ed0a8e2acc3d0879d0eae2594543899101d2167c07580bf03a109164648067110a08b42a3825b10a2116c0c088bb0be6134c288848f0f9219ec4cc8d811572091212dc885045a04b41b68c0f150e22ec3aa87530c0a266468588c10a3e010c55d84b5016d09164b8804c8483010c49a41ff83fe0fe200cc03d1135004600c8010844330743cb8c4a810b1a34042402b916a003442840178c0a12d41ba802b0cd9004600b800f002104de26085af081e0d6c4c540578bee103c125839908420f2415b87cf026e2f6c3158a3512c21f0c02b8220847f07540df8304847b08dc4294089881e1572034c069011107f615581fc8407080c044423b87be0222117c3a5011108ae28e808882eb05d404442278a360222050c2ab0141009e0138088829f053c0444219856a022210bc53f011106360c68088841f0aac1d74139855604e207dc0fb0111082e160808883bf0fa404441dd880e02220eac41d0111074e14e808883a32dfc04440a5814a02220e5c2ab152d01f603e808883930c0c04441b7854602220d5c30d0111067e155832083070aac191417b857e0222045c08b01110586155823a82b70aac1c6414b8c6202220a4c63301110516188808881af0c4c04440b5870e0222041c385011101b634c8547007a226c114862d12321a9c23d8294808b0f04041403d80da23c4022800d10ce072c43f80b5007a151c0a2852b00ea392c0af815b1662070407f88c701ae0d7c19283930b1e03ac0b08088828b00f42a3806d11e202d402281cb10fe0034433890710862464288840f15221dc43dc84a5028a24d401c8523118e0d7c65b811302920b1c25c84631006028c3ab86548293177c2d44145923200f405d890709ca13040428429052e05ec1dc88c6807b02d40368045039621fc478800d10ce07ec0fa85250d2e057c48c85ef1cca0a5c02a840f0a52) (ReplayFast.packedGroup 6 0x1a7c110801109b2207c24c4011906e1262007c5f50049001e22d800511761364489846f12350016008812d001e0014033801501d600d40228007105a244c4478d9107c608b445d865502fa0672003c0070a22004401a800500ce151c2078a910f9e011400a80eb0176003c0c0808f0b5e148439684f30c4618b4024852307c6365427e84f9023a156c0c284a1040618dc1ff809107e22212024c89511f60da41f84045800a019c0038011006a003c3038039030221c448988c1106e23ec2f88090806b00540758011001e001c002806709ca10a421680350c0e130428284e50a8e01142f88136808b151c083804511760c941af81970bfa21dc0a280690476082c3b6404582a228dc1088b310236095c1ca876d0a7204e40ef4035801e1394214842d000e141400a80eb002204b400280670a42151c09b882d111e05f46c8807911760b9c5748623042221dc0a680fa802b001c00a84c1001e139421483eb00570c9c05d869f0a8e170200ac00500ce004400382d310061d5c00a83bd0056225401c88c08057004426c831d11090056003800500ce0b4c3fb89750a8e1a7c19380bb06be045400a84cd01ba16bc2e0401586be0d0419380bb0d3e151c16982210fee00544ba8c48802b151c16987fd0f36285c40187570eee1fdc3b2869f064e0d7c1c9865505fe0f941f380f50419004600280670022003442688571022003c00380150b8e0fc2008c00f006a023c0028067000e0054066800d1022215c28885470226015c0288c6300921b241c883cf03ae0f2c25f802b05fe036c07980f51096004402281f880230c9405d84af018e02f400881711c36063c07f808306921d6c4a989830a5901260028067001a03340078015000e14442a3811310ae204401a80eb0d3e0c9c16981150fee200c40080f50eca1ddc3ab87bd072e29bc0248145008a07e42508599041a028c2594049872e0122028c00500ce003402b80070a8e003c00a85110ab6160402884bf01d60b4c40087bd0b22128402a81f880af215c01a800500ce001c0078015010a1012028c0510c86015400280670afa160400881db095e176202ac00500ce00d4003800f008a0052028c00500ce001c00780150c0e00d41c580458c461cb201ac00f02d9005e2d7822d13fa0ef2007c03508b6003c25484b5000a019c07581d7002d00d60028067001e214c28f840b087e0c9c05d869f000e110c2d785470982170200bcb990d8e1b2400886490afe013a007c45b001e0014033803501d6005c30280070d3e0114066800d14ae204442b804f0a8e34fc0cc8115100603d407187770eae012611182f2808b00140338007001e00d407585c7069a01143b8898305a501161cb836f1022215c0224035801e005c302800500ce075c0ed85f90d8e1b2431b81bd037200d4024866f0c4601441ae802b12fa0d32028c007000a03342fe832506ae00aa024c01703ae076c3648035000a06f43028309001e001c0cf80cd146e059c0154035802e075c2fc81db0d92160409e86050612003c0028a330a56067c22a80350899003e00b8605000a019c024814b029201440eb81db0bf21b242bf85810022003c09e852b1baa1132028c0eb064e012431180bb002e181400280670d2e147c34f83090816255c02787f7087216bc4184049802e18140028067088e19bc115845b0d2e171c1a680490a3e16bc11680eb0816130424f4049814a075c2b582190d92020c0b98708808b151c16981151006038c3bb8757031229ba01fc99f01d5005e4298005002e019c28f840b0a06026c3028007008a02941e3866f0906188c2288409007d01160028067000e214c29580170a3e102c28186050b8e08cc31682e7007e13042fe84090b76127c192845101d600ac09e812e807f151c260879e802f214c30280c1078e19bc311851f0a560304039800500ce00fc5f983dd0f8203ac4bc80c5002e00aa01fc09b013a380c039834c800f08f40034015801a216a003c00500ce001c34b82890bde181c0478529001a005401f888f102e222c44a850702de16bc2078061026e08d4112835b0c4a150c3cb8095089d00fe002800705121a5c303808f0a52019c006801506d200fc4168913020e16bc11684c105160a3424f817d01d622ec660821103b6190c324865f0cb6090c171821502760c3c045817a807f00140338369000e0a2434b808f0a5200342f780bb007e20dc2d7822d02fa134c46087c10f9625e43ab8a6f01d6330461e8210807f0014033800705121a5c303808f0a52003400a85ef004b08b40b7401590ae204442d8861109a141c00a4007800a019c00681e3085a00140fd85af0b8e076428188571022216c43085f1081e0cac030813706b618ac31285430e9a1f040038d52802b130405d822d00ae134c01580d10f81001602483db00a218dc0d08005063e026418d81c5016e1b24146801508b6016401f8361004900fe44a8c91109900560248051000a0c7c0e280990d9206f41ab88bb0636223c18a82f1034214841d640059bca01243588015000a0154447885b1a8e033401f81b3008a07641c883bb1176244c06f80ea807f0124002805510b6005444780ed1bca164c066860700a206840e8854700fa030c05f866f07f2188c1dd83a701d5001600a80510342379422d8005124e164c09e803f102e055442688950506)) (q (ReplayFast.packedGroup 6 0x1304017884b0636066c01685030c0e008c002842103fe1284207862d063100be00480670066001c00880cf1a8e0c6c06686070d32154428180f307ae2b441928623005e2142019c0110066008c0768547159e2aca019c023006618b420780ed046600e445f86830cfe38c44b94039846618b43d0879d0eae259432889728067008c207800900ce00cc34b81d90a2a00440038315002a00b405d822f01da03ac01c81930f2e1e843d181770eae2f6458e8c2302ba03343f94039906e23ec0ae8878806f03b41b180aa8067019430385ef004614540048067081e303c076888b102e00cc18a802d045e21ac0ae80ea806703b42d7840f046618b428086831c5100460118007000a21a4019800900ce00dc002800710d2211c011842f0d2e076449b8c0f025203b444e88c90636004424e4037800a002400388690046151c02380ed18f60782019c6071c4d008e0048007000a008c493823d0066211c43489370506011a019c00900ce008c429823d0a06249c0038005006600dc075803908ba03341b68b088073054c01d403781da151c0038c79022a03345844033847a249c003846f10c1008e011800710b6356c003885b019a19a2011c00512361a6447a882d000e216c0048067004607646a38697111e17bc032808f0b5e13f427c866901fe0a6c076822d013200cc43b8551014e0cfc371822f002a1d543a986250c5603ac2808457153e1c944cc807f082e1314261814102c612ec24982470532084a019c00900ce008c0ec8d470d2e0194003885b0cd2054c01680eb0c5a0c9c16540239226130401985af004600b4004806702a603ac002867312361a64003885b01da0c9c6648dc88067008c016800900ce054c0758913000a19cc47a882d1236001c42d80650d2e140c26080ed064e25cc6de874d0eaa153c2a187a30b3626642d885b313be1224232841702061b72016c00900ce0c5405a82528047244c002867312361a64416800710b60024033887701da130428485510c9e00b40d18ad10046019418a862311761a5c017c2ed0cdd00b63278797098216bc4ca81a3002b00240338315045e02ca008c5f10b5e0adc6a280888013001c00283aa800f00243038005000e02a4033845b1a8e0c6c438850303f6151c34c846f0d56244c3fe879b157200ec46e81a50169001e00383250176002430380050022019c581825d02f2116c43885030a8e246c49b840f0982136c3cb87a1132a1d5c34f80eb02a6009c01d80f312e5004600280090c0e0f6c008400988b60022009c62b082a153c4a585cc8017043c1484009800e0024005801301d600bc00a831507f607cc016402f802603ac0058009000e005405a802d85a6200c3fe87570f362d344478ab910d500ae2b3874c802b08cc196862d0d3e00540b283610a8e223c2888400802b001448d889d081e14442fb85471675004e0058009000e00140a98027002a246c44e822d0026220200ac233002a223c43580138a22004a00ac32506c20592005c009000e001403380a9113a001403380a91236019c00280a906ca242c42383f08013001c00281fb0012019c05488471216246c44e85f706ca08b40058065169a1d343aa875312b2103c4ba89990dce25943fe82590b9e016c33f85b10b66188c316862b001e090c222828104c20d3c21481ed02ea14f427080e301ea03cc25d88810a5e08e452f400f86ca38141ce839b0971002e03380050152036448d400983f6001c1a0800504021a5c0328015038e002415e8b8f003a0d2c0a9853512ba15641bd8b7c801307ec34b8015038e0e4410083fb004a019404785ef000e0d04029804f09da0b94004812b09f2018c1a380eb0d3e002419684ed0b5e1594447840f0016057c06d8501005a087405a80fd006e003a005c88f00f6051c01780330016003e0bd814b02923062005c0e902b618b43e281910ffa042a004c00b00f60352003c00703f6116c00482011a8e1a5c2f78065001e00540e383fb0056001c0fd845b001208046a38697002a071c012800f00ca001404e82bd003a0d2c29e85350b0e136445d888507b21a642d78335004d00ae12a80531176221407582cf0b5e08b420784d30a021f043e280f30b361ff44b884d10041009604d81bb09d9005610080990cc607ac00e400f800e07ec34b80651a8e116c00280151236003c44e400988b6001403380a9002a246c00885ef0c0e0194012889c800f001c004800500ca0042014c2d313360ef2008c50b0d2d00260038065000a116c34b852300520024008846f00ba2272008c00700ca1a5c291802906a60ed4075800900222252014c0051b55001e0968005000e0114075802b08b600e446484ff1176221435285af0be2351c28185231182103c2608563084205bc104811101a600a43d4832f00bd00e6002800909b22c2444e402b808a03ac003800500ce02a42d788c9113a00e4260802a808b001c002804500ce02a448588c9113a181c01c850b09ca04f4042891b00ea114c10f82d8808b001422d8027008a232435988ba808b00240284007808a02a4033800701d6009c22d826d009201461da802708b6208c51282e30236045c04c8101013a0bac0da845f041e04d2024c22911750116002845b002a003c48d4035810230c2003c007001e004200ac0051192136449b4011800e144419380bb0a8e) (ReplayFast.packedGroup 6 0x1fc005400d8ab601b2005c0630056019c006800b0089003e26085070065002e0338369001e002c2a8834500ae001411680f300721d343aa875312ea26644b2805100b2231c08f81cf0945016601e8295014d0146028837f00c1002e033800b001d00e6116868e801707ec05d8005045a03cc49a868f09821d343aa89791332064c030800b118e1a5c2f782950b5e127c07580b300f2345a005c0f30aa21304116868f0eaa2664270841712b21ff43b9874d12ea017c02e83250016038425c839b08e500ce316840f04ca3602007c02b00ce0da40078067002f0034022400f800a003c00b82e70bde287a00bc2e70027014400c400f80ce07ec002800f0d2e004c14a80ad01d616bc00c8065002e127c267801e80271a5c2f782c5095a02ec48388430032019449a891908621304283840d081e18941958c851a0e297423280b101ea1d3441583e11329003e463832503f602ec007842f120e00f400c8065169a1d343a9895912ea1d943d189650ffa0e3c00985bf1afa24d424684c100161dec037842509de03fc086803301d61a7c1c9849b12ad00ce0fd803300b2020404880831c06055c05280930071003e1928033120e210c00c806512322d34028840d081e1d343a98959151e297412c89750dce1ff4312805b0b7e1aac007848d0a7a092423f836b0016015c49a407180f60014131807106ae0d5404480b902360bac127408d80ae02e2011c00502f20b1401182b90155013e04c80bf00f6022405083f506aa0b84027831701920304162834b01460a9a03ec01500fa02541fa40118136004402780590105022e016808c80ff00b404c83fb07ea01fc0ea408580fa022c1fb808503a9029e1a180570a81027610b84490179023610b80a7013a075404640bd87e60fd40e481ee811f01e41ab40818102023a041c0830179023e02c808f06f1022603d8088817f01ec1fc40bd82860dda011c057004502e603d808a816f08b452c8d04816b08b42aa40b380f20222048c059036e053c048837c815b016405640b1867e0cdc07a8329097502b603c853280d701ac052815e8157015c293400f8806003a008c1e50021029e0f38010814b03e400840a38316004204ec1f70021026e0f88010813307cc008409587060042049c0f7002102460b88010811f05ac00840238d8a008a045c6c9004502263638022810b0a340114083879a008a040c3cf004501fe1e2802280fb0eec011407b8782008a03cc3cb004501de614812080030da40004075939e006201bc00d006d005e2f9801680b70da402d40038d22000a005c691001500960d880248097303c025403d807a0412039cdfb003101561b6805480db1a44264406986a2063200ec3e30039019601e8df480c7001401e4061800a246202fc0051085014e6be8cb700a50176002890680a7368c69d8052804308cc56f899b00410166041801080af09c4011405581ca2cf2029c4ab05ea1252001c32500060db407681090a120a9413c875880a300146f3404981e615446d440478b62189c2e44045800a219a01dc953026500e6002801a804f103c19e85010eaa19fc4cc8954803b001401180a911e200c400881f3007a37d40228697003a009c01783fb07f202d41c1806d171e073416284ac805f02a400288f10062004402286970bde07cc06b80c1019218b4036815f0696036c29e8332804f008c054800511e2007401880110232011434b81f3007a011c013816100da060c16f82dd05c20b6c554821b118e006c08285d31b360a1c27b8158804f00740118005015223c40188011008a07cc01e8027016a089c0ea83f5118e0be401281bf020a128a00ec0230152001447880310022011434b81f3007a00bc01c8047003a009c05a82270075007601180a9000a23c4018801103e6011434b8039008e24d42608699017600f400c862d0142060c16f83f5070603ac193801d052a16bc58884a6803b008c054800511e200c400881f3008a00bc00e803902b212f422f8586808f02a400288f1007a00641fd83f9016a095431688c7130e04143a9829512ca246420781ca8073008c054800511e200c4008802f126a01140f9809b003a0ab406180c91232057c1fd840f01b602d401c8192808b148c01781fa80770fd417c823e806707d4008402f800a1c6a00ec34b18fe0072016c0b5002100ae0028018804700144a1401583360046002887e80131cd40f0400787b60c941678b5700990016003800900ce008c21780110d3200cc002802b03b2351c34b884d00ca023c2d784fd09f203fc14d822d0602026426988510f8a1ff400a862d066a277429e884b02a6066c04981fc802b008c0198007000a00ac0ec869700ca351c426822d09a61f2c3ab8015005a2d22015c033000e002403388571022004434c8023019e12644264005800e00cc42b8023085e218400283b70d2e021403240058066001c002884d10c2008c28384c1000e00cc42b881100460024033840f0bee08b40158315005a08bc42580b101d500ae011840f000e00cc40880110d320024033862d0bd23604164884b0a9e150c3e087cb0f92054c3ab899901d62c740d3859a800b001c0198861004610bc21480110012019c30380cd0636033c260802f1096054c0cd802d01d60fe41c88005093a2144130802b07f9001600480670066001c00880cf1a8e))) (q (q (ReplayFast.packedGroup 5 0x12ec246809e8013144c2a38699015e093438987b9101201041374003800202a4001862d0d3200ac00c804500aa25643fe89dc800718b4015823300be00040548067000a006c008800300120114131801702f201840098095095a103c07589351a0a0c9c007850709821f043e485430a9e009c2cd8999034d000e00080a900ce006c00a80050c5a09b4005800706c2261c01080030e9a14f43d18179008a01cc11b804306d61b5c49a4011800202a4033802b00360054002869904da08cc21a8011087a1f2c004853d0eae01140fd80170d2e0d2c04a82c5089603ac04b82a68037000434c85450a8e08a4022843d04c6018200bc00101320fd41fd802f04a9000e2f780b7100e103c14a806080030004001854500550006022801b002e01fc000401b800a00041ed8030803300140184017800600ac00b85450089005e00c8003000a098c00980168033006401585f3000a219c1b682e680330064001802b0be6005e0308547081e144431680168033000400180bb000a01c4008400180c6000200bcb290d5d004601e88c6800300ac033836900ce000400181c10032151c00b822d0052017c075801b0021006617b862d0c41002e00288c6800300ac03383690056002c0338003045a151c02e805f00320bdc31682310076200c3b8874700020f9416882b08033017c02e83f100c208b42a3801f01d6006400b401b81e600e402486e914321d543b88415082e0bd417d872500690066002801d0a56023c49a811715d201ac048801a8017001400c80050006365403388c7120e210c5a689590ee61ff469580528007018c001800b006600ac002822d00460db4073833f0eaa2664463808d0aa2070c49a4023800a008a019c02b068200145a68755133200cc0968073007a010c327893480670014005802387b6003601880448007001400c8003006600261b6800504662a1c3a98965086a01cc11b81268007000c01980050016011446381fb009e05e2001c00d000a01cc0198005003203b4192836312b61d4c4b2875513321d344ba862d025a00141198341100e010c49a8003098214240048047027e01da006c033001a01143168005064a08cc05d800b04c601f42d7848b01d6172434f87c10f961f144ca87570ffa04c46e4400d8c5a00140058015002600dc0fd802300fa03ac00280190c5a0c9405d8361130e02d405b874d0a7a150c2a7840f082e133c26a87a303d20dac4168913001a0f8201bc325109a216c1b0840f016d00ce0058033000a022c4634033806600140058015005a04b41a0808501d6006402f8073009600dc1204057817603b415d803680a3022c4284033808a) (ReplayFast.packedGroup 3 0x3e0158011000600040548067000a003c1b0836d001a0142008c02b000600040548067025a00140078361001a00b4045804c801f00ac00180010152019c00781fb000a0804096826d045a0034016808b07f602f417881d5072201d41318024801f000405480670006003c008801500d1004600180010152019c007802d002a0044045800501d60114039800b007a010c02b8934802306ac1fd400f800202a40338003001e0d440088005013a231a008c0870001003e00080eb0056154405d80f3007e0e9c02e805f008a1d343aa87530c4a18ac607897913322594030864f046e1a5c2f7829501e216bc2cd84c3098a)) (q (ReplayFast.packedGroup 2 0x704006800b076a0772006c49704920652003c005000202a40068045000202a4033802b0132001c1b0800b000202a4033802b000608b4002800f0a8e074c0758a0d08de200c3ab8b1d01b624d4291817e800f00040548067013200ac001822d001e151c00f80eb03a6001c3a84011801e000434c862b18e9) (q (ReplayFast.packedGroup 1 0x151c015800500ce02ec11680071b96144c076836d181e02bc2a980eb049a017402f80110c4a0d443ad87b91012002446a85630abe24d424684f10b32) (ReplayFast.packedGroup 0 0x202a400780030d32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2264376 : (runProg 6 (evenMask 217) (s2264376,get4 s2264376 0) p2264376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h30 h42 h50 h56 h58 h62 h64 h90 h92 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2264376 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R u1 Z6 1),(R u1 Z6 1)⟩,Z803,(R u37 (R u1 Z1677 1) 37),(R u124 Z2682 124)⟩,⟨⟨(R Z270 u5 5),Z3979,(R Z270 u5 5),(R Z270 u5 5)⟩,Z996,(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨Z496,Z4090,Z496,Z496⟩,Z1209,(R (R Z2222 u105 105) u123 123),Z3384⟩,⟨Z680,Z1528,Z2427,Z3652⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3906,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u50 Z868 50),Z1773,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z330 71),Z4001,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1051,Z2011,(R u57 Z3116 57)⟩,⟨⟨Z531,Z4118,Z531,Z531⟩,Z1229,Z2258,Z3449⟩,⟨(R u7 Z714 7),Z1562,Z2472,Z3715⟩⟩,⟨⟨⟨Z87,Z3930,Z87,Z87⟩,(R (R Z916 u90 90) u114 114),Z1850,Z2833⟩,⟨⟨(R u71 Z366 71),Z4042,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1126,(R u57 (R u42 Z2067 42) 57),Z3237⟩,⟨⟨Z571,Z4161,Z571,Z571⟩,Z1341,(R u62 Z2332 62),Z3525⟩,⟨Z758,Z1586,(R u50 Z2554 50),Z3775⟩⟩,⟨⟨⟨Z163,Z3952,Z163,Z163⟩,Z954,(R u101 Z1892 101),Z2897⟩,⟨⟨(R u26 Z446 26),Z4065,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u71 Z1165 71),(R (R u42 Z2142 42) u58 58),Z3331⟩,⟨Z599,(R u26 Z1396 26),Z2386,Z3578⟩,⟨Z780,Z1623,Z2627,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,Z808,Z1712,Z2692⟩,⟨⟨Z288,Z3984,Z288,Z288⟩,(R Z1017 u92 92),(R u101 Z1939 101),(R u57 Z3011 57)⟩,⟨⟨Z503,(R Z4096 u56 56),Z503,Z503⟩,Z1215,(R u42 Z2227 42),Z3390⟩,⟨Z694,(R (R Z1548 u90 90) u126 126),Z2435,Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3910,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 Z877 50),Z1813,(R u62 Z2762 62)⟩,⟨⟨(R u7 Z336 7),Z4009,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1075 u69 69),Z2049,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z541,(R Z4124 u56 56),Z541,Z541⟩,(R u57 (R u26 Z1244 26) 57),(R u124 Z2268 124),Z3469⟩,⟨(R u7 Z723 7),Z1566,(R Z2485 u128 128),Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3938,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z922,Z1862,Z2841⟩,⟨⟨(R u71 Z370 71),Z4049,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1132 7),(R u57 Z2080 57),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z576,Z1364,(R u42 Z2342 42),Z3545⟩,⟨Z765,Z1591,(R (R u50 Z2563 50) u58 58),Z3782⟩⟩,⟨⟨⟨Z181,Z3959,Z181,Z181⟩,Z966,(R u101 Z1901 101),Z2908⟩,⟨⟨(R u26 Z454 26),Z4069,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1172 71),Z2193,Z3337⟩,⟨Z626,(R u26 Z1405 26),Z2394,Z3596⟩,⟨Z788,(R (R Z1630 u30 30) u64 64),(R (R Z2644 u113 113) u123 123),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z830 1),(R u42 Z1727 42),(R u37 Z2706 37)⟩,⟨⟨(R Z296 u69 69),Z3988,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1022 u92 92),(R u37 (R u7 Z1962 7) 37),(R u57 Z3015 57)⟩,⟨⟨Z514,Z4104,Z514,Z514⟩,Z1221,(R u42 Z2234 42),Z3432⟩,⟨Z700,Z1553,(R Z2456 u64 64),Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3918,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z881 26),Z1819,Z2783⟩,⟨⟨(R u7 Z342 7),Z4016,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1098 u30 30),Z2054,Z3211⟩,⟨⟨Z549,Z4140,Z549,Z549⟩,(R u26 Z1290 26),(R u37 Z2278 37),Z3505⟩,⟨(R u71 Z739 71),Z1572,(R u57 (R u50 Z2493 50) 57),Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3943,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z935,Z1867,Z2853⟩,⟨⟨(R u1 Z395 1),Z4053,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1143 7),(R u42 Z2124 42),Z3319⟩,⟨Z587,Z1384,(R u62 (R u42 Z2348 42) 62),Z3566⟩,⟨Z771,Z1597,Z2594,Z3789⟩⟩,⟨⟨⟨Z185,Z3964,Z185,Z185⟩,Z973,(R u37 Z1908 37),(R u57 Z2919 57)⟩,⟨⟨(R u42 Z458 42),(R Z4075 u56 56),(R u42 Z458 42),(R u42 Z458 42)⟩,Z1182,Z2201,Z3352⟩,⟨Z635,(R Z1469 u30 30),Z2408,Z3615⟩,⟨Z795,(R Z1653 u92 92),(R u50 Z2650 50),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3900,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z849 65),(R (R Z1759 u106 106) u114 114),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z319 71),Z3994,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1034,(R u101 (R u71 Z1988 71) 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z523,(R Z4110 u56 56),Z523,Z523⟩,Z1225,Z2254,Z3439⟩,⟨Z705,Z1557,(R Z2461 u64 64),Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3924,(R u65 Z67 65),(R u65 Z67 65)⟩,Z902,Z1842,Z2817⟩,⟨⟨(R u71 Z362 71),Z4037,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1120,Z2058,(R Z3233 u64 64)⟩,⟨⟨Z563,Z4148,Z563,Z563⟩,(R (R (R u26 Z1311 26) u30 30) u58 58),(R u101 Z2317 101),Z3512⟩,⟨(R u71 Z746 71),Z1582,(R u50 Z2542 50),Z3759⟩⟩,⟨⟨⟨Z158,Z3947,Z158,Z158⟩,Z947,(R u37 Z1874 37),Z2858⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4058,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1149 7),(R u42 Z2135 42),Z3324⟩,⟨(R Z595 u92 92),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2380 u106 106) u126 126),Z3572⟩,⟨Z776,Z1605,Z2616,Z3820⟩⟩,⟨⟨⟨Z189,Z3972,Z189,Z189⟩,Z986,(R u37 Z1912 37),(R u57 Z2923 57)⟩,⟨⟨Z477,Z4082,Z477,Z477⟩,Z1196,(R (R Z2217 u105 105) u123 123),Z3373⟩,⟨(R Z651 u69 69),(R (R Z1496 u89 89) u125 125),Z2415,Z3620⟩,⟨Z799,(R (R Z1657 u92 92) u128 128),(R u124 Z2678 124),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,Z804,(R u37 (R u1 Z1678 1) 37),Z2683⟩,⟨⟨(R Z271 u5 5),Z3980,(R Z271 u5 5),(R Z271 u5 5)⟩,Z999,(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨Z497,Z4093,Z497,Z497⟩,Z1210,Z2223,Z3385⟩,⟨Z685,Z1529,Z2430,Z3653⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3907,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z869 26),Z1787,Z2753⟩,⟨⟨(R u71 Z331 71),Z4002,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1054,Z2022,(R u57 Z3117 57)⟩,⟨⟨Z535,Z4119,Z535,Z535⟩,Z1231,(R u124 Z2259 124),Z3454⟩,⟨(R u7 Z719 7),Z1563,Z2479,Z3716⟩⟩,⟨⟨⟨Z88,(R Z3931 u56 56),Z88,Z88⟩,Z917,Z1853,Z2834⟩,⟨⟨(R u71 Z367 71),Z4043,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1127,(R u57 (R u42 Z2070 42) 57),Z3257⟩,⟨⟨Z572,(R Z4164 u56 56),Z572,Z572⟩,Z1349,(R u62 (R u42 Z2335 42) 62),Z3530⟩,⟨Z759,Z1588,(R u50 Z2557 50),Z3776⟩⟩,⟨⟨⟨Z164,Z3953,Z164,Z164⟩,Z958,(R u101 Z1895 101),Z2904⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z4066,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,(R u71 Z1167 71),(R (R u42 Z2143 42) u58 58),Z3333⟩,⟨Z602,(R u26 Z1397 26),Z2388,Z3579⟩,⟨Z782,(R Z1627 u30 30),Z2630,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z814 1),(R u42 Z1723 42),(R u124 Z2693 124)⟩,⟨⟨Z289,Z3985,Z289,Z289⟩,(R Z1018 u92 92),(R u101 Z1940 101),(R u57 Z3012 57)⟩,⟨⟨Z506,Z4101,Z506,Z506⟩,Z1217,Z2228,Z3424⟩,⟨Z697,(R (R Z1549 u90 90) u126 126),Z2437,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3914,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u26 Z878 26),Z1814,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R u7 Z339 7),Z4010,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1076,Z2051,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z545,(R Z4125 u56 56),Z545,Z545⟩,(R u57 (R u26 Z1245 26) 57),(R u124 Z2269 124),Z3483⟩,⟨(R u7 Z725 7),Z1568,(R Z2486 u128 128),Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3939,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z926,Z1863,Z2843⟩,⟨⟨Z386,Z4050,Z386,Z386⟩,(R u7 Z1135 7),(R u42 Z2119 42),(R (R Z3262 u123 123) u128 128)⟩,⟨Z577,Z1365,(R u62 Z2343 62),Z3550⟩,⟨Z768,Z1592,(R (R u50 Z2565 50) u58 58),Z3783⟩⟩,⟨⟨⟨Z182,Z3960,Z182,Z182⟩,Z969,(R u101 (R Z1904 u69 69) 101),(R Z2909 u128 128)⟩,⟨⟨(R u42 Z455 42),Z4071,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u71 Z1174 71),Z2194,Z3339⟩,⟨Z628,(R u26 Z1406 26),Z2401,Z3610⟩,⟨Z790,(R Z1631 u64 64),(R Z2645 u123 123),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,Z833,(R u50 Z1728 50),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z304 7),Z3989,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1023,(R u37 (R u7 Z1971 7) 37),(R Z3024 u60 60)⟩,⟨⟨Z515,Z4106,Z515,Z515⟩,Z1222,(R u42 Z2236 42),Z3433⟩,⟨Z701,Z1554,(R Z2458 u64 64),Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3919,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u50 (R u26 Z882 26) 50),Z1822,Z2795⟩,⟨⟨(R u7 Z343 7),Z4034,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1102 u30 30),Z2055,Z3225⟩,⟨⟨Z551,Z4142,Z551,Z551⟩,(R u26 Z1291 26),(R u37 Z2291 37),Z3508⟩,⟨(R u71 Z740 71),Z1579,(R u57 (R u50 Z2497 50) 57),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3944,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z938,Z1868,Z2855⟩,⟨⟨(R u1 Z398 1),Z4054,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1145 7),(R u42 Z2126 42),Z3321⟩,⟨Z590,(R (R Z1388 u89 89) u92 92),Z2359,Z3568⟩,⟨Z772,Z1598,Z2606,Z3791⟩⟩,⟨⟨⟨Z186,Z3965,Z186,Z186⟩,Z974,(R u37 Z1909 37),(R u57 Z2920 57)⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z4078,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,Z1184,Z2203,Z3353⟩,⟨Z637,(R Z1470 u30 30),Z2409,Z3616⟩,⟨Z796,(R (R Z1654 u92 92) u128 128),(R u50 Z2651 50),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3901,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z859 u89 89) u113 113),(R (R Z1762 u106 106) u114 114),Z2722⟩,⟨⟨(R u71 Z320 71),(R Z3995 u56 56),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1997 71) 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z525,Z4113,Z525,Z525⟩,Z1226,(R u124 Z2255 124),Z3443⟩,⟨(R u7 Z707 7),Z1558,Z2462,Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3925,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z912 u90 90) u114 114),Z1843,Z2824⟩,⟨⟨(R u71 Z363 71),Z4038,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1121,Z2059,(R Z3234 u64 64)⟩,⟨⟨Z567,(R Z4149 u56 56),Z567,Z567⟩,(R (R u26 Z1312 26) u58 58),(R (R Z2325 u105 105) u125 125),Z3515⟩,⟨(R u71 Z748 71),Z1583,(R u50 Z2544 50),Z3760⟩⟩,⟨⟨⟨Z160,Z3948,Z160,Z160⟩,Z948,(R u37 (R Z1888 u5 5) 37),Z2886⟩,⟨⟨Z440,Z4060,Z440,Z440⟩,(R u71 Z1158 71),(R (R u42 Z2138 42) u58 58),Z3325⟩,⟨(R Z596 u92 92),(R (R Z1392 u92 92) u123 123),Z2382,Z3574⟩,⟨Z777,Z1606,Z2618,Z3823⟩⟩,⟨⟨⟨Z190,Z3973,Z190,Z190⟩,Z991,(R u37 Z1913 37),(R u57 Z2924 57)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4087,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1199,(R (R Z2219 u105 105) u123 123),Z3375⟩,⟨Z652,(R Z1497 u125 125),Z2418,Z3644⟩,⟨Z800,(R (R Z1658 u92 92) u128 128),Z2679,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,Z805,(R u101 (R u65 Z1692 65) 101),(R u124 Z2690 124)⟩,⟨⟨Z284,Z3982,Z284,Z284⟩,Z1003,(R u101 Z1936 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z499,Z4094,Z499,Z499⟩,Z1212,(R u42 Z2224 42),Z3386⟩,⟨Z688,Z1534,Z2432,Z3656⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3908,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 (R u26 Z873 26) 50),Z1788,(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4005,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1058,Z2029,(R u57 Z3118 57)⟩,⟨⟨Z538,Z4122,Z538,Z538⟩,(R u57 (R u26 Z1239 26) 57),(R u124 Z2266 124),Z3456⟩,⟨(R u7 Z720 7),Z1564,(R Z2482 u128 128),Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3932 u56 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z919,Z1854,Z2837⟩,⟨⟨(R u71 Z368 71),Z4045,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1128,(R u57 (R u42 Z2074 42) 57),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z573,Z1362,(R u42 Z2340 42),Z3531⟩,⟨Z761,Z1589,(R u50 Z2560 50),Z3778⟩⟩,⟨⟨⟨Z178,Z3955,Z178,Z178⟩,Z961,(R u101 Z1896 101),(R Z2906 u128 128)⟩,⟨⟨(R u26 Z452 26),Z4067,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1169 71),Z2170,Z3334⟩,⟨(R Z621 u5 5),Z1399,Z2389,Z3589⟩,⟨Z785,(R (R Z1628 u30 30) u64 64),(R (R Z2641 u113 113) u123 123),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z817 1),(R u50 Z1724 50),(R Z2696 u114 114)⟩,⟨⟨Z290,Z3986,Z290,Z290⟩,(R Z1020 u92 92),Z1957,(R u57 Z3013 57)⟩,⟨⟨Z509,Z4102,Z509,Z509⟩,Z1219,Z2230,Z3425⟩,⟨Z698,(R (R Z1551 u90 90) u126 126),Z2439,Z3665⟩⟩,⟨⟨⟨Z61,Z3915,Z61,Z61⟩,(R u50 (R u26 Z879 26) 50),Z1817,(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u7 Z340 7),Z4012,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1092,Z2052,(R u62 (R (R Z3183 u30 30) u58 58) 62)⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,(R u57 Z1248 57),(R Z2271 u106 106),Z3501⟩,⟨(R u71 Z733 71),Z1569,(R Z2487 u128 128),Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3940,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z928,Z1865,Z2847⟩,⟨⟨Z387,Z4051,Z387,Z387⟩,(R u7 Z1137 7),(R u42 Z2121 42),(R (R Z3263 u123 123) u125 125)⟩,⟨Z579,Z1366,(R u62 Z2345 62),Z3563⟩,⟨Z769,Z1594,(R (R u50 Z2566 50) u58 58),Z3784⟩⟩,⟨⟨⟨Z183,Z3961,Z183,Z183⟩,Z970,Z1905,(R Z2910 u128 128)⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z4072,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,(R u71 Z1175 71),Z2195,Z3341⟩,⟨Z631,(R u26 Z1408 26),Z2404,Z3613⟩,⟨Z791,(R (R Z1632 u30 30) u64 64),(R (R Z2646 u113 113) u123 123),Z3853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3898,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z840 65),(R u50 (R u42 Z1729 42) 50),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z314 7),Z3991,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1025,(R u37 (R u7 Z1973 7) 37),(R u124 (R u122 Z3092 122) 124)⟩,⟨⟨Z519,Z4107,Z519,Z519⟩,Z1223,(R u42 Z2238 42),Z3434⟩,⟨Z702,Z1555,(R Z2459 u64 64),Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3920,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u50 (R u26 Z884 26) 50),Z1830,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u7 Z344 7),Z4035,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1104,Z2056,Z3231⟩,⟨⟨Z552,(R Z4143 u56 56),Z552,Z552⟩,(R u26 Z1302 26),(R u101 Z2304 101),Z3509⟩,⟨(R u71 Z742 71),Z1580,(R u57 Z2499 57),Z3757⟩⟩,⟨⟨⟨Z141,Z3945,Z141,Z141⟩,Z940,Z1869,Z2856⟩,⟨⟨(R u65 Z415 65),Z4055,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1146 7),(R u42 Z2128 42),Z3322⟩,⟨(R Z593 u92 92),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2370,Z3569⟩,⟨Z774,Z1600,Z2607,Z3792⟩⟩,⟨⟨⟨Z187,Z3967,Z187,Z187⟩,Z979,(R u37 Z1910 37),(R u57 Z2921 57)⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z4079,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,Z1187,Z2205,Z3357⟩,⟨Z644,(R Z1494 u89 89),Z2411,Z3618⟩,⟨Z797,(R (R Z1655 u92 92) u128 128),Z2657,Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,Z3902,Z35,Z35⟩,Z864,(R (R Z1763 u106 106) u114 114),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z321 71),Z3998,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1047 u5 5),(R u101 (R u71 Z1999 71) 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z526,Z4116,Z526,Z526⟩,Z1227,Z2256,Z3445⟩,⟨(R u7 Z710 7),Z1559,Z2466,Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3926,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z914 u90 90) u114 114),Z1844,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z364 71),Z4039,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1123,Z2060,(R Z3235 u64 64)⟩,⟨⟨Z569,Z4152,Z569,Z569⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2329,Z3519⟩,⟨(R u71 Z749 71),Z1584,(R u50 Z2548 50),Z3762⟩⟩,⟨⟨⟨Z161,Z3949,Z161,Z161⟩,Z950,(R u101 Z1889 101),Z2888⟩,⟨⟨(R u26 Z443 26),(R Z4061 u56 56),(R u26 Z443 26),(R u26 Z443 26)⟩,(R u71 Z1161 71),(R (R u42 Z2140 42) u58 58),Z3327⟩,⟨(R Z597 u92 92),(R (R Z1393 u89 89) u123 123),Z2383,Z3575⟩,⟨Z778,Z1612,Z2620,Z3824⟩⟩,⟨⟨⟨Z247,Z3975,Z247,Z247⟩,Z992,(R u37 Z1915 37),(R u57 Z2925 57)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4088,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R Z1205 u56 56),(R (R Z2220 u105 105) u123 123),Z3380⟩,⟨(R Z675 u30 30),(R (R Z1498 u89 89) u125 125),Z2420,Z3645⟩,⟨Z801,(R u37 (R u1 Z1666 1) 37),Z2680,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z806,(R u101 (R u65 Z1698 65) 101),(R u124 Z2691 124)⟩,⟨⟨Z287,Z3983,Z287,Z287⟩,Z1015,(R u101 Z1937 101),(R u57 Z3010 57)⟩,⟨⟨Z500,(R Z4095 u56 56),Z500,Z500⟩,Z1213,(R u42 Z2225 42),Z3388⟩,⟨Z691,Z1540,Z2434,Z3658⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3909,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u26 Z875 26),Z1799,(R u50 Z2760 50)⟩,⟨⟨Z334,Z4007,Z334,Z334⟩,(R Z1072 u69 69),(R Z2034 u56 56),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨Z540,Z4123,Z540,Z540⟩,(R u57 (R u26 Z1242 26) 57),Z2267,Z3458⟩,⟨(R u7 Z722 7),Z1565,(R Z2484 u128 128),Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3937,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z921,Z1855,Z2839⟩,⟨⟨(R u71 Z369 71),(R Z4046 u56 56),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1129,(R u57 Z2076 57),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z574,Z1363,(R u62 (R u42 Z2341 42) 62),Z3534⟩,⟨Z764,Z1590,(R (R u50 Z2562 50) u58 58),Z3780⟩⟩,⟨⟨⟨Z179,(R Z3956 u56 56),Z179,Z179⟩,Z964,(R u101 Z1898 101),(R Z2907 u128 128)⟩,⟨⟨(R u42 Z453 42),Z4068,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u71 Z1171 71),Z2191,Z3335⟩,⟨(R Z625 u5 5),Z1402,Z2392,Z3591⟩,⟨Z787,(R (R Z1629 u30 30) u64 64),(R (R Z2642 u113 113) u123 123),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z823 1),(R u50 (R u42 Z1726 42) 50),(R u37 Z2703 37)⟩,⟨⟨Z293,Z3987,Z293,Z293⟩,(R Z1021 u92 92),Z1958,(R u57 Z3014 57)⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,Z1220,Z2232,Z3427⟩,⟨Z699,(R (R Z1552 u90 90) u126 126),Z2442,Z3666⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3916,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u50 Z880 50),Z1818,(R u62 Z2773 62)⟩,⟨⟨(R u7 Z341 7),(R Z4013 u56 56),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1097 u30 30),Z2053,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z547,Z4131,Z547,Z547⟩,(R u57 Z1253 57),Z2276,Z3503⟩,⟨(R u71 Z736 71),Z1571,(R u57 (R u50 Z2490 50) 57),Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3941,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z932,Z1866,Z2850⟩,⟨⟨(R u1 Z389 1),Z4052,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1139 7),(R u42 Z2122 42),Z3318⟩,⟨Z581,Z1367,(R u62 (R u42 Z2346 42) 62),Z3564⟩,⟨Z770,Z1595,(R (R u50 Z2567 50) u58 58),Z3786⟩⟩,⟨⟨⟨Z184,Z3963,Z184,Z184⟩,Z971,(R u37 Z1906 37),(R Z2911 u128 128)⟩,⟨⟨(R u26 Z457 26),Z4074,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1177,Z2196,Z3351⟩,⟨Z632,Z1411,Z2406,Z3614⟩,⟨Z794,Z1634,Z2647,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3899,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z843 65),(R u50 (R u42 Z1732 42) 50),(R u37 Z2716 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3992,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1028,(R u37 (R u7 Z1974 7) 37),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z522,Z4109,Z522,Z522⟩,Z1224,Z2241,Z3437⟩,⟨Z704,Z1556,(R Z2460 u64 64),Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3923,(R u65 Z66 65),(R u65 Z66 65)⟩,Z891,Z1839,Z2806⟩,⟨⟨(R u71 Z361 71),Z4036,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1115,Z2057,(R Z3232 u64 64)⟩,⟨⟨Z558,Z4146,Z558,Z558⟩,(R (R (R u26 Z1310 26) u30 30) u58 58),(R u101 Z2311 101),Z3510⟩,⟨(R u71 Z745 71),Z1581,(R u57 Z2503 57),Z3758⟩⟩,⟨⟨⟨Z157,Z3946,Z157,Z157⟩,Z945,Z1870,Z2857⟩,⟨⟨(R u65 Z424 65),Z4057,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1148 7),(R u42 Z2130 42),Z3323⟩,⟨Z594,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2376 u106 106) u126 126),Z3570⟩,⟨Z775,Z1604,Z2615,Z3801⟩⟩,⟨⟨⟨Z188,Z3968,Z188,Z188⟩,Z980,(R u37 Z1911 37),(R u57 Z2922 57)⟩,⟨⟨Z467,Z4080,Z467,Z467⟩,Z1193,Z2214,Z3372⟩,⟨(R Z647 u69 69),(R (R Z1495 u89 89) u125 125),Z2414,Z3619⟩,⟨Z798,(R Z1656 u128 128),(R u50 Z2663 50),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3905,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u26 Z866 26),Z1765,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z327 71),Z4000,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1049 u5 5),(R u101 (R u71 Z2000 71) 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z529,Z4117,Z529,Z529⟩,Z1228,(R u124 Z2257 124),Z3446⟩,⟨(R u7 Z713 7),Z1560,Z2468,Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3929,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z915 u90 90) u114 114),Z1849,(R Z2830 u56 56)⟩,⟨⟨(R u71 Z365 71),Z4040,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1125,Z2061,(R Z3236 u64 64)⟩,⟨⟨Z570,(R Z4158 u56 56),Z570,Z570⟩,(R (R (R u26 Z1314 26) u30 30) u58 58),(R u42 Z2330 42),Z3524⟩,⟨(R u71 Z751 71),Z1585,(R u50 Z2553 50),Z3763⟩⟩,⟨⟨⟨Z162,Z3950,Z162,Z162⟩,Z952,(R u101 Z1891 101),Z2892⟩,⟨⟨(R u42 Z444 42),Z4064,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u71 Z1163 71),(R (R u42 Z2141 42) u58 58),Z3328⟩,⟨(R Z598 u92 92),(R u26 Z1395 26),Z2385,Z3577⟩,⟨Z779,Z1614,Z2626,Z3830⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3976 u56 56),(R Z269 u5 5),(R Z269 u5 5)⟩,Z994,(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨Z493,Z4089,Z493,Z493⟩,(R Z1206 u56 56),(R Z2221 u123 123),Z3382⟩,⟨(R Z678 u30 30),(R (R Z1499 u89 89) u125 125),Z2424,Z3651⟩,⟨Z802,(R u37 (R u1 Z1672 1) 37),(R u124 Z2681 124),Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2264376 ok2264376)
