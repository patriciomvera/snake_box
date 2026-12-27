import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2475730 : Store4 := (node (node (node (node (node (lf 286739) (lf 135802505322663) (lf 123710025212121) (lf 16912539772)) (node (lf 10403094675) (lf 106115691405471) (lf 132507057660081) (lf 13087719478)) (node (lf 981886983952621714) (lf 5436448837) (lf 9335178535360133824700) (lf 16107864148)) (node (lf 1400875) (lf 9076770979996205891734) (lf 3244363) (lf 1400875))) (node (node (lf 11074084997) (lf 94905178124558541550665770) (lf 130307497435301) (lf 16107372568)) (node (lf 86321931657349) (lf 106115691421873) (lf 2007251) (lf 16107651130)) (node (lf 990895282651873420) (lf 1712335) (lf 141304359002337) (lf 17047617662)) (node (lf 130304812884109) (lf 14832853203) (lf 3490145) (lf 130304812884109))) (node (node (lf 9731907717) (lf 68723570860061) (lf 16846282987) (lf 16107405340)) (node (lf 118209782210711) (lf 1459208065340948484) (lf 17114783959) (lf 1695811)) (node (lf 87045020344130017658339344) (lf 5839167571) (lf 3449251) (lf 87045020344130017658339344)) (node (lf 16040583343) (lf 139103053766813) (lf 3539325) (lf 16040583343))) (node (node (lf 1433745) (lf 139101174472861) (lf 139104127393965) (lf 12885426228)) (node (lf 972861642219094152) (lf 936859236700815496) (lf 16846119099) (lf 1867976)) (node (lf 125905692565637) (lf 9003002018649834406084) (lf 3244331) (lf 125905692565637)) (node (lf 3959857203) (lf 69825498701911) (lf 12483354682) (lf 3959857203)))) (node (node (node (lf 1335429) (lf 1107989974220161174) (lf 141302345474257) (lf 10200973336)) (node (lf 7748434236364146507923) (lf 140200686117047) (lf 9445818464107209818288) (lf 116560447045686)) (node (lf 85837127663781805736280084) (lf 14832771277) (lf 1720444884832075838) (lf 15302574166)) (node (lf 10994736874783114616866) (lf 119311441764505) (lf 3227987) (lf 10994736874783114616866))) (node (node (lf 13221601413) (lf 7010609527555859234970) (lf 1099004218327990436) (lf 100066027552796)) (node (lf 702645114753925252) (lf 106115624304816) (lf 2023635) (lf 13087801408)) (node (lf 2080595991) (lf 1712209) (lf 141304358772929) (lf 2080595991)) (node (lf 8707709976289488486540) (lf 9224371956933029675162) (lf 3482023) (lf 8707709976289488486540))) (node (node (lf 10268844169) (lf 33538661785629) (lf 68726792478765) (lf 100067101294636)) (node (lf 18143619768341) (lf 125907571875973) (lf 8523849851) (lf 14362894422)) (node (lf 11476967587) (lf 14430150867) (lf 3162383) (lf 11476967587)) (node (lf 12953460911) (lf 139103322218653) (lf 3473791) (lf 12953460911))) (node (node (lf 927837191354318982) (lf 1135011022429847708) (lf 1957999) (lf 647220)) (node (lf 32437673631771) (lf 745549) (lf 14020088513050138345532) (lf 14362992726)) (node (lf 12282355879) (lf 9003002017000365523092) (lf 3506485) (lf 12282355879)) (node (lf 12282388627) (lf 123710025195679) (lf 1597575) (lf 12282388627)))) (node (node (node (lf 1335443) (lf 450613) (lf 1153045214564909264) (lf 13087473688)) (node (lf 29139004497941) (lf 105015911309471) (lf 1007699) (lf 16107618358)) (node (lf 121508719730843) (lf 13758931085) (lf 140203773386943) (lf 15302656096)) (node (lf 1053937981860438178) (lf 123709622493337) (lf 3490133) (lf 1053937981860438178))) (node (node (lf 1105927) (lf 9224218816401005428890) (lf 811079) (lf 13087506460)) (node (lf 84023517546408279781031942) (lf 140750441906352) (lf 2056371) (lf 116561118134336)) (node (lf 14966579355) (lf 132506252353737) (lf 141303419248833) (lf 14966579355)) (node (lf 11879702699) (lf 68725987057749) (lf 3449251) (lf 11879702699))) (node (node (lf 95117487743109) (lf 106115557187757) (lf 132507057873069) (lf 11543371820)) (node (lf 10330320810210796666888) (lf 8412634141899923931268) (lf 17114833147) (lf 1966275)) (node (lf 1351717) (lf 14430134419) (lf 3326223) (lf 1351717)) (node (lf 11879686289) (lf 9298167940976811344076) (lf 10201653272) (lf 11879686289))) (node (node (lf 14026940557) (lf 69823216705591) (lf 140203907735727) (lf 15033172020)) (node (lf 87421711769747) (lf 1794253) (lf 141304224719037) (lf 1966159)) (node (lf 11208532105) (lf 1540282755446358038) (lf 3277119) (lf 11208532105)) (node (lf 3557072917) (lf 140202699579551) (lf 1695879) (lf 3557072917)))) (node (node (node (lf 1089541) (lf 532533) (lf 15772459235) (lf 116558433779736)) (node (lf 46732801122309) (lf 140200551833759) (lf 1666398938913718322) (lf 13087752250)) (node (lf 121508719730829) (lf 663631) (lf 9445881521099197104318) (lf 1966308)) (node (lf 90673421238059478307602444) (lf 1008925627905638552) (lf 3490135) (lf 90673421238059478307602444))) (node (node (lf 1237127) (lf 33539064504349) (lf 7449960547) (lf 116558702215196)) (node (lf 118208171548823) (lf 1728707) (lf 9224480056518695862450) (lf 16107700288)) (node (lf 53328528793629) (lf 8265082710607389065360) (lf 3227907) (lf 53328528793629)) (node (lf 11745452199) (lf 139103322218715) (lf 3391869) (lf 11745452199))) (node (node (lf 918828892453707908) (lf 139100906021037) (lf 132507057823917) (lf 138550008840236)) (node (lf 119307280490633) (lf 114912455614601) (lf 17114816747) (lf 1695944)) (node (lf 125905692565667) (lf 1531270608053633044) (lf 3522845) (lf 125905692565667)) (node (lf 12953460881) (lf 9298154428528259072156) (lf 425991) (lf 12953460881))) (node (node (lf 936845489248239752) (lf 69823216672799) (lf 132507192107217) (lf 17046683700)) (node (lf 120407194820755) (lf 1794243) (lf 9445872513900345131228) (lf 17047347326)) (node (lf 96768164659336) (lf 122609976533143) (lf 3195205) (lf 96768164659336)) (node (lf 4228309015) (lf 9371950412022486253726) (lf 15033491552) (lf 4228309015))))) (node (node (node (node (lf 9518817198302440767492) (lf 135801968320663) (lf 123710025212113) (lf 17046757502)) (node (lf 12013707411) (lf 140200686117051) (lf 1153054011731837136) (lf 13423263798)) (node (lf 1286173) (lf 6241755205) (lf 9445872510601273245884) (lf 138552693194836)) (node (lf 32438747504683) (lf 9076798002144061472918) (lf 3342667) (lf 32438747504683))) (node (node (lf 13221568645) (lf 94905178124558541550665754) (lf 1099008066820260036) (lf 138548666662936)) (node (lf 117108525703317) (lf 141300197744829) (lf 2007219) (lf 138550948364346)) (node (lf 990895282651824268) (lf 1695943) (lf 141304359002305) (lf 139654889193596)) (node (lf 6936768500368374268044) (lf 14832853147) (lf 3514795) (lf 6936768500368374268044))) (node (node (lf 10268778629) (lf 35738221977645) (lf 16040943787) (lf 138548935098396)) (node (lf 6715326495144419672198) (lf 125907840344261) (lf 17114783927) (lf 1597519)) (node (lf 2885984291) (lf 6107603027) (lf 3514795) (lf 2885984291)) (node (lf 1450033) (lf 139103322218709) (lf 3359103) (lf 1450033))) (node (node (lf 1302663) (lf 139100905906333) (lf 9298240007368016167116) (lf 548916)) (node (lf 118757524684936) (lf 972888033719779464) (lf 2072701) (lf 1966280)) (node (lf 1026915284114751620) (lf 8117540287063797563540) (lf 3522861) (lf 1026915284114751620)) (node (lf 3959840803) (lf 69825498701855) (lf 12885426183) (lf 3959840803)))) (node (node (node (lf 1597573) (lf 1107986125593821334) (lf 141302345441489) (lf 100065759117336)) (node (lf 1220629) (lf 140200686117039) (lf 1153054011731607728) (lf 117659958689846)) (node (lf 85837127663781805736230924) (lf 15906513101) (lf 1720444884831944766) (lf 16107880534)) (node (lf 102815948431523) (lf 123709622509769) (lf 3375445) (lf 102815948431523))) (node (node (lf 11074183301) (lf 9224227824150620029098) (lf 9003074083391570215076) (lf 102265050841116)) (node (lf 954846693886673028) (lf 140750441922748) (lf 2023603) (lf 13423345728)) (node (lf 6375596059) (lf 1513254010252525584) (lf 141304224686305) (lf 6375596059)) (node (lf 8707709976289488437388) (lf 1810525) (lf 3359091) (lf 8707709976289488437388))) (node (node (lf 110511187435657) (lf 68723570810925) (lf 68726792233005) (lf 102266124582956)) (node (lf 1677910037) (lf 125908377247941) (lf 8389615675) (lf 15033983072)) (node (lf 12013838499) (lf 14698586323) (lf 3211535) (lf 12013838499)) (node (lf 16174686383) (lf 139103053717709) (lf 3506559) (lf 16174686383))) (node (node (lf 1187857) (lf 1564735) (lf 8523735087) (lf 1695796)) (node (lf 32437539397651) (lf 12175328519692063703106) (lf 141304224768237) (lf 15034081376)) (node (lf 100617059360931) (lf 9003002018649834291348) (lf 3522869) (lf 100617059360931)) (node (lf 12550824099) (lf 140202833862871) (lf 1638535) (lf 12550824099)))) (node (node (node (lf 1597587) (lf 4362526745) (lf 1153045214430691536) (lf 13423018008)) (node (lf 46731190542357) (lf 140200551866551) (lf 1007667) (lf 138550679928886)) (node (lf 103914386137229) (lf 15906611405) (lf 9445881521099734106334) (lf 16107962464)) (node (lf 1053944579064430763) (lf 119311307448473) (lf 3539285) (lf 1053944579064430763))) (node (node (lf 73735) (lf 9224227823600260169882) (lf 909383) (lf 13423050780)) (node (lf 87421443301523) (lf 680003) (lf 1859795) (lf 117660629778496)) (node (lf 12819095703) (lf 123709085524113) (lf 1157564759124345056) (lf 12819095703)) (node (lf 11879702695) (lf 53332555767837) (lf 3187075) (lf 11879702695))) (node (node (lf 95118293082253) (lf 106115557187741) (lf 139104127639781) (lf 13892943916)) (node (lf 84122774184073) (lf 8412670172895966150788) (lf 16980599019) (lf 16913031292)) (node (lf 1315075282931302404) (lf 1744981) (lf 3277079) (lf 1315075282931302404)) (node (lf 16174686381) (lf 8265136760400524181660) (lf 10470088732) (lf 16174686381))) (node (node (lf 11879456905) (lf 69823216705583) (lf 140203773485231) (lf 1867828)) (node (lf 102815008792731) (lf 1925325) (lf 141304224653501) (lf 1966287)) (node (lf 11879637129) (lf 1540278906820018198) (lf 3350935) (lf 11879637129)) (node (lf 11363464594523139899412) (lf 9371954918371161194702) (lf 14227767303) (lf 11363464594523139899412)))) (node (node (node (lf 4630618117) (lf 434201) (lf 15369789603) (lf 117657945423896)) (node (lf 86321931657363) (lf 9371810785588751483038) (lf 2023669) (lf 12482895930)) (node (lf 846763051944411276) (lf 647239) (lf 9445881518900173848766) (lf 16913301628)) (node (lf 103915728511147) (lf 977398781112287384) (lf 3375457) (lf 103915728511147))) (node (node (lf 1368199) (lf 68723570860085) (lf 7449960491) (lf 117658213859356)) (node (lf 118209782161559) (lf 1859779) (lf 16980549861) (lf 138551351017536)) (node (lf 53328528777241) (lf 8855378520966094717072) (lf 3252619) (lf 53328528777241)) (node (lf 12819226795) (lf 123709890977949) (lf 3416479) (lf 12819226795))) (node (node (lf 9961593105864873607174) (lf 139100906021021) (lf 139104396091597) (lf 139649520484396)) (node (lf 84122707067016) (lf 114912455598217) (lf 17114816731) (lf 14228717652)) (node (lf 11611185285) (lf 1531274456545656852) (lf 3178785) (lf 11611185285)) (node (lf 16174817457) (lf 9298167940976408625308) (lf 1105972) (lf 16174817457))) (node (node (lf 1204243) (lf 96111964126363120197550110) (lf 132507192107185) (lf 102266795671606)) (node (lf 120409073901723) (lf 1925315) (lf 9445872513900345131196) (lf 117661971955796)) (node (lf 11141415048) (lf 9076798002144061571270) (lf 3342661) (lf 11141415048)) (node (lf 105015642841255) (lf 1843297) (lf 1867911) (lf 105015642841255))))) (node (node (node (node (lf 1106053) (lf 855784546461073558) (lf 123709890961617) (lf 85772107743256)) (node (lf 14161191059) (lf 106115691372719) (lf 1153054011731837104) (lf 12214460470)) (node (lf 33537319477269) (lf 5167947789) (lf 2089087) (lf 139652204838996)) (node (lf 32438613270563) (lf 9076798001593970114710) (lf 3178833) (lf 32438613270563))) (node (node (lf 10000375941) (lf 105016045559979) (lf 1099008066820260004) (lf 139648178307096)) (node (lf 117108257235077) (lf 141300197744817) (lf 2056439) (lf 139650460008506)) (node (lf 4228128799) (lf 1827023) (lf 141304358904033) (lf 4228128799)) (node (lf 8707709976289488486564) (lf 14967070931) (lf 3457383) (lf 8707709976289488486564))) (node (node (lf 110511187370117) (lf 68723839311925) (lf 9224444023324234498218) (lf 139648446742556)) (node (lf 7896026205551422750854) (lf 125908377215173) (lf 16577650871) (lf 1695939)) (node (lf 6644080675) (lf 5704933395) (lf 3547567) (lf 6644080675)) (node (lf 11879702701) (lf 139103322218701) (lf 3383707) (lf 11879702701))) (node (node (lf 1433735) (lf 864795044787617948) (lf 9298240007368015970476) (lf 1597492)) (node (lf 118757524668552) (lf 972891882211819656) (lf 1711436586065690684) (lf 16913072252)) (node (lf 1368103) (lf 9003002018649834406036) (lf 3375413) (lf 1368103)) (node (lf 12550856883) (lf 123710025195735) (lf 12886007872) (lf 12550856883)))) (node (node (node (lf 1204359) (lf 1107989974220062870) (lf 1153045214564942040) (lf 102264782405656)) (node (lf 46730922074131) (lf 140200686117023) (lf 1153054011597390000) (lf 123157516910646)) (node (lf 121506572230805) (lf 14832738501) (lf 1720444884026638398) (lf 138552827412566)) (node (lf 129205167038635) (lf 123709622509721) (lf 3391829) (lf 129205167038635))) (node (node (lf 13221666949) (lf 9224227824150620029082) (lf 1099008066820014244) (lf 105563585773596)) (node (lf 954848892909928580) (lf 1153027620231151792) (lf 2056419) (lf 12885549120)) (node (lf 4228112407) (lf 114912724066449) (lf 141304224686273) (lf 4228112407)) (node (lf 7449468971) (lf 53332555817045) (lf 3391859) (lf 7449468971))) (node (node (lf 13490069641) (lf 68723570810909) (lf 132507057873125) (lf 105564659515436)) (node (lf 2214797335) (lf 125908377182341) (lf 8523833435) (lf 1867971)) (node (lf 11476983971) (lf 14295916691) (lf 3244303) (lf 11476983971)) (node (lf 132504104607919) (lf 121510330736797) (lf 3539327) (lf 132504104607919))) (node (node (lf 5436088337) (lf 69823350956091) (lf 140203907735787) (lf 14227767348)) (node (lf 50031738724379) (lf 1695949) (lf 141304224768189) (lf 1867855)) (node (lf 819750800901554310) (lf 1761367) (lf 3359035) (lf 819750800901554310)) (node (lf 12550824083) (lf 123710025162911) (lf 1695751) (lf 12550824083)))) (node (node (node (lf 1597603) (lf 532535) (lf 1859683) (lf 10201194520)) (node (lf 46730922074117) (lf 140200551866543) (lf 811091) (lf 139650191573046)) (node (lf 121506572181645) (lf 14832738445) (lf 9445881521099734106302) (lf 138553498501216)) (node (lf 1053944579064422562) (lf 123709622395033) (lf 3359063) (lf 1053944579064422562))) (node (node (lf 188423) (lf 1548349) (lf 7449894983) (lf 10469629980)) (node (lf 100615582834835) (lf 1614019) (lf 1859763) (lf 123158187999296)) (node (lf 14966841503) (lf 132505178546321) (lf 3162371) (lf 14966841503)) (node (lf 12819243183) (lf 68725987057693) (lf 3219847) (lf 12819243183))) (node (node (lf 95118293049477) (lf 139101174472891) (lf 139104127639725) (lf 123156845821996)) (node (lf 119307280507029) (lf 927851487757353094) (lf 16980599003) (lf 17047249022)) (node (lf 11611185315) (lf 1531274456545771588) (lf 3490073) (lf 11611185315)) (node (lf 106114751766673) (lf 9298167940976811344028) (lf 11543085063) (lf 106114751766673))) (node (node (lf 14026940553) (lf 69823216705567) (lf 1080995317913600174) (lf 1966132)) (node (lf 102814874558611) (lf 1794255) (lf 141304224522429) (lf 16912449615)) (node (lf 96768164659336) (lf 122609976631495) (lf 3547567) (lf 96768164659336)) (node (lf 1499191) (lf 8265145767599913156766) (lf 14228185172) (lf 1499191)))) (node (node (node (lf 4630814725) (lf 532505) (lf 130307497681061) (lf 123155503644696)) (node (lf 117108257235091) (lf 1581121) (lf 2056437) (lf 13893058618)) (node (lf 990878240020267148) (lf 778319) (lf 9408965512754617893054) (lf 17047519358)) (node (lf 103915460010125) (lf 6376087579) (lf 3408225) (lf 103915460010125))) (node (node (lf 1630343) (lf 33539064438813) (lf 7181459499) (lf 123155772080156)) (node (lf 100615985488019) (lf 1613893) (lf 16980549845) (lf 139650862661696)) (node (lf 53328528777233) (lf 8855446076609906966672) (lf 3326211) (lf 53328528777233)) (node (lf 12819226791) (lf 139103053766869) (lf 3441021) (lf 12819226791))) (node (node (lf 1187975) (lf 106115557073053) (lf 139104396091565) (lf 12214255668)) (node (lf 972861642219094152) (lf 972891882211819716) (lf 17114816699) (lf 14362935382)) (node (lf 15369347237) (lf 119311307530437) (lf 3178789) (lf 15369347237)) (node (lf 16174686353) (lf 1826911) (lf 12214255623) (lf 16174686353))) (node (node (lf 1812127763) (lf 106115691405495) (lf 141303419347153) (lf 105565330604086)) (node (lf 837756402579759250) (lf 1925339) (lf 9445872513900345000124) (lf 123159530176596)) (node (lf 11812520072) (lf 8191327264458147414166) (lf 3162443) (lf 11812520072)) (node (lf 100617327796375) (lf 1585320401457348688) (lf 1966087) (lf 100617327796375))))) (node (node (node (node (lf 1204357) (lf 1107989974220161190) (lf 141302345474265) (lf 94568200896536)) (node (lf 10403111059) (lf 106115691372703) (lf 1085498367919390896) (lf 13893025846)) (node (lf 51131384569877) (lf 14027432133) (lf 1720444884832075870) (lf 123159664394326)) (node (lf 58827831877675) (lf 119311441764553) (lf 3211601) (lf 58827831877675))) (node (node (lf 11074117765) (lf 105015911211163) (lf 1062975421309026468) (lf 10469408796)) (node (lf 117108525670533) (lf 141300197728433) (lf 2023651) (lf 12885450816)) (node (lf 6375612447) (lf 1958095) (lf 141304358904001) (lf 6375612447)) (node (lf 8707655931444491223180) (lf 14967070875) (lf 3285391) (lf 8707655931444491223180))) (node (node (lf 13490004101) (lf 68723839311901) (lf 1941613) (lf 11543150636)) (node (lf 1253401) (lf 117111478853765) (lf 2056315) (lf 14228676692)) (node (lf 11208532131) (lf 102157552558725185994768402) (lf 3178761) (lf 11208532131)) (node (lf 106114751783085) (lf 123709890863261) (lf 3408255) (lf 106114751783085))) (node (node (lf 1433759) (lf 1135012671898730652) (lf 9298226494919463764140) (lf 1638452)) (node (lf 1269787) (lf 972891882211803272) (lf 1711436586065559612) (lf 17047289982)) (node (lf 12282290339) (lf 9002984002601856041108) (lf 3424565) (lf 12282290339)) (node (lf 12282388643) (lf 140202833862875) (lf 1105987) (lf 12282388643)))) (node (node (node (lf 1335431) (lf 4362526773) (lf 1153045214564942032) (lf 105563317338136)) (node (lf 46732801122323) (lf 105015911309487) (lf 1007715) (lf 15302311990)) (node (lf 121506572230797) (lf 15906480325) (lf 141304358887615) (lf 139652339056726)) (node (lf 837765199746654370) (lf 119311441666201) (lf 3424597) (lf 837765199746654370))) (node (node (lf 13221798021) (lf 9224227824150619963546) (lf 909411) (lf 10469531676)) (node (lf 1237015) (lf 140750441922736) (lf 2056403) (lf 13893107776)) (node (lf 10671579287) (lf 132506252353741) (lf 141304224555201) (lf 10671579287)) (node (lf 7449600047) (lf 68725987057755) (lf 3252619) (lf 7449600047))) (node (node (lf 13490135177) (lf 68723570745373) (lf 139104396091627) (lf 13087637548)) (node (lf 2214797333) (lf 7822338331541218279556) (lf 8523833403) (lf 1966147)) (node (lf 8338730055520019054755) (lf 14698602707) (lf 3260687) (lf 8338730055520019054755)) (node (lf 12953460909) (lf 139103053652125) (lf 10200743943) (lf 12953460909))) (node (node (lf 9731940489) (lf 69823350956087) (lf 132507192090799) (lf 14362001460)) (node (lf 10404368998033204142098) (lf 1679555) (lf 139105067180221) (lf 1867983)) (node (lf 11879637157) (lf 1540282755446358086) (lf 3522875) (lf 11879637157)) (node (lf 3557187605) (lf 140202833862815) (lf 1105999) (lf 3557187605)))) (node (node (node (lf 873787397950718084) (lf 450585) (lf 811043) (lf 13892780056)) (node (lf 46732801187861) (lf 140200551833775) (lf 679987) (lf 105565599039546)) (node (lf 121508719730837) (lf 15906480269) (lf 9445881521099733975230) (lf 139653010145376)) (node (lf 1417261) (lf 1008925627905638600) (lf 3408215) (lf 1417261))) (node (node (lf 1122439) (lf 33539064504365) (lf 1612349146315407398) (lf 13892812828)) (node (lf 100615985504407) (lf 1630403) (lf 1728691) (lf 15302393920)) (node (lf 999903581552459926) (lf 132506252353681) (lf 3195139) (lf 999903581552459926)) (node (lf 16040468655) (lf 68725718556701) (lf 3375485) (lf 16040468655))) (node (node (lf 918820095555379332) (lf 103916399599773) (lf 139104396091621) (lf 16107536428)) (node (lf 119307280507017) (lf 963883583311200390) (lf 16980598971) (lf 1638479)) (node (lf 15369281699) (lf 1531274456545771540) (lf 3195163) (lf 15369281699)) (node (lf 132504104607917) (lf 9298167940976811278492) (lf 11543830572) (lf 132504104607917))) (node (node (lf 14027202705) (lf 69823216672815) (lf 1144045712696787118) (lf 16912449588)) (node (lf 102815008776339) (lf 1925327) (lf 139104127525053) (lf 17046683727)) (node (lf 11812520100) (lf 135804653068487) (lf 3178821) (lf 11812520100)) (node (lf 3691405335) (lf 9371954918371161129118) (lf 14362402902) (lf 3691405335)))) (node (node (node (lf 10000343173) (lf 1531963) (lf 125909316706469) (lf 15302066200)) (node (lf 117108525670547) (lf 4362592289) (lf 2007267) (lf 116560715481146)) (node (lf 990895282651873428) (lf 909391) (lf 141304359002353) (lf 16913399932)) (node (lf 130303739076749) (lf 14967087323) (lf 3440993) (lf 130303739076749))) (node (node (lf 1188959098322862084) (lf 68723570860077) (lf 16040960235) (lf 15302098972)) (node (lf 118209782145171) (lf 46734412128261) (lf 16443547861) (lf 1638595)) (node (lf 53330676293661) (lf 1728595) (lf 3350935) (lf 53330676293661)) (node (lf 16040452263) (lf 121510733455517) (lf 3506557) (lf 16040452263))) (node (node (lf 1302673) (lf 139101174472877) (lf 139104127590605) (lf 12482723892)) (node (lf 118757524684948) (lf 7969930299079227113608) (lf 16846250171) (lf 15034024032)) (node (lf 15369281669) (lf 121510599237781) (lf 3195179) (lf 15369281669)) (node (lf 132504104607889) (lf 69825498701915) (lf 12214919222) (lf 132504104607889))) (node (node (lf 10134659219) (lf 106115691405487) (lf 141303419347121) (lf 12214362166)) (node (lf 981871590655615122) (lf 1053962173398220994) (lf 9445872513899808129212) (lf 15302557780)) (node (lf 11812503688) (lf 9076798002144061571222) (lf 3195211) (lf 11812503688)) (node (lf 105015642742935) (lf 1585320401457348640) (lf 1966215) (lf 105015642742935))))))
set_option maxRecDepth 524288 in
private def p2475730 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5c0a58754841b130c0ee81cb00d20a6405b820d041205cc3a780a101b51196271835307aa11942b3c52703b60ac408b8567100f00e401b80da8acf149c0ed8805055e0a241458566900b0c9c190848a88cb149c23248038422182a216c02304361adc293842d08cb076c108860b05120aba216c4e30a4e065c2fd86ef1006084434740238d72086c0118620884f10b424f842680471c64108869109c60d4c1ea819708ca203414484c3100a201c24f84b50836082401c80bb016a005c050842d00462022402c4e306a620341ea880b0412081c01c80b5028e2012406c2ef05f20f42405c80b0072057c3a7480b841a00ec3a780a10042036a403c4e306a6065c2328807061a109a403c21109c60d4c0cb846507a20bf417a84db073e1094251849b100e1a42404c2c9072e0392403c289040e14740df847488cb0c4c23282fd07a120160af801687b7084434643d587b60bc41ea48038512130c2b8880302d201a405b8209055e0aac0f2817304d2045c06d48038986081c10684b1017602dc28b839f07e9200602787ff8176038a3fec5e100d11fee20c84768b0f05540c581a28afb0774026817c8af30a6414b806903ba012406d81ff02f915de0f0823b03e50ebe10d817f009e183a175c5790aee16d42d985870afa0cac175806d075e0ffa3fcc4c90a151fde02981228feb084433e40c581c6039403f80c48fe7013c0be47f1823e046c1d0831507a11fbe22d84f88fdb0e041c1834f07ed1fae18a80568fd3132c3f1c3b509cd1ef62c182ea8f4f1dec3de84e68943137c116436b84761e321b1c36309420daa3cec04f01ca1e84050809b002d1dee1d883568e6f12441ab44e989d21be63de8356838f07540e380688aab1dec2aa449d8a96016a165c4d105960c5e3f186248597134437c84d30daa0c5c38287370f4e19e438e82cb093a084434a449d895e12741b083690c061b54052809d002e12c425280d50f391f9e13582ae8fcb1af410c86788fc7086c33c47e1826204022a1c0bb07010c5e2688679062e150c3874729817608222a1c4d10df2180c36a84d5096212bc25282110436086434a86250d7a02ec3bc8209050e01a402480e3071a0e3c1fb82d50709140e10d8624862f0c5c26887210a5a1f7a18bc4d10daa1be43d384d30a06022c04b86450e521f7c13084ff062e048a281c4d10daa1be43d3850308b61c82281c4d10e3a134426b86a5093a134c36a86f90f4e140c1a087e1057a150c1ac47e1895a127421145038df21b5411a8239046e191432d872908c2140a3efc2190d79150e26b84d10d4a078436a86f90f4e12b424e85910a8615a40f981510e3a1f7622f84248fb7059c10347d9837205340ca47d7859210a23bac0bf018201a40ee817702be1dd23eac0bb04151f4e26483e10762142c3d284e68fa317142ca422d83ca09f4116457183b20aba0b0c54f0b4e15c20acc16102b2005a3e7c46d089e120a3e6c1cb00d11f2e22687c98832108a3e3c045058e0b8a3e2c1df039a01a239ec1e1047607cc39e84e48f870d041b847c1899e08823dfc1bf036e05f23dec5bd0f7716c42c747ad839e1eb227fc4ff093a140a3dcc039016a02dc00b806902ce05540e2817483330664224844b05d51ede0e482a90f6b06f40be47b3898608223d8c09d01b51ebe35b84570d711d3e0f3874e8f5b05540ba478384fe1e0a3d5c3e10a151ea60b4828f04091e9e26984d505fd1e963a985b68f470a2c14680688f4305f40a3817e8f3f09f4104479d82ce082a122c16900d1090e12182450cb11e6e0e9815d02fd1d263a481f283d707b40f580168f33055c0bd479788ae10923cac30f061a13e23c9c4d109f11e4626e82328f1f059c00b478d8996139a3c5c4bf058a10a23c4c16703ce082a3c3c017056a0adc17146c585da1b14190832305a60b823c2c1a3034a0c5c02b4783850201a23bcc1690ef20a143c0c4ab04191dfe00b877d82ce079c102477b8b4616fa3bcc285040915660e4816902f915162a285588eef0724034477582ae005a3b9c17f02fa051c0b14765897e12cc20d876506cd1dc622c81d7066214c4246476f8b6a155a3b6c76d039e074c35c476d8c9a076c32b476b87260274070476987660d6a363c6c7002d1d9e19882e48ecb027400b476386820d623b0c6990bc2005a3afc39501c51d760ed817c8eb704c407f457f80b60bac2a585b50afd0d76259835d085116862d185a08eb30ffc2dc85bb0b391d5e1a483808eab02d410447538b8a170a061c12f010e030a3a8c3e107fd052e0a5874f83d2005a3a6c3c707760bfa3a5c5450ad51d260d585688e8f1aac3a2c2190ccd1d0e1db84e68aa305440bf45478b56126201fc05b007e15242d985468a7f016c29f85508e830ed41ff473f829a05b22b3c28d03b601a402485668e7b15042de41ab8a8616420a4c1ab035205240ca472f8b7616e229dc72f0a751cee0ee817f00ea123239cc00300b614dc2da854a8a77145c39c86668a73000c29d85388e73086410886ab05121a0a39bc3bd07960bfa39ac2110d0516362dd858c8b03000c17585390b5e1602399c2fd07b1159e0be817f028e05b22a0c5410acd1cc619b81dd09151cbe26186830422199a396c4d909b60bfa395c2fb002d1ca61e083cf05fd1c9e16283608e4b0854109c2190cb9083e10782130c11) (q (ReplayFast.packedGroup 6 0x58402d422f8b4e153a0eac1cf03aa138c1a983d504ba1d54271835305d21e8c29982b083ab138c1a983d504ba203402e806103aa012c029807906120f441d1811b0136028400b822982aa1eb439f81a2810f021c16041eb845e12c41144087809e0d4c0f5808685d30bb417a83d0810f138c40683d503b605f40bf87a100760ba43db82a904621e6c0ad86c5002e026c06d8133010e01a4029811a85d3097411841eb83d608c216cc0b906e507ae0f5804f0583084410d860a83d7138c1a9853103ae07ac3b882c105a7056c0bf42c186621234189835305820e2c16982d905c10b4e15a82d285b30adc01e82d6858302e416982e68463084432441f18d321d3431541eb85da0bd40f5810307b107ae0eb863704ba0ac20e1c46d08a212220ccc055021e07ac118414b80a61462011c21b0046201c16c87f50436008c40382d90756183c35e86ab009e092c26484e70b7a16c42c785b90b7616742db85c50b8616ac2f286af0d5a1a9c35481ef0296131435982d706820d5c24c835501320af417582e106621ad20a5c3ab0046086c40382d90d7a092c26484e70b7a16c42c781ef0c1e1aac2e085750ac616dc2e285c30b5616441ab83550132023c0f886b709921264355860f0d5a1a9c35485e30496131c1358417000614f42b9857b0b060b0417483050332070c0a54591809e0d0440186b2898f142c28483dd085e126419f83410d660e3c05d837e85b30b642c884c68b2b0d041ab4591849602be0ed83ab0992139c2de85b10b1e17042ba856b0b6e17142ca835309c608440f786d90c2617ac35f868306f6012402180c50e9e0abc15482450a6213141ea86df0dba0e5c057437b8d7e17ac3d0817f02a20dec37041ef892e07bc1ab40af822e037c1f080af0f850dee0af81f3002e022c1bd44c785b21b9a122c209040e02dc122437b816a036a16cc24b098e189416c83310a620eac26484e70b6e17142e181db091611a43f3850885b30eac12584c70c4a132427385b90b7616742db85c50b86165430b85d10c220d4c27183d50c3a084430581db0b220b6430f8399098a1e741bd87748f3b030414382a9022204da3bac1db07aa01a42be804d066a20440b381fb02fe01e40ff815f0232045408780170fe2022216cc61d0c2e1744312861106a6187c16c861b06820f84283843306dd0b6616c877486f70a14407855885b31314184833507a20e841bf837b01820b642ac80688eeb13140ed83d50f3a0f441d0837f0182204414281ff0ee920461548119101e156403c8068901f013402380690e9e202e0b482068f3b076c179830d06260b9c2138487008e05c423b874f050a081a2c8c3ab07ba0e7c28383fd07a211a41948313090d131e125810c86e7122c2468313087e0bfa086c353021a0dca220c27d04d10dce10884e306e60f54406804f03b605f43d0817f00761e741c7868b0e12057c00b80b50873026c06d4373872a14c41988411064a0e7c0ed82af0916123409a8313087e0fe422082fe821b013c08642eb89920f8428383fd08720c0417582c0821b0d0410884e306a60eac1b9875f01b60f540458117021a0d5c2c885a30b7e139c1b584c709921a94116869486e70eac1b94809805602b21b9c1db0f4205fc05783410422202c26484e70b6e17142ca880906e5202e01c86d50d2a02d400b815f0e3920261a084c909ce16dc2de85c50b6216ac2c7835703de10c424c48078046086c12583ab0c421c8426484e70b6e16f42e285b10b2a16ac2c786e3009e201c385834106ae022c0f7849908620dcc05780da900f013c108869110070e3c3ff478f81760e3c3bbc04f01c50b76186830905b91cce02780e48af300e401b875e8883013c3af80bb10110316143828500d102e615a82b705b9008e011821b032e138c05c84c3018a1104308860f0ba2185c14485790a2e137439683c704d20aaa2bcc3ef055e159e0ec87768883159c1448571055e076c0e484410806100439944418986119428b8327088211d22b3c1970d721aa435785e50a36130c1d5833b080a10042b381dd0a320c5439685170a2611b417f83bb00b2009401380db03fe05d22b3c4c3085a119428b8471096201a405b82088a37130c02480430e9e10b41048207016a1e3a216c297053201a219dc5e50d5e1aa426180e501c6022c05780bb016e1acc1a083570b1617142ca837107ba104419b832f00d21cb414b8516818b149429486b88173008c05c85290fe902e628d802304360d4c2b388030fea100c202819709c602e40cb84e30fea15e419d805f0092031219dc309064210b419d87a30392013c15580e5022e201a05cc40501720764024857105620394141811704d102e61848321085a0cec0e4804f0ebe00e405c80688acf086c4018023032e1fd42b381d903921ccc1ca873490130844340480788ca0ebc23a47558422177a399c411064a0fbc0348579807200dc071456789c60abc158828304d2046428c842d04221a1a28dc0230436065c27185250fea076c40182af05620a0c2b382688a33012403c44658a36129428c442d855e0ac4141828b051a09a40348117100d0ebe1798732841b126c289402384360d4c27183d5101a008c21684650c1e1fd42f286af041a130c2f286af02960a5c14c857900d2028404d80490f42005a0a5c5e50d56013c1d787a102be) (ReplayFast.packedGroup 6 0x1a1c31480690d2a09341db80970092132427385c10b7a15d42d8856b0b1e014e0f7855103e50146117805a80470b4c000835304ba008c10d82c10552185c02880528157130c26e851c8103058413d405384ba0a1414380c500a60484091808101560404004802b05fa031a001c5370005031e0ca81a280a3097407a878280470b4c12e81970002031c10882b1055209ac01183210bda1b04343814b00a21bac29886f28047097415482b109c6008c07380c5050a0a1c02987f70242026c050810105e20bf417c8149002e0434298846302b2068c0a6818a821b014c14484e30a6611f428c40e789c6008c12e82a904d60ac410881970bba19fc33d80510d1a14c434840518476132c0f083b106d616dc2e085bd0b8a15d42d8856d0ad6163c111822101ce0434045811e80470974154821104fa1e0c34080530fee0144011809b0142053a0c5c0490f5906262ba856e82a717142b6414f8a32161c0ae82b108fa0c2c00b82fb08c5050e20d814e825702fc10440f580a6008c0918121005603d405541178176036a086c3b10aee1dec1ad8143068a007400181530a6a16cc2ae40af871e1aaa043c5c50a8d0156209840f071a0fe2028c25700a61fdc0d4809b0142062a011c2570242089c0d140198086038a000c023010e0064326876d0002138c1a983d500a214c432b40518002138c15784410561000608b80550756040c00086530bae193c0ec81c900a201a404d80a1016e1dfa02ac11700aa0eac0818001055208d432b80c70a4e196c08680ae80ab015408bc21b0c0d01561d5810300020abc15581170c9e175c329805183b2072403480b701b6010c0b9874f0409000632985d70ca21754135828904fa031432d864b00d613240f0823b06d616dc2e2856d0b861f0411185090ff210ec0d6812b073a016c2a585b50aae157c07780010311006604380550032073c028418d898a0304104405180a2063415784e306a60f5429881a0833f14a4157418d84fa0a2413584e306a60bd41d783d503e216dc2e285c30a0613242848469031a067c0d0c21b0c41067e2988730831b031405cc21b0ba10146271835305ea0f540c682af0812101c157853106a60144371804f01721d7c173817f005e1ee2028c0490a32038c0728051016a02b20c6c35309c6066417a818d018906660068039000a00dc05680da831b09f4114828909c60d4c17a83af07aa01240ea811103e217042ba856b0d4207841bd4111850a0a2429883370562146423b81a10911043e10d860e8033043c00c402588e2122200cc21b0c1e0eac04380550c5a093404b81990032179435484e306a60bd41d78111048a07940f3874f04ce056c021817502d207f40ca80db004a068a088c4e306a601541ea82f5075e063408841998986131435e86b3099206061a081158df2139a088c6b90092018423b81108033043c10d860f022a1a5c26581e109c60154133826b0c5a025c12685e50d4e178c1a982f5010e008c1d58199085a1af41b585b70b8217142ba856d0b8615ac11082230a1215dc0c08143087606b4075815103121e142b080190a71066608a806100be0a6c0c6c6b909c60d4c02a83d5010e01241d5852506760e54355411584d60154316824d0bca138c1a982f507aa021c1d58293051e0a4435e80690992139c2db85c50b86142410d860f08d2012435c8111866e01e4088819f02fd015604382e900aa073c08a411b81760cca08cc69d0ff9045612e82a904ba0eac135821b056214c4204840702960784265823b06d616dc2e2856d0446088407381810236014c08a811901ca00dc37980c48237132c08d81a90346022c22381510e79052e13e869d0bc218340a580c48233185c2e880c480ab0154087c0230ed9015635c82e90436183c02a81170d560e543994055810e0ba435786a90e9a086c3078055031a1a5c26583c707560dac2db85c50b86043c35e84c30a4a0df2087c6af0d521d3422885e5022211a4221846f0a0e06a41ee8053021e01a405b813682231214204848680ab1ae413586af0d521d342f283ab08a2070c35e84c900aa08d412b81190222045c27386970b6e07842e2856d0b860884284818108d2069c0aa815b0455015626486af0d521d342f283ab03321a5c0f0823b06d616dc2e2856d0b86088c110850901ce060423481a9034a045402a815504571d3c00b80b5011212cc2578444831b079412b84df031a08aa1bec72d08da14520e1c525038610b2174c2d3039e0b4c04382e9006e00ec0be42e984ba0aa4271835304360df412e82e905120a140628053056214cc1c1807907161834312823b009a02ba1c5c4e306a60ba428c80c487070c2423e83d105fa05221bec25d04fa0aa21b9c0a10086036a0c5c18b002d0b4e35c821b0c1e1aac027879b0d6d08c622c84268453093411d862a83870cdc0e141998e9a063426f81a904ae0662043c0870e69050602d81410a9216cc2ad41bd88b20574213408780461fd404382c104620d4c1ca82110af21a040e7804f01ca1d7c03f81bd05a602b20dec04f039e097408a80a10552005c11481bd0f590cce1be84a9070507c61d5836b03e21a9412683058992139a17ac2ed05ea0f620eac3950666012c03c805300a21d7c072807f0159021e160802304621fd40e780230fea021c271835303aa0f5412e82a882c3))) (q (ReplayFast.packedGroup 6 0x156e1cf810c85eb126c25382f48aaf0b141b3455588aa13ea2a8c4a7093610922a7c1d9098d153613e81e5040d152e16287c88a93029c04f82b688130aac20480c4831b03140c68068851f07940b4828f040d01060ec804102fd151e10d82170cb915061a880bf070904ce1058133040d083e107860e8a7b1324283443f891a10fc2454539807200ec105453783ce1f6a29ac04705920b8228dc4470845128628d811483d707ac33b82370cb107ae11d823f0c8d04be0f2827d04a60824103816902ce14d40e781d900d207ac09784a103210fde023838182be05fa067c13f07660e02065c3e10195033604983b70229032e1a080cb019e03341fb877a81970ec41ff859b0b3a1f442c687c30196165229ac2530551146e24b80f503e50fde1fb87c28a070a2c238851487030e041ff41f987c21f443a987c303f21eaa107c20f0c1513860f480c509c201a2068c55501a110fe21f809889c302f410444df809e05fa263c04d02fd03d62b48541035616f407a44b383ce08ba257c17700e605ea24cc0970122186223ec3b508a111de26487e2840b1e041024475817613141c4875688e702dc071446f8976108a04ac2890555000e0468095000511a6254836688c70d041d887a688a31d64273401f803e00ac0bd441782761d021c0c4170b390cce19983810fda12dc09a818c829f053c211444186820dba21dc48d090606dc0ac414f805e053a20bc58d06ad10260ec82b0880f0ecc1fcc34106ae0dbc1fbc58d0b2d0b36166802b084d0eae1c983668373024c1db86f9075505360dc814d03210fd60ee87cc87e707943cf43d9805a04421eac1e703d207c21e3c4bf058a10a424f84b306cd0ebe2398514875b0f84283437181260edc1d683aa81930ec41a083e10ef60dc406483fe875b16f43dd835a8757132c120874283af075c00043a385121eca1cec3dd0a150e2e25d845709f10a061be828087071174230837a86fb115c22f837b8de600540058013002d0a0638c86ef08b60054005828086d719d422b867286b30eb41ff4347845607bc25c430386ae0c0c1ac41278a5e14b43894125824a049c2854345863e0c742834275899e0f8c13a41c784be071a1a1c26b05510cf61a183ad06ad09d613a850a838f0ac41558287038d0bee35782fa8677117c22982ff8cd60bfa19cc687002a002c00982ba8657133c3d54325836e048218cc3df07c615fa17cc6530cae116c00582f88503004c140430b868a0d5a17fc0150026002c15b42fb802a004c00582b885f3004c00a827a8307060c39c42f588521094187814e84a309f412882ef839e0aa2175c1e505261e42174c4bf0e4d03ee27080fb045907b6189830f06d101e60208078816707b41a680b301ee02220f5c78300d203cc0f542d989961cf200bc5ff002d0b4e2fc82d285a3180416842cf8ba20b3a15dc5df05750ae62f282b8856f176c15b42d78bea1b1a15ac5f705690ace2e982b2850317ec140427f8c0609fa13dc5d704f5099e2f5826685ab17c416a42578bde095a117c03d045d048e01d812281870c8c06140538646014a16ac5e905fd005600a82fe8017002c17f401380260bfa00bc6d1002d0b4e365801685a31b4c00b42cf8c22005a15dc681002d0ae63548016856f199400b42b58d92005a159c631002d0a06366801684ff1b5400b427b8c9e005a133c6bf002d095e361801684630be400b422f856e005a115c2b9002d089e177801683e30ad400b41ef8576005a0b6c5af02d9000e2da800280b716cc02d41c38b76070a0eac5a30b3107262d485a4838716b424c416d8b1205b202dc54900b506a62a6805a834b201416c403f85761d92019c033007d068e1c987c6833f147c3e7418b83ca1ea20b6c2b3068d058618c832a816300d40584159864e1fea055c2930155053e15a82ce82970c8419c414986420cf2091c1b90e7d04861938474823f00ec0b64117864a0fda088c2b505a1043619283f881cf0c941fa40c7864a0fca061c2b705ad0266193847680a70adc16a40238072030a000c2d30002008c063805280ab0a2429382ae80a7086c02a83b7012e014c306836b0b8216f42ba85b10ad6163c2bb835b02a20af430f82310c41014e114809900a60a2415785270219014e114809901ce132427385c10b7a15d42d8856b0b1e07bc1ad81f3057a0544088823100a6013c37141118b7a16c42c785c10aea15ac0f781f30dde05441ab8341067e014c0bb8049008605a408880690e121b343a7818c822303140ff8201064a0c8c1c286e8821b0264350836b0b8216f42ba85b10ad6163c02986f30da2146a07ac73709cd039e352836b0b8216f42ba85b10ad6163c2bb835b02a20af438e842708b21c8204cc211058219ec1b585c10b7a15d42d8856b0b1e014c027868280ab086c10882290c56181431481e10996039c1b585b70b7216f42e285bb0b6216ac2e1859d0b1e03d4322810d0116026432086370c6a18bc31880550c7a044408b863b098a02ec10480db00861d3a08bc34109320bac1aa41118c6e09ac06287d30092045c31d410d86d616f42d8858f0b8215d42b5857706b6054415e863f084e116432040f585120abc293864081cf18dc1d8863d0c8201560738531055e0a1c0628111066e0bf402a40e78512067a063c02305a6094410882a904fa09fc14082830582) (q (ReplayFast.packedGroup 6 0x78c0c287c0829f053c2124449801a0014167431d889611243de430f88320c72014c02902220c3c0d3403f858a1e2c01f83c6858f02941634129805e07c2058c753035d01f622d80b0806b04a403e80348b1f002c00a83468a73130c29c4587849a16421a1c4bd0685055600781548abf149c2af40bd83d202f2230c26308c11606026840686bb12fc1ae4351898a0d42014c3110051117626287d484b3117412c45738026002c2b94051843a0142078c3f5098e05a40bb40bd817a03c404444c787ea131c03440518e4a086429e80510cce0e5402787ff009e01441ca82190bb6030c2c087670e3115f604d85a88aaf129c222453d84321822280c4bb0ce50146282829d0a0100d601a805086ff1164246435186a202fc1bf4501843a043c0578608821f0864057810e82db05b40434461879e11842804333899a0f7c285403f814a00fa185c3b70c79084e109830b04221982185c2150427084c33e40af8616198410a80ae8617084405742bb82be0aea057c0af0cba02bc2c742bb82ae0aea047c08f061500a60148110815f1f94057829e86331dac052822e815f0c64057833301861aac2f285810d6d0cce05784c501760ccc3bb805286ab01240724327809e0d5218cc319098a030c05783270e8a013c2598355858a0b8a193c3270632131406180af06aa1d1402782e30aea0b242be85a4864f0c6426280c3015e1d14027853d0432176c33982e30aea0c9a18cc319015e1d142ab80c309661606027857505c60b243c3857d816a038a2abc0af10010c6601c803b00c601942b38319053514f605a809b01c1143610c8674880f0cd4172433381760cca1b1c4bf0aad0d661ef8358838b12dc1b18542815f02bc33c80af0fbd05560aa8175038a074403443f9812e101a1aac6730b0e1bfa194c07d0b0102be057829f8b561ad2067c0a101360b4a057c0cf053e0f8405786b2853f033c14f80bb016a02dc06b83550bca0d4c1cb86b90d6e0fd42ba83f705710a7e0678661053e18b405780c306aa1acc2f283530766025c1a0839707f20d5c027858b0b261eec3a9874b0b3e0ff419484330d720b8435b83ad0a7a1434164879b09261aec13583d50c9a1ebc10482490aa210e60a881f2853f033c14f83558d620e4c355429f819e0d4c0578397009e1adc2ba837308720ae2123c457090d033e0678745072604fe10c866c819f033c3a2838f009e091c2be8039016a02dc09f42478b62135c10c8677048e016a067c0cf016e02d401c8745009e04fe10c86730cea15d41fa83f7056d033e0678745071e16e42d8813f053e16c41a083e10432126c253862707660ffc2ce858d06aa0af4339836b084504fe2d9813f09ad16ce1a083e10b6a16ca2dcc7450afb013c06d809b014216942ba84b3843219ca1cec57d0ce909b60068005001e1692067c745071e033c0f2839d0b620f841a084d7027e08641d983ff0cbe09b42da439d83ce07a4027839d01b512462b384b30409033e1c7804f0416059c24885b107c20d0406d808b019e135a2d9c5b307fd16d62cd87d10ea60dbc219850c8923036c04d839d8142169219fc33f09220e741c245b38766135e10c862684b3135c12c45b1843219ba2a6c0370a9916be22d82fe8b5b0ecc04b85948b57086433845a981420ada220c3e10881165e05185968b4f045c1c245a584320ada2d1c4d709f5161e384863f07c2161a2ccc09b01420b4215ac09b01420ad22cbc09b01420b5a2c8c4c908f9161e1a085868b1f086433e4589843608643074587812e033a2c2c2190d65160e1e585788aff00b42144579801600542bc457b83be12322bcc013059d096612c84fa8aef120c03b84848a7314e421682448aeb059c3cc454d809601a204ac523012904be097803b0a9912ce0b4806886c707a425942c7858e0d8a2b9c01504cd159e01c803b04090ba61a482e885db0bb42b3455f85da157a097c2ed025d138617684e0831b0bb40c6440985da1022199c2ed06650fd617683f4838f0bb40e3400b85da002a009c2ed002500561768014818b0bb4062442d85da10b22b7c2ed0f450916176824488ff0bb43e243d985da1e0a034c2ed00d10d9632d824b0e45090e12186bb049619321a1c36106ca1e541ec42e9870e0ba2193c2c903e10c660f2820a820f073c0004105820e04141ff42bf857e0c62190c3e1019d0bb637982ed06420c9c1a1848688cf02d410543438cd6076c2bb4323898a1ca217bc3430f550bb637982ed08b21bba176c6f30ade15cc17b82ed0a5a119c335847f06460c8410d86170db2013c17084210436185c0bf804f0db115be379856f0aea1aba2bbc2190d5d15d60ed88048ae71abc2b7c2190cd515b61e484fc8ad719d410886908ac719dc10886928ac313243d5408d811a0c2a283c1db055106be28581af0a0d157e15882ab03be1e8a2aec52d0aa7076c158431d889a1092058c44f06710146028855301610c061db818082c312f41de84f8825b012406d405b8762132427385b70ea60eb43e8834107c216f43dd83550b7e16843d581af0f8604b418f803507fe0ff4036830100b616140b04319863a0c62270c00d09c1090612087e88a9712fc2a545038a4e140a2a1c4c50a85150625d879685f30e0c17c4455898a15021c1c45507050df6229837c8167027405940c3807a030a029c03d00a5) (ReplayFast.packedGroup 6 0x33a1f3c40b019d0cc619880ce8793100c06743c587da033a1e1c3ef019d0e461f480ce86cf0f9c067435f87d6033a197c32f019d0d1e1e280ce868b1494067431f8792033a18dc401019d0c2e29880ce855b0e4406742578786033a120c52b019d078e29080ce83bf14a4067410f8a3e14ac08741c984aa15720b2c1db055902be05786f70422086434286ad0b521bc2057c1650dda123c20a81c90436084410c86150d0a1ab437883450b8e1cbc29681db0a621bd41c08383019e095c0ef82a904fa0a1c34d80af048218d20efc1db07020e0c12b81e9016a14c4067852d0dea0d142e3872f046a0a8c18284e508ee08241d884470c6a126c25484230b2e16ac05741c982ca1bb4247821b0422086430a86850d5a072437a81e30b8e1cbc37881db07020e0c0ef8257046a1394223848d055e09f414380c5066e02bc2dd41c984321ab41088685043618540b286ed082a1bc42a0815908ae055c094846e82cb1bb4378831f0636086c10882190c2a1a1435681db0b520e0c37b838104ae05640f185c9039210dc0b287f30dad0a7e0ed87f284db126c23440af816a026c09685b500ba124414280ae819f0d1c18580cf053e1c440ae829d0ce2041c37e826d0dbd0c2e30e821b0ce101d60388075034e1f640bc4301837e047a169c7d9034d04560f48466819f19c4388865504221a341af83670e2e02bc20483470992092c36f8115050e1df4027878f0186033c06d8707064e18f404583010df90456108835f06ce1b7c34680af022a0b4a067c0cf01b5045632a821106be0d9c36f868d0e2e02bc20483470992092c008804f0ef21e3c3b5805d0e0e1bf409683410116033c1858114881302d405b87110dbe0b4e11d838307ee0b4a1b3c2110d1a1c4c10c85a90d6900fe16284bf009e00fc193815702be030c0c48349013a0d9a1e3c50300b90d7625f82c5078e0d741b44347868e19c21fac4530a9500e60c2803887c70aa427a82ae87b7031403243d58a5a1fba070c0e100a611d21a3c34704321ad21a3c3470e260f54108868d0dbe076c21f83d9818a0aba1eac5a907b5077e15582b103be03121afc21b0c390d1e10c86b5024e1c5219ec2a504760ca605b8204860702dc02e42ed847207ca16ac1d90a310ace11d82a883af086c33a4005800a075a14dc005081109ee00283d884db00142e14159800a0562094c0050251041e0028106807f001401f4245800a131a078c00501e108ee00282ec846f00142af418d800a0632118c00507a908ae00283f4844f00141a341c7800a071a0f8c00503e107be00281ee833300141184189800a1e1a0a2c0050e550466002822a81d700141134001800a0002062c005018902e6002842c80d300142b74065800a0912031c00508fd01760028068807b068433a403b842219d201cc23d01d500de1f1812507fd00c610d82b6803b13142a180bb071a169a007c3350b1d0036249849709d1001600282110bb500162ef806500ba087c00284c300c6003414d8566801b17fc01d80370eb900162ef800f000a00342ee823b00ba17742ed80b90bbe00ec00780050072003400e8235046e08e413d82b30416128c258826d08c213f42aa83c105a900762ee80b90bbe007413680390076081410584b10bb612f401b821b0ba2036c071835f09fa0a840be401d8bb6003c08c85df007200ec2ee805d040a082c25b84b1094602e4135800f001a001416b85db033200dc01c826101b6022c00e852f0ad9007626781e10bce17bc018800f000a0034169803d0bee0d041f087ab0b9a171c2e5874b031216340e181d503e61f04111833d0ec60c0c0a287c3003a10f4194403d8a0a018c01e8039070a045c1cf84fd04db14b42ff423b84fe0a242b340b980ba180413685e50bb611242ef803b0072081413582890c0608ec2fb8037007202e406d85d50bf21d7c2f545d5801e0014006805b0ac2165c15944498c02003c002800d0bc2003c006800508920b5c02e85db0476177c01e803b007217542e8820b040a12dc0e2826b05120e141c6860307ba0b4c3fc87a50b89175610d85da8893176c2ef803d001e11d408cc21b089101762ef806300ba019408c800f000a00342ea827d0bad17862d282b88bbb003c00680050baf09b415c45d58ace177a1ecc25505620aac0ec83d88383070404c45d38986134414485230a2d155612f85548b8b0ec43c6432787260c9a2e1c393007d16ee0ed85bb009e1e6c13482b08b77076c158826908b206f41bf815d060e1cec0a5438180860e021c1c1670705056629681db08ae121425d80b50ef20154157809902b20314179812d0b2202740a745b98a3e1e4a2d1c7bb0b4516d605a81e9025a14e2058c4c9060a02c42db438988b209a218cc52d09f503860278389098a02ec23a8789063203820c1c3a70fc101060af804081d7133c11187c101d203ac0c145618ac209342e3872f08ed0ebe26c83ae8b67151c160860880e701cc21fc061066a10fa2d1c59f0ea1160e12a85a284430ef42c141ad84e608840d685088b63183c10d86608b57018c05e81f08b53076c02a419183220baa2cec2c3089504ae0f4812a8707055c0bb42f987060be422786568a03140433b4591866a1232140c37d0502113c38c458f809a0b82225c2d50026163a221c3a70eb50536221814c83c70d1426486f4830b)))) (q (q (ReplayFast.packedGroup 6 0x2ce0148171009203141024029816600a43c786e2805302cc014870a816702cc0ed817e80cb0cfc1ab402981f602cc014829b00ca021c06b82a102fd016602c831503a9035e15781db0dc502ce06b8029009205cc1ec4087809e0e54071406581f6035c0b38029053608d403280b3009e038c06d839302220abc0ed87210e020d0402d871f01a609ec32086750d42021c2d641118a9e0312059c36d01f602cc08880c500920e5c071411181f6035c0148571055e12440b9839708e502ce05980d681f7035c0b4802901f5035e014829b02ea08ec1508328816700a40b481670166035c02180db01f702dc0ff857100b9035e01482670dc602d40ed812d07b1034e130859880cb00a41b58539051215c2014c02901ae05a406c8065016e034c11d817e80cb00a406b816901b2059c1b580e30032013c02480c500ca099c04e82f50dc103661aa830301bd035e19e8176805300a406b80d8802f026c00b40d781ae0ab41ca830b06d608ec0ec833d054a02dc032817301b6129c24d87190afe0bd206bc36b01ae03ec11d81d9067a02dc0c6816702e6036c059839681f700a406cc2a9018a01240bf40d781ae076c26f40d78f1e0e4c027802906d6137c11d81d9054a02dc1ed853900ca036c253849b0e160fec045829d0e321c8418c870104de10a41a080fb057a05943b18087899e07842c581f7010d00a615384df06d60a8c19182a700520d4c1cb83650dc500a6153802901ae05fa014c1f106d60a8c19182a701b200a41cb80f986ca049c1b7402985461df401480b3814a02741334029855a0a8c102836b041212a424d877d0ef20a9c06d812d0086099c01480898a5a1c62014c05d016610b4134808906d2044401482f303290226216805d01121fac17982d281b30a8c1b582090952126c3be877903e20c8c15384f306de0d941cb817f0086012406c805d03da04441b48267011310b404480f907ad07c615182a706d605dc1c1817f070205a402480d701b2017403284a7093612a417a8551085213cc0f885ab06de02cc1c443ff873e039a1b7c3a307f60ab436d436b86d60dbc0bf437d805a08c21b7c23b06d602dc06d84a3096a0dbc016842903b61c621b7c1db03ce07a400b436b83d2079c0218327809e099a0bac17500920f62178c34d023109e61db864084cb065c1324277868e0ee41bd426f897602bc1be8425084e154425a84190b3a1b8a0fcc3ef07da0cc41cd41d585e20cbc1f7813502190726108862683870e543994105839219dc2ec81d50992070c13b827904de0f841a080cb00b607e41d8858b0b361dec03683ff020a05020eac36d0186085c0ea43198cea0dac18c41658d2e1a84296816484e3057c3eb406d80da0ffa0fbc7530fa20f8424a81f706dd07260e1827104de08440e4865e83ef123c21a83ac8393072433041c383860db406182170422075633686090cce0c9c33941c38422104433b84c906820f843d585c70b9607543e1844103ee10c40e14411842e084410a8609082219820e4c1c90ce910460fa867506d6199c180c1db053e14b4242804f0f420c02200c04f072603921fec52d067501b603683fc86cb0c2c1574259821e0962038c30b053501be038806f05c10b0e1988400831b1314062880b031909fe18582c2836706cc08f40058e460ec4002821b0422189434a83810706104413f80b50ef20d9419182090e1e12a42168645012e03d4231849303e61b9c21bc15109bd10b605a809b025a02f402e436584fa0314352812d00920784045817f01ea10e2002c723000a0d92215c0a1013609fa211c4bd04ae13e2208c1e703d209fa206c0b701b50e9603182a107490ebe0ee843e836b06d40d88557075d06960ed81a4867702bc1c542e586620b92165c337019d0b0e19b83d8848f0cdc244420d891a143c243420b87720d1c20641c1841a13ea057c4110382055c05741c182be1042057c2c3015e134c26a82cb081a03ac19d841109a2129425884ad0cc2084410d867d0c1e02d4105820902de07042378307048e1ae2057c051059500e60578038863b02bc18e4035815e00d2040c0af010105060578140882702bc29f4311815e12720d4c0af035100ce0578032803b0c8c143801c85ab0cbc1f542c385860cec20884d509a612b425d8013002a04a421142c385aa0cec256846f0586199a16ac33b095a086c108846f06220b0c18382d48677135419d84ef08221354269845f0026002c00a82cb00a20ae4275829b04220aea208c41109aa12ec256833b0849104620884d509a612b425d84130026005400581f1085613bc275829b082b084419c4413897612b43ee42d58d06184c16a83db894a12c41ed44118596014425685410d71103e33682110d11103602882fa8153040c054440b84361812204c47b074b0f0c2324361873e0e941b04405866e01a2201c331091902be057866888030e541f54039847a00e2002c29d000906b626781ac820f0a74083403f872600fa163c393058d043e296810e87f70fec299439787f60e5a1ccc3fb07310f5e1fd83d687a70fec1e943d187f60f420a5c3fb029505261fd8148822f0fec08b40e787f6039a063c3fb018d033e20880ce87df103c06743ed881a033a1f5c413019d0f961f280ce87770eec06743b98772033a1c6c38d019d0e561ca80ce87d310140674337866e) (q (ReplayFast.packedGroup 6 0x100a044c52707dd021e32682190c8d021620d878a80db0f7c2668359035e01b401b814080ef086c03b4079877a13541a5834280ef0014303406f85ce0e1c0614059818a0a8c1d7402f8276034423b40298b5a025c3a4401d86ce0ee41f740198ce600bc0af8043000e006433a8029003a02dc06d802d00b2109c1a28299081100be028802e8073013c1ca82e4805f00640178167056e02d4043402f8cf2130c08a82b703ce055c257853880530e041c182b6803b08ac00b8381056d006600c8673016e02d4013836d0cce013c2ba80c3056e057c014801d02f50066017877d040a05a400c8627007215f403b4019804e01bc336834100f2022c00c84c3064219e200cc06f004e00bc3be8209096a128c0f482b7003202141388672810b0db41cb407980de01de013836d00ed01be017877d00de0adc04e84010ccd00e6313803906e6152402e82b7069a02f203bc0df01b6013c1cb402f80ee01640b4802701720a641b680c3004219d4339800f048a0cd4115802e80ef01dc04282b700f20452042c78900f3130c02c4077804e016405c801906da01bc1ce839680df010c05280da80cb086402cc0510cf1009e0138065071e1d1402c406580ca009c05d80e30032013c02481c508ba05a402e813500a6046a032c021004e0c8c25184b500b20e3c0e2827109650166013878f000a1aaa01cc6270afa04b2017c421041900a61fb80770a69009e33780050b0900860028746803b05a402e401783ce059c0ab8143070606c411581d3016e04cc102849b05220c3c0c9400580520014027801702ae1b8200bc029000a02cc05a8021064d00160028113047605f2002c02f06a600a40b4816702de001405a80b7017607fc094805d0186009c00b801d0ce9009e0148169000a02ec0618167016a04a417180d90056099a00ec02902de05a400281ff055e02ec06180b700ba059c05a8129040607f40178353002e009c01c81df024e007201cc353005205bc0b3812902d20174061801705520abc01c801d09e213b4113815f0e3100e6014816f02d20abc1548167053a148c01c80e701fe0164134815b00020b4202cc25105d60534055403985fa136c0cc81210a3a056c221819104d1009e0178353005205bc00280bb03fe059c05a812902d202dc02e80c3002e035415482af040604bc130801d03be0e5c170806f065a009c17e84db024214740c183ff0239009e08083d102390076157802907f60e541f38267004e01e200bc03906c900160b3802f06a600a406d80e3011600ac07480c5051207ec00b829b010a001404d8129045e05140cc80eb023200741bd80590073003c1cb4005818a01ac13e826b005205bc0a8808902ba0014032852d024e1904350823900710196014816f04fa0224002815100ca1c7c114827900f50196014816f04d60a2413e8089000a08040a8805900ca08a41d8807a80cb00a4044815d02de059c0a886590c861a8c12480d7076603842b285690f1e1d4c0d5805300c90016144872100b214b40024089805205bc0b3829d02c60004044871a810b19cc0b3857d04fa0a24014815d0cbe189c323823d0cea016407c866f0f1e199a00bc0e905120314014816f0546005c33a843f0ccd005e07482a301c6036c0178029002e02140ae81c70e35021606d8029005e0d4c0b380e301d2005c0698809010a0a8c11a80c500d608040fd827d051209ac015808b02de05443b98269015e12ec0ac84b9083a106427c872104ee00e635081e1099e07cc2b285690bfa1b3c320865702a61d4c0d580390f8206b42858769030e0afa00bc029046a09f4144802b0116059c0a884e3020e09a4215801700f60ec402c40e981b603b41d180e881db00a40b782a90056022c0b3802f06a6054425a84a303d207941be8809056e1d8412e80d305b2146c3b940e98052036c0b782a9046a0abc017832301da03a433780f9010f021c33340f98cf2016c33b852d0ce903b6191802902de0aa411a82af02ce03b407d80f90a5a190207dc235011610ac06982b50992118a07cc63b0c8a016c32140ed805200ac0b3808704ce026c31940e98412129c191802901b605bc1548235055e00ac0458167005e05440748087024e1b9437383b700f503a611a8151076603841fd825f04aa13cc3b9846f057a0d6c2c9874b01ae1a82070c1510a5a03840028723020e058a070c3b300f61c341f085ad07f2162c2c987530e9607cc2498433075901ee26484a0805f051c070802f05ae01ec0f480b50cda036c07183a30116026c31c80e901f20812074c7050be600a40a8826b018a09f4035869f03c2035c26782390aca054c3a98701044603b40748059065614240d6842f02da06a202cc38d00b103e6014816f074605440fa8323055e0aa437d823501f6021c07c40fb8e0a022c2f9829d07c21c0429687030ac211dc1da85870b8202c409e81390e96035c040402f81c21564014802f0056009c06d80d9016e02ec11d805d018605f403c81ff0ae20f9c1cb800f022103860a3802901c203ec0af86e0828f00a40a387a10476044e143832881f7038407d826681c3038406180fb0726068c239818904761e82088c0c3005e00ac3808393058e04441aa82df06120522088c2ad01c903ee05a87b081af07841764059818a076401480b301b600ac038830b04fe14640ce811300b1) (ReplayFast.packedGroup 6 0x34a096c26101a5026e04d80d2813f027c069412b879a034a08bc3cf01a503ce07980d2822314141fd410b8a0a045a063c505018d02662828098817b145c05e41098a2a02f207ec465017903e61e180bc81df077c05e40ed852a02f2075c28d0179038e14580bc81af0a5c05e40d5853202f2067c3f10179033614180bc81830a2405e40b988e202f2049c46d0179024614980bc8117149c05e40898a4602f203ec4d9017901e626080bc80eb130c05e407389ba02f2037c11100e90166144805880cb13242844035803200d202fc4bd01a901560ed808a80a70434096405183ba164201bc4c5025500d6330821101c500be0d680ef0445006e26483b109ce16fc2d085b70ea600dc2e0854502a60dc406680930276125c084810b035a00d400d802e804b019405c4023866a15ea00ec06f05c100561e080d280270efc069400b802601440398055002a0e6c005824100be0cdc0674013802a004c02a80fb004a0074062854680270154028802500260ee41208063072207e200ec241055e009200ac05501f6151c03c8025002a120413f401580e6015400e801307ca0d3c1dc84d50752090427c849b004a13fc12a8053070a00540114079848201cc00983b900a2015409a407380aa03ec2a38241004a002c0ed807100b20aba034c093012219b200ec02504c2007202ac01307720094120833b00aa019610880050d1d0156009824107720b0c333401d803a0092028c24100260ee419d805105860ab403c405181f6090400983b9067600c610d8672804b004c0058241077202f419d8024802b13141c28455018203f2009c00b002600c403284570482002c05e833b0416095c330858900e60052018c00b002602f4012c0510d6d004e120802504ae0cec14080130dc100960ed82410502004c24686e1065e00542b9401d8482154a00ac44f05e610640a2401383b6100a005c00b002600541e1836700c6035c02a821100f9005600a800b048202242028146802b004c27b82370015004e00580ed00260cbc01283c90772174c09f4013801600540768241003a004c1a382ff000a1052009c2410016004c04483c300c6017424485110ae1005600584d102820904075803100d2022400a83c300c6022a034c0eb0062090400e80ed068e086c17f4031801603b4197802507920ee42e9821706710096005833700d2134412085b9028e126c1e183c6802b02241f5835f0735004e0e6802480170904018800b068e0b52005c0ed01f20bec00980150016169207cc03104820d9c1dc83ec8033086400c403181da03e41b3814d08b600c41ca8572829b090426880f9063616e41c584e30d6e086428040f989a2090407c83310a75051e268851708ca126c23c879281f3090407680f909a2090410e80fb072a14ea0a2c4bb029d04fe00a800b00260ce410882b681f30fbc1dc834705f503b6268824108da113c076851309361e4c09f83e901f104fe236824101da119409f82cb00d104fe120846d09a203b428984c30425047e09f86b081db090423680ec81f31344120844f0912144c23281c1094e126c1d284450f26089408f831f04c903b626883c3089e03b42dc849f0936111428a81bb01f103b6227824107860f240764143847e1712019c349070e0d8a017c033005d033e1f5855b019d028e05180d2820f041c06940bd8cf2084433c87df017a1a520a0c1e30845039e08d80e681a7034c26b862c82730c2c161413587d60fbc1f2839a81df03bc3b783108267009c34540d981b205f208ac195022900c600a803080ef168c2ca40318026002c01882ce809b013403b40e781ce01da098c19703d504be12c807680eb01d403b412d86fe01da094c1bd00ed049e0cb824282430bbc03b4001800201da08fc19b00ed047613180768237073c03b4119832e063a08ac1a700ed044e0cb82688223074403b410d83a601da083c25d00ed00ee33a81a100761a4400281058a1a1ae207fc1e90319013626281e70a6e059c0c68287009a0552071c0270cf901fe071807f01c900a6310861f0c2614f4307852d01fe186422b84bb015e13ec130833b01f600a4164830d04620f4c1d0839f0972174c20f843b03b60b6c0bf40298a5a182425d84570b0618340f080af09f60984302823501f611bc21384b502a200a430d81db0b22063207fc53d0c3e184c30782c501fe1882080c325055d03fe25e852d06761f2c11040fb8c4203ac29e860f03b6090407d860905820abc02c861281f714f4307860900e20b02075c24109a203ec075844f08da067c2428577079206d402e8465051a0a6410740fb848213441c5861e81f30174115824681db08ac24440eb87720d1c2bc40e988b201da00cc21d0c12085400c865c81cf057426f40e1899204ec1f0847c81bb057403b40d98f42047a06bc44f0b5d03561e583d4810715243134073897602bc12083950662108c27c848d09060c7c1dc8347036e0bec187846d0832033c039805d00720f14061407380be01cc086840706ee0de41ba80dd0972020c40440d381a6072431440d38c4e00142054095800a025418b40d18436186a05ec005062d02ee333821b0422184c0028682810b055c04240b98436187a059c6190157086c33640a58cba0414337409d874e04c40734087821e0cea03bc0770c92084432340778c8e01dc043408b8616))) (q (ReplayFast.packedGroup 6 0x3e00c8003001a00fc355400d8032000c2d8400981d204a40868053090a0c1c04c801b00c205e416d814a8007000c05d4005805602b2001c009000a00242b5800302ba0c02004c003001203ec00581d680130024001800d012a022405785b3022e00f40c8800f073e0474061839905b9003e03c8003011202bc0ae80128013000c0068009011202bc2d980c1029e061c080400d80060034007801d0b66009400f86210a5a05740c88023018a076c1f1401f80d204ec05583b300ed0076001812d003a007a012c0d10cdd007e09680af02b6068418c400f8b66000c2628029043600ec0ed800f00b205ec0b38037056d00762ae8002801f157401d400982b20024001400d82b2000c01d8009815e056c296815d00be05d40aa80828007003c0068003007e00141ca804f03860024040401b837e0262007c00d001e03bc001801f0b65003e01e800d005e16ca006c00f028e0032007c00d000a003401f8003076a003c00680e7049e006c32e868b0d12025c23180f5092600ec0f981db086d006e001800d01ce013c007801d00760a7c0ed808b003603ac09180d301b212ac25281130f7e0274119401d84220292007c00f0019004e01180e3017a004a00dc00501d6076c045811301da0362007c04f071e00ec0ed81810f4201fc0c4400d80e2000c00d80c3001a02cc1cc85b3001e182430d824d0932016c231807501f2132c01d860d03b6160414781670211003e1da813b043601a4337859500ee0d043dd81b90b3e197c20b807307ba00ec0458116801b02140ac80030036030c2d981f502d200ec0ed800f02ce00342e786090c360b3c0f4801d00ea035c270401d849e0ed414e84c9060a15841f085b708a202c43a98125027a009417b400d82d2093c10d866f01c203040ed800c803701c400e85b300060ed4059801b0932086c01d81db02f6059c16781e9006e0634060854f02a201ea00dc4c503ea0db43048031049e19d4033815702be0adc0f480bf006e06341f980c100d6006c32f40318236037402681670a9e03fc15b401d8b66000c1c3803302e2056401880a902ca011c0b38041062600740ed81488063048401b8351050e03041b0810a8007000c018803b072a04e4198830b02820692018c0030b6601f401d802f80620152001c003000a000c0228563000a00ec0178235009e076c067817f0f42060402d8063042205cc025813280c719bc15b804b871e01fa022c06303ea03cc09081590726028c1d5826d008a037c07284b705e202dc025854d02d603141034063807e103a017c04f0a0e076c069401380c603f402e400380e2004c05385b3013e0ec4001824b043618340f081430b6e16f42df81530ea61eec2d0803b011e076c0bd8167059e01940f484cb0b9e0ec414e827500b601b430d818d006e01ac135802e8007004c1d880a70b66027c304865f0262050c2de87bb007602340ed817b02ce0adc00180658182003604582ae800707a426581430b7e16842de87bb0b6e1d4c3e881530bb2198c1d8806504ea0324337818d006e01ac135841306220ccc0c2802f063a000c006406783b6059c0bd82b703d2153c078818d00ce19bc27080cb00e9029e2d9810701ba153c053409f8b6609f409a80cd0536141c0884013802602ca041c4a7095a12d40b0844a802702140ac80130436027c0c1812102de0512009c08502b2048404181830256004c17f816f82fa00ea0b4c085023603740b3817702de153c0f78169094e13820c1c08502b204840c1836902be0bc203dc24d00f5020603f80ac804b044c10f808080130024012419187fa00920c7c30f004900ce019802481bb0374012418787ea0092073c0e70049021e0438024802f005c0124085810a0092057c0af0049060e1ae802483030e04012403f807e00920bec7cb004905ee1c1802482eb11bc012405380a60092020c041004904a6094802482e70aec012417185d200920b7c78b004905b629a802482cf0fdc0124165859a00920abc1570049057e0af802482c7109c012416188320092074c0e90049057622b802482b712ec0124159858a0092090c4bf0049029e0628120813f029c04f82ce828b04ac009857881b7026c06d4035876e198401a8097049a0602032c27308d60192084c4e1059d03ae04580ea81fb02e424240f9818214da079c0050d11033609a80cd00e608b407982b2812b04b404a85b281d70aac0758108819f076c04580d3055d02f606780bc81a71ed406c401581a613ec27e801505f1035e03a816901ad03b603980ed0289007e00f829b023608ec08980f900e6045a03ec07501de030415781db047603e405e80fd00fa0c92012c02500321ada0aac4d502c1009601286728213018c158409d80e603f408480790139024603a80910411035e06b8206829f030403a8108829b024c222401f818203bc15740098012007c0d98380828f00142b140e381d6038c02e40718c46086c33b4031806201c40ed830b028e0aba018c039089a00c430f4039804e0db406180390041051e062828505420cdc04c848a822f01d406080bc8143045c0a34045808a02840724147802a0bea04dc0a101360ae20a2c0b90211040e0818264823b040c1e941138206044a056c1030159015e081805681a7047406941418776034a050c0a101a5029e05380d2827f096c069413584a6) (q (ReplayFast.packedGroup 3 0x31a007c00301b60032004c00302b602bc0ae84fb027e02840b08093029a12140e58118800f000c000815b020a0064330810f000a0044003812f015e056c00a815d001604a406e810d00a6063c3ca848500de002405c80570229000600c8003001a04140008039003500060098003001a1aec33080050022041400d80b503d2009c000812700b601d404880d704121a5c06a84cb00ba00d402480da8003004c0868000800b0064001800f001a0074082801b004e005c1b6809b0572030c002802d030200840b6848102c5007600c800300360414001800d002e0ae40218181081a08aa00dc0030425004e0078003023d) (ReplayFast.packedGroup 2 0xd0006001c000815b015e04140ae80190cc2043c27d8087000a004400d80b503d2002c00480910205002e00680030036009c1b68005016a001c000815b015e04140ae800b0032198408784fb010e0044355804f00a2003c081818b00ba03dc1488137073e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475730 : (runProg 6 (evenMask 217) (s2475730,get4 s2475730 0) p2475730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h51 h52 h58 h59 h60 h64 h80 h84 h90
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u116 := (R u52 Z2647 52)
  have u50 := (R u60 (R u52 (R u51 Z2649 51) 52) 60)
  have u56 := (R u60 (R u52 (R u51 Z2652 51) 52) 60)
  have u36 := (R u60 (R u52 (R u51 Z2655 51) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475730 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1385,Z2462,Z3936⟩,⟨(R u65 Z418 65),Z1582,Z2901,Z4037⟩,⟨(R Z651 u69 69),(R u37 Z1906 37),Z3209,(R Z4136 u56 56)⟩,⟨Z1023,Z2220,Z3665,Z1023⟩⟩,⟨⟨(R u65 Z64 65),Z1469,Z2586,(R Z3956 u56 56)⟩,⟨Z477,Z1634,(R u121 Z2933 121),(R Z4061 u56 56)⟩,⟨(R Z702 u80 80),(R u101 (R u71 Z1988 71) 101),Z3293,(R Z4164 u56 56)⟩,⟨Z1122,(R u101 Z2307 101),Z3762,Z1122⟩⟩,⟨⟨(R u84 Z179 84),Z1510,(R u101 Z2740 101),(R Z3976 u56 56)⟩,⟨Z538,(R (R Z1735 u36 36) u50 50),(R u121 Z3037 121),Z4082⟩,⟨Z779,(R u57 Z2067 57),Z3333,Z779⟩,⟨(R u71 Z1175 71),Z2365,Z3879,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1542,Z2799,(R Z4019 u90 90)⟩,⟨(R Z596 u92 92),(R Z1867 u116 116),(R u121 Z3150 121),(R (R Z4108 u36 36) u50 50)⟩,⟨Z909,Z2164,Z3521,Z909⟩,⟨(R u57 Z1242 57),Z2388,Z3908,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1390 u92 92),Z2475,(R Z3942 u90 90)⟩,⟨Z436,Z1586,Z2909,Z4041⟩,⟨Z675,(R u101 Z1933 101),(R (R Z3233 u59 59) u64 64),(R Z4141 u50 50)⟩,⟨(R Z1046 u5 5),Z2253,Z3701,(R Z1046 u5 5)⟩⟩,⟨⟨(R u65 Z68 65),Z1494,(R Z2591 u116 116),Z3963⟩,⟨(R Z487 u90 90),(R (R Z1653 u80 80) u92 92),(R u121 Z2937 121),Z4066⟩,⟨(R u7 Z716 7),Z2011,Z3300,(R u7 Z716 7)⟩,⟨Z1126,Z2325,Z3830,Z1126⟩⟩,⟨⟨(R u84 Z184 84),Z1517,Z2762,Z4000⟩,⟨Z547,Z1754,(R u57 Z3106 57),Z4088⟩,⟨(R u65 Z843 65),(R u121 Z2093 121),Z3382,(R u65 Z843 65)⟩,⟨(R u84 Z1213 84),Z2371,Z3884,(R u84 Z1213 84)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1551 u90 90),Z2806,(R Z4023 u90 90)⟩,⟨Z602,(R u37 Z1875 37),(R Z3183 u58 58),Z4117⟩,⟨(R u84 Z948 84),Z2168,Z3569,(R u84 Z948 84)⟩,⟨(R u121 Z1277 121),Z2412,Z3914,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u60 (R u28 Z1398 28) 60),(R Z2486 u80 80),Z3947⟩,⟨Z452,Z1591,(R u57 Z2924 57),(R Z4046 u56 56)⟩,⟨Z688,(R u101 Z1938 101),Z3257,(R Z4147 u50 50)⟩,⟨(R Z1072 u69 69),Z2262,Z3713,(R Z1072 u69 69)⟩⟩,⟨⟨Z88,Z1498,(R u52 (R u51 Z2597 51) 52),Z3967⟩,⟨Z519,(R (R Z1658 u80 80) u92 92),(R u121 Z2941 121),Z4070⟩,⟨(R u71 Z746 71),Z2054,Z3310,(R u71 Z746 71)⟩,⟨(R u71 Z1158 71),Z2341,Z3861,(R u71 Z1158 71)⟩⟩,⟨⟨Z285,Z1528,Z2783,Z4006⟩,⟨(R Z568 u44 44),Z1761,(R u121 Z3132 121),(R Z4096 u56 56)⟩,⟨Z864,(R u121 Z2106 121),Z3390,Z864⟩,⟨(R u84 Z1220 84),Z2376,Z3896,(R u84 Z1220 84)⟩⟩,⟨⟨(R u71 Z364 71),Z1566,Z2841,(R Z4027 u90 90)⟩,⟨Z626,(R u101 Z1891 101),Z3197,(R Z4124 u56 56)⟩,⟨(R u84 Z999 84),(R (R Z2193 u44 44) u59 59),Z3610,(R u84 Z999 84)⟩,⟨(R u28 Z1302 28),Z2427,Z3920,(R u28 Z1302 28)⟩⟩⟩,⟨⟨⟨Z35,(R u60 (R u28 Z1407 28) 60),(R u121 Z2519 121),Z3951⟩,⟨Z460,Z1598,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4052⟩,⟨Z698,(R u37 (R u7 Z1962 7) 37),Z3261,(R (R Z4154 u50 50) u56 56)⟩,⟨Z1102,(R Z2272 u124 124),Z3722,Z1102⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1506,(R u37 Z2712 37),Z3971⟩,⟨Z526,(R u101 (R u65 Z1703 65) 101),(R u121 Z2945 121),(R Z4075 u56 56)⟩,⟨Z762,Z2059,Z3321,Z762⟩,⟨(R u71 Z1167 71),Z2358,Z3874,(R u71 Z1167 71)⟩⟩,⟨⟨(R Z298 u69 69),Z1535,Z2792,Z4015⟩,⟨Z587,Z1851,(R u121 Z3142 121),(R Z4104 u36 36)⟩,⟨Z897,(R (R Z2141 u44 44) u58 58),Z3458,Z897⟩,⟨(R u84 Z1225 84),Z2380,(R Z3903 u90 90),(R u84 Z1225 84)⟩⟩,⟨⟨(R Z386 u80 80),Z1572,Z2888,(R Z4033 u90 90)⟩,⟨Z638,(R u101 Z1898 101),Z3205,Z4131⟩,⟨(R (R u84 Z1019 84) u116 116),Z2214,Z3633,(R (R u84 Z1019 84) u116 116)⟩,⟨(R u28 Z1347 28),Z2434,Z3926,(R u28 Z1347 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1387,Z2463,Z3938⟩,⟨(R u65 Z421 65),Z1583,(R Z2906 u116 116),(R Z4038 u36 36)⟩,⟨Z652,(R u37 Z1910 37),Z3210,Z4138⟩,⟨Z1025,Z2221,Z3670,Z1025⟩⟩,⟨⟨(R u65 Z65 65),Z1470,(R Z2588 u116 116),Z3958⟩,⟨Z479,Z1636,(R u121 Z2934 121),Z4063⟩,⟨(R Z704 u80 80),(R u101 (R u71 Z1997 71) 101),Z3294,Z4167⟩,⟨Z1123,(R u101 Z2311 101),Z3763,Z1123⟩⟩,⟨⟨(R u84 Z181 84),Z1511,(R u101 Z2742 101),Z3978⟩,⟨Z540,Z1750,(R u121 Z3038 121),Z4083⟩,⟨(R u1 Z817 1),(R u57 Z2070 57),Z3337,(R u1 Z817 1)⟩,⟨Z1182,Z2367,Z3880,Z1182⟩⟩,⟨⟨(R u71 Z327 71),Z1546,Z2800,(R Z4020 u90 90)⟩,⟨(R (R Z597 u80 80) u92 92),(R Z1868 u116 116),Z3158,(R (R Z4110 u36 36) u56 56)⟩,⟨(R Z915 u90 90),Z2165,Z3534,(R Z915 u90 90)⟩,⟨(R u57 Z1253 57),Z2392,Z3909,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1391 u92 92),Z2478,Z3943⟩,⟨Z440,Z1588,(R Z2910 u116 116),Z4042⟩,⟨Z678,(R u101 Z1934 101),(R (R Z3234 u59 59) u64 64),(R Z4143 u56 56)⟩,⟨Z1054,Z2254,Z3707,Z1054⟩⟩,⟨⟨(R u65 Z69 65),Z1495,Z2592,Z3964⟩,⟨(R Z490 u90 90),(R (R Z1655 u80 80) u92 92),(R u121 Z2938 121),(R Z4067 u36 36)⟩,⟨(R u7 Z720 7),(R (R Z2034 u36 36) u56 56),Z3304,(R u7 Z720 7)⟩,⟨Z1128,Z2329,Z3833,Z1128⟩⟩,⟨⟨Z185,Z1518,Z2773,Z4001⟩,⟨(R u28 Z549 28),Z1755,(R u57 Z3112 57),Z4090⟩,⟨(R u65 Z845 65),(R u121 Z2096 121),Z3384,(R u65 Z845 65)⟩,⟨(R u84 Z1215 84),Z2372,Z3885,(R u84 Z1215 84)⟩⟩,⟨⟨Z334,Z1553,(R u51 Z2824 51),(R Z4024 u90 90)⟩,⟨Z605,(R u37 (R Z1888 u5 5) 37),Z3186,Z4119⟩,⟨Z954,Z2169,Z3570,Z954⟩,⟨(R u121 Z1279 121),Z2414,(R Z3916 u36 36),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 Z1400 28),(R Z2487 u80 80),(R Z3948 u36 36)⟩,⟨Z453,Z1592,(R u57 Z2925 57),Z4048⟩,⟨Z695,(R u101 Z1939 101),Z3258,(R Z4149 u56 56)⟩,⟨(R Z1073 u69 69),Z2264,Z3715,(R Z1073 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1499,(R u52 (R u51 Z2600 51) 52),(R Z3968 u36 36)⟩,⟨Z520,(R u37 (R u1 Z1677 1) 37),(R u121 Z2942 121),Z4071⟩,⟨(R u71 Z748 71),Z2055,(R Z3311 u124 124),(R u71 Z748 71)⟩,⟨(R u71 Z1161 71),Z2342,Z3866,(R u71 Z1161 71)⟩⟩,⟨⟨Z287,Z1529,Z2784,Z4007⟩,⟨Z574,Z1763,(R u121 Z3136 121),Z4100⟩,⟨(R (R Z887 u20 20) u50 50),Z2117,Z3427,(R (R Z887 u20 20) u50 50)⟩,⟨(R u84 Z1221 84),Z2377,Z3898,(R u84 Z1221 84)⟩⟩,⟨⟨(R u71 Z366 71),Z1568,Z2847,(R (R Z4028 u50 50) u90 90)⟩,⟨Z628,(R u101 Z1892 101),Z3199,(R Z4125 u56 56)⟩,⟨(R u84 Z1002 84),(R (R Z2194 u44 44) u59 59),Z3613,(R u84 Z1002 84)⟩,⟨(R Z1313 u58 58),Z2429,Z3921,(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u60 (R u28 Z1410 28) 60),(R u121 Z2523 121),Z3952⟩,⟨Z467,Z1603,(R u121 Z2930 121),Z4054⟩,⟨(R Z699 u80 80),(R u37 (R u7 Z1971 7) 37),Z3262,(R Z4156 u50 50)⟩,⟨Z1104,(R Z2273 u124 124),Z3758,Z1104⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1507,(R u37 Z2716 37),Z3972⟩,⟨Z529,(R u101 (R u65 Z1704 65) 101),(R u121 Z2977 121),Z4077⟩,⟨Z771,Z2060,Z3322,Z771⟩,⟨(R u71 Z1169 71),Z2359,Z3875,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1536,Z2793,Z4016⟩,⟨(R (R Z593 u80 80) u92 92),Z1857,(R u121 Z3143 121),(R Z4105 u36 36)⟩,⟨(R u84 Z902 84),(R (R Z2143 u44 44) u58 58),Z3469,(R u84 Z902 84)⟩,⟨(R u84 Z1226 84),Z2381,(R Z3904 u90 90),(R u84 Z1226 84)⟩⟩,⟨⟨Z387,Z1574,Z2889,Z4034⟩,⟨Z641,(R u101 Z1899 101),Z3206,Z4132⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z2217,Z3641,(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1378,Z2435,(R Z3928 u50 50),Z1378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1388 u92 92),Z2472,Z3939⟩,⟨(R u65 Z422 65),Z1584,(R Z2907 u116 116),Z4039⟩,⟨Z664,(R u37 Z1912 37),Z3211,Z4139⟩,⟨Z1028,Z2222,Z3689,Z1028⟩⟩,⟨⟨(R u65 Z66 65),Z1475,(R Z2589 u116 116),Z3959⟩,⟨Z481,Z1641,(R u121 Z2935 121),Z4064⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z1999 71) 101),Z3298,(R u7 Z713 7)⟩,⟨Z1124,(R u101 Z2313 101),Z3789,Z1124⟩⟩,⟨⟨Z182,Z1513,Z2748,Z3979⟩,⟨Z545,Z1752,(R u121 Z3041 121),Z4084⟩,⟨(R u1 Z821 1),(R u57 Z2074 57),Z3339,(R u1 Z821 1)⟩,⟨(R u84 Z1209 84),Z2369,Z3881,(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 Z328 71),(R Z1547 u90 90),Z2803,(R Z4021 u90 90)⟩,⟨(R (R Z598 u80 80) u92 92),(R Z1869 u116 116),(R (R Z3180 u58 58) u64 64),(R Z4112 u36 36)⟩,⟨Z917,Z2166,Z3563,Z917⟩,⟨(R u121 Z1274 121),Z2409,Z3910,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1392 u92 92),(R Z2484 u80 80),Z3944⟩,⟨Z444,Z1589,(R Z2911 u116 116),Z4043⟩,⟨Z685,(R u101 Z1936 101),(R (R Z3236 u59 59) u64 64),Z4145⟩,⟨Z1058,Z2256,Z3708,Z1058⟩⟩,⟨⟨(R u65 Z70 65),Z1496,(R Z2593 u116 116),Z3965⟩,⟨(R Z491 u90 90),(R Z1656 u80 80),(R u121 Z2939 121),Z4068⟩,⟨(R u7 Z722 7),Z2050,Z3305,(R u7 Z722 7)⟩,⟨(R u7 Z1145 7),Z2330,Z3835,(R u7 Z1145 7)⟩⟩,⟨⟨(R u84 Z186 84),Z1519,Z2780,Z4002⟩,⟨(R u28 Z552 28),Z1758,(R u57 Z3117 57),(R Z4092 u50 50)⟩,⟨(R u65 Z849 65),(R u121 Z2100 121),Z3385,(R u65 Z849 65)⟩,⟨Z1217,Z2373,Z3886,Z1217⟩⟩,⟨⟨(R u7 Z343 7),Z1557,Z2834,(R Z4025 u90 90)⟩,⟨Z609,(R u101 Z1889 101),Z3188,(R Z4120 u50 50)⟩,⟨(R Z969 u115 115),Z2170,Z3589,(R Z969 u115 115)⟩,⟨(R u121 Z1280 121),Z2415,Z3918,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u60 (R u28 Z1401 28) 60),Z2488,Z3949⟩,⟨Z455,Z1594,(R u57 Z2926 57),Z4049⟩,⟨Z696,(R u101 Z1940 101),Z3259,Z4151⟩,⟨(R Z1075 u69 69),Z2267,Z3716,(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1500,(R u51 Z2606 51),Z3969⟩,⟨Z522,(R u101 (R u65 Z1692 65) 101),(R u121 Z2943 121),Z4072⟩,⟨(R u71 Z751 71),Z2056,Z3317,(R u71 Z751 71)⟩,⟨(R u71 Z1163 71),Z2345,Z3868,(R u71 Z1163 71)⟩⟩,⟨⟨Z290,Z1530,Z2788,Z4010⟩,⟨Z576,(R Z1814 u115 115),(R u121 Z3137 121),Z4102⟩,⟨(R u84 Z891 84),(R (R Z2138 u44 44) u58 58),Z3437,(R u84 Z891 84)⟩,⟨Z1222,Z2378,Z3901,Z1222⟩⟩,⟨⟨(R u71 Z367 71),Z1569,(R Z2855 u115 115),(R (R Z4030 u56 56) u90 90)⟩,⟨Z631,(R u101 Z1895 101),Z3200,Z4128⟩,⟨(R (R u84 Z1017 84) u92 92),Z2207,Z3620,(R (R u84 Z1017 84) u92 92)⟩,⟨Z1341,Z2430,Z3922,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u60 (R u28 Z1413 28) 60),Z2574,Z3953⟩,⟨Z470,Z1606,(R u121 Z2931 121),Z4055⟩,⟨(R Z700 u80 80),(R u37 (R u7 Z1973 7) 37),Z3263,(R Z4157 u50 50)⟩,⟨Z1119,(R u37 Z2291 37),Z3759,Z1119⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1508,(R u37 Z2719 37),Z3973⟩,⟨Z531,Z1712,(R u121 Z2978 121),Z4078⟩,⟨Z773,Z2061,Z3327,Z773⟩,⟨(R u71 Z1172 71),Z2361,Z3876,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z319 71),Z1540,Z2794,(R Z4017 u90 90)⟩,⟨(R Z594 u80 80),(R Z1865 u116 116),(R u121 Z3144 121),(R Z4106 u36 36)⟩,⟨(R u84 Z903 84),Z2145,Z3488,(R u84 Z903 84)⟩,⟨(R u84 Z1227 84),Z2382,Z3905,(R u84 Z1227 84)⟩⟩,⟨⟨(R u1 Z398 1),Z1580,Z2899,Z4035⟩,⟨(R Z646 u69 69),(R u101 Z1901 101),Z3207,Z4133⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z2218,Z3661,(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z1381,(R (R Z2456 u44 44) u64 64),(R Z3931 u56 56),Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1389 u92 92),Z2473,Z3941⟩,⟨(R u65 Z424 65),Z1585,(R Z2908 u116 116),Z4040⟩,⟨Z671,(R u101 Z1932 101),(R (R Z3232 u59 59) u64 64),Z4140⟩,⟨Z1032,Z2251,Z3690,Z1032⟩⟩,⟨⟨(R u65 Z67 65),Z1487,(R Z2590 u116 116),(R Z3962 u90 90)⟩,⟨Z484,Z1647,(R u121 Z2936 121),Z4065⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z2000 71) 101),Z3299,(R u7 Z714 7)⟩,⟨Z1125,(R u101 Z2317 101),Z3823,Z1125⟩⟩,⟨⟨(R u84 Z183 84),Z1516,Z2753,(R Z3999 u90 90)⟩,⟨Z546,Z1753,Z3105,Z4086⟩,⟨(R u65 Z840 65),Z2086,Z3351,(R u65 Z840 65)⟩,⟨Z1210,Z2370,Z3882,Z1210⟩⟩,⟨⟨(R u71 Z330 71),(R Z1549 u90 90),Z2804,(R (R Z4022 u36 36) u90 90)⟩,⟨Z599,(R Z1870 u116 116),(R (R Z3181 u58 58) u64 64),(R Z4113 u36 36)⟩,⟨(R u84 Z945 84),Z2167,Z3566,(R u84 Z945 84)⟩,⟨(R u121 Z1276 121),Z2411,Z3913,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u28 Z1395 28),(R Z2485 u80 80),Z3945⟩,⟨Z450,Z1590,(R u57 Z2923 57),(R Z4044 u50 50)⟩,⟨Z687,(R u101 Z1937 101),Z3246,Z4146⟩,⟨(R Z1070 u69 69),Z2258,Z3710,(R Z1070 u69 69)⟩⟩,⟨⟨(R u65 Z71 65),Z1497,(R u52 (R u51 Z2595 51) 52),Z3966⟩,⟨Z493,(R (R Z1657 u80 80) u92 92),(R u121 Z2940 121),Z4069⟩,⟨(R u71 Z742 71),Z2051,Z3306,(R u71 Z742 71)⟩,⟨(R u7 Z1149 7),Z2332,Z3854,(R u7 Z1149 7)⟩⟩,⟨⟨(R u84 Z187 84),Z1520,Z2781,Z4004⟩,⟨(R u28 Z558 28),Z1760,(R u57 Z3118 57),(R Z4095 u56 56)⟩,⟨Z859,(R u121 Z2102 121),Z3386,Z859⟩,⟨(R u84 Z1219 84),Z2375,Z3895,(R u84 Z1219 84)⟩⟩,⟨⟨(R u71 Z361 71),Z1560,Z2836,(R Z4026 u90 90)⟩,⟨(R Z621 u5 5),(R u101 Z1890 101),Z3193,(R Z4121 u50 50)⟩,⟨(R u84 Z997 84),(R (R Z2191 u44 44) u59 59),Z3596,(R u84 Z997 84)⟩,⟨(R u28 Z1291 28),Z2418,Z3919,(R u28 Z1291 28)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u60 (R u28 Z1404 28) 60),(R u57 (R u51 Z2503 51) 57),Z3950⟩,⟨Z459,Z1597,(R u57 Z2928 57),Z4050⟩,⟨Z697,(R u101 Z1941 101),Z3260,Z4152⟩,⟨Z1076,(R Z2270 u124 124),Z3718,Z1076⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1505,(R (R u51 Z2620 51) u59 59),Z3970⟩,⟨Z525,(R u101 (R u65 Z1698 65) 101),(R u121 Z2944 121),(R Z4073 u50 50)⟩,⟨(R Z754 u80 80),Z2057,Z3319,(R Z754 u80 80)⟩,⟨(R u71 Z1165 71),Z2348,Z3873,(R u71 Z1165 71)⟩⟩,⟨⟨(R Z295 u69 69),Z1534,Z2790,(R Z4013 u56 56)⟩,⟨Z581,(R Z1817 u115 115),(R u121 Z3138 121),(R Z4103 u36 36)⟩,⟨(R u84 Z894 84),(R (R Z2140 u44 44) u58 58),Z3443,(R u84 Z894 84)⟩,⟨Z1223,Z2379,Z3902,Z1223⟩⟩,⟨⟨(R u71 Z370 71),Z1571,(R Z2858 u115 115),(R Z4032 u90 90)⟩,⟨Z637,(R u101 Z1896 101),Z3204,Z4130⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z2213,Z3632,(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u28 Z1344 28),Z2432,Z3924,(R u28 Z1344 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1447,Z2577,(R Z3954 u50 50)⟩,⟨Z473,(R u28 Z1612 28),(R u121 Z2932 121),Z4056⟩,⟨(R Z701 u80 80),(R u37 (R u7 Z1974 7) 37),Z3292,(R Z4163 u56 56)⟩,⟨Z1121,(R u101 Z2304 101),Z3760,Z1121⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1509,(R u101 Z2729 101),(R Z3974 u50 50)⟩,⟨Z535,Z1730,(R u121 Z2980 121),(R Z4080 u36 36)⟩,⟨Z774,Z2064,Z3328,Z774⟩,⟨(R u71 Z1174 71),Z2362,Z3878,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1541,Z2796,(R Z4018 u90 90)⟩,⟨(R (R Z595 u80 80) u92 92),Z1866,(R u121 Z3149 121),(R Z4107 u36 36)⟩,⟨(R u84 Z906 84),Z2156,Z3519,(R u84 Z906 84)⟩,⟨Z1228,Z2385,Z3906,Z1228⟩⟩,⟨⟨(R u65 Z415 65),Z1581,Z2900,Z4036⟩,⟨(R Z647 u69 69),(R u101 (R Z1904 u69 69) 101),Z3208,(R Z4134 u50 50)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z2219,Z3663,(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z1384,(R (R Z2458 u44 44) u64 64),(R Z3932 u56 56),Z1384⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475730 ok2475730)
