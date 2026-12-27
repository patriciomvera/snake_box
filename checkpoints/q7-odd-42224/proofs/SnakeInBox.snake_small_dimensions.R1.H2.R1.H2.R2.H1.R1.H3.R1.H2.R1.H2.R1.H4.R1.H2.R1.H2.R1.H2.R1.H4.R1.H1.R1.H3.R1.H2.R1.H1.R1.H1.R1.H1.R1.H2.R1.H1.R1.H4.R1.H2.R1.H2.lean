import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2296198 : Store4 := (node (node (node (node (node (lf 286725) (lf 12953510057) (lf 893005) (lf 123158724870216)) (node (lf 29139004465171) (lf 1613893) (lf 3260675) (lf 29139004465171)) (node (lf 14966579355) (lf 62127843385361) (lf 12886007872) (lf 14966579355)) (node (lf 10994520702001000833058) (lf 6241820749) (lf 105564659515436) (lf 10994520702001000833058))) (node (node (lf 1237127) (lf 1531963) (lf 8855513644349823500462) (lf 139652204838996)) (node (lf 1237015) (lf 1035941177416278150) (lf 3178773) (lf 1237015)) (node (lf 106113677910173) (lf 414377900465750036) (lf 85772107743256) (lf 106113677910173)) (node (lf 8707709976289488486540) (lf 105785658223678075989245982) (lf 116560312827956) (lf 8707709976289488486540))) (node (node (lf 95118293082253) (lf 106115557073053) (lf 7986798679) (lf 95118293082253)) (node (lf 1269787) (lf 745551) (lf 3342663) (lf 1269787)) (node (lf 29140078338083) (lf 118761685827734) (lf 139648178307096) (lf 29140078338083)) (node (lf 35737416622121) (lf 1892515) (lf 15436529766) (lf 35737416622121))) (node (node (lf 3288473613) (lf 105015911309487) (lf 17114734817) (lf 3288473613)) (node (lf 121506572230805) (lf 15906611405) (lf 3342711) (lf 121506572230805)) (node (lf 56627600613411) (lf 6376104027) (lf 12215189544) (lf 56627600613411)) (node (lf 132503030833297) (lf 136905372803273) (lf 116561118134336) (lf 132503030833297)))) (node (node (node (lf 1327238) (lf 16711606441) (lf 1957999) (lf 15033172047)) (node (lf 29138736029701) (lf 5704884293) (lf 3350935) (lf 29138736029701)) (node (lf 35736342749209) (lf 123709085556881) (lf 14228185172) (lf 35736342749209)) (node (lf 102815948431523) (lf 123709890928797) (lf 117659287601196) (lf 102815948431523))) (node (node (lf 22541666164741) (lf 32438948806682) (lf 62129789829200) (lf 126458870415456)) (node (lf 118209782210711) (lf 43985364631620) (lf 3244315) (lf 118209782210711)) (node (lf 123705863938193) (lf 120960776315028) (lf 12215058456) (lf 123705863938193)) (node (lf 3288719403) (lf 9371954918371161129118) (lf 131953475846196) (lf 3288719403))) (node (node (lf 647199) (lf 864795044384964764) (lf 2089087) (lf 647199)) (node (lf 10404369013426501148690) (lf 12175328519692063703106) (lf 3260747) (lf 10404369013426501148690)) (node (lf 29139809902597) (lf 136903762043093) (lf 12215091228) (lf 29139809902597)) (node (lf 35737416605713) (lf 884772) (lf 105565599039546) (lf 35737416605713))) (node (node (lf 3288604689) (lf 140200551866527) (lf 16712081601) (lf 3288604689)) (node (lf 1302559) (lf 778319) (lf 10201653272) (lf 1302559)) (node (lf 127005875314855) (lf 14967087323) (lf 109962437656616) (lf 127005875314855)) (node (lf 3959840803) (lf 7449960491) (lf 131954281152576) (lf 3959840803)))) (node (node (node (lf 1409392645) (lf 16711590057) (lf 69826572574767) (lf 16107823216)) (node (lf 46732801187861) (lf 13691846853) (lf 3195149) (lf 46732801187861)) (node (lf 35736342732817) (lf 6107603027) (lf 15033491552) (lf 35736342732817)) (node (lf 1053944579064422562) (lf 53332690034775) (lf 139649520484396) (lf 1053944579064422562))) (node (node (lf 40134926016521) (lf 855787295844155546) (lf 62129655382064) (lf 131956831289446)) (node (lf 18143619768341) (lf 43985364615176) (lf 3195179) (lf 18143619768341)) (node (lf 2885984291) (lf 52232641470487) (lf 10201194520) (lf 2885984291)) (node (lf 4228243499) (lf 436900847076114464) (lf 12886392896) (lf 4228243499))) (node (node (lf 1433745) (lf 69823350956091) (lf 69826908110942) (lf 1433745)) (node (lf 119859250970779) (lf 128657491869900) (lf 3244383) (lf 119859250970779)) (node (lf 3557138469) (lf 136904298930389) (lf 116558702215196) (lf 3557138469)) (node (lf 62126769446929) (lf 7248314404) (lf 116560715481146) (lf 62126769446929))) (node (node (lf 7674638256168252833928) (lf 35738356162593) (lf 139654621561024) (lf 7674638256168252833928)) (node (lf 2080595991) (lf 1827023) (lf 11543085063) (lf 2080595991)) (node (lf 26940786663433) (lf 53332555817045) (lf 117659019165736) (lf 26940786663433)) (node (lf 29140413874196) (lf 7584194667) (lf 14362001475) (lf 29140413874196)))) (node (node (node (lf 73735) (lf 16711688345) (lf 110620845065368920025317422) (lf 123159530176596)) (node (lf 117108525703317) (lf 98531217785703672605851654) (lf 3244303) (lf 117108525703317)) (node (lf 53330676293657) (lf 46734814781461) (lf 2031623) (lf 53330676293657)) (node (lf 486415151055323148) (lf 69825498701855) (lf 12080144436) (lf 486415151055323148))) (node (node (lf 110512261177481) (lf 106115557187741) (lf 679987) (lf 139654083887216)) (node (lf 13745371906056) (lf 128107668906181) (lf 3309873) (lf 13745371906056)) (node (lf 1400995) (lf 531472590289027094) (lf 123155503644696) (lf 1400995)) (node (lf 16040452263) (lf 15101321425) (lf 1695926) (lf 16040452263))) (node (node (lf 927837191354318982) (lf 106115691405495) (lf 140203706269886) (lf 927837191354318982)) (node (lf 414348759850500108) (lf 15906513101) (lf 3285391) (lf 414348759850500108)) (node (lf 99517413499043) (lf 136904298930329) (lf 16644276252) (lf 99517413499043)) (node (lf 132503030849709) (lf 64878098825254) (lf 139650460008506) (lf 132503030849709))) (node (node (lf 1220629) (lf 4362469408) (lf 3187075) (lf 1220629)) (node (lf 10805829783) (lf 62127843418185) (lf 1490951) (lf 10805829783)) (node (lf 216195324652584968) (lf 6510321749) (lf 16644374568) (lf 216195324652584968)) (node (lf 12953510069) (lf 7584194637) (lf 2031683) (lf 12953510069))))) (node (node (node (node (lf 548899) (lf 12953510041) (lf 892973) (lf 131954818023496)) (node (lf 46732801122323) (lf 5167980613) (lf 3285391) (lf 46732801122323)) (node (lf 14966579351) (lf 62128917192721) (lf 1105987) (lf 14966579351)) (node (lf 10994736874783114616866) (lf 6241820701) (lf 11543273516) (lf 10994736874783114616866))) (node (node (lf 1368199) (lf 34088820293674) (lf 9372022478413690945710) (lf 123159664394326)) (node (lf 47830433718291) (lf 1035945575865442438) (lf 3227927) (lf 47830433718291)) (node (lf 123705863954589) (lf 50583239688212) (lf 92369177608216) (lf 123705863954589)) (node (lf 8707709974640019669132) (lf 140202833862871) (lf 117659824472116) (lf 8707709974640019669132))) (node (node (lf 112711552966797) (lf 103915996946589) (lf 1684415537855905878) (lf 112711552966797)) (node (lf 32437539397651) (lf 876623) (lf 3162443) (lf 32437539397651)) (node (lf 3557072931) (lf 122060220711062) (lf 92369446043676) (lf 3557072931)) (node (lf 62126769446959) (lf 1925283) (lf 16107618416) (lf 62126769446959))) (node (node (lf 2214731785) (lf 105015911309471) (lf 17114734785) (lf 2214731785)) (node (lf 8117414157133615939732) (lf 14832738445) (lf 3187075) (lf 8117414157133615939732)) (node (lf 56628003282983) (lf 6376087579) (lf 102265856147496) (lf 56628003282983)) (node (lf 3959857203) (lf 132506789159081) (lf 117660629778496) (lf 3959857203)))) (node (node (node (lf 872488965) (lf 16711606425) (lf 62129856929895) (lf 15034081376)) (node (lf 46730922074117) (lf 5704818693) (lf 3178761) (lf 46730922074117)) (node (lf 53330676293663) (lf 132506252353737) (lf 14362001415) (lf 53330676293663)) (node (lf 129205167038635) (lf 123709890863261) (lf 123156845821996) (lf 129205167038635))) (node (node (lf 40133852209157) (lf 855787295844155546) (lf 62129789829168) (lf 131956428636256)) (node (lf 819742003801809030) (lf 360328107062231048) (lf 3178785) (lf 819742003801809030)) (node (lf 8265006124671624741008) (lf 118761551593620) (lf 102264782405656) (lf 8265006124671624741008)) (node (lf 3288719399) (lf 1843297) (lf 16644472884) (lf 3288719399))) (node (node (lf 647215) (lf 1564735) (lf 69826975227967) (lf 647215)) (node (lf 102815008792731) (lf 1794253) (lf 3342667) (lf 102815008792731)) (node (lf 3557105701) (lf 136903762043081) (lf 105563585773596) (lf 3557105701)) (node (lf 62126769446957) (lf 7248314404) (lf 12482797626) (lf 62126769446957))) (node (node (lf 5436088337) (lf 140200551833775) (lf 16711950529) (lf 5436088337)) (node (lf 2214846491) (lf 909391) (lf 10469212167) (lf 2214846491)) (node (lf 8486285992611741450374) (lf 14967070875) (lf 11274936360) (lf 8486285992611741450374)) (node (lf 1482805) (lf 60480388161578) (lf 16644571200) (lf 1482805)))) (node (node (node (lf 2483134469) (lf 16711590041) (lf 69826438324327) (lf 2031695)) (node (lf 46732801122309) (lf 1630279) (lf 3244301) (lf 46732801122309)) (node (lf 53330676293661) (lf 5704933395) (lf 15435874311) (lf 53330676293661)) (node (lf 1417261) (lf 69825498701915) (lf 12215287860) (lf 1417261))) (node (node (lf 40134926082057) (lf 103366643761306) (lf 8892402629997261095088) (lf 16644882534)) (node (lf 18143619751945) (lf 114912455614661) (lf 3309867) (lf 18143619751945)) (node (lf 11208532131) (lf 65427317907479) (lf 13892780056) (lf 11208532131)) (node (lf 4228243495) (lf 53332622835744) (lf 1491011) (lf 4228243495))) (node (node (lf 1302663) (lf 69823350956079) (lf 69826908110910) (lf 1302663)) (node (lf 1286173) (lf 5436448837) (lf 3277151) (lf 1286173)) (node (lf 3557072901) (lf 136903762026697) (lf 117658213859356) (lf 3557072901)) (node (lf 91882494582086001678942224) (lf 1892455) (lf 123157785346106) (lf 91882494582086001678942224))) (node (node (lf 3422724115) (lf 4362584112) (lf 139654084690112) (lf 3422724115)) (node (lf 4228112411) (lf 1958095) (lf 11543830572) (lf 4228112411)) (node (lf 26940786647049) (lf 6510321755) (lf 123156577386536) (lf 26940786647049)) (node (lf 3557064724) (lf 893035) (lf 15033172035) (lf 3557064724)))) (node (node (node (lf 188423) (lf 16711491737) (lf 140203907735787) (lf 126458065109076)) (node (lf 117110136348821) (lf 98531217821735768159698950) (lf 3260687) (lf 117110136348821)) (node (lf 53330676293649) (lf 50583239802948) (lf 2031751) (lf 53330676293649)) (node (lf 486415151055273996) (lf 69825364451415) (lf 109963242962996) (lf 486415151055273996))) (node (node (lf 1155085) (lf 103916399665325) (lf 7919517746) (lf 17047683198)) (node (lf 17593863946248) (lf 7969930299079227113608) (lf 3277119) (lf 17593863946248)) (node (lf 1351717) (lf 531476438915268630) (lf 126454038577176) (lf 1351717)) (node (lf 8781505959783715651750) (lf 15101321377) (lf 14228570196) (lf 8781505959783715651750))) (node (node (lf 1187857) (lf 106115691405487) (lf 17114800369) (lf 1187857)) (node (lf 414348759850450956) (lf 14832738501) (lf 3309935) (lf 414348759850450956)) (node (lf 99517413531813) (lf 9150562459341049888920) (lf 139648446742556) (lf 99517413531813)) (node (lf 97318390276241) (lf 1071984270166769830) (lf 109964048269376) (lf 97318390276241))) (node (node (lf 15944596496403) (lf 565315) (lf 3195139) (lf 15944596496403)) (node (lf 12819112095) (lf 62128917192781) (lf 1491079) (lf 12819112095)) (node (lf 26391030841352) (lf 53332555767837) (lf 139649252048936) (lf 26391030841352)) (node (lf 12282405033) (lf 7584194605) (lf 17046683715) (lf 12282405033))))) (node (node (node (node (lf 9518817198302440767492) (lf 16711688375) (lf 132507057873069) (lf 16644636744)) (node (lf 29139004497941) (lf 5704851525) (lf 3293443) (lf 29139004497941)) (node (lf 1318945) (lf 101553310987325458780586000) (lf 13422362631) (lf 1318945)) (node (lf 10994736881380318601250) (lf 6241755165) (lf 11543371820) (lf 10994736881380318601250))) (node (node (lf 1630343) (lf 34088820293658) (lf 1974385) (lf 16644751446)) (node (lf 47830836387863) (lf 1646665) (lf 3277079) (lf 47830836387863)) (node (lf 88521223381137) (lf 120960776315076) (lf 94568200896536) (lf 88521223381137)) (node (lf 8707709976289488437388) (lf 140202833862815) (lf 123157382692916) (lf 8707709976289488437388))) (node (node (lf 253969) (lf 864795044787683500) (lf 2040041) (lf 253969)) (node (lf 50031738724379) (lf 876611) (lf 3195211) (lf 50031738724379)) (node (lf 29140078370853) (lf 123709622509781) (lf 94568469331996) (lf 29140078370853)) (node (lf 35737416605737) (lf 15705358498) (lf 2031798) (lf 35737416605737))) (node (node (lf 3288473609) (lf 140200551866551) (lf 17114603713) (lf 3288473609)) (node (lf 8117414157133615939724) (lf 663631) (lf 3219847) (lf 8117414157133615939724)) (node (lf 10846892702916925472774) (lf 6107586587) (lf 105564391079976) (lf 10846892702916925472774)) (node (lf 3557187619) (lf 1925227) (lf 123158187999296) (lf 3557187619)))) (node (node (node (lf 1409359877) (lf 12953493673) (lf 69826572574827) (lf 15435874383)) (node (lf 46732801155093) (lf 97926090784102505085681668) (lf 3227913) (lf 46732801155093)) (node (lf 35736342732825) (lf 132505178546321) (lf 14362402902) (lf 35736342732825)) (node (lf 102816082649251) (lf 121510330736797) (lf 131952938975276) (lf 102816082649251))) (node (node (lf 22541666230281) (lf 104466222637226) (lf 508967238280806448) (lf 16644833376)) (node (lf 963857191877664902) (lf 40136872591368) (lf 3211559) (lf 963857191877664902)) (node (lf 1335331) (lf 120960574849172) (lf 105563317338136) (lf 1335331)) (node (lf 4228259887) (lf 53332622934096) (lf 139650057355316) (lf 4228259887))) (node (node (lf 9961593105864873607174) (lf 35738356244527) (lf 69826975096895) (lf 9961593105864873607174)) (node (lf 120407194837147) (lf 1925325) (lf 3178833) (lf 120407194837147)) (node (lf 2751766533) (lf 136903762043033) (lf 10469531676) (lf 2751766533)) (node (lf 35737416572945) (lf 557092) (lf 12482895930) (lf 35737416572945))) (node (node (lf 5436219409) (lf 140200551833759) (lf 16175079617) (lf 5436219409)) (node (lf 4228128799) (lf 1712335) (lf 11274616839) (lf 4228128799)) (node (lf 1384489) (lf 122060556427418) (lf 13892911144) (lf 1384489)) (node (lf 3557179428) (lf 1941613) (lf 139650862661696) (lf 3557179428)))) (node (node (node (lf 4630814725) (lf 12953395353) (lf 69826438324271) (lf 2031823)) (node (lf 83418980732527781374738436) (lf 56630687899719) (lf 3162383) (lf 83418980732527781374738436)) (node (lf 35736342700049) (lf 6107619411) (lf 16107044871) (lf 35736342700049)) (node (lf 216197523944275980) (lf 69825498701911) (lf 102266661453876) (lf 216197523944275980))) (node (node (lf 79791760605864921497911300) (lf 104466155389082) (lf 974931) (lf 139653412798566)) (node (lf 144128933447761928) (lf 110514274869385) (lf 3178801) (lf 144128933447761928)) (node (lf 11476967587) (lf 531476438915366982) (lf 116558433779736) (lf 11476967587)) (node (lf 7449600047) (lf 53332488618016) (lf 13423263816) (lf 7449600047))) (node (node (lf 1433735) (lf 69823350956063) (lf 69826907979838) (lf 1433735)) (node (lf 144131132739452940) (lf 6241787981) (lf 3318163) (lf 144131132739452940)) (node (lf 95119098552483) (lf 136903762026649) (lf 123155772080156) (lf 95119098552483)) (node (lf 97318524526761) (lf 64878568857670) (lf 131953878499386) (lf 97318524526761))) (node (node (lf 5570207763) (lf 4362584096) (lf 136355549806784) (lf 5570207763)) (node (lf 4228112407) (lf 1712209) (lf 12080021511) (lf 4228112407)) (node (lf 216195324652584968) (lf 6241869909) (lf 126455112319016) (lf 216195324652584968)) (node (lf 103366241058964) (lf 7315742765) (lf 15435874371) (lf 103366241058964)))) (node (node (node (lf 319495) (lf 864791196094234776) (lf 140203907735783) (lf 131955623329876)) (node (lf 116558702772373) (lf 127008023060679) (lf 3293455) (lf 116558702772373)) (node (lf 87046200935750735069642768) (lf 50583239802900) (lf 17046683655) (lf 87046200935750735069642768)) (node (lf 95119232770189) (lf 69825364418591) (lf 12080242740) (lf 95119232770189))) (node (node (lf 9887797112474236461060) (lf 103916399665309) (lf 8523800679) (lf 9887797112474236461060)) (node (lf 17593863929864) (lf 647245) (lf 3178821) (lf 17593863929864)) (node (lf 29139809902627) (lf 122060287959238) (lf 131951596797976) (lf 29139809902627)) (node (lf 1450033) (lf 8302034753247350751392) (lf 14362787926) (lf 1450033))) (node (node (lf 1140957193) (lf 106115691405471) (lf 17114800353) (lf 1140957193)) (node (lf 88521223397525) (lf 15906480325) (lf 3342703) (lf 88521223397525)) (node (lf 98967322140834) (lf 9150593986187843141784) (lf 94569274638376) (lf 98967322140834)) (node (lf 132503030833321) (lf 132506789404841) (lf 12885549120) (lf 132503030833321))) (node (node (lf 29138736029715) (lf 581699) (lf 3227907) (lf 29138736029715)) (node (lf 10671579287) (lf 62128917192777) (lf 12482723847) (lf 10671579287)) (node (lf 26391030824968) (lf 6510321741) (lf 98967589650476) (lf 26391030824968)) (node (lf 12282405017) (lf 7584194637) (lf 13422420040) (lf 12282405017))))) (node (node (node (node (lf 1335431) (lf 12282306713) (lf 132507057627309) (lf 14362001487)) (node (lf 46731190542357) (lf 4899512325) (lf 3326211) (lf 46731190542357)) (node (lf 35736342749213) (lf 101553901283135817486237712) (lf 1105999) (lf 35736342749213)) (node (lf 102816082665643) (lf 121510733455517) (lf 116559775957036) (lf 102816082665643))) (node (node (lf 1122313) (lf 34088820228122) (lf 62129856716849) (lf 139652339056726)) (node (lf 10256777031044682629126) (lf 44535120453701) (lf 3195163) (lf 10256777031044682629126)) (node (lf 106113677893777) (lf 990910679573102740) (lf 98966247473176) (lf 106113677893777)) (node (lf 1433647) (lf 140202699612319) (lf 126455917625396) (lf 1433647))) (node (node (lf 647185) (lf 864795044787617948) (lf 2040025) (lf 647185)) (node (lf 10404368998033204142098) (lf 876635) (lf 3244363) (lf 10404368998033204142098)) (node (lf 3020234789) (lf 119311441764553) (lf 98966515908636) (lf 3020234789)) (node (lf 62125695672361) (lf 884804) (lf 17047142526) (lf 62125695672361))) (node (node (lf 5435957257) (lf 140200551866543) (lf 16712081633) (lf 5435957257)) (node (lf 8117414157133615890572) (lf 647239) (lf 10200743943) (lf 8117414157133615890572)) (node (lf 10847144907794593103878) (lf 423388948615282714) (lf 11274838056) (lf 10847144907794593103878)) (node (lf 3557187603) (lf 7315742763) (lf 126456722931776) (lf 3557187603)))) (node (node (node (lf 2483101701) (lf 16711688373) (lf 69826572574823) (lf 16107044943)) (node (lf 29139004465157) (lf 117111747322053) (lf 3178765) (lf 29139004465157)) (node (lf 53328528777241) (lf 5839167571) (lf 15033171975) (lf 53328528777241)) (node (lf 129205167022243) (lf 1826911) (lf 16644407340) (lf 129205167022243))) (node (node (lf 40133852274697) (lf 104466222637210) (lf 62129789599792) (lf 139653010145376)) (node (lf 1253401) (lf 43985364631560) (lf 3227943) (lf 1253401)) (node (lf 2617548835) (lf 1761367) (lf 10201096216) (lf 2617548835)) (node (lf 7449485359) (lf 53332622934048) (lf 12483739706) (lf 7449485359))) (node (node (lf 1187975) (lf 35738356244511) (lf 69826438225983) (lf 1187975)) (node (lf 120409073885339) (lf 1925339) (lf 3342673) (lf 120409073885339)) (node (lf 29140078338053) (lf 123709622493385) (lf 10469629980) (lf 29140078338053)) (node (lf 62126769446953) (lf 7248314404) (lf 13893058618) (lf 62126769446953))) (node (node (lf 11879587985) (lf 1581121) (lf 139654621692096) (lf 11879587985)) (node (lf 6375612447) (lf 1695943) (lf 11275395112) (lf 6375612447)) (node (lf 26940786663461) (lf 1810525) (lf 116559507521576) (lf 26940786663461)) (node (lf 3557179412) (lf 7584194667) (lf 13422362691) (lf 3557179412)))) (node (node (node (lf 1105927) (lf 16711688361) (lf 69826438291503) (lf 17046683727)) (node (lf 99516339658901) (lf 98530627489893313900199942) (lf 3211535) (lf 99516339658901)) (node (lf 53328528744465) (lf 1744981) (lf 16107233392) (lf 53328528744465)) (node (lf 486415151055323172) (lf 53332690001951) (lf 105565196386356) (lf 486415151055323172))) (node (node (lf 110511187435657) (lf 106115557187757) (lf 974899) (lf 16644964464)) (node (lf 17593863946260) (lf 119310502125705) (lf 3244337) (lf 17593863946260)) (node (lf 1351843) (lf 531476438915366934) (lf 117657945423896) (lf 1351843)) (node (lf 12819243183) (lf 15101321433) (lf 1491023) (lf 12819243183))) (node (node (lf 1433759) (lf 11732696719070832476190) (lf 69826371108926) (lf 1433759)) (node (lf 414348759850500116) (lf 7315529805) (lf 3342687) (lf 414348759850500116)) (node (lf 99517145063587) (lf 136904298930377) (lf 131951865233436) (lf 99517145063587)) (node (lf 106114751783085) (lf 64878568857638) (lf 16644522042) (lf 106114751783085))) (node (node (lf 1812127763) (lf 35738289045536) (lf 3162371) (lf 1812127763)) (node (lf 6375858207) (lf 53331750395977) (lf 12080701492) (lf 6375858207)) (node (lf 26391030841380) (lf 6241869853) (lf 131952670539816) (lf 26391030841380)) (node (lf 104465886920854) (lf 925805) (lf 16107044931) (lf 104465886920854)))) (node (node (node (lf 581639) (lf 1116998272785121432) (lf 9372026984762366017742) (lf 16644735060)) (node (lf 116560313385109) (lf 963883583378350214) (lf 3326223) (lf 116560313385109)) (node (lf 88521357631641) (lf 46734747664404) (lf 17046757502) (lf 88521357631641)) (node (lf 6936768500368374268044) (lf 105784551419033653416149022) (lf 13893009460) (lf 6936768500368374268044))) (node (node (lf 9887797121270329483268) (lf 103916399599773) (lf 8523800663) (lf 9887797121270329483268)) (node (lf 10268876937) (lf 630851) (lf 3227975) (lf 10268876937)) (node (lf 2751766563) (lf 122060287959190) (lf 16644243480) (lf 2751766563)) (node (lf 35737416622125) (lf 1925351) (lf 15033876576) (lf 35737416622125))) (node (node (lf 2214731789) (lf 140200686117051) (lf 17114800321) (lf 2214731789)) (node (lf 86322065875085) (lf 13758931085) (lf 3252619) (lf 86322065875085)) (node (lf 1368103) (lf 1794139) (lf 98967321215016) (lf 1368103)) (node (lf 106114751766673) (lf 128108608430249) (lf 13893107776) (lf 106114751766673))) (node (node (lf 46730922074131) (lf 680003) (lf 3252619) (lf 46730922074131)) (node (lf 12819095707) (lf 53331750363153) (lf 12483354682) (lf 12819095707)) (node (lf 8560081976655523119240) (lf 6510321693) (lf 12215222316) (lf 8560081976655523119240)) (node (lf 16711606453) (lf 7584194605) (lf 117661166649416) (lf 16711606453))))))
set_option maxRecDepth 524288 in
private def p2296198 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b9612981c304ed1b4e08d827885530e5437286d305060aa23a9c11904ed1b8e0e786e285b70b6c1944751802200fa3a7c10b04e91d3604383830639127e1a4833c83e3054c0f8416387ae0f540b1849f052d1b56148832487eb0fd436a470f814a028c23f46b7887e0e54228468986f20a14344869f0e8e0c6c20083f3087210d418986b705921c3c0a684868e97100c36a4749810e0434343474786220dd418d467786f20c8a32fc1cf0cbd0c0e18181170ced1d160ac86688e87073c34140eb849e09d407582248e83052c0f9473f838a1a0a39ec1c104a609ca39dc4b1092d1ce60f187150e2e1cd432581ed092e01f4044813d01f51cde05380ba8e6b0734399c11504f11cc62ab82430b191cbe20684528e5b161427885830ccd1cae08a84848e53042413a472782fa04bc0bd469787d2060a182c69706091c960e782728e47052c3404721838e073c2c0471f827e0f2238ec11304e90dc61b883ae8e37006c00c80ba85ab0b5416983228e330b9417483b28e2f042412782748e2b070412682728e270bac17484508e2309fc21d470f827e1adc21d470d8ada0b4237fc17b0dfe02e2385c4af02cd1c2605080b68e0f10341f7c3ef08551c1621f86248e070f04336470184a21a4a37fc15f014207da37ec14b07911bee051847c815302a41a046d78dae02da37cc14503e51bde129825509091bd60b782788de7094437546f18b3e0b42377c119021a1552178c5b905a102a605482f106791bb612882728dd710fc32b46e9887a103c22946e7890a127414c46e587260e6433346e3806605f2370c40908551b7e189831c8dbb02340f746db85420f0417746d9838a09ca36bc6ad075d1b560a383c88da70b9c24f829a8d1b051c34646d186fe044c06b450d8ad6159c23f430d83860fc433341a5847e069201bc037061a01c2131c1e503ce11f2118c0cb04c608c20efc2650459075e11b81d703be06da115c3f70aed06de0db822b00b114260a5854289bf062426f44e98342101416844e58a220022271c4e90011138627d800889bf142400444d98a1a002226ac51f001113162778008897f141c00442ef804a0022151c2ef05450a7e177829e85430bbc150429b85ce0a6a14cc2e705310a5e1738296853709f414d429984fa0a6214bc27d052d013626a804c800b1354002448189b21202257c4df095d128e26f84a2893b137c25f449989ca131207dc4e501f512462728490892b138c24a444389c2110a026c49d0099125624a804c890b12640264005890a0012240c4810009122e00c848a88430d2c3394167803a059a0b2c01d02c90c1e172830688330bac20c43a185d20e821cfc2e9073d0a3613d828c806b006401a429b803e0a6a14cc01f05310a5e00f8296860b0b9418240a78036029a056c021015902ae01080aa82d7008c0b543a985e61082178c2f10751107e179841e88470bcc211410185e2040224dc49b00991b3e0f381e5029211f223dc08d0c9503ee23d800480df01bc07d46cd829615920ecc1e103b20162365c13700111b2634d81ee85c70b8417181a08d8f008401181f68b9f0e8c22c44ff8b9e13fa362c14b0a45098611f82608d87097c11646c1873a0e6c33344ab89560132153c3ad054e0cd2255c49509c612aa35fc09103dd1af620783d68937136424d46bb847e1ae60c5822c8d6f0c641e646b5861e0c72359c023004a0f6a135c26b04da016219cc30f06711ac601080088d5f10dc0f744ff89fe0162356c0a1071e0cfa265c1550312067a1c8c31507220cd223bc4e308ee0012246c4df09190b2626582c88d5708ec0fa46a9829605f2353c2090b8d1a961c4834f064d1a8e17f82ae856b0ad4195440b8816190a350c37906391a7e14283c68d3b07c434dc439063908ae065822a892f125c02646998086068a34bc04d099a138c24a469585fa0ed2263c4c705911a4e08682748d230a141e8468f823202da346c3fb07911a2e0e782788d130a141914687806602f2264c08d063d120e164848309911a160f186528d07046413c4681811a07ca250c04d04ae126c26c84ba812b001404a847709c61282261c3c1001111e623c84c305910dae0e8830308610406080836b075119fe18783368cfb052c2d5467b831208b2130c26100b2032c131822e84c3061c130432186220dd419044c5898a0b2233cc23b045d0986130822c84b7062411941b784b606da32bc39508a90f9e32b822c83ab075402c426784ce08b20cac19503360f9c0c2467786f20ed233ac3c305a119ce14e834084bb0ffc0cd41b784ba016207dc1b701f60162338c37f01b519be187831e894f139425345178a2e0022336c51b001119ae27b800889e713cc00444b189ca12c2334c50100110b6e16d82908ccf0134164849709ca1312332c2810655198e1a8866187120ca21bdc37b02260eba09cc1390011197e08682788cbb009c05d448b809a00d424a84e30915196e04d81f48cb308f40fa4657831200220d2c0410349127e2608489809a122424f465586fe0eba329c14503d919460a881ec8c9f078c326c14b03d9192e0f181ee8c93046413a4647826e0f1223fc005009a11ec272849688fb001423f847c8c8b078c0f64643800a0b2423e84df098d121e0028489090d190602681d3092a138c25a41238252048c02c463f850a0c6a31ec1cb04e5) (q (ReplayFast.packedGroup 6 0x145a299c3c109c90bbe21e879a82730bbc09c44af875e113413a446f886e1932080c101045d11161e083470d6219ca20fc28509910fb625786f6867b050c3ae433183a21cca179c11b0ea90bb60e5823085c70a5419a42dd83861d72090c5b9024215b4104861485b30a241e3425b866210ea090c1210c29023e04781f282cf1dfc0b34189854e098c04181ee824306242cf814b0f1a0482118c3ff0855075e0e78790824318540908533041616e2090c1d70bbe185430884670c16046409082ed05e6111421981bd04f1075e30a82050b7104d609a81f483ab0d1419e41bb813619620dbc11b0911068e14a83a0833f051c0bb4121824218520b5c16b03ed048609083ed0dfa167c0c4c1ff0b7105561288274824315b430a82090b7103fe0e28145032d02fe1e0806e813f03d405b406f847e001c0c487a904b601bc11880bf0e16027a072c61d0b5214f43ac862a817f076420381a0813f08fc3d4818900de08c40ea81df04b60b34003841f013e02fc0ff846e817f08fc07280bf07da06840de82730bce17b437485e881cb08fc09d87b1033e0b7439287b6817f0c9405f87250dfa16a204fc259013d02fe2f387ad0bd101be12d82cd047e001c0c487a900de075c36181a1080e107c04f824b0f6a170a04fc189047e1ea400381d7033e0564099825b03420b641718137037606dc090807101ce02fc04f406f84b608fc00381890f521e9c33a806f01fe05540ea81a30196039207fc0ff0ac119d60c487aa85bb076416e40ff8cea03fc2e14675847e19ec12587250b61096e12d86748f6f08fc09d819f03ae052c2cb47b58b821ba42e347b38296169a3ccc08d06f21a72170c43f0b45039617080e48e17092c33d44cb8e161bda09bc3c1047e04dc33d41db881e1e420eac0070996076c0ea4137826e03fc3cc47b18aee052c2d447af87ee18da3ccc24b0f3209942e247ad8dd21c942f647998c7618cc3748636864b1e342bb4137826e0d4c192475387120ef216ec5770af61ba42ba4137826e0d4416e4137826e0d5416e44e98b52073c2af40ff831208fc116823301fe1ea4003825b03b213a209bc23f026e19ea29bc573039e18aa09bc23f0f52062429b8137034514de3d680070f5e03fc0ec818903ae06f412587b1047e1d4c0ef83c10a6e09cc3cc4753800e0fb43d687af01fe07640c481d7037a092c13987530bc91ec61a483248ea71d4c2e147af831208fc11947538b6a0bf421845378c4614dc3a985e28f5b1ea40c4823f0f5704dc0cf47a984b61ea23ccc5e90bb617b43cc85e68f53010c33a44e98342101c274469982b212f2192c25b05ba1e9433a40e1864a038419542dd831208fc16d82dd064a038411942dd831208fc14882dd026e1a623d3c23f0cf50f461fb83d08f4b0a3c1c683248f47147422e850e8f43171c3cfc45d0b7d1e5631d862d08c218da018c0310d45023e047826284b708fc067825a80ff01fc36f467f80860682178c67f05e11e1e0a881f28d6f100c0a3819a8cff08b40c784e08ba30e341c382f089bf11a42e244cd819e08ba11ac49b094a029a09cc341093e00840808139046912ae34181c50b0e052c12580af03e619143c385d10aa208fc26f822c854f052409e847c823b12ac08e429986f21adc187843f072a0cd418d82a70dd606d433f80f505d6006c1d783ad00d6121424e829905a61254266840f060d1e0638c87808e1f09ec3ca445180361c3a146c43f08a108e613d828c836f08e40db450d89da14323c4c78f0f110a8e30a82d0804b009415142a1804a0a822ebc3690bad1e761398279049a046c242466580f219923cdc7030c65103611681890cd90f1635c83c485530bf41fb83ad073210a41da840d0822045c15442cb804200941a0429f804a0a7a054c49f059602a23ccc40f0f091e5e17f811b07691e5614182870c851e4e1958281078d0b6e16d832a815b03e40564417887a094c20b84528f230fdc21544f382ae13ca3c7c46708d617a23c6c3f707911e2e1cc84548f131794234862a88ff10f435e41a9823609c41118131035211fa343c1190d0d03f607e80ac8d6b0e0c35a47878122021429a46c18042130a17cc43f08a6103420886d505f20c0436084548f0b0a5421f83d48cb715fc0a28560897b090c32d428d88ee12f41464783864a0a041e64781835a0ed41d7806d01ee12123bfc4af09090f5e0d781ab07ad0db60a1815304c603ec040c08103dd049e0a1847c8243049c090805880cf01940338430819b03341b6477d825e07b23bdc34906511de60a181ec861b07441fe830c8eef0e7422a4775856610ca3b9c3f7078d1dc608c876f86f20eba055c349015502e605c876d80fe022c07d476b813619823b4c07901690da61b485ae8ecf0dcc26346d3839a1b4a3b2c1c708611d8e12a875c8ec302140f9475f83e607b404482628ebb125c24280fb04c601f40f7475b87ee1bf23acc3790d93023436446cf829605da2eac25304aa199a2e6c29508820f622e5c1d103860294250459583e61b3c0f744fd861e1a821b4c3690baa116c2ec84690b92082c29584670ba613f42e585cd03fe165410485630e8202240a5873503da192413186f68dab0fdc218436987ee07fc10485950dfa158a165c2cb06d21b52081c2fd076502ae1a0833d020602aa3abc495091e00f23aac1d104f1) (ReplayFast.packedGroup 6 0x16f20dbc1a901a60c5c3e187b5015e0b2c0db825104aa094c3dd87ab000316dc2d984f90afe196c32980010f7207ca0dbc1a901321ef43bd87c306561ed427c85b70ba20f9422a84530e4a1b6439e827304ea0e3c20485c30afe06dc0de849f080a137420c83d305420f843ba46e78d3219b20d4c6e70f6a06a42b046df81061b7a0d4c1a90f7a1ed427c85b30b6e1a6c1c947c18b1a02fc28b466b8afa02fc33541a98f7a1ed42dd85490f6a06a41c9c2130b2506a62db85b309f206a439e839283131cf4242818900e50e4e1b483930f811f1e38285d68f8b15fc33d84e0836f042c0db47c38f861ed41aa85c4826f04dc27047c38f6a16fc3de87b5069a16ec14c85bc8dcf1ed42d8406980d21b9a3a2c5810e8a07d23e0c6b10afd1efe0ac866c8f7b1ed42e247bb84a216ba3dcc1e503ce02523dbc4a50a8d1ed610584708b1315c43a585888f53073c37647a78656004603c81f2800305140e286bf0236125c2588001002207ca0d4c25103511cde28985f50c1a1a6e35780818d36079c04046af8e7a1a9413a86af04f11c2e28d82608e0b177c2c7401180220652373c06d07651b0e0e684848727051435f811b00e506a60f181a904e90dc61c98370895b03ec2568164890f0e0c24343ad872a0ebc1c8810b0236199c17b83ac84ff09f413f85f1072a0cd235fc1c504f1060e39d81828d5f073437b46a5820e0444242469b854e023a32ec0910e8119462c5863f817e1392173c2e70dcd023e04781ec835319143258273029206a225cc395094b044c32a448781221a6c35f407383da07cc03981e5012603ec23e84970dee1e2a0d4c0830351055e0ab866c889b04641bc8649089a0eba240c7050c750b8600282e10b59059e00e816688df01e418e44438406171220dc5d707bb163c075c5df0ab1001600280eb0b8900161ee80eb000a086c294440b88b6117431543df809e00221eec0eb08de15821edc45b0b8506a608581a885fb10d431f42b78b8e10fc2de40eb800a03ac10482a9840e14fa075c0eb0d8615e2075c005086e082c36281ec800b03ac21b80050dba187a002c0eb0f720014154863b062e1ea423080eb000a10dc3d781ef078e01e404282810d4a156215ac3ab0f290a7e07b84a0800b03ac31687a701d6001438582010b8905fe1c387b4820709940fb40058f6e1c2c0b680eb086e17e428c85eb0c5a0464081832f02fe109414f86050d5e022403e81ed0ca2050c0028481097212943418275035a074c022802f0e6d0a7e21280eb0206046428c85f90e1605b421b86af00f20224042807d0ab207b43288143000a12e43418275049606b40e9806d068e1e94194836f070e0ec4151838f083611620bfc0eb02fe18cc3db85eb0c5a046428c85f90c2618dc3578079011201f414f860505fa1a541be83730f5e1e340a1840b08510a7e0758103068e1ebc3c9417f8f6e03ac2f5862d02060f4c19780eb0a3217e4154843708861abc044807d0ef2121a081c0eb0e1610dc31284410c6617140b4810307ba10741ed829f0d5e01e40f686510276163c0ee817f056e0ad2081c0eb0c4a046428c85f90c2610dc31b83df0c0a0bf4357808900fa07b40a186d508fa070c0e88485072e040a1efc0eb0c6e1c2c22086330b8a05a408c85f90c2610dc1ef8683037a070c0e881ef03da022409d814302fe114432e47b981d61c0a3dbc2a901d618ea3d2c3470f491ed61c682d08f5b04b400447ab826e00223d4c61f0c660a84220862503ab0e8c0ea47a78eb2187a385c0eb0e1615e21e0c3c10eff0b2c004470b81d61b0e0f584370cfa07b2360c4cd05451846326857285df0bbc2eb450983961a0a223c15102961572075c611086e117407584470dba1862223c0eb0a1208243ac85ba81d71424104861108be16c4308845d08b6111c21b80eb0c560fdc0f780790f2503ae28482090c22116c2e18509041210dc0f681ef00fa021404485b70b6613e42a4865102861a0c2bf80fb03a2070c24b80eb0bae1ac605f84e08a13184422f84370a1219342b245098c22117422d843708de15ac2b384ed0ae615dc34181d10396070c2ae81ef03da0224042850902861d7407585d7017e1312339c6a70af5184615486a7055218442c884370ca615ea308c2a90d4e0aa421b86730c22156a339c2a90ce615ea33ac0bf09a919ce154851f0cb2048632785d6817f048405f406f824201ba09bc121026d0b4609082d084d7048413541d982420762130c12104c101660908058824704840914659824202fc004461b824202fc33446158c6a0f0426a460b8d8e0022177c1210ab602fc26a42a985520bba20fc2090ae10aa621b82a9083e1b742dd45b988ce170a20fc2a9087a107c2dc861a883f10fc237860b08420aa4104856f0ad210d420f42a9887a0aa4257c5c107821382154c46f087e182c1548437041215dc23384690ae6159408c84af06de1dec03c81ee855310dc30a82a90cb20e2430885488cb30aa423786590ac10aa630a846f086e082415483890a86184604281ee8553082421e846f087e182c308861506de11bc21e856b0ace13b415485728cb3085c212844908e51856237843f0c161dec03c86ae8c23184410485748c23082422285688c1715c410485bc8bdb175c2efc121017e19b22dcc4370db9167e233861c88431b04210456d8782))) (q (ReplayFast.packedGroup 6 0xeac30985190bf2059202dc25504a6017c02d8063030a14fc12ec6130a3217e41b4418580c6059e10385c4823b04540e8827680bf016c03185ab03f6171202dc16700c618dc031805b0e4a15e202dc18500c6016c2fc85190c260b8a02dc1cf04aa094c128806302e60eac2fc85190c26175c2e2869b0ab21a2c08e805f00b61c2c2c7814504b9059e03181670c6d0b5629e81fd0b85059e0b3818580c615e201ac08b006a02ea0b3c38b05aa018c0b983ab0c261ebc0b3861303090e2e031835f8b560c9629f830d83fa171216ac0630c6e04be2078791039e04ba13ec21b0422149a031c2d500c505960b2827c80c70c94186835f00c608241c543c7821210121c5c3f70e260e2c229827304ea10440e8810904f6164c3408153028613e43ae438b84a609542c984f90b660da634086dd02a6050c131875d00d61d521afc06304360ba6104852882cb09cc13a81d103860ba2097c40f07ee1e340ed842903a2070c17286bd08a600740978164864b018c190c2090b850c361088062860b115439a873d073a12120a6c14d08f902e639a8727092e114405c42ed821a021c05b406380c60b56233817280d70424395406380d615b403182d5046a157c176856b0ace13b422982750dba1a042088109022a07940a9875c85db095412986dd0d0207940f381530662143216ac71305aa1c920b3c4530822073c0b983ab04ee1c7c2188109022a00b40b3817a84f709ec1e342d580c601ac0b983ab07a606161fb81cf04f21cd412a82530e3e10c4016817b003a132a016c01901660b5401640638e26018c0c2427d88a611541398275082203bc0e8811c80c71c9403184e7041613e2031c0630a52084c3ad859280c7095412981cf02e60eac13e820b0a5e1a6c13c811d00c61aa213ec1ff0303082c293406b80d613b42b3856b0aee15d411a855f030a1ba4207825104a6095417681d10dee09f4182830d03a2125c25881cb09320fac0c081e50db909f6046827d03e50bb6176830587021b22176c7330d02103c37b827d07de175213ec08d0dba0c8400ac01504c50616291813d84161582035c06b00de170c10583f50a7901be0ff85c280d701bc13e820b00d6144c30685f50b4e0f5429d406b80de09f410581cf0dda01ac1b4402d805a00cc182406b8e2601ac0e7840f05da061409e42ed803200740bd413d8e4a0954129813d081e1c94129825507da092c17683250d7608fc20782ed039e10ac392825304aa0c941f683fd07e205cc13c8735020a17541af837506221bc41c5804308de039a192c57d0b0613c42c2813c80d7103c29384e70a5e14c4035406f842607fc2e0840f0a520bb432f857f0a921ea41b4806f09c109f62e084f90b6e16cc2c9872504a6095409e85b709f216cc207806b839e1a6c0b983ab04f209f4035842e8457157c2ba8577081e15ac2b384ed04560c942158153028607440e187630dd10fd62d4808d0f6207ca1f6c65f0a8e13ac2a7854d07ab1c94171c25304aa04f213ec1cf0e7a1c9413c8255023905961f68164830b09f41ea4179861e0b8a0abc1570af1056e0a383f50e3e05e40cb818500321cea0acc15902b613ca0acc1590ab911c63df858e880b045424b43cf83fe16fa0b9c44904de0c5c039817306e3169414cc5bf03fe18b211ac1ff0ac105ce0b9844904de0c5c03980010a4e19241378449062e01cc0b985ab02e61124137831700e610120b9c2350c9208d41b8825504a60a642e2861303f605cc2bc4299842207fc324825304aa16dc2b0817382320de414c87350d0601fc0b9801b017508d6224826f000214fc13784490969006e00d823486e3112413783170ba21124137831708e2194c0398371079d05660ac84c48cb7094432c85d686e31a0c08c81ff0b6e16cc27c82110ac2095412981cd039e0dc2329c44904de0c5c32485d08bb71f042ab4029811600a22e8c07308e20f3c25ac001095707fc2944495817e138a1e7c3cf080b164c00085270412157c1bc807f0e6a1dc41ca825304aa16742cc84f509ee1bdc24b84a3014e1a3c3d6876c879f0004324852686e31224267837906e20ed41698667060e0fcc34843998afe1ac42a442d783f615e2005c00b0ead04b6096866c85a70b4c16b83ce80e701cc2f080010bca1d642964261850a176a039c001080a01cc29a86190c9216ec2558189841215ba08dc75f0e6a1bda039c40508ae01cc08d818883c31a040a581a5841215ca0c4c7230ae6052610485be828309840f081a48237101422b875900e500a601480bc80e7000429c807304aa094c294820909ce14bc29885230da60622039c37909ce14bc298845508a60e640a4816d04e61b7c08d81af00e6125c24a84b50282074a0a4c37908aa0e64273852f0a62148c39e811b031104f6340813d02921cd43ae418980e605240c44457884a11ca202c61f000218b41f0c7590a7d00063da80010b8d032625480c8872719d42c8407580ea10ea1b6c27901021b0a174c107011d07c60e8808f892e12141b6808e8283053c0a080fa80031ef410d80008237046c13b81b780da0ed2049c09303e106a617582e908ad04de131814103d900063da85bf0f6a16c43da856100021ef43da839280031ed400084f90b6616dc34d8548800306a418b87b5015e034c0db825104aa094c3dd8137000106de0db87b50dd6) (q (ReplayFast.packedGroup 6 0x16d414683e905fd0a36002871304aa094c2d984f90b7a16fc1ca82af02a6050c1fa401f8b6a0a340a8815302860b142de801f0b710b1612a82530f7616dc2d984f909f615fc32c854908ce170c180808e839b0ff401780bc8353073401881a9050e04e4162815302860fc409c80050e26107c1d9825304aa069408c83950e360fd634180690eb90b1609c82c507e30bfc1a881a485ff192431142c582720bfc16283b38412159a17fc0050e250b1620f81a502321c6c157c2c5022a0e5417f83b2835307340188287083e04e41fa8153028610141f8801f800a0fdc18081a908a61154139827b0822109c1ce875d003e006415744058286054c09c83f987f20fc21fec25308a202da1fcc25304aa00141fb871304f60c043ae820909d90c060e883010da90fd63c683f188ce0fbe104857687db119c2ed43eb8aba19642a14335805e0b163af86f6839b00c409c81cd058a0cd42de83e98b7e0d460028656866b052c2d985b709f2046a162c14b051b1e342dc41cd806204e4002814b06a207342fe85ef0a0a17fc3008395023611520e6c139039a1924299833484ff19142eb41cd8272052c3b0878d0496094412a82530bae09fc1e98141023209e40e6839b072a0fa438d815d009a0b1426d841905190fa617283b282bb052c08d41418e96052c3c6816d03d614442c585550c561aec11f80bf099a0b440ae814084ff001419a839b04fe0fa41f5860c87d3052c1f4851302350fa61f883ec8737052c30385f10a16046a19ac50f0c12188c19a862886a30bf41a8803102961e3423382e385c61e0a17cc0330d0e1994156413f869202fc3bf4031827e00c42b082df8422164a143c2090ad104fe018813e82f707fc2af413f83fe0b7a018c0310b3607fc2da4031827205b417e80af04de00c409f8349050e08740bd854901360b6a0bdc0330b7e05ec25242878692119c143865f0b8504fe22482b7027e0be42d9839b0276051c2de85930b7e15242bf839501361aac3dd84548737112415b85bd0b6e13e41f785be85f304fc1a882878b261dac2a4413f8cbe170c23385bd097216fa018c03105fa04fc1a481ff0782169a02ec0bf00b905ee356839a827f00c4143813f03fe166209fc13907d210fc01981ff09ee151c2d383f50276051c09f857d02f60efc23385a5072a115412582510bae08fc26686f10283101c0a0417b8b3a13d40b685a909d20fdc17c843106020d7c0bd43f58b3a13d421f86e30b52119c2d283ef82320e5413c8455075e07341be83730baa0da61f983c8850f04e432f80d307d207fc2d484670b4a0e543db403182720bf405783d3054200c405585b5027205b42db85b3050e0da42d185890aa61a6426c43698b2613e42a483ed0136198c2df4287850e0fe42de42878b6e16cc27c82870b7900c61fa82fd07a60a8421e812f089200c41b480a88737043405d4031887a0e6c1f583e907de0e5422a83f104fe00c21fcc10d0dea17321fac1ff0b3502a61a480a887e300742e643ef83fe16921f6c43d0062195a1f5c2eb0f0a181a1f4c1ff0b450e6e21e812f06d307fc1acc4670b510cae1e682810ed20caa143c10d00660f3414385cd0d5e02ec0b086fa85fb0bf4002806306b20da42b74359800a11241378073069b018c1ac433582960d3437e83f3052a052c1e6800503da07940f3870f07360cd21a6c43903d90c96104859285fb0d3419283e90b42166c2d2837905f90fa6154813903fe0f1622685be8723100c1e44369841216ea1a6c46706990c960318324869b0c940b3c05b02cd0c962d082a983fe16ea0b3c06f0b5104e609c8325055219f40b38578855304e42e2834d02720aa21a6c325027216ac2bc834d064a04e42bc85ab0c2614642fc869a80bf073402f416782ce14fa1afc25309950d363a585590c8a1f1a171c5150bee183c1c84183838a07340c1413985c6086c09c42e3864a04e41b48005089209bc00082e308ce0d34105835e869b0da40a5878d0ada18c2171c32502720b8c1b48005089209bc000846706d20014224826f00020d34097860f0bee14542bb87b10f060e461c4869b0aad0b8e09c82e3000a018c2dd800500c611241378001041215bc1acc14b0f1a167a1a6c34d06b20b840004139864a04e4174c2e90a4509de13b852482730e44293403184a60a543c2803108260df409c439189ce14bc298869b0a4205b4362874b0c8a149424a852a80630a543c28391082600c42ea432585b20c921c5c6e70ab10d7e10d856085c70d7c16c83690a4d0b6610984aa82d3114c20c83e9044503c60b481f680ef03c403b801a83af19ec1e2405b884a016c00282e30b56164c16f81cf03ae1bb42eb41d785c6109402d800505b2197c2a381d70c7a19aa171c2e30b8a0e2c1eac2110ac10e2e17181cf07160eb63dd827287170b8c16c82e78cbe1d2c1cc42e3884a016c21e81ff0f35075e212805b0896075a16cc2e305b20014173830d0b550b9e17182d9000a0b9c1b4c20b0b250b9e10982e385b20014293852903fe14fa16fc2090abd0b66212805a84ef1254290400b8032002a09cc43f075901761a48138801701740054179888205e20c2c01f05cd059616f829082230fe416c4083810603be0f381ee80bf044413c405b80c618dc02d805f02ca018c22a845304ea03bc208825c82cb018c02d805f02e6) (ReplayFast.packedGroup 6 0x170c0e783ad05ce04e208dc699001101ce22481ff050901360e585768063112413782e100e611240184033823604e40268209042216fc08c8593006616cc27c85b703d61a4c0a082b683d716cc27c85b70232095412982f90afe08fc169854882ab0554143415d800a1c4c2b986230a1e17cc0ae82b082ab018c0f8800503fe07aa08dc04d0272046c12481550c92159c276856b02720464128825504a60be42eb855d047e150c169c0850ec2054c0a1875d0d06018433841558272046439f814b02aa175c3b0830505a61922182c585047e153a169c73f02961d84169827f047e13c40ae427f89d60572124c1390ae609240a5874b0d26162c2aa823f04fd0b4e2a6823f0b05092630485f30a1e06a60ae8138823706a408d83050abe01342d281390e7e0c6c2d184f50b3a007c22285a70c9210f409c873f0636046400f82a504a2095412985d704920dfc34187350d5e058c244849d089e133c14b83b107b20c1c0b782d286371bcc2eb84b904910c160ff8139009a16fc2b083050f761922182c23b06031cfc2bf41a9809a112413781a9027201340f5824583fe16ec0f8c3c500c507ae2d085a5089a018a08dc449009a09bc22b404d809a07c410485b8809b07c41048139023600140f5826f0e260c042eb82450f761c5c0c98273023a070c12384b309f20132123c1e3000a091c0f64301860218f42bf823f0d261522180c5b709f216cc0b382f9056f152411f857e856302a418241f18272119c08d81f10aee0abe09085f70a2a183c15786930282176a157c5f70a2a183c0ae41f1823604e400281eb04de07c42eb824504a2078c0c9875b0ad613b438b8273023a070c24b81ed0962091e111845302861a5a0f8c75b0ad613b42b381670a8608fc2ae82f90c79059e086869304f21b9412a81f08237046c0b3815b86b20c941fb842509ea167427b81390abe13a432f87350e7a076c13985470e3e094412a865b06be056c2be41678272119c0b385d7048e0abc3808730855f091c0b385d70422094415787250a86090c2ae42af8e0204e2123c167003e0d5c13781930ed6091a0b3c23d02ce0ab60ff854882cf08ec09c8467021a059c2c6865f0aba08242bf416788ce059c2e182090e9615da0b3c1cb04f1046e14d811b0bae094409c84670e02059c2a8861d048618f42c3416788ce059a124c2490a8e08fc2be4249847a08ec2a2411b853608ec124811b0537168402d8358823708f4233855102361522124c13904de034c124821108ce059c2b7865f0c390a1e2d08005089201cc2d04285856e018c2dd40eb868a1daa05bc6e9082e1902015c23b0819007e00f85c5050e05b400f86130a3217e409c802b050a175a015c139003e00ac316811904ea0a1c09c801f005618b408c86130a3217e4125829b03f616ac17c858f01d6195405b838f01420d0c07882a085370a1c09c801f005618b430985190bf2189425c81fb0ab216ac17c8704850f007c09c802b0c5a0464156803382aa175a015c01f0b8a007c09c85f90a32184c01585d7006605b4142c28503f616aa142c251000a05040aa871704e6045409782838f1a070c0d7c153067904be32081af08a500ce01585d7003e15e401985ab0cfa1912019c01f0056175c12881390db2163c019861f055e09d2019c01f0056175c12881390db2163c30280330756184c28c85f90e920a142ac8747048604bc143832f04ea04140848115050610dc21a8225063603041b780e300f20c7a141c45508a60e7c26884d3093a126c14d84150506120a143c139003e181414283170066094405784490c4a12041ad830f08aa0c6c1c7836f02aa04141de82f5056104be14287470d3e105c20083f309320f1c13a402b803e1714156801f03f616ac015812e8283054413981bf0e520a1a097c301027100ae00f879b003e04e42fc85190c260ab40fd85ab05f2163c015816d0c0a0f4c15083350c3e0d141a080a101d6001409782f904a60954086808502810cd609c85f90a32184c17c858f090e03aa015c139003e07ec2d586050c2614642fc862500561a4c2ac8705000a054413981bf0eee0a1a180c6930ab2073438242fd847e1aec36041cd82a20e42015c625027217e428c861305f2163c075810d010a02f401583350286073217cc25304aa054414382790ebe01aa156c139003e15e428d82ad0db2163c34986590ab10ab600f8139015e09bc10f824b003e15e400f851b0e96163c11d83e685070a0c15642c5827209d42c782af821a0e2a05bc085016d0a9e042864a851b196c2bf41a9800a01ca08dc05b03fe16a2054c75f054e01f42ca40318b420b84031401f85fa007c1a482cb027202bc01886db0155017612a82530eb900c617e8031003e01741a4800508aa0e3c24f83c105410176054813906921124125825104aa094c2eb811b0412069408c81a90a860a3402e8446851b0d2408c81a90a86159c276856b08921a0c143805d0ab90a1e0e4875f090906a6042837f0dad046e14383490236050c0a983f8828309e405a802f0c81046e1e682810f4d02a6224811b028202a415081390c9214ca0a0c13902961a4c0d4827e8237052c09c844904a2175c14680a9052605042fe85ef0a0a046a0a0c14b04961d841a482f902810a3612885d70272052c3b081a98e96052c3c683ec803f00c409c81a9003e)))) (q (q (ReplayFast.packedGroup 6 0xad416b8049039e09e4218802d0dfe022c05c4049884a1eba023c3ab00220b5c3ca8461039e1ebc19786e100b9009e013824b008e182408c8718808f004430b82c305820af40258049008e0bac17284610c1e016c39680710cf2153c060810d010e0e0c06b4071847a19ec25f405b83960ffc216403d8cf6182c2704027804e04640868011007a0a64018845d07b900f601382710232045408482210022016c01e8063094100ee0d8803a80c706d4118403d8a3207fc27c403b88f2123c0cc8197002600f2013c279004e088400881ad05da03d401d4027804e09e202ec62d0b9e189202dc03108161e52018c5c703fe18ea013c031035a07240e581bd04420044013802b8e360a7c3b7402780c608841258317015e00ac02e8299045e08b4250805b01d203d403c8073000e06340c7809d00b2033c06f80dd05a20c240388027016901ce205866c80b7018c116813500b5018e11e855b0aae116c2ac405d8c5e18e4233863a80b7139422e866c806300c4110805b035a09e202dc2ed01ea004413c803b810e095c25d871b017a019424d403187ba07fc1cc402b8f46146200ac0150d01007e09b847c802304e4008801f0c5a046413a8011027217e428c861300b600442e280110076163c00f862d006200ac38e838a8057004401d802b0b1d00ee0088139003e18b439f82d6803f004409c85f90a32184c00f85ab0076163c002805d00c61a4c2ac85df0bae09d41398717022a04bc09c80110c2609cc13a85f90a3200ec0e183c70962091a031c05d002204e42fc85190c26007c2d5803b0b1e1a4c2ac85df0241017600881390bf21464309801f00b716ac01d858f04a2095412985d70bbe1564086805b04f2004409c85f90a32184c01d855902ce0214086864100c207cc0f780db01aa054c0f3837704c6032202dc0110b56184c28c85f9035100ee17c8140803f00c4008801f0b1e0b14008802b8496094401585d6803f00442e28011003e00c41a78139007609d4086876b0ab100ee0088031027209442eb82d7038a1adc13c803b020a04342ac809b071208f407340318022187c018862d02e6113409c40318022187c01885ab0022184c28c81390e4602343c3805b0c6e007c18587030c66017413a82730212045405b405d802217e4309851902721c8c2bc805b0c6e02343c3858f03ba007c1f184490496094412a82530bae018c2ac805d047e1aec0218407034210cc0c3842280c70234086838304f20554047405d8022092c12882fd0bad00c6008861f0062171402e832f00221c0c31982d702721a4c1d580110db20f742eb81390e6a1cf41398717003e0a9400885190c261224260829709ae10f40b183d908aa104c0b0839f03060d8c113405d865e004430f825104a6175c2e287030c660b5c21e80110c26146400f82a502721d2c1ee810d010e0e0c39a82790d5e035c24e8077052e02d40b883d8806300c400885c48063004416b8031002204e434986d907ba175c02e844900221204312805b0c2614642fc801f054a04e439a873d04ea1c5c2448485030a137419c8169014602c40f4847d051619ba02ec0110892120409c8625061e184c28c85f90e6a1cf438b8489092e00cc1ba83810592104c2294033863a10ec0f4876c80630044312830f027209442eb874d0e960f72008c011041204e401885bf0c92004410485b309f216dc1088593027200cc12587bb05f21f12018c011042200c42c984670b8616cc27c85b70272059c2a4805d04ea09cc08e8109050501762d984f90b6e13ec09c82f9051900c61048011803e0044018806300e6111409c8063003e00440188073006601743d280e10ae6157c324856709da15ac09c824b04a20be42eb855d0d72133438640e1803e1e941a580330272040432485a502961d2c2c58783070e19141e682d10bae0a040c580e10465040600f834b0f4a0b2c019824b04a2175c26682d10786002202ec13900c600c437781010ad613b42b385730abe150c349837f010a1d840a1815300ba1a0c0aac06101b5040609c80310dde09bc05780630022087408085470a9a153c13f8274820301cc00f834b006604e422481550e3a092c12885d702020a4c0aa868302b61cdc2d3415b887a0f640af816f02e207dc050832a82ab143c2f986090d361692080c101093d01ce09c826f02a9018e00f8011027202bc01881ff00c602ac14e803302b601cc2b0415b803e004401881ff0272018c019809b0f4a1dec1c385bf023209d412582f10f7501ce2a480730e3a16fa039c13904961eec2df81d70601018e09c82450063007c0088421003e04e40188467002207ac1a581f0806307ac14d800500c615bc002834c802301cc0ad8139002215ac276856709de15cc2b8855f02321bcc1ca83510bae195417c83ea802301cc00f815b00620d4c0d78139002205741a882fe82bb057409c4011829604e41cd815d02320e541d7836f00220ca20d7c1390b4613dc2d2873f0de60e542be85d70cb21eda0adc13900e602bc137821d0272119c224807305c2056c115856b09da159c2b883ef02ce150c124845508a609d408e839d082201ac0d7875e849313bc2b384ed0ad604e417c865b0ab908ae09c875b055d07c60ad822b0eb61ec4171407380e607ac0ff8561027216fc27d85bd0e7e12e42bf811b0a9107ae0ff856108ce) (q (ReplayFast.packedGroup 6 0x157c01385710072175c00780490ae604643258275011201f4126824f0232034c27685670ad6116c02e8576806700cc0ff800e804f009401c85d709da159c2b5800f004e0d24019805b0aee1c5c0238543021a1a4c13c824d03a2023c0bd40478e2e13b42b3856b03fe157c0f1864b03da01e4044807d0286198423e85730f3a0bcc16e40398066009427685670ad613bc007803908ba15cc08c81ff0abe19642a1804b04e900ce2b08025801e0824009c0330026011c2eb80250092016c2d984f90b6e170c2df85bd023207bc13a8085011201f4126824f00b9016e22d800e809311740074047808e0884009800f0892116c22e86ef0b7e13e42db85490b8616f432a827504f20e5c03140478d6200e2009c033001e116c22e80130bae00942df811903de0224002871109f209d438b827903da09342db85c303a20cf2009c00f004e11740198039027e1bbc2df82750a9209e42d984f90b6e004a019c00f04120b7c00740278066003c00a8188801f003c013800f007215e42e281fb0b56005430f8049020a043408485590bbe175c3258079016202cc023805b0c49011e2ac85df0bae192c03e80890ab2177c2eb81e3044600142fc8519008e1914254813108f9016e1c481d5068a0e8c14983270ea60a0417a82b305561812024c275001f00e42bc85c503f616ac00a861f0bf2184c28c8449001e04140868109023209c42ac862d0f2a177c2eb824d00d60f1c253864b011201f423e80490c4a078c002805b0c8901261a283a30ea60bd436a400f8af217140fd85ab0bf2184c28c800f0c5a0124025c279002706b404281f303de19c436881e500260184079875c809309bc00784750c5a00e42bc85c503f616ac2ac85df0bae078c126824f0092189421280390af217140fd85ab000a184c28c819304f21904032806904b602ea024c0390af21714137800f08ea15642ef85d7049e093431681fb0b561124197804900fa10943098519032609e43208065017601b40538069076a128c1b084d1074101262bc85c503f6192c2d5400f807215e42e281fb0b5617e43098519032611241d587950092012c31280850c96003c2e5827880c7070c0e884a0809707ec2d58049010a192c2eb80150c3e11241a283a3067e02840fd85ab0326088428c86130bf2003e042827903e607bc05a81c303a207940f3800f094211dc079848f01ae03541c2803e809307ec2d585590096022403e804880bb078c002827903da074424b875d094e016e098843b04520c5406340498ab217e430985190bbe175c13c81e3049a093c0e880488097177c04f4049892e1de407d40478ab2177c2eb8225018e0d941b183368073011c22e845b007215742b985090aed00e601c8209008f00e42bc858f03f607342d5401f84c6007a01cc0390b8a011c2bf401f83de01f400f40478a120f6a01dc1510f1900e63cf85c4806700542dd402982a6049a00dc3a70199005600a8011005218e4019857b00361c92019c01500221a9c31d40298022005431d8467005218ba00ac033002900d604386b48067043400d8274804b078c2d74015804a0c5c0578033006a00e407287590a1e18242f9801b04ea09cc0e1806b0dba10e400a84c88073116c0244035803619242d24033804a117423085ab0ab218dc00d863d0b1e11ec2f6402d825209aa012c02503fe009400d86490f3d00a600d8648804b009400d80278c9218b2012c5c505ae006c00883ab0e4a1e5200dc011004e006c2d6847b0022006c01385ad0bb218ec02386c90706156c104857b00760e4a00dc01b011a192c00d8039004a00d400dc01b061e0094013859d09ea16642d2811906f200a4126824f09fa0ebc045802d08b616a43a186950606122c24b80bb066600ca00dc02500361d64013804703c2012201dc08d0df100e601287590d920e0c2aa80270bae012432880250eb2143c3048331008e00440e583ff04f2042425081b101fe069201ac759004e102c024401b804e00942d28379023213d42ce8317015e00b422d80e50052093412787430d060bcc03f87810d2a006c24680350d1d00b601385aa8053009c01285a509ea1674014402588ba012c002805d061e00b43648383065e016c0238027049609bc05785190c2615641988077035a09342eb8025007203f4117823f00c6163a01cc0f1043d0096025800500b6017418786c906ea0e041c1802d0a32184c1988077049a175c01c81a7084a0ea40124039835a156430985f904960f9435d858f07fe00ea012c02704de02bc012821e805b03dc01640258c66017419780250096146402d86130662146c187808d000a092c22c838f074a0ee41db802d00ee069c02c81790c0a00e415d82810cdd017622e824b07560174039805a813f192c2eb4077802211ec2504073809602340388409084a09740d687af085501c6076809e80b7118422e86368097009c22e85aa808f009c02385930eb216fa024c5ab0eb218b2023c3ab00221e842e2402d81ea0cda015c40703b2090c33f40298232004434181ad00520114015402986f2046400884a1036e1a0a013c027002200c2013c0270bae093c126824b005200b40ff8028805b11742df845b0b861d0c1ea40298b8a184c28c85f9005a18b408c837900fe07ec2bc86d300521214096847c805b171430985190bf200441d580470c4a) (ReplayFast.packedGroup 6 0x1dc006800304c607b2001c07d0962000c15f80870329003600681f280df00440ff85c6801302c422d80b300121d0c0374009801202cc058845b00de073c01c82130a4102d60078522816702c4108800f0426148a058c20f008d02b6109852c815708dc05140a7814e165c00885ad08b616a401785930152157c3a181808153018413e40a7840a164a052c2090a9101c604b85c480a3014403881e50ef9028e2bf80ab0b0202a4053855d014a16343908683014502ae102858e8153163c29280a90aba02942c6857f03fe1d6c2be40a5814a163a054c2070afd028e2c7802f00ae028a053c01100c21642052c45b08d2028e2c880110b0102861068578812f025c1008578812f17ac04b853f0022003c31d409f8bd600443ca4097840e15e204ac0650c6d023e0a5879880131a64004407b849e1d3a031c0c300f6035a009c01300c5022e00986428017004c005408980261e72043c0130ead01fe009866680fb004c24b40798026131a03bc013090901d600984a080e701cc02385ea80e701cc00a80970a7d01ce04b81ff002a14a2009c613002616740ff85b6800300043444071803a12b2034c3ab08e5006e1c4801a80cb11b400d405f88ce006a02bc46b00350116232801a805f117400d40138026183c22d8617002211a42ee401380261d6c2b5401382da086c10b82090a62177400880130c2d000617582e5005e184c233846908b60002017c60f07ee10a200bc7190f020df43b3400180be000400886148003017c008863b002e0014000802d062e14742a0802f0802171c104857b029601440f6874103ca022411c83cc805f1bf402f80110ce618ea00bc02f00be00440028001005a150431d80170b221d8432282ee805f00bc038805f00220014000802d0a8218ec2398017084a006c0a5814302a60f5c2fd851d008a074c25b805108f9011608c80650bf6147430b879706e60144321402f80e2017c0088005000200b42a0863b08e6005c212801b0bf614741b482c70232052c13a81ad00a2015c25b84d103a6011403481a3005d01c602f8011000a00042a086830035019617b837d0769005e2a0801b0d060a9400b85fb0a3a150430b801b038a15ec0328627041202aa032c1c9037e001414a801f090a02941cb833a80bf17ac22b802680b701c43c5401b80e6006c2f2807700fa1d6c2b9401b80be174c03e85730b7e016c00d864f0b49006e03c801b00c9016e02f85d300fa15cc30485f30a1e155402d85a500fe197c29c405b8e2a017402d405f80fa109429b85730c12143c1108087079e00442d280750aaa1c9413c805f01da12840d986ce810f09bc212847480f301e431683cf0b4a186403e865d0ae501e604380790ba5021e04385a503c601f430840878b7e021c0fc85e4810f18642df801503fa14e203fc1fd0b7d01de03b85a480fb0524316407380e618b203cc55500eb18fc03a837080ef07e42df4075839a162a039c78908160192036c0110f110196008862e80c305b4007405d849e041c13a405b86da0204352402f805e1a8a003c0070cb10086003802080b3001c0ec4055800e0162029c5b1009f137c2e14009800e0022011c38301221a72010c4c300b5005e1e982a0800f001c0118500800f146c003801109aa013c271802109f607fc00784f70a06141c00b8738809f13ec105851a804713ec102851a804313ec02a8053009e008c003802109fe040c28f81f704b20044334405b8c66017403280610c66085c02d40618c620fdc030405b80da14ec02d85e680db1704105863280c301842ba87b3079101ae1ff876480b70194318874300b5019603285e708d218ca032c6330022116c31a40638c8202a424240618b8207fc319405d8c5211ac22e86350022179a02dc011001e18d202bc0290ebd014603e80ee809b009c2f5404b8eb6158201ac0350a95009e2d8878f0bd2116c013852d0096152c0ff8597004a1b343b0404b809607fc30d85c90412165c3278564809716c40ff8597039a1602013c213004d011e0ff85b0806b021c1c18323006a17ac0878655071e021c38485e3067e0d2c1304039822609e2019c075012900b60088621002a1502015c1c7033d009e00080050b2d009610485b0803700e404d832d03fe146c0fd85790502009c00d84610c6e009408d858e804b051c1e8401b83fe18b401581ff0c5a07f429f81f90bd607ec2bc803901360ca41ae82b900360092015c1ff03fa14fc0fc85eb03f615e401c809b06520d1c0b280e70e7e090c2c7402783fe07f429f851b03f217ac0fd85790072026c01680eb0652011c31683470e8618dc39f858f0d32009c148812b00560b340288190805b07fc0fe853f0a3607e42f581fb0af202b401684bd0b1e1cfc3168129024609ac0fb81b907761162016c51b0f7e002409981f7005a00ca024c1c50099011e13281bb0d8e1b2a00dc039013607e434c84bd0486006c01380e301ce06740ef819301a20b3c3238159001219a427284e30d661d0c20e851680730e341c382d1078607fc33640338bd6055c29f862d004b1cfc2c7401b83f6006c0fe81f9004a015c13680f902d5009e0298008803707fc0fe809b00360d7416d401b877e07f404d81f902fe0efc196828f05a2006c012c3df0255007e00f814f0ebd003e01280330abe00e42eb800f054e150a007c0250066))) (q (q (ReplayFast.packedGroup 6 0xe0008003003e00ba001c01b0002009c0018015001a14fa001c0650186009c00d83f70002004c18b80030a5e139c00582770bad000e013801b0002004c03280c307ee0f240a18153062e00642eb80c90006086c28c401981320fdc051866d06aa1e4a009c06501860fdc0b6801304f60dac00c81130122008c088867102a600fc2498083006a00a200cc01300ca030c039809d0bad00560b6821b00e100060008015019e159200ac0010036009c00a8019038a00e200cc0070036030c08c868b015e018400e80190bae1cd402e8715005601f4248837f07e6100403f80c501b21d44368402b82320dfc03187150d1602bc39a805d00ee018438f814d0791007600485c4802b0004013801b0e7e005400980070186026c02f801780d207d2000c0010a4604f42bc400b8792054c0a18003800a078c01981ee800300043a580648003009c00080030176030c090875b015e018400d820b039a002c1bf814b07920fcc20086d30e3a00e43268081038210e403b807901e603dc1b3400b8132033401d80b3015608bc02180cb0545000e00e80c28003004c00080030aca148c2b081fd0036030c04b802d002e13b4082827900160bcc13a80490386158c03a80f706f602ca001c02b004e000400d80130006041435f80c30176193c2eb865d016500ae2d88001020a1afc00e8065018500763ad800f80961712000c02b0002148c10580968017020c17984ed0ace078c322807b0126050c014850d03860222000c02b004e006c00080c30007002c0fe80a8800300ac01380130036052c00081c50806000c13981b1032d00063ad80af00c20004007814b0c8a175c0668055041618dc32e8045003a01640208036805700c42d8801b0b8a005c11a80870017073c032814707f61b64345803900d6042c17d802b02fa06cc005819a8063030c2e280310097005c2e1403180621d6c2bc4031814e005c02585c2803700c400d406d807a14a2032c009016e14fa00dc01b02da01b4038402f82da01c200ec03b0039006e00d85790036159411a80a7000e00bc291401b8036009c05a806500da197c29f4019819a006205ac0b500cb019406340b58eb6030c017830c8037006c2b280b50a46033e00380bd0abd006e3a5801a818f01b431b401b816a0194013801b01770154061401b808e004c00d809b00be00240fa832d0f5e04ec14083ca80ab001c3ad80a8808f009c00a853f015200243ad80c2803b00740238054816b02d406180b7005e1d2c2bc40b580ca00bc05a8578813b078c002877308760c6404e40b381aa036c02a803b003902ae06680ba8087033c02180c6808f034c022c03b008a08ba013c5eb004b009c0238597004a02aa02fc0b300bd036e08f805e8083010402f40d5824a017a021c04300bd033e1c6805e8197033c02f40458196017a018c0450061034e134803081a3097c01840cd84ca00c2044c07b011101a60048470805f00bc03440b780120c3201ec45f00d1007e00b83208027007c2f0400f81a21812003c0110062003c05b80cd000e017c042803d0e861a0c39a8061015e070400940cd816e0044018873f001d001e066800681a3005c30140cd802200c4327800e816f0044018802f00ca0044018800f016b1d6c31b40af8a32005c28a403d807a1922054c53f002e14f2030c5f9002e17da00ec01d006100ee05b805e803f187c008803b0062007c054856e803f1d2c00f403b8c3e005c30e803b003d007600e8266803f187c00f8535002e187400480a70eb6086c2b7401f802200c4057861f002e018400480a70c3a1d6c05a4013803e004a064c00503c61c42063c0e700bd027e02f8007800e175a032c017084a019404f40c3814e16aa05fc579005b005c016409b8136017a05ec2350af102e622f8030815b118c018406d805e00c2034c03100d201b405680310022084c2cb83f70dfa004410d8564815b01a402b40ab8eb61592034c017043201a204cc09900bd029605c805e80cf045c03380bc814702fc02f4031806218ea00dc01b00bd00c60188672813b10e40f740318c76005c31c80310eb616b2039c00700bd01be055822e803f007c03b405f8ab2017c15680a680bf02942a180170eb6155a01ec0f30da1005e02f842508d2009c22d8011007a19cc00885410e7e1924008851d0bf60024053814b0d0604641e483f30ebe005a01ec425007a00442348026807b116c10585c6806b139c27c820709d900b601e8576801300d400480a30426083c016845b010e01bc29a80ad00e60034290406f81460024107802d08b6021c03782110ade1d0c2f0406f8012084c107809d006900b60048213041e00d404e802c806b083c01a8009055100d601a801505b10036089800c806b002405180ad0bc21d1405980348013002403780a3041e009c212806880df01bc004c00901450276039809c8147015c02381ff00221e82016c02d0bc1006600c80a2817f02fc051405980b2028a05dc6b90145010602080a28087010c05140b98482028a05bc23f014502ce12180a2810f0b5430e80150bd207e42e1403d864218da00ec1870145006611d803c801b09e40e782e8800f001c05140098012028a001c1c504f2042c36982730d0a05140018175003a01d2001c145001a1914001400d838a09cc0d9814502ed000e00c81c504f2042c3698039028a) (ReplayFast.packedGroup 4 0x30c001809b002d001e3278006801b002400682050a7d00361018008800b00142dd400980da1712003c003013d00160038003000a003400480a7011e0014001800d0012029c0a5801100331e340544011800200440068025000a000c00480a70296080c3c6804e801b0014001800d008e171400c81f901850066003800d07c1001618b8005000d003600080110886009a003c0010016000c00380190185001e00380570129001e3ad800680170044013400780020044013805700e100160008007001602fc05e856709da15bc29183f70186023400287990cee1a840a9814305120c44189805b00ce022c286872f035a1c1a005c0010022009c10b8070800f0004008800d004d000e000800700060044058400380061a34038400380020044026800703f2003a000c0010006002c00cc00903f21712009c0090141002e061800b0026006c0008003010a043c1bf80d70182192c2eb80d100dd004e0018001003e004a00ac205012d002e00a80010032030c0a5878d0016000200fc0b90c9e106a00cc0b90a7d0056000800d0a46085c29f400d842a08642bc40038002000c00680b90d1a18da009c001001b02e4038400b807a02b431b4003815a0006000816d0006084403840038006001e0e680c28007009c0018001000e05b4061800900e1)) (q (ReplayFast.packedGroup 2 0x80c29f400582961d8400240098002005400540038002002c00180c300420024007875b000a000400887608007000c00e40058002002c00280078bf208142d94005801a00140fc80070185003600a8005800600340028013018600041378053095e1e34008c47f03b6054c0d58050800b001400180a5000e) (ReplayFast.packedGroup 1 0x30002001c00540038002002c006803d000607e40618009029600640018001001600240fc8005018500360018001001607e40618009000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296198 : (runProg 5 (evenMask 217) (s2296198,get4 s2296198 0) p2296198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h58 h61 h62 h64 h66 h73 h92 h113 h128 h190
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u190 := posOk (f:=f) (i:=190) ((endpointIff z 61 (by decide)).mpr h190)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s2296198 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u92 Z1425 92),(R u62 (R u50 Z2770 50) 62),Z4107⟩,⟨Z446,Z1712,Z3323,Z446⟩,⟨(R u71 Z746 71),Z2030,Z3910,(R u71 Z746 71)⟩,⟨(R Z1044 u5 5),(R u62 Z2346 62),Z4002,(R Z1044 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1447,Z2855,Z4139⟩,⟨Z493,(R Z1814 u97 97),Z3412,Z493⟩,⟨Z787,(R (R Z2142 u58 58) u170 170),Z3939,Z787⟩,⟨Z1126,Z2408,Z4025,Z1126⟩⟩,⟨⟨Z287,Z1540,(R u57 Z3013 57),Z287⟩,⟨Z599,(R u37 Z1879 37),Z3651,Z599⟩,⟨Z869,(R (R Z2220 u105 105) u123 123),Z3959,Z869⟩,⟨Z1187,(R u121 (R u113 Z2529 113) 121),(R Z4045 u27 27),Z1187⟩⟩,⟨⟨(R u7 Z337 7),Z1590,(R u128 Z3298 128),(R u7 Z337 7)⟩,⟨Z685,(R u101 Z1939 101),Z3857,Z685⟩,⟨Z921,(R u37 Z2278 37),(R Z3982 u27 27),Z921⟩,⟨Z1224,Z2690,Z4070,Z1224⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R u92 Z1429 92),Z2806,Z4118⟩,⟨Z454,(R u50 Z1729 50),Z3328,Z454⟩,⟨Z764,Z2052,Z3922,Z764⟩,⟨Z1054,Z2368,Z4009,Z1054⟩⟩,⟨⟨Z155,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4148⟩,⟨Z538,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3445,Z538⟩,⟨Z799,(R (R Z2166 u105 105) u122 122),(R Z3943 u27 27),Z799⟩,⟨(R u7 Z1132 7),Z2432,Z4030,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z315 7),(R Z1552 u126 126),Z3211,(R u7 Z315 7)⟩,⟨(R Z625 u5 5),(R u37 (R Z1888 u5 5) 37),Z3666,(R Z625 u5 5)⟩,⟨Z878,Z2252,(R Z3963 u27 27),Z878⟩,⟨Z1196,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z4050,Z1196⟩⟩,⟨⟨(R u7 Z342 7),Z1595,(R u128 Z3308 128),(R u7 Z342 7)⟩,⟨Z705,(R u37 (R u7 Z1973 7) 37),Z3896,Z705⟩,⟨Z952,(R u101 Z2304 101),Z3987,Z952⟩,⟨(R u57 Z1253 57),(R u37 Z2716 37),Z4075,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u92 Z1435 92),Z2815,Z4125⟩,⟨Z459,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3373,Z459⟩,⟨Z772,(R u57 Z2070 57),Z3926,Z772⟩,⟨(R Z1075 u69 69),Z2383,Z4016,(R Z1075 u69 69)⟩⟩,⟨⟨Z160,(R Z1497 u125 125),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4158⟩,⟨Z547,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3519,Z547⟩,⟨(R u1 Z817 1),Z2183,Z3949,(R u1 Z817 1)⟩,⟨(R u7 Z1143 7),(R (R Z2459 u64 64) u176 176),(R Z4035 u27 27),(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1557,(R (R (R Z3232 u61 61) u64 64) u191 191),(R u71 Z321 71)⟩,⟨(R (R Z651 u69 69) u73 73),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3753,(R (R Z651 u69 69) u73 73)⟩,⟨(R u50 Z882 50),Z2261,Z3971,(R u50 Z882 50)⟩,⟨Z1202,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4056,Z1202⟩⟩,⟨⟨Z386,Z1614,(R u128 (R Z3313 u126 126) 128),Z386⟩,⟨(R u7 Z716 7),(R u101 (R u71 Z1999 71) 101),Z3901,(R u7 Z716 7)⟩,⟨Z976,Z2330,Z3991,Z976⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u62 Z2755 62),Z4087,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u92 Z1439 92),Z2829,Z4133⟩,⟨Z479,Z1788,Z3385,Z479⟩,⟨Z777,Z2126,(R Z3933 u60 60),Z777⟩,⟨(R (R Z1100 u30 30) u150 150),Z2392,Z4020,(R (R Z1100 u30 30) u150 150)⟩⟩,⟨⟨Z186,Z1529,(R u57 Z2928 57),Z4164⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1858,Z3550,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z2194 u44 44) u171 171),Z3953,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u71 Z1174 71),(R u128 Z2469 128),(R Z4040 u27 27),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1580,(R (R Z3263 u123 123) u125 125),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z676 u30 30) u142 142),(R u101 Z1934 101),Z3823,(R (R Z676 u30 30) u142 142)⟩,⟨Z895,Z2268,(R Z3977 u60 60),Z895⟩,⟨Z1212,(R (R (R Z2618 u49 49) u52 52) u179 179),Z4064,Z1212⟩⟩,⟨⟨Z440,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3318,Z440⟩,⟨(R u71 Z736 71),Z2023,(R Z3905 u27 27),(R u71 Z736 71)⟩,⟨(R (R Z993 u52 52) u148 148),(R u62 Z2341 62),(R Z3996 u60 60),(R (R Z993 u52 52) u148 148)⟩,⟨(R u92 Z1421 92),(R u50 Z2765 50),(R Z4097 u60 60),(R u92 Z1421 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u92 Z1426 92),(R u62 (R u50 Z2771 50) 62),Z4110⟩,⟨Z450,(R u50 Z1724 50),Z3324,Z450⟩,⟨(R u71 Z749 71),Z2031,Z3913,(R u71 Z749 71)⟩,⟨(R Z1046 u5 5),(R u62 Z2348 62),Z4003,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1469 u30 30) u61 61) u157 157),Z2858,Z4140⟩,⟨Z497,(R Z1817 u97 97),Z3425,Z497⟩,⟨Z788,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3940,Z788⟩,⟨Z1127,Z2414,Z4026,Z1127⟩⟩,⟨⟨Z293,Z1543,(R (R Z3024 u27 27) u60 60),Z293⟩,⟨Z605,(R u37 Z1880 37),Z3661,Z605⟩,⟨(R u50 Z873 50),(R (R Z2222 u105 105) u123 123),Z3960,(R u50 Z873 50)⟩,⟨Z1191,(R u121 (R u113 Z2532 113) 121),(R Z4046 u27 27),Z1191⟩⟩,⟨⟨(R u7 Z339 7),Z1591,(R u128 Z3299 128),(R u7 Z339 7)⟩,⟨Z701,(R u101 Z1940 101),Z3866,Z701⟩,⟨Z924,(R u37 Z2291 37),Z3983,Z924⟩,⟨(R u57 Z1242 57),Z2692,Z4071,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u92 Z1430 92),Z2807,Z4119⟩,⟨Z455,(R u50 Z1732 50),Z3351,Z455⟩,⟨Z768,Z2054,Z3923,Z768⟩,⟨Z1058,Z2370,Z4010,Z1058⟩⟩,⟨⟨Z156,(R Z1494 u89 89),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4149⟩,⟨(R Z540 u73 73),(R (R Z1840 u44 44) u164 164),Z3469,(R Z540 u73 73)⟩,⟨Z809,(R (R Z2167 u105 105) u122 122),Z3944,Z809⟩,⟨(R u7 Z1135 7),Z2435,(R Z4031 u60 60),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z316 7),Z1553,Z3229,(R u7 Z316 7)⟩,⟨Z628,(R u101 Z1891 101),Z3670,Z628⟩,⟨(R u50 Z879 50),Z2257,Z3965,(R u50 Z879 50)⟩,⟨Z1197,(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z4051,Z1197⟩⟩,⟨⟨(R u7 Z343 7),Z1597,(R u128 Z3309 128),(R u7 Z343 7)⟩,⟨(R u7 Z707 7),(R u37 (R u7 Z1974 7) 37),Z3897,(R u7 Z707 7)⟩,⟨Z966,(R u101 Z2317 101),Z3988,Z966⟩,⟨Z1288,(R (R (R Z2722 u49 49) u61 61) u181 181),(R Z4076 u60 60),Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u92 Z1436 92),Z2817,(R Z4126 u60 60)⟩,⟨Z460,Z1765,Z3375,Z460⟩,⟨Z774,(R u57 Z2074 57),Z3929,Z774⟩,⟨Z1076,Z2385,(R Z4017 u27 27),Z1076⟩⟩,⟨⟨Z161,(R (R Z1498 u89 89) u125 125),Z2908,(R Z4159 u60 60)⟩,⟨Z557,Z1845,Z3524,Z557⟩,⟨(R u65 Z840 65),Z2189,Z3950,(R u65 Z840 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4036 u27 27),(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z327 71),Z1562,(R (R (R Z3233 u61 61) u64 64) u191 191),(R u71 Z327 71)⟩,⟨Z652,(R u37 Z1906 37),Z3754,Z652⟩,⟨(R u50 Z884 50),Z2263,Z3972,(R u50 Z884 50)⟩,⟨Z1205,Z2594,Z4058,Z1205⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u128 (R Z3314 u126 126) 128),(R u1 Z395 1)⟩,⟨(R u7 Z719 7),(R u101 (R u71 Z2000 71) 101),Z3902,(R u7 Z719 7)⟩,⟨Z982,(R u62 Z2332 62),Z3992,Z982⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u62 (R u50 Z2758 50) 62),Z4089,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u92 Z1440 92),Z2834,Z4135⟩,⟨Z485,Z1791,Z3386,Z485⟩,⟨Z778,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3934 u60 60),Z778⟩,⟨(R (R Z1102 u30 30) u150 150),Z2394,Z4022,(R (R Z1102 u30 30) u150 150)⟩⟩,⟨⟨Z247,Z1531,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u61 61) u185 185),(R Z4166 u60 60)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1866,Z3610,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z864,(R (R Z2195 u44 44) u171 171),Z3955,Z864⟩,⟨Z1177,(R u128 Z2471 128),(R Z4041 u27 27),Z1177⟩⟩,⟨⟨Z334,Z1581,(R u128 Z3295 128),Z334⟩,⟨(R (R Z678 u30 30) u142 142),(R u101 Z1936 101),Z3824,(R (R Z678 u30 30) u142 142)⟩,⟨Z901,Z2273,Z3979,Z901⟩,⟨Z1220,(R Z2645 u123 123),Z4067,Z1220⟩⟩,⟨⟨Z441,(R u37 (R u1 Z1666 1) 37),Z3319,Z441⟩,⟨(R u71 Z739 71),Z2025,(R Z3906 u27 27),(R u71 Z739 71)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2342,Z3998,(R (R (R Z995 u28 28) u52 52) u148 148)⟩,⟨(R u92 Z1422 92),(R u50 Z2766 50),Z4101,(R u92 Z1422 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u92 Z1427 92),Z2783,(R Z4111 u60 60)⟩,⟨Z452,(R u50 Z1726 50),Z3325,Z452⟩,⟨Z758,Z2033,Z3915,Z758⟩,⟨(R Z1049 u5 5),(R u62 Z2349 62),Z4006,(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1470 u30 30) u61 61) u157 157),Z2859,(R Z4144 u60 60)⟩,⟨Z500,Z1818,Z3427,Z500⟩,⟨Z795,(R (R Z2164 u105 105) u122 122),Z3941,Z795⟩,⟨Z1128,Z2418,Z4027,Z1128⟩⟩,⟨⟨(R u7 Z304 7),(R Z1548 u126 126),(R u128 (R u92 Z3096 92) 128),(R u7 Z304 7)⟩,⟨Z609,(R u37 Z1883 37),Z3663,Z609⟩,⟨Z875,Z2250,Z3961,Z875⟩,⟨Z1193,(R (R u113 (R Z2537 u97 97) 113) u114 114),(R (R Z4047 u27 27) u60 60),Z1193⟩⟩,⟨⟨(R u7 Z340 7),Z1592,(R u128 Z3300 128),(R u7 Z340 7)⟩,⟨Z702,(R u37 (R u7 Z1962 7) 37),Z3868,Z702⟩,⟨(R Z938 u27 27),(R u37 Z2294 37),Z3984,(R Z938 u27 27)⟩,⟨(R u57 Z1244 57),Z2700,Z4072,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u92 Z1431 92),Z2808,Z4122⟩,⟨Z456,Z1734,Z3353,Z456⟩,⟨Z770,Z2056,Z3924,Z770⟩,⟨Z1060,Z2373,Z4013,Z1060⟩⟩,⟨⟨Z158,(R (R Z1495 u89 89) u125 125),(R (R Z2883 u64 64) u184 184),(R Z4150 u60 60)⟩,⟨(R Z541 u73 73),(R (R (R Z1842 u44 44) u52 52) u164 164),Z3500,(R Z541 u73 73)⟩,⟨Z811,(R (R Z2168 u105 105) u122 122),Z3945,Z811⟩,⟨(R u7 Z1137 7),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4033,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1555,Z3230,(R u7 (R Z317 u5 5) 7)⟩,⟨Z629,(R u101 Z1892 101),Z3689,Z629⟩,⟨(R u50 Z880 50),Z2259,Z3966,(R u50 Z880 50)⟩,⟨Z1199,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z4054,Z1199⟩⟩,⟨⟨(R u7 Z344 7),Z1598,(R u128 Z3310 128),(R u7 Z344 7)⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z1988 71) 101),Z3899,(R u7 Z713 7)⟩,⟨Z970,(R (R Z2325 u105 105) u125 125),Z3989,Z970⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2753,Z4078,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u92 Z1437 92),Z2821,(R Z4127 u60 60)⟩,⟨Z462,Z1773,Z3382,Z462⟩,⟨Z775,(R u57 Z2076 57),Z3931,Z775⟩,⟨(R (R Z1097 u30 30) u150 150),Z2388,Z4018,(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨Z164,(R (R Z1499 u89 89) u125 125),(R u57 Z2921 57),Z4161⟩,⟨(R (R Z567 u28 28) u140 140),Z1848,Z3545,(R (R Z567 u28 28) u140 140)⟩,⟨(R u65 Z843 65),(R (R Z2191 u44 44) u171 171),Z3951,(R u65 Z843 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4038 u27 27),(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z328 71),Z1563,(R (R (R Z3234 u61 61) u64 64) u191 191),(R u71 Z328 71)⟩,⟨(R (R Z673 u30 30) u142 142),(R u37 Z1907 37),Z3756,(R (R Z673 u30 30) u142 142)⟩,⟨Z891,Z2265,Z3973,Z891⟩,⟨Z1209,(R (R (R Z2615 u49 49) u52 52) u179 179),Z4061,Z1209⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u128 (R Z3316 u126 126) 128),(R u1 Z396 1)⟩,⟨(R u7 Z722 7),Z2011,Z3903,(R u7 Z722 7)⟩,⟨(R (R Z991 u28 28) u148 148),(R u62 Z2335 62),Z3994,(R (R Z991 u28 28) u148 148)⟩,⟨(R (R Z1339 u89 89) u122 122),(R u50 Z2760 50),Z4093,(R (R Z1339 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u92 Z1441 92),Z2837,Z4136⟩,⟨(R (R Z488 u66 66) u73 73),Z1799,Z3388,(R (R Z488 u66 66) u73 73)⟩,⟨Z780,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3937,Z780⟩,⟨Z1108,Z2401,Z4023,Z1108⟩⟩,⟨⟨(R Z269 u5 5),Z1532,(R u57 Z3010 57),(R Z269 u5 5)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u37 Z1873 37),Z3632,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z866,(R (R Z2217 u105 105) u123 123),Z3956,Z866⟩,⟨Z1182,Z2483,(R Z4042 u27 27),Z1182⟩⟩,⟨⟨(R u7 Z335 7),Z1582,(R u128 Z3296 128),(R u7 Z335 7)⟩,⟨Z679,(R u101 Z1937 101),Z3825,Z679⟩,⟨(R (R Z914 u66 66) u114 114),Z2274,Z3980,(R (R Z914 u66 66) u114 114)⟩,⟨Z1221,Z2680,Z4068,Z1221⟩⟩,⟨⟨Z443,(R u37 (R u1 Z1672 1) 37),Z3321,Z443⟩,⟨(R u71 Z742 71),Z2028,Z3907,(R u71 Z742 71)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u62 Z2343 62),Z3999,(R (R (R Z996 u28 28) u52 52) u148 148)⟩,⟨(R u92 Z1423 92),(R u62 Z2767 62),Z4103,(R u92 Z1423 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u92 Z1428 92),Z2795,Z4116⟩,⟨Z453,(R u50 Z1728 50),Z3327,Z453⟩,⟨Z761,Z2034,Z3919,Z761⟩,⟨Z1051,Z2362,Z4008,Z1051⟩⟩,⟨⟨Z141,(R (R (R Z1471 u30 30) u61 61) u157 157),Z2869,Z4146⟩,⟨(R Z519 u27 27),Z1819,Z3443,(R Z519 u27 27)⟩,⟨Z798,(R Z2165 u105 105),Z3942,Z798⟩,⟨Z1129,Z2424,Z4029,Z1129⟩⟩,⟨⟨(R u7 Z306 7),(R Z1550 u126 126),(R u128 (R u92 Z3097 92) 128),(R u7 Z306 7)⟩,⟨(R Z621 u5 5),(R u37 Z1885 37),Z3665,(R Z621 u5 5)⟩,⟨(R u50 Z877 50),Z2251,Z3962,(R u50 Z877 50)⟩,⟨Z1195,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),(R Z4049 u27 27),Z1195⟩⟩,⟨⟨(R u7 Z341 7),Z1594,(R u128 Z3307 128),(R u7 Z341 7)⟩,⟨Z704,(R u37 (R u7 Z1971 7) 37),Z3895,Z704⟩,⟨(R Z943 u27 27),(R (R Z2299 u61 61) u173 173),Z3985,(R Z943 u27 27)⟩,⟨(R u57 Z1245 57),(R u37 Z2710 37),Z4074,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 Z1433 92),Z2811,Z4124⟩,⟨Z457,Z1749,Z3372,Z457⟩,⟨Z771,(R u57 Z2067 57),Z3925,Z771⟩,⟨Z1067,Z2382,(R Z4014 u60 60),Z1067⟩⟩,⟨⟨Z159,(R (R Z1496 u89 89) u125 125),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4152⟩,⟨Z546,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3501,Z546⟩,⟨(R u1 Z814 1),Z2170,Z3946,(R u1 Z814 1)⟩,⟨(R u7 Z1139 7),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4034 u27 27),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z319 71),Z1556,Z3231,(R u71 Z319 71)⟩,⟨Z635,(R u101 Z1901 101),Z3696,Z635⟩,⟨Z881,Z2260,Z3969,Z881⟩,⟨Z1200,(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z4055,Z1200⟩⟩,⟨⟨(R u71 Z368 71),Z1606,(R u128 (R Z3312 u126 126) 128),(R u71 Z368 71)⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z1997 71) 101),Z3900,(R u7 Z714 7)⟩,⟨Z971,Z2329,Z3990,Z971⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u50 Z2754 50),Z4079,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨Z88,(R u92 Z1438 92),Z2824,Z4130⟩,⟨Z478,Z1787,Z3384,Z478⟩,⟨Z776,Z2117,Z3932,Z776⟩,⟨(R (R Z1098 u30 30) u150 150),Z2389,Z4019,(R (R Z1098 u30 30) u150 150)⟩⟩,⟨⟨Z185,Z1528,(R u57 Z2922 57),(R Z4162 u60 60)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1853,Z3547,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z2193 u44 44) u171 171),Z3952,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u71 Z1163 71),(R u128 Z2467 128),(R Z4039 u27 27),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1579 u27 27),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u71 Z330 71)⟩,⟨(R (R Z675 u30 30) u142 142),(R u37 Z1908 37),Z3757,(R (R Z675 u30 30) u142 142)⟩,⟨Z892,Z2266,Z3976,Z892⟩,⟨Z1210,(R (R (R Z2616 u49 49) u52 52) u179 179),(R Z4062 u60 60),Z1210⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3317,(R u1 Z398 1)⟩,⟨(R u7 Z725 7),Z2022,Z3904,(R u7 Z725 7)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u62 Z2339 62),Z3995,(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u62 (R u50 Z2764 50) 62),Z4095,(R (R Z1393 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u92 Z1446 92),Z2853,(R Z4137 u60 60)⟩,⟨(R (R Z490 u66 66) u73 73),(R Z1813 u97 97),Z3390,(R (R Z490 u66 66) u73 73)⟩,⟨Z785,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3938,Z785⟩,⟨Z1123,Z2404,Z4024,Z1123⟩⟩,⟨⟨(R Z270 u5 5),Z1534,(R u57 Z3011 57),(R Z270 u5 5)⟩,⟨(R u92 Z586 92),(R u37 Z1874 37),Z3645,(R u92 Z586 92)⟩,⟨(R u50 Z868 50),(R (R Z2219 u105 105) u123 123),(R Z3957 u60 60),(R u50 Z868 50)⟩,⟨Z1184,(R u121 (R u113 Z2525 113) 121),(R Z4043 u27 27),Z1184⟩⟩,⟨⟨(R u7 Z336 7),Z1583,(R u128 Z3297 128),(R u7 Z336 7)⟩,⟨Z683,(R u101 Z1938 101),Z3854,Z683⟩,⟨Z917,Z2276,Z3981,Z917⟩,⟨Z1222,Z2683,Z4069,Z1222⟩⟩,⟨⟨Z444,(R u37 (R u1 Z1677 1) 37),Z3322,Z444⟩,⟨(R u71 Z745 71),Z2029,Z3908,(R u71 Z745 71)⟩,⟨Z1019,(R u62 Z2345 62),(R Z4000 u27 27),Z1019⟩,⟨(R u92 Z1424 92),(R u62 Z2768 62),Z4106,(R u92 Z1424 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2296198 ok2296198)
