import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14228553812) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347790445215167578120) (lf 6107619411) (lf 16846250171)) (node (node (lf 1204243) (lf 2031823) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 6241869907) (lf 3522871)) (node (lf 88520954912905) (lf 9224227824150619963546) (lf 1859683) (lf 3375473)) (node (lf 106113677893785) (lf 97926681115943859833552900) (lf 16846266603) (lf 100065759117336))) (node (node (node (lf 1237127) (lf 16644489270) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 117112149942421) (lf 1835200)) (node (lf 117108257235091) (lf 1466419) (lf 6241869909) (lf 3539273)) (node (lf 981871590655615122) (lf 106115557138589) (lf 1603336999258325028) (lf 3441021)) (node (lf 11476983971) (lf 12101532535098593280008) (lf 909359) (lf 100066027552796))) (node (node (node (lf 24740957888517) (lf 14228652116) (lf 24740957888517) (lf 24740957888517)) (lf 1053937981860438178) (lf 119311441649815) (lf 3260687)) (node (lf 47832446984211) (lf 103915996995733) (lf 121510330736797) (lf 3473751)) (node (lf 8117414157133615890572) (lf 106115691405471) (lf 108203214782563847118798886) (lf 11275395112)) (node (lf 125906229436579) (lf 5436448781) (lf 811091) (lf 102265856147496))) (node (node (node (lf 1433735) (lf 15302418532) (lf 1433735) (lf 1433735)) (lf 8707709976289488486540) (lf 53332287332377) (lf 3375401)) (node (lf 18143619768329) (lf 105015642742935) (lf 1008928926708908190) (lf 3375461)) (node (lf 14966579355) (lf 581699) (lf 7047274537) (lf 14227767303)) (node (lf 127004935774371) (lf 1695943) (lf 974951) (lf 11543273516)))) (node (node (node (node (lf 1597587) (lf 15436513382) (lf 1597587) (lf 1597587)) (lf 97318121824421) (lf 14295916691) (lf 3113020)) (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (lf 26941055115281) (lf 14832853203) (lf 3277117)) (node (lf 972865490711134344) (lf 33539064438813) (lf 7181492323) (lf 3482023)) (node (lf 123705863905425) (lf 1630279) (lf 9224444023324234498218) (lf 13087473688))) (node (node (node (lf 22541666164741) (lf 12482895930) (lf 22541666164741) (lf 22541666164741)) (lf 58827831877675) (lf 121510330671253) (lf 3260675)) (node (lf 99516339658901) (lf 3959840803) (lf 53332555767837) (lf 3342667)) (node (lf 18143888236565) (lf 851282596235411612) (lf 130307766132901) (lf 3359103)) (node (lf 24741763391523) (lf 876635) (lf 131407344681134) (lf 13087506460))) (node (node (node (lf 112711552966797) (lf 15436611686) (lf 112711552966797) (lf 112711552966797)) (lf 26941055131685) (lf 9076798002144061571222) (lf 3375385)) (node (lf 100615985504407) (lf 103366241173652) (lf 1008927826794610844) (lf 3490139)) (node (lf 6375612447) (lf 105015911309471) (lf 128108608413863) (lf 1474695)) (node (lf 125906229502117) (lf 14832738501) (lf 2056439) (lf 11274936360))) (node (node (node (lf 1187857) (lf 2031811) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 136903762043093) (lf 3506473)) (node (lf 31337759285257) (lf 1107986125593821334) (lf 53332690051153) (lf 3506533)) (node (lf 8191210140627843104918) (lf 1630403) (lf 7047258153) (lf 15033171975)) (node (lf 127005338427555) (lf 663629) (lf 7986798647) (lf 117659287601196)))) (node (node (node (node (lf 4630618117) (lf 13087719478) (lf 4630618117) (lf 4630618117)) (lf 128104447402121) (lf 1744981) (lf 7449862207)) (node (node (lf 15944596496403) (lf 126458199326806) (lf 15944596496403) (lf 15944596496403)) (lf 97318524526761) (lf 16846151899) (lf 3227973)) (node (lf 32437539397651) (lf 1423171021246398492) (lf 15369789603) (lf 3391859)) (node (lf 8265006124671624741008) (lf 1035941177349128326) (lf 130307833233580) (lf 117657945423896))) (node (node (node (lf 2751668233) (lf 123157785346106) (lf 2751668233) (lf 2751668233)) (lf 96218878664867) (lf 990909030104334484) (lf 3514795)) (node (lf 810733705035423890) (lf 12148170915) (lf 6241820701) (lf 3391829)) (node (lf 85837127663781805736280084) (lf 4228341815) (lf 1062977070778040484) (lf 3473791)) (node (lf 55528357437477) (lf 1794253) (lf 202317522337840) (lf 117658213859356))) (node (node (node (lf 647185) (lf 1695939) (lf 647185) (lf 647185)) (lf 11068316686594672459788) (lf 1777753) (lf 3490073)) (node (lf 118209782145171) (lf 1499191) (lf 6510338135) (lf 3342687)) (node (lf 6375858207) (lf 106115691421873) (lf 9076843046387410583718) (lf 1572871)) (node (lf 30239724216359) (lf 14832738445) (lf 2056419) (lf 123156577386536))) (node (node (node (lf 5436219409) (lf 14362992726) (lf 5436219409) (lf 5436219409)) (lf 12819243183) (lf 136903762043033) (lf 3326251)) (node (lf 84628054252196339615170568) (lf 11584834534455804051498) (lf 12986944728738600517712) (lf 3424615)) (node (lf 18143888220177) (lf 5704884293) (lf 136904835915945) (lf 15435874311)) (node (lf 8486285992611741450374) (lf 6510223377) (lf 16712130743) (lf 16644407340)))) (node (node (node (node (lf 188423) (lf 117659958689846) (lf 188423) (lf 188423)) (lf 8560081976655523119240) (lf 12544182333624451366932) (lf 210014103650366)) (node (node (lf 46730922074117) (lf 16644833376) (lf 46730922074117) (lf 46730922074117)) (lf 97318390276241) (lf 1810525) (lf 3408201)) (node (lf 102815008792731) (lf 103916399665325) (lf 1876069) (lf 3219847)) (node (lf 11208532131) (lf 12101460473105837752328) (lf 7449960551) (lf 16644243480))) (node (node (node (lf 92368641532038) (lf 1572931) (lf 92368641532038) (lf 92368641532038)) (lf 129205167038635) (lf 103367511432038939215151126) (lf 3244301)) (node (lf 47830433718291) (lf 12282388627) (lf 121510733455517) (lf 3539285)) (node (lf 121506572230805) (lf 4228309023) (lf 1892455) (lf 10201653272)) (node (lf 99517145063587) (lf 1794243) (lf 202317119488048) (lf 16644276252))) (node (node (node (lf 1187975) (lf 14362894422) (lf 1187975) (lf 1187975)) (lf 130303739125901) (lf 6510288983) (lf 3178785)) (node (lf 7896026205551422750854) (lf 93696104730989123407855638) (lf 6376087583) (lf 3473761)) (node (lf 12819112095) (lf 12953559201) (lf 7047274597) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 647239) (lf 1859763) (lf 12081004588))) (node (node (node (lf 11879456905) (lf 15302516836) (lf 11879456905) (lf 11879456905)) (lf 12819226791) (lf 136904298930329) (lf 3408183)) (node (lf 84122774184073) (lf 138001528610971) (lf 12986944727638820388896) (lf 3359083)) (node (lf 10625756950164884652048) (lf 6778560517) (lf 136355080077480) (lf 85772107743256)) (node (lf 31339370061863) (lf 1728595) (lf 16712130793) (lf 1474627))))) (node (node (node (node (node (lf 1204359) (lf 14362771542) (lf 1204359) (lf 1204359)) (lf 89464347826474012186542088) (lf 5839151123) (lf 16846119099)) (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (lf 26941189365801) (lf 6376087579) (lf 3359035)) (node (lf 720660063086346376) (lf 9224218816401005428890) (lf 6913040483) (lf 3408241)) (node (lf 106113677893777) (lf 125908377247941) (lf 16040943843) (lf 102264782405656))) (node (node (node (lf 1368199) (lf 12886425658) (lf 1368199) (lf 1368199)) (lf 32438747504683) (lf 121510599237829) (lf 3195139)) (node (lf 99516339626131) (lf 3959873587) (lf 6241869853) (lf 3195211)) (node (lf 981886983952629915) (lf 106115557073053) (lf 1603338648727093284) (lf 3473789)) (node (lf 15235080355) (lf 647245) (lf 7449960551) (lf 102265050841116))) (node (node (node (lf 9887797112474236461060) (lf 14362869846) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1053944579064430763) (lf 122609976533143) (lf 3293455)) (node (lf 84023517438318590189256710) (lf 99517816152213) (lf 1008927827197329612) (lf 3490135)) (node (lf 1302559) (lf 106115691372719) (lf 108203214755541699262988326) (lf 11543085063)) (node (lf 99517413531813) (lf 5167947789) (lf 811059) (lf 12886278184))) (node (node (node (lf 1433759) (lf 15435874371) (lf 1433759) (lf 1433759)) (lf 8707709974640019669132) (lf 5973385241) (lf 3408169)) (node (lf 31338296188951) (lf 855784546461073558) (lf 1008928926440472734) (lf 3391845)) (node (lf 12819095703) (lf 680003) (lf 7047274537) (lf 14228185172)) (node (lf 100617059377319) (lf 1827023) (lf 974935) (lf 13087637548)))) (node (node (node (node (lf 1597603) (lf 2031796) (lf 1597603) (lf 1597603)) (lf 92919941079177) (lf 14698602707) (lf 25502122044)) (node (node (lf 14161207443) (lf 16644735060) (lf 14161207443) (lf 14161207443)) (lf 3288703017) (lf 16846135515) (lf 3277119)) (node (lf 972865490711117960) (lf 4094124077) (lf 6913024035) (lf 3506545)) (node (lf 123708011454617) (lf 6912925767) (lf 130307900350637) (lf 10201194520))) (node (node (node (lf 22541666230281) (lf 13893058618) (lf 22541666230281) (lf 22541666230281)) (lf 10994520702001000833058) (lf 990910679573217476) (lf 3326211)) (node (lf 117108525703317) (lf 3959840787) (lf 6510321741) (lf 3457357)) (node (lf 18143888236557) (lf 1564735) (lf 128108474179749) (lf 3383707)) (node (lf 55528088969251) (lf 12175328519692063703106) (lf 7449944113) (lf 10469629980))) (node (node (node (lf 112160656195725) (lf 2031808) (lf 112160656195725) (lf 112160656195725)) (lf 33538393350181) (lf 9076770979996205891734) (lf 3408153)) (node (lf 118208171548823) (lf 99517749035156) (lf 1826911) (lf 3211615)) (node (lf 2080595991) (lf 864796144299262110) (lf 9076870068535266394310) (lf 12214919222)) (node (lf 1026915284316102818) (lf 15906480325) (lf 2023651) (lf 13892911144))) (node (node (node (lf 5435957261) (lf 14227767375) (lf 5435957261) (lf 5435957261)) (lf 7449468971) (lf 119311441764505) (lf 3522857)) (node (lf 48932092911641) (lf 1107989974220062870) (lf 53332690051105) (lf 3539301)) (node (lf 1318945) (lf 1728707) (lf 860201) (lf 15033491552)) (node (lf 127005875298467) (lf 6510223437) (lf 7986667575) (lf 123156845821996)))) (node (node (node (node (lf 4630814725) (lf 12214460470) (lf 4630814725) (lf 4630814725)) (lf 128104447385737) (lf 51132995510293) (lf 210014640652382)) (node (node (lf 46730922074131) (lf 16644751446) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783085) (lf 14967070875) (lf 3227975)) (node (lf 50029725442067) (lf 106115557187765) (lf 15772475619) (lf 3252619)) (node (lf 1335331) (lf 5436399685) (lf 130307833036972) (lf 123155503644696))) (node (node (node (lf 92919001391241) (lf 125356808634426) (lf 92919001391241) (lf 92919001391241)) (lf 102816082665643) (lf 990910679573102740) (lf 3547567)) (node (lf 954848893111279762) (lf 12148170899) (lf 6241755165) (lf 3424597)) (node (lf 85837127663781805736230924) (lf 4228341807) (lf 1044961022799544484) (lf 3506559)) (node (lf 55528088969221) (lf 1925325) (lf 1657385142991847472) (lf 123155772080156))) (node (node (node (lf 647199) (lf 14227767363) (lf 647199) (lf 647199)) (lf 97318390292645) (lf 53332287348821) (lf 3522841)) (node (lf 118209782210711) (lf 34638441930791) (lf 53332690001951) (lf 3375457)) (node (lf 86441664369572614550798358) (lf 12953575613) (lf 9076870068535266164902) (lf 1572999)) (node (lf 56628540153895) (lf 15906480269) (lf 2056403) (lf 125355600674856))) (node (node (node (lf 9731940489) (lf 15033172047) (lf 9731940489) (lf 9731940489)) (lf 11745452199) (lf 136904298930389) (lf 3457325)) (node (lf 84628054252200188107210760) (lf 11584834534455804051482) (lf 12986944728738600517664) (lf 3457383)) (node (lf 53328528777241) (lf 6778626117) (lf 136904835899561) (lf 15436144742)) (node (lf 8486322021408760414342) (lf 663569) (lf 16577781975) (lf 12215287862)))) (node (node (node (node (lf 319495) (lf 123157516910646) (lf 319495) (lf 319495)) (lf 1044928033423917192) (lf 12544200348022960848916) (lf 1720439936224313406)) (node (node (lf 46731190509573) (lf 126459138850916) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766673) (lf 53332555817045) (lf 3424585)) (node (lf 102814874558611) (lf 103916399665309) (lf 1603338648727339076) (lf 3375485)) (node (lf 11476967587) (lf 12101532530699875680264) (lf 909419) (lf 92369446043676))) (node (node (node (lf 92369178402950) (lf 1597632) (lf 92369178402950) (lf 92369178402950)) (lf 102816082649251) (lf 103367511405016791359471638) (lf 3162383)) (node (lf 30238650343447) (lf 12550824099) (lf 123709890928845) (lf 3359063)) (node (lf 8117288054694580748428) (lf 11732412989545260630046) (lf 61029808365639) (lf 10469212167)) (node (lf 125905424130211) (lf 1925315) (lf 974947) (lf 94569274638376))) (node (node (node (lf 1302673) (lf 15033172035) (lf 1302673) (lf 1302673)) (lf 130303739076749) (lf 53332287348761) (lf 3359011)) (node (lf 1253401) (lf 93696104703966975552176150) (lf 6376054815) (lf 3490145)) (node (lf 14966595743) (lf 869299194305052832) (lf 7047274597) (lf 1695751)) (node (lf 88859811120685952352403462) (lf 778319) (lf 1728691) (lf 100067101294636))) (node (node (node (lf 14026940553) (lf 15435874383) (lf 14026940553) (lf 14026940553)) (lf 16040452263) (lf 1008925627905638552) (lf 3424567)) (node (lf 88520954929289) (lf 7010609527555859234970) (lf 15101321437) (lf 3457387)) (node (lf 106113677910173) (lf 55531042086981) (lf 1925227) (lf 92369177608216)) (node (lf 31339370061861) (lf 5839167571) (lf 16712130777) (lf 1597620))))) (node (node (node (node (node (lf 1335431) (lf 15033860192) (lf 1335431) (lf 1335431)) (lf 89464347826477860678582280) (lf 14430150867) (lf 138004414546106)) (node (node (lf 10403094675) (lf 123159530176596) (lf 10403094675) (lf 10403094675)) (lf 3288719405) (lf 12765570287955625000986) (lf 3391803)) (node (lf 972865490711134356) (lf 9224227823600260169882) (lf 7181475939) (lf 3441009)) (node (lf 123708011454621) (lf 116561924366530) (lf 16846282987) (lf 12886147096))) (node (node (node (lf 1630343) (lf 12482797626) (lf 1630343) (lf 1630343)) (lf 32438613270563) (lf 121510599237781) (lf 3227907)) (node (lf 117108525670547) (lf 3691405347) (lf 53332555767885) (lf 3244363)) (node (lf 981886983952621714) (lf 103915996946589) (lf 128108474425541) (lf 3506557)) (node (lf 8338730055520019054755) (lf 745551) (lf 7449927727) (lf 12886179868))) (node (node (node (lf 9887797121270329483268) (lf 15033958496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064422562) (lf 9076798002144061571270) (lf 3326223)) (node (lf 100615582834835) (lf 103915996881045) (lf 1008927827197329564) (lf 3539287)) (node (lf 2214846487) (lf 106115691372703) (lf 108203214782563847118569510) (lf 11543830572)) (node (lf 125905692598437) (lf 12249052440094493409292) (lf 679987) (lf 11274838056))) (node (node (node (lf 1695919) (lf 15436636262) (lf 1695919) (lf 1695919)) (lf 8707709976289488437388) (lf 6510288921) (lf 3424553)) (node (lf 18143619751945) (lf 1107989974220161190) (lf 1843297) (lf 3424613)) (node (lf 14966579351) (lf 811075) (lf 860261) (lf 14362001415)) (node (lf 127005875314855) (lf 1958095) (lf 974903) (lf 13892943916)))) (node (node (node (node (lf 106663500726406) (lf 102266795671606) (lf 106663500726406) (lf 106663500726406)) (lf 128104447402149) (lf 14430134419) (lf 25502122044)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288702993) (lf 14832853147) (lf 3350935)) (node (lf 1269787) (lf 4094124061) (lf 15504023779) (lf 3539313)) (node (lf 123708011454609) (lf 98531217821735768159698950) (lf 130307497500845) (lf 13892780056))) (node (node (node (lf 1677860873) (lf 116560715481146) (lf 1677860873) (lf 1677860873)) (lf 10994736874783114616866) (lf 990910679573217428) (lf 3350935)) (node (lf 117110136316053) (lf 12282405043) (lf 6510321693) (lf 3490125)) (node (lf 33537319477269) (lf 34638576148527) (lf 130307497435301) (lf 3408255)) (node (lf 55528357404707) (lf 1695949) (lf 7449747505) (lf 13892812828))) (node (node (node (lf 112161729937549) (lf 1695811) (lf 112161729937549) (lf 112161729937549)) (lf 11068316686594672508964) (lf 9076798002144061472918) (lf 3424537)) (node (lf 118209782161559) (lf 846776247694688404) (lf 53332690034775) (lf 3277151)) (node (lf 6375596059) (lf 864796144030826654) (lf 9076870068535266394278) (lf 12482723847)) (node (lf 1368103) (lf 13758931085) (lf 2023635) (lf 116559507521576))) (node (node (node (lf 5435957257) (lf 14228774996) (lf 5435957257) (lf 5435957257)) (lf 7449468967) (lf 136904298930391) (lf 3195179)) (node (lf 84626873552489231146975240) (lf 31339772715033) (lf 53332689952801) (lf 3359079)) (node (lf 18144022470681) (lf 1859779) (lf 136904835916005) (lf 15301640199)) (node (lf 127005875364007) (lf 5436448785) (lf 16712130791) (lf 125355869110316)))) (node (node (node (node (lf 1105927) (lf 13893025846) (lf 1105927) (lf 1105927)) (lf 792726454291169416) (lf 12544200349672429731908) (lf 210014640652350)) (node (node (lf 15944596496389) (lf 125359358771296) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783081) (lf 14698569883) (lf 3342663)) (node (lf 50031738724379) (lf 106115557187757) (lf 15504007331) (lf 3449251)) (node (lf 6644097059) (lf 7047012421) (lf 130307430383788) (lf 125354526933016))) (node (node (node (lf 756688309946753158) (lf 126456320278586) (lf 756688309946753158) (lf 756688309946753158)) (lf 102815948431523) (lf 1761367) (lf 3178765)) (node (lf 1237015) (lf 12550856883) (lf 123709890978005) (lf 3473749)) (node (lf 88521223397525) (lf 4228341791) (lf 1062975421309026468) (lf 3539327)) (node (lf 55528357404677) (lf 1794255) (lf 202317522141232) (lf 125354795368476))) (node (node (node (lf 647215) (lf 14228676692) (lf 647215) (lf 647215)) (lf 130303739125925) (lf 5973401685) (lf 3522845)) (node (lf 6715326495144419672198) (lf 93694038668630720082395158) (lf 6510338079) (lf 3408225)) (node (lf 10805829787) (lf 12953575601) (lf 9076870067985174806694) (lf 1597447)) (node (lf 56628540137507) (lf 1695823) (lf 2056371) (lf 126455112319016))) (node (node (node (lf 11879456909) (lf 15034081376) (lf 11879456909) (lf 11879456909)) (lf 12819226795) (lf 123709622493337) (lf 3522861)) (node (lf 84628054252200188107194376) (lf 11584834534455803985946) (lf 12986944728738600452128) (lf 3506535)) (node (lf 53328528777233) (lf 6778691653) (lf 136355080093924) (lf 2031623)) (node (lf 1384489) (lf 6510223377) (lf 16577781943) (lf 12483723322)))) (node (node (node (node (lf 581639) (lf 125356540198966) (lf 581639) (lf 581639)) (lf 1044931881915957384) (lf 12544200349672429617172) (lf 16711950529)) (node (node (lf 86321931657363) (lf 16644866148) (lf 86321931657363) (lf 86321931657363)) (lf 106114751733905) (lf 6510321755) (lf 3457353)) (node (lf 120409073885339) (lf 103916399599773) (lf 1603338648727339044) (lf 3391869)) (node (lf 12013838499) (lf 12101532535097922191368) (lf 909415) (lf 94568469331996))) (node (node (node (lf 1155085) (lf 1572943) (lf 1155085) (lf 1155085)) (lf 129204361715875) (lf 103367511432038939215052822) (lf 3211535)) (node (lf 47832447000599) (lf 12550824083) (lf 123709890928797) (lf 3408215)) (node (lf 8117414157133615939732) (lf 106115691405495) (lf 61029808136231) (lf 10470088732)) (node (lf 99517413499043) (lf 1053962173398220994) (lf 974931) (lf 12080971816))) (node (node (node (lf 1433745) (lf 15033983072) (lf 1433745) (lf 1433745)) (lf 6936768500368374268044) (lf 5973401625) (lf 3227943)) (node (lf 18143619768341) (lf 93696104730989123407757334) (lf 105784551419033653416149022) (lf 3514795)) (node (lf 10671579287) (lf 1597507) (lf 57731273498665) (lf 1105999)) (node (lf 96218610196643) (lf 909391) (lf 1126035161941164210) (lf 102266124582956))) (node (node (node (lf 11879587985) (lf 15436734566) (lf 11879587985) (lf 11879587985)) (lf 16040583343) (lf 1117015867454554264) (lf 3473719)) (node (lf 119307817394327) (lf 9224227824150620029098) (lf 15101304993) (lf 3539307)) (node (lf 106113677910169) (lf 55530505150469) (lf 1630363545429098538) (lf 94568200896536)) (node (lf 26940786647049) (lf 6107603027) (lf 16712016089) (lf 1474639))))) (node (node (node (node (node (lf 1335443) (lf 15302295652) (lf 1335443) (lf 1335443)) (lf 89464347826477860678565896) (lf 14698586323) (lf 3113052)) (node (node (lf 14161191059) (lf 125358553464916) (lf 14161191059) (lf 14161191059)) (lf 3288719401) (lf 14967087323) (lf 3522875)) (node (lf 972861642219094152) (lf 1548349) (lf 6778806307) (lf 3457393)) (node (lf 106113677861009) (lf 125358017388738) (lf 16846250155) (lf 10201096216))) (node (node (node (lf 1122313) (lf 13087752250) (lf 1122313) (lf 1122313)) (lf 58826892337187) (lf 119311307415701) (lf 3252619)) (node (lf 117110136283283) (lf 3691405331) (lf 6510321749) (lf 3293515)) (node (lf 1286173) (lf 864795044787617948) (lf 130307766132933) (lf 3539325)) (node (lf 1351717) (lf 876623) (lf 131407344877774) (lf 10469531676))) (node (node (node (lf 95118293082253) (lf 15302393956) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 8191327264458147414166) (lf 3277079)) (node (lf 118207768879251) (lf 103366241173668) (lf 1008927827197264028) (lf 3359067)) (node (lf 4228128799) (lf 105015911309487) (lf 128108608643239) (lf 1474567)) (node (lf 125906229469349) (lf 15906513101) (lf 1666396739890462770) (lf 13087604776))) (node (node (node (lf 927837191354318982) (lf 2031683) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 123709622509781) (lf 3457321)) (node (lf 31338296188949) (lf 1107989974220161174) (lf 53332690051161) (lf 3457381)) (node (lf 14966841503) (lf 1614019) (lf 7047258153) (lf 14362402902)) (node (lf 100617059360931) (lf 1712209) (lf 7986798679) (lf 116559775957036)))) (node (node (node (node (lf 2483134469) (lf 12886392886) (lf 2483134469) (lf 2483134469)) (lf 97318121824393) (lf 8043744303020015894674) (lf 25502122044)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (lf 3288670225) (lf 14967070931) (lf 3547567)) (node (lf 32437673631771) (lf 4094009373) (lf 15772459235) (lf 3359091)) (node (lf 8264866511433774596240) (lf 963883583311200390) (lf 130307833233612) (lf 116558433779736))) (node (node (node (lf 2751602697) (lf 117660227125306) (lf 2751602697) (lf 2751602697)) (lf 10994736881380318601250) (lf 972894631594852500) (lf 3449251)) (node (lf 117110136348821) (lf 12550840499) (lf 6241820749) (lf 3375445)) (node (lf 51129505521685) (lf 34638576148511) (lf 1062977070778040516) (lf 3441023)) (node (lf 24741763391493) (lf 1679555) (lf 202317522337872) (lf 116558702215196))) (node (node (node (lf 112161730035853) (lf 1597519) (lf 112161730035853) (lf 112161730035853)) (lf 11068262641749675245580) (lf 9076798001593970114710) (lf 3473689)) (node (lf 100615985488019) (lf 103366241058964) (lf 6510338139) (lf 3318163)) (node (lf 4228112407) (lf 860289795624386718) (lf 8781695141208057757862) (lf 12483354682)) (node (lf 30239321546787) (lf 15906611405) (lf 2023603) (lf 117659019165736))) (node (node (node (lf 5436088337) (lf 14362001487) (lf 5436088337) (lf 5436088337)) (lf 11879702699) (lf 123709622509721) (lf 3309867)) (node (lf 84628054252200188107210772) (lf 1531963) (lf 53332555735073) (lf 3408231)) (node (lf 53328528793625) (lf 1613893) (lf 128108608659625) (lf 15301927012)) (node (lf 6715398561535624495238) (lf 794705) (lf 16712130775) (lf 126455380754476)))) (node (node (node (node (lf 73735) (lf 116560447045686) (lf 73735) (lf 73735)) (lf 1044931881915957412) (lf 12544200349672429731860) (lf 210014640521278)) (node (node (lf 46731190542357) (lf 126458870415456) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766697) (lf 16846119067) (lf 3375433)) (node (lf 50031738707987) (lf 106115557187741) (lf 15772442787) (lf 3187075)) (node (lf 87650737709102135901454371) (lf 12101532535098593296452) (lf 1957999) (lf 126454038577176))) (node (node (node (lf 83572548509830) (lf 16644522042) (lf 83572548509830) (lf 83572548509830)) (lf 129204227498147) (lf 103367511432038939215151174) (lf 3195149)) (node (lf 30238247673875) (lf 12282388643) (lf 123709890977949) (lf 3490133)) (node (lf 88521223397517) (lf 4228309039) (lf 1062977070777794724) (lf 10200743943)) (node (lf 95119098552483) (lf 1925327) (lf 1657385142991847472) (lf 126454307012636))) (node (node (node (lf 9961593105864873607174) (lf 14362001475) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130304812884139) (lf 48934106603545) (lf 3522847)) (node (lf 7895918115861830975622) (lf 93696104730989123407855654) (lf 6376087639) (lf 3440993)) (node (lf 10805829783) (lf 12953575585) (lf 1908841) (lf 1105987)) (node (lf 56628540203047) (lf 663631) (lf 1859795) (lf 16644374568))) (node (node (node (lf 10805715081) (lf 15301640271) (lf 10805715081) (lf 10805715081)) (lf 16040452267) (lf 136903762026649) (lf 3359031)) (node (lf 88520954929301) (lf 138001528627387) (lf 12986944728738332016672) (lf 3539303)) (node (lf 53328528744465) (lf 5704818693) (lf 128108541542568) (lf 2031751)) (node (lf 26940786663461) (lf 123159329751244) (lf 16577650871) (lf 1573044)))) (node (node (node (node (lf 1122439) (lf 126456051843126) (lf 1122439) (lf 1122439)) (lf 1044931881915941000) (lf 119311307530437) (lf 2031840)) (node (node (lf 99516071190675) (lf 16644882534) (lf 99516071190675) (lf 99516071190675)) (lf 797232803100295312) (lf 53332555816989) (lf 3490121)) (node (lf 120409073868947) (lf 106115557138605) (lf 13134550210374361710628) (lf 3416479)) (node (lf 15235063971) (lf 12101532535098593296392) (lf 7449927727) (lf 12080873500))) (node (node (node (lf 24740957921293) (lf 1695936) (lf 24740957921293) (lf 24740957921293)) (lf 129205167022243) (lf 119311441748119) (lf 3244303)) (node (lf 30238650327059) (lf 103915996995749) (lf 123709890863261) (lf 3424599)) (node (lf 8117414157133615939724) (lf 106115691405487) (lf 108203214782563847118798918) (lf 11274616839)) (node (lf 125905692565667) (lf 1679437) (lf 974899) (lf 100066832859176))) (node (node (node (lf 1302663) (lf 15301640259) (lf 1302663) (lf 1302663)) (lf 8707709976289488486564) (lf 6510288981) (lf 3309863)) (node (lf 31337759301653) (lf 93696104730988573316399126) (lf 123710025195735) (lf 3539297)) (node (lf 12819095707) (lf 565315) (lf 860263) (lf 1695879)) (node (lf 100616656707747) (lf 1712335) (lf 2023543) (lf 12886310956))) (node (node (node (lf 7674638256168252833928) (lf 2031695) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715651750) (lf 1794139) (lf 3506487)) (node (lf 119307280507017) (lf 9224227824150620029082) (lf 8302034753247350751392) (lf 3285391)) (node (lf 123708011454623) (lf 55531042021381) (lf 16040960235) (lf 12080840728)) (node (lf 89464347826477860678582308) (lf 5704933395) (lf 136905708339416) (lf 1695924))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x138e1f184e2871f0da41c741f3804607ca1c8c369072100ee00f803a806b007c01a4a338b3a28c62818540945f0fec05e843886030c0402b46418c820cea516c0bd105d188e311800094570dd41ce4a2983a6080a493c5af0b72166c14788f48d0f1a3c34346838e561a0a03ec07d124d289e28881a4944b0344173470f8e561c3a511c23505f9288630082fc846f08dc0d24a1f8996111250ec5f701a60b9a1e8c3cf07a2098250dc0cd088d27f641589fc9433136c26b88f48cb3196402b4a1789e20e4c21b46598c761c5c32c4a1580ba016c1a74a138b3a20d24bcc1d3089b16742a24447888e1734226464192f2015a180c6ff0c810bee18085d505f528462cb8552941f20c4268882e941b031c2244a0b87f6105a4a5c2e705ca03244a54a0983c60b92503c5970c2912262448487088928161a2834300cd247e14e891e940700cc03f42ff856a0c5c17f4a0187f610ea4ffc3ef0b711326286854a898b13241d884c493fb1d3c03349fb836e08d412e49f9846a06924fbc401099a10da348c7130d2127d605e80f093e70e5c21b86bb0d2d1afe279862f8c5e1afa4f8c44b089a102c270403580ee040401a49ef915a1c6a354c6a9075527b6157831905990fc61f8839e924b0ba41738279124927ae171820b059527a64ec89670c15279e300897c93cb175c2aa49e38596176c21749e18dae13e24efc321059d27762e1860d13b71b9c28e492f87f611541ba8419125e146a0eac55f06ee276c2a1853f03aa166445149db8a12142c45149d9894e105a4ebc0bb016e189a4d2c37513492756265844e93a718344e8c967082d273e30489cd91c216e24e5c1df11e5272605e85eb05b1271e2b98532938b0e2c2a149c385360a4c03349c18dce146a4dfc17309f124e630386e792721b9a494c4651351194e18f82c68ca324a4328464d8e2a1932319c6330ca518f631e8056937b0e2c4ddc5030a7d26e605682c8936f02bc16449b58092098a046c0c7011926ce0f282e49363020c16449af8baa0b1a332c7150cc926b60e382c6935707241664993812e264a4d4c3ef09f1269e06882e88d4b1a941d546678cce1c2432749a58a06146a4d1c0cd089526861ba85650a4504960448124933f11c42ff499d895226624cdc51f0b8210624ccc45f1331244e1ba891293330dd420e4997819a0b9a4c9c173132526562318993806203d24c8c56f0a61263e0248140931b0cac140835a81f703ec10a498b83be0b924c4c1af040d04960ae8124930f1b7432849858ad60fbc1cf4983819a0ba24c0c5e903a60b5a4a9c3310bca254c304497f8032006c16d46bb8e561aea4bec2b5067a0bfa4bdc313121525e632086ff0d1525de1c1842a92eb032403348c191821a0a4b9c8ab0e3525c62c285dc92df07942a8496d83ca153213bc57f0b5209f413b82fc92d70fec21c406d873a01b41cb49698b7e185a4b3c7210d671c54359495f8bca0cc416c434992be019c08c834905fd257e119895e92cb16742d749638bee0b9a4b0c5110a611a8e35183aa92bf0d1c17e495d838e0b2a4adc1b70429256611a830286830cfc1a0495789a2185a148c29100cd25562eb842c92a7185c4a8c7290e35253e10e8199043d23e625384f88ddb23e4376494d867a0b9a4a5c1e300cd25262f885fe928f08d412f49458a1a14ba4a1c1bd059925064578542927f180c182493d8b9614c249dc5c905fd19ce12886730c1124e63848722926f0a5c0e1821e843306dc14881dd043124d60ef82b705d124ce0ee82149263062c23c810886830d04033492f8dce1c2435a492383c6248c1a1892d8b9e0baa495c1df056e0b8a494c6dd0e49249e138892582b2019a491c34305c5248614a81e30439195631986548ce71c8c3848672923f0a54033491d8b72148c48dc7030dc71c7c371491983720b1a48bc2b1058d2456203842c8c5f18bc36b491387f61062482c0a71209239627c86b191ca1ac2488c2b3013e0b22487c29703860852336c7190cd924360e187ec92170abc163485590aa0032484c5d70855241e3b1886d00cd2416204808c8dcb1c543724827904e1d3c0064903838e0b3a480c61311ff1ca436948fd85660b2247dc5d90a6523e6395870091ef0cc430b46778cee1cac32448f580ae0eac31e87190d4523ce17282e902c6035a478c5cf059523be2eb841f0a6523b623984bd08591b6e36e86da91d717f4295842e91d311dc2ff48e789e61c7638e88e58e3e1b52471c40508952386458870291bf16c446ec61311b71ca438048d98566029c16446f18e2a1bc2340c6330d011ca6395872891af1bc438a872e91ab0ab417348d38b3a16c2468c4d109e5233e2658612919b1cbc33dc7150cf5232e39788c98e2a1afa463c4070bb923160e985409187101422248c18e561c6a45fc0a1081210b245ec4b10c151c3e38785c6917702bc16648b98bd215042e182da8d2b126430346458d2a18b602b862d0c8922de0238066916b12b427948b382fe063403346b786de1062318c6310d6d22c638f871c915f1b84456c72b0dd922ae39586769153001c0e54639826604c40208111021e189e00080570c461c6431e4045826604c402281110c72189600086270c49229e38486e6914b1c7c35848a380020eac31287130d492286419882d06ea10521ddc3bb0019075e0eb859f0a81) (ReplayFast.packedGroup 6 0x294a574c1eb0df52b9e39086b308392b9639086b308292b8e3db80a30de52b862828a7295bf028c38848bd861a22f20a2c14501e10cbe15180bb065d2b762e085428a0f1a94283862495b71cec3d388f495b31a3c5578a9711e92b5e2fa851503d6153256ac2c715a70acc158882695a307243294acf83b60802566c3310c292b2e1fe841495931ecc19287ea958f05bc05d80f2958b166c30a4ac386b628744e14ac186420c7c3ce4abf8f66028c0064abd895e181a55dc2ad154a0b1c0e481c10d8e028c3ce4ab987ae0f6c2784ab785661bfa55ac3d707ba16ba556c5071559262643b885f0eda23d20d4c1a90c4a00a44c441a98352073c0ff4ab38a2214d2197c32f05b12ac6015817101e92abe19c83370c792ab60d5851c9557028c4134aa981461c22553c7eb0392225224dc49b09e52a9615682c895470dac1b685dc95430a1c2dc4a9f87ae0f6c27b465987d6129427841798cb205e254ec3dd07b6184a54dc36306ca1c3a541c4d515052a661998a978b42185254ac5970a992a4e26a86449523167452b49b1855a0b9417488f306a626c2547c56b13fd2a362658a8b8b3a17843094a898a0a1472543c3fd0936105a542c59b0b612a0e19a861691bf15842ce88de9503178c4494a7f91b616c200cc8970032224253ec32b14a5291641f8a4494f7155443e4a7988da112a531c84508da210a4cdc463133500661fd8a62802f006400b80f094cf299c2254a758712165c2a54993812e12a453a899294ef1b8c34c4a758c9622944cc4a478ffe291a539c1b10a3929c617282e902c629be04180d694db205400580090dfd29ae21c86bb0c9129a61748279033207c248dc91b0b61299e06984e10889299605186fc94c7118404b84a9082d298614587de94bf09e40f84a5d8a1a15b42984a5b855a0b1a52cc54b0aa209ec2d44a578c26232c21b491d85160fbc48e4a558d5616e24abc5e312ad294e2f0859d0c29294634d8704933715a41ba899a949f1a6c3974a4d899e135447a4a4b806215ac10349e593ca113a144c2ed01ea03bc01589d6832f08942858196807f0a2401f825094930ffc20b4a478016002437d4a458016002437e4a438cd61a82520c5e503a2168416b88cd0c2928fe0518706947b0ac451dc1bd058d28e634e864e946f0acc05182c8946b0fac47a4a2b8ad228aa517c7290c2921660b984a908c221644c94a218662179415182ed11aa1f1c16b495f8016002436e4865806211944c247c783a22192196c32d0f8d24ee00580090e0d21a6111862690cb073c4eb486181e219dc46a485d86ee107242cc3ef0c9a278242ac28b0b7121462dc86650e0919161ec86450719213e2b6850d107714cc298881187960e123fdc1b1040d1f8e2f282d68f8f0a8c11182f08f53057404480d88f130c74023825c8ed7174c2164347856a08d40db81df034a172c17482e501920d1c0338033053208523b1c29706b51d7e11a8a2100151d6622384490be60e42287c50f0bb9028615e82bb07710236050808c85ff047430182fe8eab1d541e88261079a10c23aac3cf079610c2149c31505260a6c246473d8b9e24ea246c34100ce046417d411f891a180c08f872b85760c0a38fc5d3085d1c662ed8430823f180c1dc811f057a0c0a2a7c54f0b96154a08fc11f07711c5e2ed82bb0e2b0d9c21841d58bd207521a4c31d06911c4e2f5895e801b1dac00647098e721c22383c7770e0d1bfe3a586fe8dfb1d4c37e46fb8e921bea388c76310a91be63b386f88de71dcc37946dd8e7a1b72367c76f0d9d1b263a086c88d8f1d1436343bd8ebe0ef2351c75d0d451a3600a868c86d300941b4435d8eae0d721c7c3e1071d0e461f083908d871d7c361438d87b20d841c643bd8eb20ef2005c00b0779002600483bc801b217400647098f120032383c86900191bfe408800c8dfb20ec00646fb8ff6003237cc85900191bce432800c8dbb1ea400646cf90c20032364c7c700191b1e3f1800c8d87214400646a3909e0032346c75500190ee61dc800c86d30da4006435d86ba00321b5c36b00190ebe1d7800c86cf0d9c006436d86da0032315c68d0c5519c6346867087571b3c1d540578d9e015a000c6ff00011976389865c8d271c4c349468f8e321a8a311c7190c4518de38c86368c771c5c31d41538d1e054a335c68f0cd519d634786748d371c5434d45c78e3e171a342c71f0d09190e36e86428c7f1b7431f46ad8dba1b0a34fc6dd0d3d195e3848656878b1c241e246ab8e121c1a353c7090de51a76384869c8afb1cac2be44858e5612120cbc72b032d171e38885c68afb1be42be465b8dfa15f232bc6fb0af9121636384848c871b2424243c58d560f1231fc6ad07890eae35383aa832f196c0cb41538cae054a02bc64300ad18ee31d80568c5318fc02b40018c520002315c62b000107561b881d48c730c2431c4a1788b2285a4ebc01913ad0d2615a83489327117c4c9427787ca09da4afc457145d075e2f481d685ff0cf417f48d58546257a0edc01b03b5076600d81d889bb0f6c26e438186be0e021c6c01d0719030e00c80c287ef17c446a438586ce0e1201cc01f007100de00f803687bf0f7c1fb40d78042035a06cc02101b1035601080d483e3008c0f841ef804607ba270c3e309c1103e1b5840e870f0d9c1c345a787ca169a2d4c3e50b51)) (q (ReplayFast.packedGroup 6 0x129c527871b0e4a2ebc39486db0f8213e42b9816b06b60cac5298b8c9767293c2b28af10fe925b6411861d10620fbc253896d106615944e6860692db208c30e883107de129c53a8783149e17c43038723175e1aac3e085b90b6a15cc4b6433b9046187441884a714ea1e0c52785f10c161c8c3558baf0f820cec1f7868b106615cc3458833139e16d44b6c55f0b2e20d4286896c8d1715944e7433b949e29d43c188230c3a20c4253860b175e1f0439086e505020cec419868b106a26962ac89a48d1715c40f282170b57069c4d0433b8502293c53a87831046187441884a70c162ebc3e087250db62c0439186ab0e421a6c38d872905a21d3441288290ae60fbc57f84f909e205bc2678bb306021a2c19d8bb514a6166c2d5864511ea2ede1b88396976b16bc2af8b8d906a07945c6821697670a1455d87f4975f187441884a70e9a00c45494a7596ca29d25d1ca5311ae15125cdc9bd13df27bc3044a75949e17c44188b9b08e217f423b882f105a129c1fd8a0f0bc60fbc27889010da61b542ce88a5106a2dbc2868a74974320bc1fd8831094e283c2f1860b0e361c8439286bb0d661b6c50b8414973717c42ff8ba3104603342f8882b02ce2e6c2a48ba105d12e8e2f885ff0aae20c45278ba3106a15c43e083ef175b2eb41838823141e2ebc5d8c6070e3a13c25d7c499095a129c3d1882d01560604085814100e600e25d6c83107de20bc3a688251052182459a89cf0e361c8c39282690e521aac36d8a0f12ae2e642788147095612744934bab8c5e10da5d1c5f10bfe20c45d1882297531264256842d01561e8a4ddc5590bc216744dd4a338ab228ca5a6c0ad03922a6a4dec5e30b3a26f2527c8230c3a20c45a6878308a217c422f8459105a20bc20280cd149e17fc2248b9b068a13842b68ba78762121c3b54b4d904618742328830949f114441885f1019a17fc5a68835149e1882373c6e70c1d2e9624c861d10622cdc25384ad105e20b43d1840508d202bc2164ba389ca293c2f0859d016a03344178a0f0716116459b88cb0879293e2f8882b0e9e293c0c3892517430ab43fa4b9f8daa2e76458860a949f14e45cd882f0aae17f41c581090c3a009c418845907de16741cf8a4f166d2e6e23885f110561d3c30e839102cd2e661f784f6972f112c2228165010603525cac67b0e5e255a0b3c447089627c42ed8167143918ee1c2852e8c6b18ec31a804297271594286883297230ec41c34b8f86de14ba5c6c1c70fe91ac6358841497172d7c1cb4b89880a10aa5c3c4d1149a19141b98396970b02a41644b838b8214fa5a6c45108ca117c3c1882d019a2d342a482ea946b0fd451a4b81817a2dfe22d89c90b8a10e25bec3ef0ad616da5bdc59d16f32594376853e96ef16744804b758a7e1bc43978b368cef0b6c33b80f096e70fec20b843716e3229435e46eb8dd619ac5254b6f87f6104422a88a096db029c4134b6b8ac2074c2ce82db169e15024e5c2b113952da610b821b00f200da29bc5310a6e172c21385fe96cf20c45b2c61d10452d8e35686f494bf297c1fb42078ad200c4103866701e52d860dc882696bf1a7436c4a9b8596278c15982b106cd25fe28685508c8f02d42658758860b20c42288469141e13ca061c30505fa0c5c090400191562a6c4bf82db05ae00040a786470185274604b84b113a222f25aec823061a1fdc18587a514cb29943ef4b5b838e14ca5acc5ef08d2230a5abc27316ad288e15d8a22963f272458f871296af0684120492f8a0624ba5aac1c3055e0c641634b53855a0b924a6c2b5129929a653483f696a3055c06a4b4f8d4e19f23b5c38708551c7e38f83c90ed525d650282e505ce07b44ba4b4d8bee0334471423f847e06925a5c2b705720d9a152c2a5054e188a35fc4610d7e1c4a5a1c4a707de2d0a5a4c3210f452d1e2e98444968b184c46dc8db0b5d2d0e48084d115252d0630488e10b612cfe32686d69557209c55588fc967b0ab419282c914b606f456f4b3b94e62ce645387230c112cde2f184d10c252cd63048b3391c216ba53ac5e30d761ca421b8a750c252cc61768af4965f117c20e8a8706e223d2596c45f094e182c39086e50d662c92573c09709622b9c45e4af78e4a1b6c39086b30e361aec2308af696570c841644b298bda15442a58b2784f607ba592c3750ad22c8e28d85c108292b261568ac90fd6296c16481bd157d2b961fe84a115ca182a590c28b139d2c7e356867e963b29744088532920324042784b1b8f3e0c8c3ec4b19839223ec5684b17839207045874b1585920b3c15982b103921b1a589c61d112d2c4630e87ea95772b0455d4b0f8f3a28dc3634b0d88c2129c573860696170ab41654b098d3a1ad2532c32514c92c1e176880e960b22f438e8afe96070acc15887069417115c5054b0188c20fd40bb88f88263043c0b6813095ff118c1f78afd82e623e257dc4610ace00c457cc37515e52bde25383fb0bc613444ec843901ba13ca57ac3310546255c46689c895270fbc2b586070e421c8c392869b0d561b6c4c285b90b5e13c4143828f0b3a2a4a578c4a70c0e1c8435986e515e12bce25383ef0c0e0e8434d872094cb0ab452d82c9037a2992578c2ad14b60b240d3808f0a3a17044ec4aef8d661b94291851b034e1704167808f08312bb623089d895d70a8c1988981119a) (q (ReplayFast.packedGroup 6 0x20cc56887f4801f000419d880d05da003c2f48b6a8cef003c19d880d03a6158c2f4853b915a16742a0400f801e0cec406800105da074c2b186a7105e00c429c874f072217a42e1853b0d8219dc102866111561ca45a746778676203400085390e9e0e442b182ed03a61a9c41785c3001e14ec3608ba1114a142c2e085ef0bd20a3c1438ba905b619ec3978677105a233c4614677867620342e181d300020bb42f482db0cf61cbc28580310e9a209441484630cee2c245578a52975317bc000833b101a209441480b513ae238c416846301320ddc20c4ba183a617a417686790e5a2d3e16d80b5119e111a360c50b0b860cec406800105da074c2b186a7105e00c42f4882510521144234846d105a20c41f7844d0cf2198c34c86d505b62604102820307422c04133801313ad11362538bb2801f0cec40681d30ac617a4226833b101a000417681d30ac600c441186f70cd6081410181a70d820a843fa82c7063e003a360c56300020cec40682ed03a61bdc37a869f0d021a9c41785ef0a721d3c1c885e905b602d4360845108c6238c41646c1800200c4411839f07de1332353c5e9017a11741c586a7087617142e082db169e150a353c5e90d8a1b0434086a705b6170c2a14b7f8676203400080bd0bd610d44188a0f12ae1cd439986810d5a2dfa47fc61711fe13ca5bbc40508d217bc5ac88e3172e05942168b6f890e13825b6c5e9017a0e2c5004a7f94fe1852584c0930132188a528c5b914a20e82548c2a505b5284e529859d14fd1e0e4588662801f0a2c3ee40018f06000400787c0933f1ca4529400f801e2d9a481c95114a5003e48188350ae2267c4178a13001e2e8a509c5ed177e17fa4cfc903106a15c42f6899e9207240c2b98b0912060cec40685e909ca20bc22c8a13105a11dc1cd85cd07de2ea45078b76942720bc1c58459067620342f484e507f620bc5078a90920720cc4818833142620bc584c5ef133d284e1f7855b0a060cec40685e91611240e4818b6d105d240e1f7855b08e22eac5d648a18a3629dc1cb43c58aca0dd4253845f1142183c2e089c0873715cc2ff400f88a211c423c8477105a2e84183839b001e1fd21cdc477105a11e441884a71771003e238882f08ee20b41fd84791062129c228800f082e023c48141fd8c2e18540ea85ff0c3a17bc50741d58ae2284a05fc18101560412007c47108f211dc417883116de20b2000c78303aa2d94418882f0bde11c42ff8bab17822f24419855703ea0cec406874d104a20a41f78577139a183c29c8281051e0a1c145871b0e421c8c39288230fba1ca434d86e50d561b6c2d7859b0bca00045268bc5063e1fd2000caad11560dcc1e285230a36003c0fe81fb03ee170c000839b05b602fc3224bc99066155c0fa833b101a1d344128829060e208c2bb85e507de14e4303871b0e421c8c39287290d361b9435586db0b7216bc140828f050e166c5e284d5149a19141b98bc7873607f42914bc58c2e13d41958bc382d60d6a5e0c1d5105e11c45b28831175617bc2ff85570ada20d41f78bad8c0e23844b24bab894e20b42028ba883ab2d9441881d5106a0cec0fa874f086a0e3c5d58bbf10660fbc22c856917592efe419845108f211dc418882d07f622825d5c5ed0ada14345d18551165211dc0cc883a974717b42b685fe83ab0754411459f8b3a2e8a0eac38b067620342f584350b3e0754416861d106211645078bab17520fe45484bab8c3a20c422c833b101a17ac21a8a0f07de2dda0eac1d5099b187441841d588aa0fec1c58563067620342f5843509ca129c0ea841506e213322cfc45108f220c423b882d07f6158c19d880d0bd60e2c25381d5082a0dc421a84cd899a1b045078436899b20c41c58563067620340e985eb0e9a2094414869d0d4e150c2a2850907160fbc4c2859f005e13344fbcbab09e1133626984cd11e907561fd883107160cec40685eb0e9a209441486af0d6a1aec456869d087627dc06083ef03aa0e5a5dec3ef13992eee14589cc96df129c5b749cd939a183a450c5190822129c4508bb98d661c84303496f8a1a25ba26bc40109ae178c2ce838b14ad2ed61568b2a976722c43034b8d941e16743094a758b42166c47a49e98db62e624d8c3fb094e27a2473c8e70c15209e28985a886770cec21a8a750be21d3c411882713621fd25bdc83316db178c2ab8571106a140c1f78b0987162dea413c8270fe92bde2ce8b3715e71cc4527c6ab116b0fbc2af8964904f208c19d84350c3a283c4188a750f06293c15688270c0e182425684a7060e1e8c4db882c904f1c6c3928af70e521b6c4168b370b3a20d40f58b6d154a0c843d181731169154e2b885528677209c19d882c92db2c241d048dd87de129c30387210e461c9435986ab0db616bc58084f90b42166c073816f165d03a61ba8565161a03a45794827905e208c30e88310be21d3c23485ff0aae0fbc4138571106a0e442ce85e11186259426588dc904f20bc411861d106217c423485ff07de155c2028a750f06293c3a787c10062209c2b68835072216742f088c314ce132c243861308561ccc1b7869f0741209e3e0882f080a1d3c3a6857715261264256842b085a1e8c05283871696209c1d883b30a2a18142ee433b9046187441884a70c0e29d43c188230c3a20c419d8307176620cc4b6828107de) (ReplayFast.packedGroup 6 0x1c9c319800f0f8206ac00080db067620343a7874d104a20a4253849d095620b427681d1145a03ca06ec00f0f82000406d833b101a20ac3a7874d104a20a40a48295053a019c0a185e50c3a20c436080dd105a07444178a0f017a13bc380870d0e061aec3948633116210e459b80f30c0e10042cd817709562b62277c33b101a00043a780db001e1f0430e80dd105a074441780bd10621b040a4882b053a0a54033814303561d34412882905421cd439688b10c0e127425588ed09db05dc2778a750b690a863a7833b0002036c00787c10c3a0744417883104062cdc41a859703aa17b41c783ef0a962e4c2dc40dd8c3a20c4360800f0f8205243a7882b067620342f2829d052a019c0a181ab00021d344128829094e181c38d87270e421c8c39287290c661acc35586db1602037415080f5150e13b4309865914e913b630884ed0b69037600787c10292000430e88310e9e20ac25386070e4a1b6c58087210d661c6c39486c1067620342f2829d052a019c0a1874d104a20a42d586170c2a133c2d0859b146a23e406e8b2e8b570004393863301e20a8646b87f482931d3c19d800101b6003c3e0861d0b5620b40e8882f0292203405e85eb10620a843a68825105213445bf832b066e0d6c0b580f30c92193435d87290dae10e459b84f7080219462cd8a348b57187441882a10356129c2d5835b02d61fd400088d701ea194430345ab867620c400787c100020cac2d58a151332087c3fa88d7038e2c341ba88329333000406d803691f7156450945ab867620342f2800f0f82155c0ea8a7e85431b0426641ab8fea003c3e08a6b10460c1c150800111ae187441884a708c206ac20e899906de20cc2b981c711f626b20d5c001054229ac411861d1062118446b83070d721ad431988a701ea05cc3d181ab15aa16ac4194a6b8fea0a8453588d7104529ae41180010542118c30e8831094e0f1407a8b9d0c950f1600081730f4606ac1e2883291af003c3e08001011e025c3d1832113be0b241598b60854320b41508b669187235c4de42a189ca003c3e0800101b60cec3a7882303a20a841838001105e116c19d880d017a13941408a0f16fe0cac1ad816b01e6192432687290dae2cdc450c5ad09ed0a863a7833b0002036c00787c109ca074414084e5000220bc22d88c30bf61d3c1c7833b101a02f42f582a1001e1f0406d874d104a20a45078b7f04ce29ac41a857114ee228421c85c505b6073410e85510aa6144c2d4805d006d29ae22d838b087a1b1435e88c90c6622c439780f30c162cdc0bb849d0956168c47a48ed8c6603ca461c001105e116c19d880d017a17ac27286770bda283c41a838b087a228635e867d9162182233bc00f0f820e6c5bd85fe83a317bc23481d085432d9441882a108a205244178469105a0cec4068001017605bc079864d0dae134e25389a8854300045b28831029220bc2f7800f0f820e6c41982a1105a11842ff855715f10a862f7800f0f82000406d833b0e9e07462ff857107222dda0a4c0010cee0cec40681490b8a17ac00080bb16ce05bc2698a6b01e5052619d880d0bd6000405d81d10c920a844e4867f0d5a19f407880f3011e05bc0b6814910621e8c58f8439105a0fe4476467d800219de22d8b6685430cec19c880c83a30cec406800111560ce44e4400f9046133459580011142117401885570676203405e85eb05420bb43a6882510520fbc5a78b6b02de003c33e872305b6074431e84d1168a181c2cd849d09561a3a007c00110521d3419d880d054222845958557001e20d42b6883316d605bc17680bd006211741f78b4f118620b441188250d3a229c35583a1155a0dbc1bc8aa10c7a188c2018b8d0c921c6c0788607011e12643fa87190ced2e3605e85eb0d76134421c4b6b85da02f4018845d07de03cc324864f0c9a22ac35586d7139216bc3088b98969f05dc14780f30b721aac3274b2b8676203400088a1017a17ac21a82a1001e20d42f6882305da1d3c30e8a0f10622cac16d81cd14230fbc2b5838f14222d12595c33b101a000417688230c3a22845bf8339066e20c421a8a0f017a17ac3a68825105200c453b41cf83a2073c3134a7788b619fc33d89870d5a1b6c39780f308722cdc0bb84010b3629d451a84ab09e103560b280d4919f0dbc1d08a770a452286417882300021d3430e88310d8200c44508469105a129c54948c3801e20d4000856d15f620ca450c001001e20d441780311046187441886c10e9a2e8c4198afb105a2a4c2028499095a10b43d180af0fe91b0623280008543208c000861d1062119419d8823001e20d4150882f0c3a20c42e185ed0002036c3a686c1105a10142348b77174617fc1c488330aae00c454983ef093222841b7842a8d83208c1508baf00010a86411861d0676203400080bd086a208c3fa85c50b7e0a84176874d104a20a4418845b141e10e45bf86c50c6619dc014802b054a2aba33bc0f101e6023c0b98b2b0f45194e0d3853284070cec40685e90c3a2e32007c33b101a000417681d30ac61a9c4178823001e11a4236882d10622bec42c88330f461fd40d5c32115aa0704555400f8676203400082ed03a6158c353882f006214e43a78391104619dc33086af040a080c147828b050e069c3ee81ab001e0a8432987f4835717bc41180b50896176c1fc8ba90356)))) (q (q (ReplayFast.packedGroup 6 0x1b944d042d392320c1c304871b0e52294c5d7861484af01b4423880f0bca1fdc15782570dfa24640dc830706360b2c30480b30e3611cc39482df0ae2212416988ba85bf159427685ff108617b45cd884884af2d543ef82af0aca276c30487210dca08fc0d38a6b1342212442085710bda11cc2ff423f85962d8405387a51082118c5c9406d8fee1d4c2b981c710221e945d48257055e2d54165806d014e020c0438841163a118c505839107f6210c2f78a7880db1fdc15782cb0f4a2ea440785e5107a1d4441c86fd0166144423984ed0a6e14cc5d1884307960dbc424845d0b2616742af84d7071615ec11f81cd0a8a1bbc37a86f10ca222c434f872f09b6183c03684b315b1095e3fb88110f4a203c3a9800106620b7c23985ff1536173c05382c70dfa095c19342df90822c7442489031179095e15183310bca1fdc00382b10a220b2c29985310166109c12b84ed174606944218849039a02f452988cd05bd20465b086fd0562144416585330a6202bc40849e182e611942548b9313c12ebe42485970ae217b428a81e10a992c762868b1c975719f43964ba9860e0c3416382af000113b62f784ec974b1034068844e8e9f17c43a785fe8c5f18bc21e49c58ab6140c4e2437986e60de44514ba185d2058c1724b9f860e18225c9c6e50d660dd404b84d2971b0fec5054b238c1a1c8435986e516452dfe2048b7b0bb60b2a5bdc1b906d52dde217842d06de1264373851a96eb10bc21683c9070d2dc600180050df92dae010802305d12d9e1f7846516792d9618687a496c30acc05182ca967b05cc2568b9f09f1276e18389da9657069c1654b1f97661b524c5c2b713152b762eb843094af1024041843093cf2b7421d46ed8dda16c206fc45b01bd20c60f282e8853b0c2c3ec4089811220c20aec2b5067a0c5c17382e503c6077c52b8297053a019c246815d13ce090247dc5e10b3a156447d85b106561c0417288ad039a228257cc4a70b622386470860681bf178c06f4ad58ab22d02563c321155728dc00689198562246206fc4d101bd2a861988956950f0c1c5354a77967a1f9a516c31b0591282e04b896b8962274a279c6cf01461ed2071c7a1146e0b1c0dc86fe81bf0fec06f80e701c628b44ec40df88b6129c27986d30daa1aec452896b01be282a535cb3912e9295e18b814906b528b65b8896a942b0d6c13f8148941f0cc452949ef885a10ac053836693b70acc18782c901461e924d3c5e5155e18f44ccc4d50c2d25d628185590a390b4e1698a528b5b13444ba8b370b5a2ec24bacbb30e5925c62f08a3292bf178c05e8331172a235a49bc60711db1784476492d864a0b3a476c59d0e3622b445048d785460cc416f48bb90921fdc2ce82c711420c1c4f748a18a0615642a04837906e2284442845b110522862308457111920de3c7879308a61e421b1c36306be106a419ca350b5a15f2418c15d01ad20be01c8108905315241c848278962282a412c21700f2086a406c025071d022e15c82e504fa0ba4045882712e216a23d6c2b9134d1d3e0f285710aa6153422085d905d11d3628681bb06d21542360c2b706d11ac63d6895e8cef1ac4278465d8bc6159453f859b0b421824345871b07d20fcc3948a190c2d19662f685710bfd0b8e49682e28ca31bc439785e30c2519361c585e308b213445ba85c114ad16ae018846501e909e613a8279034914f60e089168a0f0c2417944ef864a22ea269c419099b170428d449f893e133c27943c5839a085219dc3ef09e10c16282850685d70a7414a8a0500ce032417542a1819a17dc23588e28407276c30441fd8946182a0c1c5f512e905ee32e86288293060c0bd806681bb0c1c3fa81c715a9003e41b800180021fd400787c1060e03743ee81c315a9037618387f50a7a2b52000c33b101a00043fa88230e9a2094414814906720cdc06e82810c3a20c4304871b0e421c8c39287290d661aac36d82a1105a129c46b8b0107de2cbc0eac59b0b69037619d880d01ba052416985e5001e1f0433e86ef03fa155c2b8857303aa20d4518883283fb19f4396882303fa17fc2f685ef040620d20fec00110460524195867d0daa187441886c10fea07f41ad83210f4605cc25689a883fb208c33e86d50c3a20c4360872d0e0605ac0fe84d3105907f619d8001104605ac30e88310d821fd400787c101b61d3c0e883050542283c4508ba48293182419d880d0bca208c00787c10e361c9439486db0c2e18540fe84cd08a21fd4411874d104a20a427284d5099e283c234882d094e0f1427c85a10ca1037600787c101ba155c2b885f90bfa20d4411800f0f82000406d833b0e9e1874418867707de20bc5d681d1094e20b206ec0dd004e003c3e08149104613bc29e87dd126e1fd229ec307001e1f0418787a30fea06e455544ef860e2b543fa44ed88d217fa0a4c823001e1f0430487250db61c6c00080db06761d3c30e88310d8205240e884ed105905264188001067620344178a0f017a0522276c3ef0d8223e41e287f48803073410d41ab880a11a421640dd81ba208a0a4c5e511561aec3948439087a2cdc2e283890b2e0b6c0e6853d0a9e20d206ec4cd01ba0c1c30487270c66000419d880d0d822b1c36080dd060e18240008149035605cc3d183210fe906ae39286db1351052636084e501ba0c1c30487230d56) (q (ReplayFast.packedGroup 6 0x2a561588ab6952700ac0794a7986ea2c8a395c6010e5529b626084b914d929d605181bd0dfd28362068a0c94cf12c41fd845513a509d65d082e5034a09d41a54a5795460eec1dc860493f30aec28a81b713f11fee2b487fa949b10145cb8b749473073454a452f8bae14ba51ac033020528662f28a34942f00ac50c41c58bda071248ec1b1123926160028984868f00141a3459587c20f942a74453894e182c38d84530d760fec2f184d10e421acc20a87250db6285a2c8c5910766165251aca9d15b1249e55a892690670f5c419436386c62cba50cc3f5169d06a617681a8923b15ac48e44198bce10621bcc35f06f1022e2fa808a94230f7453a49e987ae28d20e7c01b039d272e2f58b8091bf178446f49bd87b628624d8c3db14991d3e2f3874e847f118c11f49a388a626c24c2c007139524be2af892e8f571eac56d448d862e12323afc2bb0ebd24965b589248e9b15bc3a6496f8ab226f206ec30b01b91c5e22a8b6c832f0aa40cb42bd857a1c5a46bc5e511ad01b606d806c92db17dc4d145538bda154a322c01d0c890236206808c8f5b17dc3d6495f8bee2e9249dcac1163523ce0578ade91cb02a455448dd910224ea414c0231051236e1578ad2872300941c848cf834207c220cc45507160fec281855b06ea147c37086e90d761a7c318843b073a106405a8027011e041a466c5cb1075231e51c80f2847308e418146a785da1a9a1cbc3ef0abe0e5a353c1d30d4d230e25a84bb00151a9e2b186a69177157c353481191161014449474f8d7622b45c1843a8deb0ae4383454783ca17d42a340e781ce1a52378c37508311ade19e82b505c9186646d86188d2b139430f46278bee02222d6c217036e1c1a2bec0a50df5151e2b7897e89032d64240848714cd12062f884ed08d210145ac8a67085612442928b4b118d0e3e2b283ef08ca181c5d887210e461c9426a869b0d561b6c2d784f90b3616840bb8b8686ef2ecc34c43278956127453a8b4485a7139431042678a02170435b853283f72dac47941c58a1a152c52c83b30afe18ea0b3c36f161903a65028a1d00cd039e07480e70be2036c3de81fb02ce155c2af856509da202440381e50e9e022c3a68b1c82cf059c40380db01ce03a43de81fb0e9213940e2832683f71d242f88803071e2bdc404857103ca153c2a8808b0bb223ca0b3c0e90f7a1d2407385f10ae6059c401838f15ee25bc404416781d21ef42b984ed10021d1c3fc87fd08ca2372074c46501ce17c4018856b0ffa1fe43a3816701d2099c14587d90de21d241f7843515ee0e3c40481fb0a1a1ccc52c869f0b162e3c1d0426781d2039c2f881670e8e1fe43fe856b00620fbc23285b90e021c14394869b130a0e2437881fb95ee2cdc4048597099103a607385f102ce17fc3a487470ff21ff42b5803107de119440380e910021204276849909561274401838f0bc62bdc2688809168a28442cb81eb0a9614042ec81fb04ce2944195836f05ce295c37d41fb8ad6119414781fb14ea14740b789e90dd1059e1bb87490e8e00c423280e70be217f40b38ba3100e03a44008481093212b43cf8547100610140d582d3014a14541b6454788ca00c42fe80e70be20ddc0b38ba3100e03a440087490ad60fbc21a85e309a20e3c5a285970a8e175c204855503d60daa2a3c46500621d1c2fe80e70be20ddc0b38ba3100e1204256879f093203a4400874901b60b4c21685d90a8e0294479448187de2a4c2688bb082cf1ffc3a481f507de13942bb8809072217842ce8af71006059c06884810bae14942228a670996121c480842b094e2002240c747090210145a1880089af25b420a44818e9213942ee8a67056e0ee21bbc74901ce17c427285d10ba617f4169880907222bdc40184450922299a169c56b00620fbc23280e70be22e8c40380e910020b4c52885b906de1c0c21582df91621a52169c7470ad60fbc0fd82d3086a2a4c24c88cf08550b4e3a48803071e178c26885ad168a12642568597085a1e7c2aa80a515d1099e1f78a510b720dd438088010e5211a44ab8802844f022417341d585ca07462ed8444838b17c4276840508d215cc2b8839116b22e9c53340e790160b7c06d84e505a6135c3f987490dea039c40081d110060e3c3a481c5100e159426885e50e8e1fe43fe83ef08ca2d142cb859b0b42152c2a985010bae068c0ea851b06de2ec41b68499095a10c4052879e83ab02f426885e50dc21ba435d87290db610e44ab84f109ee120419c84ab02ee23d20e2c50d0aa229642a581cd03c20eec2c2895f0812177415e800081cf17943a387f90ffa0fbc23280e9094e201c28686070e361c8439187250e521acc35586db09e213e458084cf09aa039c20e841706de0ddc1b885c107fe14cc56c8a75038a07542be86150fb2099c11386268deb1d1c3fc87fd09ae1194404855f15ee1bc640184ed11ba2002328c4a70a6f0fbc2af8bac89af0b7c2b8880915ee200c2b980db09ca1d2440381d1064f03a440042df8fe60bb43de40e988ca03a2169c5ed0bde202412bcaf7100508fe0b984a911ca025c4ce406d8fee203c2f2862100da211c2b2825700020cc416986fd05660b7c19385ff0ae22124529872d0e5e1b8c11f81a712e90c9e2b285ed0bde212442188c314a50b7e228847310820dd457387a516c228dc5cf81a70e42) (ReplayFast.packedGroup 6 0xefc48880a701461e3443689e10d611cde0f4887d052621e436183070c3a21d41da83b7075a0c3c1858ad90d62003c436872b855e26da0f4c6c30bca15842ce81d30e561f9414585b10e0222b40f488a110f11cae0e986c3060e187443a83b5076e0eb439582c705922b441df8879014e028c49b886d09521ac2395c307076a0edc1d682af05620acc41583bf061a2bac16786b105da2392361c72b05620acc361472b8c3a21d4395887d052621e42b583ef165a2c8443687e5063e0b1c46c83be8e571c7c3f2831f15a20b1c43c81a714d51c7e2ce85610c3f0a2c5a045bf8bda17bc43e8871107e187457b8874882b0dd45dc84148b4f07bc2aa42938ada0a4a2c4c0b5087914ee2fb89968a5307244f644c9973e236448c86c2887f070c167440f85461f8a1e8c0af17690efe0de86c286930ed41db83ad060e0c3c3ff86b10a7a0d220f4c3b5076e0eb4183830f03d21ac41a4ca370d850cfe2f88293076a01944a482ad07ee0b940f880070a22066429985dd0596109c21f840e85f3140c1c5894113490b76253893913490a4e1f083e50bda132212dc2e901061b0a10cc3130a7907a6183853d0ffd02de15380b705b506fe2f989e483431a1433c407d89da203201dc03b03421fdc18e82bb147500ee18e807d007606f452d414f829e03ba050c5b10b3a227a01dc07d00760ecc2d380a10fed046648d897481430cf408c407d80760ecc18e8005014208d412d81bf00fa0a4c12e81a7037a169c08c832b03d20cfc40e41e9900e20242ce89750bd228bc3704119846a0c7412d8005052609740cc8a1480fb00ec18e8005046a096c10c82dd05f201f41df81b703d2098c08c8348877f08643e142f993f61f0a16ec219063a08d412d82fb02320b7210cc31d057628ec002823504b6086418e8005014208d412d81bf03ea0f244238849101e25d428181d30bd214ec37042dd83d21f0a01dc31d04b608d400280a100161cac08c81e90ebe0cac0df803b0fa61f0c14981a104ba1f540d382f880770aec01d81bd063a0b1a01dc31d04b608d400280a100161cac08c81e905ba086401d42dd863a0014050823504b606fc1e485670342211a10cc31d034e086412e403b8fee0014050831d04b608d43af832b007606fc0d082dc867f207c17cc975133e1b8216ec80705ba25d4291837511110b76370872909190b562b381b306fe148a13bc2dd0b7e0b52136c1eb05c9068611a825b063a0014149825d037a202c30e81a1000a00ec11a831d04b60a4c12e81bd014209dc0a0808f027e0aec28a861f0bda0d6c17c85dd07f2200440284a70c0e1c84359845f13b109a61368269040109fe1f785ae84ef0f4426141a1863a00140508235052609dc12d825d037a06fc01d81a1030a06040a4833f04fe1d7c2cb83bf100a1ef412e81a70a521cdc3ca878f0f0e159c2538af90c0e1c6c39087290dca2a2409c8a750b76184a294c80715f620021e3c5e310050d362f886b686930f3c09f4347915a1ca44dd8a8b0712287a148c6010b5109e62f8898284b70014050831d0092096c3af427783c227e2138c59d168107a600289fb05320a4209cc25d034e147201dc03b057613bc405403b857600ec2778138837f06fc03f8262827318743fb403b916e0aec11a800501420c7401d80ab08ee04e42eb85d305fa0c0c12d815f03d209c4130825d00fe066423b82770aee17fa138c15f00fa09c40338079021507a612d8235063a00144fd834703d100ee18e8005014200ec3af8a23057613bc11a82fb0ba604643fb89c30eaa04d41ad421985261fda0c8ca4b07de214201dc005007608d414982bb09de1fda0acc56b0aca1f4a03fc58b0e3d00ee12d88b7057608d400280a1063a08643c4803b04c209742948199033e15dc1a4800b09820f2c0ac83c700ba016c03f814904ee22dc15d85d3027210c41a6846914de0ba20acc34104ee0be409f8159032109de2ee827704f10d26300857f0bba09e62aa84051019096e11a800501420c7415d8049008e002c1a085170e5618040af8349069a09e413e825b0b111e2611a800501420c7415d81b713f61e24024800b0a2e1cac13c8ad2843308d400280a1063a26d40db89fb0f12012401b800b04321cac569c15f00cd26d601d8235000a188418e83570682011c03f8261078e0f7a45bc5cd0bf604e2277c1bd09dd1c7e2c6800a891b294c40441e984e207a21e4c3c90ace158444d43c98fa615643ea41e985260d3209cc235000a028418e82bb03d204e40df851104f20f241c1800b0b161cac131815f116d0f2628881bf085614d4260858b001504e60f48235000a028418e8b75079210ac26081390e56002a1e4c235063a0aec002838707960f241e689b504c2067c03e8271052604fc17c815f0bba17c41a641e9846a0014050831d14461d7c17d871f0982012408c80af08560f2c13089c30fed06860cc81a103d21e2424643f188e22032017c02f07e11f8e19887e292b30abc16440a1863a047430180a112b129260498a4894eb0a3c14389b081c7038c40b80af152a0b2237fc3ef1641038e0938a3715a62a5416480e30dfe1efc53a853d15be2b6c40e4b1b867e0bea48dc59d12352ba638285b095bf206c30e8820853f0a7c1ad4adb8fb62b661ba891c95a70b1c15886fe956f129c20e4ab5836219ca554c1c10599))) (q (ReplayFast.packedGroup 6 0xbaa426c2b7109921c62e7887087cb17c41f243ad8bc20eb24e2c5e71389251e18c894681c70c840714a35830e28d25a1c5ed1685246e2fa891a887f0c7c21f44ef856213ba5f2c3cd070d2a561568a9497c7170420d4a478bea227a4c1c5f71305162e2c6858b148d2f862b981c716d12f7e0e38a5a8127118c1ba856509a6146c04980990609244e22a891297bb069c5e04b5786ea0e2c1ce86990dc62692467c2b505ca27b417d8601119e2d5a5edc05b01b12f66018820497af17dc4c58880978315945e04bd586ea182439086b30dca134a5e9c1eb03952f4646b87f4979f1c8435986e5179b133420d4baf838e15cc5d74bcb8066042a5e4c47917452f160de870697830dd459c8522977f27941644a1b88de286a1b0c36106ca14fa5dbc08301652ebe466839a95ab167456a4b6388aa0e2c5008b630a8904660d881189387270c3eb4a75838e29d24d9c5f513652eb65d681c303721b1a5d6c7bb037a1b2251cc8ab0e52103c51c861492c307044b04ba9947e1ee252fc7f114be1ee25d3c31903920b1a5d2c919161d232e4658968805302640144a5f807628fa11fc3ef047d1c3e48c82cf0592070c15986c681eb020c52f87ac805300a407a43ff87fe1c3a5c9c37b08392e3e2b881e5042d2e1e30a84d5142124b6054892c968715c428a8b42970712c43d94b818566027c1654a6f9232244400641e9815a07a4537840916dd288e51187b082b7056c2704b6f8596071c5ba4b6d870e2e225b0c919169f24443884b4383c21542323c5ef03560e445ac844b02ca2dba19dc4d108b20cea181c6470c2d057e17e815f06052cbe3228bb6965b284430a415f82be0482516c0a9055e28b2518c1d31461251e0de89468a3f06cc28f4b27859a2c8e0e08706963b070437941d18b9e074256dc1bd0df92b0e2f6856d15852b4e2a8854b03322c9a561c50d165215440cc884e94f7165c0e6854e8a3f0dfc28f4a7583821b22467c233119d28ce15681e9146629ba0f4c01f015a0b2c0dc81c703d22dd2537c0ad020e0b2c01081b916f60d9c2174a3b8e522a2a519c09f018a041a2c4c319037a2dd42048a568a871aec2c4854294472bdc3db4a1595ee1fa24b6c22103491d562fb80cd020e041403b87548937133c24d46c18bb61b044b64a05837200322a1c7290a8527ee0dc86fc93f306e438847ff83721be22a1c6bb115a10dc2e086170ffe150a38ac36b0e2927c64498477110527b615a82fd05ca09ce13988ce93cb027c38349e180b600e20e2c56d0389027604e86f893b317144e949c383721c1a4dac9190e0d246e28a891a909b001c42641db814e2a8a00dc01b03b5265e04789d285d70794175495f83ca0bac10e426d8dea09b4383495b830e05f4033494b83761c1a4a0c58d0b16237249cc4b9070524962b6897e923f027438342998532256c383491b83d61542461c5e10bca207a45bc5e5101d20662f285e3103122ce2b8839084f313b415085490d8209e2450c5e10bc62242440c6f5144a1c1a43ec1e505ca0ae42644879901a15520aec15d00461ada43ac8930bce227a438c5d903ca1b042a8486d972e10ba360c2b90d810e0e1c183bd0012002c1b348518a221772058c083016121360f581fa907f19141ce46f5856e1bd241bc021004a112a415c02100460b8a3f2c36f0fc9205605a87ff839a0cac17141ef833207ba3f2c49908651f8e2348473111a17ac40d47cb81ca0e6206ac0d5088901962c381a48077019401d478d80ca247a03fc06500fd1e2603288c285d70194175415d80ca0572074c06501d105260328148830701940c1478780ca2b0a004c06500111d8e03289c280170194005475f80ca28123adc06512951d5603289248e9b01944f8473780ca22ca1a0c0650681019e03280668d87129c20a45bf86de10ca264c56f0991169e1a6800e8b2b159459a44c98e9a2da21f2c7d50736226a1f1c4910bb90f562dd83d487c3159c28e43d58ace29ca1dbc5710bda23a2149c1810ec50196440883f0b4e01942df83e107c62d64436865100cb019441f884d0eb60f841ea83e310fa0a4c2f6857110f217fc30e8875076e21c45ac847110da1e34253838e876f20fc032861d10ea0edc30384a710da13243ff43b780ca20fc2b883e50bda0f842a5861d10ea13442ca88150bca17642e885530e361ca41db86168c4f11c42f7839a8b7f2bdc43845a78c3a21d21dbc32b066220ac3ff8065076e2d541898b5705f9019603287ca8b2b01943e581e50ae216521dfc471088d01960328880876b12cc30743ad83a628ca1a4c2e50c4e0b8a19fc18106b5076e0bd81da84b702a455240658ffe019441f41f1815a11dc4748a9b11d607040f4c40906d50196032831f077d01961a481e9102a187443a85bf03ea0ed41db83ad0fca0a2c032835306260c8430286b1095a183c39186ab03e221e42b386fe83e30a4c19f887d0aae234a032c2ad00ca296c55285a7052614f40f8825a8b4f069c1f083e510f2072c5358199033e29ea1a4c1e9102a07d41838a5b077e1f941a4830b0396003c0cc834c877f07a440a8aa514b60ab430e887507c20f8c56883bf10f22444053895f0ace21b441b8af083d3187443a85bf03ea0f8403283e505a21b0c18381e910fa0a4c43c856b0e6e1f943aa85d90562169a3aac3ef076a0edc1d682c70592) (q (ReplayFast.packedGroup 6 0x25743d24195894e179426883fb119602f435f871306720cdc0bb86c50d7a18f434088a515da02640ca406d80da2c1c3e1424d86361e9208fc2c9023e0b1a0e8c60117e906264e08606820f1884083884108ee02b40e88847031206ac20284bb070e10ba0e8c9bb020e210423b80ad0ea62d345cd8ba30fbe1f0c38f8848831318840c4880f1376041c4208477015a1d4c304871b0e42280445686e511d2155c0e888490a060eb45bb8b7f0f85074628c8477015a0edc0e8836f0a46069c16585db16e907460568433085e13f42048b93020a2f6c01c41899376041c4208477015a1d4c3a8883d10720ab42f88755161628cc0f88843034e1f0c4238a6b109216245e98a6105ca0cac32e4107831226ec27884791792041c2ff839b1092155c3e1859d03a212c43d2824d14c22d02126c1c9125907460c484f11792041c1c888490b3a11e41cd87c30bfe155c2f089bb0c161c6c39088ad0e521acc30984cb132e07444218455071609342a241d18ea6286c506844503a2203c1fc8c050596074c04785450726106a4cbc4f103122f24424859d1376041c23c85ff0aae2cd2278c9bb03122114253845f144217bc2388627174617fc3e183910aae0fbc53389a9039224b441187a5117a1c9436d84f1099611140e883f9132e0b2a533ca611399288642289bb08a6210a4fdc28f050e23d20c4c847031226ec5e081a705962e044cec2b10df90626423808f01521e940c48845133a1acc39089fa831302a43d2808f108e0dd423c89bb144212c42ff8557179e182a083c4110be2203c2f788430bda212423c859d175e2fcc3e181d306ca02d4083808f0152027c3d286fd0a7a0c1c5334107820a041c0c48038944317bc42185ed109226ec43e8846940317b442485cd0b9e11e44fd87210dca02b4165842f034e0dbc50088470a061482500c0ad109211e44fd87230d561d4c5a68b9b0fbe1f0c5f9828b11a527ee30489bb860e26ec48889a910460c343d28adb125926ee3ef830f180628b43d249a9855e0c64163891115b525b6187860e92bb12c45ce81730daa12c423089a88f1323cc3d7465f8c0217722ccc4d108790cd615186870d020b5c17881cd12d9053619a82f3029a185a284c5990a110c7618e814904662c6a199c8a50dc6105c2e083e084d70ab44ae424d90920e2c2f381d3101e17c40e682ad05d202d450086bd116222941fd8417011e2a94183860c833f0ccc178826b0c29047e3fb8057811e069c05682c50586029c05789bb0dfa1e940c981c1037a066c0cf8499023e1f7c41183090f86298442385670f0a1d4441e8839007e18340b681710e361c9c39088ab0cea19ac372824d04a225d4111804100ae2884018865f159d047e37e8753023e27ec3c48620833f26ec3e180a70dfa06f40d381c10332067c3ef8a61108e02bc3d2830f0c121f0c2b387210e461b9435589750a4616c4424836f0b2e212c2f68555101a302e2348b88850705cc256803f8612183439386550cea00fc31c8223050609324fdc60102bd26ee05389fa829f0a2c0a741d5915a1ca44b889bb14a62a2c0e683890656132c0ea4c09915a22ac2ce856103a622e242bc2ad10ad301e42387df03621f0a602c1c106d5300e3ef8b958616208a5c9c0ad08ea042a0cec199033a0b92572c3e907e62cb249cc42f127210b2526c46909da0e6c4598a4c8e1f091c3874a2585722892565c1c316152aae44284691119258e0e68be0918f1a5c1ce482788c60dd42b28ae50a36170430489670125171e04b8826894b0e4422743fd894a2e4a152c8c7073907fe1fe8416829f159c0d881fe828f051c0a7419596120a940ca85c68ecb21bc3b2494192821fc242bc0d112c51d9642b876511e906562dd819505b5190e55587d08553128432142258552089417841dd83ba069211cc6010471272e2508aca91a3000c384445b88b6234232bc2290b46195a465c4d1119503d600380f492d3043c26a89690a0d232e5ca89c91196272a600c5f1130a2fea5ffc0a70e0d274e25083fd13a52ff646c89b48f071e0c3fd4089856a02241734bfb8ae625240e38b0b084e029c1b6853297f3029c00644818be2101441b848097ef223440d86a7112d2fd630183828a13142429f4bf38abe15ac3ea4bf18bde238a51cc5e51471233e2658b58811302244674bef839a25c2052c0a508592d7e2048b7489ef0f5c1ec84f686071ca4455830311a913de27b8b5f073d029621580a506cd2fb6157831b136d1c3e192870e96db11a42f78a4c890f0ec42438b6c97d7119422e888c94f70b3c16382b111e528be05e88ab145e29ec13b4525885614942ee4be98ba61804301838308552f9e38085b0979b2f9409d4ba7811e16fa5cdc39b038e23c22c4c2c90b120b2a54bcaf70f21291e0538708906317c452345f58bea20c2517c5e5145d12be3ea891915c5024e2318415095e024a16cc729152d052e39488ab029a052c4b482d88c870ff43214b6386f62f322c4c1c90b11167e22a859e82330a2c08c495f8bea257a17cc5e705f128c62f48a30909b17d44264b57855e2e9a2c4c2bf0b1109d615b827490fb157c5cd459f8ab62d5a2aec5e10b3d04662ae8118905717d443e478790561e1a520c33714810d962f38b62860b0d9418248818bee2202136c5f504d90be62ad82f89463157451842eb8bea) (ReplayFast.packedGroup 6 0x1fbc44b80a1861e2d9a014c1010f2e006444480430ee6018c0a487b7012e1cdc44b802904b6070c21f892d16aa0b1c41a85cf0bb60282031c113059e040401481f50086018c09384ae82270404014804303721bcc51b806380c60174089818e820300a4021877312b60a5408081b912221bca080c2cf013e040449986f2805300a43f7812b0f2e090648889c48257227c01487ef025605520cdc4611625055650087b682571f5412d881f05da036c00c888900861dcc093812b0e6e264c44b412b808601740318577031d00a60148897022715dc44f40298faa044c3cb81b10a320f2400c888904b6207c176804302d621ec3b884a708c2181c39387210e4a18cc35986e515de1b6c0148a4907c20dec24d83048227010c00c88890faa06043db818b112e0a2c12d8113103d0066021825b103e1dcc46c81550faa006416782c9163a28342ed82b10fde0d9c217828b03360bb4095419b82d6207c1208669130e066c095424191361f543fd8031025704ac3cb419b8faa00c4176845101e602f44488469113d04ae23b889e803305543ea88d90032023c05780ad0de61edc3cb82b10a7a28f4163889b0fde066c17e8835032621ec43187710255010e00c887b10c61dc402181550faa08bc0c982b10a7a28f416482c7136e226c3f7808f015a066c3db879705fa04ac41a422f91b21bca0aac8d9007d010e1ad88890086226c29e816902aa1f5408b89ac82d3226c3db8a1b146e2c720aac1f5050212c444f8577112e05541878bf31779055629e87ef15a2045e15986f2808722241ad8043113e12c4140825b103e15dc44b81130faa0a5c3f7830f08be159453c41138962181c39186ab0e421b9438d87290e4a21ec43187710ace0b545568af9150a16e42d083f507d6269c4d886230d1e044c15440438a3222241ad828104b6207c43d88630ee21edc44f8577143628dc44b81a7141a129c3f786070e361c9c39087230e4a1ca433a86e50d5600fc3ea83c915c20b54556852315f216e41bd85a107ea269c4d886370cda188c34782a90086045c117824e807f246437940358a7a1bca00cc25b103e1dcc2ea82c70592006441a803506b60a040aa803f0faa24640e1878d0de61fbc0428083061205a42658952807f055441a85d5058e0b24047887b10c61dc401f88d9015a2c7450686f30f2e226c3f7819302570a0c0ad403f82aa20d42ea82c9058e17242e9888904b6207c151808f034e21ec4318771117a12c4186871b0d0609044888b1d141a1bcc44d87ef03262ad401f812b06620bca120c889024e023c3cb80b3010602840adcb13113d028618681730141055641a85d50592023c16381a704b6207c43d88630ee21edc57189b70152064c0de81c1037222243cb87ef11361f54176830b0dfe1c6c39387210d0618cc3598135065a056c44b817702de118458684a70c5229241bf8624806b1754164825b125a05ac00c8835058e023c0d3881f10f6218c3b88155163a2834379889b0fde064c0dc87d5006a0c2c304871b0e4e1a0c319815b05da227c3cb8b85126202b43db8241112d056e185808f04b6207c43d88630ee20cb409a889702b61e5c05480ad0f6e090644484a9007d056e12d881f10f6218c3b882830f6e26dc444846100520a220aac5d50592096c496808f000e027c46c8ae30f2e2224186816b0b92174c09a88970143118425489a311ce224426584a48033175416482c70c020284003809f11b228dc042808315c60bec090835b0f2e222430086030b92174c3b981550466006439b815b09490556120805d00c6063c09ac61d113d0486129826f0481028630185d5058e0b2404781a7163a2834379889b0372066c17d84fd0f2e04844db813511120d6c14083c906ea148c58686e5112e1c1430e80a082430484031805b02aa0a7a27ec5d5058e0b24379819b05f606e4506860301520484031805b02fa0a7a00cc8910ee605ac39b8897003212a435984fc8dff06f43f783e58616182212dc25b113d0a0e0d8828284b721242bb88970dfe222415683e5059228843db84af15c6096c0fa853d0f2e226c1e4846115e1288637f8889055a0f9416385f114d224445068a210fde1af418780cd146529a609386ff11120ab41f282c90be21e5c0598083129a2c1441a46ff855a0f9416382c9011e069c2f8887b10c61dc44db88d9015a1edc50686f30f2e1fbc0c9891903321f544248b130d6e0a0c41a43e587ca225c2bbc61d10910f961838577111221241898321063e20d43db87ef09521bfc1f28b050f2e11c4519c45311210f960fa894907ca155c22f8a788dff1f545f986fe8aef29a43db83070aee28cc5b3879694d30c844244a3388ee28ca2bbc3070be21dcc42483210f6e2d9c3cb88e903e215da533c6e5138128860dc86f294370b3c16382b115c528360de86f2940328dc4e2ca3d0de5230617988c10c11009e01383a080ff01fc55949c18aca146a4c8c50d132126ee143828f0601103620680c7089526a6256896c90d30bcc178810f022221a24cbcbab12ad22be4e288af12e9250e15980a716dd24b607b808316a12176186879e8eab0ef4005800906ce0dac21543c384a20f0c291471386620c0a362c4b10c0e1c9404b863108391afe016817701e51af61568a688133026442e45898ac62f6227ec6d708b513c615889428637))))) (q (q (q (ReplayFast.packedGroup 6 0xbee52e801885bb2b5c00c41ed83da006216cc549003107860f0801883d707ac00c42d58a2a00620f2c1e500310aa62b68018853f17cc00c42958bda0062144c56f00310a0e2b8801884c3155400c425b8a9e006212ac54d003109162a88018837f152c00c414f8a26006209cc50d0031048629c857481bb14e41c840c3800a000c37e825b16e20014001800d07de0484120877700b2018402f814f120e030c1e783cb18161d9c05e846507a60ecc012802304c21dbc2c8856515ee1dcc2f680dd0e820bb401881bf0c96193c37188b10d5616e42d782810b2e18242aa83070a0204e4122825512f61d22130c21b15ee006210dc777004a008c2f68924829f030c0028003001a04840a7876f0ea6008c00f8afb0b221d044878748829f0014001800d07de104409080db01861ddc12082d1004a008c2c687450e922f843a08ac305da094c145885500321c340e9866b0b1104860028003001a0ec43bb824105a2009439c812104361c445b8826108e21d9c141876f1586053a141c3fb04df117c36142618e720014001800d04362dc41d8805f004a008427084470ece134400280030e22117c1f782828437030c1e583cf0eee11dc21980ad0e91053e130801882431ddc1d983b100c20094011812116e1030e00280030dfa09440618767029e1d040028003001a0ecc06ec77700c2009401185a915ee0372090c5a904c203762a9877281871ddc2f7814f0e8200140018251001a0ecc1d8806100be0094011801f004216a4270874d0aa6113c5ac80190bb6174c388855f0b3a0fbc2fe821d04360a041aa829702420b742db874501861dbc38180dd0cf9096e30e877684a31ddc30e8752829f0014001814f0df906fe1d98005000603cc078816b02e6023c36e82510646263a0a7c3b307621ddc0308025004600142d4825b04de053c3b985ed0aaa15b42eb876f0512234414a88370ece117430e81be852b17f43bb41bf848200143b9828911a20bb412d85e500be1d5c3ae80150006003427083ef037e1d9c05e84d111960ce41c78a17064d0a263bb805f003e001401080031262003427083ef037e1d9c2688459050611dc388837507f6129c33b4283800a000c3bb8021003e24c4006810903021b742568bb0829f053c1308738829f1ddc120806100be016401280050042000c176814f0ede1a9c01887670bde0a0c228846908da1c4400684e107de113c57588590bae0fe44fe86dd062e129c26b836f0a6a069c12786650e921c1442a8b1685071ddc12086a70ece17bc02f802500420a0a137c061076616a412d83b10eee090402f802500460014010854f0032098446882ed0d4e053c3b3876f0bde09bc141c61d0e9909be3bb82410d4e1d9c2f7803105da017c01280050042000c228846d001a13841f7844f0bae14bc298836f034e0e84521824e84c31ddc02f8025003e00140108003126200342708af7077e1d9a0a7c24103a625c437786e30dee19ac340806100be01640028003029e103c36389fd062a25d40d3874911b60b1a12dc0250046155c2b0854f0ee5094e2ab8777004a008c2b185690ee61dbc2f6897e825f04bc07941bf804a008c01081be84a312e426083bc849f00c451442418e9609043a4874b152a2daa120c5f10eed08ce28489bc845f2e9c1d041f3862a0d6a0cdc5570bfd063e202864682eb0fd414785b882e31c94303416982ee05bc508415b8e3618220aac079007104de253860a81fb256c07e8922826b1c74494401980322022095c317067a0cfa08bc149063a08cc09b826082271014235842c80330064424406385662412020c33705b100fe0b88a92805302ec0b680ee803300a400c831f0fde0c843db8313106a096c40f8331026a225c4d4895112ad00a64488019063e1fbc189883504b6207c15183210f6e0c1c431877111860cc40ad89a90e361a0c394896905e2067c28386170452045426589e9113e26a439286db0e421acc256887b0ee200a4444845f09f205d40948362805313b45ac855711662c843ea401386620a8c304895311821c6c3938725021e044408a86830e5219d426e82f1044a067c36586cd0da208a4315868f06020104259828d07da18fc0098250803300a400c8169113600fc444809704b6207c09a889702e6018c0d381c9038e1fbc3ea828b05da26543338a4a80c7006444d853d022e0b1a01fc53d045d00d616385d91075006601a87ef113e146401480190656096c40f88630ee2230c30e889701421edc50d8a37034e00fc3ea83c9051629fc2d0859b00c6044c41a830b12a619cc59083c11361044e00c80350fde227c30e88970a32096c195802901421edc51b803f07921f541458063118629fc2cd85a11436069c4318771055e1cac1648889011e066c58684a706660dec39689b10c2d018e3b9806907ea0d044e7830b106900d644f802900320cac12d88630ee2055401a8889012e066c25888c30c3a225c5d98b0d02e61b54396837b11fe2c0424f8b86806b23644e240298f2e00a448882410fde00fc3ea889f0c3a225c01a8ad9111100d605682c905621bca014c03511350066014889b00321e5c01ac9110069006644f8b130052226c29e81690032222412d8063160a07cc41a8101855e26b2031c0db04b6207c5f087d500870bb442c402982021e5c021877300c6052439b87b70052) (q (ReplayFast.packedGroup 6 0x5ee2ce88450bc21da443987d104320c1c189831f15aa182453580010fd60a34142871b035a22b4394897114a62b3454581d902a205ea10cc9190aa5006e00d87eb0ade15dc1c9401b8ade08641b187d1052a17fc145818f112a06c4018855710e60e4c0c9843b0cfa198c381872d108a1fec10088550b62182410182ed039a0fcc134871b0b8616ec40d834d00361a0c0a6800088770c1c18789b70f650e4e10c83630b0508660c78895082211a4555880d09fa0e4c21d84a50aa62fe4422830706a60c4c1658565098200040d3881b040602f42808218887710ec27e8845063e28f42c1443b8fa21fac14587eb052a0e4c0c788950fa206c42b484fd08d220342c1800705aa15d40df86650b2e2ba21c9c4fd08d220342088aab08a20a540c7889501b6155c14187d10062160c16a83f510361f8c05e82ed0aee1fac14587fb0cc2198c33288ab0d761b8c3828a730b86170416d843b039a09842cb81b10a460e4c2d945778aee28f22c1c18f17f20b2c16481cb0aef0c7c42245758062036c3fd820105da07340fd881a89fb11a440684111556176415682af0562206c00080bd0bfa086640d8295048a07342a983070c1225cc46b418f831e11a44068219052a0aa409c81bf09fa14542b785dc8a2b102429b88ee89fb0a542c28020843310440c78aab071611a406d8219038e14545f0881b039a21144bd855f00020cc42ae4219831e11a43e884fd0ac6211415687d107a22b443d987eb061e15c20c7c18f108a0c0410c85770ae61f4427e82ad07a22b443d987eb061e15d22bbc301129217fc27e85cb16b61f4210cc18f108a0c042b78ad10fd608645fc8b9b06ce1f44295894909f908660c7888d108a0c041c580db0a7a086418380010aea252440d84fd06621f442af89630ab915d62ab85730fa215c61458270831f0c0406e818e8adf0ac4159800c8adb06c44d045558dd626822a9c8d90019154601981088a9f17342ed83bd030e0d0c02f454d85aa20c415b85dc8497092c2d8454986aa0eec06482e28a8f0fcc3224539819201621d6c3750aca1da442d887308c60eb428d85490b821c8420a86b30942024a1d6c46306ea1b143b4887310b614e418388050dd21a7c37088ad0f66118c2b28643006228ac1c4854702320eb456480e28a8f151c3d98a370c861b8414a854d176a0b2440d82af0562179417680150001153614a86e50e0a2afc16a8199037a0984588854b8b2e007a2a3c5470f65152630384b10f66182418389a1034e20142a3c9df058e0ac455f40b9817203c229ccb39104d12063fb861d100905762f8815c84771aec45689e6831f17bc23484050902063c0f88b9683bb0aec11d81dc8077001c11a803b02bd03f6202829f0bb9000e00180fc822f000c08b41f1800607c229bc003180914c600187128a5f000c5fd451580063002052c00301490c0e0018302881f000c38a42eb80060baa1dec00312b50ede00183b683b7000c0ed43bb80061e321dcc00314ad0ebe0018b7a86db000c4f740e9800603a20a4c00302910dae0018b4a8307000c0c1436780062a6a15ec003154509be001876284a7000c15e425180060d9a120c00306d9086e00183b88313000c1dd40d580060daa061c003075d019e001875880c3000c3af405f80061d6a02cc00300cd00961848868804704e41548532804317f4196401f851616c200cc0d508950056001833105460dac1b6836911561ca420788d5130227240e680b504c21be422785970996186a002c4a70aca0dd413785c10311000e00187770bfa0052001c00500061ddc10d8251001a017c012802115ee14bc37c4015843600140018251001a1ddc02f80250042005457b8530802b00140018251001a1ddc10d80150bde2bdc37c4015800a000c38480190046007c3bb821d04a2003410d859d050209042f480c300c2017c02c87570eba00541f78af70abe22d412986f914262d14381870b077a13b419c8337099e22c436d857b120e2af458088f484a700140018251001a086c2ce82410bd2009401083ef15ee157c37c8b450816275210dc0190eee0184012802305060a5418282450b0616a200cc21b0a2a001400186c904a614dc37c877704a200340618241004a008c1f785e515ee134414a8019070e2ec424c8b450b2e096c13085fd121114de3bb8025004211a45f84515800a000c128800d0eee0094010845108b22fc437c421b800a000c364806100be016448382510eee017c01280050042000c28a8709043614c637c84710a5f17bc3a6421b800a000c128800d094e117c1fd8af7082a086a28ac0050006094400684a715f614dc10d45138626003a10dc76f0033086c00c450d8a721af2284c991003103d629c80f4811314e404444fd8a722fda27cca390031135e5178018899317d400c44c19366006225cc547003112be5c78018894b2d0c00c449f8a72288a0c7c539031d126e29c89ec891b2b4c00c41c5838a0062235cac300310bae175801887eb213400c43ed8a7221d21f5c82b00310f264388018878314e4450426d84da00621dfc91b00310ede4af8018872321e400c427984f200621bdc3b7003109ce29c827286c7196400c43418992006219fc53909190cce42780188117022c00c432d94b2006218ec94500310c162a9801886032e8c00c42fd965200620c1c1830031) (ReplayFast.packedGroup 6 0xc9a0e7c051039d1256028863482f301440bc448f80a22aba235c05111e90eae02883aa887b0144347443b80a21aa221bc0510c59106e028863c87c701443e343dd80a21a921edc0510c510f6602889d687af014431c43a7897207943d6880c874b0b9c062826c874702a43be8461024e0e7c55d87ed1276159c578439f81461f7c1928a3d0df90d4624783e28607125424b85dc8337071c4864055855a0a240e389ad098207941a8821680a7071c5c0405180a221ac1ed83d7086e129c22f8bb080a321fc21b8051052a17bc2354051886e014402980550f1613f40cd83030a7e1f22181c86f0f160f6c1ec843708b221fc28d843d017a204c3fe843b02f614bc2ad887683370f6c1ec8051086e014c437845910fe01543c5851b087a13f41eb839f006203843e48a9f08760c0c3694055886e014c437845900a221fc3fe83db07b20f5c23b80ad11d207c42ab805507f227cc3f289f680ab02b423b8b7480a721fc3fe8437080a11a402984650f1602b40f88b7480a721fc23484050ffa10dc1ec83d700a602b44748113085e155c24c836f17162ae2029c87f08d201443c580530f9213e44a48a4c80a721fc23480510062066c1ec83d709fa0e7a028c87f0ffa0e9c1d283a300aa014c02883dd060e07a43c585e108361d9423483630f9200c427b85e5102513de21b887f0ffa07a43c58465074e0e941d1805500a601441ed82ad129226dc2ab87ab02e613da20dc87f0ffa07a421a85eb10260fd420d43dd90fe0e9c1d283a300aa014c02883dd1312178415485770bc621ba2bbc4ed10fd0f761ee83d70b2910de21b887e8aeb062c082441b91b21a8a181c5e707b60f6420d40158bca00520cac5e50605037e06f81948ae315945ea456f8abe234a2a9cc030c11093e2b1824e80831794020414b8bca052a27cc4f90505021e2f080868a97178c2cc454388ca1afa27fc5e5159913962f288f688fb139423e44c789ca131a261c4e5098511ee272847a87bf13941ef44e189ca1382271c4e509c5131627284c4801b13fc006418d831a00320bfc17f0019137e26f800c896f12dc00644b5896a00320c5c18b0019119e233800c88df11bc00644fb89f6003225dc4bb001912fe25f800c897b12f4006447588ea003223cc479001911b6236800c88e711cc0064185830a003227ec3db07ba13f229fc3d910c910ee21d800d0a8621ac230853e8a8710ec141829507b60f6403e84ed10de2fac28d843d016a02f440981e505d21764122451b9192146a29fc43b001a129c55c86d30e522a7228dc72f1539143630e800c886f10dc00644fd8d2e1ca430944f987ba0f641eb85570ae621dc2818b7888d72bdc437443b90fe10de30e883c88371aec45684370b820f641ee853e863b06fc196857f06390fde19884f8828f051c4cc433586620cd2182c2ad063e0b22045c08b060903ee1de81e301f6248a1d6c609068e1c6a1c9c7210d661b94135c375083617044e0400d900a003444c41a990621ada015c1a9040a00ac3144269856206e41654187830e2f2a119c2ad124628d41de806113d6040a00dc38b0abe18242ce82710e362cd4142828d115a150c1f4823280270c041f881c4801b006c006856f058d00360098793003607a44428a6f0fa224440d3856f001a2e1429e8a3d0f6622543f584b1061e0dd42b486e70a4507a648880ad08ee0b242ed82b103b30944217401b80261e4c183801b0562076414a82d504d22214056847703d207c41658b750fa215ac0de8199080a1fac406867d04c21c0c2a5426983b2006c2088269112a0704199426980261e4c00d82b106ea15945cf87210d661b944d0851b034e1704165808f01522e0c20d41d980261e4c00d82b1000e07643e88a05059602b444280a90f6612c418382690a2215cc41d4269910a225437389a483b321142b08307063e15c43f5401b80261e4c00d8b810019006e00987930036225416281a7060e00345e0888508ee2d7a00dc01b0019021e2b0828b0b3a29fa00dc1c700361f4428c8aa7060e1c7a00dc0130f260a5418081f107e211ac06283f706a61882009c76910b621cc00d8885108a076444a826b052a0c042288087060e0c4c190831f06a600043d987eb15ce27441b785bd07f6008c44680130382206c512800c810f076444a826b0552006c01a801b110a0e4c25881d9112a211429e826b0602114414a8139055209a40d381c9154e15bc006828b0592021c3628bb30bba0dbc331831d0b0200c42b58a4b0b26080417683b1039a206c1a686048727076444a853d0f6628dc006426b84d221142ce856104d60c1c18f861f0fd509ae13485610b3a076444a853d04d6206c1768aeb001e0abc48582c9154e2afc145830f168109ae0ec88950a7a09a40fa85f1154a296c28680830019076600d81d884d3006c13481d9112909a600d88850fa209a4422836308a22b1c3d981c700460dbc3624269803621143e88ac701b609a444a8393075a17c4156826b06a62edc17343ad803622144228393063e1fac56387b3038e25ec000830d0bc21da442d88731036086400943938ade26b2134c01b110a21143e88ac70f66025c258850308c60dd420e86b5114e270210cc4b11772171a0ecc885075a21120c7c4b114f105ee2f889848037006c0c78895108a05ec08c87eb0ade0c7c1648a3d17f1))) (q (ReplayFast.packedGroup 6 0xb3a090c173095a04d2084c6db1251040e476860881ff0d6c19e800e81f7282c3dc4037806e202a07cc45d0abe0e2c1e188c6816302c421640f7856a0c5435b83490e79035e48183e4810b1c6c3948a7d17ad00de3eb8077006e069c0e3889d010a222c5438bfc810b1f5c425803713861eb444981c30fe202743cc845707f6035c2e4855b0f72025c07b8aa5010a25f4007830b08ae2e3207bc30712d5035e3eb884b006e071c44e81c30fe2069c03b86b7001e0c2c535403790960ab404e8037059601ec1568a3f0166020c1718353058d00de42582ad01ee0b1c00387d7109600dc1a9892a806f17dc01287d7042a027406b805b006d03de5a98353122d019628b80650bb90336231818e81930c1c52d4025901601dc3eb884b0abe0eec1a28281013a1e641568a1d1126117401281df041e0824066888b019226b45858307171a2ea2012c0770fae00944da830704e103360ef820900f72ffc585407790961f5c04e807706fe20c40f280f7113a033403d880b055a13045858343014e29c41dc840505aa06942a68587048501ee3eb807b034e1f5c04e80f7113a159403b87f106fe003c41881e50656202c4e1830b0f5a2a0430482030e3614043948a07072103de0f283eb05120e9c030894b1049033604e87991116118c3eb80770fe20dfc007880b061615c404780970f722f744ef407780ee018403dc6f5098101de0668289052e20c40f2805d0dea0ba417280f70f5a1c1c14c81b705aa08dc03b807300f616a41308443088203e42c78695079e003207cc35304c903de0f288310dea29c421f880a819b0a5c41881e50b5a0f243d682e506862034122825b029e16a2064c89d0242100417c409d8fae000c425405f822a043c235404f855a1322019c4530f61006e0c584750215000e00180cd0bee248c07d8935077a042408184710421000e00182410036031406483bb006603fc0dc8033048211e457b801b018a000c3ff88028067006c1208033009e062c2a780f700be17c41cd8b7515ee220c002888e80bf00cc02781dd031500ce00d80c50006069c1208033042603e403089490dea224c383805f0376173444e8b750832222a027c01b01920eec06280030482042c027806100b20d6c10581e312420b1410f85f1069a262c04e823a809f000c00d80c907760314120804f03731c1c10f894e809f0874001810b034e09042f8839b129208341a6800f009e02a404e81b7053a08ca027c01b01920eec00180c50476070c0dc80c3009d08ee00785f10736000c0d3824110ba08ce5358806809f0f7c0278a028463062410d80c3098e1d5210ec01b01920eec10582e1043a000c00d80c50482143410fc70703760482105c00301920eec06281a704820d6c28683070e0e29ac0dd889c8037248c1de80fb0212006c449820b08ea222c0018923077a03ec081808f048224bc44e81c71015082e00d81dd8462224a00dc45101f611dc00d847881f7000c105803300c20b8a00dc923077a040c120801b15ee220a00dc5f1126a090404e849f09520f04047801b071613445b9409d95ee027200dc6f9090a200a001c0030036077c0f180fb03ba143410841dd8006006c0e681df03c603ec15c83bd03ba087c118caf70481087e1208893013a17c4286839b0f62223c256893683bb03342a8849481f70ef40c385390209006e2a482150066018417180c900b203e415c805f059603142f885cd0b9603ec1ad824113060f0400188930e0e07740d28231047a1fc418382410652006c445893916e9006e3ba886708aa006a001c00300c20d540198215043e077c17085fd146a08464f2880a8007000c15c82410a760edc0e68211016a032407f84510776087c2ab85fd07da224c1c5823b0e362e7c1ad4211857214ec108824105ce17c457b88928423000c22882b9048211e423784750782224c445838b0abe16741e186af05d60edc0e681df06ca02d41738211011e08cc405421191160fec4898417113a12c43dc891f0206084446643b78a920b8c07f821485d70904195806106aa157401983c485730ae415b824105d61be436084710de90bae2ce855f0c9a143437a424183ca0bac12084af042a00cc21c4241848200cc10983c9030509060f288310b7601741db82ad090a06e44c18240876f0edc141880a8483062412085a9072116ee1db82830873060c03082b904d9100e20480d483df04e412d81bf03de24f2060c403018210e2035c06b108116ce3e0879b17da1f322ccc599049b0c4c12645999692208a2caca3d0b23236436e451f8fe6038e07187a086ff07940d4409b81360dfc5f1851e84ab0aa409c82548a8b176c1598018892b17dc0308a0901d1121604f80c504650f5624e846a87871674456874f133e20542a240cf8a7a2d3a035c313105900961a280cf05c500463948683061606c4145856716422cec55a83d515c22ab41e185231682170c2e0806b153200440a68a11092a00942c884a30c2212122c8c111022a13e22c6c31f169d07562fb81d482ff05fc0c680588b0711b44064577815a2dd2249c49309c1156e1908a368a7f0ab441885dc8a5f1a441ee405185da2baa015c0510055037e02880de8a3701444dd44fd80a227ea012c051004913e602888a28127014404944f780a219021bcc05106f10e3e028838e8973014432e432780a2) (q (ReplayFast.packedGroup 6 0xa54154819e81df003c3fb87f90e8e118c240800507de201c077879f062e09be1f784a708c610442f2860717621c6c39387210e461c9426a84cf0e5218cc34d86b30d561b6c2a188b5125207140b58389048209961b88a110c2a26342da424188c61f2c55b40ef82e6025c57e8b3f01dd08f62538606845f179419c848f039e2a420f9c7f90e8e037a0d9c375082a181c2e08a670e4105f61f7830716ce2c8449d416f83a617a445588ad118a22e428583d882d318bc5cc40cb806215942318a2b0a8e0e82060c3150109019e24088070aca00bc3bf87f90e8e0014400823d071e12ac24e80cb0fe6179403383630f79019e24c80e707de1fe43a3803100ce03040b48b448197201c017877f0ff21d1c0028801047a0e3c24e84ad0f3e12ac24c80e707de15942f883630f7a00c403380c102de05dc1938a11078e18642028b89065602941b581eb05c90306018846507de2e6436f86d70c661a6c11785aa80cf126423284cb09a2200c275840516b2019c5c48389016a0dbc152402f900e00bc2f88481000a20041f785ff0aae08f413c8803101a0f1c22c84d117622d1424c84ad0b2e22fc3cf80ab12aa09840f586fa805f1204403800510020fbc06082d3047a0d8c3de817d005e200c22c84d117621264256879f030202fc05587a9179a10ca017c7f30bca001440083ef0aca00bc20280670662032c00781b30932181c39187250d561b6c2d789ff10aa1844140808509ea0c545e141b3880a10b45c4892d06de2474042826f03e505f608984e3090e1382089c05b02fa059441740c186561fcc40387f90e8e1fdc28685e50aca00141f78801047a0d8c3de802f1006255c22c84d10e5a1ccc5d88b450dc61ab4255849d0b362ab4060837909f206cc291402f800a20043fc8747005e1cb44588607093212b408980ab0f3d00be1f785650c2a185c2d084cb099e13545ac8389005e16e449383730956181c390869b0dca2f1a017c61709aa133c381870511621a6c30384ab09ce00bc596423d916a095c38085ef080a0d1a11dc41b0366188a11bc6ed146102de584841a805716742b081d30bd20a2c04385b1066e0ce4380870d115619ac05b802a8467188c247421f84a214ca10ac0e707ed03263dc850d0f3e1ed43dc8215043a2b0410e83070c121c6c39488ad043e0cac19887a1055a17c4064421f81ae255c14184ed0f61087648c8590842b1ed400287ae84271014106421186be14bc1c0420f899e184a106c4670a61082e23287988413009441041e387e616e20a9c16f0672054a0efc3af058d077625689be8377102420280d883371014233842c82a702ec0a584d502a505860b0849282af144415d85dc829f0a9c1ff41478c26185419c84dc826b055c02c4121856e2142064c4c117de0b9204ec14f0cbd02163f887d901921f6c04e808501b61f843a182d302420bb43dd8147095a05cc49486d30e5206ec3f38135052a0e3c526819b0fd225ec55087dc83770014582819b037325ec007414781921f6c042812105da1eec3ec809d05a62b045d241218fb21fc404e82d301921f6c04281210f3a2b042ad81470932129c3f38a7b015e2fb45d681ab0fba2cc43f441478fb202741698121158206e43f6879d01921f6c2f280850fc21d0c303871b0e4e1c8439287290c661acc37286db161e0ac448c89b7058e0b243dd87e7034e023c2b3846107fa07fc5808a89028e28620dcc7d90a7a2c3a090c1b9010a048404e41b9813a12b430341b78ac225e20cfc139037e0cb4246857f05f5065e1b7802281ff059427040c98fb203243f387df01fe0c1c04e82ad058e2a940cb83a30ab62eb20cbc7f1010a036c06487df01fe0c1c55285f10f3a02cc186808302ff253400740c981fe0c1c3f887d9055a0b1c4db80c90f3a066418685a70fbd03fe3ef80ff0fce05fc1e887d882ff02740428b670f3904d63f8809d142a03744678a8a81ff0274253860b0e4a1b6c3ec809d010a001457f8abb0fd9032646c86c6810b1fc404280c90fce1df43f880ff0fda04c6328801281ff032400287e681931df43f884770fbe14343ec81e9060e2b0425680c90bf207c430487250db615dc19d84050fd103ee52787228193143447484ed142a0a5204ec7f1010b14343ef4081886a2bdc1fa40118616182438d87270e4219d4372801080f711d42ba40778fae236448c89c317fe0b3a01bc32b0662144c1ad40258fae01dc405807b034e071c44e8a6b10161f5c03d81c30fe2212c01b81e3010205fc0128307061603fa03dc84b0fae00dc40582ad03be073403b809d0f32021444981b7001e04d403d89ad0206227203dc135055a0214449849500d201ec44585e10eea219c18f83210fe21ee404b84b1117a1c6c39387230d061ca432a813108c6282c57389d30b8a17041b8819f0cae11aa042c07b1116115c1fd8085060e0c8407d408580f6222c16782191751020640587d7006e077c03b80811126021403d888b0192114a042c893039a069c0e388af113902060db800f10160ab43eb884b092a01a403b85e1006e077c0e6877510ce02140d381c3038e270c3f8889d0102215c18586090a060cac38d87210e52065c3728a830c2e185429084cf0b4a168c1ed846b06fa1892042c07b026a222c25380850c1506de40587d710960cf41898857136904d6183830d1752) (ReplayFast.packedGroup 6 0xfd407c87c281db176c076860914e21c6c1fa81cd115a25c20adc231046a057a076c819037a143430487270bb6175c19a880e817711cc05d84bd015e09bc2048251086502ee25e80af08e610b202bc5d30baa174428687a5002a210423980bb06c61f0c07688470ace056c24c84b50976181c52287270e4218042c386e5001e0c340bb842f00ae029c37e81a503d6203c45b8b07066905de2ea836f08522cac291415b8ba610b421580571722056c1d9838682b7174c215836d0eaa18141e583cd046208d412940ed88e60c0205dc4730a1a00542e980ed0f8602ec2c08103148a163c248848b01ba2d6421588430a4e1a9c4a4880e82070f2c1e7842a81db174c0b7800f07360c34423860910fa1c6c1a388428177167400a85d30baa03b442380f9101e074c05d8937050212641b68b0715d6068400740f991f6047c1838a6b03ee040a076c751107200542ea85d102a614d44d7836f03a20374183800f06ce00c404780a70dfa056c575880f04ea03e40e6884311c62d6405a84cb06a228ec1c186490cc21c6c2bd80ed0b120ed40b681fd09f9056e0188b0701f2210c5ac84cb1476056a07cc5e101f102160bb80848003000404240f781ee0212175c59501090ba62c6808485c70c14042403b80760212170ca3d0109091e12388a8857313c404242a1848e154a14ec247180d0a6e565808485331c3c04242398472021214bcbc501090a4e5ab8084850f10fc04242798a520212139c9ab010909be277808484cb2c64042426395a2021212fc787010909761238a60808f011c042425984b2021212dc2470b2508d611a808484af0a5c04241cb848e072a026c2470099090e123824284a7098c04240498092021211bc25f010908c618c8084837b06f404241c38386021210ac29b010907ce192808483930c7c04241a1928e02120bbc323052505be5aa808482d3097404241658626058606789110a7a09440b0407f80fe02120b0c0ad13c614dc217415d85622aa20abc28d03c5054e0e4808482930c3c33e4117801e16644ac4113817a115c07840ef86620c2c4cb40e785460cc418588d503420bca070cb23059d034e2f788428177159c11b40b1836215a4145819081331dfc00287950822071c3288332810300143ca4015820e1e12000c24709320c7c51e850d010207a446c8099175a030c0c4821b0e12131c30383d117da26dc536871b0002173c17680148133236420882cf14f60262040c31f147a13142ad80808133109411840818186086c2614067805a202a017c2a306620bc2016c7f70a1a00b43bf806704ae17bc238802f073600b43bf806704ae11c401780dd0bde10343fb87bd010220045ac84050542238c26581130fe602d454584e10df6074c39a84910d02055c5e840818ca2019e016877f02a611dc4008013000a201a016c02d1002129c30388b1005a2004253806701b602043de8005100e181c38d85730daa1c0c19d88030bde22d409c82150fe60e9c0f28340810300b44008005100e02041c4865103890206253837710c9019e007802d1002039c06987f301021ef42b5846507de1fe425380670162295436c86b501de2c0404c83e280cf00b440084a7001e039c06987f303e602043de856b00ce11943fc874705160a3c14380ef0176146c1ed86890d260c44305871b0e421a6c359886501320e342ce816e81a702043de87f700ce1e7c18b802d1002039c2f8833d0d6e0bfc0e68005100e02c4140828b06b602142c581168163129c2b58031040a2ecc33140818fee019c3cf831702ba00b44008005100e129c3fb80e708ca0fbc3fc87470fe617941378607176202ec38d87210e461c9426787290d361aac36d88b5160223e40e2816b01c20e24132839880cf00b4400846507de12a458f8afc805b00b404087f2805b019c40180e7017a2bd4016800e8103019c40184d104ae0f1c40680db07de1fdc3fc87470102054c2fe829d084e108c052880717ca15941c784ad168a1e7c2cb825b03ca07b43de814902fa0502052c41f0bfa0a5409c8021037e0dac2c2850e80cf119406d83ef0bde11a4202816101a61fd403381690fe60c0406e85e10b3a2d6447184cb02ca24042708499092202c409080a482d3039c46a83310cf61cbc19f830082c311a42f780b511c603740a9c30100cd034e23485ef01ce1fdc01680670fe60cf44a686b7056a13b4180839b01a620a41398b5902c224fc270402d8ff21d1c01686970d421a6c39481530c661b5c2a181691006232c59b833b066e166c25583d482d300b434b85ef08d2019c180839b18121ef2016c46501b6179416887f90e8e00b443287bd04a60d8c2348803119613442a5833902d21aec46481770da61cbc19d8b3709561274508425384ae03741cb836f04f100b606d82d107120a643de802d04ae17bc234839b16d900b61c485e50ff21d1c14a8363094a0a0c23488031196134419c82b9053a107c2138423005a201c09c81d104a61772016c3ef08ca15941c783a1005a0c9a14ec295056e201c2b2829c85730a541c4836f072a0a7440382b782720c72152c57f037d0a7614a83ef0ff21d1c1c78b45093212b42cb879f037e15f456e429987de119406d85e505a21fe43a381f5006215ac1d0836f04f2200c12b88cb09a2067c19c8807071e285c19342798bde11a4202886c833f)))) (q (q (ReplayFast.packedGroup 6 0x9c28c82d3009a065401681e9015a15dc1ac810b020a029c4f081ba804f009c20280730aee00b2039c5ef03e200b2013c2d3009a009c02680d9093201cc256801880e702ac0c080bf021610b448a803900b601e403981bb027604ac09240d98c0e1c9436d833a804f1f3c4478301004e2bcc5454027860215842ce80270c0e1c8c355827e804f12b40c284e909ce00641b7896501560604382810b0d36009a042c5610b3a1c8c35583ef0b6d0136026860701f60dea026c003093212b40c288bf003202ac0c080bf0356061c06c87a902c604ec04283cd0099065628188b50e061b8c45889c10c0e0dbc0c2c499095a10cc055801882ff12f400c417d84be089a0bbc7230d5605c61458a8e82bf0fbc5dd415b830a0062066c28b019a26a2090c30d0c11006600c87b88213102429b40f9880e03e205cc4370da102960ed8b2a8067023c20982cf034e148a00cc0b90f6a00cc18080c9005a000400c879b051602943d7823d019b1c8c3558a8e814b0c04154829500fa02940cf40c988e6160c0e24033806600b400080190f360a2c46f84cb09a21ec406e865116b21eba05cc02d000200643cd81190f4a00b405c8779000200643cd87a70e76143400280110f5e16640f440b980321e6c01680010362159c14580b91496199438289ff006502e606d80190f36159c28c802d00021e9c39d82ed0f4a147c28682ad02fa00141c7891d058e1ebc24c836f048e302c1fa86dc814b029415b40338a1a1e9200cc7a50a1a006406487b5000a1ebc0168599043900663d2850d019a04243d7803300321e8c05c802c821315cc06684ed00fa127c06fc29502720c0401082a505f500ce0668411094e00cc30586270e421c943bc83ef0d361acc36d89290ca20714011838906de0902066c1c7005902e62cc890a814f0a540018001154a2c2c1a9819d0395027e002850c8123024405c40818566029c13940578662003a021c30f019900661858007805a00060008057000e010c00c880f10820ab45328121058e1e940a9823f108d00660218001000e015c00c881714ee1ebc0b984ad021205c200cc043000e015c040851f013e065400c409f80ae054c002881c81030724170804302be015c15682630be2001436784f301062c140bf40438086000400380570f021e3c00a82ad04c60202021c0db002a001c0af8a95013e000402b81c904c60b840ad40078002015c0038043001e08c414982e1002a037c488815b83420ba206fc0810f1d010e0038015000e057c047800100ae072417088e500860ba4488836901aa1b7418688bd13461c6c37c87290bde11c450f84e48087057c0e482e111ca0004384878f0ef20acc186815b04c6069c5e0879480332c1400740078032057c047800100ae0acc05180070f5e05cc420815b038612b43e682ed01d9001e06f82b300ae001c423812102a60b1a003c05701be057c159800702b6098c0bb804309e5037e00280568033036c168815f0002015c05981f305c223cc1ae82510d1a0da406a839f08c2037c25386f90bde00642fe826503661b3a0d0c0050d9d057e0af81c905722c5416482b30d9e000402b80050e2105de0a981c30fa5057e0008057002a210409082b911fa1bf2090c30703e60c6a07ac0f5086103b64948b3f0b55000602b815f037a04840bb81c9000207a446c80ed06da086c06181890e1226dc23486b10df205cc2568b1f08b5057e0af8195855e08c4163415f8822015c007815f02ee0724000815b14f623640f482cf05d6176c523817306da2a542288469095a179419888ff09a21be20bbc2d300ad057e02b82b105a6056e0e482c6824306f420140f98ba608c401d840281eb0ae420140ed85660b0c20740bb90861bf44d08a370dd21e9431885c680ff0bb405e886080af143402b800f055e08c403f811f108101fe2868057001e05bc3e1801504620abc1498959058e211c047839f034e1e9425881710c0e18c439086e51335015e076808f05de143408380150176203c2f88a6516ba1e9402b8411117a12c439086b30dca171c421846d04d6211c180839b01ea02ca02bc5f1055a1434420805708e6029c03f82bd0bba04842a681a3108e0eb453840bb8a1a03b407c815b108202ec5b2860882b722f41cf87a481f31434168815f06620a8c2f280150e361c8445587290d36272419782d70c2a2a6452980d3108607342cb846d04aa03e41b1884710821f0c065c375019503b6177850d02ee07444078331032a070c14c88f105962d943d285db02b603b20cac50d032a069c0a981bd108e143437e82b305920c1c0f981a0832b1434177817703a2203c3e18aeb052a0cc416582cf0bb60c1c0f9815b0f4a03b642088bd09621c6c076846d03290746286829b16162a940d38153037a0c1c0f98847034314343d2801503421f0a0bbc50d02ee0a6c5858aa5034e054c0de81f3108e1e9400a87c316ba068628685670c121c8437283e10a4617041b781a108a211cc505884083432f044208403085d05de286815f80da00520adcb0b08e610b427d84990a1a02ec5b280ed089202d4307850d0e3622ac46a880e81f3084c40740ed8a1a2c2c00a8843101e0a8c19889c9173a19e203fc07f0806176c0de82ca80ff101420484070bb602ec28681db084206f403f884702b6003c5b280ed080a176c00a806d02f6) (q (ReplayFast.packedGroup 6 0x292a067c1270002097400a80bb00462104018813e813b00540188127026e203c000825d03ea02ec0118841027e211c15481390bca02dc4068405019e027441183f70662198453f82050b2e07340cf409d80462104202813901760abc04e80fd148a122c5f4413f8ff606c433186e3176605242918499014e16fa09bc00104ba005405d80231082252415682a9023e211c183860900621e0a093c00104ba07d400a80bb0046210441c875100da0c041568847053a047c01883070cfa198c10081cd05ca080c008832b0a02208c25c82f701fa210a06bc3e51352035a07fc1710e0622c40a483e501af029c08b40d391c205c205fc5850b5102ee011884105a611ca045c2ad03ca022c05f40b381fe112a044c463006205144ca404d823608e2011c7f700020054026829501120c1c05982a9027202ec09b87210d36034c0e38509138e0f2c12d857f037e0e2401140d3817602241838001026e1c8c35581710f8502ee059804d01920c02059c8470112005400088390ea202cc12682a10e421acc372846306ea27044e585c1012502ce423801508c612c40d94089809a0a5400a800101ae023c05982ad14b6022442380bb12320b540ce81990f862e842b38463006215b41ba86e90d3e18c41ce86f107120fe4130853f04fa0a441a540bb83961bf4041804e8113035c0598a5b009a005404480008167035c0268015000202cc05d88470113070418080d30112032205dc0d70166069c00a804d027e0d8c48c80d3024e11b405d4127802a022400040b381ae041c208812712320b1c06982b30165049e0008127108e0a7409fc01500da1f0c000825d0aa9049e02684110665035e47e899d0591034e05186fc81130c3c4ae40718662035a026c0dd002a0004083804d0112203c0388847134a049c37086e50d761c8438b884301a607a43048347060e276c0ef4071809a10442b981c700e200d2044c04d0112049c4238bdf00e30c1c0388608824f269437086e5115a1c144b788b514c502262f8839b108e269437088ad12de0754421404d81121f0c072804d08da210c1c58015000209742ce855f08c607ec5f3404d809a0002044c7c301ca17c4000825d020e1f0c2af80dd04e2021c46f8307172a0cac265849b168e0222072c015000209742ce80dd101e01b40e986a70b12210c33086650e52302438280b516fa11b45468446816f04e41548295048a06fc17e827b0b5215fc4b04071802a000408387230d561c84359871b0e5222b441c87510b3a1c7c2f08a5315161f0c0a88573038e2f84231855f0ade07342d7854100e20a14133850b016d008e23183ef089a1b5447c80e50fee071c0b3802281cb118c07280670732071c0cb40b3824e02ca025c1270095048e0938122803304fc00c413d827a00620f9c1f30031087625f8018842712dc00c4047808e0062106c3210031028e0518018815302a400c40498092006208ec11d0031046e08d801880bf0c2402f41fd8bca0832015c2ed005507ee2f183c283ef179410941f18bca0cd20a3c5e5028d063e187818e804317ec01040af906202ba06fc2a901bd007e2b3801e81ef0cf407b41b78bc206da0f4c5cf0a89076e176824e83a310244a141c58bde29320a5c339029505a60e1816880770aec01d41bb8002297a0d1c40306d903e615780f882030c4c08041a180020a5a0cfc29504a9065615684c083270004098406d80da212a0c3c139072106164e182ce8303004c44e41758ad6057a0b4c1c904ae05a20b2c40708ea12d4216413182ca04c4425416593ca212c0e48b03059105060a0801882c714f45df415980621e6209acb03164604d209dc97b062624445914135944e1c1a098c1c905c104ae1e8801882170c2c00740d9815a11d41b340cf897625da013c2f105e608b408a8026817f079441881fa815f0b9417381ed0269017e17885070446017a053c0af0031027e3eb87c300261dec05387cd0002027c364855b003212c4187860f0e4a1b6c57f850c813f021405387cd0a7a027c3e940a7810a000420881e90ef6029c17785b30f8602ae050850c814f003c00080a70f86021446c828d050a07a43bd850d06161824393865501560b2455285db05621efc12880ef085e11a43e740ab8e7e1f1404780af00321b240b984ad03260f5a053c0010f860c2c28680a70c121c8c355815913fd029e04288d90a7a1b22042c7c30fae0c8400c83070a1a2d9c009877a804f0eac33740138026009c01680db013e005203cc24909aa20ca009c0270822004c228847108f204c444783ef09a2129c5d8404d8516021411e401380260132039c50d108d0136286804c8027009c208807300260d8c3b6885f02b21f4c03c85a108be0fbc253860717621c8439184d509a2133c34d86ab124e05d4597407987de129c599860680e71944013c02708a211dc2388479108227c41f784d1176212b400c80730f9a00b41908b6080e7009c23c845108ee11c44f88af7002613441f78bb1095a006444388530ec200b400080a90022045a013c027009b041c3fb40278a1a0b4c013804d001e00b40008165145a0c4c443801916c212b44b687cd0e460a2c2b386ab13fd013601388530ec20b4c0168001009a1f341458011110e0c040678321010a26a400c404d80022d8400183630642205c2ce801909fe12b44a8896c804f) (ReplayFast.packedGroup 6 0x1b8c05d80928117008c19e82b50f3212c400180c100e603dc10c81cd112624dc0144079804614343cc8097096201cc1c9860680ef000c3eb816f00cd00fe039897103f223ea013c077000608541ad832b158a185c0348a99061a01cc01f802709b20aac11d89dc80ef0c3425984a3007f2a640018069042a0d6c1958ac5165a10ec0878671045a0bd2014c25f031a02ba00bcab1002e0104014846a8017008c00180670002072403b803f0016208203ac33105460bb4018845d017a01fc4e486790cfe1a144c382f3025203ca01fc1c900020b8c1708bfe8017000c083800100ea0bb4005800f05460cc4090871b115607dc4e488928017000c083800105de03e401f8b7501162ffc25a84bb0076002a01fc07505da17940fa857900621dd4433856b08a2119c4068893017a02ac07880f3019e024401f8095025a05b430581cf0e3622ac03c40ab8d4e0bb403980030c92192c32786330082135c37188b10d560ce45568607014a106c25984a30cda10f4508822b0a0a196a01dc6010075022e00181a3037a03e411a808a814b0a3c0f1408b800610ac0818be504a501e616d8277054e08ba03bc0030392056c05540758006008c037c06700d70004084405986d62e22027c489008702cc222401f8006001e00386948023000c002c19300cd000e01180110a1a01cc00185670046001403383ef16420c3c07180730006159c1f78b210616003c183801100ce008c08c81f514b60d340f581ca800b000c03380ff00e6000c2b3806703ea008c1f78005003e2c843c7830f026d007e03982ed0161000e00880230a1a019c04f80110046000c00980d70e461c9435586db003e0fbc45a836305061144234807d01161e040ee80e2803f01cc03380110006035c39186ab0e421b94009809f05a20714406856507de22d42d78295050612942cb81bf0a0217442ec80a50a39000e033809f0022008c039856507de00143b0801f102e000c2f882ad00860d8c1418195009e079423d835501a227e410b404380e616742f0810511f62cd45a28729050a0a3418584d509ee294a00fc073000a1d8442983ef0aca019c04f8023003e010c3c7838f095a127425581170616254c4e78b3509aa0a3450840438022019c04f801f06c601cc0028b6108e227c4077806a803f01cc002876110a6019c04f802300f201c44d481168023008c03988670eea007c02181190022003c033831300b205d4410405980e60394021811903620a2c3ba88670022003c033801f00460c4c15789b90d2a1e6401881f50af20bb409f8a4b08ce19843318665101a224c02081490e0a02f426b80f510aa0ce40378178808701cc00f80e50eea219c01182090bca019c03b8167060e0c4c304800f0e361c8419882a30d061ca437288c105e20894562814d0222045457283790d160924291401f81ca1dd4433802300e6222c0028067008607d408c81b1051615b4008857917821b8437486e5001e0c1c18787290d3e1c84382815b157a181c42a801f150a126425083e707e6165c50883dd087a050c34980c7029e20840d4833d05ba07b41ad8ba900b201d40a0414f8bca123c30b40c780e6132c26d800d11260e34228846f02b228aa021c0731116019c00280e50eea219c01187d7041206040c7830f0962010c22a86091782053c3cc88930e361c840d3818b018e1a0c35986e505620b540f0826b034a023c11082cf005e144a0c0c06702ce008a0bdc50d0045053e2f280730c121c6c394850314d62b54529814f035a06d4146823282cf1f5c106891902cd041603985590b3a1b84380871b0209045e007811712f6028c4fc410592ea092c30440798bca1c8c35587210dca1c6c39488ad00e61674281855912ea2a2c0eb85b10b5e083c03c40c793ca11bc08280c70e0d05de05480a70f1d05d60d4895903d62ffa0b3cba911fa06120a8c08f01d905163cc82ed032104de10680a905920b3c15881ca80071f340018816825f028c0c4412786de126438c410382061daa08fc1e117fd04260e48076819f02f4067845d025d041e00081930f3103f60f980fc81eb117410340098976002205dc6e3099901ce4038073113902ae053817f017603d2039c8470a1a01cc3e98847000202ac106810711b2029c1648117056209441858719093205d2083c88700e61f4c0008177047902ae0008073019a1f4a039c073123202ac3674073908e0834183807316ce004c3ca40ab908e06043ca800105660b2405580a281fb02a416740e58aca227206ac303024502ee5f28140813b046c09e405f8662017a004c4b508ea02b4005800901aa0762036c1390a7d008e42580158fee02ec0118841020e02743e18363002a17c4156839b03a2047c37e8847060e05ec30481d50e35005605d809d0f86008c42081d1133a02743e180bb020e00541cd8847004621040e2884306c6047c183887c802b02743e180231082041c0e28843002a01b440780bb06c603944238be1039a22ea072c023108202742e7811f060e02ec3e1887d06c5027600a800110721d4404e82950be200ac407409d800202740728119108d039604e80bb0046210407e80a701ca2524585810911d503f604e8561000209741878270813b15ac04e40cf88ba27d204ec127013a033c42382a90272000412e801502e200c41f784650e1a2944335836f0ca6))) (q (ReplayFast.packedGroup 6 0x1b145d989d916422d044e9871b0b7a0dc439683f314221a0c0a6401180ce002c418833d06262534008826c802f083452d8aa50146012a008c0831549002e41085e51096000c44588670eea019c02387d70016026c0c9800f02160a8c1988011096215ac14583e51182273438d810f022a1ca45724011841a02a4014400b808e1f5c033800311162084034879905da00cc0088017010201ec005803b09620dbc01e4017801e0cc4151810b0082254c24188c08017019c425820d00160172008c0470fae20843cc80031116219c3ba869508fe005c41080031116011c3eb879905da00cc23f804108c600c4007806710961a540ad820d0022015402e808f10c202d400c807f1125006634a821300ba2ea4158805b00d20a7c26f840b0606113c00c82d904b2025202ecb03010901560408003006901062b5800f06620a8c433877502160a2c1f28b2111822d0438d83e907e6052c2cd872914310046040801080671e6402387d70006222c41088670eea1a5423180330962025c00b860712ce07fa01ec56b012e118c01882ed083a1abc35c86b5008218cc34e808902262ac441f4033808e1f5c3cc884b00ce0c4c41082ed0d2a056c4bd80330516069c0258a4b00aa0b7c33140178ad6118c04b84b105da179430382190d8a2ecc38d83710c961c0c3968041007a005a023c06700e601a401b8003008d016e15980a301090156051809c808b020407e403d8752166c56280a5028e0ce405c40338376011200fc08f0089006e1b4848c8023000c034803b07620e12004c6f50749000e0348003005a018414a800912920ab403a807d003e1772004c06100fa022c01b80aa8007212c004806702560ab400880ad1372060c585831300b600f4201800300661814091801b031100ce24b821b0037031403140118f3200441fa8bff1616069c00d401f906201a412281bf03da02fa00dc01100aa006c1568077051615ac095830f106200cc5a087270b2e19ac04981cd00620802008c2ad00ee20c40348405003e00f40f581a500ca00444bd805d0485000e0368002815f058c00140ab816e000a04dc13b0005025609a80028127061c00140918192000a046c1010005022e06f8002810b09cc001408182a6000a03dc941000501e6149800280ef098c00140758a2a000a02ac055000501ce144800280d304e40014035806a000a030c2a90005014e31d8002809b1494001404b9646000a024ca750005011e41d8002808b09e4001403f8a7a000a01ec1c1000500ee29a8002807315cc0014037838e000a00fc00302560ab45ff8aa516160c4c591888101a2018c1a280d48037021452d8003010a236453a40098012008a006c00303922c52004c00300ce003409c8411020e1e64056801f0076036423a818b02ca006c03d81c102c2068c01c815508060c4c04282bf001201742178125031214b4295808d101a12340f785df0b2e208401b856b051629fa01dc067001a041c3cc801f015a1f5c01480cd041900a6001891101c1007e00180ad02720a240e3805304d2087a006c84b0052019c001801f10420bb42b58139082200ec18381c90626003c5b380751022224c233803d17fe0b1416081f10e1a1c9c39a885512da13941f3849909960d64006403d9042066c24c896d03fa1c6a01dc003003e00f401d853d17fd00ee018882105da00ec145803f1496069c58182cc807f198c33488b1130e25b424c80cf0336224a01dc03b000500f641082ed02e612b40a8882101b600c401f830f007900fe00180db041609e400783ef061a2cf201ec28b0ad6051410583ef034e2eec52881270599007e001820d007a029c41082ed003e05fc0ad819b027a224c08680bd01ce003c157811b164d007e00f88210bca00f42b580db08220a2c01f810b001e0cc453f859b028a00c41f7820b035e2eec528849d0956084201fc03d0516029c2b582af059a069c0a2403d8006029c01dc15d01021c1a019c30f0c1100a600180db00ce1f5c14481c716060b2c08f8b68803f1464001c01f0005009e0098694802317dc156806101d2079c5a9400b85c22ea2001c00b0046000c286888a8007008c28680230006004410487d7004a095c40581c9050e070c047802700ee12c4007830d0c1a1c6c39386830caa00bc1108169046e00f41e98133009605ac02e805b069e0d6a013c181002300443cc877510ce00ec039802300060bb4405882103920ab42b380330962025c04582190c0e003c449871b0e4e1c8418685f70d0622b439486550d661b9401f809b155a2d8c014806106ae01a401380450b7a03ac4e84033807600443cc82ed1042202c01980488077000c002817b0076082402380498f3201cc30387210d661b942318b24808f00ec410820900f2019c019c7990046000c49d80730ace011c35786e100660dd423184d2808f1e64394846300e6008c00182ad094212640fa877510ce1e640ad893b0af200c4048869914560e24023859f14a6224c195825e808f0ab449d8831077e2ea40a0813d008e01840be403b80f2008c001804900ce056c49d82af037600ec10e821311ba01340d082ce8093019c007877510ce1e6402482a314822bac19885e500e6118c0d984a1012219e434c832f1392032a048c3750ace0242024c02300f2059a01dc141027a012408d811d11ba00ec3834091914a) (q (ReplayFast.packedGroup 4 0x19c28681668003000c00685630002001c2568005061e057a003c00300ce0004006820d0a3e011405482c911b60cc40434001800600342b18007095a0fbc000830f177500060018007095a00340338001020e20840b982ed00a203b400f800e800f000c00685630bc2019c2ce8af7000e05c43288701115a038c1b081b7003a034c00584990f321e443c7817703550036001800d002212b40128004801b000c00884ad001a009607d896c801b000c57b806701ba000403b800d0b9e176c037847d172e224a008c067041a004401f8049059e029c09780350d92030c10d803911b900862f88b59080a11a42768043009e124402c804c8037000c187871f0fae08240468071001d005603c800e801700ac0014009941e000e004829500c2000c03485ff004200240308295001617fc04880030002005400c84a900020c3c5b3809901a6027a00cc0a10f1d005600d800b003200540044019801201844a48069041a2a9401f8011025e0062010c3f1037e00841d9857f00a5006e004800b002a002414a8061000601a4106803f006a004401b801a80330da401040118566028c164400b805a0026425806700160ab44188011015e0d4c00440118022003c033800b055a01dc00b830f0006222c258802510ce1dd43cc809708c60a2c2b586091416) (ReplayFast.packedGroup 3 0x46000c286806700020ab403b801b0002005c0334003804e000c34a800101ba001c0108a97000a019c00082ad014201da003c003000a019c00082ad00ee194400c40058006019c000812b041a2a9401f86510f1100060018067000a000400981310136208402b80868003000456f8003000a15842ce800100ce001c0d38081051616c4386866b03b614343cc4007800600140338007020e014400a40078006019c04383310371001600180050002019c04f808d0a1a003c410877510ce0a8c18680090abe1cd439687310d0e22c4355802f117a0ed4445806b0452055c02f40058002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  intro h26 h32 h36 h54 h56 h58 h60 h62 h63 h66 h92 h100 h122 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4025 u26 26),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z993,(R u57 Z2076 57),(R u121 Z3149 121)⟩,⟨⟨Z387,(R Z4127 u60 60),Z387,Z387⟩,Z1182,(R u37 Z2281 37),Z3579⟩,⟨Z583,Z1497,Z2488,Z3826⟩,⟨Z796,Z1737,(R u101 Z2734 101),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4047 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1023,Z2152,(R u128 (R (R (R Z3314 u120 120) u126 126) u127 127) 128)⟩,⟨Z470,Z1235,(R u62 Z2335 62),Z3660⟩,⟨(R Z647 u69 69),Z1538,(R (R Z2566 u54 54) u58 58),Z3876⟩,⟨(R u65 Z849 65),(R u36 Z1844 36),(R u63 (R u56 Z2815 56) 63),Z3963⟩⟩,⟨⟨⟨Z264,(R Z4070 u32 32),Z264,Z264⟩,(R Z1072 u69 69),Z2205,Z3386⟩,⟨Z509,Z1320,Z2373,Z3721⟩,⟨Z704,Z1582,Z2616,Z3900⟩,⟨Z899,(R u37 Z1909 37),(R u57 Z2926 57),Z3983⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4092,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1126,Z2236,Z3508⟩,⟨Z551,Z1384,(R Z2432 u127 127),Z3775⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1672 1) 37),(R u56 Z2654 56),Z3921⟩,⟨Z947,(R u101 (R u71 Z1997 71) 101),(R u63 (R u57 Z3010 57) 63),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4029 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,Z997,(R u121 Z2100 121),(R (R u62 (R (R (R Z3180 u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4135,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1194,(R u101 Z2307 101),Z3602⟩,⟨(R Z597 u92 92),Z1508,(R u57 Z2499 57),Z3830⟩,⟨Z802,Z1765,Z2748,Z3947⟩⟩,⟨⟨⟨Z155,Z4054,Z155,Z155⟩,Z1032,Z2161,Z3323⟩,⟨Z478,(R u57 Z1253 57),Z2342,Z3670⟩,⟨Z653,(R Z1551 u126 126),Z2580,Z3880⟩,⟨Z865,(R u37 Z1885 37),(R (R Z2856 u120 120) u127 127),Z3967⟩⟩,⟨⟨⟨Z293,(R Z4074 u32 32),Z293,Z293⟩,Z1077,Z2219,Z3432⟩,⟨Z525,(R (R Z1337 u92 92) u122 122),(R Z2381 u126 126),Z3739⟩,⟨(R u7 Z714 7),Z1591,Z2630,(R Z3904 u26 26)⟩,⟨Z908,(R u101 Z1936 101),(R u121 Z2935 121),Z3988⟩⟩,⟨⟨⟨Z334,(R Z4098 u60 60),Z334,Z334⟩,(R u7 Z1139 7),Z2252,Z3514⟩,⟨Z560,(R Z1391 u92 92),Z2437,Z3782⟩,⟨Z754,(R u101 (R u65 Z1698 65) 101),(R u36 Z2663 36),Z3925⟩,⟨Z956,(R u56 (R u36 Z2023 36) 56),(R u57 Z3014 57),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4037,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1006,Z2117,(R u63 Z3231 63)⟩,⟨⟨Z441,Z4142,Z441,Z441⟩,Z1209,(R u101 Z2316 101),Z3635⟩,⟨Z605,(R (R Z1521 u26 26) u32 32),(R u121 Z2523 121),Z3835⟩,⟨Z809,(R Z1814 u100 100),(R (R Z2801 u120 120) u126 126),Z3952⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4058,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1050,(R Z2168 u122 122),Z3337⟩,⟨(R Z487 u66 66),(R u121 Z1270 121),(R u62 Z2348 62),Z3708⟩,⟨Z675,(R u63 Z1566 63),(R Z2589 u122 122),Z3884⟩,⟨Z877,(R u101 Z1891 101),(R (R u56 (R Z2881 u54 54) 56) u64 64),Z3972⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4084,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1102 u54 54),Z2223,Z3437⟩,⟨Z535,Z1341,(R u63 Z2388 63),Z3757⟩,⟨(R u7 Z725 7),Z1634,Z2644,(R Z3909 u32 32)⟩,⟨Z922,(R u101 Z1940 101),(R u121 Z2939 121),Z3992⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4117,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1163 71),Z2259,Z3525⟩,⟨Z570,(R Z1469 u61 61),(R Z2456 u64 64),Z3787⟩,⟨Z769,(R u36 Z1723 36),Z2682,Z3929⟩,⟨Z966,(R u36 Z2029 36),(R u121 Z3029 121),(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4042,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1019,(R Z2141 u58 58),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z455,(R Z4150 u60 60),Z455,Z455⟩,Z1220,Z2329,Z3653⟩,⟨Z628,Z1531,Z2541,Z3868⟩,⟨(R u65 Z840 65),(R u36 Z1840 36),(R u56 Z2807 56),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4065 u32 32),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1058,Z2193,Z3375⟩,⟨Z497,(R u121 Z1277 121),Z2362,Z3715⟩,⟨Z685,(R u63 Z1572 63),Z2594,Z3896⟩,⟨Z892,(R u101 Z1898 101),(R (R u56 (R Z2885 u54 54) 56) u64 64),(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4088,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1112,(R u36 Z2228 36),Z3469⟩,⟨Z545,Z1364,(R u63 Z2398 63),Z3761⟩,⟨(R u71 Z739 71),(R u128 Z1648 128),(R u56 Z2648 56),Z3914⟩,⟨Z938,(R u37 (R u7 Z1971 7) 37),(R u121 Z2943 121),(R Z3999 u26 26)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4121,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1172 71),Z2268,Z3574⟩,⟨Z574,Z1489,(R Z2461 u64 64),Z3801⟩,⟨(R Z782 u32 32),(R u36 Z1728 36),(R (R Z2699 u100 100) u120 120),Z3939⟩,⟨Z975,Z2064,(R u128 Z3083 128),(R Z4020 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4026 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,Z994,(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z415 65),Z4132,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1183,(R u37 Z2291 37),Z3589⟩,⟨(R Z593 u92 92),Z1498,(R u57 Z2490 57),Z3827⟩,⟨Z798,Z1755,(R u101 Z2738 101),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4050 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1025,Z2154,Z3319⟩,⟨Z472,(R u57 Z1248 57),(R u62 Z2339 62),Z3663⟩,⟨(R Z649 u69 69),Z1540,(R (R Z2567 u54 54) u58 58),Z3877⟩,⟨(R u65 Z853 65),(R u37 Z1873 37),(R u63 Z2817 63),Z3964⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4071 u32 32),(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1073 u69 69),Z2214,Z3388⟩,⟨Z515,Z1322,(R Z2376 u126 126),Z3722⟩,⟨Z705,Z1584,Z2618,Z3901⟩,⟨Z901,(R u37 Z1912 37),(R u57 Z2927 57),(R Z3984 u32 32)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4093,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1127,(R u36 Z2238 36),Z3509⟩,⟨Z552,(R Z1388 u92 92),(R Z2433 u127 127),Z3776⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1677 1) 37),(R u36 Z2657 36),Z3922⟩,⟨Z948,(R u101 (R u71 Z1999 71) 101),(R u63 (R u57 Z3011 57) 63),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4031 u26 26) u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,Z999,(R u121 Z2102 121),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4137 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u56 Z1195 56),(R u101 Z2310 101),Z3610⟩,⟨(R Z598 u92 92),(R u62 Z1509 62),(R u57 Z2503 57),Z3831⟩,⟨Z803,(R u36 Z1773 36),Z2786,Z3949⟩⟩,⟨⟨⟨Z158,Z4055,Z158,Z158⟩,(R Z1044 u5 5),(R Z2164 u122 122),Z3327⟩,⟨Z479,(R u57 Z1254 57),(R u62 Z2343 62),Z3675⟩,⟨Z654,Z1553,Z2583,Z3881⟩,⟨Z868,(R u37 (R Z1888 u5 5) 37),(R u56 Z2866 56),Z3969⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4076 u32 32) u60 60),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1087,Z2220,Z3433⟩,⟨Z526,(R (R Z1338 u92 92) u122 122),Z2382,Z3752⟩,⟨(R u7 Z716 7),(R Z1603 u127 127),Z2641,Z3906⟩,⟨(R Z913 u66 66),(R u101 Z1937 101),(R u121 Z2936 121),Z3989⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4114,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1145 7),Z2253,Z3515⟩,⟨Z565,(R Z1392 u92 92),Z2439,Z3783⟩,⟨Z758,(R u101 (R u65 Z1703 65) 101),(R u56 (R u36 Z2666 36) 56),Z3926⟩,⟨Z958,(R u56 Z2025 56),(R u57 Z3015 57),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4039,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1012,Z2135,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z444,(R Z4144 u60 60),Z444,Z444⟩,Z1210,(R u101 Z2317 101),Z3645⟩,⟨Z606,Z1527,(R u121 Z2525 121),Z3854⟩,⟨Z811,(R u36 Z1819 36),(R (R Z2803 u120 120) u126 126),Z3953⟩⟩,⟨⟨⟨Z184,Z4059,Z184,Z184⟩,Z1051,(R Z2169 u122 122),Z3339⟩,⟨(R Z488 u66 66),(R u121 Z1271 121),(R u62 Z2349 62),Z3710⟩,⟨Z678,(R u63 Z1568 63),(R Z2591 u122 122),Z3885⟩,⟨Z880,(R u101 Z1892 101),(R u56 (R Z2882 u54 54) 56),Z3973⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4085,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1103,Z2224,Z3439⟩,⟨Z538,Z1346,Z2389,Z3758⟩,⟨Z728,(R u128 Z1636 128),Z2645,(R Z3910 u32 32)⟩,⟨Z926,(R u101 Z1941 101),(R u121 Z2940 121),Z3993⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4118,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1167 71),Z2261,Z3531⟩,⟨Z571,(R Z1470 u61 61),(R Z2458 u64 64),Z3789⟩,⟨Z771,(R u36 Z1724 36),Z2688,Z3930⟩,⟨Z967,(R u56 (R u36 Z2030 36) 56),(R u121 Z3039 121),(R Z4017 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4043,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1020 u92 92),(R Z2142 u58 58),(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z458,Z4153,Z458,Z458⟩,Z1222,Z2330,Z3654⟩,⟨Z631,Z1532,(R (R Z2562 u54 54) u58 58),Z3873⟩,⟨(R u65 Z843 65),(R u36 Z1841 36),(R u63 (R u56 Z2808 56) 63),Z3960⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z4066 u32 32),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1060,Z2194,Z3382⟩,⟨Z499,(R u121 Z1279 121),Z2366,Z3716⟩,⟨Z700,(R Z1574 u32 32),Z2606,Z3897⟩,⟨Z894,(R u101 Z1899 101),(R u57 Z2920 57),Z3980⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4089,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1121,Z2230,Z3477⟩,⟨Z546,Z1365,(R u63 Z2401 63),Z3762⟩,⟨(R u71 Z740 71),(R Z1653 u92 92),(R u36 Z2650 36),Z3918⟩,⟨Z943,(R u37 (R u7 Z1973 7) 37),(R u121 Z2944 121),Z4000⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4122,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1174 71),(R Z2271 u100 100),Z3575⟩,⟨Z577,Z1494,(R u128 Z2464 128),Z3806⟩,⟨Z787,Z1729,Z2700,Z3940⟩,⟨Z981,(R u57 Z2067 57),(R u128 Z3084 128),(R Z4021 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4027 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,Z995,(R u121 Z2093 121),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨(R u65 Z418 65),Z4133,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u56 Z1186 56),(R Z2299 u61 61),Z3591⟩,⟨(R Z595 u92 92),Z1499,(R u57 Z2493 57),Z3828⟩,⟨Z800,(R (R Z1760 u66 66) u100 100),(R u101 Z2740 101),(R Z3945 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4051,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1028,Z2156,Z3321⟩,⟨Z473,(R u57 Z1250 57),Z2340,Z3665⟩,⟨(R Z651 u69 69),Z1543,Z2570,Z3878⟩,⟨Z859,(R u37 Z1879 37),(R u63 Z2824 63),(R Z3965 u32 32)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4072 u32 32),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1075 u69 69),Z2217,Z3390⟩,⟨Z522,Z1331,(R Z2378 u126 126),Z3724⟩,⟨(R u7 Z710 7),Z1585,Z2619,Z3902⟩,⟨Z903,(R Z1931 u54 54),(R u57 Z2928 57),Z3985⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4094,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1128,(R u36 Z2241 36),Z3510⟩,⟨Z557,(R Z1389 u92 92),Z2435,Z3778⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1678 1) 37),(R u56 (R u36 Z2659 36) 56),Z3923⟩,⟨Z952,(R u101 (R u71 Z2000 71) 101),(R u63 (R u57 Z3012 57) 63),Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4034,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1000,(R u121 Z2106 121),(R u62 (R (R (R Z3183 u54 54) u58 58) u61 61) 62)⟩,⟨⟨Z436,Z4140,Z436,Z436⟩,(R u56 Z1198 56),(R u101 Z2311 101),Z3613⟩,⟨Z599,(R u62 Z1510 62),(R u121 Z2516 121),Z3832⟩,⟨Z804,Z1791,Z2798,Z3950⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4056,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1046 u5 5),(R Z2166 u122 122),Z3328⟩,⟨Z482,(R u121 Z1265 121),(R u62 Z2345 62),Z3677⟩,⟨Z664,Z1564,Z2586,Z3882⟩,⟨Z871,(R u101 Z1889 101),(R u56 Z2869 56),Z3970⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4082,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1098 u54 54),Z2221,Z3434⟩,⟨Z529,(R Z1339 u122 122),Z2383,Z3754⟩,⟨(R u7 Z720 7),(R Z1604 u127 127),Z2642,Z3907⟩,⟨Z917,(R u101 Z1938 101),(R u121 Z2937 121),Z3990⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4115,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1148 7),Z2255,Z3519⟩,⟨Z567,Z1402,Z2444,Z3784⟩,⟨Z759,(R u101 (R u65 Z1704 65) 101),Z2675,Z3927⟩,⟨Z961,(R u56 Z2027 56),(R u121 Z3027 121),Z4011⟩⟩⟩,⟨⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R Z1017 u92 92),(R Z2138 u58 58),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z451,Z4147,Z451,Z451⟩,Z1213,(R u101 Z2320 101),Z3651⟩,⟨Z609,Z1528,(R u121 Z2529 121),Z3861⟩,⟨(R u1 Z827 1),(R u36 Z1821 36),(R (R Z2805 u120 120) u126 126),Z3954⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4060,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1054,Z2170,Z3372⟩,⟨Z493,(R u121 Z1274 121),Z2356,Z3712⟩,⟨Z679,(R u63 Z1569 63),(R Z2592 u122 122),Z3886⟩,⟨Z883,(R u101 Z1895 101),(R (R u56 (R Z2883 u54 54) 56) u64 64),Z3974⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4086,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1109,(R u36 Z2225 36),Z3458⟩,⟨Z540,Z1362,(R u63 Z2392 63),Z3759⟩,⟨(R u71 Z733 71),(R u128 Z1641 128),Z2646,Z3912⟩,⟨Z932,Z1958,(R u121 Z2941 121),Z3994⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4119,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1169 71),Z2262,Z3534⟩,⟨Z572,(R Z1471 u61 61),(R Z2459 u64 64),Z3791⟩,⟨Z773,(R u36 Z1726 36),(R (R Z2694 u100 100) u120 120),(R Z3933 u60 60)⟩,⟨Z970,(R u56 Z2031 56),(R u121 Z3040 121),(R Z4018 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4044,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1021 u92 92),(R Z2143 u58 58),(R u128 Z3309 128)⟩,⟨⟨Z467,(R Z4155 u60 60),Z467,Z467⟩,Z1225,(R u62 Z2332 62),Z3656⟩,⟨Z635,Z1534,(R (R Z2563 u54 54) u58 58),Z3874⟩,⟨(R u65 Z845 65),(R u36 Z1842 36),(R u63 (R u56 Z2811 56) 63),Z3961⟩⟩,⟨⟨⟨Z247,(R Z4068 u32 32),Z247,Z247⟩,Z1062,Z2195,Z3384⟩,⟨Z503,(R u121 Z1280 121),Z2368,Z3718⟩,⟨Z701,Z1580,Z2613,Z3898⟩,⟨Z895,(R u101 (R Z1904 u69 69) 101),(R u57 Z2921 57),(R Z3981 u26 26)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4090,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1123,(R u36 Z2232 36),Z3501⟩,⟨Z547,Z1366,Z2404,Z3763⟩,⟨(R u71 Z742 71),Z1659,Z2651,Z3919⟩,⟨Z944,(R u37 (R u7 Z1974 7) 37),(R (R u121 Z2945 121) u122 122),Z4001⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4123,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1175 71),(R Z2275 u100 100),Z3577⟩,⟨Z579,Z1495,(R u128 Z2477 128),Z3809⟩,⟨Z790,Z1731,(R (R Z2722 u54 54) u61 61),Z3941⟩,⟨Z982,(R u57 Z2070 57),(R u128 Z3095 128),(R Z4023 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z4028 u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,Z996,(R u121 Z2096 121),(R (R u62 (R (R (R Z3179 u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4134,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u56 Z1189 56),(R u101 Z2304 101),Z3596⟩,⟨(R Z596 u92 92),Z1500,(R u57 Z2497 57),Z3829⟩,⟨Z801,(R (R Z1761 u66 66) u100 100),(R u101 Z2746 101),Z3946⟩⟩,⟨⟨⟨Z141,Z4052,Z141,Z141⟩,Z1030,Z2158,Z3322⟩,⟨Z476,(R u57 Z1251 57),(R u62 Z2341 62),Z3668⟩,⟨Z652,(R Z1550 u126 126),Z2579,Z3879⟩,⟨Z864,(R u37 Z1880 37),(R (R Z2853 u120 120) u127 127),Z3966⟩⟩,⟨⟨⟨Z287,(R Z4073 u32 32),Z287,Z287⟩,Z1076,Z2218,Z3427⟩,⟨Z523,(R (R Z1336 u92 92) u122 122),(R Z2379 u126 126),Z3733⟩,⟨(R u7 Z713 7),Z1590,Z2624,(R Z3903 u26 26)⟩,⟨Z905,(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u61 61),Z3986⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4097 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1137 7),Z2250,Z3512⟩,⟨Z558,(R Z1390 u92 92),Z2436,Z3780⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1692 65) 101),(R u56 Z2660 56),Z3924⟩,⟨Z954,Z2011,(R u57 Z3013 57),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4035 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1002,Z2112,(R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64)⟩,⟨⟨Z440,Z4141,Z440,Z440⟩,(R u56 Z1201 56),(R u101 Z2313 101),Z3620⟩,⟨Z602,(R u62 Z1520 62),(R u121 Z2519 121),Z3833⟩,⟨Z806,(R Z1813 u100 100),(R (R Z2800 u120 120) u126 126),Z3951⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4057,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1049 u5 5),(R Z2167 u122 122),Z3333⟩,⟨Z485,(R u121 Z1268 121),(R u62 Z2346 62),Z3707⟩,⟨Z665,Z1565,(R Z2588 u122 122),Z3883⟩,⟨Z876,(R u101 Z1890 101),(R (R u56 (R Z2880 u54 54) 56) u64 64),Z3971⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4083,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1099 u54 54),Z2222,Z3436⟩,⟨Z531,(R (R Z1340 u92 92) u122 122),(R u63 Z2385 63),Z3756⟩,⟨(R u7 Z722 7),(R Z1605 u127 127),Z2643,Z3908⟩,⟨Z919,(R u101 Z1939 101),(R u121 Z2938 121),Z3991⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4116,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1158 71),Z2256,Z3524⟩,⟨Z569,Z1447,Z2450,Z3786⟩,⟨Z765,Z1712,Z2677,Z3928⟩,⟨Z964,(R u56 (R u36 Z2028 36) 56),(R u121 Z3028 121),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4041,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1018 u92 92),(R Z2140 u58 58),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z453,Z4148,Z453,Z453⟩,Z1219,(R u101 Z2322 101),Z3652⟩,⟨Z618,Z1529,(R u121 Z2532 121),Z3866⟩,⟨Z833,(R u36 Z1839 36),Z2806,Z3955⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4062 u60 60),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1056,Z2191,Z3373⟩,⟨Z496,(R u121 Z1276 121),Z2359,Z3713⟩,⟨Z680,(R u63 Z1571 63),(R Z2593 u122 122),Z3895⟩,⟨Z891,(R u101 Z1896 101),(R (R u56 Z2884 56) u64 64),Z3975⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4087,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1111,Z2227,Z3467⟩,⟨Z541,Z1363,(R u63 Z2394 63),Z3760⟩,⟨(R u71 Z736 71),(R u128 Z1642 128),Z2647,Z3913⟩,⟨Z935,(R u37 (R u7 Z1962 7) 37),(R u121 Z2942 121),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4120,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1171 71),Z2265,Z3572⟩,⟨Z573,Z1477,(R Z2460 u64 64),Z3792⟩,⟨Z776,(R u36 Z1727 36),(R (R Z2696 u100 100) u120 120),(R Z3934 u60 60)⟩,⟨Z971,(R (R Z2058 u100 100) u120 120),(R u121 Z3041 121),(R (R Z4019 u26 26) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4045,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1022 u92 92),Z2145,(R u128 (R (R (R Z3311 u120 120) u126 126) u127 127) 128)⟩,⟨⟨Z469,(R Z4159 u60 60),Z469,Z469⟩,(R Z1231 u120 120),Z2333,Z3658⟩,⟨Z644,Z1537,(R Z2565 u58 58),Z3875⟩,⟨(R u65 Z847 65),(R u36 Z1843 36),(R u56 Z2813 56),(R Z3962 u26 26)⟩⟩,⟨⟨⟨Z261,(R Z4069 u32 32),Z261,Z261⟩,Z1067,Z2200,Z3385⟩,⟨Z505,Z1319,Z2370,Z3719⟩,⟨Z702,Z1581,Z2615,Z3899⟩,⟨Z897,Z1905,(R u57 Z2922 57),Z3982⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4091,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1124,(R u36 Z2234 36),Z3505⟩,⟨Z549,Z1367,Z2409,Z3764⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),(R u56 (R u36 Z2653 36) 56),Z3920⟩,⟨Z945,(R u101 (R u71 Z1988 71) 101),Z2999,(R Z4002 u32 32)⟩⟩,⟨⟨⟨Z386,(R Z4126 u60 60),Z386,Z386⟩,Z1177,Z2276,Z3578⟩,⟨Z581,Z1496,Z2483,Z3823⟩,⟨Z794,Z1732,(R u101 Z2729 101),(R Z3942 u26 26)⟩,⟨Z992,(R u57 Z2074 57),(R (R Z3102 u92 92) u122 122),(R Z4024 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
