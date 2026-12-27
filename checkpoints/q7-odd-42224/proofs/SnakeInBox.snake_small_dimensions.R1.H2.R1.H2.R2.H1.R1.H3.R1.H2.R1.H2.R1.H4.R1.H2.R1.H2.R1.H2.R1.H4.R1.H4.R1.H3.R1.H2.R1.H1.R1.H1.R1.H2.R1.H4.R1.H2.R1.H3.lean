import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2479176 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13422362682) (lf 286739) (lf 286739)) (lf 468400752277372936) (lf 102157552558725185994768402) (lf 2023603)) (node (node (lf 647215) (lf 123159530176596) (lf 647215) (lf 647215)) (lf 106114751783085) (lf 53332555702301) (lf 16980517089)) (node (lf 100615985504407) (lf 69823350956087) (lf 130307497681093) (lf 3244383)) (node (lf 106113677910169) (lf 114912455614601) (lf 62129722662957) (lf 100066027552796))) (node (node (node (lf 4630683653) (lf 116561118134336) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034107016) (lf 990909030104334484) (lf 8523800679)) (node (node (lf 10805715085) (lf 139653010145376) (lf 10805715085) (lf 10805715085)) (lf 483379) (lf 121510330736797) (lf 3178761)) (node (lf 6789122479188201341064) (lf 1581121) (lf 9076870068535266394310) (lf 11543830572)) (node (lf 15235063971) (lf 1794253) (lf 139104127590573) (lf 11274764328))) (node (node (node (lf 1368199) (lf 15301640259) (lf 1368199) (lf 1368199)) (lf 8707655931444491223180) (lf 712789) (lf 8389615707)) (node (lf 12013756563) (lf 531454995955236886) (lf 123710025195679) (lf 3244315)) (node (lf 121506572230805) (lf 1630403) (lf 57731273269289) (lf 14362402902)) (node (lf 125905692565667) (lf 14832738501) (lf 9372026984762366017742) (lf 105564659515436))) (node (node (node (lf 110512261243017) (lf 139651399532616) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 6376104027) (lf 2089087)) (node (lf 117108525670547) (lf 4501284809600976371738) (lf 7181475939) (lf 3227973)) (node (lf 10805829783) (lf 125908377182341) (lf 132506789388457) (lf 105563317338136)) (node (lf 88859811084653856798556166) (lf 62128917192781) (lf 974947) (lf 12214362166)))) (node (node (node (node (lf 1335429) (lf 14362001466) (lf 1335429) (lf 1335429)) (lf 128104447402149) (lf 14698602707) (lf 1859795)) (node (node (lf 1433745) (lf 138552693194836) (lf 1433745) (lf 1433745)) (lf 106114751766697) (lf 139103322218715) (lf 139654890127584)) (node (lf 118209782145171) (lf 69823216705591) (lf 9003074085041039229092) (lf 3342691)) (node (lf 106113677893777) (lf 1044949476249747652) (lf 68726792429645) (lf 109961632350236))) (node (node (node (lf 13221568645) (lf 126456722931776) (lf 13221568645) (lf 13221568645)) (lf 129204361732267) (lf 1098999269653250196) (lf 7986667575)) (node (node (lf 11879587985) (lf 139653278580836) (lf 11879587985) (lf 11879587985)) (lf 3691405331) (lf 9298167940976811344028) (lf 3162383)) (node (lf 828750302635278472) (lf 12953575601) (lf 9076870068535266164902) (lf 1105978)) (node (lf 2751766563) (lf 1794243) (lf 8855504637150434525356) (lf 11274936360))) (node (node (node (lf 22541666164741) (lf 16912449603) (lf 22541666164741) (lf 22541666164741)) (lf 1433647) (lf 712729) (lf 8523833403)) (node (lf 1677893651) (lf 105015642742935) (lf 140202699612319) (lf 3326241)) (node (lf 990879889489084564) (lf 55531042054213) (lf 7047258185) (lf 15301927012)) (node (lf 125905692565637) (lf 14832738445) (lf 62129856946225) (lf 11543371820))) (node (node (node (lf 95117487743109) (lf 14362992726) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 14832853203) (lf 572024230804963390)) (node (lf 117108525670533) (lf 1024059) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 14966579355) (lf 56630687899719) (lf 1080992019110232232) (lf 10201194520)) (node (lf 100617059377319) (lf 123709085556937) (lf 1007667) (lf 13893025846)))) (node (node (node (node (lf 1335443) (lf 16107044922) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 6241820693) (lf 16980549861)) (node (node (lf 927837191354318982) (lf 126458199326806) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607917) (lf 139103053766813) (lf 3195139)) (node (lf 7896026205551422750854) (lf 69823216672799) (lf 9003074085041038983332) (lf 3187075)) (node (lf 123708011454617) (lf 1044949476249747592) (lf 130307900350637) (lf 117658213859356))) (node (node (node (lf 13221798021) (lf 13423370312) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 52232641372183) (lf 16577781975)) (node (node (lf 1812127763) (lf 138554572243056) (lf 1812127763) (lf 1812127763)) (lf 12282388627) (lf 1826911) (lf 3293455)) (node (lf 87421711769747) (lf 12953460897) (lf 7047274597) (lf 1105987)) (node (lf 55528357437477) (lf 1679437) (lf 69826572574823) (lf 123156577386536))) (node (node (node (lf 79791760533807327459983364) (lf 13422420040) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449468967) (lf 696393) (lf 17114816747)) (node (lf 1677893637) (lf 9076626847213796245654) (lf 1843297) (lf 3326247)) (node (lf 2214846487) (lf 97926090784102505085681668) (lf 62129453998121) (lf 16912539772)) (node (lf 1026915284316102788) (lf 647239) (lf 508966138500743216) (lf 123156845821996))) (node (node (node (lf 112711552966797) (lf 15436734566) (lf 112711552966797) (lf 112711552966797)) (lf 62125695672361) (lf 16846119067) (lf 17114718399)) (node (lf 30238247673875) (lf 368669) (lf 15772475619) (lf 3260747)) (node (lf 8191210140627843104918) (lf 8486430125394151096454) (lf 16846282987) (lf 123155503644696)) (node (lf 127005875364007) (lf 8855446076609906966728) (lf 2023669) (lf 125356540198966)))) (node (node (node (node (lf 1409359877) (lf 13087801408) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123428) (lf 121510330785989) (lf 1040503)) (node (node (lf 5435957257) (lf 125359358771296) (lf 5435957257) (lf 5435957257)) (lf 132503030800529) (lf 139103322218701) (lf 3285391)) (node (lf 88520954929301) (lf 140200686117047) (lf 4353900032388126785574) (lf 10469212167)) (node (lf 2886000675) (lf 876623) (lf 132507057823917) (lf 131951865233436))) (node (node (node (lf 319495) (lf 14362001475) (lf 319495) (lf 319495)) (lf 130304007577765) (lf 1108003719927611542) (lf 974953)) (node (lf 14161191059) (lf 1499191) (lf 69825364451415) (lf 3227927)) (node (lf 119857371898002) (lf 581699) (lf 62129454243913) (lf 1105999)) (node (lf 6778363941) (lf 7315628109) (lf 132507192090855) (lf 138549740404776))) (node (node (node (lf 110512261111941) (lf 125357748158536) (lf 110512261111941) (lf 110512261111941)) (lf 12819243183) (lf 6510157849) (lf 16980599021)) (node (lf 5704425477) (lf 106115288719513) (lf 15101305041) (lf 3178801)) (node (lf 4228112407) (lf 125908377215173) (lf 128108608659625) (lf 92369177608216)) (node (lf 30239724216359) (lf 1695943) (lf 16175177937) (lf 138550008840236))) (node (node (node (lf 385041) (lf 16913129596) (lf 385041) (lf 385041)) (lf 62125695639569) (lf 68725987057755) (lf 17114833089)) (node (lf 47832447049751) (lf 35738356244535) (lf 486445941139456068) (lf 3227987)) (node (lf 87046200935750735069642768) (lf 44535120453641) (lf 62129722712109) (lf 138548666662936)) (node (lf 1384489) (lf 1728595) (lf 2007219) (lf 139650191573046))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 647226) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 468400752277356552) (lf 14430150867) (lf 2056419)) (node (node (lf 9961593105864873607174) (lf 125358553464916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849709) (lf 68725718556749) (lf 16980517057)) (node (lf 118208171548823) (lf 69823350956079) (lf 134706081112293) (lf 3318163)) (node (lf 88521223381137) (lf 128106595147913) (lf 68727060930637) (lf 10469457948))) (node (node (node (lf 2508919334607006007301) (lf 117660629778496) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1400875) (lf 1098999269653364884) (lf 8523800663)) (node (node (lf 10805715081) (lf 126459138850916) (lf 10805715081) (lf 10805715081)) (lf 417827) (lf 139103053717661) (lf 3211529)) (node (lf 720660063086346376) (lf 4362592305) (lf 9076870068535266394278) (lf 12214255623)) (node (lf 11476983971) (lf 1925325) (lf 130307497500845) (lf 105564391079976))) (node (node (node (lf 1630343) (lf 15302418532) (lf 1630343) (lf 1630343)) (lf 1062946280693907596) (lf 6510272585) (lf 8389615675)) (node (lf 14161240211) (lf 531458844581478422) (lf 140202833862871) (lf 3178785)) (node (lf 121506572230797) (lf 1728707) (lf 7584161893) (lf 15033171975)) (node (lf 95119098552453) (lf 15906480325) (lf 9372026984762365821102) (lf 11543273516))) (node (node (node (lf 6198790635083801870468) (lf 14227767375) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452263) (lf 6376087579) (lf 69826438225983)) (node (lf 86321931657349) (lf 532539) (lf 6778806307) (lf 3211591)) (node (lf 12819112095) (lf 7822338331541218279556) (lf 128108474212521) (lf 10201096216)) (node (lf 88859811120685952352403462) (lf 62128917192777) (lf 974931) (lf 13087719478)))) (node (node (node (node (lf 1597573) (lf 15033172026) (lf 1597573) (lf 1597573)) (lf 97318121824393) (lf 14430134419) (lf 1859763)) (node (node (lf 1302663) (lf 139652204838996) (lf 1302663) (lf 1302663)) (lf 97318390276241) (lf 123709890977949) (lf 139654084690112)) (node (lf 118209782210711) (lf 69823216705583) (lf 8707908163813707907236) (lf 3211631)) (node (lf 123708011454621) (lf 936859236700815496) (lf 132507057873125) (lf 10469629980))) (node (node (node (lf 13221601413) (lf 131954281152576) (lf 13221601413) (lf 13221601413)) (lf 129204227498147) (lf 1761367) (lf 17114783975)) (node (node (lf 7674638256168252833928) (lf 131956831289446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959840803) (lf 9298167940976811278492) (lf 3211535)) (node (lf 828750302635262088) (lf 12953575585) (lf 9076870067985174806694) (lf 12885426183)) (node (lf 55528088969251) (lf 1925315) (lf 1957999) (lf 13892911144))) (node (node (node (lf 22541666230281) (lf 16913031292) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 6510256201) (lf 17114833147)) (node (lf 1946329107) (lf 7010591510958326464662) (lf 9371954918371161129118) (lf 3211559)) (node (lf 990879889489084556) (lf 55530236715013) (lf 7047258153) (lf 15436144742)) (node (lf 774711505958748292) (lf 15906480269) (lf 508967238281003088) (lf 13892943916))) (node (node (node (lf 95118293082253) (lf 15034081376) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688749) (lf 14832853147) (lf 572024230268092478)) (node (lf 702645114753925252) (lf 532525) (lf 15504023779) (lf 3162443)) (node (lf 12819095703) (lf 98530627489893313900199942) (lf 16040960235) (lf 13892780056)) (node (lf 127005338443943) (lf 132506252353737) (lf 811091) (lf 116560447045686)))) (node (node (node (node (lf 1597587) (lf 16912449594) (lf 1597587) (lf 1597587)) (lf 128105521160357) (lf 5704818709) (lf 16980549845)) (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 123709890928845) (lf 3227907)) (node (lf 1253401) (lf 96111964126363120197550110) (lf 1892455) (lf 3219847)) (node (lf 8265006124671624741008) (lf 1044949476249731208) (lf 139104127639725) (lf 123155772080156))) (node (node (node (lf 1105927) (lf 647235) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 1108007568553951430) (lf 16577781943)) (node (node (lf 5570224147) (lf 139654083887216) (lf 5570224147) (lf 5570224147)) (lf 417813) (lf 69825498701915) (lf 3326223)) (node (lf 120407194837147) (lf 869299194036617376) (lf 57731273498697) (lf 1597575)) (node (lf 2751766533) (lf 5436448837) (lf 62129856897071) (lf 125355600674856))) (node (node (node (lf 92918464454789) (lf 116561655005256) (lf 92918464454789) (lf 92918464454789)) (lf 7449600047) (lf 5704851481) (lf 17114816731)) (node (lf 5704458261) (lf 9076653869361651826838) (lf 436900847076114464) (lf 3195179)) (node (lf 4228128799) (lf 117111747322053) (lf 7047028777) (lf 17046683655)) (node (lf 1368103) (lf 778319) (lf 16175194349) (lf 125355869110316))) (node (node (node (lf 918820095555379332) (lf 16107044943) (lf 918820095555379332) (lf 918820095555379332)) (lf 62125695672337) (lf 9224371956933029675162) (lf 140204578824415)) (node (lf 30238650343447) (lf 1024045) (lf 15504007331) (lf 3342667)) (node (lf 53330676293663) (lf 8486466157489704943750) (lf 9224444023324234498218) (lf 125354526933016)) (node (lf 6715398561535624495238) (lf 8855378520966094717072) (lf 2056437) (lf 126456051843126)))) (node (node (node (node (lf 2483101701) (lf 109964048269376) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 121510330785941) (lf 974951)) (node (node (lf 5436088337) (lf 126458870415456) (lf 5436088337) (lf 5436088337)) (lf 8855301943827497287824) (lf 123709890863261) (lf 3293443)) (node (lf 101715094462613) (lf 140200686117039) (lf 4353927054535982366758) (lf 10470088732)) (node (lf 11208532131) (lf 12175328519692063703106) (lf 139104396091565) (lf 138548935098396))) (node (node (node (lf 581639) (lf 14362894422) (lf 581639) (lf 581639)) (lf 130303739076749) (lf 1108007568553853078) (lf 2056315)) (node (lf 10403111059) (lf 279253416822489110) (lf 69825364418591) (lf 3277079)) (node (lf 1286173) (lf 680003) (lf 62129454243881) (lf 1695879)) (node (lf 6778298373) (lf 14027432133) (lf 132507192058031) (lf 139649252048936))) (node (node (node (lf 92919001391241) (lf 126457259802696) (lf 92919001391241) (lf 92919001391241)) (lf 16040468655) (lf 794649) (lf 16980599005)) (node (lf 83418980732527781374738436) (lf 101717107875993) (lf 1013431976714698912) (lf 3277119)) (node (lf 6375596055) (lf 117111478853765) (lf 132506789404841) (lf 94568200896536)) (node (lf 56628540153895) (lf 1827023) (lf 16175145137) (lf 139649520484396))) (node (node (node (lf 647185) (lf 17046683727) (lf 647185) (lf 647185)) (lf 62126769446929) (lf 68725718605909) (lf 17114734817)) (node (lf 84023517438318590189256710) (lf 69823350956091) (lf 486445941139456036) (lf 3277139)) (node (lf 88521357631641) (lf 44535120437257) (lf 68726792478821) (lf 139648178307096)) (node (lf 26940786647049) (lf 5839167571) (lf 2056439) (lf 12885426234))))) (node (node (node (node (node (lf 1106053) (lf 1695802) (lf 1106053) (lf 1106053)) (lf 97318121824421) (lf 14698586323) (lf 2056403)) (node (node (lf 1187975) (lf 126458065109076) (lf 1187975) (lf 1187975)) (lf 106114751783081) (lf 105180088500219139439820828) (lf 16980385985)) (node (lf 118209782161559) (lf 69823350956063) (lf 128108474179749) (lf 3342687)) (node (lf 106113677893785) (lf 128107132035269) (lf 68727060930605) (lf 105563585773596))) (node (node (node (lf 10000343173) (lf 123158187999296) (lf 10000343173) (lf 10000343173)) (lf 10994736874783114616866) (lf 1098995421161226388) (lf 8523800631)) (node (node (lf 11879456905) (lf 131956697071716) (lf 11879456905) (lf 11879456905)) (lf 417811) (lf 139103053652125) (lf 3227913)) (node (lf 828750302635278484) (lf 35738289045536) (lf 8781695141208057757862) (lf 12214919222)) (node (lf 8338730055520019054755) (lf 1794255) (lf 139104127393965) (lf 13087604776))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (lf 1062944631225090188) (lf 794711) (lf 8523833451)) (node (lf 7748434236364146507923) (lf 105015642841239) (lf 123710025162911) (lf 3211553)) (node (lf 121506572181645) (lf 1859779) (lf 62129454227529) (lf 15033491552)) (node (lf 125905692598437) (lf 13758931085) (lf 9372026984762097385646) (lf 13087637548))) (node (node (node (lf 7379454313395251101828) (lf 14228774996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040583343) (lf 4501428942933745877018) (lf 572024230805094494)) (node (lf 117108525703317) (lf 483373) (lf 7181492323) (lf 3227975)) (node (lf 10671579287) (lf 8412634141899923931268) (lf 132506789159081) (lf 13087473688)) (node (lf 100616656707747) (lf 62128917192721) (lf 974899) (lf 109963377180726)))) (node (node (node (node (lf 1204359) (lf 15301640250) (lf 1204359) (lf 1204359)) (lf 101716168335497) (lf 1744981) (lf 1728691)) (node (node (lf 1433735) (lf 123159664394326) (lf 1433735) (lf 1433735)) (lf 132503030833321) (lf 139103053766869) (lf 3162371)) (node (lf 6715326495144419672198) (lf 69823216705567) (lf 9003056068993060733092) (lf 3285391)) (node (lf 106113677861009) (lf 8560226109437932765320) (lf 132507057873069) (lf 13892812828))) (node (node (node (lf 11074183301) (lf 138551351017536) (lf 11074183301) (lf 11074183301)) (lf 128654538801323) (lf 6376054855) (lf 17114783959)) (node (node (lf 1204243) (lf 138553901154406) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 9298154428528259072156) (lf 3244303)) (node (lf 1269787) (lf 12953526449) (lf 1908841) (lf 12886007872)) (node (lf 6778298403) (lf 1925339) (lf 62129856929895) (lf 116559507521576))) (node (node (node (lf 40134926016521) (lf 17046683715) (lf 40134926016521) (lf 40134926016521)) (lf 4228259887) (lf 794709) (lf 16980599019)) (node (lf 5704425491) (lf 9076653869361651925158) (lf 9371954918370892693662) (lf 3227943)) (node (lf 990878240020267148) (lf 55531042086981) (lf 7584161865) (lf 16107233392)) (node (lf 1026915284316102818) (lf 8707854109071898083468) (lf 508967238281003056) (lf 116559775957036))) (node (node (node (lf 95118293049477) (lf 15301640271) (lf 95118293049477) (lf 95118293049477)) (lf 62125695688745) (lf 14967070875) (lf 572022031244836926)) (node (lf 954848892909928580) (lf 532509) (lf 15772459235) (lf 3195211)) (node (lf 14966579351) (lf 127008023060679) (lf 15906726115) (lf 116558433779736)) (node (lf 127005875314855) (lf 123709085524113) (lf 811059) (lf 117659958689846)))) (node (node (node (node (lf 1597603) (lf 17046683706) (lf 1597603) (lf 1597603)) (lf 128104447385737) (lf 51132995510293) (lf 16443547861)) (node (node (lf 2214731785) (lf 138552827412566) (lf 2214731785) (lf 2214731785)) (lf 106114751733905) (lf 139103322218709) (lf 3252619)) (node (lf 13745439023113) (lf 106115691372719) (lf 4353927054535982596166) (lf 10200743943)) (node (lf 1335331) (lf 647245) (lf 139104396091621) (lf 125354795368476))) (node (node (node (lf 73735) (lf 1597519) (lf 73735) (lf 73735)) (lf 97318390292645) (lf 999917328870719638) (lf 16577650871)) (node (node (lf 10134659219) (lf 139654889193596) (lf 10134659219) (lf 10134659219)) (lf 303125) (lf 69825498701911) (lf 3178773)) (node (lf 120407060603027) (lf 1597507) (lf 57731273498665) (lf 13422878792)) (node (lf 6778331173) (lf 7315529805) (lf 69826572574767) (lf 126455112319016))) (node (node (node (lf 92919001325701) (lf 117661166649416) (lf 92919001325701) (lf 92919001325701)) (lf 11879702699) (lf 696345) (lf 2072701)) (node (lf 1946329093) (lf 9076653868811560468630) (lf 123710025212113) (lf 3244331)) (node (lf 6375612447) (lf 125907840344261) (lf 132506789404901) (lf 17046757502)) (node (lf 25841275035683) (lf 909391) (lf 16175194289) (lf 126455380754476))) (node (node (node (lf 918828891648401540) (lf 16107823216) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416572945) (lf 1810525) (lf 17114833137)) (node (lf 47832447000599) (lf 1024029) (lf 1876069) (lf 3244369)) (node (lf 53330676293657) (lf 1646665) (lf 1941613) (lf 126454038577176)) (node (lf 8486285992611741450374) (lf 8855446076609906966672) (lf 2007267) (lf 131953610063926)))) (node (node (node (node (lf 4630585349) (lf 12885549120) (lf 4630585349) (lf 4630585349)) (lf 8560118005452542083208) (lf 121510330671253) (lf 974935)) (node (node (lf 5436219409) (lf 131956428636256) (lf 5436219409) (lf 5436219409)) (lf 1466419) (lf 139103322218653) (lf 3326211)) (node (lf 88520954929289) (lf 140200686117023) (lf 4353927053985891008550) (lf 11275395112)) (node (lf 11476967587) (lf 1695949) (lf 132507057627309) (lf 139648446742556))) (node (node (node (lf 1122439) (lf 15033172035) (lf 1122439) (lf 1122439)) (lf 792728653582860428) (lf 9076798001593970114710) (lf 8523849851)) (node (lf 12013723795) (lf 531458844581576742) (lf 105784551419033653416149022) (lf 3326231)) (node (lf 1946378261) (lf 811075) (lf 7047274569) (lf 14228185172)) (node (lf 95119098552483) (lf 14832771277) (lf 140203773485287) (lf 100067101294636))) (node (node (node (lf 110511187435657) (lf 131954818023496) (lf 110511187435657) (lf 110511187435657)) (lf 11745452199) (lf 598041) (lf 16980484317)) (node (lf 86321931657363) (lf 106115288604825) (lf 1859683) (lf 3350935)) (node (lf 6375858207) (lf 125907571875973) (lf 128108608430249) (lf 100065759117336)) (node (lf 56628540203047) (lf 1958095) (lf 16174948529) (lf 12214288438))) (node (node (node (lf 385055) (lf 17047347326) (lf 385055) (lf 385055)) (lf 91880723694654925561987088) (lf 53332555767837) (lf 17114734785)) (node (lf 100615582834835) (lf 35738356211759) (lf 468429893160960036) (lf 3277149)) (node (lf 106113677910173) (lf 128106595147973) (lf 68727060930661) (lf 92369446043676)) (node (lf 468400752277372964) (lf 6107603027) (lf 2023651) (lf 548922))))) (node (node (node (node (node (lf 1204357) (lf 14227767354) (lf 1204357) (lf 1204357)) (lf 92919941079177) (lf 14295916691) (lf 2056371)) (node (node (lf 1302673) (lf 131955623329876) (lf 1302673) (lf 1302673)) (lf 132503030849705) (lf 123709890978005) (lf 16175079617)) (node (lf 100615985488019) (lf 34638576148511) (lf 9003074085041039229124) (lf 3228003)) (node (lf 123705863938201) (lf 114912455598217) (lf 62129722466349) (lf 13087506460))) (node (node (node (lf 11074084997) (lf 125357211287616) (lf 11074084997) (lf 11074084997)) (lf 96218878664867) (lf 9003002017000365523092) (lf 7986798647)) (node (node (lf 14026940553) (lf 138553766936676) (lf 14026940553) (lf 14026940553)) (lf 3959873587) (lf 9298167940976811344076) (lf 3326217)) (node (lf 828746454143238280) (lf 12953575609) (lf 9076843046387410583718) (lf 475143)) (node (lf 1351717) (lf 1925327) (lf 9298240007368016167116) (lf 109962437656616))) (node (node (node (lf 22541129293829) (lf 16107724912) (lf 22541129293829) (lf 22541129293829)) (lf 1062946280693858444) (lf 712777) (lf 8523833435)) (node (lf 1220629) (lf 100617327796375) (lf 140202699612375) (lf 3244321)) (node (lf 720662262378037388) (lf 1613893) (lf 62129454227497) (lf 15301640199)) (node (lf 125905424130181) (lf 15906611405) (lf 1974385) (lf 109962706092076))) (node (node (node (lf 1155085) (lf 14362001487) (lf 1155085) (lf 1155085)) (lf 8781505959783715651750) (lf 14967087323) (lf 572024230805094462)) (node (lf 117108257235077) (lf 483357) (lf 6913024035) (lf 3293511)) (node (lf 12819095707) (lf 1630279) (lf 1080992019110461640) (lf 109961363914776)) (node (lf 127004935774371) (lf 101553310987325458780586000) (lf 1007715) (lf 12214460470)))) (node (node (node (node (lf 1335431) (lf 15435874362) (lf 1335431) (lf 1335431)) (lf 97318121808009) (lf 46734814781461) (lf 9224480056518695862450)) (node (node (lf 1433759) (lf 125358687682646) (lf 1433759) (lf 1433759)) (lf 106114751766673) (lf 121510733455517) (lf 3187075)) (node (lf 7895918115861830975622) (lf 69823216672815) (lf 9003074083391570215076) (lf 3252619)) (node (lf 123705863905425) (lf 1044945627757707400) (lf 139104127639781) (lf 116558702215196))) (node (node (node (lf 13221666949) (lf 139650862661696) (lf 13221666949) (lf 13221666949)) (lf 128654538793122) (lf 6376054807) (lf 17114783927)) (node (node (lf 1543675923) (lf 139653412798566) (lf 1543675923) (lf 1543675923)) (lf 12282388643) (lf 9298167940976408625308) (lf 3260687)) (node (lf 10404368998033204142098) (lf 12953526433) (lf 62129454243941) (lf 1597447)) (node (lf 3020234789) (lf 1053962173398220994) (lf 69826572574827) (lf 117659019165736))) (node (node (node (lf 40134926082057) (lf 17047249022) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 6510256153) (lf 16980599003)) (node (lf 1946361877) (lf 9076653869361651925142) (lf 9371950412022486253726) (lf 3309863)) (node (lf 990879889489035404) (lf 55531042021381) (lf 7584161833) (lf 16912449543)) (node (lf 1026913085091496068) (lf 663631) (lf 508967238012370992) (lf 117659287601196))) (node (node (node (lf 112710479093893) (lf 15302516836) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446959) (lf 14698569883) (lf 17114718431)) (node (lf 1237015) (lf 1024065) (lf 15369789603) (lf 3244363)) (node (lf 14966841503) (lf 7896134315035445444742) (lf 15906726059) (lf 117657945423896)) (node (lf 127005875298467) (lf 132505178546321) (lf 549504032302579762) (lf 123157516910646)))) (node (node (node (node (lf 873787397950718084) (lf 12885450816) (lf 873787397950718084) (lf 873787397950718084)) (lf 6789194545579406164104) (lf 414377900465750036) (lf 2023543)) (node (node (lf 3288473609) (lf 139652339056726) (lf 3288473609) (lf 3288473609)) (lf 132504104607913) (lf 123709890928797) (lf 3260675)) (node (lf 1677910037) (lf 106115691372703) (lf 4353927054535982596134) (lf 10201653272)) (node (lf 2617548835) (lf 745551) (lf 132507057823949) (lf 126454307012636))) (node (node (node (lf 188423) (lf 14228676692) (lf 188423) (lf 188423)) (lf 95119232770189) (lf 1108007568553951382) (lf 1144050110474928310)) (node (lf 10403094675) (lf 3355738132) (lf 69825498701855) (lf 3211543)) (node (lf 120407194820755) (lf 565315) (lf 7584161895) (lf 647175)) (node (lf 55528088969221) (lf 6241755205) (lf 110621361574202983892762670) (lf 131952670539816))) (node (node (node (lf 110511187370117) (lf 123158724870216) (lf 110511187370117) (lf 110511187370117)) (lf 11879702695) (lf 794697) (lf 68727664902236)) (node (lf 5704491029) (lf 106115288719529) (lf 15101321437) (lf 3309867)) (node (lf 2080595991) (lf 112713432342661) (lf 128108608659657) (lf 85772107743256)) (node (lf 30239321546787) (lf 1712335) (lf 16175177961) (lf 131952938975276))) (node (node (node (lf 918828892453707908) (lf 16912449615) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446953) (lf 53332555817045) (lf 17114833121)) (node (lf 47832446984211) (lf 1564735) (lf 59930162520101) (lf 3342673)) (node (lf 53330676293649) (lf 40136939708425) (lf 62129722712165) (lf 131951596797976)) (node (lf 8486322024707295297670) (lf 8855446076609906933904) (lf 2007251) (lf 138550679928886)))) (node (node (node (node (lf 2483200005) (lf 13893107776) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123400) (lf 1098999269653364932) (lf 974903)) (node (node (lf 9731940489) (lf 138553498501216) (lf 9731940489) (lf 9731940489)) (lf 450611) (lf 139103053717709) (lf 3350935)) (node (lf 101715094462601) (lf 1144019320927797406) (lf 131407277777063) (lf 11543085063)) (node (lf 12013838499) (lf 1679555) (lf 139104127590605) (lf 94569274638376))) (node (node (node (lf 1237127) (lf 15033983072) (lf 1237127) (lf 1237127)) (lf 1062946280693907620) (lf 6510272597) (lf 8389615723)) (node (lf 14161207443) (lf 531458844581576726) (lf 123710025195735) (lf 3195163)) (node (lf 6241361941) (lf 1614019) (lf 7047274537) (lf 14362001415)) (node (lf 125905424130211) (lf 15906513101) (lf 140203773452463) (lf 11543199788))) (node (node (node (lf 110512261177481) (lf 138551887888456) (lf 110512261177481) (lf 110512261177481)) (lf 12819226795) (lf 1794139) (lf 1139548161054703836)) (node (lf 117108257235091) (lf 105565532782744) (lf 6913040483) (lf 3178821)) (node (lf 10805829787) (lf 125908377247941) (lf 132506789388489) (lf 10201022488)) (node (lf 88858040197222780681601030) (lf 1712209) (lf 1007735) (lf 105565330604086))) (node (node (node (lf 647199) (lf 117661971955796) (lf 647199) (lf 647199)) (lf 97318524526761) (lf 68725987057741) (lf 17114603713)) (node (lf 118207768879251) (lf 35738356211743) (lf 486445941139210276) (lf 3211615)) (node (lf 123705863954589) (lf 110514274869385) (lf 62129722662989) (lf 94568469331996)) (node (lf 468396903785332744) (lf 5704933395) (lf 2023635) (lf 1597498))))))
set_option maxRecDepth 524288 in
private def p2479176 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26fa48dc105059d2306325884f10fa258c40a864d0c0617cc4e888c113b62764417865913ce069c4f0891b1151279e15082b705ca031c06987db0ef6279603889e3830a053a4f0c1a7037206d43ed87bb00e20a2412349df8c3622ba4eec6030be6158c28449db8c96114443049d98c96275e171881493ab156428449d380e2053a4e8c64b0f3a192c4e7c2e710292736173879c9397034c15b49c98796053a4e3c11d042d271617287da8dfb079416646f18dfa1a661cd86990de1270e0388246938309740d1822e937f059409c49bd86ba14324ddc5e709f526e646d81c7043a142428683c300520d8a4dbc10505a126c6275863106da155c29348e38c4e238a4d7c559043124c601b80390581150629a81db03f907460ed854103fd073624689308013073400481d08db71abc38686da8d6b071c10e40db8006036c34687110d6926a60e481c1002d265e1af841e92631014213490b89d60d642ab850c91b718540e383610a1918e626284d5820610da1c9c7930a5a1e343c389a907261e441b6863109aa1e641f58389072216ec31c83af0b7316e427885208c730d4c1aa878f0f2a11542a5875700c21df22ddc4bf081210ca26ac63106da14b43c687870e36150c2a787950efa13ac29381e703d613543c784550eae01841c8838f07da0d740488017098a102c21944d5880623c430a8359083e13541c44393935214b43c3871b089211043ab878f07261e642a1854f0f2a1df4275861506b224c40e3850c872711043c784490eae26a431c87930a5a1e343c3871b07d626bc3ca854b0efa01841c9835306b626c42dd85f509e213cc46d801701be108a2ddc71b0f0e1e34220878f0f260fac224875700c20e4c1ad890b0cf61e744cb87810c660b6c47d8523043e0b442dd8299136b040404849978f261a1c3c28997060226d24cbc9970f2526d6334842f13670a7c15f490b83a607b43c0867b0d0e265c3ce87850602242c16149b18bfe18242038405002e0ebc0f385b90a4526be275861506b2141c2cb858b11b60ebc4d5c405083d26a63c9852d0f1a1e1c38d87970a6e14c43cc879507d626a43c8837308820e241ac878e93531e4c29b879907d614c43ca853f0efa14b43c687870e3626a43c784550eae01841c9835506ba26ac2fb86090812102c1d780170b1606fc28449ab8a5a1e4c1f5806107260d741aa87870f1a1c6c4d889ab0c221e6c34389ae936317f427784ed002e0ebc07f84bf086d26ae29689aa850f0a1c04849af85de1e124d5c9ab0b2a16643cd82f30efd26b631e8656935714240e2877f13560bcc3cd49ab8d021e4a4d4c4030c2a0d6420f88db134f162c4d2c4ed0a0d268e0f685269343039c21246eb80ae0d6c1c7468f8d1e1bac1cd499f820a0db421c499d89be13ea4cdc7130d2126661b9855d06dd265e340867b0f3618f43ce466d8ba619c42e1466b812e025419245df8cda177c3354995830a061c4124975851225d24c9c62506120afa4c8c7a3131f0b8c3d0498d850a0ccc130821e93170d6428349898b62172a4c3c6030cbd26161b6843c93071bb41cd498185c61d7a4bfc2e7100125f63ee82e50f7925ee3e0897985ca1fea4bbc309105d23ee15788fa92eb06f410b497381ca25c6251861312df100c211496d830e048a34fc69f0de525ae46887dc92d312d4334496785da0b8c3c149658c12108a4b1c64d0c9e0eba498c56312612586175895f85c61efa4aec31b063a02424adc21f033608824acc1e90121255e17582ef0fb1255614681c50441254e201862d087125462758506929f1684284494d8b2a14224a5c1ed043925261b68631087124c61ac8615126206fc00b894781be101c21249318c2a24c24a2c61506b214324a1c1e5055e0b424a0c017067e0d041c7493f8c3e24f614f82bc927707a449ac935062a24e630082d2926f079415782ca84b309640b1c163012124d618a82ca92670a140f4821e92630d6448a850c925f0a14048492d8b021742495c4050845245630a860909de2454212492986da149a35fc6b70e261afa493c581124b150c27f49238a8613f2490c92105120a3441549218f820a5c3eb46d3844a1b4c365491f838a158c10d491d81be049a369c7130da5246e1aa850e906f20dc00b491987d60e4248bc4df0a6213f248ac0df002d244e20380c492231ffc3948016921f19dc412490d832204a2485c42f0cd124261848668920f020c1cd86ab0e261bb2482c4950845240e2018438920313ac2ac852291ff059405d810c91fb12c433248fb8562005a47cc4a30cbd23de0ed851691eb126c24583ae91e7112442a48f1880610ca477c0df080e108a476c53f10b523ae31385170bda0b02474c06b048d1ace041869f0d65239e03580aa91cb068c0fb48e383b60af2461c627118523862cc850891bf0fec2f748dd848e090c0ce822e91b7121c24983ae91b3000c04186910e261aaa46bc0030d2b1a5434948d590360b8c40048d3891a127c1d748d1853e0ada467c00307361a4c38786ee919b0eb425648cb80061a7c34e48c990be231e17488008db31aa438886d8918b156c0f6821e87570eac00b48c383b6145c2f682bc9183124425283ae83bb07742d98516917f111422d876e917b21fc22288809177111422b885510fe22e61ac841e916f22dc4518537114922de2a185311155) (ReplayFast.packedGroup 6 0x31c0a48167063e097c11f81a7038a0ba434fc815102220342be8543135a105427f423b943a257416e844d095e1a1c0cb8655146201b403889db05ee08ec048816f02ce052406e869f05d21ffc368801703a625d211dc25f047e069c174896a832f1954518807113b60bdc2ba823b032e031c0a48167063e098410c821700c20ba440a8811100218f433385b1056a203c2a285591019065e4ed82f7032e02440b7869f042e074c17486d1927a1f7234fc06104930fcc26d419783f2276c17b824905d21f7440a87fd0e4e200c408829f11a20af431e8667135a065c2d785b108f6120c0f0839b0d3e1b42518c14b029e28940b380b7063e04e412f83a1075a0ea411e89a90b4d28960a5824302ce097c18f4a1d8112021c18f844d0cfe12ba12cc0a904b127f627781a493f717b427d496d89f60a4e2f682b685070a4c141809091cf017447346c18b4616441d74695825e000c34a86c089af031c52d406985e629540348a46894f18d408582ce823f0f1c1e4824280d3047c2538a1b05d201a20a0c105086901a6034832d031601a4140828f12da135c47a886f020205c40a0812492db0c5c17488f5900a2872034c18b00d20ccc16c814480d30ba4034886f88aa1d7a034c8050e5228d4206865500d21b262288800894f047c50d886f0d92297c14782810b8e195420684a7144a024451a817d14b20b64344862f02020b3c47d80e3024923363ac81b50ee51b2652f86c890df286c52f86c9052229a2364c11f1436195420684a7089a292452c8393020a265416c83330252017451a46c3895a19f453444ad85d22052254c5990a21047e08f8451118d126e07682be89170e6c34f86c887230e44041439388a2113442b43918d521c44361411f85e6286c528811f028b1154513411f94aa047c33f89da823f11d4529811f05120514147828114c219fc2208a6905d21e843948809102a153c0488103098a10d41b3836d0706203a0a2c8750fd21eac14f867f10fa18f432b857d10de05142208868828b0f641ed843501de0b040e981db136221c208fc48b028a195420684a914a60ccc16e867f09b2135c51f84410caa103425688cd0722126c31e829f09a211d432b82f50afa0e4c5188791023e1e5224dc2f50f390e4617a8798823f126c21a80ef023e0b041c881db0aae1e5a24dc36706da1e5c1c1c1db0b62146a0a2c655081a12a4245833309ae136433f8a5314c211040a2849b145a23d20a2c44105ba11d453482e907062054063814514b90e0e14f82e9102a1e84404863d0cae15d42be880d09da25b408f843513fa0e0c1bf850692db25b407782c103a6076c40789b1087711044044435886a17fc21d449b867e0d0c1a0883b0716047c21a448b8916195420684ad119a290a245c1130276126c24589fb0e661cec3928a41075e031c0a288d1034e091c2b7823c93f71954206806914c21104529847514d20a7c17b82e9100a1ffc404895d102a18f432b857d101a27ec52689b103a60af24fdc2dd0ac627ea534c2e91021299e318836d087512b61ce83a509590e061c0852481db03bc092406989520fb402e80ab00d601a4193890d025602d40764a6581de01140914a638c3e298236dc6db01051abe38686ae94c30ba43ee4a5f85d21ca252ec63d11a2195c0d38575048d296e0d388d093b718644ed4a59889a11543b84a57836a1f4a52ac2e90f7d294e3438a5185d2293e226880a949b0ba43ee87a1101e292e14f88e294931134220888c894f0e741d284a691cf0fbc4734a4785ea0ba43c14a4585ee285440a4a4385d20bd43ff88f50f05290601f803d0e3625b438b4a3f85ea1e0251ec1b51339103e2f5840f09f928ee07f84368a170714275850a9473041421b4959859e0b340808958895306140c884a8946f16ac333446988d2119c21949df8c32277a47ec5ab11f928d618b8315012128ce0dc81af0f6528c63d288f50ef923b647685530a7a1ed2476c8ed0f4d24be14a892e945f04140944a2d85d22012515c05b015523361d188cc94530ba43d04a2785d21d7a288c5110bea142a512c39f0752129a511c3e30ba128862af8506943f0b9440544af85d2202a254c4af074212a235ac0590d692876394809094370ba43fd4a1981de12c421b4a1780be087a4d1c5f10bea268a50ac63d0cd1284e0358183029d1a36388868d00051b8638786e09423018410f46a58e1e1a9249dc2d71275283e21c843b0812132a506c3c900e5282e176882e94130bbc41746f38de60e6a503c1b50a8e080a502c5750cbd280e14f82c0940317fc20f49ff8946108a106c2cf041a0b520b1c2d1059e09840b149fd8be217dc21b44298c1214aa210c4210bee10a24fdc061030a04ac4ad80e301ba005a4fcc061071d27de27284e7119d278602289e091b303cc07888d893eb06d446849e183a608024e2c1b5115118a607a8629057d1b661478281012109f613e86d90105258e325887d109e234c45488150542031c32c896305ce0b8c3ce882f13c20ada469c6590c9621f4326884f1182222c4698963102a1d5430286030be60d7c287842713ea26a44e249f581c227324f9c6ab010527c626f851482d305a409c49ef8b4a270a4f6c1ed059927ae1e2850e93d3155428449e782120b424edc61f0ff12766377839a93a3041421c45458692151427f49bf8176)) (q (ReplayFast.packedGroup 6 0x25a6324823a92cb0d1c27e495d869213f24acc5af0d61255631189688477188411d49338c4e076c29a84df0a31237e00588de922b12cc25b8906921b013c2a88202885310a421e46bf80161afa485c04b04f2080a47fc0150026002c38748fb8c4a076415e48f38b021512473c4b106ce10d236bc0030dae089235fc013002a1bba097c0b1025e1afc07d48e5802a004c38948df802a004c48848d9802a004c3814731802a1cc236dc1d90db522f623186948db7075c36d48bb8a1a14241e183629173189415e484f8c5616f4290484b82ca02ec08848478be6181421148458bea2592421c28905ba0cca41fc86b08b61daa418c83110d520ee38984490e1120de22d88a0906b1c8422d8712906311144344819903223cc3b34819888e11743b747ff8fc61dc422e88568fc7116c22b87668f8b10d421b863106e10fbe30a84ed0c1d02ae02e83ef01551e9630a88b8823f1e1c08f8243078a109a3c3c3c70786109a356c61913be07bc37d4699896612d437986990d5a232c3b2c4e30bdd1cf630a850e8e7717cc30284248e7317e430684268e671df40da87948a4b14942fe85288e63004c386472f805601ca00bc74d002d1c863a287868e371d443b247138e2e1cba388c7250e251c3e39687108e1b1cf441b47098e821c3a383c74b0e191c0e38d87088dff1d2438346fb8eaa1c0a37cc71d0dfd1bbe39086fa8dbb1cd437c469f87b21a7a1d7c73b075d19c639c86ee806700cc36e434180860d0219ac7310669099613286708cdb0104336437387b20dca1b7c3d906dd0dc61ec837086d70f4419c836a875f1ccc1d74015802a0eba005c00b075d004e00983ae802f211c00b4787907e005a3b2c84b002d1cbe3b280168e271f8c00b47119032005a387c83b002d1c3642280168e131e1c00b47079086005a381c84f002d1bfe3d280168df71f1400b46f99062005a377c835002d1b76397801687530ea400b43418682005a19ac335002d0d0e1a18016873f0e7c00b433f867e005a1a2c345002d1af636e86bc8d4f1b7435340838e06020a001c70300051b9e38186e68d2f1c3434b44e98e1e13a2200c70f08011b3638786cc8d731c3c35c46e58e1e1b92358c7131305019e38980668d531c4435444e98e0e13a2200c6f908011ab637d840081071ac404146a98d52020a34dc6ad0105000e34d80028d2f1a5c00146718ce215ac2e985c28ddb0b6c4ac46db806e2362368c00b13711b0619e89f68d6f0d1448a46af889a22ea0eec62703b9142e2ac850a8d5714c44ce469f8682266234ec2a713251a4e2b089548d230b5c49941e38072078a0efc03903bd078601c81e088030cec20044e9867a13a22dbc3d50b6d12f61e984bc86a30cdc1a84051806a01421b5c03b06d50f9e1e783e681f700dc07d43f38c2a242a0e6c61303990d8e19f836280cb00f40324063807a018a1ebc3d707e50fde1eb83f687eb0f5c1fa43f187ae0fc2087c03f021d044601f8110821b00fc086466d84ba23920fac04103e907ce02081f283ef01040fb45d9949222f2265c3db09950d9619f83648b830f742e045c387ba170a2e2c3dd0b89133e1ed84ce899b0f6c266437386820dca1b7c34106dd0dc61a083708b4f00fc47f40238046291a281c5b109af137c28b44c18c620db4290448386da27e223dc6af0105051607d800313361ada011c02302890e6e30c84ac87030ffc2f743138db60c4a12fc0f50581065e07a880880cf1a44001405380a6085a011ca2d143601a432a802305b20ccc17b8319062a0c5c51a806b1426052c06e80e302720e841d683a908e211bc46e801711f619b403386870b4e26a4277823d0346065c4ef82e9102a2044407863d047716c433341978c66148c281860e80cf286c01182d9066628d4035831500d2052c18b8a1301ba04e41d688dd0aea0c6432a86890bb216644738a2b05d208ea011ca1b00d2008c19982dd14a219fc3438a6107020ba422084510ffe1e8440888011012153c12f819711a21a7c063814f029201c40368067047e26a405d80c302462524022880f03b607fa113c33d0bdd065e3ff81a7036a091c4e1823f101a01b4033814901ba046c00b8227045602441cd83ae80cf065c03380908703276c530838105d21ffa1c0c575088229a425682e9070210444d64381853e15d43fe872710061e84404854f11a226b40da847b090620341c086c1097e136c1ef85d104da08a21cdc4c102e10e0618882bf02b6285212fc06b1426135c12342498a96153c45242298b9617442d78279120d065e0998131075e005c4d48135845608fa033c229044e0ebc09a80168047286c0348a5105d228744ae819700461a1c512807113b60bdc08987dd102a1ff439387a110220a7c31e82bd057e238c522866703a6075c077880f0962056c2d585af00ce234406c80cd0d3e000c27a869d0d221b7438987090d6e13a446f80fa80cf06d440684eb064e092448685570702136a011c4d1032e28744ae89db05ee19542ba82e90fba20543fe872710061e8414f863d0d0e28c440880670a9e26b423d8483057a0afc4718a450cce07640eb815b0b5e0e6c37786ed0e1e1c4c34987070d561bfc04184bd04f20fec07b85d10bde000c04c84e901b20d3c0d9802284771e844068801036a152c1a484fe832f28744ae82dd089a12bc34381970476) (q (ReplayFast.packedGroup 6 0x2ace2be852f89be14bc27d45038c42140a527c2b1146a024408382ce93d7017c11049e782ca043a4dac2af03de0b4249cc065025124de09280250251236615783408f1b001c00881ce8e530ac44f346df89d6071c0df83410a4d1a663c688d8859724e416545298c6215741b6852885670f2c4f540eb8026002c07540d5836a0a9406482b681972c2440580cb08b61d7a065c2ed0ff6032c584880b05ba0acc584880b01aa1a3e22b880081ab2c2434c880705da1fec17a88130d1e197406582dd05e21efc144880b00c21b7c0e181bd1222247407f80d48dbf08fc10b82210aba19b234ccb09149d1a3e17887bf05ea204c30986990d1e107a34cc613100a18142028ab30cbd1a3e1a382f510260bb43fd86831022150c30980cb05ba0bc43df828909ea04f421181a701ce037c34789110cbe15d42d284f906ca018426f821703ce203a347c613100a1814327864d0cb2237c12383c5083d17ae302842685a70b7414a8285146a024408082d288fb03f448e42b3900a1ca422b844d088a2004403880900c2041449b8129031a28d2149c45b1015032e3d08b070196200417687fb0d0a115c405413f8c6626d2065cb09101606d42a582f51026032c23a847d100e184c09e8605027e281427d413f836a17b409f82b6827b107c2118347018e0a4c27e40cb8a9606d4584880b05ea204c22688070c26032c27d84ff0bda0d1c15b80c7084a100c06ac4451011032e2a581b51612202c17a881305da1fec34188110afe1ff4393837509c219e440a86191006201c30980cb056e17a42f682a3054a13f4346801d040609e413685c915a5032e06380cb027a0354159868f0bce17ac271869911ae11944ec468f89fa0d1c1a884250dbe0fe434786470bdd1a3634686df06a12c2617687fb0d0a2c1e17a8812960b16043df494b85b6252a49bc06105b60414093891d126e039c4884b0385b604040944b01835a235a57fc55515fb13ac308850695ef062457b4aef900a12445774afb9362202257cc68310212bde0be809095eb0bbc3fd43c98292051c1e4807495e700ac30a83c506c52bc604b80990ba12bbe25288de95db0db4552498b8c2a262a099c13308e52bae14f862895d30b0428c80ef06ce10e249ec3010c4a24f2573c0e508412b962ff8424947b15f451e4ae386922002570c1b509fd2b7e2a381b503f92b76012802d04392b6e1f1853913112b6611e856f8ade08ba56bcad70f7d27c629786210b6227c2281c52f0a052b5e0e081c912212b56157863303de0b522ebc5d70cbd043621c843302da02d40864ad3922a1992568c23b0bce1452567c4a314092b360d78202941f10d421c8a0f0c1a05bc2534ab7956e141a565c30304de0c92522c57714892b26201841e958f16c411d85df0c8a2452562c0ef08692b0e278860e9583039c2128abf8052049a55ec48d08452aee323866495730d6c4d0499d836a267255bc03106c515461f185510b9d2ad62c085cc956716942c988de956307040e483aa955f20142c7859f11bd2ab62758526955703bc25887c4929b15844a6429983760ada143c299050d2aa61b586e513b118e630686010c712a9e2f48666936b0b6451a82cd059e07c44da4aa58c6a04144814aa3855e0ac419f4aa18c2a0d642868a9f8bea18242124a9d83b60802311c623096a199254dc26303e52a66084840b129123a618489828ecb0a9c18488e287030a3c47442ab85561d92156c2ad07012a4e0fe81d3059921be549886f100d2a5e148802289772764372890709760daa54ac63309e607bc2914a9385d22192548c2a711c52a3e18486668de316bc33344858de2121208ac11503fd2a36498872295170f3c1ea85ca8357138c0d54a8989d6155c284474790da21043a38906930b18c44c245ad8b5a145236dc2bd0db60afa543c2e50fb12a161718812950713bc2874049809206dc101486590ca2a063bc8a7f88aa22221a6c4e1069a29f62bf86b094e321e400a800b00261c6a432ca7110ca1db2472c2e50f99219640382e310421a1422d88808e632194398476b8c9e19343b5800b11c929ee326864f11fd29e643a80150016004c00b4a77836a0ada538ca7110dd29d6188830f13e529ce0da896c835706ac27d4a7188aa0b8c53848e58ed6193432788e494e31d843428a5887c317441f083e513e5006e0fe801b040129be11382a70fc129b633c86851141243e487882e94d70f3c1ea85ce94bf0d0c1a2860e94bb21ec33c881c94af019c3654a538d0a1a0c44e4a518cf21a0c4594a258fb622a423bc5a10c22197a231c3fd08ee12cc23240b188c602c234ac64902b628920a9c15302aa19a2058c0b10d2929361ea83d30cc9089e19d822692b30aac4ac49878c9212dc51249598356138c20785ee87c317442e683e112b10c2e324830b0b6a199a1a6c4e109fe0d3435847ab930e143a37cc7ab0df129262d58522948b15fc4ec46f98016005400986f894870bec4b44a418b62188433244e18aee138427d4a3f85a20c9c16a4a318b5e15dc2e64a25861a19a2510c355144128761aa85570a0d27e60478087053527de326858f0cbd1cc6005873091ff207c47f48d9801623624dcc1af14ad264e4c9843893530c0c182869a933b137c29a84fa9337192417d895493331fa400a800b00261c424c9c10b099610ca4c1c64912a9) (ReplayFast.packedGroup 6 0x1f722f0c013002a002c383404f809e178443446d185ce204a2f0c67908b6227a027c6191116013c1ec85f30c3a225c20185e111a6196c4b188a9084e06d42a58964809f1864434804f07b312b445a404f8c32294430c86d1115206d430b89db13be187444b83d910c2184c42687530c3e21ac06780c9009e1e72368c619102a0b9417387db0f3a128c23b43d98c26100c1ec836d0c1e2a6436882af091a28f437d4b7989de183a434cb7710d22de433b8b6a96f70b8c4084b7996ee21a433b8ace96ef116c5bac82516e70b8c4054b7185de1ee25b7c35b08412db65678b6b943620b25b4c0150db92b3e1778a84920b0d7c213404f959e013a465c4570f1123062a9854f10b921a630c882f0f7620dc2688869111623045a048698c3220dc5a086190c3a225c20189df13b61d5430b8613092a24145648a3d018e258c551860f10d213ac4e248c18c32230406982ed10d62d8c46548378c3220da5b3c03f008610e25b2c03f00820b2a229c45311012d8e450849d0f3928ce063834714652d8627581c50a192d7e24f88fe946711d421049b9946626e43cf4b5d8c12106428748e1838a13ac4704b5b8946197c51e841f0b4a0d925acc8c112c6196c423888a9687125c161c4030f490a161618284925f0b0c4974b3d85862cf259dc2c31675293e1618a4e85a70b0c16940eb858603aa512c2c31449283e1618a0e95ef0b0c57b413f858604fa143c2c3050d002e161800a80270b0c00946d985861b6200ac2c3002928d61618a3484b30b0c12c46ed85861bb2141c2c30505058e161816281230b0c0484b0989d616644c54357968622b202cc05906ae2c22235c147029e11ac09c4b578afa13ea5aac34708412d4e36f89ae934715741b689a2947b107c0178422945b281427c487d818e0ada43cc32f06560b3a438c1af04e2080a435c5e514ed21a62f282b69063151c27d481f86b21082402c8890f3612842478a708fd3128c246849f0d310f66279860906da252447886d1007e119c51e42c3858628b443c8619100a21f433c83d885870b0c40243dd8132173a161c2c307b30b8c40f42c387b221f4516887910620b0a1ecca2d16a50b0e3f48a2d10f20b0c402886b07ba192434e896903a619a4077887107b221a2214c18510850f765168879054e21ac15e43db8512008a1ecc3d907b60f74214486b861219e443e486990d212d44354b538cf221e248dc2e70d3121ae342886a90631a1441843a785b2061419941e380da038c0a741ab8356078a0f9c1a303e50e9607e82d0873b18d448d42c3873a0e941d382c316a30b8c46f483f80a21a9434d4831906220fa0bbc1770d6521d60d781fc8587207c1618874969f0b9446f42c38d060b0a418c3d907b605044184b4d836a07fa5a5c63511e12d2605782c0968f0aa407882c0885318c421442c38586201245cc2a711710b0e1748878846708cc46842bb84921eda14dc2c30bca0aea12bc23d034a095c14d4a19943219a212dc25b0b852d16063896c8fe723443f94b4385de20a25a0ca0911692cfe31e89549677164459d4b3d8b4a164c00a4b3b8b46005259cc57d09fd2cde1a984a1083d01d60a4814d014201d245cc30911712cd6246849f133124362d0864f0cbd0d2e2f5865e809f153c027890d03fe14bc27f81ab04da0d2c599c0670d96078a598c23112f92cbe53086830fed162e2c58508964f29843fb4b2182ce04e251dc40b14752c5e0d981a911ad2c3e16c82ce87230e440bc4a49853e189c0ed82c08b3b074c524458d8b3a16345384aff93160d6454f4aa98a86173a25dc339097529b619c8a6c947b17d451e499f8c6a267a482c403120908a6545822891fb18c447e44bb87a612ea48ac3d312290a1616b828494db0f4c5544a4f8c222c9a51ec609164128960068a4e932714ec51e468d866e1a32368c6351325058e58b81628d6b1ad436846df8ab21b7a3d5c6110f5504d62c8813480a70a2c02949a58c2a2692163c601058d0e362b1838c9443158c58749058c2624124e8c63513a127a627589e8929b18444a644638c8e118a50ec4eb143927de2cb8a208d5b1ab44ed47298c6a1ca24aec59515fd243e30889f6909f29b448747cb89e2213a35fc7cb0d7d237e40288de8e5f0f14397469f80861a7a1b9c04306e50dc60218370826b070409a4143825a050c17082230485232e17782eb144a22d22d6c3fd07fe232c37486f306d616b2299c4df0a662572596c5f10bfa22ea051c0a300c92cae1ac842496470eec1eb4ad383da18cc55649eb852a27aa494c5a1048d014e0e18052850b157431981ed06da24a42938295050a2c8a494c1ed0aba2b4c4944aa9896a12cc55446b58ac61ad2569c60b0bfa07b42ae8ad29653158c28349a586b2158c4d24b2786c2143c3d584ed091a127c0054aad8ab22ab2592c2f713050b1e30682c708792c8e3058b2286df010c1b74b23946a129c0484b21883e108c01780b506892c7e27981e70a4505ae168816b05992c760178362963716040dc852e9633109421183c106c92c5e01f804105a12c5610c8027043d2c4e0e182208dfb0abc37e438d80b20d741c64a8785d22a1a4f3c0bb13cd2b4e56982cd043e017c51a48fd86da130447e8432962316c43114b0f80b22c360e38220961718f411d4b0986da0e3a583c30912d12b4e01e8041043d)))) (q (q (ReplayFast.packedGroup 6 0x2a4a1dcc647096619a21dbc3b707712a4e22d8a590ed90c8e17b832315252fbe07386b695a316c4568421b837a079c10d47ff89da1ffa55ec613080a2af25f6c0d905312fae1ea83d30bbd2fa65f28be785d625e25f2c95f0f811c460e381bf0e212e861808ba093ff037c4ff4a19943226ca555caab0cd1089e424863d044d2f8e35f890f0fa52f861ae851097b316c45ec43ff87f60ffc07d4ba1847617a44714b9b83ae2e6a562c1db0a7e146c4758aa786ce2b1226bc1db09ad0d3e55382bc836f06dc1a7401b803601420bbc48d174105ce0b98176853700dc01c829a97bf1814327835f084d2f76015836487730ee427f4a9b8a4e14840cd8a9a8723026c1c8434f869e13f25edc30105f61f7258ccb1900621092351c6a300a1266e4cd8b8e973f18445cf4bd98a2e179c520491d923a039c1a049ff81ce1c3a4a5c61313fd1b7e0f686330ab21b7c4a54bd780c20d642b1838e93ff03944ff4b7596361f325afc4ed0ae52b0e4f081289337266c5ba4a0f891a2d7a4cdc99b141e2db43fd82e50f8201640728ac3179d283e4cd8a0e97ab04ec02c4bd386b2157c1c44bd1889a2c525e7c6130946211c32f4aff8abe2bfa4cdc44d13362c54072805893372db422682eb162a016430989730946266c4238af4965718545954bcd88ee20325e5c60d13a321a44e84bc9827205325e3c1bd042e09fc1458090978b22cc58d87da97870b6c5d3896102f7001402a817b04fe070c5dec1e9042d2ede324866682f701540718183024205ec048418380b6060c0904b9985de1d425b2cb6517320b2a5d8c6110cbe16543454095812a0e425b3c03d16cd2e7e2d08a828197032c4064b9b815e036a373c6e70d9d266e3e7899b0f7d2e4e4df814895eb197c561c59b0d15277e07289de936b18cc4da4a638c9e1934005806f894a01bc0a749df81ba038c38649a38c9a2b0a402c4f31761013e30d804f100a268c4ef49a185d222b2402c04f15e91ab60828aa515820d02229c5f90c1607b422988048c3b19e43b040a5893e276a027c6ad014a19fc4d0861f009e298c3fb404f809e187435689a1014a0c6416c8b65109a185c0828b0f0c1a267c31c8b9307262e025c9c105154a24dc434404f9342013c53bca270ef100be017850c93b7002c00a8bb69343029433c86ad96da1ab433b80a48d5b2db44d088250d5a276c507c44d1041276e30e882312e601624d0c9a116da2e7c356896712e62c524d0c44d16e524d65cd882291b318544d0487193021d82356c04f0ec2013c4c040a593b61864027877b0eaa187444b8105014a2e4c31cc2d9177207c449a45e585622362052c9db0c32013c3bd8b9305b2187444b81050eaa04a405287bb1782016c51a40a58c32013c3bd89db17260b6430e8897020a049406385e5014a29dc45440a593b61864027877b0c3a225c5c9810505b224dc0928a0f0c7207e40948755177a019405286ad0d0e22ca356c619009e1dec4ed82d90c3a225c0828937024a1ab44458129008a0c843aa88710fb61a1401188b48c730b6418b8639094d21c62a788708d5b186430e889713b6041430b8aa501be21a435682d0941f1864027877b0c3a225c4ed81050c2e0b6440a8a0f10d20b4435680dd13991ad616d81ed0d6a2ab443482d097830b6c0f682ca93430d844d042d383da0b4a235c06b08d52efe0f682d3043d2ef627585571362130402e826301212eee1b081c90e792ee60c681810121253e30881c5129d2ede0098712976b0494095810300b602422dfc5bf0d3d2ece2d0850e8917122c0bc4bb183de149a5cac3ef06bd2dde5bb843f089621525bbc87f0886214a5b3c05d01211ad602a82db03da0b2c1688a9915ba096409044538ab21ad2027c04f08a619fc229804f0c32205419084d1109e2e5234fc52b0d3e148a57ac61b175d114e2298b6c911b0ba457a4837950a20b2229c04f0c3219dc5c7405992ce2d9a027c8370c362ddc4d18b770c3e187402c8837009e116c44687ef03da0c6416b82cb007e0a142298856909b213444a4baf90522eb6171880e97570034002800f17531c3c5d3c2e312212e8e17187dc96cf1fec1738784962b2084473c2e3100d0a4e07788e680b320dc14980590c36268e33c8b868fff163c2874059906e013c08986171346187c22d87ef00b21ffa54cc60b03da149c58a886893470a4c41b861d101219e4339c2e9112901660f6840313462a641b6855d0a522d9c21985270f96131c339860b09e6297c02c800a85270a4c0278837104a185c30d88290c3e1f7c30e882303da2e8c5d2c45710352e8e201836d0a5219bc2194ba1893e2e32149c2e3052520160f6886915591fa620687e910092e7e30e8b9a973b0d1c0e64b9b85c620225ccc1e901212e5e1af850c972b0ba445a4b3788062cda5c9c619171f275c41748d98816183a434c2b111b10e6e51487b8809f013c514804f0c321eec43486790f71013e02788690cfe0e6a075c0eb08490e6e1cd8869009e19fc5c74b918016004c00a8708971f186434288b4971b004c00580150e41013e22a804e97170b9c3cd4b89895e1e4a5c3c86b11592e1600581ca970719e45c0c88916ff0ba44034b2f965e1fd25bec2e9101912be173880a809f013c22d84ae86bf0d841af8a51875e25960098015067d21ae174880e909b0ba4404475385ce) (ReplayFast.packedGroup 6 0x18fe2c98bfa8af718fc2bd86568deb1b8437a49db8aea164c5708b9d13b5029624680a49393150c59c49b38b46164400949a98b9215024cfc4a300b1255e06381a717f124f61d083ad0b51248e07480e10e1d1c1e32781388b7f07ac2df46ff85f22a420b0c7070a621bfa087c161021d0c1e48b880c82b70c1c0ad82fa91c3063c5dc899a90af16445fb442d86be10b2420c1bf043120e607782fa8e0b06ec5804133899204ca314c7dd10121b9c314443d887a1d02050c14d014205222a2c7d110ae22640dc85448dcf0a7c15087dc8d93272432f46c597ea17d61d78013009916d632588128b3b219c41c873f120d165e31786fc8b17293431e887689532dc44ab85610b3207141468247095214e61e28bfc8a672adc284406386422c5456780630d02140e0008b7a89770034002871280c71984190899b17fe1db2013ca3d083e0d4c528402586b20e3c1c480a700c6009c0128aa082a31814326864f02a1122e1538628885b165c28343918a7214ec3d343378c4a167214dc1d30a0507660ec842284f703a40a7426f81c203a439042578c922aac34e41df83c610820ecc41f147a038419f41d589da162a0d1c3590ac625145f78aa082f3039c5b7415589d615544f4850704ae054e018833e82a30d7c20f40f981ce005a04dc0e101d21c4a04acb3d0cbd020e44a81050ef101f63fe864914dd01e619b833d12462102000c45500010136005801514bd000630c8000806b203c4068afb10010006567808302aa0004171842d0f7d00062e38acf009a2ffc26882ed12ce055404d849d17d625840d18477000201e403e826f06162b2c2da81790ffa203433385cd0d8a28c40a9400197fe171c026809b159e134401a829f05f607544b3815512c212740d18477127a074c5f5829b05c6203c406809504f600040ad80f90cd2177c40485e70b5617242948ae309f102565ff85c7009a026c56784d105da0a7c17d81d505c6203c0aa81a3127a074c14d8967093a0c9404a8151072215d42e7865f0b5617d42f8869f0a521b220eac5b112d21ab42ef84310962238440441a3927a074c17d80ef0c7608ec3348667096216ac171880f0c0618142fd84370d3d055601a898e810708c44b0400181061acc23d86cf0e0a1aec0aa81e10002110407d41538c8e29f204ac1510722174201ac2ed17fe13442e3804d159e09dc04d8ba10a9e068c14d8beb064a05441c880350ba2080c2ba81a705c60254407880d0c222a24364409b81362e8a0a8c15102a617a415f41a38b6a07641a741558b62075411d409b9302068c0fc82b90b8e2b3c5ff804d064201644b082e3093a10b404d827b04de077c0aa41ab8ab206aa0efc23b03be18ec5e6442d8a5a14dc2a1880f0356203204dc5c7009a0c941718bff064201644c081a305da134404d8155901e10ec0f6863305b6041439489431785026e5f585b10476173c2e68c010bbe191432383b50136055424541a385da26045ff85c7009a2b3c190805912c20b8c4c78187093a1c9c2a78095101a243c181847711be181c0d18071029e052c06e8b2083bf16c426f823b0d5a140c2ef86450c8e077c15a84fb0a6615fc25d41df8bd20adc0d6842d08a2077c373836a8b5b0fec2d6490d8c4e2b12366c6330d9914d6319853489af189c26b44838aba120a47dc1c1173d0c0e30883028bc7192c5ac45ad8bc616b2470c621154d20160278a188fff184c5ad46cd85ae2efa25dc03b09750c3e18788fa87230f3c1c846b58c422f62356c62115a11a8e20186ac8a6b156435a44d78a6a135a335c00f178d0b4e31982d28b37180454c458d809e280a083c2b1020d114e3008452869b17dc5ae43498aaa2382191c55916c10c162aa8b088607124448642fb809e26ca152c4d1152505de24a817684bb18443ff42578c6620120f9c59b0b19078e1e28bdc836f09740f94095836a025419b833d09f9025613b832517d62ffc26881b515be281c33581b7056e2fb4066809502a6179c32384fd069a0d2435141b78bd217b41528153036e02520d5c4eb129d046e2a78758809b0bec18087dd05da2b3c02682fb0ebe1e0c5ff8187093a258408d82db05ee0e7421d404d85da0bec5678bff0ebe1e0c24e818705d61efc026811b855e0ac40f18910809b0bec3d0854f04ee0bdc0d18477101a281c08d804d013220042e785d10b6215d4407865f0bee267c21d411b85f609dc56f81d3036a1c9c3fe8803060a0c0c18082f7135227cc366834d0356117c2ba865f0be20c8c16a811b1725068e19086030bf6193432788df00e2052c0a789bf01ba038c16a8139174e021c0cd81a304ad2f8e5f187d3133b18445f841ab933a06aa606c54f04011b1e2e685cf076a0f9a085c03f021602420eac5df15a217a432382bf086212f204ac03502f2075446b86c6806b00d404a49b78c6a26da553cad1154e0afa605c0510dee0f9a604c59f0d7d2da6009800b16d11a66326864f0d31301e0cc81e0980b0cdc19e84f882631c1425e4107820e04c40624c0380b604aa48cc5651231300619c833d0a2927b631989ec8b3b22e42ce866697ff1984190840d089d2ff6015836297e312945f8424f849e145a5fdc5a511fd2fe615b82a10ff52fc62cf865e8def1a9c37b444f97e220844cd8761089e20925fbc4ed0a112fd62528bf38b4a197a5f8cb731336)) (q (ReplayFast.packedGroup 6 0x4fa143c005050d1b6600286d8867f001419f4345800a0d121d4c005075122460028940875700141d54343800a0d0a1cfc005073d1f1600287c480470014011483b800a28d212cc00504b11bb600286ec8507001414146b7800a1ada048c005012120d65e5810505b224da21ac1e708691f2e3098bde8b7f2cbc3ef43578b7e0d5a004c00906ad1d564ea8356843b08741ab455b8ab60d5a19bc33706ad16e62dc835682ab05541ab4751963e0d5a3a6c9ed06ad1d2e5698356835706ac1ab421b84360d5a36fc6df06ad1d2654d83568e8b2bb41ab4741936a0d5a39ac9a306ad0b4e16983568e5b24041ab445388a60d5a2cdc59b06ad0d261a483568e4b2f041ab46398c720d5a38ec95106ad0c8e19183568907120c1ab46cd8d9a0d5a29ac53506ad1a7e34f83568e2f299c1ab466d96a60d5a182c30506ad0a1614283568c6f26141ab463391fa0d5a294c52906ad18c65568356898313041ab462b95fa0d5a30bcad506ad17164f483568b8325741ab413f827e0d5a2deca1d06ad15a654483568acf2a541ab455d8f960d5a289c51311d9142e285835687e70fcc1ab4559935e0d5a2abc9b106ad15564a4835683e307c41ab41eb83d60d5a0f3c1e706ad07be0f7835686db0db41ab451f8a3e0d5a295c5bd06ad13ce279835683db07b41ab45278c560d5a292c63106ad148e2ac83568a4315741ab44f18c660d5a275c55706ad12ee289866c83eb144c0fa41f78a2607da21ec52b06ad10d62928356875f148c1ab43738a4e0d5a1b8c52106ad0c9e28985c082c3144c2e2411789e20d5a046c4eb06ad022e2898372810b144c2b340438a260dc2020c8c506ad00fe2aa8356807b144c2b4400f8a2618da006c0d1053100160458043001e001401f800d02c21d44042840d007a1c8441a84450e82240c21a85f10c5a132c233808d12dd00f604281610ea2010430f8043007a003c002803f001a0c9c25d883b08ba100c48184350e6a252431684b106ae1d5431e8a410e9a24641f5871d0e920a7c0ed89f5022e0b02193c1611526021420681610ea200f40078005007e00340c88123011b277c17a8702810b010430f808d01160214021800f000a00fc006832682c3010430f808d01160214021800f000a00fc0068161064f1c34220844d0e821d1421a84b109861d5448488f482c3003c002800d02c20c9c39a844708ba1d0438b89730e060bb4342872c864f05841d78749087a0c9c2a5871c875f1254021803d06b21e941c5840507d2243c1d7443d82c2297c020861f001e0014006843d0e822444484842f0d3910f624a8613008600fc2018903159225242fd8347087a0d5a0b0c6130116010c0078005007e0034390844508ae1d0439a8403120610d44a485fb0c5a132c1ab848d15920b0c1a3874902c210f626f8a2c864f14b4021803d071e0d6448c87490a861d32020c891001e0034002804105c61c3a020c8a311221c94020862f0eaa192431a87410c2e003c002800d0d0a1a0c390874d096a226a020c0411756003c002800d0df619e4451404191222eac02788a30e4a010c020803f0c920c9c16882cb0c160bdc341874d04761d2c51b852a864f013c341874d113612c40218041001e001401f800d0d0a0c9c39082d5096a183421e48a391220ba43a8489b8086010401f8a410cd219943a582f70b5618cc295860b05a922460458085011a23d2314c6290ebd2216174891090d702dc0b4435790d622b45d783570d0a226a42dc58112091ed60308105145e24ec5dc479785b20ccc13486d9020204844f082ca8eeb10740954357970e2c041ab879709462cf22f0c1c90a1d0d5e5868b211156178445188b716021e5c22d844508ae11343ba889110b622144b88ae7115a0d1c2be8ae10f6a22bc1ab4905837225b2457c18505ba20a6030812a901f1a6c59d89068fe718d451c45e18bc22e1a3eac1c51765178658685e1110a1fcc3ea879705e22d6a3f9c6150c0a241457147d58bc222145868b390bd7243c30a830308ee0d7c2f545e189a217844148bff16ba22ba2f0cb010f2e2c3440782e50faa268448785a1060611dc2f086070bf601c40a7814d030a0cc4195832f137e1dd44e182cf01a6069c3f94b5d90520d5c175864b16b711dc3ea4b5980c20b741104b0d961a2cf6226888496771c142704b398faa0b944074b0d901e116c3ba80e516192c865d688290d062e1a586c2e70f2d2c2602a8b0c908307944204b0185ce203a47cc61311f12bee2af898a8c83190423c86569213192448443eb87d62f4a571c64f0c9a178256cc6d9012201ac56c838084f701b413d4ad1921e0d840e6800a959703940a74a8396762a0a075c48701d50876030855d0439275627589d4923b018416d8635020a2a944a1891d024d16ee20484330b76131c4cd4ac58ac62f820b4c46d02d12ade02782a10c9217ba2adc55b0b3627b223dc26d04f211ea555c40b01fe10e249cc93712712a9e16082bd02b203ea500c5f114012a6630685f492cb0d6c1a9896495272e643964a918346158c5eb88db037e0d02547ca47171529f60e9893e924b06e449240098012066c34f4a6f8efe0b9c3df41a5855e069231fc63f0f81297e268884f0cee275a528c3af002a002c009833f0686107a518c2790401286618482569407192454743f987f210e2321c6430bdd) (q (ReplayFast.packedGroup 6 0xd641f584931592022a075c61506b20fac4d3808b08060b0c5a180ea8487013c29f8174832714fc0278175032621cc02783d50bce0f4c332824310f50a0e33d80ec848719d456741938a7e0f541e782770b9d05d61e883d50a2902a638380910152052a0afc88d02ea20b4227899f02ea113c446882d0c26266c12182df0c0a193453d842700b21fec3c383c505ca053c0a687c10d16057c141819285bf05d4446882d089e184c57a897a848705d4446882d089e090c4138613018e0b7c57a865f0f8215d434581b905e21aac2eb85d311a21e143ef856712450b7e063899b02ea113c446882d0c9a193c53d80590ff60b9415087c10c7e0adc0c981b50d160a343d142438c2605445d8417580b2223454289d705d6090c22784a30c2603b44cd86b702ea0b8c4af8af50d16180c30385fb0c9a193c32c88df00e2064c134828d0bb60a0c2ea85dd064a0b7c1b883cd05ee2f6c253835306dd090e22784a30c26266c17182eb12be2bd434586030c9a193c32c88df00e2064c14685db0bba1e8421683cd101a0d1c0da8306832701c425189ef048623740ce8089011e064c13d814f01c22ea235bc99b13010cde184833683a3074448b437786b21ada0e8c1d106ee24ca3a1c5f115c90a2e145827f0121050e45b81e9138e24ea020c14300810436292836d021903b640582e901d90e9615883a48e5b157c4a246f587660d4437a83e68e4316ac21e46ed83ce0872365c5631379190e15386428cbb063460146338a4218ca2ecc5210ab7018436641a386b2185403081a317ae06fc0e3808b1122100c257c0df0849106e16e8a10872702343074329820224e20bbc36d1555009e3098177004d03b60768940860706e4493426f8b1e26920adc2dd0c1a17fc20d815b0256016c41d86ec82b717fc30688b7031a0c54376411f916e04a2076cb73104a227c07686130d060ca43d8839302ee047c0ad86050c9e2e342d2841f05120f1412381bd11de054a0adc39302ee184c32f85a5171a1014257894b0f25047e44f8b730ee2213c405811f05ce1e4a08fc89f01da2dcc4128683113a047c1c9817706521ec4144861313de2e343278405060623e444c85750a86056c27c8347083d06ee279826e82b7227c0768b730726209434183290f620a2408f89ef171a0c0c44c864f11f215d444e854302b606b40dd840502ee184c0278743107a137426f880b06160e9c3f7826f03b10e9e45c869d03c203c452b426f89e20abc307415b89f6056c27f411f81da227c5b9839302ee209434183290f620a2444e8613009e1d0c41e81a7038a070c0de88990e42150c0568407095e1e4c33c826f1142109c1a3891709fa13fc2f684e30aea202c006865f0616019c32786cb171a078408f8071117208bc0a687ef137e24ea1c9c59307250e0648e804315490ca644e832907020e4e32688f917110e060fc861302ee197c405864f05422e341c082b705ce031c3c987cb00e2053c0a6833102fa27bc3c687068703184c0bb865f0c9e069c0da889906be1eaa194c54f0aea16842c985a511322e340da8ae11062056e1a385ed10fa07320a1c55b00b620ea076c881113e2dcc412884f14a603b42a7880b0542192417287d102b61fbc1c082b7018e034c06b87710f2626543cb82f7065220ec509806b0cba050c0a34381913e0b943e881b5113216840d3815b0fde20942a782e70f260e0441d839308aa1dc44ca82d9074e09a436c820102020114094439382b61fbc17287d1113e06d444c85a1034e0b9c3c983811076074c52c82d9074e0b2c08086d882b70b943e8804f0616192444f8743107a1d9445c8a03061224240eb85af02b6151446889f5034e226430885a10ad20e4a2a2c2a101b2035c06686d7117a0b8215ec27110e903b63d880ed14b22202076c89f16e62094529884f009e03b42d882bd0a8a1fba15ecb73104a227c4278a5301da0af42ec460185ba114e19488ad058f040416542bd85ba1ed4082880b008619244b48a4105ee12c41ce82c705950a760278a0281db2094440804f01da180422987ef053a0af439685ab0a8b280c40542bd83a6252214ec29d104a0b7402788990a8615140e981eb057a0b0445b82f701de0ccc421820b0fa204842c081b91689151644c85430c02182c41282dd072601842908545043e0ebc3e882690b562ad22a2c82505120b7410b8975034e070c4688721018e035c05e8793132a0482229c2dd08a60abc15881ed05a61c842cd80550a42085c0e1854481db254441282dd110225743f780ed043a0e4a2a2c8990fa216042a240ed904a0b740d388d1018e035c3c9899501da1a74405495d85ba13c416881050bb125460e981ed12931fbc45c880a9283287c3e8492f85b61d3241fc101012111ae043846a8a8303d434e409783b60a7c02782c1149605642a08b4d049a025c41f4295852a28aa48cc4f105a9241e20185250c1d240624f848d14f100160028a968f6b00143da4797800a1e5a47ec00515b1238600288e091eb00144b248ed800a28620a9c00502a523160028a9087b700141ed404d800a01320ecc00503b1095e0028256834700140d14155800a0552169c00505a522de0028bb8915f00145da4639800a18e2366c0050d9914d60028534850b001414248ad800a24ba455c00515ed228e0028aa291370014558413f800a) (ReplayFast.packedGroup 6 0xadc3e78791018e08a20c4c2d905a22c3c18a8560806706240198151045e069c32785fb0c0e096c40382a105ca0b9c3e6878f10fa08a625280710ab90626019821303f2054411781a70c9e193430387310026005400588df05be0a8411482b7018e034c389813f030a11aa019c21303f2054411781a711a6193c326863b03121cc400980150016237c16f899902a600cc19a82a10c3208c418485c114f20c3c46888b90d3a0a742ad81d70d2a16bc2a24189872a18442de83eb0426054411781a711a618ec2fd8603028a201c3f588d105ca0b9c06387cd0f1e0cdc03884a50a0a00fc0a783cd03120fda0a2c07b07d61b9c02783b103f2069c03e8a8d056e031c06980cd01ae03640a283d50ebe12940c2859d02be298c0a480711022072c09687bf032a118c13888cf0b5e15444004145809e261c17281450f021ef43ae84a513c9051645c869d11d2075c0a24561833607d2122c8df13ee2042109c245072a08bc469864f0c9a18ec2fd86070c061844009801511be1be40a985070a461584104821314f208ec58382f7059a1c42122c245045e07140a8825b0b3f2394403459d818e0f544f1875e88970b943eb425b889a0faa122c22f034e05443d687a10542091432d825a86ab15343d342b390762c3a12dc2a1056e0b9c063877d05ca06144e9879e848b272c3ac422f845e0544325864d0c06184432a86830b3a167c159850f0a120d541f5824504b60b943e6844b0f8d096e403844b100109162fd8603048e091414486d9051e0cc4196825b138200f4432843d06de040c49c459d8c9e193430186110026005400588df067e0b9428785a10d7d15760a6814f137e21e2238c78101ae1faa1eac80701ae1e0a0cbc8b90582065c3af422f8c9e1934301861107aa11bc47f87fb0b3e0acc28783c105ca1f04054c64d00b2091c122815f13f209541178011015111be0a888d302be140c47343d587aa0544327864d11fe20842cf89dd08a2206a1eac603129a0544469864f0c9a18442818731100e221c2cf8a430ea90f4e24f8426879f2d4447f43c585ca20020a8c65b0c2205421ccc45707d50e5e17287c6872b193c326859f155e168417286be85bf00545c24285900e1db43d688870b621d943f582d90476188c17b839d10fd090e17388068453193c326891b11bd064e23784710c1d05d62528b6c81d716cc13585ce80f701ec1e2408189d602344c5407f86da10ca03dc0eb00f605d4428407b84862074114840d08aa018c121822908aa1da41cc807b010201fc1ca839708821674292836d0b7621ec0c9874709d60f442ae82848327090c40e81930f520f541e782df02be21ca121c32107a60f540278a5d0486199212bc62504ad0016190800487b70c841ed442d874210b20a1c2dd0285010616e80408ba7128c2f5458b830a2b2a2b3c2dd0cb90a560c682948ab71894484451d85b21ed228ac08911c1057e341815e89a3134434444ab89a212aa26dc4d10d150fde26883f687eb13441fa43f189a20fc2265c4d10995133626884cc81db136c076418f831e03b20bfc17f01d912fe25f80ec891312240764487890e03b20c8c19101d9136626c80ec87db0fb407644c5898a03b2261c4c301d9124e24980ec8933126407643e987d203b224bc49701d9061e0c380ec893b127407644a78d0e03b224ac49501d9113e34080ec883719dc07643078cfe03b20c5c18b01d908a64318229060d057e33a868102bd0b7e13b8aa88453184c0ba885101d6013c16f84eb10da113c11442df8c2605d442880eb0836193408b84a710da08a616f8228894f163c4c542df89460b7a20dc613009e106c436844f0452127c2468284889f0f4c1ea863b0c96199443d422983261ea42a5832110660e5c1ca808100fe1cdc1e7868314ba21cc50282288837184c0c9817510a203ac04683d107e60d644c58285034e07342d0864f080a031c01681cb037623443f343eb8d0a03b21e8c6110b3e16f2142c0150026002c3384193860e200c0c987e7009e0c841ea8a0314b9064e0c980ed01d605d44288521060e156c14288be860f0f4440e4193809e064a013c6050c9a193c01342978a4a0db41b9417582ea1144431417582ea15d414b830682eb0f4440e83070a9a115c07681750f5203ac545841b10da0c943e4858507d5106e2be83eb8d0a21da1e8c2e310050c9630a81c50ea90c1e22b830701d90a5e2a68a8a8327064c52682438c92200a0c9c67710f505d6027845d0ed2154c22b844708a203b44338863080605d443d858b12960b7a0bac67b10e629ac13b867f103903ae14b80ed01d6115c42840eb852e03b4075844d10c503ae0ba887b01d6137c43684dd07aa0f3c30a8359064a21cc29b85cb0aea2ca43d4819304862072192cafb0b2a166443b82f30f910c1e1838872852f05d443d8297103a0bbc33b8876852f05d443d82438cf20f120bac04f01d6179c52640eb809e03ac436853102e903ae02780eb10e614dc0ba40eb84861ea42b083d507a2013c0ba851d0a7a074c42883250cc2162c0758307052e266a075c7690d0603ac0af432590f619ec076832508b61da21e2c87705d2200a192c561052e20741e2828d06490f16030891f064b0bac3e44297852e106a183c3070d0e2072183c2ef0d0221da075c45501d6218a16fc80305ce1e2a075c61501d6))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc1cf83bd095616041f487da895720441f6c2e70f310fa630d85b10cfd0ef645488a512d220321cfc6ab115226244524385831a19ea193c83b07ea0e7c1de8a010df9099e004851d01160e2c16d847d07da0fa441d84d914021bf416683ab075217e4528411f85b6047a0cec2db063218bc37e82cd07560ea41cf83430bf22944212867901ca12aa03bc2db08fa158c2b2851d02860824108834702a60e141a9819d037a0c9c03b83190b2d01de28e80090286069c03b818d116e20ec13385ab122e22a4447880d02b71924311407785b620a40728077052a056a1cbcb1b0f9d0c9e00482db0322112c581877501ca03b403b8307099e0a541d6883b01220c9c13341c385b600240a1819f0a3a15942b18031041221fc44388830386050c0d3800905b61aac559858111121f340de88070e1a19e407e888b164a0b2a0e1c2db0012050c0cf851d0aca158c018819105a203f438681bd072d00c60458031005a070c1cb81790896159c1c583bd07e90e5e4438b751105067e0a18209072e166c300819f005a0b4c08285d8833f050c10482db0e1a067c4db85d88c030b6c39485d9888e21fa2cdc5d9074a00240218aa5072e050c2238709037a166a042c4a7010917661cb80090286070c0218aa5088e166e3e7857185ca2022225c19102550e5e0a18853074a112c36e81c7072d112e0a181bf072d0e9607e80df05a50e5e0a183970be217fc58c80e512fe1e221cbc14304120b6c40083a508961b740de83968897050c004808503861f1c179868310bd047e49d811e85a70b6c49d88b70241081e0a182db040e016c41d82ca81cf037c0738708805f17c42fe802e85a3018409442c585920cca0a1c14303d222dc16d82c50252016c105815a858b050c0f488b705b6040416488ad0665085645b82db0ace20fc092414385b618040a182170343016c0adc83b066500be0178b2c80832044172892080130b6c2ec81ed05a6002410b805500b604fc41d82b1055e1c941d586dd07520e7c08284471721002616982db0012016c10a859b027d002622580890d9a14b41bd81a705a601040f684f105b60b1449789b705ee0c6416881bd09e600242d585c30ad615c4342815b009e1b34296837b034219dc33f83d882b713c4309873502b6197a342c5d90342013c34386850cff199c4dd864916090b460f682db058a26dc497831909e20b4407e844b031a022416980410cfe00b4095468791522edc406468590c2222c47987da8d032d5c45a80831112204c32483fb054217ba33fc3ab068a170c34f42c58896063416d860d058a0414090802d13a10b1615782b10c16112c0c6808905a601040f684f105b61a7c33f8319058a170c090802d075519fe225818d05a619ee16d833288970b4c16d813f107617e430682b1055e1c940a9844b066519de5be88a683430b4c02081a0889704142ec8191023210945bb41a1809e0b6c27881ed05a6204433b844b125e04fc16882f70632016c07e88b3042e192433385ab0d3e06841a2802d0acd112e40882d303da0b6c15882af002e015410b81c3089519de0f682db136e041431c8834822310841dd8b2306ca021c05386150256048c477896f05b20442338c5631541197620383428cb717d425286c886b7101c1ad83428c97074c2c645eb89e6079c14b40f981f210922eec0ef0b1903e606f80f88bb7184c03145d7892a23ba2eac9670f0916f6222805907d616f22e0c0f7162e01ba2deca470f35134633084d08b77071c36545b3811a14222d6c407129516562ca865e8b3b22dc19941b384ea2a72068c1b301a22342025c04b1461158614f8b4d14ca0b0229ac15f09b514562b1894482c728bc082851502c5060e07e80dd0306041c04844b7855e0ac437d4485896e12cc48a857f072911ee0e983ae808f09e4023820286f714d407e86de8363150c2c081b104e2080c27f85d115e200741bd86f488e30dbc1b8446f888a21fa235c57d0cae179c418446382be2222194c087065108be08282d9032204a441a805d10760e720e5c61503aa2e5a0bac405090e1e920a8c033121e2674009409f813e085a03fc525080601fa04bc22b0b2608fa019c22f0066054404b81c117d10546019822f03922fa204bc03308de1fec11780970f46071417287c0812f00cc237815110421fec326864f079e08bc0d3864b03f2072c15089cb0ec20a8417382b70f0a031c0ba8071029e057c26d818680f701ec04b43f780f6203a1f0c07b08f50f5603d8a44879b01ec467417380f605ca189c07b062509f603d827c876301ec563439580f60f8219ac07b0db50b7e03d8a74850b01ec242424580f61ac2109c07b0de5062603d86b2828b01ec4f940d980f61aa2050c07b13b101be03d869a806708bc0d3815111a6193c32685fb0c0e084c0fc803300de1cc446f82df054214fc4e5876b056e0b9c0638699030a1d944cc81890f2e26fc41d865b014101be0a883eb054a01ec1f583b111a600cc310821303f2054411781a70c9e193431d86070c06184408983350dce14fc03e8a8d056e031c1e684a5030a0e540a7815f00de04b4038828508c625f40e58145019a03643608765032a0dd42f785ad04890f36238876507a90e56252818502910cd6019821303f208bc2fd8607031204141f5822f034e193c2fd8607088a202415082e505ce) (ReplayFast.packedGroup 6 0x8420adc5b102b5084640a8811101216c431182110c7626720bec3a30742184c251817c846700ac1a9861307460e8425183d1046605f621387390bfe1814203865b11f205f41e58bc884671a0c06382e504232034408854310b507be2a1890482a309c4496414d8b3e25ec25181ef029a211c47c414d894608440a6890f02a22af41af415189462b444878613039a109c0a880150685084625183c308410536341893d09460534210420785ca20420a6c3750946078c1b2814f029a001c10341ef81c203a401581ef05ca24420f7c97b0cf20844015828d05ca0a4c47c85750d0620442a683e3018e184c1ba85d10b9616ac1198b31055e205456d84f303de13c421e836f120e0a4e019880c851b031c17281b90a9225b42c08af8842b192419b421187d625ea0e5c2e5005505be0b4814a805705bc0e5802b0f9e257c3e0844507d500ae4af87c100561f6c33c81ca8057257c3e0802b0fae1a0c0e5416b8a9e16c410a402b8f7e0a6c3df864902d600ac3de8525066e1a74304828c83bb14dc149416b82d610ac1ba895f00561ef43e1871f0a5a08440fc85630a421f4c2d884df03ba0a4c4f8831106d601d437285770afe0f54536864714810a4e2d8861f047617a435682bf0526177a14dc02b160e1ef2108c02b0f7a1e7c1088a4b0f7e156c34e84b101de1c5a146c0ef0aa90a1e2ee8554842b076c10a417b8c3e05ea13fc35909d61c7204ec5250139070e03381c284cf100c29288048037006c606426188aa018a12ac839024108b620187c4842b1ad4258890c842300ac3de83090f7d007e2d387c48033006400f81fe841f0aa45a440758b9a01d42e5420b81ea16320eac61f0a7e23da0e1c2df0669060e019818283372d9c517402b80562f9422a844d033505ae5f287bf07d62a1a015c7cd03aa00ac0b5816f8f8e2f943df8399150d05ae3ed8be50f7e192415082f702d605bc11d8a87041626e417382b70efe031c4b881c307d5082e02786670b5613ac04683eb0982070e4aa87ce82df1f5c0af8a8682d71f6c5f287bf0c920bdc08f823b0fae1a0c17487d8823f07b4290811e805700ac3eb8a5502be1f6204ec40302dd00ae01581ca80eb027413e402b8f9a184c0ea87db038600ac03a81a7041610140b5834d0cbd082e5f287db03860fac1058075034e184c027820d041e1bbc1b082110c161cf43df816b05ce0734074877e8423013c5f2860f0306137429b85b10a2e074c16682d908b61d6a107cbe50562183c0c184dd0a6e16c428b81d3059a0b5416c8109117d08361578b7880eb01d4105c5ff0c6a1f3c3098be50412111424a42098d5e0faa03ac1c314de13d430984a311f226745f184050f7e0a8415b80c7084e2b4428088a3032601d2015c7cd03aa1f6c0e187d30a8600ac4dc8a6f094623e42ba84fb09fe17b41a382b7018e1082015cbe500121d6c015863508921f3a015cbe505ae1f4c30981c30b8e1bf4102860d05621bbc3df82e70efe128c07488f90e721e1c01585a9029e05341d6820782fa04e20e1cbe50c0e17ec0e580330fa6070c4dc82d7040b1d3414d82cc8387193432786bf093e17ec30286070f7e0a8401985f317ca0b9c15b877f018e070c21381e30ab907563df8be50cf22a1a0e5ca870f7d070e302864d0c9e23d41e986be83430d6c210419f8a4217aa0cec4ef0a29066e22084510eb61f3c11787c6830718441c9416f86da15540b788f082f714ec1c1416f82da132a0b5c58f1811058e24689aa826f041455286350806010c560843710d20e744db816304c205bc5b3410f8c1a17fc2038403021e0b3a04fc1c5013e24a208fc2d7062e20ec4568a16823b047c09b8009023a1fea0a1c6110066165208ec13705b618d4082894300120b9402c87c1023a05ec387413785c60b6c31a8105128625844b3811d02f6244208fc0091269047615882db136e102c0f48182818b09fc5de408580aa2c4a018c53d0a6e2174298885905b614b401886930f8e0024175881a8063002440d8031038a0bac3e3403180aa00c436e8009103607e4042815f0951021607e82b100b60b6c06f8913010a08345b285fd026e072a042c05b05b602140b3821903d20242042c0fd0562015416d8287041605ac0b385ff165a037c062403185b60abc0f281bf13fa210412a8287051a05ac2f881d5045900260a18009041e0b6c103811d034100260048105023d0026018844d03360b6c04588ad043e050c004819d037e021416d819b011622b40a1819d037e06f410f80090aca0fac0cf8677072e224a0cfc03107f6066c16d808b115a087c2b28143023e10340df81bd0a5a002430d81a702260fac183867709be2f143408ab7102106760a182db032204ac016811f01fa1c24220803083370b6c0a1820503360b240f4859c833707a445b82db025101de4e7879c806300c40cd8077033a1c3407e82d301ba090c3c7419d80621a440a1802d042901de34888b702860b6c03b802d05a6040445682c5043d066e0a182db0336114c4ad408b862e0b1a03bc077074a00241c08691116e0b6c58188ad12b61b74223870880ef00241c0808b074a1a4445b82db0dd62c0c44888ad12b500c6004814305b614b41088209033e14742b28563011600c40e1847d00ee0e2c1ef8267033a0c9c1c284450e110e162b380e50286069c00481bd070a)) (q (ReplayFast.packedGroup 6 0x264253882e813322cc19082ed16822d8c0a1406780ce044c0ed853f0c3e02d40f982ff0132146a05ac0ad003205ac48684c3105e12b401dc3eb1169006e09480b502550066056801902e614fc0ed801b040209dc028826d04f207fc0f9861f1802146c475803b02b2170200dc173015a019c08981db0a7e187c06c851b03fa173c1bc801b0dee1b1a06cc4d7003205cc056827704e200ac02880d9105a209c2d0861100660d4c220882081b302b400c817304ee01440ed853f07d60c1c45a817b149210c435a40518452225200cc173015a019c08981db0a7e187c0f981d50a3623ac2f6803b02b203dc11583e10d7600641b48aa7015e06ca00cc1f303b614fc30f88eb02b207f428d803b00ce044c056822b04da036435081fb00a20064468422b83fa17342e7858306f20f9c37b801a83fb09e41ee41b386f2173c0fd88d081ef1954426861f0a7e076c0b9851b0076080413681f311d6056413c806f03fe300407b8b16813300ec17e82770b9e080404c83790366006a0b9c17303fa224c05682ef094e208a032c06500522a7c5dd41fd83fa29a207cc22b01f1070630a860915720dda07cc6150e7a2eec0e0865d01f108ae2c885a314f107f605681db0a7e187c25382831492075428d85e7086219945044173815a05cc45884a7105a02b414181f3060222d20b9c17310221d944598b7b045505ce056844e80f706d400c807a815b11340ed853f0c3e075426b851b11d6179c1b380ef03fa24342588665015a220c4a988a8815b11340b9861f0a7e076c28d836711d603bc0fe81d50bce24342588665015a20844a9882e815b07542f3861f03fa2434258866503b614fc47584450bda019c08984570a360dac37486bd154e02bc05680ef06ce11341a58b8311150d2e30a84031206236431688610df6234425682c306b2069c0d788b5091a09d6541802a83fb076c29f88eb088a07542f6861f00ce044c22b851b06d61ba435e8aa7015e07cc0ac803b09ba135c226888f10fe215446881a7035e1cb4015834f112507ce29f88c282e714fc46181db0a7e187c0b9851a83671a94037417388ae11141b586e905fe00ec17e81890a7e06cc04c827502e60be422b844503b614fc0fe81a7089a019c08981d509ae1374272834b03e6134c258890d111e224c43f872d10a907ce1b586e3067211d40f98245090211fc1b983850c2200cc2ca8810870b225442f82c3111107ce23a845f08f20bac0f943739106223c45389730f2907ce0158b7b03e620340a1885f15f622221a7c53f03f20d2c134824d04f20624374836b06ea0f8c01e85cb0aea091c2848af30a210d2e2a885cf06d60f9437486a7003508ae1a588b0839715d42d081cb0b990816201862d12062cac0214067840a019c0ed853f01ea23aa033c20503b614fc30f8b4711d630040ea851b006e139c22e836b0dc60344033422987d6208a108c3eb1055083e3b28810840b081453b40db8032083c06d42058ebe0a7c47183090dfe18743bd41cb84e200aa0e2c36d0a4a0dcc26081d30b560d3a062c0c50716026c3ae821108060c243248804818b0a941c540a59172199c0e9872081370e2c152840d1302026c0a683850ead026e06289810ec202943b9809b0d061dda052c61300660d642d0847711f60294276825d1776226c08dc65d0562183a04dc09b018a1d7c27a811b0eb20a8446682e7056e1d5c06384a304660712062c75f081a26040e58767018a1dcc4c0876101361d642a982a1119a0b9c15b8757018e0714303864f04521daa0e2c61317ea276c47c40c580661d7c172802b0b4223e41cb409b93021d843af840d01361dcc06281c5039705341cb41c5806607142d0828908ee293c11f80a504561c4a062c09b0ee600cc3af82b1080e0fbc05284770395026e04d815f0eed026e4c087610ebe19e43bd8649071607e402787150ec6150c4c3830b05ca00ac1cb84a301360bdc41d86690cce024c2d7827d0909026e14482d70dfa0814199809b05621ce4455871302a600a4062439785ce1d5a1c9c2a70bdd0e2e1f58870870b0bc401541638c26058a1c1c47700550e06015849506a62fcc2ba8593079e13e41a3816286cb1664015435b85d620ba1a9c4950cbd0d362b181c516b10d2e33c882a866f081c015404d838200aa00acb2b103e18342038405078e0132005c0150016004c1a0433589e60d12193c62715d10b560e2802a83ef256c0fb42d38b0a1732167c54d14450b1e2f0802a85230a4401542a9951e0aa4162c6790f390aa615483ea856b100c47642a985521e0418485bd0c920a9c30f81f908b62c1c34e893f0ab6261c185829d05ca12cc2d7812f05c206643698c0685530024127875681970b9c06542938cf200243bd824f88b60faa104c0c701a60ad444585d30c26128c454852f122e15d41a3834a83df12cc55d417d84a6093a093c033093a11da051c1250146049a0a6c14d00560f14015897902fa167c0158683041207bc10384a3046623e42ba829305370b94406429389462d54492428d85ca1e82119c6130c0a193432788f5084d07be015820903de19343278b4e83df00ac341820711f215d406382e503de2032104c4a30586243c3098a510c26128c2028208833b06fc0ce4211888a1dba0bec59f005625e43098b3707d619e41a9802b0d0608cc0be80c705ca) (q (ReplayFast.packedGroup 6 0x11340f8406793ae04243dd8077115212b445a861302be22cc427854b036a041c19b845710c2019c222889680ef12b445a840d029a049c03b414d85d60532084c10907b1092e1ae8482841318541ac8947118904264eb8109109d05de2928176821312b445a844d02120d6c190814c82cf016c12a4109889a222c0838109115212b445a82b9024e016450581ab02f60b54093803305ba07241c18181032a293c25d809f14190426084840d095a22d429a832102ce0536178814d00b1059e25688b50a6a0b7427a89cf00b2128c2d680e5030a09442c581491052059c0f181cd0271041e1ec81f10a6a041c3dd82930ff107c61ec818b87d62e3a0b0c49700b1049e01984a30705043e29a8126820f275c4e780590ff212b445a8107109e0426226888a820f057c459854f105e103430984a3029a205415081610ef604241448107115222ac197832b036a043c15b842704120d1c27881f115c20b342ba860711f104260638963056e0e0c4e24107894609ec25b877b102a0a84309815f116607e4144814f029222a403581b510760adc10481090c2e246437d865d039e07c40838276821313c44f38109137e0cd40c94161830a0394108883b050104de0938058813b062c02c40938ef22254245881280b3291c3cd805907d6175202cc05908b61d5a033c40300fe0274233813c80b31754523879b00b21e3c309824d0f0205843cc82d90cf21e0c3ce83eb0c92019c09b832480cf024c12587330baa291c3cd824d0f021e0c15082b7018e0fac02c878f0c2609e412585d505b201643c784450f221d14082806684f301643c78425080611143c8424d8f06175454782c502c21e64125877d01261e54399833700b21e3c2de86490612099c3c8424b82c21e6415485d483ff0c4403a415982b21734125824d127d05863c182e90baa1a0c3cd40938f060b94523879b0066175402c878f02f619e41c183eb0d061fa4276809303fa09e40ff857302c209f2049c7830baa291c3cd80590f1e05ec01983830fd213b417c81350e061974049877d0cf21e74341879907d6192413e85b1016a188c3c087910c6a0ac41f7427d80b21e3c30a827f119509e62ea8a470f3601643c7803307061fa41f5825d06b2232a049c0590f1e291c3cd80330baa0e0c3f484ed0cf21e7430c86830f320fac0bd861506421c640fc82d5039209e4160826f03021e0c2d885370f121cbc4c3830b07c6024c13e85ce869b0bdc585434b8cba10921a4c3650b890ce630c830a8463100c2aa419f839208c20bbc52100c2067c0bb889084b70cb449c405980b21e0c12d8a8e85530aa43c14337803226a43554327856e2b845198656864b2c443c843238cfa0c8a13ac04d04e90c8e256815f11690c163098352860304743f6421f880202820fbc1f7043d068600b87b680cb0684211402b80ca00aa07cc0f9005508c61a6802a810b0214015409f813e00aa0a6c23102990bfe494802a824f049c0154209841200aa17ecbf300550be65dd802a815302a4015428b851600aa160c32500550a9e191802a851f142c015421b843600aa144c5d300550016002802a85070c14015427b84f600aa140c797005509e63ea802a84ef23f40154253936600aa04ac09500550946214802a848f215c01541ab835600aa120cbf5005508fe335802a847b23ec0154239929e00aa11bc349005508d63ff802a826b04d4015405380a600aa115c89b005508a6421802a84271b640154023804600aa108ca13005508164ba802a80d701ac0154201846e00aa0ffc235005507f6140802a83f708e401541f38b2600aa0eac591005501b6036802a83930a2401541bd848200aa038c071005506ce2d1802a834716940154195847e00aa0c0c247005505ee2d0802a82e706f40154097839200aa02ac28f0055005e40883ed008229a445883eb002e116c3bb4017802e0b74020cb7b1055005e02a80e5110e2dec415818500121fd414f817302d622c407180dd002e031c33c88b3088a224c15b81a702f60bdc49f81d30082085c030881105ca095c015860d0bee17fc3028409012e1b12020cb7b008105ee5bd882b08520cda0b9c17314d222c20b9cb7b042101565bd882b030a159c0928055025505ae179816587b600aa02ac05516f620ac00487f501de061417d82f708520ccc1e481651159023e16e808f030222ba0acc25104a624fa03dc29f009e24c40ed807b13e9050e2b181a28253116c3ae84450fda11343f58b2712e61d4c3c040f7847a00aa06dc7df023a1e8a05ac5b1003102b632286f080cf2afc051403b807602d403382e7015a187c29f844d088a19e406d82e90f35036e33980db05d2222206dc62d03b60a9c16080ef01ca100c102832709be0ba445340ad85ce02d401d86ff16da1e142268445104225cc411406783b622e44e681db11720ba445a82a711c6019c05a861f0a7e02b401d82b9151a11340af88b3057a00ac0c2813b0226187c44584a301ca16b413d85d30df622a40ca80db13e902d601d81db117202d406cc45b0ef502d637f80b50ec20ba433c8778816b116c01d40ad86720cf428c403b85d2076c15388e311721bfc05a803b0dfe076c45c82e9015902d603380ad909e0c1c416409987fa0ffc35e821280cf0be44bb401980ce02b400c861f09ae075448685e70962130c33288a91166) (ReplayFast.packedGroup 6 0x72416b8332817705840848353033204ac0928149070e02ec0b480ec83330584084838e81f703ec031882681f70ad414d83eb08b603ea08fc2f712d2047a07dc0fb0fe21a0c1f5824f0caa1dcc00481850f662034124844d11060dcc084898305ee0a0207dc29b01f504be2b6856b098103ee1f5845b07d6111414f8683114a1954027877306e620341f5824f088a192418488b905821a744c38339077202b409782e10332089436a86b909d20ab407d42b585ce2032143c185029e048402c827d137d097e1b7874884970c94038814e845b14dc2d882d2843b187c12f420b88320d844518b94823713b402682f9023608aa0a2c395028a161c2bc8244831b0a4c16c8177031a015419941778da2061441d82d905120ccc109810101c718e416c874102ed01b603680e3029d05de09289370719020e44a8083045903d63dc885f114e03d40bb8563074105de04687b910be158c1cf40f5914e1ee442f81d303da1fdc07a8895056a082c3bc40f5914e158c2e3817701e905fe2a185370a9e1534453808d0f72217c0bf8779074a074c0f381ed0fee082c44a82870bee102c2dd834282ff153442f8543114e153c3dc853702fe14b410e883682ef092c0bb421d80c20dec3fb82dd0322112c168801b01de192c10e8add037e1c6a1d2c5370a86229c046852d0a9a217c1cfc297112a11243bc417f8a9a217c2a188a70a6e0234296817f073d0e860468297112a0ad60878441111105fe2a6885f0a9e1ee42a188a70a6e074c0f581e703da1fdc0bf810f00c20ad441682dd116e067c2c680ef02420bc4071838d81ba1c6a0bfc5370a9e1ee42a6885f0a86229c29685c701eb1de40f687f703ce07ac0e9808d0b1a03bc07a889509820db41d0871b0b7605fc1c685f70ad60efc31b8307057629c21d0c7f703a6102c31b881311720a2a1cfc29704fd0e7617b849a83bf077c0a7438f871e0d4a1ccc4950c2602543028368812b184c0848abd01290e5e193884706090e3e0f1814e8713107458e438393021154473438180321be2166c7b900321fda163c2cd058e02421bcc4410fe6208a1bbc8a3027d0b6e17388088463113423740c5818a1d7a09dc231027601fa165c40d029907960f281330ec102c632482e1016219a212cc15f105907964ab81f90572036c16d89ff042e0794223881a847f20ac227882c842f0bc408441e583ca018411f821702022c0c12c82ca829701ac0a5436b896203bc31b4369821205842114367821225ba1aec0e90cb90d6e07080e90e1d0d5e13d892a86a704241a7c1610841017e1c7838900be0fd2197c5750c7e2b841a3816282db025432e4147887204ee0b6831880af015c071812a80e704ec0394059828e01620a5c14b00b105260a480588657127402c406b80d60162036c06d00b1038e071805881d303a402c4185830a0162193c4a300b1037606e805881c3038402c407180e20162192c4a100b10c7e2528058863b198426d431b8cc20c7a007c661001d0c6633084ca8623198426643078cc2170a033c30700cd0bf6295806685df132403342cd863a019a163c31b00cd0aee263806685270c64033428b8cde019a127c67900cd09062938066846b194c03342118ca2019a104c62f00cd07ce0da8326838f186433240158c2a00520cbc625032d028e00380a2813f072404f41518a8e054204cc33b013105f630a817c806300c4289411d8c9a04720d1c4ed0525022e16c808a8303184c2eb417f838e2b120b7c017057504ce22e824e823b163c5af410f83820822072c11d0e9610ac1b740a381be028a054c613093e0bf2031c13306422b3c176805900c6039417582e30a6a057c5bd810f03e620342a181a30c9e19645a880710c0a128c3098bcf027a107c07081a707760604054828b02fe05bc07641a385d604cc0338acf00c60394176805902be2dec190810f05c620342a181f30946184c29a804f04822d442028abd01c203a45d3813d046a0e040da84dd0bce137c4c781bb0c662f6c3144133959e018c171875f08b6106a072c8e708aa0ad41c54063959e0bb402c82e305d604cc08981f315de084407282b500c60b12099c113159e0bb402c82e305d60c840f9813300ce176c03180e50a6a0aa45e781a311bd04ce56782e305da016417581f315de0bbc2da867507062044406854308360ad4309897301ca23e4120857511be10140e68133068e024457084f9131e137426f852706ad07ce32681f311f2239c15a844f0a060b1620d8066858319e45838066807318541d1842c806f00dc01c858d0e450ad622688e682af115c429412f82ae04ba0e7c3b3076a13fa07bc1cf01ee15bc0c042a9880a121c211414f829e01620c7c05d031e04aa149c1d505f106de0db857285130b94409427f888a225213ec49100b1071630c81c484f7123c02c40a58bfe182432480a4803f12fc00f847284f3187c15a424f91aa093c46442778c2a124c4cb42578612095a130c35d058d09564fd89ca84a30984473424d835e23420f8c5f70be2131426a41d985ce1fea0ebc489093223fa0d4c2f310bd062e56687b8814703f4051418788062caa0bec35902ea09d2093c2e505e6204a08ac18700b101d60be815d00e90426072805881b3016432e81d880cf0f640c5806701b1041e019838280ef06a40eb88d1022a1632033c0671116)))) (q (q (ReplayFast.packedGroup 6 0x103c36b85ef09be009c3fb82d902ee063c15640278d3a0c2434a80b08043009c446802700ea115401082b480eb02840068251004e08fc3d187fb160e156c14e84510882206c0b3882280df03ec2bb857f0142186400186490d3a0c24185855b0d2a0264155813b0a8a13dc4684027804e28a401380cb013a000c0b24027839e098c05080cb013a000c013800907d6089415a8813023e011e22e885e804f0284065809d0006186402382dd0452009c14f83eb05ee0afc07782d10559011e15a804707d6028407d8619061601f43a787f701a61b9c58388d1053206b41d3404787d6204a013c3eb0fed0086050800d04a2008458a400d80c6003450d802701f6152c0068063105a03ec01381b5092a184c0068003027a0cbc3028304801b129c0068a6900de003601380fb0a96028400680cb032202ec16c804f06a60d1c25383eb0226103403a874f1092204c3fb81b50dce1924583830911a20c3c133869d04fe19a444a8ae10d2a02bc02384b90afe0fda03ac3eb1161003600682e900de129c408406f804e03ec2a580a10c7a06d42be88310bda07ca006c00d00970fac024c4a71161003615a80fb004e06d42a580030142035403c84e100a6024c15c804907d6058404e874f102619241508339056e0034063842102920d1c09684fd122e138c59986d711ae012c03782e080930dd407d8027014203540da854b0c320c8420680cf05ce0fac15b874f0bd217b4151883109fa15fc3468047009209b42e486670cca0574189405382660ad2013c0271322009c1f5839a804f014c01380a70caa01d45b640a780ea000c031882d092a06040bc870f03b20e6203ac0cb02dd009e01380751119009e02980750142018c4168027092a184c3958817038603ec2a1887100061fec06582a10672003432f85750c7e101455e8163027a0d6c1a381ad09f2137c1d381bb0fbd01d606880ad038603ec2be83210006028417489ad05ea1c9c23a8075014d02b60e180fb01a215f4050800303920c84029840d0dce0ba44d682f50ebe1c9c3ee847500ea02b429085ab01e603c44228065098217c423d819681e7148421a821b0ea20dfc50040ad81f602842be8543000605640ff80ac81e303840748345067e0d045008370815b0a7c07d857d0a86028430c8c0505ea26b415f8a15015a2bac07880f308c212f414287010e0a0eda068c1c30142000c0e4805307d6024c065881305ae047c04e8332812702841f587f710260c24583864904ce024a029c05301960662029c06303c2014c41684950c26028415a8003019603440f283970846101431f40b781c203a438d405383860284065816100a60fac0a887f680a70274050800305ae0fac112881305ee20ec32482a1047601ac0a581ed029e04b405b805305c21c6c19a822302e6069203ac0fb014218642a1857d0c7a000c26f85b1161601d452041e185d204cc3af40a7813a0b5c11281ed107601ac02982d3029e03b407080a7040a2442068c7df01a21fea0e1c1c3111a073e25381a08387068403184a7047d06e62268b7f03421134231414788d2051c21941b1863e0e320b7c2dd0385000e179800282a3204c1848279012503462a082791045007651b843c8007000c07d80d1037223cc122400384b203442e3816f01f616040dc800304e206c412a8151039e281c1818af1003a302a001c24504b2000c07d80d10b02171c0b781b904aa0ad40318b3103c20a5e004826387d61ee20f0c0fb037203442e3816f0b02008412a88708043110406d400381f606e406888d1018e0bc41818347000605341a78888800703ec06885c702de06e42c080a10c3213ec27188d1060600840ac8c05053e24c458d80d3019a110400186970d9e1aec0f08aa684b31134122412f898204bc14b8263060d070e0c2836082cf16ac3318a7d0a5104ee3248392814b0db4184855b0d3a02941b540d185e6096203bc619053e01dc06881c280ff04ec0b3807e84b30b9412c88110d06204a14ac1d3011509660318259105509160a6828883a3091416f406f861a01ba0b3c27b08da0522050c29b08b603ec0b381d10a960a6c0da8295089a15f44e4846b1326138403c84fb0c8211fc2f6824501420adc38586e100420d4416783e304da16dc2e5429582ce1b0c175407b836a152c03d41d182ce0bd40b3838705d60a6c1a181d10646289c17488070f420614114810906c20b1c12583f100d60a520e8c167144e059c17582dd1451059e1b986d106e6059c3bc845b0535059e1c382eb072a0dcc07d81850212059c3dc854b03a21fdc149828083a30e541b982eb070e03ec14d81d10517115c42f41178482045c17e83ae84ff24fc5cd82fa83a304240b387b9009e06d419188b1066e152c0c2824b0ac2074c13f824100fe0db414582bb087a045c538407b83a201ea0b3c18500120b7411481670fed0e5614d8373071f1134444438d84fa1cc21c5c7ad00121faa1c3c12706e7093c1754361821220a2175c36112f20bac1b0c0630536116c3b081d916da0d0c58a86130bc60c9c084865f157a18fa1a1c44d053505be07d854302dd0a6e033829a85a701ac0a5886b029d07d6080808b03ea0abc58742c18246212c0a44199822a06620dec9c103790ad61c58778855b114442f429b911a018c124c2c51059059e17b8167058d03ee07d8676844b) (q (ReplayFast.packedGroup 6 0x61a024c13b0fc500ae03280b3084a1cec0578a9880432db403b802b0fee008403e821701ea0bc4046806500920da40b0835306ce17fc09c80a104bd03d610b84a7116205fc0c8806501ea053c3dc827103160bc4022816106ce0b0207ac065055204ec046816d015a03542b582f1011a01941b4816106ce17fc238407d8fee008425386d1004d00861448445112a100c01082571025009e08481610272009a015c02b00ee01f407a82f300ca013404b865d05ea0da207ac2f302760bd401340c99182078c0d0407d8056134201fc065015a044406a402b80ee0bcc01f808d00ca04b403e81bf031e067404c804d094e0cfc17a8445030a0ba440480df00ca149407f8a3b06ae048c18c8087005501de064828900ed0326179807781ea07343fb874f11621de40bf81e1034e06ec46887b90192242c03b41e18ef204ec09941cd839a07820f1c8c106a9077e174868e83ab200422c875e839b019403c8081027615d40d3804d012e19744d68475084e1b9c43e406f8cba01e4032800b06820bd4070806e81eb04b407a81cb82661de207ac12d03c1000e10580028023004407a411b8236000a09bc1370005070e13b80028347068c00141c184c2000a08ec11d000503960728002837f0d24001410f821e000a0c3c187000505f60be8002805700ac0014097812e000a0ddc2d5000506e61378002833f067c00141b58382000a0d9c22b000506b60e5800282f705ec00141ab8356000a0d2c28f0005067617c800281f303e4001404d809a000a00ac015000506661c28002820f041c00141979656000a0c9c2a70005063e11b8002813f027c0014183841a000a0c0c19d000505e617f800282eb060c00140818102000a019c033000505ce0ba800282df19c4001402f805e000a0b6c5b3000505a61bd800282cf2c2400141438286000a0acc9a70005055657d800282a31cb4001414f8a46000a046c08d0005052e3158002829315a4001413d89d6000a09dc3f3000504e640f8002826b155c001412d8506000a092c559000500fe01f8002823f09d4001411584a6000a088c247000503f62998002804b00940014035802200d207dcaff000503de45d800281e7097400140f1847a000a077c239000503561af800281a70b0c00140d1826a000a067cb2d0005033652780028197251400140c59442000a05dcad7000502ce39e80028163236c00140af83aa000a056c50d000502ae0df8002814f157c00140a38366000a050c505000502662838002812b143c001409389de000a047c4ed000501fe357800280fb0d94001407b8c22000a03cc359000501c62b1800280cb18540014039800613c40468615007e00e414183650a0e0dbc17c8155114616e406f80fd1226064c00940498006043c046852311b618541b480490bfe19741b781e70c610126001852505ba04240c2808f024a22bc45680ff03d619b2013c003032218540848161029201b44778169022203b2010c003011a02042758283025d004627a8002801b002416c8745020a028c3a086a2800b0bd436840038196000c00280a1001a057c18e400d96da000e001833d0676028455b87fc8007000c22d800480070014050804900e2000c006809b0d0618d40138776801b0ae4050800d030a0b643418065110e0e2c403864904760bdc0108332800729dc0388003000a02840c282d9001201e408484d105220ccc18a883b062e01ac0a7805904f604e4003801101ed01e60018071030a0b64050800d000a13441488333107601ac055815680e30124050807100f21d743418777160e1d7a03cc04901f601c400280a1001a01943f5807b037201d6583880680e329dc0248075014218840018185021201e4038807d053e1ee416e839d045101c6190800500e2028203ec0a10c7a03ec0c281090c42137c14f85ef05d201f40ef816f0f4101f600180fb000a02842228185001a11d44d6857b0b121e8411482f7057e0ee4059821e80f3012407d807900f61fda03cc049064203ec0da86ab00f615f42df4075801a03ec3f5807b00e901260068005014201e427880490d06026c0c282d90012019440387ad110e008419982f7062a0c5c4c1887f0336055a03cc0050142012403c8065088a1dbc29280c480cb184c1938003030a04240a7806d00ca078c0e684270c0a05b2032c1090c260c9c119809500c901e600687eb000a0284222887f0c32055c00680a1014a201a038c0710b7d01d600280a1037201c62e384d080df09ec213404994ee012400280a1001a06140378889112a042403f828a80df01240378185021200140508457118e01fc426406f801a2e02024c4450009009e3af815b0edd008600180fb04d2084c14a8ade801b1134002c00d000a2e04006800507d62c52002c0210caa00145b640218196009c08a8005004202840068251047e20b419587fb054203ec0da854b00922b8420982b68093000c3fd80a101f61924089872b102e152c30c85750afe15dc0da82a100de0adc3ef80c7019a2564207814f029201c40968a7b0cbe17dc5f68411079a0de42588464804f001422a8870800b012401380cb013a000c0028a688093009c05080fb004215f44d6854b15c21054539402787d601241f580a10196008407d81b500f2115415a854b09c2000c30c874f10261924150830b17da0adc06380cd12b2) (ReplayFast.packedGroup 6 0xc00e8289000201e40328375001a024c026811f02a2101413d88b1102606640ad8020801b000403c8065016e061c00988950fd2023c0d180af0cba055400688b11026056c10482110c1d007600e82f300f2019408f840504f6034c03f4021841208d40c1401d85e60ba400e80e901c2244200ec07905d201940c3801308ea0c9413d801d0412006c46f80af0422046c04a401d80020ba431e89ad0aea237c404808f096a0554520881080070004001807900ca0dd400e87790fee1ee414f81db043a22540cc818704f6031c05b824d023d007622d8a268037180c305808f0be9004e03284270bfe019421387390c121814202865d033a068c05185f480230b5c0c08071039206ec0628219019627ac1a281e90bfa2892001c00305120bcc001c181037605bc07480b701c22212000c00300022f9a001c0010036004c03782c502be000c00840138036000c0008b15089a04da000c01b00020fac22680030485001e18589870289000600d83eb000211340a640018002008400d801307d6001c226810702f60fac00188530362110c0d9802910fd004e1f58683002605341ba8207003a0b942a782bd03a610fc01a401d803a0a32009c13d05b201ec046817b029605240e08377009a054c035805d01ba0a1a003c107063e09f40bd807d09e2000c00382b100260d8c0ba80f3017e030c05c8a3f10f2016428f805a8037006c5b6401d81ca01840b4401b800a008400d801d024e0004149818505b2002419983290425007600d8021030a000416c84f1011a186401281770512038c02a8813020a0ccc324836f05ee0b2400e402585e6061416c832109e2000c5c08069004601b40fe8055027e28941578884803700840c2800105b2000c012888902ee0224043819b0035009609e8021030a000416c8057004a0bcc190808d0046015409f83770bf202640fd80ac801b17e415881b301290006024800d058a000c024800d089e013c0408b15008200044bc408180920fac006404f889e000c09b83eb00232c54020800103b1003600686d105ea00365b6800d0092019a006cb6d024e0044024800d004a0ab404e83210006008c02a821310de00e4220884c8073040c12d400d96da00440018049001a0bcc44487b9094e22c40bf82bd03a604d400dc441112900361908011009e0124010800d0fee204c052869d0ab610bc028400d894e0274190800316fe008c109800d00062dfc174843a801b07c4006401196da01240338b6d0022012400d803905120bcc01cc2dd013a053c001808d007207240dd822904ca021409280f7019e07ac1b8831b03e20dba00dc14f0092006c15a87f710260c240468aeb112a149410a401b813a0bcc0018165170100465b6804900ce2db40018049013a006c00887eb02d61fda00dc09d029e0b74030801b00ae224405586ec8023004425380168023053c040837503f205ac008408180060234403876d06122bac0e2887e80fb00cc03d865f00f6000c046814b078203f2037c00317a10096001888900062dfa006c02500190126024844d00dd016e100811c805300cc03d865f0006023404a853907820d8c1c4817900520cb4198805b042501be037814d02f501be001846f00f60454006815680b7040c09040398006053c0dd81c905ba069401c82190a720e8c0de4039833e00e2024c003071e0ba4001803f889a201a01cc003029e072416e81a502ce0d8a012c08d027a04ba010c00310dd0036292808d027a0db43a481488007000c1658003001a2f5406a400d800605ec03b83eb01020b9c347400396da000c14482f3000700940068003031a0094006829300720c8c001802101920ba417a87a1030a0424140403980060b64040813b009a025c0fd865d0666065c08c8638804b049c006802501fe0094006881305c620b401c803f051500960068b6d00060c8c012803903be00fe1208003011a04f409d80a10e92013404b84050682037c0cb40398482000c032808d05ba053c05881bb039200fc1108219080a08d402d81eb03ce183c1638091116e0ea406080bd05de05c2010c003021e0392006cb6d00920a24010800300920194006803910260b9c268802680930bcc010800300ca003401c84d1004b0bd401340218042186403e87e080070124012806f00c6093c01984f100ca10340a6810702f612345078003023603ca037ca7716da009422d8066804b012401284f101360b2c037407780660194193865e80df00cc0bd8305011a05ec04084f1020e05ec0198065091a127c0018459012a046c5b4404788ae1e9a012ca77024e01dc0128047014602bc53881730265011e0408046804b01dc099806500f2020409e813b02fa064c05180af012e01bc012407780ee1f8a059c2e9017501de093812d09a1012603b80490166212203bc0f500ee04341624115829a06aa086c2cb02f60204031824f174901de07a8077009203fe0318067105903d601080b3859602ca06ac327020d02ce0bd803300ee0c12024c0490fc2187c19e833b0c861ff203ec29f044d012632a80210092019c5b6404994c200841208049034e0bcc46882e9018e0bd403e81d48143025c02681bb0482023403287490682045404c80d504220bf40db811680fb025c026865d037602340328079010204f421380a3015e1d2413d800a80ef22fc3f18403021a))) (q (ReplayFast.packedGroup 6 0x2c0018b148017002c2068005092a0534083400b881a002c00682ed000a003c001800702f6019403c81b5038203c44ff834a8013000c0048040801f000c5d2400780c6000c0ec8003001e001c00882f304910046001800f026e2daa007c00308b61d82006c003081a00845b6400b85e60912003c06300060764001800b000e0e0c4bc400780160bcc16580068017002c004800f001a2a02007c003063a04da006c00300160e0c50d400b81aa00160028006801300140af8007800620da002c88d0007002c033800b000a001c0048001009616c40fc861b0006010c19083eb10be0b344098649088e199402884b1028100260008007000a07e40058003001a171c01e803b0002003405a8b0b05ee0bd400085c7032214fc0fc8003004e2984009828101ba02cc01740078016001c0018052800f000c0038008801b129c5344009800218f4005800914820bd417984b10b8e195443780191099002617980010012002c0018043094e224c31a82f5001a07f402a810b120621ba006c003064202740118011110d0026002800b094e00d43fa40058016000c002800f002a073c0018009088e00340004015888e1e9a007c003000a001e2158818800b00040058015000a001c3d780170601001e00782f300020fac3dc8009000d003e00083eb001e0a5c003400f85ea00041f58191001e0a5c3dc87f704520bdc0ee400f8b8e009c0c880030642003c3d6802300aa00e4109400f80020d341144005802a002c002873f0036003c1f5889480370c8402882f500020c840288b0b05ee1ebc04e82250fda005e5838808800b002c00283eb024d001600b800b07d6001200bc00100160fac00a85b10b8e005c3dc863d038e12c44378019813a000c20181610022070c076805507ad005e1f58003039200440e581c9013a0c840118b7e802300040218065080605840e18a3d0022034452884bf11e22d2c2fd801e802b068400584a6801f00042c2863d045a08ec52089ad04d609cc0ae8461031204c2005c00b049e003a009c001030a0b6400e400d8fca2c1c400400b889a000c0ab8013001a002c000800300862a940048031002a005c03b8019088e0b6a00cc00110aa056c40040158002000c0218aa5002a0064223868311250066001897e802b000c34180d5002a217200bc0010b6215d40d68adb0f4d004e5c0800d0016004c00a800303510056000800300862a942238570802700040018043154a004c17a885f088e2252009c0010006010c55282d902260614268829106660bdc18b83110026217c223808280272cfc426401180ca0362006c001001e002c009800d001e002c0098015000216c400183910c4200dc6008017025200042d88391003200443d34017800216c400180d505ce1f740008019008d005600780030d06115c42e40138002005c00980750fd5004e16e814d000200cc0bd80d5015207240dd8179019a065403984bb013d004600086210b6207bc1f18adb0b9e03ac2c3857904e607441d8400f80060a2c00181de8017000c3f1400780521fda001c00307d6000c1278011001e001c005801b05e2005400982e708750056001817b00f60054082863510f2182c0e08bca8037002c0c280150461004e000887f02b6201a005c00300f2011417880010006002c0da807900f605ec07881c1012a197421280df01ce056c05d4011801e004c0018079036a00440b180490089001e007802b0006093c00382f10099001e009801b00020b740308071030a26340fb8269009a004c2d885370c3630040f785cf07ca00dc003803e809b004c0cf801b889a006a015c02b049e000a015c0010006003c03c8045002201342d882f1000206d40a18079000601ec0bd810701e2070401583ab0cba12ba026c079008a058c0da804985e203e2022c109064e1082007c00307d6000c007824e805b18d4019807b0bc9005e3418016801f003c152401b80021eb405a87ea802700442268886801f000c00788bf001701e4019807b0806034c0c38635091a127c0a3801b0016183c079802d10d1003e45f8011001e01e400180d3030e031c00980010b62031c1938079005603cc0d382e712d500ae000849f091a0e0459a401392021fd452d80f280231a0c001400f80061a0c009800f05960042007c001001e01c4206803300f6053408380a901de123400d4021829a0352009c1b900e201e4069848d093e002c02f400380261b44001401385ea000e00982890006019c0008021033e1ee400184a7116200ac4448321016a1fdc117844100a1004e1798012807709c4116402b8212058409c40138002000c010802b0a7e0274190801300760b645c0802304d2084c0458101158500ee5308003094e00840158067006b000405a820e80570bcc0cf8a28804b2c1c0004021804a0a2401280030ef2008453f4029960e204a012c00305e621bc010c06500f205840be842106ba107a00ac2d90c6a0414517805d106a0aca001c003089a005200ec33303fa07d410940158002061400e88890286042400a87b9116214fc00981af04e20af410181db008a1fdc16c812a80270614009401d85e6007200ac0a700ca01e408480fb02b21cec3a18014803b06140098b80801b1eb400687ea8027019403c8109036a065c39d874304960d5c30684070bea06cc015400d8076201a001c44d1702) (q (ReplayFast.packedGroup 2 0x1104005400180060014006800f0f46002400882f1058a001c001800100161e8c00880d700f6171c05a87df020a18d4083847503ae023c01681b301e604441a3803d06fa0fe420b401186560b14000803300f614dc2d881ad0cbd003e0028009001a0b140058007000607e422080db004a1fea006c44d0017) (ReplayFast.packedGroup 0 0x18c00180011046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479176 : (runProg 6 (evenMask 217) (s2479176,get4 s2479176 0) p2479176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h58 h60 h64 h90 h93 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479176 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4053 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z995 u28 28) u148 148),Z2086,(R u121 Z2938 121)⟩,⟨⟨(R u7 Z316 7),Z4133,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1210,Z2344,(R u128 Z3304 128)⟩,⟨Z525,Z1560,Z2573,Z3753⟩,⟨Z790,Z1851,Z2766,Z3963⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1022,(R Z2165 u108 108),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z362 71),Z4152,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 (R u26 Z1242 26) 57),Z2373,Z3351⟩,⟨Z593,Z1606,Z2641,Z3902⟩,⟨(R u65 Z847 65),(R u101 Z1891 101),Z2797,(R Z3983 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4091,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1125,(R u60 (R u44 Z2226 44) 60),(R u57 Z3111 57)⟩,⟨(R u65 Z430 65),(R (R Z1365 u28 28) u155 155),Z2412,Z3445⟩,⟨Z685,(R u101 (R u65 Z1698 65) 101),Z2657,Z3924⟩,⟨Z897,(R u101 Z1936 101),Z2853,Z4002⟩⟩,⟨⟨⟨Z187,Z4113,Z187,Z187⟩,(R u71 Z1172 71),(R u37 Z2278 37),Z3211⟩,⟨Z473,(R Z1473 u157 157),(R u57 Z2493 57),Z3635⟩,⟨(R u71 Z736 71),Z1758,Z2686,Z3945⟩,⟨Z940,Z2025,(R u57 Z2920 57),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4057 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1000,(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z321 71),Z4138,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1219,Z2358,(R u128 (R Z3311 u124 124) 128)⟩,⟨Z535,Z1566,Z2589,Z3774⟩,⟨Z798,(R Z1865 u108 108),Z2770,Z3968⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1053,(R Z2169 u108 108),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z368 71),Z4157,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1251 57),Z2378,Z3382⟩,⟨(R Z597 u108 108),(R u128 Z1641 128),Z2645,(R Z3908 u93 93)⟩,⟨(R u26 Z866 26),(R u101 Z1898 101),Z2802,Z3988⟩⟩,⟨⟨⟨Z155,Z4099,Z155,Z155⟩,Z1129,(R u60 (R u44 Z2233 44) 60),(R u57 Z3118 57)⟩,⟨(R u26 Z443 26),Z1384,Z2424,Z3475⟩,⟨(R Z701 u94 94),Z1726,(R u60 Z2661 60),Z3928⟩,⟨Z909,(R u101 Z1940 101),Z2863,Z4006⟩⟩,⟨⟨⟨Z285,Z4117,Z285,Z285⟩,Z1182,(R u101 Z2307 101),(R (R Z3234 u64 64) u191 191)⟩,⟨Z484,(R u30 (R u26 Z1507 26) 30),Z2511,Z3651⟩,⟨(R u71 Z746 71),Z1773,(R Z2698 u124 124),Z3949⟩,⟨Z948,Z2048,(R u57 Z2925 57),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4061 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1009,(R u44 Z2130 44),(R u121 Z2977 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4142,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1223,Z2365,Z3319⟩,⟨Z545,Z1572,Z2593,Z3866⟩,⟨Z803,(R Z1869 u108 108),Z2786,Z3972⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,Z2188,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z398 1),Z4163,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1277 121),Z2382,Z3388⟩,⟨Z626,(R u128 Z1652 128),(R u60 Z2649 60),Z3913⟩,⟨Z877,Z1905,Z2811,Z3992⟩⟩,⟨⟨⟨Z163,Z4103,Z163,Z163⟩,(R u7 Z1148 7),(R u60 (R u44 Z2237 44) 60),(R u121 Z3142 121)⟩,⟨(R u26 Z454 26),Z1391,Z2435,Z3506⟩,⟨(R u7 Z710 7),Z1734,Z2666,Z3936⟩,⟨(R Z916 u90 90),(R u37 (R u7 Z1971 7) 37),(R (R Z2885 u64 64) u184 184),Z4010⟩⟩,⟨⟨⟨Z293,Z4123,Z293,Z293⟩,Z1195,(R u101 Z2322 101),(R u128 Z3246 128)⟩,⟨Z496,(R u30 (R u26 Z1517 26) 30),(R u121 Z2525 121),Z3666⟩,⟨Z754,Z1814,(R u101 Z2740 101),Z3953⟩,⟨Z961,Z2058,(R u121 Z2930 121),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4066,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1018,Z2148,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u7 Z341 7),Z4147,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1227,Z2369,Z3324⟩,⟨Z573,Z1586,(R Z2618 u179 179),Z3897⟩,⟨(R u1 Z823 1),(R u37 Z1880 37),Z2792,Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4087,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1115,(R Z2220 u108 108),(R u60 (R u44 Z3060 44) 60)⟩,⟨(R u65 Z422 65),Z1341,Z2394,Z3425⟩,⟨(R (R Z651 u69 69) u93 93),(R u37 (R u1 Z1672 1) 37),Z2653,Z3919⟩,⟨(R u26 Z882 26),(R u37 Z1913 37),Z2833,Z3997⟩⟩,⟨⟨⟨Z183,Z4108,Z183,Z183⟩,(R u71 Z1163 71),(R u44 Z2241 44),(R u128 Z3186 128)⟩,⟨(R u26 Z460 26),Z1426,(R u128 Z2475 128),Z3545⟩,⟨(R u7 Z722 7),Z1752,Z2677,Z3940⟩,⟨Z922,(R u101 (R u71 Z1997 71) 101),(R u128 Z2899 128),Z4015⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4129,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1201,Z2332,(R u128 Z3294 128)⟩,⟨Z512,Z1554,(R (R Z2562 u58 58) u178 178),Z3701⟩,⟨Z780,Z1825,Z2757,Z3958⟩,⟨Z970,Z2064,(R u121 Z2934 121),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4054 u93 93),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z996 u28 28) u148 148),(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4134,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1212,Z2346,(R u128 Z3305 128)⟩,⟨Z526,Z1562,Z2578,Z3756⟩,⟨Z795,Z1854,Z2767,(R Z3964 u93 93)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4071,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1023,(R Z2166 u108 108),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z365 71),Z4153,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2374,Z3352⟩,⟨(R Z594 u108 108),(R u30 Z1608 30),Z2642,Z3905⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),Z2798,Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4092,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1126 u94 94),(R u44 Z2228 44),(R u57 Z3112 57)⟩,⟨(R u65 Z431 65),(R (R Z1366 u28 28) u155 155),Z2414,Z3469⟩,⟨Z687,(R u101 (R u65 Z1703 65) 101),(R u60 Z2658 60),Z3925⟩,⟨Z902,(R u101 Z1937 101),Z2856,Z4003⟩⟩,⟨⟨⟨Z188,Z4114,Z188,Z188⟩,(R u71 Z1174 71),(R u37 Z2291 37),Z3231⟩,⟨Z477,(R u30 (R u26 Z1501 26) 30),(R u57 Z2497 57),Z3644⟩,⟨(R u71 Z739 71),Z1760,Z2689,Z3946⟩,⟨Z943,Z2028,(R u57 Z2921 57),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4058 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1002,(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z327 71),Z4139,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1220,Z2359,(R u128 (R Z3315 u124 124) 128)⟩,⟨Z538,Z1568,Z2590,Z3820⟩,⟨Z800,(R Z1866 u108 108),Z2780,Z3969⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4075,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1056,Z2170,(R u121 Z3036 121)⟩,⟨⟨Z386,Z4158,Z386,Z386⟩,(R u57 Z1253 57),Z2379,Z3384⟩,⟨(R Z598 u108 108),(R u128 Z1642 128),Z2646,Z3909⟩,⟨Z868,(R u101 Z1899 101),Z2806,Z3989⟩⟩,⟨⟨⟨Z158,Z4100,Z158,Z158⟩,(R u7 Z1135 7),(R u44 Z2234 44),(R u121 Z3132 121)⟩,⟨(R u26 Z446 26),Z1388,Z2432,Z3500⟩,⟨(R Z702 u94 94),Z1728,(R u60 Z2662 60),Z3930⟩,⟨(R Z911 u90 90),(R u101 Z1941 101),(R (R Z2880 u64 64) u184 184),Z4007⟩⟩,⟨⟨⟨Z287,Z4119,Z287,Z287⟩,Z1186,(R u101 Z2311 101),(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z487 u90 90),(R u30 (R u26 Z1511 26) 30),(R u121 Z2516 121),Z3661⟩,⟨(R u71 Z748 71),Z1787,(R u101 Z2729 101),Z3950⟩,⟨Z950,Z2054,(R u57 Z2926 57),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4063 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1011,(R u44 Z2132 44),(R u121 Z2978 121)⟩,⟨⟨Z334,Z4143,Z334,Z334⟩,Z1224,Z2366,Z3321⟩,⟨Z546,Z1574,Z2594,Z3868⟩,⟨Z809,(R Z1870 u108 108),Z2788,Z3973⟩⟩,⟨⟨⟨Z88,Z4081,Z88,Z88⟩,(R u30 Z1087 30),(R Z2217 u108 108),(R u121 Z3040 121)⟩,⟨⟨(R u1 Z402 1),Z4164,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u30 (R u26 Z1294 26) 30),Z2385,Z3390⟩,⟨Z629,(R Z1653 u94 94),Z2650,Z3914⟩,⟨(R u26 Z878 26),(R u37 Z1906 37),Z2813,Z3993⟩⟩,⟨⟨⟨Z179,Z4105,Z179,Z179⟩,(R u7 Z1149 7),(R u44 Z2238 44),(R u121 Z3143 121)⟩,⟨(R u26 Z456 26),Z1392,(R (R Z2459 u64 64) u176 176),Z3519⟩,⟨(R u7 Z713 7),Z1749,(R u60 Z2667 60),Z3937⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),(R u128 Z2887 128),Z4011⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4124,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1198,Z2325,Z3251⟩,⟨Z499,(R u30 (R u26 Z1518 26) 30),(R u121 Z2529 121),Z3670⟩,⟨Z768,Z1817,Z2748,Z3954⟩,⟨Z964,Z2060,(R u121 Z2931 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4067,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1019,Z2150,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u7 Z343 7),Z4148,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1233,Z2370,Z3325⟩,⟨Z575,Z1588,(R Z2619 u179 179),Z3898⟩,⟨(R u65 Z840 65),(R u37 (R Z1888 u5 5) 37),Z2794,Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4088,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1121,(R Z2221 u108 108),Z3105⟩,⟨(R u65 Z424 65),(R (R Z1362 u28 28) u155 155),Z2401,Z3427⟩,⟨Z652,(R u37 (R u1 Z1677 1) 37),Z2654,Z3920⟩,⟨(R u26 Z884 26),(R u101 Z1932 101),Z2839,Z3998⟩⟩,⟨⟨⟨Z184,Z4109,Z184,Z184⟩,(R u71 Z1165 71),(R u60 (R u44 Z2242 44) 60),(R u128 Z3187 128)⟩,⟨Z462,Z1428,(R Z2483 u108 108),Z3610⟩,⟨(R u7 Z723 7),Z1753,Z2680,Z3941⟩,⟨Z926,(R u101 (R u71 Z1999 71) 101),(R u128 Z2903 128),Z4016⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4130,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1202,Z2335,(R u128 Z3298 128)⟩,⟨Z515,Z1557,(R (R Z2563 u58 58) u178 178),Z3703⟩,⟨Z785,Z1831,Z2758,Z3959⟩,⟨Z982,(R u57 Z2067 57),(R u121 Z2935 121),(R Z4050 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4055 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,Z997,(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z319 71),Z4135,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1213,Z2351,(R u128 Z3306 128)⟩,⟨Z529,Z1563,Z2583,Z3757⟩,⟨Z796,Z1856,Z2768,Z3965⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1046 u5 5),(R Z2167 u108 108),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z366 71),Z4154,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 (R u26 Z1245 26) 57),Z2375,Z3353⟩,⟨(R Z595 u108 108),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2643,Z3906⟩,⟨Z859,(R u101 Z1895 101),Z2799,Z3986⟩⟩,⟨⟨⟨Z141,Z4094,Z141,Z141⟩,(R Z1127 u94 94),(R u60 (R u44 Z2229 44) 60),(R u57 Z3116 57)⟩,⟨Z436,Z1379,Z2415,Z3470⟩,⟨Z696,(R u101 (R u65 Z1704 65) 101),Z2659,Z3926⟩,⟨Z903,(R u101 Z1938 101),Z2857,Z4004⟩⟩,⟨⟨⟨Z190,Z4115,Z190,Z190⟩,(R u71 Z1175 71),(R Z2299 u173 173),(R (R Z3232 u64 64) u191 191)⟩,⟨Z479,(R u30 (R u26 Z1505 26) 30),(R u57 Z2499 57),Z3645⟩,⟨(R u71 Z742 71),Z1761,Z2692,Z3947⟩,⟨Z945,Z2031,(R u57 Z2922 57),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4059 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1004,Z2117,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z328 71),Z4140,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1221,Z2361,Z3317⟩,⟨Z540,Z1569,Z2591,Z3823⟩,⟨Z801,Z1867,Z2783,Z3970⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4077,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1073 u69 69) u93 93),(R u44 Z2175 44),(R u121 Z3037 121)⟩,⟨⟨Z387,Z4160,Z387,Z387⟩,(R u57 Z1254 57),Z2380,Z3385⟩,⟨Z599,(R u128 Z1650 128),Z2647,Z3910⟩,⟨(R u26 Z873 26),(R u101 Z1901 101),Z2807,Z3990⟩⟩,⟨⟨⟨Z160,Z4101,Z160,Z160⟩,(R u7 Z1137 7),(R u60 (R u44 Z2235 44) 60),(R u121 Z3136 121)⟩,⟨(R u26 Z450 26),Z1389,Z2433,Z3501⟩,⟨(R Z703 u94 94),Z1729,(R u60 Z2664 60),Z3932⟩,⟨(R Z912 u90 90),Z1957,(R (R Z2881 u64 64) u184 184),Z4008⟩⟩,⟨⟨⟨Z290,Z4120,Z290,Z290⟩,Z1189,(R u101 Z2317 101),(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z491 u90 90),(R u30 (R u26 Z1512 26) 30),(R u121 Z2519 121),Z3663⟩,⟨(R u71 Z749 71),Z1799,(R u101 Z2732 101),Z3951⟩,⟨Z952,Z2055,(R u57 Z2927 57),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4064 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1012,Z2135,(R u121 Z2980 121)⟩,⟨⟨(R u7 Z339 7),Z4145,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1225,Z2367,Z3322⟩,⟨Z548,Z1584,(R Z2615 u179 179),Z3895⟩,⟨Z811,(R u37 Z1873 37),Z2790,Z3974⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4083,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1103,(R Z2218 u108 108),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z415 65),Z4167,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u30 (R u26 Z1305 26) 30),Z2388,Z3412⟩,⟨Z632,Z1659,Z2651,Z3916⟩,⟨(R u26 Z879 26),(R u37 Z1908 37),Z2815,Z3994⟩⟩,⟨⟨⟨Z181,Z4106,Z181,Z181⟩,(R u71 Z1158 71),(R u60 (R u44 Z2239 44) 60),Z3158⟩,⟨(R u26 Z457 26),Z1393,Z2463,Z3521⟩,⟨(R u7 Z714 7),Z1750,Z2674,Z3938⟩,⟨Z918,(R u37 (R u7 Z1974 7) 37),(R u128 Z2894 128),Z4012⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4125,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1199,Z2329,(R u128 Z3292 128)⟩,⟨Z503,(R u30 (R u26 Z1519 26) 30),Z2541,Z3691⟩,⟨Z777,Z1818,Z2753,Z3955⟩,⟨Z966,Z2061,(R u121 Z2932 121),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4068,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1020,Z2161,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u7 Z344 7),Z4149,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1235,Z2371,Z3327⟩,⟨Z577,Z1589,(R Z2620 u179 179),Z3900⟩,⟨(R u65 Z843 65),(R u101 Z1889 101),Z2795,Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4089,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1123 u94 94),Z2222,(R u57 Z3106 57)⟩,⟨(R u65 Z427 65),(R (R Z1363 u28 28) u155 155),Z2404,Z3430⟩,⟨(R u30 Z658 30),(R u37 (R u1 Z1678 1) 37),(R u60 Z2655 60),Z3922⟩,⟨Z891,(R u101 Z1933 101),Z2843,Z4000⟩⟩,⟨⟨⟨Z185,Z4110,Z185,Z185⟩,(R u71 Z1167 71),(R u60 (R u44 Z2243 44) 60),(R u128 Z3198 128)⟩,⟨Z467,Z1437,Z2488,Z3613⟩,⟨(R u7 Z725 7),Z1754,Z2683,Z3943⟩,⟨Z935,(R u101 (R u71 Z2000 71) 101),(R u128 Z2905 128),(R Z4034 u93 93)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4131,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1203,Z2342,(R u128 Z3299 128)⟩,⟨Z522,Z1558,(R (R Z2565 u58 58) u178 178),Z3746⟩,⟨Z787,Z1847,Z2764,Z3960⟩,⟨(R (R Z992 u28 28) u148 148),(R u57 Z2070 57),(R u121 Z2936 121),(R Z4051 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4056 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,Z999,(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z320 71),Z4136,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1215,Z2356,(R u128 Z3310 128)⟩,⟨Z531,Z1565,Z2588,Z3769⟩,⟨Z797,Z1857,Z2769,Z3967⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4073,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1050,Z2168,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z367 71),Z4156,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1248 57),Z2376,Z3359⟩,⟨(R Z596 u108 108),(R u128 Z1639 128),Z2644,(R Z3907 u93 93)⟩,⟨Z864,(R u101 Z1896 101),Z2800,Z3987⟩⟩,⟨⟨⟨Z153,Z4096,Z153,Z153⟩,(R Z1128 u94 94),(R u60 (R u44 Z2231 44) 60),(R u57 Z3117 57)⟩,⟨Z440,Z1381,Z2420,Z3471⟩,⟨(R Z699 u94 94),Z1712,Z2660,Z3927⟩,⟨Z906,(R u101 Z1939 101),Z2859,Z4005⟩⟩,⟨⟨⟨Z247,Z4116,Z247,Z247⟩,Z1177,(R u101 Z2304 101),(R (R Z3233 u64 64) u191 191)⟩,⟨Z481,(R u30 (R u26 Z1506 26) 30),(R u57 Z2503 57),Z3649⟩,⟨(R u71 Z745 71),Z1765,(R Z2694 u124 124),Z3948⟩,⟨Z947,Z2033,(R u57 Z2923 57),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4060 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1008,Z2126,(R u121 Z2945 121)⟩,⟨⟨(R u71 Z330 71),Z4141,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1222,Z2362,Z3318⟩,⟨Z541,Z1571,Z2592,Z3854⟩,⟨Z802,(R Z1868 u108 108),Z2784,Z3971⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4078,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1075 u69 69) u93 93),(R u44 Z2177 44),(R u121 Z3038 121)⟩,⟨⟨(R u1 Z389 1),Z4161,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1276 121),Z2381,Z3386⟩,⟨(R Z621 u5 5),(R u128 Z1651 128),Z2648,Z3912⟩,⟨(R u26 Z875 26),(R u101 (R Z1904 u69 69) 101),Z2808,Z3991⟩⟩,⟨⟨⟨Z161,Z4102,Z161,Z161⟩,(R u7 Z1146 7),(R u44 Z2236 44),(R u121 Z3137 121)⟩,⟨(R u26 Z452 26),Z1390,Z2434,Z3505⟩,⟨(R Z704 u94 94),Z1732,(R u60 Z2665 60),Z3935⟩,⟨(R Z914 u90 90),(R u37 (R u7 Z1962 7) 37),(R (R Z2884 u64 64) u184 184),Z4009⟩⟩,⟨⟨⟨Z291,Z4121,Z291,Z291⟩,Z1191,(R u101 Z2320 101),(R u128 Z3245 128)⟩,⟨Z493,(R u30 (R u26 Z1513 26) 30),(R u121 Z2523 121),Z3665⟩,⟨(R u71 Z751 71),Z1813,(R u101 Z2736 101),Z3952⟩,⟨Z958,Z2056,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4065,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1017,(R (R Z2142 u58 58) u170 170),Z2999⟩,⟨⟨(R u7 Z340 7),Z4146,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1226,Z2368,Z3323⟩,⟨(R u44 Z550 44),Z1585,(R Z2616 u179 179),Z3896⟩,⟨(R u1 Z814 1),(R u37 Z1879 37),Z2791,Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4086,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1108,(R Z2219 u108 108),(R Z3050 u124 124)⟩,⟨(R u65 Z418 65),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2392,Z3424⟩,⟨Z638,(R u37 (R u1 Z1666 1) 37),(R u60 Z2652 60),Z3917⟩,⟨Z880,(R u37 Z1910 37),Z2832,Z3995⟩⟩,⟨⟨⟨Z182,Z4107,Z182,Z182⟩,(R u71 Z1161 71),(R u60 (R u44 Z2240 44) 60),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u26 Z459 26),Z1425,(R u128 Z2464 128),Z3524⟩,⟨(R u7 Z716 7),Z1751,Z2676,Z3939⟩,⟨Z919,(R u101 (R u71 Z1988 71) 101),(R u128 Z2896 128),Z4013⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4128,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1200,Z2330,(R u128 Z3293 128)⟩,⟨Z509,Z1553,Z2548,Z3696⟩,⟨Z778,Z1822,Z2754,Z3956⟩,⟨Z969,Z2062,(R u121 Z2933 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4069,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1021,(R Z2164 u108 108),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u71 Z361 71),Z4151,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 (R u26 Z1239 26) 57),Z2372,Z3328⟩,⟨Z580,(R Z1605 u93 93),Z2627,Z3901⟩,⟨(R u65 Z845 65),(R u101 Z1890 101),Z2796,Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4090,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1124 u94 94),(R u44 Z2224 44),(R u57 Z3110 57)⟩,⟨(R u65 Z428 65),(R (R Z1364 u28 28) u155 155),Z2409,Z3443⟩,⟨(R u30 Z671 30),(R u101 (R u65 Z1692 65) 101),(R u60 Z2656 60),Z3923⟩,⟨Z894,(R u101 Z1934 101),Z2850,(R Z4001 u93 93)⟩⟩,⟨⟨⟨Z186,Z4112,Z186,Z186⟩,(R u71 Z1169 71),Z2276,(R Z3209 u94 94)⟩,⟨Z470,(R (R Z1446 u90 90) u124 124),(R u57 Z2490 57),Z3632⟩,⟨(R u71 Z733 71),Z1755,Z2685,(R Z3944 u93 93)⟩,⟨Z938,Z2011,(R u57 Z2919 57),Z4035⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4132,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1209,Z2343,(R u128 Z3300 128)⟩,⟨Z523,Z1559,(R (R Z2567 u58 58) u178 178),Z3752⟩,⟨Z788,Z1848,Z2765,Z3961⟩,⟨(R (R Z994 u28 28) u148 148),(R u57 Z2074 57),(R u121 Z2937 121),(R Z4052 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479176 ok2479176)
