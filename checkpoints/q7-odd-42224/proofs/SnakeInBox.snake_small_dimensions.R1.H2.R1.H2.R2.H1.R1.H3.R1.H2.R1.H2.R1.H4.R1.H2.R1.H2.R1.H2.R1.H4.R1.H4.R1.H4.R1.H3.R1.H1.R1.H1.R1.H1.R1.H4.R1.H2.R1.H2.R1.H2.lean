import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2461438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131953878499386) (lf 57349) (lf 57349)) (lf 7449600047) (lf 123159866687700) (lf 8121147479)) (node (node (lf 1187975) (lf 17047347326) (lf 1187975) (lf 1187975)) (lf 1564735) (lf 141302345490649) (lf 3350935)) (node (lf 10404369013426501156891) (lf 98530627489893313900199942) (lf 62129454227529) (lf 3293535)) (node (lf 2885984291) (lf 1695943) (lf 9298226494919463764140) (lf 16912449560))) (node (node (node (lf 872488965) (lf 16912449600) (lf 872488965) (lf 872488965)) (lf 62126769446929) (lf 53332555817045) (lf 8523833451)) (node (node (lf 5436088337) (lf 125359358771296) (lf 5436088337) (lf 5436088337)) (lf 69823216672799) (lf 15772459235) (lf 3244315)) (node (lf 10537361549) (lf 468418346611163144) (lf 7449960547) (lf 11543085063)) (node (lf 11745419427) (lf 123709085556881) (lf 132507192090855) (lf 131951865233436))) (node (node (node (lf 581639) (lf 16107724912) (lf 581639) (lf 581639)) (lf 34638307680279) (lf 105181121517887267174711324) (lf 69826438225983)) (node (node (lf 10403111059) (lf 139654083887216) (lf 10403111059) (lf 10403111059)) (lf 581699) (lf 129757943210210) (lf 3326257)) (node (lf 10671579287) (lf 876623) (lf 59930565189677) (lf 14362001415)) (node (lf 10994520702001000833058) (lf 14698602707) (lf 508966138500743216) (lf 126455380754476))) (node (node (node (lf 9887797121271134814221) (lf 14228774996) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12752216234) (lf 140202833862875) (lf 141304359002353)) (node (lf 47832447000599) (lf 55531042021381) (lf 131407143526599) (lf 3244363)) (node (lf 53328528777241) (lf 7315529805) (lf 130307900350637) (lf 11543085080)) (node (lf 3020201997) (lf 531476438915366982) (lf 974931) (lf 15435874358)))) (node (node (node (node (lf 9518817198302440767492) (lf 548928) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452267) (lf 1794139) (lf 8523800631)) (node (node (lf 1302663) (lf 126458065109076) (lf 1302663) (lf 1302663)) (lf 69823350956091) (lf 1153045214564909264) (lf 3326217)) (node (lf 102814874558611) (lf 7896134315035445444742) (lf 128108608659657) (lf 3211631)) (node (lf 15235080355) (lf 53331750395977) (lf 69826572574827) (lf 102265050841116))) (node (node (node (lf 4630814725) (lf 1695939) (lf 4630814725) (lf 4630814725)) (lf 132503030849709) (lf 51133398294557) (lf 8255135803)) (node (node (lf 10805715085) (lf 138553498501216) (lf 10805715085) (lf 10805715085)) (lf 140200551866543) (lf 15772442787) (lf 3178789)) (node (lf 2214846487) (lf 128107668906183) (lf 16040960235) (lf 12482723847)) (node (lf 1450151) (lf 132505178546321) (lf 140203907735727) (lf 11543167020))) (node (node (node (lf 1630343) (lf 16913031292) (lf 1630343) (lf 1630343)) (lf 279253416822489110) (lf 69825498701915) (lf 572024230268092478)) (node (lf 1745043) (lf 1630403) (lf 1892455) (lf 3277117)) (node (lf 14966579351) (lf 1679555) (lf 68727060930637) (lf 15301640199)) (node (lf 102815948431523) (lf 1744981) (lf 132507192074449) (lf 139649520484396))) (node (node (node (lf 112711552868493) (lf 15034081376) (lf 112711552868493) (lf 112711552868493)) (lf 4362559533) (lf 140202699612375) (lf 141304291885296)) (node (lf 84023517546408279781031942) (lf 125907840344261) (lf 8781695141208057757862) (lf 3178833)) (node (lf 35736342700049) (lf 14027432133) (lf 132507057823917) (lf 548888)) (node (lf 130303739125901) (lf 119311441748167) (lf 1007667) (lf 17046683702)))) (node (node (node (node (lf 1597573) (lf 1695808) (lf 1597573) (lf 1597573)) (lf 8781505959783715651750) (lf 6376087635) (lf 17114783975)) (node (node (lf 1695919) (lf 139652204838996) (lf 1695919) (lf 1695919)) (lf 69823350956079) (lf 9445746397715736690848) (lf 3211535)) (node (lf 120409073868947) (lf 44535120453701) (lf 15638257865) (lf 3342703)) (node (lf 55528357404677) (lf 62128917192777) (lf 69826572574767) (lf 109961632350236))) (node (node (node (lf 13221568645) (lf 14362894422) (lf 13221568645) (lf 13221568645)) (lf 132503030833297) (lf 68725987057741) (lf 68727664902236)) (node (node (lf 7674638256168252833928) (lf 15301804132) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 139650796044446) (lf 486445941139456068) (lf 3326245)) (node (lf 6375596059) (lf 7969930299079227113608) (lf 16040943787) (lf 1597447)) (node (lf 1908913) (lf 5839167571) (lf 9372026984762365821102) (lf 13087637548))) (node (node (node (lf 40133852209157) (lf 13893173320) (lf 40133852209157) (lf 40133852209157)) (lf 531458844581478422) (lf 69825498701855) (lf 141304358887615)) (node (lf 1745029) (lf 46734412161093) (lf 61029808365607) (lf 3178821)) (node (lf 18144022470681) (lf 1925327) (lf 68726792429613) (lf 16107233392)) (node (lf 129205167022243) (lf 5704925252) (lf 9445818464107210014928) (lf 1597494))) (node (node (node (lf 918820095555379332) (lf 15436734566) (lf 918820095555379332) (lf 918820095555379332)) (lf 8389091357) (lf 1843297) (lf 3162371)) (node (lf 17593863946248) (lf 125908377247941) (lf 1908841) (lf 3178845)) (node (lf 87046200935750735069642768) (lf 15906480269) (lf 139104127590605) (lf 1695768)) (node (lf 129754184654988) (lf 9076798002144061571222) (lf 549504032302579762) (lf 109963645616186)))) (node (node (node (node (lf 1597587) (lf 15301640256) (lf 1597587) (lf 1597587)) (lf 62126769446959) (lf 4501428942933745877018) (lf 8523849851)) (node (node (lf 2214731785) (lf 131955757547606) (lf 2214731785) (lf 2214731785)) (lf 69823216705591) (lf 7181475939) (lf 3326223)) (node (lf 2214830107) (lf 44535120437257) (lf 16175145161) (lf 196615)) (node (lf 56628540137507) (lf 101553310987325458780586000) (lf 69826438291503) (lf 117658213859356))) (node (node (node (lf 1105927) (lf 15302418532) (lf 1105927) (lf 1105927)) (lf 3691405331) (lf 51132995575837) (lf 2072812)) (node (node (lf 369322658980085779) (lf 15436021862) (lf 369322658980085779) (lf 369322658980085779)) (lf 4362477601) (lf 486445941139210276) (lf 3326247)) (node (lf 3468267126628559306774) (lf 8560262142083443753096) (lf 62129722712165) (lf 1105999)) (node (lf 58827026571307) (lf 5839151123) (lf 62129722499121) (lf 116559775957036))) (node (node (node (lf 9731907717) (lf 131954818023496) (lf 9731907717) (lf 9731907717)) (lf 8254906427) (lf 105785658228184424664121374) (lf 1153061708850118846)) (node (lf 30238247673875) (lf 46734143692805) (lf 4353927054535982596134) (lf 3227975)) (node (lf 53328528793625) (lf 1053962173398220994) (lf 132507057873125) (lf 16912539772)) (node (lf 1417261) (lf 118761551708356) (lf 9445818464106941382832) (lf 14227767350))) (node (node (node (lf 385055) (lf 1695864) (lf 385055) (lf 385055)) (lf 8388976669) (lf 53332622934096) (lf 3252619)) (node (lf 2147688456) (lf 8412670170696942895236) (lf 66528037642343) (lf 3162463)) (node (lf 88521290514576) (lf 647239) (lf 9298240007368016167116) (lf 15301640216)) (node (lf 7449485359) (lf 123709622509781) (lf 16510632146) (lf 117660227125306))))) (node (node (node (node (node (lf 155653) (lf 12483231802) (lf 155653) (lf 155653)) (lf 12819243183) (lf 119311374647496) (lf 8121147447)) (node (node (lf 1302673) (lf 117661971955796) (lf 1302673) (lf 1302673)) (lf 35738356244535) (lf 141302345490641) (lf 3178761)) (node (lf 10404369013426501148690) (lf 98531217785703672605851654) (lf 66527500738633) (lf 3318163)) (node (lf 3422871587) (lf 1827023) (lf 9298240007367613317292) (lf 17046683672))) (node (node (node (lf 2483101701) (lf 17046683712) (lf 2483101701) (lf 2483101701)) (lf 11215908654132681342992) (lf 68725987057755) (lf 8523833435)) (node (node (lf 5436219409) (lf 126458870415456) (lf 5436219409) (lf 5436219409)) (lf 96111964126363120197550110) (lf 15369789603) (lf 3277083)) (node (lf 10805813389) (lf 468418346611146760) (lf 8255299691) (lf 11543830572)) (node (lf 15503515811) (lf 132505178579089) (lf 140203907735787) (lf 10469965852))) (node (node (node (lf 1122439) (lf 983107) (lf 1122439) (lf 1122439)) (lf 30239992635415) (lf 105181121531399715324264476) (lf 572024230805094494)) (node (node (lf 14161240211) (lf 16912449656) (lf 14161240211) (lf 14161240211)) (lf 680003) (lf 127558718603460) (lf 3178813)) (node (lf 12819095707) (lf 876635) (lf 68727060930661) (lf 14362402902)) (node (lf 10994736874783114616866) (lf 14430134419) (lf 141303419363565) (lf 131952938975276))) (node (node (node (lf 95117487743109) (lf 14362001487) (lf 95117487743109) (lf 95117487743109)) (lf 12752216218) (lf 123710025195679) (lf 141304359002337)) (node (lf 47832446984211) (lf 97926090784102505085681668) (lf 127008828350631) (lf 3260747)) (node (lf 35736342732817) (lf 6241755205) (lf 139104127639725) (lf 442392)) (node (lf 7315234853) (lf 531476438915366934) (lf 974899) (lf 16107044918)))) (node (node (node (node (lf 1106053) (lf 1597504) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 6376104027) (lf 7986798679)) (node (node (lf 1433735) (lf 131955623329876) (lf 1433735) (lf 1433735)) (lf 35738356211759) (lf 1013431976446263456) (lf 3178765)) (node (lf 120409073885339) (lf 8486430125394151096454) (lf 15638257893) (lf 3244399)) (node (lf 15235113123) (lf 62127843418185) (lf 62129856929839) (lf 10469507100))) (node (node (node (lf 306264566675865605) (lf 14227767363) (lf 306264566675865605) (lf 306264566675865605)) (lf 16174686383) (lf 53332555767885) (lf 2072701)) (node (node (lf 14026940557) (lf 139653010145376) (lf 14026940557) (lf 14026940557)) (lf 140200551866527) (lf 8634112179769926238370) (lf 3195173)) (node (lf 4228128799) (lf 119310502125705) (lf 15906726115) (lf 12483354682)) (node (lf 1368201) (lf 132506252353681) (lf 140203773485287) (lf 102266124582956))) (node (node (node (lf 1122313) (lf 17046683715) (lf 1122313) (lf 1122313)) (lf 531458844581576742) (lf 53332690034719) (lf 572022031244836926)) (node (lf 1286277) (lf 1728707) (lf 61029942616135) (lf 3326269)) (node (lf 14966841503) (lf 1794253) (lf 68727060930605) (lf 15301927012)) (node (lf 129204227498147) (lf 51132995625029) (lf 141303419363505) (lf 12482723894))) (node (node (node (lf 95118293049477) (lf 15301640271) (lf 95118293049477) (lf 95118293049477)) (lf 4362559517) (lf 122610245099679) (lf 141304291885280)) (node (lf 86871553228934) (lf 125908377215173) (lf 9076843046387410583718) (lf 3211601)) (node (lf 53328528744465) (lf 15906513101) (lf 139104396091597) (lf 1597464)) (node (lf 96768634470540) (lf 122609976631495) (lf 811091) (lf 12482773050)))) (node (node (node (node (lf 1204359) (lf 14227767360) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 8255168603) (lf 17114783959)) (node (node (lf 927837191354318982) (lf 123159664394326) (lf 927837191354318982) (lf 927837191354318982)) (lf 69823350956063) (lf 1153045214162190496) (lf 3244303)) (node (lf 837756402579759250) (lf 40136939708425) (lf 132506789388489) (lf 3252619)) (node (lf 1315075282931302404) (lf 53331750363153) (lf 69826438324327) (lf 10469629980))) (node (node (node (lf 1155205) (lf 15033172035) (lf 1155205) (lf 1155205)) (lf 16174686353) (lf 53332555702301) (lf 17181941996)) (node (node (lf 1812127763) (lf 138553766936676) (lf 1812127763) (lf 1812127763)) (lf 139650795946142) (lf 486445941139456036) (lf 3211559)) (node (lf 4228112407) (lf 8560226109437932765320) (lf 15772442795) (lf 1105987)) (node (lf 1908873) (lf 6107603027) (lf 9372022478413690945710) (lf 109962706092076))) (node (node (node (lf 40133852274697) (lf 116561655005256) (lf 40133852274697) (lf 40133852274697)) (lf 1531963) (lf 69825364451415) (lf 141304358756543)) (node (lf 116558702723204) (lf 55530505183301) (lf 56631493189671) (lf 3195205)) (node (lf 35736342749213) (lf 1794243) (lf 59930162339885) (lf 983047)) (node (lf 1053937981860438178) (lf 6174711876) (lf 9445818464107210014896) (lf 13422362678))) (node (node (node (lf 918828891648401540) (lf 16107044943) (lf 918828891648401540) (lf 918828891648401540)) (lf 4362444829) (lf 53332690051153) (lf 3187075)) (node (lf 2147688470) (lf 125908377182341) (lf 62129454243941) (lf 3195229)) (node (lf 87046201075363972919820304) (lf 1062963875027648652) (lf 139104127590573) (lf 14227767320)) (node (lf 1433647) (lf 9076770979996205891734) (lf 2023651) (lf 12482895930)))) (node (node (node (node (lf 1597603) (lf 15435874368) (lf 1597603) (lf 1597603)) (lf 35737416605713) (lf 14967070875) (lf 8389615723)) (node (node (lf 3288473609) (lf 14362280022) (lf 3288473609) (lf 3288473609)) (lf 69823216705583) (lf 6778806307) (lf 3227927)) (node (lf 414348759850500108) (lf 57729796874249) (lf 1925227) (lf 1105944)) (node (lf 56628540203047) (lf 101553901283135817486237712) (lf 110620845065368920025317422) (lf 123155772080156))) (node (node (node (lf 73735) (lf 15435874371) (lf 73735) (lf 73735)) (lf 3959840803) (lf 68725718556701) (lf 2089087)) (node (node (lf 1237139) (lf 138553901154406) (lf 1237139) (lf 1237139)) (lf 35738289045536) (lf 130307497681093) (lf 3309867)) (node (lf 10805829787) (lf 647245) (lf 68727060930667) (lf 1695879)) (node (lf 32438613270563) (lf 14430150867) (lf 508967238281003088) (lf 117659287601196))) (node (node (node (lf 13490004101) (lf 13422755912) (lf 13490004101) (lf 13490004101)) (lf 4501284809600976371738) (lf 105785658228184424395685918) (lf 1153061708849987774)) (node (lf 47830433718291) (lf 55530236715013) (lf 4353900032388126785574) (lf 3342663)) (node (lf 53330676293663) (lf 1679437) (lf 139104396091627) (lf 17046683655)) (node (lf 3020251173) (lf 1761367) (lf 9445818463007429755056) (lf 14362001462))) (node (node (node (lf 647199) (lf 16912449615) (lf 647199) (lf 647199)) (lf 1423172670513840156) (lf 53332622934048) (lf 3285391)) (node (lf 1269787) (lf 8412670172895966150788) (lf 62129454243913) (lf 3211615)) (node (lf 123156108132496) (lf 778319) (lf 9298240007368016167084) (lf 15435874328)) (node (lf 3154468903) (lf 119311441764553) (lf 2023543) (lf 123157785346106))))) (node (node (node (node (node (lf 286725) (lf 138550948364346) (lf 286725) (lf 286725)) (lf 11745452199) (lf 123159866687688) (lf 8523800679)) (node (node (lf 1433745) (lf 123159530176596) (lf 1433745) (lf 1433745)) (lf 35738356244527) (lf 141302345441489) (lf 3211529)) (node (lf 102815008792731) (lf 98531217821735768159698950) (lf 66528037642313) (lf 3342687)) (node (lf 6644097059) (lf 1958095) (lf 1957999) (lf 94568469331996))) (node (node (node (lf 4630585349) (lf 13423370312) (lf 4630585349) (lf 4630585349)) (lf 11216124826914795126800) (lf 53332555816989) (lf 8523833403)) (node (node (lf 2951695242168969035784) (lf 131956428636256) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 96114251527134608856825886) (lf 15772475619) (lf 3326235)) (node (lf 87971467575436) (lf 114912455614661) (lf 7449960491) (lf 442375)) (node (lf 15503581351) (lf 132506252353737) (lf 140203907735783) (lf 138548935098396))) (node (node (node (lf 1237127) (lf 1597560) (lf 1237127) (lf 1237127)) (lf 34638307581975) (lf 1826911) (lf 572024230805094462)) (node (node (lf 1286291) (lf 17046683768) (lf 1286291) (lf 1286291)) (lf 811075) (lf 129757741859012) (lf 3195197)) (node (lf 14966579355) (lf 12175328519692063703106) (lf 62129722662989) (lf 15033171975)) (node (lf 96218878664867) (lf 14698569875) (lf 132507192107217) (lf 11543707692))) (node (node (node (lf 95118293082253) (lf 14362992726) (lf 95118293082253) (lf 95118293082253)) (lf 104466155389082) (lf 140202833862871) (lf 141304358904033)) (node (lf 47832447049751) (lf 97926681079912863791333380) (lf 9076870068535266394310) (lf 3293515)) (node (lf 53328528777233) (lf 7315628109) (lf 139104396091621) (lf 12482723864)) (node (lf 3984712917445207425036) (lf 531472590289027094) (lf 1007715) (lf 983094)))) (node (node (node (node (lf 1204357) (lf 13422362688) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 6241869907) (lf 7986798647)) (node (node (lf 1433759) (lf 14228062292) (lf 1433759) (lf 1433759)) (lf 35738356211743) (lf 1153045214564909216) (lf 3195149)) (node (lf 102815008776339) (lf 8486466157489704943750) (lf 132506789404873) (lf 3285391)) (node (lf 124256223805603) (lf 62128917192781) (lf 69826572574823) (lf 10469531676))) (node (node (node (lf 9463472261) (lf 14228676692) (lf 9463472261) (lf 9463472261)) (lf 11879686289) (lf 68725987057749) (lf 8389615709)) (node (node (lf 11879587985) (lf 126459138850916) (lf 11879587985) (lf 11879587985)) (lf 105015844126878) (lf 1876069) (lf 3227941)) (node (lf 6375612447) (lf 114912455598217) (lf 15906726059) (lf 524295)) (node (lf 1908903) (lf 8265082710607389065360) (lf 140203773452463) (lf 11543248940))) (node (node (node (lf 13745036271621) (lf 17047249022) (lf 13745036271621) (lf 13745036271621)) (lf 531458844581576726) (lf 69825498701911) (lf 141304358953151)) (node (lf 14295474309) (lf 1859779) (lf 61029942616103) (lf 3277119)) (node (lf 8191210140627843104918) (lf 1925325) (lf 62129722466349) (lf 15436144742)) (node (lf 129205167038635) (lf 50583239802948) (lf 141303419347177) (lf 524342))) (node (node (node (lf 112711552835717) (lf 15302516836) (lf 112711552835717) (lf 112711552835717)) (lf 8389140539) (lf 8265145767599913156766) (lf 141304291786976)) (node (lf 117657878806662) (lf 117111478853765) (lf 9076870068535266164902) (lf 3244369)) (node (lf 53330676293657) (lf 15906480325) (lf 139104396091565) (lf 13422362648)) (node (lf 129754184655018) (lf 9076798002144061571270) (lf 811059) (lf 12482797626)))) (node (node (node (node (lf 1335431) (lf 14362001472) (lf 1335431) (lf 1335431)) (lf 35737416622125) (lf 6376087579) (lf 16577781975)) (node (node (lf 1187857) (lf 125358687682646) (lf 1187857) (lf 1187857)) (lf 34638576148527) (lf 1859683) (lf 3260687)) (node (lf 981871590655615122) (lf 44535120453641) (lf 16175145189) (lf 3187075)) (node (lf 1315106069726666786) (lf 62127843385361) (lf 61030076833839) (lf 13892812828))) (node (node (node (lf 13221601413) (lf 15033983072) (lf 13221601413) (lf 13221601413)) (lf 3959873587) (lf 68725987057693) (lf 17181941996)) (node (node (lf 3422740499) (lf 139653278580836) (lf 3422740499) (lf 3422740499)) (lf 4362592305) (lf 468429893160960036) (lf 3227943)) (node (lf 6375596055) (lf 8560262138234951729288) (lf 1071986469458690218) (lf 1597575)) (node (lf 127555161342088) (lf 5704933395) (lf 1974385) (lf 11543371820))) (node (node (node (lf 9739988966106397196292) (lf 117661166649416) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228341811) (lf 69825364418591) (lf 140203773386943)) (node (lf 1237015) (lf 42336097181701) (lf 61029808136231) (lf 3227973)) (node (lf 53328528793629) (lf 1925315) (lf 68726792233005) (lf 1106040)) (node (lf 1053944578930204834) (lf 14295916741) (lf 8892402629997261095088) (lf 647222))) (node (node (node (lf 253969) (lf 16107823216) (lf 253969) (lf 253969)) (lf 8389140525) (lf 53332690051105) (lf 3195139)) (node (lf 1677901832) (lf 7822338331541218279556) (lf 66527500755045) (lf 3244381)) (node (lf 123705863954589) (lf 1695823) (lf 130307497500845) (lf 14362001432)) (node (lf 3288719399) (lf 9076798002144061472918) (lf 2023635) (lf 13893058618)))) (node (node (node (node (lf 873787397950718084) (lf 16107044928) (lf 873787397950718084) (lf 873787397950718084)) (lf 62126769446957) (lf 14698569883) (lf 8389615707)) (node (node (lf 5435957257) (lf 138552827412566) (lf 5435957257) (lf 5435957257)) (lf 69823216705567) (lf 7181492323) (lf 3277079)) (node (lf 10805813403) (lf 468418346611163204) (lf 7449976939) (lf 10469212167)) (node (lf 10846928735012479320070) (lf 132505178579145) (lf 110621361578709332567638062) (lf 125354795368476))) (node (node (node (lf 188423) (lf 15436636262) (lf 188423) (lf 188423)) (lf 3959840787) (lf 105180088500219139439820828) (lf 69827243663455)) (node (node (lf 1269907) (lf 16107110512) (lf 1269907) (lf 1269907)) (lf 1597507) (lf 130307766132933) (lf 3178801)) (node (lf 12819112095) (lf 745549) (lf 62129722712109) (lf 14227767303)) (node (lf 58827831877675) (lf 14698586323) (lf 508967238281003056) (lf 123156845821996))) (node (node (node (lf 13490069641) (lf 138551887888456) (lf 13490069641) (lf 13490069641)) (lf 105015911211163) (lf 105785658223678075989245982) (lf 1153061708313116862)) (node (lf 30238650343447) (lf 55531042086981) (lf 4353927053985891008550) (lf 3162443)) (node (lf 18143888220177) (lf 5436448837) (lf 132507057873069) (lf 17046757502)) (node (lf 3288703013) (lf 47834326425623) (lf 1007735) (lf 15033172022))) (node (node (node (lf 647215) (lf 16913129596) (lf 647215) (lf 647215)) (lf 1423205656265441308) (lf 53332622835744) (lf 3293443)) (node (lf 10404224882845128286226) (lf 1630279) (lf 66527500755017) (lf 3244383)) (node (lf 1335331) (lf 909391) (lf 8855504637150434525356) (lf 16107044888)) (node (lf 4228243495) (lf 123709622509769) (lf 8523817079) (lf 125356808634426))))) (node (node (node (node (node (lf 286739) (lf 139650460008506) (lf 286739) (lf 286739)) (lf 12819226795) (lf 123159866671304) (lf 8523800663)) (node (node (lf 1695889) (lf 125358553464916) (lf 1695889) (lf 1695889)) (lf 35738356244511) (lf 141302345441441) (lf 3227913)) (node (lf 120407194837147) (lf 127008023060679) (lf 132506789404901) (lf 3309933)) (node (lf 11476983971) (lf 1712209) (lf 62129856929895) (lf 10469425180))) (node (node (node (lf 4630618117) (lf 1597519) (lf 4630618117) (lf 4630618117)) (lf 11879702701) (lf 68725718605909) (lf 8255266875)) (node (node (lf 9731940489) (lf 15033368672) (lf 9731940489) (lf 9731940489)) (lf 96114251522628260181950494) (lf 15504007331) (lf 3178785)) (node (lf 1302559) (lf 119310502125765) (lf 4501501009324950700074) (lf 1105974)) (node (lf 1035923583015338118) (lf 123709085524113) (lf 132507192058031) (lf 139648446742556))) (node (node (node (lf 1368199) (lf 16912449603) (lf 1368199) (lf 1368199)) (lf 65425170161703) (lf 53332690034775) (lf 572024230804963390)) (node (node (lf 14295474323) (lf 139654889193596) (lf 14295474323) (lf 14295474323)) (lf 1614019) (lf 129757943210180) (lf 3244349)) (node (lf 12819095703) (lf 1695949) (lf 62129722662957) (lf 15033491552)) (node (lf 102816082665643) (lf 8043744303020015894674) (lf 141303419363561) (lf 138550008840236))) (node (node (node (lf 112710479126669) (lf 15033172047) (lf 112710479126669) (lf 112710479126669)) (lf 12550750362) (lf 140202833862815) (lf 141304224686305)) (node (lf 84023517438318590189256710) (lf 117111747322053) (lf 9076870068535266394278) (lf 3342667)) (node (lf 53330676293661) (lf 7315496973) (lf 132507057823949) (lf 524312)) (node (lf 130304007577771) (lf 531476438915268630) (lf 1007699) (lf 16912449590)))) (node (node (node (node (lf 1335429) (lf 647232) (lf 1335429) (lf 1335429)) (lf 16040583343) (lf 8255152219) (lf 7986667575)) (node (node (lf 1695903) (lf 138552693194836) (lf 1695903) (lf 1695903)) (lf 69823350956087) (lf 1153045214564843680) (lf 3162383)) (node (lf 120409073901723) (lf 1646665) (lf 16175145191) (lf 3309935)) (node (lf 55528357404707) (lf 53331750395921) (lf 62129856897071) (lf 13087506460))) (node (node (node (lf 1122437) (lf 14362001475) (lf 1122437) (lf 1122437)) (lf 16174686381) (lf 53332555767837) (lf 8389501021)) (node (node (lf 14027071633) (lf 131956697071716) (lf 14027071633) (lf 14027071633)) (lf 139650796044462) (lf 59930162520133) (lf 3309861)) (node (lf 2080595991) (lf 8560262142083443769540) (lf 16040943843) (lf 1105984)) (node (lf 1450121) (lf 1728595) (lf 8855513644349823500462) (lf 11543273516))) (node (node (node (lf 40133315338245) (lf 13422420040) (lf 40133315338245) (lf 40133315338245)) (lf 531454995955236886) (lf 53332690001951) (lf 141304358887647)) (node (lf 1745053) (lf 1613893) (lf 61029808365639) (lf 3350935)) (node (lf 1318945) (lf 1794255) (lf 68726792429645) (lf 16107044871)) (node (lf 102816082649251) (lf 6174711890) (lf 141303419347121) (lf 548918))) (node (node (node (lf 112711552966797) (lf 15435874383) (lf 112711552966797) (lf 112711552966797)) (lf 8389091373) (lf 9371954918371161129118) (lf 141304157569248)) (node (lf 18143619768329) (lf 125907571875973) (lf 9076870067985174806694) (lf 3342673)) (node (lf 53330676293649) (lf 13758931085) (lf 132507057627309) (lf 647192)) (node (lf 129753983303820) (lf 8191327264458147414166) (lf 679987) (lf 13087752250)))) (node (node (node (node (lf 1335443) (lf 15033172032) (lf 1335443) (lf 1335443)) (lf 62125695688749) (lf 6107586587) (lf 139654554501334)) (node (node (lf 1140957193) (lf 126458199326806) (lf 1140957193) (lf 1140957193)) (lf 34638576148511) (lf 6913040483) (lf 3293455)) (node (lf 1286173) (lf 57729259986953) (lf 15638241481) (lf 3219847)) (node (lf 1368103) (lf 62128917192721) (lf 69826438324271) (lf 116558702215196))) (node (node (node (lf 1613957) (lf 15301640259) (lf 1613957) (lf 1613957)) (lf 3691405347) (lf 68725718556749) (lf 2097405)) (node (node (lf 5570224147) (lf 131956831289446) (lf 5570224147) (lf 5570224147)) (lf 4362592289) (lf 486444291670442020) (lf 3309863)) (node (lf 6375858207) (lf 8560262142083443769480) (lf 1941613) (lf 13422878792)) (node (lf 1400875) (lf 6107619411) (lf 62129856716849) (lf 13892943916))) (node (node (node (lf 9740205138888510980100) (lf 125357748158536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228341787) (lf 105784551419033653416149022) (lf 1153061708850118878)) (node (lf 17044108140563) (lf 55531042054213) (lf 4353927054535982596166) (lf 3211591)) (node (lf 35736342749209) (lf 1925339) (lf 110016824881924623630434348) (lf 16912449543)) (node (lf 1053944579064422562) (lf 14564368581) (lf 9445818464107209818288) (lf 1695798))) (node (node (node (lf 647185) (lf 983119) (lf 647185) (lf 647185)) (lf 8389140509) (lf 53332689952801) (lf 3227907)) (node (lf 17593863946248) (lf 8412634141899923931268) (lf 57731273498697) (lf 3277149)) (node (lf 123705863938193) (lf 663631) (lf 139104127393965) (lf 15033171992)) (node (lf 4228259887) (lf 9076798001593970114710) (lf 1859795) (lf 116560715481146)))) (node (node (node (node (lf 1089541) (lf 983104) (lf 1089541) (lf 1089541)) (lf 62125695672337) (lf 122060489244826) (lf 8389615675)) (node (node (lf 3288604689) (lf 139652339056726) (lf 3288604689) (lf 3288604689)) (lf 69823216672815) (lf 15504023779) (lf 3195163)) (node (lf 88521223397517) (lf 468414498119122952) (lf 7315742819) (lf 10470088732)) (node (lf 10847144907794593103878) (lf 132506252353741) (lf 110621361574202983892762670) (lf 126454307012636))) (node (node (node (lf 319495) (lf 16107044931) (lf 319495) (lf 319495)) (lf 34638307680295) (lf 105181121531399715726917660) (lf 69827243663423)) (node (node (lf 1728659) (lf 138554572243056) (lf 1728659) (lf 1728659)) (lf 565315) (lf 1062977070778040516) (lf 3309873)) (node (lf 14966595743) (lf 745551) (lf 68726792478821) (lf 14228185172)) (node (lf 58827831861283) (lf 14295916691) (lf 508967238012370992) (lf 125355869110316))) (node (node (node (lf 9887797112474236461060) (lf 14227767375) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 104466155389082) (lf 123710025195735) (lf 1148553160883421374)) (node (lf 47830836387863) (lf 46734412128261) (lf 128108608643271) (lf 3195211)) (node (lf 35736342732825) (lf 6241787981) (lf 139104127639781) (lf 10469212184)) (node (lf 7315267629) (lf 52232641372183) (lf 974947) (lf 15301640246))) (node (node (node (lf 9961593105864873607174) (lf 17046683727) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1423205655862673436) (lf 53332488618016) (lf 3326211)) (node (lf 10404368998033204142098) (lf 56630687899719) (lf 66528037642341) (lf 3277151)) (node (lf 2617548835) (lf 1712335) (lf 9298240007368015970476) (lf 983064)) (node (lf 7449468967) (lf 123709622493385) (lf 8121147495) (lf 126456320278586))))))
set_option maxRecDepth 524288 in
private def p2461438 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11b2186c2c906190c2616483088b670e142d9430b85920c2a076c04501d9279610489e4928f0e0c4a340c1808a030250ac7ff09fa1fc2509c615060e1392366c3b101c20f8a34ac69500fd0a8e36682a2928b142c4a246758cea0022508c1cb03d9283e222865e926310b431840ad815a24c2506c4a30319282e23283a507fa1222114c2310452024a350c1c904c119de0e5818c856308b404942af81fe002433b86a0811b0ac404682ae94130e9c24546df868a166c36f87170e11281e01981ea8e571fd43954a058c3218c2353c6a700fd280e309865e8d4f1a3c38a86a687eb15a426341b383660cc21f7c3ef0bea0fd2355c7170d551c3630a830707e90a9615286cd8d9a01fa34ac70d0d29269e2fe89a694030bf419949ff8c02180c3ed49fd8ff6201c22687f893f715bc2eb42fb858e0bea4fcc50d0b4a17624fbc05d016124162c2890493eb03540a649f38a2a27c62ac89ef894213024f6c38506fe17624f5c5e7079927a61d883e48e571cac04949e7893e12842d949e58a62074a4f1c1c903d527860e4818c93bf0edc22383e093bb186432346718e2a19c400446d58e261b524edc0e101e91a1e389868693b318444ebc4a70bf11b9e373834493ab14dc31c49d387760caa4e8c3930641273e29885d486570fc419583f6939b17dc27749cb885a0f3a4e4c5e7079d271e06e80d911d1268e16b89a2938b0e4419149c3859e14dc26249c1888a0fda4dfc0e10c1e09324dec2ff09b51af611186bd00fd26ee0b0847e937309dc41149b781c203ca348c69100fd26d617f89b3892e135a4d8c07f0dd21c5434749af87620f3a4d6c36f098926ae28384c093530e4423f49a78c061fa2370c6e1068926961d883cc9347125c258447588ea03ca4d0c2d70a0212e24cfc16d01e5267616b899b924212d24ccc2d7124d265e217899585ae0f4a4c9c2cf07a51b8e37b867b868a19ec371499180de07c2177c2ef0985263e0e681ee931b127c28584c09317127c30a83070a1213aa4c4c03d007e093a153c07f054e1b3634a870d0d99261e24f82eb0a12130a4c2c2f30985260e2d084a509c926061de83d892ff08ac049497d859e249a36ec5190bb519ce33986dd068925ee24b84b292f308844bbc3970b8125d61868511061125ce131841b0cbd25c629485b1041e0824130495b860e24fc2fb84ea92af026c04c82ba928f051420d846e8c970ec41f14649863e027418e45dd8c961774324492b8bc617a432349238c120a6412646798cce24b212fc2eb097d000602680010ecd02fe2c685ba809f0c1c1fb4001809a1dc438d876b012a007c000878104ee09d4136875f0ec21d940278109003a07244ad404f818a257c00e4001809a008c027876d004a000428b89230ef10006026801f012a026404d80010ee6033c3b5871b0ee21d7c139826b0ec21d944ab89468003013400f804b0046025404c809b009e1db4012809d0efe1c6c3b5877100ee01d40018001079202fc3b1825f0ec209a43b28973125625c43bb840107b6039c34d867907a60aec23e86fd08420a3c22e4973818a007425184c10ae2157c039835902162534092492b8792249c495877492e318dc331878312df0a3c15d425f8ed61c6c3b180c5003a097c15d49378946130212fc7710e361dac14082830eca24dc0e4825e817f0f2438d876b0ee21d7c139826b0ec21d9406980bf12ae098c13381c7039a024c0a58639083e15dc1ac496d8dbe0d12495c76b0ef224ac49a83070ef525ae183861509d524de0828109012624dc00e496984d220124b3c8a904ea1ef24b2c2a90556024a4b1c66312c31194309865a92b70414090895b0125257e0e4826692bb0acc131495b844e07aa4acc44d0c8d255e05e801d03920984499814312ad25361318267027a25324abc2270125255621683d292a707240f649518ada253e3308634929b081c049494b893e12fa4a4c5730981251e15d826b0502098c3b24945893e130a4a1c5650981250613987bc927f0c1c30a83f2927b10bc23f493b926a206249cc2eb098524de11381a1036924d624b84f5096924ce0f581ed06e201c2498c203027a024a497c37f07020cda496c56d0c6924ae19b833506d20bea494c2eb0989249e1d883d0924b184c1f8492389e2144425a84970ef51a7e38b869e924317ac1e8491f8f5a08bc40e491d885e0f4a48dc463083d20b6416801c92331cfc43080928fdf1fbc395801c922f198c40b4915828a0452489c2990c8d24462c78587121f01fc1a286910e2e1b7a486c3bb07e5242e217816708f5242624f850b09cd03060a080c101d5241e2c685bc920b1114321490387760fc2480c143083d23fe1dd83ec91fb0ebc2f848fb876210ec1e748f980fe015c34787150d0523de082826291eb01940f846998db61a0603f86810d3123ce21a847a91e3061c0d348ef859e0f42476c569098123ae1d5848e91d3002403f86750e2e1a42473c0090cef19e433b48e580120d1433b87130dc1238e1d582330bb119fe00486810cfd238603f82250d7b1a3c38a86bc91bf05dc0ba809286ab0d5400e48dd89b217b412548db8c1e236607083e491af066c2c784d891ab0394227828d11a70f8c2f7824c91a30e34467c43308fd23363f084f90fc5232e17583d8916f22dc45684f9115d22de27f84f5116d23263ef84ff0fc5) (q (ReplayFast.packedGroup 6 0x264c2624aef94ca2a544874aed8f6a1c843d7890e8e9321ac41b8749121d2bae1fe848c95d30f042fc4ae780a603e2027c615009d2afe4ab8abe95cb161c26b4ae382d219f2570c4a309892b7e2f386270c522a643734add8bfe135a14bc297049929fe5368a7f0a8a1b9256dc5bd0b8207fc4d8839895b321f400d80110032202a56bc4450c8d20b6430882c95ab15943194a3d95a228f2569c39f091d2b3e2b68577159d2b462b28571159f21d400d80110032007251ec8af10da15ac00d801114792a8e2b68aa28c9718043254acd874a123a565c7c30aca1efa564c2a1053e1a42563c0c501961fba562c159158704cc0794ac182be03ca55fc16901f12af60b2847e9577264400d4ab995120f3c55bca99087d2ad606280cb0ed52ace33a88e70d22162c3704ab183f21912541ca83046a1f3a557c42108f52ab601e803b01ed245e48b882295572aa4460866711552aa6331866111492a9e1bb837d0b7d2a961af835d07a52a8e2b988ae95430b2c16685f8953f1b9c339867f0da208ec41c82e4953b0ddc1bd847c8a3f148428f85bc95370e34215847895330f3c1b183d0887f19ec37b843e8de32a2434786950de21bfc22b83b1124e0f3c1b1843e952f2a2422b4a9585860afc1e84a9390ce199c4394a919046198440e4a8f8ae618e2546c6fb08ad2a2e0ab813501e52a261d9840b079d02ce20a80b2853b189409a829c950f1a3c34886d10cea0ed41e783d106c60b92157c12b025a191a0b9c6a702e502ce05982ae950b0df41bd864295070b0c16285f08537189414d8a818b22191253fca6d09720b743724a7d8b0a139a53dc5450dc129e6144864694ef0a245294a75873611f2539c3910b7d29c62c686050c8529be23e85b70bb929b629c8499096529ae1d98421079d0a7614e8646897f0ba428484be94d3157c31c482d802220b251cc8111471299e1d88a58945700445154a65807a00ec07a4a6385220a4c33e4a61873619cc3744a5f8a5216ba52ec16d02be1e6a52dc7d70036004400c87b094b310bc1e74a578c4a256252ac017001e034a529c6251491294627284eb041a16c2527c42108561b9a526c39307122902525c2fd063925663038958949318142c68644948f19f436c8302948b125c26d4a4381c2209c23a83ce945b0044516414b8286052c20f4a29802228a20e1c07f0d2a1aec35181c301fe096a520c44908a2243a4e6c9cd07ed02e61da80d9017128fe3db87c30ad628be0088a2e947b006438b4a3b876a0f3a51cc01b003200443c74a37819603143e84a35904e1fe24d0c547134128ce03f870f0b3528c61c6890e945f006400d8712945b006c00c87ee9457006c00c871e905b006c4164a29803600643e84a2785b20f4a34cc3790d320c12512c21d0b812886510878504d21e22511c4c309820db417a4a2184d609cc3d54a1f8c12092a50ec06503d5286e1d586650925286610c853b121d25d6340870492db0af436788e89237124c329848a91e3044422f841e909b0fbc1f886150615212641a8262908b01640584841877a043c48d483d893217c241cc49b0be113a627485f309d920d60888352905b006439f4829838e07243808092904f183c366401d8ea20072412c7471051202e3ac88268ed71c6c3b547d18eaa20923d8c7270fa11e3e397880a8e7f1cfc41647318e861ec2391c74d0f1d1c7e38f87308e2f1d2c38b47158eba1c52389c7230e251c0e39b87028df30e044ba43598e760d62367c7390df100e601c86ce8593012416442bd8e660af2418c20f14311cd602388f0861b0e04186430987020c22185c38106151c0639d8700860b0de4182430386f20c0a180c37906010c16160830486070b04181430185820c021acc73506b1006e00d8358802300441ac401980320d6200ec841003920a641a801c904f212400e476b8ed60072412c84500391f463e8801c9017202c00e47b1906200723c7c83d00391cc63c7801c8e2f20e400e4715909a0072389c7b100391c0e412801c8e0320a400e46f9904e0072367c73100390d4e1a9801c85930b2400e42bd857a0072165c2cb00390d261a4801c858f0b1c00e42cd859a0072365c6cf0d951b0636786c08d731b3c35c46b18d9e1ac2352c6cf0d491a263678688868b1c0c1a2407f8e0601fa004c70300111bce38187008d6b1c4c35a46ad8e261ab234dc7130d351b6638986d88dcb1c5c4b646758e2e19d2369c7170de51b1638b86d28d2f1c5c362468d8e2e1a32347c7150d1d1a4e38a86f8868b1b941a2407f8d2e01fa347c68f00fd19f6349807e801319f40044a198ca214a42e185b0938f00f44e348d58c1e235236fc37d0dbd25c61c2897091f300ec47c495b8c2a256a46bc60d11ad285e1de841e931f158c4c7497b89ea25ea4bac2c912e9248e11a8922833b00fc0ce419f807e067a2cec37d0b390e6e1bb839a85cb0afc172459b86fa166a2cfc37d0b3d11761bd845c88af0dec22b445986f61162171c2bf05c5015e01d805680ab00ec02a430580820c12181c04106050c06020830087330ddc1cc445b86f6116a074c03d01d1039e01e80e693cf0e144f342f5858e0bd21d6c37f075903ae02280ea91e3081447845af870a16ba0d3c047034d11be1c1846e878f0b2c1e342f7858e0bda17cc2c705f116c61c285b089570b34255446d8706) (ReplayFast.packedGroup 6 0xafc54f4a87952a2a1a540ca8515012b6e1bb8bb6954f2a9c56d46f186f61bc2482c61512092446553891095730dec55c4ab386fa2aca5cbc2bf17c52b5e2f08ad6949b0dec52646078c0e2f825b7c37d16dd28c61bb8a30888f0dec22348d38c1e234a5a3c60f168d23a601e88e892db00e44b64a4186f629025a5c60b16952cd61bd8b34972b0afc5cb41d7801e075a586c793161926d627989b4971b15bc5ca40b9847202e2508c5611421268e27b89a2925f2ee44974ad18c262e324d5c49f135512fe24f84be8d33010434c48f1878623c251fcacf147d27f628689fc929715944a54839819e20e2567c563159d2b2e2af8ad095472a8c5654a2f8f6e28ba516c7f5145928a643c8a288df3012437c430d80920c32185c04906152fe6440801117f12b961d983b50cfe1b6c373830115c92cfe0708b3e97f3220400d80190e292ede2dc8bb697ef22341dd889a9783125c27b84b29093044400b800d06ae21245e0826696972d2c1f24bf5841207aa5f9c9d50b792fc61fb832907e12cd6226844916692fbe2a382170b792cf62858b3c97db12542f588ef09850c26024830897d7129c0d184e6948b13dc5224be984ee1c7a5f3c39302de11fa5f2c39308f926f627b849713792f8e16982db11c92f8622689590bce0f825efc6190c852f463ce80cb17a12f761e385f897b70bfc26b4bd984ea1c4a482c307142624141f64bd78c0a0a442cc864497ab1ea45e9c2750fcd2f360128bcc97a31c5c062879c979f09d43dc4bcd813a23e25e5c2750f752f261b682fa978f204c10e87b8978b0a645294bc387b203241634bc1840e074a5dfc54317752ef63048ac90d2211443234bbb892e13cc2594bb9868e0dfc1c08031065d2ede51885b70a4d00c601882fa94571e545154bb58bfa0a3c3234bb387760fe45984bb190f2157c2b88a28975f21e42b5855b145113b630a8511060e13b256bc3af0bce2b5c20f4bad840e082c0c64bab8c262ba24d6c37113592ea61ac801900360b2c164873108ca184c07583f6974f0f1405e841e974b15745084ba3939218c25d0c3d10bd612c25cfc5ed09652e76212844908f52e6e1c88478961f12645874b99884a112423c4b978ce21b441714b9383f207d426c494b8a0e252a58dc507163528562b5863893fb16842528a1292b7200c4ad86030f95256e278880312b620143f58b930ffa13fc28184f50ffe1fc440086390ada288431b86670cc2170c3e587650ff6201c5cb8a130ff227f450a4b97894e2b1a5cac22f13212e4e3f5895b100a2e14400880309f21ffc24f85050fe213c44a484c3130e288416787f7158e249c0d1898b0ff12e162b28638942b03845c285e707c5256e5c988010fd6200c27f87fd09f21ffc24f8a1509e209dc13a87890f5613043e58765158e256c0d181e703192e4e3f582750f5609dc3c48a1509e2200c11787cb0eca2e4c3fe84f50ffe256e56381a3036a012c07a80f901aa03840b687f90ff60ff44ad4b9384ea1eac13b8789164e2b1a50ac4f110061fc450a85030a0a1ff4400849f0fd609d447687aa9723026c5c7c09d0b812e3623286650cad2e2e04e809908f92e2628c85d8970f01741994b858c120f8c1f38b2b0bde0bf42c2824f032e135427487fe943308842a48a1897070bfc1f34b818df611625bfc60d01c20bfc1f285ef049d051e23283ed07de0f0c07581470cb52df60b68b7b885a11ea5bcc5ef07c92dde30680e105fe27a25bac51d11c9111e2278447121d2dce5b384b096e30a44149890e96df16442c4890e89f70e4427d80be83af01ac0f881eb0a5a075a5b6c16111e52dae27d82ff06412da627986050b1a26ca4dac6070b1a26d25b3c5e50c612d9616784b096c718dc2e6863896c30fcc1f6814916bf02ec0754b5d9492179426b468b8b6e28c4310864480bf1a3c345805e96b70e4423e4b4f8c422d3a5acc3b107c12d5e495824a96ab0a4410c82ba94f714e453d4b5387760f625a8c58d149217743108a40969f188c4874b4d8d221a5c13f4b4b8bd6135a5a4c6230c8528c61cb8a30968f03844df85ef07c52d1617e83e69687151c2de4b4191ae271a59fc16101e52cf624f84ea96770354222884c92ff14544a14205840a25fa59cc10904c525fe0c381d2846708cc4bf4b37828e03aa59ac30116671b643704b3187b20bde01b82f6965f17a43224b2d83a20632474c0df01b623a24fdc237047219d21d1c2e30d8a1a12118c231074627ea595c607089a190a594c4b10bd60f32593c4a311d92c763cf80cb16392c963c380cb0f612c8e29085f0922317042de8397071a244252bc29914ad2c861e285f8963f16143214b1d8f3e03143914b1b893e23b258cc2390be128d6222846514692c5e094813508f520e606580c50e7d08ee11d8838847b08f458ac3b50be12c4e24c84b0852f08d406e829695bb168c32b486f86fa0de424a849f15ba21ba588c0c501961b3a587c6e10936239a586c71d0f1a243a575c46515d52a063728ac91502243a585c0dd01e52c165828ac6961308d43834b0785321912383c29904b50d161a28706960b128c5784b0387660f32580c4a90a692bfe2cb864495fb162432246e38dc610f257dc79b018a032c4124af9886e15243184af786ee0dec23c4af585860afc1e6498993121c92579c37706fa16ea578c5370c5e))) (q (ReplayFast.packedGroup 6 0x10843724c37889a2d62523c379148d30d61608607105d30ce01e804113d21d02599c44d12b2181c4d284790c42188c181835d166530c631b86390ada19b2617c15b08f52f3e5e7888e9857300c36f864298530ef45db4c27975e18e2612c0c901a22a825d4c0370985287e008801b143d2af62b084c4957711a432f4a2d85d2130a50fc0190ed52876008801900361c5a3cac0110f29280e3de856311bd27b61408585088a19724f0c5430f392736236865e8df313bc37c84e6934f269c46249658aee074a42cc6610c6d215e42b88af0a06216242bc50509fe215a1a7c2cf069d257e281899c929b0ff424848df8032004400d882491b30e6c23c488185e60bc443ec35910f3006400d82c690e3006400d80110e4521b625185f890d30bc42ba84c690cb169456848618cc6199445f43f3808a01241f9485186160fb2408c5a509cd1fd6382845c8faf11fc205845c868f0eec1a3400d801a309a3dbc00d143901be006806e8f2b00345d44233801a08ca3b8c00d1575004600680108033003400c401b801a006a056c00d0159160e0068964845300341144385801a2532049c00d01250e0e00688de87030f045d8437586da18e21afc03707b10d3e4ea84b0868f0fec465414787822eda048caa30f8e15a445f408f8f722a3c443408788f60d7c23e400d90f2051c43c8091011e20443eb8087055a1fd411a82830ee226fc0068865070a2202006c283046a092c0cb824d01aa003453b887110a221944df8770810f1f5c043887d069e024404786390c6e14dc1a38a8f10da0dd4159826104c61a840f480bd022a04746184375801a13fc3b88811010e21f41c083750706198c434816d12f203e407980d501c20374432838507de1e54140840710c20aec1878ba104320d4601288f8868f1dc429b808710fa0d1c40887d7001a16d41a887b70afa08742c188810cc621a40b682bb01e60a04070838510c9160e00688110f6e0874048808f06a218ec1598261040a160c43884f9120d1e5600685b507020e0c1f783bb07f20fdc309866c870b0e0c1c28a028e770e5c55e47018cfe1b6a357c543126107be1408262810f021c408400980121abc0c940878e0200342da8351068e18ac2bc826d04ea09dc3fa87b70f2a1cec0478087018a032c4148267024207ba380c26d0fea1cec047808704ea09dc3db8795018a032c414870104ce128c090818d035207aa43ac2ff07c1160e285858290a30e041c183851399178e29b81e4890f0adc323400d890e21f40068638890f204413a87b706a20d3c1a3881104ee28ac40880c50196178c00688750e76023c0438829045e07b21eec16f0d010dfe01981f0835708d450f417b87ba136a0a3c6030fad00b63098146801b21d4243834f159e2f84006856910da23644388537005a204443a822f070a0dfc61585d8805b05ec43a8487045e07ac006834f159e2f840438351068e17340da802d126620441368a2d0242099a006c87513c221d4243834f159e2f840bd85cd0ad208bc4af834f011e021c0f581ab1266003408a8266835721b429b838106fe033c03588611792099c0848701034606ac4388333134621424f0c1ad035227b2243c7b713c2121c43e49e190ea05ec4f087f504d220424f0c2610122023c31b8661056524be31d82b282f721d41a7835102f62b3c1028b630ee2204431b85cf0cce06d4434804b02da03e20bdc87d02f61edc243c275102105ee6128875185e079c4f6887d03d227840e48811185215a4430886d0a6e268c428892f10c221f429b834f06a20d1c0bd8665090e22046188a05087628aa0bdc86110fa14dc1a7808f010e0d441a3886902f624c461885e714b228aa617c87d10ea15a44368c250a6e2044615c8750a3221444d18c2a985b08e406c824e984b21d44388c2d10da309443c4c2d86a215a428382050b0530963eb887d10e221d44f0853706a20d1c25685810392079c0f4850f070a0dfc2ec8c2d1102160c0cb8c25051e2042612c6190c620d3c1a88347184a21a44088277145630c42438c2f049130c6092810901961c02617c0d507020e0c1f7886501c21dc2612c619069e0d441a38931086a30944304c2d8b06065c3018383070a1844332865f102221a41408251126230ae4308c29869e0d441a38277184b033c51549cd8c2a27324f0c87d12bf178c40848d98a1e160a2f1c26d0fe909462f4824a849309442f182488ce30ec446c45df8bda177c12542b18ce21a0a101c1a313c101be350801500de080c4af81430561308e30c8958943b1584612406f8392005461189e3143a01bc00d84a904ce2eb40a18092984f15dc2b1801a984b15d400d4a1f8532287a611c10b12bd30862fb83bd098a130460fc51705e9307653486390ae2296a60dc3af079d306659a84d6982f07140f54c15824207c2609c20703d5304614089dc981f128c0d5818c981b07441334c0b8a06302616b8ba0980f042c0924c0580d607c2601c6470402190a600c07f0e1d2ffe0e381ea97fb042c1314bfb8a5a09825f1c6950d3a03a2353c5670ab22b620b8c6a702e1278625389e094fb065c53e4be18ade157456c4bb9821611a4235895c976f042c20f468b86ee1a2a540c60915012a9e01f8aa695732a5455c4b3585822cd2424c01310912cb62548b2c8b070e041c284e88af715ec1a68582953f) (q (ReplayFast.packedGroup 6 0x11ec23f844d01e603e4074809d187504f609e89430f4609cc5264a878632322c5434a4d949a32925d7c1f911c1250e09e82d102da18ac55682bb12862ebc2908273043a1e825d7caaf18ea10bc215878d12d61e82290c16d155e31d457a847f0a420e344b5494385a205b455782bb18ea2ab409e8a4d04e6077c10a821b0f1a250c5c2879d18ce12de5d786210932191c25984510a0612da5d7c42b148231aa4a1c78d0b6a31d40b68a3108f611fc655899507121e745a78943189a1e7a526c5b505a205b4556813d0c5614842178c310f0914860b68aaf18ea2bd42908a3108fe31e448e8aa501f20c64543413d827a329236fc21d02da0aea290c16d08fe28c457a8aaf18ea089457a85e718c232a209ec521186204f436f87c4827b189450a863910062ebc085826304ce081c06582b3027a020c0398c068dbf191c4ac8445113609a44018147184d14865268b8508560b440b68aad0b6a045c63a82bb0dbe32cc634826903be085461a844508a2113465b86450a4232f452045218a36148465684b7896e0b8447c80f8986b191c61a85e5197132ce0b682bb18ea10ac55685b519651b7e168816d057631d45268b85084210ac55685b5022e32d4634826903be085436f8451196e32ec65ec2c5197132ee322844d08a2111463a890f0a36148465682d70a0612c265bc5e519722d3a36fcb85084210ac2da85dd0c8e17943108a150c72156c65c86df196e319c3fe4cb9857e12dc41b4cb78c8e18842ee8c75084210ac36f890f18ce049c50e810b04c6099c10382b2996b05b415d8c7508562ab4659ccaf0c8e191422881f911c232c64ab80f8995f18ac6548c310f5d29361688a4d02da2ab42da8cab98f205b423f8a31155e31d457a8aa5150d2936168816d155a11fc1c4838708f611342228be7146231d42da81170c56265415d8af504262ac41348215149a2d3c28d86450b0a32ac656c8950ffa051c50a8a1c9957159428a85d4956332a455888e099531894310862304fe1b2c3734ca784d2200a61aca9d08fa191c1cd862118721baa543c39b0dd61ba4372868f0c422bfa013c02707a529be10e82ba804f009c34449cf85260a3c0b6847b08fe28ec226839714c61a6c07480f292d70aec1108a6e929710bc2abc91d01f2009434443458ab6273a16fcaaf12f6155c0ef847d0bba14741a242d1994e1df43bb877f19461da43b782d1085e2e143af8779156a319c3bd850f0346129c3b18989186a1dd44b5876c85a31c643b4876f0c5631e41e782d10bde179c1d887790c8e19143ba89950aae16143b6877b09da065c125876285a30f3c2f3864707a60b3c51887190ed21dbc256894b0ef631345eb82d1154a0b7c23f8a8702ce05f455a875e994f16d4652c66d0c6d328e147876291b31a0452086ef11b107f60fe84d8994315dc51c4c9f8ae218e2344c3d308fe03e404e8aa506320e6c02b86890ddd3276103826299171914645864699372ff44164c99971603da64bc2770f35325602581b499271b541714c918ac607340f64c8f85ba0f4a646c42b071a11fa537cb55057631bc2288a6e991711445b74c89969e243c5b784990a4d321e2bb8638990b0ec42f842b18b26067a06bc8f900ae035c1584c838cea1a1402b4225844a1912640c5e70c422ae233fc67f0e09314e1b18c5296bb16345ae4c7f8bce31f654c8b4e98f707fc5a74c378ac607344c781ed045a01c24a1c50f12850bde17b8b5297972f2c44e4c2f8f4a09d43c24b578a02151c1c88a249287127c4a149b389ea26ca54dc17f033d2626147844d13122d5a519c58d0bb928c62288c2e844b0aec23f81f9044926261478c7518c611345188a3311aa30dc2ee816f05fe07fc54d898898d710ac2ee8c75149e1b7c1ee8c6a98f305bc15d80a308fd28ce147844d146630dc2ee892b09aa092a63bc2730f45078e0f184b098eb0df41bd85dc986b0b5c2818c3497ff089c5ff4b9b889a2e6a1dbc3b708312cee59d86468d7f098435f8266946311341478bb50bd2179c3108623049623541f085dd08fa07fc26a838f9462166c36f8711071e1a02639c7c704da1eaa1a2c361068931c616b831c98df2dbc5a7864498db1774323862316dd2a6e2ee86470b222a6c5a74c6b94de0aea49ac3b1076a039a35fc14302291a2e0fa81f9165e092a112c0a300fe1a2c35f82248c7b020c0394557892e13d4224893505ae0b7431e8645149231342c9855718d305bc60cc21b057518f6310863d1831319e4ea897a8aaf25ec49a82dd068b0d142ab4c65893e25221eec15b07b9318e01e803f049130d649a8c348e031c04181413d827a0aca630c35d0799317e16e89a518a70d9425c4171814205c204fc09f18a530d616b84b9132a12d41b284210bca126424d85df0dc219140ff86b5033d2cce2c2819709d128ce1ed8c35186e25641bc83030c42188c59986d708561b924c4cbb512561774310898906fa28ca62ec7bf05ae1eca62dc5f10c7e136262cc28f05121f2a62bc3af07c1315620e83c698a7028c23e4aaf88922aba625c44d1895314633a86b30339313e13b8796989b19145eb85931481312e21689dd056e11ea624c2c1058620bc22683e0988f2d3c2f84c458c7218dc2b2866c98871e7c620c2ff0f2130fe01e804107cd30f6085801a98771a6c5314be582ca2f9261cc47b010e) (ReplayFast.packedGroup 6 0x438c87630c76328c3bf8471043a0aec31c853712e205c42de8591025105c627884f909fe14143bd87790eda127c50984c312fa1dd2094c12902e21702094c129055e17a4126415382a6079e1358764826309ac401412f826204bc495824c82c710a421c8c3882a71dfc13985b518d61d840a982190b222a3c31c87790a6e13fc2de41538b6a31ac13987610ec61dfc651800102a6084c1108c65024e324454786390ef214dc2bb84ff143e30243b681630eea1154072864a82c723c422f83c107fa03ac49f83ef0ef60bf458741538b6a31ac1398761022e328c31d82bb02a6058c6328227069a18e42bb81e7143e099c130810f05650d364c78033069910661d9841898df16346648a4898cb16d4635877f19461c643b4876119222a3c31c87790a6e15dc27f8a1f0812333461c4af78a163192572c3b115c9178e0b785e2804300ec01048d995ee2362572c5e115c930e663a8c6e986f1864661438f86fa0e3a5aeca9d187105c61bb8170869b0d3461b4b0f8c0a2d72010c09700410b161628b0e98430d2c61043b58c160ed2523c041148d26f630589bc9577184c55d4091895a02425f0c56d17c11a9e2b286a6999b10e4665c2dd165133062de85bf06c20e621b3c6950dfe31fc54b864319822dbc21c8aa502360d9c2e04cc1876610a420c4c7d9986191c5458cc098d731ac66588bf10f6211c3ab84b70fce309c5854c6d93f60932613ccc7000211c40af8ac116aa038406e86950dfe2a5c3238c6d08722722585ccc7000211c461381571615309e6138cc091bb163427c8a4911ba17a42f3819b049a037463e4ccb98d61e02664c5dd16ba17a4311824d07be115a635ccbd18d62f8c30c8a8513ba2be432285890b22331c5458a8915dd331e0b485e2998b09d413b80e8956b2ad43b04cc38c42188c55b4cc18c8a191c2c886f0956f179c55b4cbd84ee32f43d04cbf963a1ffa65ec27504da1f0c6578800986b10dc61a4cbb82be0aea65cc2d70a022e8265bc4b11626126c2ef86e50d66067a53ec15714f932d613b87c6996715c45174b1d8f3e2c743e04ae382ae2b8a16fc7a5018a0b7a657c06f12852f463ce87bf00de2f42656c2bf058a12c2655c1c719530e0c0924ca597fa2b62645c70508ad2c760378b1c98f722f45a1c6670c6d2ac610e8b42955f0e7c17a496b870e0cc220bc2c1058a135a1dac3b110e9086e05e82628207105c1da8102800300043bb896b155e2ac445488a71772045c419874510ce086c3ee4bb984e61e6a558c27512d52abe0008aae92d7000431d87bd12d630c4454496b800225ac13687fa92d700043de827712d6325a557c28f0fb929f60b48690939f06ac53e86449313045c4b5c06f15f5089634180568003000463d89cf131205b45568c7512d62a54112496b82da077415d495d81062572112c16d155e0aec07c8957044a10bc2158ca912d6191c2288ab0931318ec4e7877f18f61e04645875f0ed21d8c4c4877517721d941348c310ec12ee631b86390cda15ac2ad8a1f028e042c5dc8263040e099a645c71902ce10bc13982259392089261ec26b0ebd0b7e16f87a4939f316431d800118f60a3c140876302da2ab43f38263017a1f5407c8023139e10bc31b86390f0e2c94336856b17f630f24e7c16d139e1a22640c03505e931ee216861917c605b45568c6b04ea0892635c27504ee0a3c62c8c678f521e1c0378c4d818a2c925f1c62b12823182074c7c501d21e8a000c63b000100f601e8be29897113441349e78ad223b42ea81ed038e279a57ac5690bb528c613a88c28a4309b440140e980de28da02fc26d0ec90006000805f051e1d8c0b68aad096e10b430c8a85189605b423f8a4f01d112de14787e685bf032c405405f8a4225040b6827304ea2ab43d2884710f6230c63482bb155e084c10e821503be22fc02f842b146222cc16f84b6946321ec423816d0a2a031406587e7133e03e440580dd00962d3c0da8647189a068c45d405f82da2abc518805f08fd250613a87808a43319c0b68aad0a42186421682258c8e11241bd8af5044914860b68aad108e21ec290842f085610844a08647057625ac2288ab1013603e2633c78118c31d8413682770eca1d7c55ac06f156930ee29f8630986b153c31849418c32211c290842b1951089651882248de71bcc35b42d184d61fea000c00105a230c44a04b4d92ea115a168c001114e0b443a2883310ce18ac5a687dd051e086e10d816902ae309c32286470de207fc2cb824b0bde2ae2613c5e90bce32041258a9918f6177210dc7dd051e1d1441988670c560aec10a821b15f603e4079817d01ba271c3788025176a179c1e84ab7956e27225a6c00118621ef24a1c0c512852ac663a8ab0950f1e3406280cb0579250e065801c8bc7088415d413d81f200941e9405f955a31d407c83d313922a9415f8a86800304f4168816d155a00044a182b5050205b402f80f9012e178a02fc16d153a10ac217829105260a0407c85e30043008402f45e398b2098431c81b70bc5293e04e80f881d328ec149828f14c61a6c074899e949b15b431c40018c560b440b6813d05120a4c1488aad128610bc54e8b4d08560a3c13f8caf0d8e1b2c36a869b152a03cc07c8a4f00a62e2c000844d01d202d41da85f107a21264172494385a205b4556813d05260a3c0b68a3b153a)))) (q (q (ReplayFast.packedGroup 6 0x128c49b84c30d4e0b3c0858ad707a12ae60ff86f092d331cc13a8968887312b4003843904e62d1a21cc00701ce17f40008b430c5611c43d08b4d04d2200421c88990fc60ec4493828f104e1f4c4c780e115162ae407980f50b2e164c0b48313148d2d362568b47954618e259dc36f190110e631c8439159525be4b78772966709dc4474b0f874a14642ea4b03884e2c0a4b7c96f000e1df45a18a8d97c61e02509c01300161daa4b7c0e70bfa00043b94841950a1b945468c2a86eb092c126819b0332271a073ca1306ea28dc50980e70c720ffc31d80cf0f4609cc13587c51006158c2bb8a2912de210400781c90d4224ce1598085044e24ca509c88d000e22f451b87e50c122d0c000496f8eaa1d4c2fa8c2490fb11345a3435f86be0f64173887c917317dc253875282a7163455840e781ce054c1baca370c762cbc1398c310f89039e0a9888d01ce00020a9ca3702a60f6c3aa8b43117a001c4468bf707f20f641ba8a691102117c50b80c110990dd60a983db146e2d0c45e800717ee22341fc83d906ea2eca0a9c1530c7628dc6228a3702a61dfc5a188bd14262234547896e82a7226c0a988a7089a1dfc3f2828f168d054e0a988b9100609ac5974153946e054c44648b9946e22c442d877f11362d0c45e8a13111a18e44da88b9161e25be3e2821d12de057c597c0cf0f452c3e3aa82030ac615dc51480d101920d4a4b7c96f0fc914b62968266961708d44df4ab587ee29de060841e94b729245eb88e0946f230c2908cc51185287e24b8b64939f0344064882491d3127426b47d381c21f4a46ec609139d01061678b528077010401d83209077189459d89228fa72de44df475386be2f0a20bc0d1019200721efc0e1131e2ccc12440cd80de20e2063c0c7019a1daa1c0c00d0c710a4e06880c90ed50a46020803f09b5054e0038c7a81bf063c24d84b2800f0e0406f800718b2054a003c0df070217f4003815f04d62ab454a87f318b2309c3e540df8702037c1488153800e299454a80070bfa331c63a800108e2054c3158c7c8523037c1ef81530702001c2da863b05020a3c149829104c6098439387d50f0e1f3c6338bfd167204140ec89d50c7230744b88bfb0fbe23241028b25174230241b3817d039e0b843e9809309da025447487da86cf03cc07a8ba11812058e0b4835081bf0f7c0a983810bfa001c00085b502be2b045aa8aad152a03541b38c75198e0aec6138213043a037c3d487db15ee1f7c4648c910c7214dc2bb8c0914b61f4c22f842881bf037c0b189ae86cf001c1c085fd1582035454a815f01f22ab45aa83df02a6000423885b505020a3c149826304c203ec39387d5082e1f6c15a82730f522bdc0e388c906ce025402980930fa60514214c3fd0e19105e1478153000e0e041408261036e0a4c54a815f01f22ab45aa83df076226bc54c84290c7214dc15a87d50b6a09cc3d48af70fbe23245c78c8887bf054c1c085fd000e18ac1ef8a1f18ea331c3a98c63082e20ec58544178bfa318c63a858d11ba13e420b4a1f851e1d4e633821d0ea5241e299818b09550f7e1c085fd000e057c5568a9507be0a3c63a8c2687bf001c54a815f155a2d541ef8c75198e1f842c6890687bf0f7c1ed8007070217f454a815f01f22ab45aa800108e216d4140829304c603ec3ea88cd0fc2163415a85bf013a0d9a483ca490bba2a2c63f43df800e0e0456089070b6a23343f087db161e16341ef85dc920f0ad40a983810ea718e42da8537119a241c3f0438182a616d431d87e5051e18240008a13143e185453b8381100618943a9821d0f8a2bdc31c88b10ac615dc514845f0782107c060804f07ee216c17e86450a0216dc63847538c7616d400381530fca18240008a13143e29dc1c088030c4a0f6c238828f10ee1d4c14d8647194e1f1431c85630aee28a42048cc70576055c5a643818f461d54074863903b225c41c08177023a0e121c0c6390702185451b84a7034617e42778b2d07d60fa42be836b091529de0988a1f14261f94304800102a62ad453b43818c2a127c28585f90702130255ac213043a1f1464882030c2a1d5431c8577145223c422f83c1083e0d4c2fc80c1005e0fdc27184df036929de0038a770fc9287e45c8a1f02a61f9455a88b914260a3c31c80e9043a14dc3d1858d0bba2cbc22288b1028e2ec2597c4f3120d2ad650983db0fca22e443b8753156a088410c858d0c120004238828f000e29242ee85e90c46093406e8b4c956b001c53bc28f1975284e3f2800702a6226c0708a1314ee2ad44918802956b16d431d863912e21e8c44d80e10762182451b81a3156a144427482fd07c92ad644d885b061213a42858999116129de00380e11581284e509889a943f29dc4014a138fca001c14788b90b1a263e3048b2f137d1a761fe830a8873117c0a340c38186315214ec01100362a820c2cba9144505c62a18cb882a716d4094cc6b0bfa039e30487e4800f001c3048762800f16d463580e702e21dfc3b0800709f213fc3bd8af70ef1001e07387650ec608d43bf85b518d6328c000847102a605c43b087190356248c14d8a77053a1dec57b8779000e088415d89d5025105c6134876481cf054c3af81711569001e27f87690ede1c6403f86810d2a1adc382869d18de24d40cf800702fe06140738c5f188d05c62da8c6b02a6) (q (ReplayFast.packedGroup 6 0x2bc200ec28104c6047414082b705160a3415a89b704c6041459c8bfd018203ec130827504ee18ac07480b906ce1a8457d82510c2611944b080cb0cbe1994164801d0b0a0fbc1fb83fd075e1c0c1e785050c5e16f21b3caad12ce1ebc3dd861308ca197c104853113ca28bc00a817d012602541d0867d0916239c1fe80f900a21eca132c0cb154109460658730844b20bc3a0890e84232ff459c865904c20f1c4f2818b0bf107ce29882048343098c05e837f01a5047e30e84270831042602180470369041e3d3879b0f421e7c432879880db2a1430c887a80d30b1425a400181ce17f4000800700d2057c1398ac1020e01b45a187c280db039c07c8aad0bfa19e443987e3051e037415d895711c201b40fa8250820f01a413b8273087222cc43d8a9502be03e45568007096e0aec4ab806d0bce188431183d1153219cc16b82e1044901b607385fd0c8a0f14323406981ce17f4000800700d201b43d0878904da2d0c3d2406d800e039c2fe800100d201b45a188010c4a0a2432386450e9e18ac2388a8b020e1f8a036c06901ce17f403688050c4a0a2432386450eae00042388a8b0fce041e0d581ff0b0102b6062880a80db01a44b480e70bfa31ac21c800104da1ff44ad80ad045e01b400a8107023e0422083cb8d045e2e9400d8107024207c40f58537038a302439587f1075627da088c1a1031902b607380690bfa25a4635800100da005411780ad0246042660b8382815b039c2fe896918d62e341178ba50036102400a8619087209b43fe8c350fda256c0008471000e18ec092806518b21f2c04689dd0c8a1114545858504ca02b406a814d012607140d08210815b039c2fe89dd15161864542824d06ce17bc31783ce80db09b4563806981ce17f4000800700d201b45a187a080db01a4315843901ce17f40008471000e18dc31c8667152620fc3a78caf0f8601b408289430fc630dc00a828f176a2a2c08885fd15121f8c3a7883f0c760acc0498bfb012a15f4378835b04c901b631b86670c72098c133852d040e15f40e98371002a32a2034c069185e01a407385fd18d610e40008471000e01b408280ad10f6211c3ab88b30eb21f1c119811d024230dc3f3828f176a2a2c0848093022307cc3788169183104262fe8a8908e2211c43d8c370eae02541d580b10de20174132885d0aa6302a076cbad056502b608481050872039c2fe80010792186413a80cb023a1cd438983a5002a08cc28c87a9051e2ed432284450b0a122c5878bc90e2d01b607385fd000201b405682df02221d643538266815b032c034806d0eae211c43d80e70bfa0004238800705be048c61b80ad06b6019c07682810c8e2a2c54487e704ca160655f86f084cb19142cc81ff0b2e0924070884081db039c2fe800108e2211c43d8c370eb21d5c13281cf0126049c3f3828f176a1914222814d01aa03cc1248169157102b6606863b01da3292036c069087201b4296858106e2049406580e70bfa00040bb8275018a1c4c00a838480db032c13a806901ce17f463586190872000403680c50e6a1c4c00a8111050219142c28b0f015a0492036c27500d2039c2fe8c6b0c3210e4000863b018a048c389806d0502277422280ed073e0dbc24587350a321ea438bc3fd0f761c5c02589da8e6b1efc62e87b307a6140c3178c088e2f0ff419987bb05fa1f4a076c71700e501b6606801501ce17f40008bfd04ca006c0e7839f00ce024c633828f176a1114245814d01aa03b412683fd0bde01b238bc08501060aca088c01504ca073c654406d98ba0f42034c0e70bfa31ac00080070792076438b87a50f261c7430c80690aba15bc515806d0222043c069800b045200cc0f581c7012602541d58845029e04344ee864505760f165458bae821b0a3c3c3406d8aba15bc51580e708721e740ec85fd00020f24131828113ba111420f83c50782034c3cc8037005e26643c883a518ce146450087d280d31c5c3d280e70bfa31ac1e4822f03e207b40e381cd0e6a018c0698013021a044404980691455018e005806300da024c0878a2a8e6b08bc0f681c703e2039c2fe861908721e7400083c90e6a034c0098829073e01a404980bb12ba0a043228585161e17543c884f1155d2576093822f0c321c743c981d901ce17f4633828f176a19142228585029a17540a7850f057603e43cf809b14b520a631d895d00e11cd6117837e8e2f039c2fe8c6b0872000403787170a6e15742b7873513e2042c0828109002228741ac8229024207ac0e3882907060eac058805d18161c0a4f8c0e70bfa1864542806f03b2000400380cb018a27c401c828113ba19145a38125029e0aec07c8a8b03f2026c4704b4783d2099a4f8cbfd04ca0d640f48caa8e2f039c2fe8c6b08721cd430c806f01ce17f400080cb13e219142c280c50e2e08bc58787030a062abe16b8c090c5e0f4a4f8c06f051e313239ac06f05bd1a9e1038ca88873039c2fe843918d6001c353815f04ee09cc07c80910f8e012c28a822f163606d439a81ec8d4f039c2fe8c6b0d4e14544f3c969164e0b7c1368ac70f111a9e07385fd18d6000431d83c90d4e27c42b48515045e0fd44f3837f074a2aba4f8c2750c32039c3c28c670a2a2ed44f88445018a032c38984a3126e130c2b382cf145e0f441d78bb68d4f039c2fe8c6b0f4a14543f3828f05be) (ReplayFast.packedGroup 6 0x441488410f4221cc01bc28b051a2964217890b076603e408d845d012e25d2013c61307920a0431b866104c603ec13082b709e2009c27c850509fe013401b81cd038e23d4145828d078a02f40698063003e197c07c85af11f22bdc04e879d127a228201bc7b30f8200dc3df404d83b209cc3cf87910f3a00de183898b093e07cc272402790821e842178027023500be1e4880304c6098431b80c10cc2226c45387a3117a184c13987c5039a071c14380bd01a6018c01b802f0cbe16142d78a7310b6013c183851100990a1e2788613117a02f40698063006e00bc32f85af128a22c4280885b009e0c1c026c41d066621141b5863880070a0400e84e10d4e0adc0268269050a0a1c14180010f521f7442c87e30fca23d427787d50e4a1a0438280f3007a000c36145c793ee2732026c281003a138435382b5009a184c3088741105e224c2e387db1136226444b828d09f2079653589d512210136140801d09c21a9c15b82b503ca1fe43e587fb05160a344ad8659009a2002361c0f914d623e422e8b5a89df27544bc404d8f96323439487f30fda2b1c07980f914d605f406c804d138e2bbc277802314da2eac25187fc809b0e5c4bc804d16ea16fa277c7f30fda271c57780230a3629b44228c9f0ff907960008281003a138435382b7056a2ce431b866103ca00843ee82a78fc61c943ea87270502098c0828bfd04c2045c59281cf183a275404988c9012a2b1415382010b79008627082810c6e1984131810501f62ff413082b7056a0074145828d0b960f1405c84ef0cbe11b41308bfd04c62ce43a3826117fa098c08286370cc203ec05c802109df14c410485af108a321c4f2801502fa276404983af012a1a4454a8aae804318dc3308261036e2ff459c81170cbe111431c853717f6211464f8c87040a0fac0108b8b01f1008634780210d8609fa1f5c18b03a6022c13240218d22111423d8421010e17e41f584ef116e20dc6568b5d093212cc0c78020906f20dc457891111591d1e0db8105022e20cc3a3898904ca1ef40be81cf03a227540498845012a0d6c64f80211141079614087e505160a34421875510ee09840db8263020a2ff408b80e904ca05f40e781d10c7227540498845176202541ad88b1004303e40798021138e06440f246a792c61a9a270c4e1056e00744db87e68b8725d422e44e1803a227452d8aa90f4a2afc13987c704d620141408261038e0734131887b0eae0adc15a80010fce0304145828d01f22b0c27088a9085e29ac485847f08ba02744ba44e1913a184c32f85850b8619942d7842910ba14142df831907a20ebc2fc84e107ed2b0e2228465121622a255fc613003a0a044b0865b115211144854aa9803a2aa444e4ab9832212ca554c613056e045c00e884710f61d6414087e705060a2c402826104c6041416f80f301f205f40e7818b012617e404a83af1552271a557c67501f22aa601283d0950b0a0c3f34a5b803a230a500c44716b927de131826117fa030c29882090bf2062c0e98c87108927c63308aa90fc6279e0b689b693230384325496b8a6208242d7484586b221124aec189002e2f7248ac3b3079d23d64668af71191211600c829c90832aa431b482990b21f8a39ac469028d1a1e03f86bb0d2a1bfc33e868701f229ac38b845d03822d6c00280568e2f1a5437f8a6b01f22a5422e847d16b623e401283d10bce17ac56d46a7913a19be33186368cb3216440245cb8e8a05b455645c790b222722e1c86112c2227442c88988b030f6c61944dd82562b0a21cc133026e192a18bc4dd09b20c5c180422590c608921b3c445104d007600e8367000209b4403436784da0d9c21c801d0c560a043e587fb0c0605b4216847f16fa111413b895b0662184c2c0866f0cb50cc61c383c908021fe41d880e1134a236c07b82cf06220bf402583310fe1160622282810c26196c32f85c70b0a16944f387ff0ffa125c26c8245133d0d9e1368581003a1f2c1b387f88b2f1e2441384450cca196c32e86110b521ffc5bb87f1159a05d40bb872a8b030a04309896108ca199432f858504da0074400801d04ee1e2415a895b0a4316f425bc543160a1ff221cc01d0a4104f611989f6803b0074140813c878b219c1d5c16d153904f61a0833f067601f403d807704ea2bb409e82770f2504f63508b1080c7106c48a401d84ea09dc1408001075609dc09e8787027a0074216847104ee0adc1e480630bf6184c308879908020c341d880e1134a0b3c1f280f708fe310c025896a80c70a0409e801d04c602f4140826104ee09d43c281c7039a1a841318471056e18ac38f806316f6111432f865b0cde170c2e581f0827b0a0409e86a1167200742168471056e2dec22283c50c26106606589af0e610f1613081c7039a098c0828bfd0c56197c32d866f0b86172c47a899106b2024a09ec2750f520a041318105167203ec00e8275056e0a2c1468419078a1ebc390842d002a05f404980950d2202e409e867488332ce41308275039e0f160658712803b09d413b8281000200741d5c7c90f4e1a8459c825181961c5200ec28104ee00743c38b3904ea09dc3d486a11649007613b801d05020ad413180c104ea1e143cd8261039a071c128879906cf038415b80f284a3184c23289610cbe1e8c33285850b5e1e8421487910a0a16f42a1879d093e))) (q (ReplayFast.packedGroup 6 0x100c00e848b01560494062803702160a72105cb3904c22ff41e385f90a660faa075c46501d608241c186a70b0623dc049420985520984104865e81d711940a3866501d60aa432885830706007442280378196031417a8aa103a212a45968535035a130c2bd401d8742019c09280cb018a097455080370946303c00e818c83e70f2416782f907a2128c1d785f881d711940a3826104c6197c10481f3020a14c44f28383012621142d7800f0742019c4ec848b07d22cf401bc57b05f20dca016c00d006e11c408b8003000200b407581d900de032c19880c518ce2a1c4ff803901c21b344df80f51516249c54481a1847208dc012867f08b103ae08b83c9042203a415483830b0603ac20183a7091e11145e5882702132f4c63340eb8b060aa41c1848d1236118432a83a101562114092820b0196031412e8b0106a900b608b846512c2195c15482ab0212076403780cb018a0b24075802d07ee0ff42fb83af0e060f4416b82cf17a2251452f84c48213258415484650cae051c1e480e90706160c12a848f15d60e84422852f019617e417a83af098a0f4462e827510ba0b5c4594037879200dc0d084030a320a9c03780c5045e042413242a7806e08440748583054e0daa105c52b0a5a030c2fc41a1806e045c00683c9034207640378331018a08bc63389ff04ca1b340218047088a06d432b85c90911068610882a901d20e0c50d858281d3004c005801517b21d6201bc465028e0dac56e8013001600543ac835904ea2e34389402f959e28fc2ad87c2801b003451b80e90f4600dc3f2802f017b2cfc44d402f8f4609ac40182730f8a0d343aa83c9005e160c11680bd0aee28a41e08469174e107c069825d140d02f6309834d0c6a0dfc4a9865301a60f0c05d85f9124a2fc402783f7064e131c255402f8c260f6c01b87a304e61f144a8826b100611c41e4826304c200bc05e8063038e084c32f85af03420c1c2bb85c7145103a651b8003022e19bc42c88a7117a1f940b6820b11361a140748b0b1005082e51b8117001a184c36f87c501d218dc64387db0ca618e42b18a290782107c060814306562fc4156820b106d1f6e643861310b21f6c5148639078211a42e38abb083e0c1c0608a5f06562fc41068837844e06d23edc5630c711b7e51b866f114e216445e816d0d0b000c537400d90b628dc1e486df100609a413587c50f4619bc54788b1001a266444d400d8c2603143aa80cb154218e400683c108d2276434246df946e216c36f87a3006e057c139842f0f8a25444d488bc8dbf28dc00181170cde216407488a70dbe22f21f8c3c108d20fc23cac21911f11a1620388508873123c24683a708050a9e32a82a6858b03843ac884710f61d5c00189bf049231b45bb823503361a144028a7d0b0610e407b40db858a1b8406d86d9060627a23a3c42910b91d061d783f68a270fdc5f8830a8487219445d8ad10b0a1d0428985ed0c0613f426c824315811d06423887b02be000c36185138a262172361c6030e491a761d786c30d3a0fc2392c4e101f11b0e00183af0bde0fdc06a824c8d4f0ff450446298c4e18a455b46598856323a2e3c3c108d22ad22e1cacb147a156c457451f8c1e1f4a289c6651415140633283a508ca2532270c05300a20dd221cc09500ad0dae32b865b0b52160c1c188ea866301bc06580c50e6109662b385130ba10136232861315a216a415683830286096402642a78a32238a143cacd08061232142c96108ca184c3ac8657041e168c156838302862b4c56c82598782107a12ac6130706119432b81470a5221141b5848e8267254c30984650cae21942d181a715a61e545d584ab03e214541bf8071014e06d2026c6570b462b4c422401d835202c2001c2b7056a000400e8003118e013429b875d10fe1d6c14088c504aa1e9c1358273100e1f24131826117f62a3c618856d0aee071c45a847111822fe427f810f01e6024c0998095174230242e085bd05ba0e6410089b084ab0adc15a804d000600044628537003a231c43f82810fd20a0c145828d100e2ff45fd8bf9193e15ac45a88c109fe170460580f9179a2e82026c0010006007431c88c6804315ac515400389c2000c01082b7009a0ec452c89b70f0d0136337879b158203843ee40378cde229a010c4e100060ec41ed82b7009a180421c8c33050e2a742e185b5191a0084308803704b209541428283150617c43f088cd093a13bc5008690806f000c15b8037136e1f2a01bc2b7009a000c270800105020a1c2e185b5056a2ce44db82a6804313840018281009a170c143866f07b60f2401b82b70006180464685b5153a0f6c619843909c20ec415a802104b209a412a828505062a0c2f887a911ea13bc348851f1401008601087ca806f098c08285008043000c270866f07b60adc15a82810042209c4ad803708e60cc22e1c9f10c6d14065fe85c6850f0adc33789b70fb90136270866f114e000c4f387e4806f16fc23e8585141d009e1d78a588007000c013826b05061e1a013c00300020a0400e84e10d4e009c3fd87890fe61ca43e5895b05160a3432c880114d6242c27785c2804f0a042708001003a1a9c00182b704c603ec013874110c6224c3ed80370f31009e2708281003a1a9c00182b5005e098c01382b701f618dc330804d0c26098c05e80630cbe16145f9404d955a) (q (ReplayFast.packedGroup 6 0x9d4001800114fa1a54347868d0d3e1aac37f86e901fa116c08f802b0a761524586402b800a170404d8aa50732065403082d90055048606c82b902d2055c13b871d0f1a000c0908133038327845788495093e235c3cf41338b7a17045d181ff154a109c12582371565048613b80e10f32036406a816902ae11c43c9871d0f1a000c00083c914fa1a544e3869f13f61bfc07e824b06ea116c08f817f0f3e29fc214879d0213127c2858184820f1e143c386030e3a1e343d0822f020e092412680f5032e17bc11c804b079e0f440da862f004a13c428a81090f39041e3d0866508e21e1c0708799020e184c232850112c208243c882ab026613f429b856918121e72026c253001a09dc00182bb042611c430187930e3a1e3413a800101f203cc4ab80d501ba0364070879908ca013410c86950dfe1a8c22d80fd023e28640e08051004a1e4409083d083831c743c986910096180c3c688f913f6302c12583750f3a065c3cf81bf8a1606d2033c4f90a0a1e7c2148790809b1e4c38e878d020e23840fc81f50bbe092c18b85ef0dae0f4401289fa807b2c5c01e401d803a25a400680030002019c3f3804d115205b415d80ad0c06201411a824b03ea1d5c43d82971152211c0ec88e101f732343018235049607d414b807f0d6e19f44df8a6b0e2e243c0df852501f502b60b680031961013600e896908e2019c40287e7046a0034301884710f6045c0018297137e092c126889d01aa11940268169057203bc31481c302c6070440282350c06093406a80c50196184c40581d701590706232885d038210a41fe88bb124a134447e41d78eae211c29b809b1166128c5d587b6838722fc4308284815b02b440541c188e21d5c43d885d198210a437488bb03361a3a056c30f03e62b8445982d7063e0f4417e8740809b00744b4800d00ce1f9c00182bb042602b40358603100a08d412581f5137e227423887570eb2211c43d81d9022e0314405817d009a22fc66381a18c060a5c03f86b70cfa08d412680d90496067c07d86290b0e13442f883b30385058e27c85050e8e22ea056c00d003a25a403387e70c06201411a800304960aec0fa8213137e22742328613052e1d5c423887b0cb6197c4308585023a331c03f867d0d6e03ec0be80ac81f71b64301824d01b2092c4df88e7033e03e436184f9004a0c0449084d680cf09b400180670ff605b4016c02d0575019e13687cb0fe6076408b800301f6019c309861101961fe465f816301c2249c5bb815702d2092407a819b06a1019e13687cb01f6003400181a1029e055c0b482b90196019a04dc5c10c06302c5d08aa50135019e3e58a3508e2256c1e480c50fde00540e08801096e2e8c2e08437070e246c0eb87f908060384187806683af0ff40f987f118161ff42518bab03a31edc26241c18cca013414341a184da1f2c07d80030576084c0b1806b80d6304c0eb416384da1f2c00182bb146a1fcc3f680c50fde00540be80f301f2035407089570ff201344008219138e009402883d10fe204861d783fd12490136332804c81f711c4136895b03b2045c00181210c26184406587f9197e03ec1d880e10b2e2ddc4d7815702d20ae454c8249100218bc553412184da28d44ad865b0cbe19942c2880102420ae4290412180060aec10980fb023b01ac5fa81d6821308dc0048b9e81f7000c15d826d0fe61fb439481d9018a1fbc0be80f301f2037407089570ff2184c23289610cbe19942c28cbd043201fc4e386bb004a070458183d307a2286421b862d0bd6149c57740eb822e3132074c5ef0495030e0ee81df0965026e55382e10732092c4fd86ea80cf2a9c12440378a8e302a016c42d08fe0f4c5d180f9004a16e4344401d803a00b403780370c26032c0628825101610b420c4037805a032c03780c515422094164880b008a05b421683cf08322dec1d789c0805b259c01686131796279c5ea402d92ce05b4074800d022e000c00080cb018a00b40be8bd50c06172c1e282bb133e03e45358213013603740258037075e17bc2fc824b031607d413082670d02160c090811d0e0a02c41c3847d01c2117201bc96702da000c1e282bb133e03e44e58a9507a200943e38215138d007608b801d0bf6184c3088109006e045c00181d900de0cc458e8b1101c21b341248b7701e603d454589270336058a01bc1170212184c5e580e101d217ec08b80030792032c06285810d9a00b4222817d006e1934131826101f604140e7851f0172024c16080f5124e02540128313190500de30980370552160c1c18438806f1844309826304c2197408e81d1039e0a1c2d7402d97b20b7a00ec01d08e2045c00680030002076403780cb018a319c01c82bd10160994301802d0662106407086cd137e249c21380f515160682016c0450196031403782c903b2045c232814707ee0fbc2fb83af07fa0f4439b82cf05ae2f4426285750ac20d6200ec3c9005a03a407580cb018a2a8400e835712ba2cb200ec0e9018a032c550817d001a00b41e480eb1796180454a89270cca082c2c182a90706194c328801d074e00dc6198117000621142bf810b176e099c2fb8c21040a1be40338275197a319c3e08bd1137e2efc17080ab84720022033c00d0c021f9c45988bb05c20b1201bc3c900ce049406580c50186249c55085f9059e128c2bd8372803b) (ReplayFast.packedGroup 6 0x1faa0dfc61b1875069e36a86ec834301bc3b041958c2a0eec2fc4187819e1d7a0b4c58711d1058e28786111021055e25081d5193a074a099c34b06ae15f2090c3f916a5047e1d8864b07c2038c380411d87c60f840728a468213190c2ee81f7169d041e28a8af481fb18544eb8c2481f725a441087ad01df09bc3f540ed80a20b5419140eb87160e5461c40d786fa30042ce4087810e035c3e38273019e1e9206bc08704ea09dc056c0cf0f09026e11a8283137d021e0008bce80d7159c2ed40678ac227ba026c435135100f603583f6800728dc3f2804d0cc6229c0b68003136e226a001c0030002223451b803d100609ac04d403d8776184c3aa803d00ce02b40608086815b034406483810fa1026e597888c810f0fc42e3806b87f60c2a033c5f904ce062c612404d8c6e28da01ec203184900e628c82eb07e9000e0018c770f890076000800d84ea223a001c001019e2232000c001001a00e4403826d118e000c1348c310f91000e01e8003000200343f48039100e007413688c70c6e11c455582690f922a3c45a89a7052e331c31c853710961d6c15c804c807b00040068039100e1fa411a801d04da231c31b8471155609a43e4826b151e22d427f8003134e092c14b8cc7190e18e42b18bf90812212c43f875b0576086434881a102fe29fa01cc00d0002094c01c87a7007a000400688ab02be000c15d842f04e61fa404d8556807b003400080390f4e09cc3e4800304ee231c46286791182057c43f83c90fd20d3415d8cc7158203e410c80e101ba321c44f8bf911e218e454780d30a6e22d400f8c0b11f100e6000800d007a003400087e900061f2403388ab02da31a415d821d042a212c43f875b007203cc07c8a6b02fa038406e89c70d2a1a3c01280510dfe1ba41e9845d085629d2033c00d00021f2403388c7003a000c23886371556087415d8cc7029e055c31c85370fd2212c3ad80cb0072013445a8c9f14d2128c00d8bfd180e18f407640678002003413a87c9007b01bc01cc0c504a1007600088c5001b00e401e8a21003a00344a8866f14ba000c000806704d61e3438e87930f421e6c15d8cc701f61e1a033c0030ff6200404382ba80c307c40328092807b00e400e800d000619bc01e815702d205b415c87fb0fba210413487bd0e8a20cc31c8a8f0a6e0134450403d803a19bc01c862b001a000c01e8a6f00c20aec66382130432019c0568aad022e1fec3ee883310ce06840be80c500d62092033c03d001a007401c866f00ce02b62da8061153a000c15d8219155a331c00080cb018a03cc07c8a95010e03ec47a87b102fa2a5454786390a6e1f7c6048ba105c2035a043c00314de026c3e54067803a003401c866f007a0184643800314de045c31587fb0fba20cc4338745046a180c06289bf04960aec663889303ea084c0d0817d104a04746028abb140501860018a6f00021ea43de87210f5e1ed43d582bb198e03ea01ec01d0cde00e40068003105221043018aad078a0aec42c880104d208d414b824b03ea02b44704039803a00e401e866f14b900f600182bb04a600e40308067000629bc10982190442021c04d87d50f0e10bc07989af147600f204dc221043200042e583c501e603740708686810f0074129803900c2019c04383c90f361f746488ac101f20354070804b1126184c64388df08d22eac1e083f104120fdc2038307065206d40c481a6810f000c53780010e421ef43c287b50f52178c15d821915822cfc06e868680cf018400e803900ce25443d0894b1149019e00e80670f7a252c3c2406784e621643d040618cde007201cc01d001a000c01c815702d205b415c866f13121f7442085b50e8a045c315806106960d5c39a810b17fa224c31b863904ce19343288afb01c2209c2be81871212092403386f080c3018442040678336228a030c7451066275402688a1193e29a446f404d89fe026a01cc01d0cde045c129862b000601340ec895100de032c13f86c9018a2c440758989128600e466382bb133e086406e8694809b013400e866f022e094c31580030576087410c82210f7a1c843da827f0f521b2434a80dd133d013600e800310520aec000801d0cde000c2e583c501f203cc54a895701ba038442c87c3113222940ef82150e6a29ac34886950d1e1bfc374845d08fa021c5ae839b0a3618e418d8c09147900ae0d88936803b0074015802d100a09ac3d2402d84ee09b43c4402b803a00ac3f387a502be21ec001802d115210bc15d8ac101f2247463c847f01ba009418c87950d1100b600e802b0f4a00343f3860302be1d5c423887b000600b466382bb158203e4109821901aa037406c80e100961a4444e861308ca058c03089fb0cea23e4026824b02fe267445940618c060144012885d07a210a434e404d8eae211c43d89fb04960dd40cb81bf117500b600e802b0fce1e94560801d005622fc3d2800d01c2090c44e402b84ee000c0158a5d005a1e6a015c2770f0e01340b48157029e003430187930e3a1e3413a825300060004083802b0492093407a85e90bda17bc11c823715f20f3c1e884270c5e00944728c6d156629f40fd852680570ae40b4815704ee11c400686030e3a1e3400183c901aa036407080ef0f3211940338121005607042de809b0b1e1e743cf8429021100ae15c816902ae09dc3c9871d0f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x3092270c00b178508ce005823289bf002c55044d1801620d2163c00b058d0b3600582cc86a7002c1a9435580160d52165c00b05950d260058348899b002c42644c98016160a114c00b04510e1600583848127002c04944bf83460bb225bc451055e11ea255c3fb07d904863b580478956011c00580010e7e18ec16388390e3e057c13980f30e2630c4090873101c21ec2023c80b00021cfc13b80468957002c3b580010e7e1c54255871f02be309430987b1136e1cc2255c76b0002033c39f44a78a320ea45c3438b871603b2252c4c9120d0656264896a807b065401e416382c600f207ec0fd0079127e2648a5e88eb1324289446f91ba00f222dc8b9007911664c1803c87bf0f7c01e443997d600f2214caf7007910664eb803c8803242401e43f3928a00f21f8c70d0079013e027803c8407080c01e43ef920a00f21f5c4ed00790fa658d803c87ab294401e43c793fa00f21e2c9ab00790e8625f803c873727e401e439593b200f21c1c98d00790dfe4c3803c86df24fc01e41a5834a00f20d1c1a300790c1e183803c86d7169c01e43598b5a00f21a8c5ab00790cc62d0803c8657129c01e43298c2200f2193c61500790c6e287803c8633142c01e43178a2200f2186c50900790c2e286803c85f313242d742ed89d200f2173c4e700790b96275803c85b3139401e42b9899222da132c5a5007907be26f803c82ab138c01e408b894a00f2044c49f00790206264830c80c713242d9404989920c2a022c5070079010e26486168017002c3aa40158ab21742009c4271229002e38d80430102022c04482e50e5e1c9c022874301c2026c395800b00921d6400a801317d2005441c40498116022400a800b002618dc33182b304ca2b0438f40458e5e010c040808b01120b9448c83f907760fcc309875d0026033c024804507de018c2228727176a0acc31282630e55010e0448081011600540058013104a284c02181ef1232012415c87430e2a184c02283bb07ee11140aa83fb0e6e0c5c22280150016004c3c7816d16b60b9a021c727008608e411b85ef0bd20ae43a18603002a284c0aa800b0026209416c8c030c8e0a8412082f512da022c044808101ea0144012873707a20fec48c42d981120204045872700860ae43a18603002a284c0aa800b002620940248045088a1144172891907760fec1fb87370c2a00f41768727047208dc2f480150016004c07980f90482014402986450b3225b2021c0150016004c50982d9002a004c005878f00860ae43a1815507f61cdc17c87270c06284c1dd80150016004c41280890092011418d803d06321c9c39987390c261d74147872486370eec00a800b002620940448049008a185418cc3f7088a11bc5ad875110b20c5e3ac8b6d008f033c38f404385721d0c00a800b00261e3c18b80150026002c3c787271426180c17c82bb04260ae43a1815507f61cdc1dd882506321c9c024804700861ccc39c804509c21d3430a81b507ee143c2228b5b0ea10c6600a80f914250c5e3938049002a002c009828f0e2a184c2e342fb89422af217cc0151426002c00982ed10490ae63938015142605540058013104a0f6c20083c9167e0ae217ac16b19310b564bd8029096105560aa80151426002c00988250112012402282f50e860fbc222847b02c20be438f861310721d744a3846f05aa0f3a17cc049002a002c0228013121a2d8460d873e85eb1c9c00a800b00262cfc4d782b885db05b439742e790b21d42172c01503de284a15ec009096505563938603002a284c0058013104a055415e874285bf150c2dd4155802a002c009815505b31cfc0f7c0010e5d0556024804507de1114393808b011202044868b530c2a184c167803d0eba251c153872b03de27740aa892b0c8e17743ac87510496179431c84cd0a6e1594258874a85ab0224040808b0e4e180c153872b03de2b5a15ec727002a002c0098b3f050e0ae641c871e850f209c0708474850b03740ac80f284ff159426342658116005431c826117fa2fec4b2835882ab1854309803d14661d7202cc059036904261c88b9917361134219847d17ca05545b781090b7d00f640d8287057a22ec15c86390c6e09fc13288a310361f840b382730f8230c42bb856310e20ef406880c90ef61c8c0798b3f0d42035444b86530c9a00f41f8427f850a206a132c81b04fe1e7c13987c104fe0ae415e88bb10361dec000888901a2032431b8639151e1c8c331857704ca1a840e4814312650b16140824c857b206c13b8287850e1e7a15cc81b0ffe09ac13f879e855b18742118630854f1894489412d81ba03cc26e812d11a5054606e815101e50a76217860301f203cc48e8a6b139211ec14e8319013a0374012835d05ca1b44349868f0ce6117414f8afe853b10bc4dd41d1877a0f540e84287819e0a1644480010ef509fe3bd881b0002033c44442658c72099c31b8c0d0392199c2be42558f6e2b820e8c5f7077e074416540ab89ea125c301897b096200a40558374838717fc27e82ff038509465b384b281b7180424c849701b500d601a836f05f506ce0d9832e84870bb4173887883af075c3d642218bee12a41af421186b2006c0088019058e0b2c1ec420b853220ea104c625160d07ee21d863083e711145c141d78ac632820eac14504c5070e070851f169627b41f341c18c3e) (q (ReplayFast.packedGroup 6 0x1fac30f881f02fa2024396816305be0cfe24b85ff12f62e8411e802900110cee28a8b2685bf13c427a8b2710310ac603685fd046a0a645028437052e06ac4df8209054e07fc54b86fd0df61ad415886e484ff017c3b38225018a032c3c7881f00de1fac0be86370f9a08d4301829704fe208c3128209054e0a640d581ff137e0b7c526881c85bf16d45248491033e1bcc54b427f8c0601bc3f5823502fa2024396863b0b022a445478819181613fc406827f062e0cac0d183950aae0ebc521881484ff01b45d082dd05c20cea02fc06d044a031406583c9000225bc3b487190ed61e0c0be806f0eca09fc29b805f0f0218dc54789510b021de43be877f09fe2e8460482e105ba1d8c14182350c06092c0cb82df0677125c5dd8ae50be2064c3588ade85bf1db40be87190ed20ca418b832b072a0b9c2ab83af0b0a1dd41e785bb08e6047a02fc001019603143b5806f00bd09fe00080cb018a1dac03787650c7209b43c042258ec200043d641698b1e085c2df407d88ba01ee03686fd0df61b64372830102d101de18383fd065d01b6407806d0b56217a036c5a100da14ac43f858710e621dc1a0833f067601f403d807706fa0ddc13f874905be16ec4378537044a24a4427427f84fe21ec1be83770a8613fc2dd406d80da21da09dc3a507fe117c18383c704860cba036c06d02760eac036813b06f60de443183470edd0eae13f887b08ca14c443f422586fa0de41bb886f063a270c2dd413b86820cfc19d807d00f601dc2fe8601044a21fa036c52f109e01b41d58877093e172443f813b0af62b7419486130a4104ee1de848d015e107c067813b02f114be03683ab074a122224fc39f09110eae1bd837907f221dc431876f0c020d1e1f380e10fa901b6439806d0756218c1a3837d06ee16ec29b852f07050eae435827f10f621cc2a18af3068f0b7c43584ff10ed0b7e16f84f910ed0b7e1bf884f0a0a21da12fc30d0112097a036c27f05be17ec309806c85bf21cc43b83f906820cfc19d807d00f601dc47f849f0756012416f83470e910b7e13f887b06fa0ddc16f43ab90e621dc24f83f907760c1c42783d9059e0eaa2e4c27f10f60dec1be86190b6717f432145a5860e12aa24fc4f90a0a0c1c42740af891a02bc244427f8b4209fc549863687570de41bb831c84ff0eac2d0827f0b6a14ac43f86130b02119432d8657041e127c31a45a18b42203a13fc87707560d0419f833b00fa01ec03b85b310be169427884fd09f213d442788730e920bac13f45a58b4a218a2d9c37906f60eac431860b16b116961d5852f8c160dec1bc852e8a670e942ed452190c613f4305837b0a420e72112c46504490eae43b86370a5621fc1d5884f0cc221cc4ea85328a5731d43ea828f101d0eae1d5880f065221fc29587d48757169443183ab0b66217c43b85fd101e0dec1bc80d1019204841958c570bf1169640783ab0b66217c2d285c7877614322d9c80f079216be000896e8b5b0cac0d185568b5700043b743ab90fe1dbc1d585a78b0218da1d5c3ab101d16961ff85a187561dba14ec1610539047e307811e86eb18341ba44e78c12139a08ec60f0239165e30f8628807f00fc628412f8c1204ba1afc3ff06bd0e763058874827b020c09e42098c120822153c609054d09661ce825887eb14541fa447188e219aa203c471080d10162388404892311c433643ad88e20eb2236c47108d9005e24880168917122c00b448f891e005a246c48d002d122624480168927124c00b417582ea005a22fc45f002d0fe61fc801687fb0ff400b4485890a005a1d3c3a7002d0e961d280168907120c00b446788ce005a231c463002d1186230801688cb119400b439f873e005a2c3c665002d05de0bb80168903120400b45838cce005a2c0c663002d0ffe1ff8016874315c41d0457b8036006400886ce8aaf0c9c18382e48a671414579453186f60df45ef406d80da21fa297c3e10a4317ac290452b851e31d2290c37906fa135a28dcbc71115144e1c4843108fd11be14c846e8a23190423d4227845a089c0494017802e205a286c327060e2d8200bc7770a1a325c00b41638656068c0b141a786ba0b8c0d383988a1f179425945098a2e0bba1f7c31707dd106e25182cc802f005c45343c58aca0f12168c2650cad005e40b87770002221406788170f360b4440b80170836228428787bd0fba1ddc00088850e8a20cc43389cf02fa080c35082810a12331c29b80aa8a1f205c5dc88170eee143600080cf1109106e40b8777000222144548a8f0835142e10c828b0575142631c88a888371ef40678bb8802f1ddc3ee80171126229440b841b01c2180c14787d3131e092417e8585032e1354283c31b05d9106e45288a910b222aa00bc8170eee000444289cf102e1ddc0008885019e22a445288170eee000444283bb0fba297428387fb002e17e430988ab051e2ee415d87bd042615b44a940178a02005c1dd85f3065612940c486370c72099c35f8b630b9e030420d81b507ee274c02445078f3609ac40b4501894625fa276c3fb16a5022e04583310a6913ae07c80f502ba271a274c0e11245073e02989d08223073c08841d1802e072403786be8017002c0e842438016090a105c00b041503f600580fc80c3002c03044e7801620ea09ec00b0279116e005845a89cb002c3a944e38016) (ReplayFast.packedGroup 6 0x124a063c0c70f4a1d7c07089230f121e2c14780010a3e263c124879709aa09d43c280d10192080c02340c78f161d7c070871d0f1a0014301828f0a3e263c12488d305fa13540ff845508a618dc1ef858309e21e8466382bd16de291c1c58c6c80eb1d943af81a1018d00162268005051e01d408c88210c062f7c0b2876682f7061c3b94165889a038417a83e7089a090414f82a1148e059426584d502f504661768075000a0a7c150828f0c0620842268c3f07b6312408c8bde85db001403a828f0c7611c43c587671896033c03941198c32113421a88f317ca281423c81190a3a0e241db83aa84fb022418c8985097e0d4a072c30308f501d600280e500e904260cb8245168a0bb2072c44d01c2180c1f382fd000a0904127819701ca0f8c2f38b2b0b0a0bb4278829f054230fc17a807f0e1e1adc1e38697148e17ac1ed8c490c560a64147819f02fe0c8c084827c864713c42cd851d09660c6418d88ae81cb0014226860301ca038412083e307ce093c2f384d5165509062f7824107c505ee0bd824e82cb11342f5816507c105ee0bd8c5a82cb17942678b2a81cb001403ac28f0ecd01561e28780800b21f422683db0c06318c62488d312b2177449580e50bce188c310858504960f840cb81ff05fa1354176838f09e211e403a82b100fe047429786830d6e0d8c1918055000a067a03ac44d0c0625643118c6307b631242ee862111a60394495824b03fe179c1f084d5071e11e423e81970b0a0bf417684f11846295c03a8b8b02ca05bc1918363067e1b2c13e4303814211e203ac075089a0f6c62489590bba198c2f386230c420f841c7830308f21b5c36c83410e160d942e0859a8cc7113404f4349819203441a4409981e6026407a45cf82c603d21a7c51712710cc6335866311221e0c411833102be199a198c7830fd20cc44db889e8663231c331889110460d3c19845cd8be6138a1a7c0cf0f4e2a3c33243318cc6224446388c50cda22d41988aab07f213fc2f18b53092e0d3a198c7e90cda231c41188b5092219bc403867305020a2c31c82610f061fa43368663112223141dd884b0a6e17342e7856d0ab61f24198820517fa03f43d381b512f613d424b82d50096063c03646738cda198c44888230f0623140b6849107760aec31c85370ada1f240ee897b01f919be3318891104609ac333466d8c6e231c335c663112226e4333c0cf0f4d199613987c88cc71e0c00088228cab13fc2a18ba08c97154c2a0818f0b5518f613b82750c6b09b43cb862d8f7203343fb462989fa2f6a2ebc445070e1222168c177012508a623082d080e708a43dc881304ea01ca2bcc22f0db90fb623283ec845301cc40982290c290e161a583570af10dc61fe84888453204c03980cd189d081e14787d883a708a42eb40738c6e223a007c10b17fa003c0398385180d01ce007862d0f7209d4092888f01060214140814f0566216428d82ba801f18b43dc82690fee09d4447800f0a5a18e2007c62d0f7209a43fb8275111e099c10381d3001e18e41b88073105a020c3b987d90566169c39a816d0c5118b606687f704da223c41c86370ee61f6404685a70ca60e040b6841f078218a607980e11105185e28c85d28c2b09b43fb45338a3214ca0eac2270556075432f46118c322922255c3bd119504ee1dd8327060e12ac185813a866328545fc401586620052168c32905a1169619383bb0b49183e17183a38daa0a1a02bc3a300ad17ee0e5856303d9178e22d803c8ba30bfc1c88b6b07ca0f9c02883b9089e13ae473827e82e7161416c4099813205ca036c06d09d504260368108815701b4055429d80da0a722e5c06d14f517260368a60887f01b421f45ab80da2392034c06d00d10dd603683748b4301b45b8459780da32da2c7c06d14f915ee0368ae28aaf01b461b453180da2382297c06d169d0f7603683dc854701b4151452b80da2b92290c06d0d79134e0368b96895f01b45de447380da2d42152c06d054911ae0368b4082e701b40b9441d80da298a1e3c06d15910eae036890e86fb01b454f437b80da1b8a1bcc06d14fd0dde0368672868f01b433d434180da1b9219fc06d0dcd0b7e0368680857b01b4348407f80da01fa158c06d0d1d0a1e03686e084ff01b433e416380da271a0a6c06d11f1036e51c801900360044090406f883a17e202fc05f044a0314065878f0792036c29b827f02c6206403785430c722082037c0c501961e3c3e6806f0fd6247c40e8ba50ee230540f881ed024601940e2818b01262eac2358823011a053406a892284ff017c40a80db0a6e017c3b38225018a032c3c7881f00de1fac404811707921f340b1881900da08d430083b1135e0f4425785f1050e165a0b1c163126e2b841a58c1e81b7017c3b38225018a032c3c7881f00de1fac0be880904fe208430f80db1032128c3e682351262004c158882302c62eac40a8927057a0b3c1f941638f6e058c49b81b114210af630183b101c217c41f284d3049d058e3db802b0ee1036e410881f02c601bc3f5861f02fa202439684ff067e207c0b184ff104201bc3f5817d0656068c06d86030f99036e036861f10121cb40098ba1181230d4170880d062e155c40a80db047a0af20b1c06f0fd6208430f881f02fa202448f881d174a2e3451c840902c6208c3e689310561058e19d881900de))) (q (ReplayFast.packedGroup 6 0xaea15bc5ff0a060adc1a1849705220e7435a83e501ae190431f828f08f611f420683110be229140c183be87cb17fc281849708960a2c23d847d081e103418885f1030629121cec70b083a167215bcbe70726077e205847c816f2d5c2ff850303c60afc169827505ae125c14881dd016e0d041a38709048a1bdc2ce82bb088211da05bc1e305ae00fc2ff850305a609d40ee82db092e0a442a0859312f6063c0f080b70d661bec12282bb05160af422e81de851704dc146847d06220efa122c15b02de0af205bc593057e0a44369867508822f9c12282b702b60f7413f87050d6a117405b8478848b11ec15d813703ff0b7c3fa40b786220efc4fd8c6d016e0a2a0efc3931716029201fc2750bfe140c5ab84970522078c15f82d705a60bfc26b89df137a07fc0ef854112f6063c16d81dd007e113c12286d30cea11041dc8be7051608e41f2424583fe1acc15e819d17ce05bc22082bb0dea08fc25588e6807f0bfc2ff839d07ce0ee433a803f11aa091463482bc83bf0d041a3833f0e121bdc1ee859d0882144430341dd83be07744bd44ab87720a2a1f2c5ff05fe135c0ff8291077e00fc35b83b900fe0f9409a887488ef2f9c2d041e3892e140c0f184b4840310841e641fd840207f2237c4970522291426b81ff1482167406b870908960d02236c3f904150b460ba82d0850f087c4bb40bf8b1a0c0436d86d9050e02fc2de80a3071a0b7c1508472850f14f42a68b3516920a1a228c54d0b75111e06083f687e31894237438b839e148204fc09f0569056622280d507e102b60ac82a101590d6e0b089a886af10d44dd404d809a1eb20a2c14508d908962da891f0c2d013611287b9019e1e140268cb486930ffc25542b589f22442145c5231645047e0ad828d057504761d884ff12f2180c16e82e1023a142c14582190b7a17040ff8477049608dc08f411d888e047209cc8d703360a2c2ef412f962e0a34126404d844a1ee431b804d0f86160c3d486610f920a3c067878502ce1f1430187210ec20aec34580ad022b14c4078c167196102b606e812f08a204e2026c7b909761eac056863914d20e2c026884901a21ecc1d48712815b1ee405687b90c72045402685b50afa0d6c29b87a90f8a1efc27f87af06ae142c3b082b5198e14b425984b10052015c1a480f10b3305f40b1452d8f5212542f68497137e00f43dd42b58f521f143df850b0b6a1ee431c81150afa0d6c31b804d0a6e13fc390828f051a1f242c08979057a0b7c3628711097a136c15a85bc897b0b8c01280f886af057c3b041158c7212ec3d5835717f614b40a180c9019e045225dc26b0f0a033c11287b888a7000463c8b1704fe1a6c49a83ce871f160c31b431f8a06180c0028a41053e1124322828703fe166436c8c2d04960c1411b88e709a6014418f427d837e18c42a7833e838701440298162810f05b44bc816301e501363d48761009a18dc31c80870f7603840e187c90b02267c3d641c38f521d8407087c50c061ebc39080050b061eb43e1857d051e331c1ad88d3131e0924229845503fe30e2043c04d0f7e18e4187808709d60f6c1b68a2e810f0eec3e287a90ec218e429b85030f5e1c8406780d101921e1438980fd02c205f424b8bc101e60b5406c8008809b01343d587ad04d602b2026c04d04fa1f240678785010e17dc1de84c507160e3c3e34087861e0f6425d87bb080a1ea43e28761019203443898395010e070a25dc61310da138a13ec04d015a1eb465a87c50f5a18ec3b087a9170a18e431b838b092206841ed87ba809b1ea43b0830f110212f43e484bb04fa01343e1859b064e01143dd830907be0a3c3d6459b8f8e010c2cf859b0f55167e3e3826d0f59166e3d487c50ec21f24187860309d6166c0b08785185211146088bfc8b371ea43e287c90c3210243018513071e1e14614844513ba300c321847d0542164c1c98aec89d70ef4275451d88be29dc266438f84ee1eb2026c7a90ec2220425e87c904fa1f1c30c84bb077a0bc418785b50afe0e0c021858d14e2082422287ab083e2edc0608785099a0fe40b0804c84fb12ec25e87c9061e0e3c3d58b850c7221243e1853712e21474193830904f914761de830f008613ec275c3f908be285c06084cc871f1d843d48235053218941c787bb064e29245c287c289770ef427587c70bf212ec31c44eb85e60ef425e87c909d61eac2fc84a310921c4a275c7a90ec2186418782350532248c153838f01aa11143dd83f70092022418c846e897b0ef417982cf0ec20f5c25e85f9077a1ea43e28761061e180c04484a300921c4c5b08ba70f7611140708b82897b1ea43e286030f5e1c84194861309fa1eec07082ff16fe06640cd812d07ca03d432483b900a213aa043c7ad0b02021a0b9c537097a12ec0b985ba89b712c458984970b3d0fb62de83ed0b75133e21d8a04899708e458a43ed814614821f0c4970b1a2da425883110b750f6e1fc8b528737161c1cd43bf89ae136c0ff819c876f0c5c2d643a989460d3a1c7c9bf0f510e2e2af8cb2813f027c290413d875204f20a0c141083d0e261fc85e286cb1e84135880086472a64544830386822e0217ac5ff09f2163452485e509b10bb61fc83bb0c260fb2120c3bf0595005e1d3801683430ef4070828f11a611145db8ac1018d0596247848d074a100a08cc3ff074a) (q (ReplayFast.packedGroup 6 0x1e2c02384a304da1e240e484ab04ce06341408bad0286065c3c382b303b20922015c3210f1615dc3cb80c70f12011c0158090818f031c3d1878b0f0e0c8410a85ff046a0a0c12681d98aee1e5c0688047083a002c25186130bf1031e3d1878b0f0e0c842bb8797042a17fc3d384fd018e1e6402383bb098a13040ec82eb07ae082c3c444fd8f1615dc3cb84a3008d0c863c387a30f160c8410a85770f2e1e34023875f02fa05b413a83a901f203cc3d287910a0213f402880530f4204e40b143218f1614cc3c582150f460c843d084f9043a169c3d3858d17e5021e0b6850b010d14ce13a87a4842b15dc3cb878b008e1e2c10a82750f4a1e2c3af85330afa05b4079841d0f0d15f63cc87a30b4e1e9c2bcc0c70f0d14ce1958577007a1e5a10ac78b0aee1e5c3af87870a660a4c3c4809b0f320eec06480d1042a17e2149c203008f03240688047052515de3c580010ebd14ce3d18329064e1e9c063879880b3043c268822700b2024a249c627107911760a28532880709ec365833e846f17fc27a849712f612c426582d50796002411b85f0873f124c247845f080504d609a845c80d70e7c03545358f02000444744a98eda000442941cb8952072c29a457583aa13122b9c7cd0fb200043b1428b8516221a0b7c2e102dd15be170899a8adb0ef41c0431181a20744120428b8516206202fc27100be1e2a164c36d07b10136188804c83b30b24026413383b204ca0e9c1d300990336066804c8ad715e402645698bf601322b1c92d00990cee19d804c83a30744026451b83b2146a113c2270099002e005804c8407080c026415783b2055a1c0c381009911de23b804c820f041c02640fb83b203ea2b0cbff00990186030804c80cf019c02643f587ea013201cc03900991576602804c869b0d34026442988520132296cc8700991446648804c89b721a402644d7929201321f4c3e9009912ee5f0804c896b305402644ab8d420132252c1d9109108160ec8204890f278c026406580ca01320f4c1e9009907160e2804c839b073402641cb8396013223cc1d90afd11b62b1804c882f158402641c983920132209c57500990e562bb804c83db07b402641f183e201321b2c55d009908be2b7804c845b15b402641d58ae601320d0c22d00990516117804c805f068440e877d005e11b43d0800102be222c3f181d50712051215cc51f05fa0f7a0eac6370efa1f8c000888b005e12440ea8395082d07563be846d0f420eec59f8898805f1df401781a1917e11b43d08277103902464a9804c805f00bc460881d0002222c31b80910c9a105c0d084ad10da0ef420941a1917a00bc1b2881d0002222c23687a111820244140841702fa132404a86370ca219343f1883f0e9e22bc139804d0156075429b8952812318e40178365103a23042d387e30002222c23687a102be02443098145936e2262048c261032a05144b983bb159612942fc402f8c760d94315846d0f4222f440e800111161f8c31b84910c7209cc0268091154600bc15c8497034222641fc831086cb2074236836488ef12a433b446d903a1df400080cf1115071e0e3804c83d707ac026444f8bfa1634321444b8c422bf220ec75f01c21e6212ac2550099104e2e1863887cb1f5c23e43dd98821e621eac39905be1bba1cec30707a9088e2fc84a504cd05161318261032a25cc0a2865e817f125c2c6860916d2235c06b8301017e1b6c36c86c10b9616ec2de839704450c360bd8766814b18dc2c08783014a1d9a118c23100990bbe18682ee86270b744f58c3482f725bc1e4817b06250d0e2ad856b01b50c9631d832500990c4e02683130f02029431d83258c6e18e42b68490862725bc13a8074814b0c4c052878112de01d6136827700e90c4e4a080a592de02943bc86390ae60c4c02643218b062b52052c0a512de0c4e1e4817b84e605ea052c0a50eca25bc0678c3c814b0134052896f04060a4a052c0e712de0f2424b84f5071e1df42c68ab1009a0c441ff80a5136a1db217dc2fb00990c4631c8c870a6e158c06d84b1059e2602169c56900990b260e481ad141907e62e081f90b750ade2ff89b2837316540dc852680332a3c02640118036004400c82c8851700043bc424591da013210ac32b0599078e3ba8001110507862a585bc83bf2d4c30984650b0223fc1928488839f0bfc0e7860b16fe03840cc819b0ba1067630c85bb0bae190a0c0c1810325060e26d85bc81cb039460188d880ef0e94185807682df125c16b82dd0a55056e1dd846c8143014c19080a101ed02de1fc88fe814b1dcc1fc8774807f09cc2ff850303c60b5c01f8215092e07f415d816d02f500fe0f182d305ae0afc24b85030bfe0a4405b84d706220c4c01f86b3048a11fc0ef827508821bdc1a3854112f6063c0ee81e10576029414582bc807f17fc28181e3092e02dc26b8311007e0b4c16b82bf05220adc0c186b50d72067419f81df02b605bc13f41df83be11fa0cec4970685060e2ff8503092e0a440f182bf05ae0b4c01f80b709ae0c4415b84d905b6060c2f8819d06820d0e2a0852703b625ea15bc6d3056e0d0430d8621088211fc23c815b07ba1fd20cec411081a11e20c1c18313f6067215bc413081e11e206bc449169102de5ab85ff0a06125c14880b706860adc0ad816f01ae11243118486856f078c5ab82b703ba) (ReplayFast.packedGroup 6 0x1cc2c0816d144a1f641c88397071a047c28582b100fe1b4438784bd0305000e3b980330662000c4438033066200fc447801f00c31984039401f911e007c01983310b0201ca00fc88f005e018427f808b050209840e6801f004214b464d401f89de1f6414084ab02da00cc39e850b051a0b7c10d870501f22cfc39f83e5003e0e440a6408b806613fc277816d0e7a0aec10c87d9019a0a1407c80f300420ac416f80e111a21b4438283e5072216e40a684bd004612e2030c88f13aa13fc019833100e616040b687f70e7a25e43ec860301360a0c11a850b052e0aec12582b105be01fc36886db0e0a1adc1f285b7071a0e4425e830109620adc24d819e807f09dc31a4033807e09d4019403f806618ac31d80730cd216d423883710c2900ce4478061110e022c53486390ae2036c0bd8207071e00cc28d82bb011a00fa030c88f02f6081c045838f0066146c073802f0bfa20ac39e84ff0a8e0aec2de81530b221f642c7857b0d6a018406f819e80c3092c2ef8ab913f500ce073888f01160e3c017803300c21fdc2fe873d024600840a3820702f61f6400c834d02be221c41682bb09fe102405185b70b72191422585e90bca092c12684b3096203640bf802909a6069a0a3c52d111d048e030862c811b018400787f6811701843fb888f011a00cc1c380e70bfa18ec39e8073040e12440bd85b5142a05b43ec8123110e02b415d821301461a2c00785310686036c0ee808b06360d12091c88f0c7601cc5c28490811b0084447863b00e612441398058806701843fb888f011a25bc019851b071e05b423e8445089a18e44418343028e0852019c073111e18ec019849100b308b431c4033811a048c4b780610fee0334010815f14aa223c3ec82130a22221c073838f005e14b427f882d0c7214dc2dd858d136e220c193845f078217e45d3841f01a6030401983f70ac207bc0aa80588247223c091821d0031048e5c2802e811b223c073808d038a221c4b784ff005e048c1c741c5811a13c444780610fee039c31d81c503aa15942b8855f005e20b427c85050112214c284831f11061f6400284a512e2034c39f8bfd022210e415985f50379071631c888e811b02344b7812382da081c15d408d911e0e3c01789d50b8101860bd80e704d209ac01080730512189444785fd0c761cf43ec80c50032221c030802f0922292414b809b035629e414d8cc705be01fc38286b708ae067c208823a80c318ec129808d0c4a039c0a2822d03da07c42ae8bb5024211140e28923096a048c4fa806086e300bc0668021071e2cca1b1c587066103de1d280f70baa2c7c198433d88ca0cc2190c4370aaa18c218fc32707390c4614c84e685db14d441042e388be0dc20dec463120106ee0dd81bd0b5509563968809092e13d449d84b10322192a114c2d705ba0b841be422189321504259421584e60082105c4a9101907f60f1881483bf1f343ec80070fc50766073881e819f033c01040ff846a115c37d869f068203fc292870682e70e4c18f410d85d60d2412a40f7874a0e6a05ac229066102ae0fe813707d902765c8814c812b053407a408782d62e4407c403f82be0082016c781113a2c2c402402b859e292c0b940218f1600ac3ce80210f4e00b43d182750f4a00fc10a84f502a60e3c3d0403f8f4600b4015879d042a07743c580210f4e1d7c0b6810d05750086016802b0f3a1e2c13a87a5012a1e8c015879d042a125c27a878b010e12c416785770f2e00b401f879109da1e1c3d180870f1600b4015879d042a00fc24b84f50966064425880210aee1d7c20e816d01ee11fc1ae809d00ad021e016878b04ea169c3d240218042021c05a802d0f4600ac3ce8215092e13d42ff878b0aee1e5c3c6871d096612c416a818f059e0d8c05583db06f610f418787990dea310431486b511ce0efc29183b9163102d601687a300561e7410a849709ea1e2c2bb803f096612c40c880ab86c60b8c36a86f504ea1102043c02d00561e742a380870f41008605587a50aee1e5c015879d0f1608543d1802d081200841dd86130bf202d401f879107f6088427240b585da0fe40ef804881571e2c13a802c810f00b4015879d0a6e15444a787a480431034207821500561e7424b87a30bfe17c4205833d005a13d42bb871d0f3221d401084230f4a0f8c05a8087012b14dc2a3894f0f41021e25984b10322063c5ca4021867a102401687a300561e7410a849709ea1e2c2bb80210f42151c4bd82750322110c37a8c9309610086016878b0b0e14cc319855b004101361de8310805b01343d2802b0f3a00b42a187a10a6e15dc3cb878b04da1e240a28091008d00b62bb87970f461e2c02687a500561e7410a878d0e3a09b43c4875f008e05f401687a709561e1c14084c9012a02aa016c5770f2e1e8c015879d042a125c27a84b1059e00b41ed85790f3101360168639045a0132016c02d0f4a18e43c387a30aee1e5c3af878b008e05f401687a500561e7410a849709ea1e3429b822d05aa021c3d041a98ad206a423b402d8ebe1e2c01685770f2e011c0e4817d0f4605b407c802b0f3a08543c6871d0f0e12ac13382810286255c11380ab0a6e07b2026c6370b4e0132063c2df0e0901363d085770f2e1e8c015879d042a125c27a87a7092201345b483f907fe0f72015c321005607543d285770f2e)))) (q (q (ReplayFast.packedGroup 6 0x5042ec400981160b5c40f850310121cb4605854f0c5e269440a8207067a2c0c51d8a27079a0adc03480090bde1784140817f049615ca0a0c365045e091c51c803306460ca4247413f8116207c40480a702e2150c27f81830232070409f405f86a2017c16487ea827f022c2b9881f0c0620343b381190fd6050409f89908283207c404872d102a08dc19e83fd057e09a4198413f876208d414b8493037104661648350822f12ec0198488815304641d2813f022e00cc05481d30482036c121822f06e502be19e837107760fe424f81e701b6050424680af022d079e12082be83a7074c11880da83c3150c5d14195814a1e02090c0cb0241062600f863681db030c076809283072dcc31881bf05ba187430f840282f7083c1468092824f0ac42474123860e0c9c18b82e505b2069429482d4814f029c40c40e58c32108c22480e482370acc13082b7032a0852089c099055e03ca009c2710025040e27c858d03c1025e533829c8027186421d8a050a7615240a88013079e2a0419f815d0d4a03e408180970235043e30180e1049d029e0538273021d029e0878277014d041614083b481db0a3408240c38552030a053c28b021e03b43bc88b300e214b4023810f0ada06a450e86370fbe057c14981c90956099c14682a904a60994060806f01e6089c049818901c207ac44a80a708ea06d2087c0cf05150416082826281cb12dc07240f182c211ea075ca85100900b6016880505062082073c2d9057e0c22061c1c704c102c61fc80b081070d74091407180e2033c0464071821e030c041807104e603ac2da80e7071d03b613587fc81cf059c07385fd04d60aec39481e70f9603c405681830a6103ae1cb80eb01da14b406d40ed88da18e2075c08d005e039c42b85fd069610241de863701922cc424083f9083e05ec089815f024e112c1358b55198e2ab415e87f10fda1fe41a080eb0f9603b44fd89be80e3043c041808d04e60344026852d045a18e4064846d02f6048406d815f0392052c15d821303d601c4042892e845b098c13084ab039a134406d410f8502096c04640c381060d0c087808d01ce08b424b84f502f60e04061832487030a0412dcc59019e09cc1da422d821e023406787df051e02340bd816d04b60aec3fe821304e6011c048822d0c6d04560b682bb04e604521a1c10f011a0c341c0828118b2098c14986370c720c2c1a1827302150e060b683170576084c02380f903463252087c08d019e0ee4023817b02be1f7c139856d0702043c4db8894821f023422f841f018209ac10087fd0be612ac088810f125d0ee6067827301ce17f41c7802f09fe0ffc31c80470ada14dc0bd83d904d60b3c25884950bda179424b83ef05261fe43e58c59137d08b6116830a876b12ac02341c3808e03e4079817d0385020e459808d0fce0a3c1da82bb0426020c017821d008e033c135880501220e140e840838426020c1dc43b5876a033a041c0e703ba034402380cf04d620140488487045e01c40428083125e12aa1dcc0cf04d609cc1498804876b057c3c040038002000a15fc33d040e0afa05bc33d040e02da1cec39d111902d6186800101690ece13887ea873b1dfc000881e816b2814410401186c602d410a8010829309e4410401180220b620a0c14902810e6e1fd85c680630cbc0188336818705b406182ba872f0c2c31b438d89fe2ac212dc001000609ac06740b38c4a096c059864682e305c440c4249902a038440683090a3e092417f819706fb08ec283437b84f2033a1b8c3bb07f2081c19e820109990d6629b84c085ef015c07c42c983920744085826681630eec16482f680bb01741d38065016106f620f81bd125e00ca1a8c0cb018a1e3a1a6c2fd060e19c440a4345888a0cf41da881486631234057832982ea024a191c177091d0c7e1198b8883a70d940e943138b0a08ec24b815282f3091c0494125995a165a08bc11702f1034e08b80d280e3045c0384113822e044a010c125004105d60ba802082ef05dc010406580ca0082065c0cb0041031606280208217042c0104105820a0082185c63b09210c0631d8470808718ec02142ef8c7619a2031c63b00c50b5631d85b085a3197c19842bf8cae0cc215bc65b06610ace32e83308563119c19842ab86a20cc2154c2a906610a361558330851311a4198426986b20cc2132c64d0661094e3298330848f16a419842418b460cc211dc2650661086e327833084331984198421586520cc2103c613066108061fd890283df13dc23741c58bd614aa07bc30b01ed06e654a83228133299404c415b8c12056a084c2470211062e24b82d483070a7c345415798c631b20aac4370625054e3058628803b08d400e41478a0a2712091c2bf0c1d041e24e81b881bf0ecc1004057804a015a066c6190c89028e0c58156808b02241774015808a005204dc145020d023e12084e0811b16bc001408b8006204a03fc061104101ce28b8a2c80c30e3c017403f85a20082019c4610661007e2c08330803b0a0c125400f89fe05f4101849717760b54004400d89920cc2001c00d0006003c3fb84ad04d2023a007c00f111e1dcc13b801d019a0082007c0030032000c1398021193e29a4007882c801b18f44474003911a0034017800300660cc413a8061111d0036001800d0ee6000c4438547043a13fc01983310e7a) (q (ReplayFast.packedGroup 6 0x6a400d802d021201f407c88d10c720c3c29b808700ae12c200ec00f019e15ca007c04d001200740b38023014e02f427f850b04d603041e4852d021e036c1de86370c7214dc6568979001e1d9401688d103860bdc258400f814e13fc0048979195a0ef43018293020a0ed406880c9092e0a4403e818b0296099412984df16be003c100823906ea09340718774821f06a402340c18c06022c000842f12161cec38c89af122a0f3c2f7812f03fd02f6026801d004600342968637008e06a406d80bd04ca0ed409840bd82621dfc023856d021214b403e863700120ed411182530182080405e407d8012012403e82070512111c50b4109842a106200ec04d003a02be000809f819e022a00ec023009a0024053809f030e1dfc27981390e321da4306808b015e1d941418235003a09340cc8453084210ac31c853712f6302c0c58193038a1aa42498376813f033c011804d0012029c045877f0ed21c6404f80af0eca03743b686390c0608d4141824d01aa022c27f8537072a036c08481e30762124c08e8ba0821308541e08289060e0fda06ec9d5181502be16480ec813f11b415581cb01d90136011804d152201a62b1802e809b029c40f80090ece013424b802309fe202439686390a6e075c20480870f9a235c142852105690136004876700d2013403ac7cd167e2052026c0a700121d9c034881500460134045852d0c72075c1de807d062e1f3431b881f0c0213fc08c87eb046a0a5c585810f05020a5403a84450436042203ec405166101a60048767009a022c05380230f9a207c27f807d02c20eec10a809f0fd601a440683fb0a1901a640f83bb0e5a2d6c22286390a6e075c0348a16813f080c271407d8776085440f872d0c7214dc0eb8289142e1694085880d0fd61f34034c3910c0603041fb82fd052e17040fc838a809b207c05384ff0012202401187670f9a180c0268161085e265c59f8a5902a232340788915101a03cc40a83af00fa11141a680d5040e0fda026c81f09fe1f34301872d02321fac11a8297009a209c07089bf021e11144f48281052a01d426a806880eb1cb410a82d10b0a01a64ea83ec809b1f3440f84ff0c0604643f5829710121cb4026849711ae01a4535865900fa18e429b809e80d30b5c4d180df028e14e42a280530755013640a881f101201344068065876e0d42026c4ff05ae0e4406f8147063a014c18286990db2172c0fc40238012029c01180650002022c03480cf00ea1f9c461875702da180c06e826b100a0aec149804d005a13d45c98285022901d62da8065004601a400080af011501a601180650002017404540658f023184011c009014e207c410876700d2046c017802309e213d410a823b0872138a011c91f0792207c40480cf086a05841388b6d06ae06fc3f580d101921e3c3e68203012203e430185370242019401180748243144c1c9831503dd046e41080a70ece01a40c180ce80d300240458069022e058421680f90d1200944aa411780be022a034c42d00d103b6062812081072a4431b4075855a11fc0df808316e501961568251097212cc2188499074612f2016c495092e08542fc401782f6029a004c189001201d43f34009801200b413980cf002d00b6004806500ea005c01683ff015e0d8c1d2811708b9037608280ea815f033c1358805008e0ed40e481d1051a0e1411381ec805b033c42e80dd06c602bc44e801f005903760af8847005e027628581c280eb002402e801680cb1e04004827500121e0403a801680bb09dc067401f8526041417f851e802f00240458017000209d40ca400d801a022a00bc0a70012022c0008195001a09dc0008195002e00bc13681450eca03b40bb8065027a07c425485371815005e00081950a8609b46058765095203b40bb81a100b90036000877e80130024006817f0c6e00340a48008801b033c004800d04f202a2006c0a700121d9c40f87cd01160704404872d002e007c1b18821005e154427f815501f603bc2138655059e0b84006881501c2264409680990606162c5f7400d903e180c27f880d067a0ff4006848b0366053c1a680f301f2125c46b80dd0139003619e8207070e0e9c2dd8585001a0b42077c1550aa228ec5948251037e18c4170818f0c3a16aa00bc637014e00243b387cd011607044068821002e2054077881d074a0d9c0b2817502ee05e418f40ef903e16d413789910fd6111408d82a9051a024c0bb83a7091d005e19e83fd002e04fc077401782ee005a0e0c81f015206e62a88c0a82ff007c0a4417b89fe00ba09fc33d040e0afc0bd82b680130024054c189104100260bf8009014e1d9c0c1881d06c602bc3e6813f101a0ffc1d280a9091104fe1878309103e2054189860101c206e411a89bf027e043a0dcc30f0fd60344064878f09560a041244183903e150c404872d04e21fac06880c90f1e1f3400784ab0c0608e406c82c482ff033c004413f8502065c15981f30a0d002604580090876029c09f836303c200ba09fc08b001210ec053813f103a050440683a508ba0d941178a39006626bc24483fd1029050621d8994827f022c004843b00d307840534009814e00241b1802f103e13fc2a1808b10121cb43b38183084e15cc08c86030fd6187c11a86550796124c11480b901b2095c1264009814e04fc40e891f0012203428c83a508ba) (ReplayFast.packedGroup 6 0x3243c740258bfa203440a87cd05fe054c070802480af09dc01bc7cd00f21faa013c0470f1d00961f386410a3d0076011842d003a002430c802f014e023400b8809004a0c3c16b8407028226943e683cd01be20541d7827d06221b2c13d402580120234186862b06021cb4404880d0f9a10b400485fd014e005c502802502aa14dc29f816b01ca0d0411283c70b0a0332012c42d0012005c502847f0a6e0e1c2b540238012023400b802f00b2208200ec009011a207a00bc017003a0dec00b80230012022c0468170803b005c1bd8009003a005c30c8023009e029c045808d04f220340138655059e0094018c30d0bfa15cc08980d501c220541fe80690bee0dba012c009002e013c053802303ba040a00ec017014e008c2a380090c3224c401240178012013c2fe80a7004616d400b801d00e200c42a38195004e015c01b808b0e5a20243e680d10192033c03281510f1e20540be89db00a6014403e40278046002402785b5002e009c053407d857a09fc33a86b5033e30b203cc4e902b6205202bc0230012013c2da8017014e151c1f04037809e029c0118037003900c600480711042008c2da8396803b002403887cd001201c4410880d003a008c02785b5002e029c2a3819500ae022c1ff8065102a13a401887eb062e116c31c813301a2023c0d18111165a0d7c16a85f505cd01961ed8a1f0711015e053804f004600242fe85b5002e00740ca8071101a20242a38065062e0d3402b8815132203841ef84550c8227a414f85bd043e291a02bc317009e029c01185b5002e151c1fe83b7064e2d845d083c305960b3c02d8334803b007400480710f99009e2c88bee803b0024027800500e2008c2da8017014e2024396880d102a0c3405f839b01160074013818f0322015a018c009009e029c01185b5002e151c2c6849712f616f401885ba80d30c5c1fe8307076e0fbc19a83c300b60b2a032c04f0046002405385b5002e17f42a3858d092e25ec0c588d70b7a16ec258818f043e0d741cc846b010e1bac1508156803b013c05380230a8e16d400b8009195a29ac143801d0a1e29b41bc8a8100f212ba018c4b10322087c0d34023805e01f4011802584f2027a011c00903b2008c034807d014e00040dc880c804701f413c809f00fa002430c80a70aa207ec0348001004a00c41fe881500120f24011851903b217f42b9806501c211541a683df01270a7c04c4031804a01f4004861900d2008c018406580020f2400481d90ae62644032881480631464000800903b20f241d285fd0ae60d34018832f066e0db40d785d501ee0dac222803f0915008e0348009014e0004396880903b201f42fe86190aa2125c4bd8a0503b6063c0c88427086e008c2d584cb0f9901f60128075801201c403f4025805e01d413c800900e21f34004807100fa022c03a8093009e001440a83bb01fa00240b080a7173a001440a872d1012022c06480d101e603e43c780d9009605f412a80250cea025440684d300a615043108107095d0256167830f0a320fec19c8b95070e233a049c00900e21d9a03ec07500d205844a54075813e002403a8619014e15444984075801201c402780690f9a027c0538075063601f40c781910012001440a8327014e02b4396880906a229ac32c83b7065620341f88c0b0a82024a03ec0750012029c002881506a20edc4af880c80eb029c00484f5003a125c056872d101217f41a88a6b02fa01d40c8807d0fd6024c31085930c8a0a041308541036e008a049c3470b561a8c08080b880fb189411a8299047a248c0dd80b280eb00242fe80a7044215bc1a385ab0d4602e42658625020101a61868008809f076400440238b26149a00ec42b0aa6332a007c0c501960d52004c009014e003c00e8023009e20340348075103e1d9c4cb808b02c208541c885470a0620243e6835b084a10cc23e82870b7607e4222858505a20a0409282db0192034407985990f1d01d64068391103e029c2a3850303ba1702027c023003a003c00480a700d201f43b3804f01160e6c03a404f8ece01f4013c42f02c2299c07880f3102a111406a8027009d01f640f830f10121cb43b3849709fe151c0b0897b031e12c4468828705ee05bc52c406980460074007804d829200b40174023803a09cc007401d813e007402680830ece008c0078009014e01a410a87cd09fe151c143807d031e064401b80578a8e13fc1438603101220341a6809302c6015a049c31717de161425f8350810f05342e7407d8c0613fc2a38809173e2684259856f101a125424d8317069a0b9416c81970b0a093c5f7816280d313fc2a387671012125c25989a3031e064414387cd11ae11ac02bc285012901360538023003a003c004802d002e033c016802f043a151c04580010ed21c643b1811f144a0e44254838d0b0a013410a8317087203b2026ca6b122100b610c86368047207c057877e803b003c0168023005e00740078009014e033c04588210ece03ec3e6842d0aa220243968603126206e42f3880d01de14641e684f5059e08541a6837d08b2129c0d28205012609840a182668047003c011802d84ea033c29a4023803a00240078821019e202439680a709fe022c21680ee803b207c518800f8046003c017821900d1003e02680230012029c007801d02ce1f9427f87630ae614b400080470ada))) (q (ReplayFast.packedGroup 6 0x741ce4005800a085400e808901c601e4167808b0bf20ebc1e8405180f201941678537085a27ac4984035806a0172015c21504d20142002c08f003a022c04480e3013e037403c81df005e00140038815064e01f440685050055023e00e808b05da10b4502853701b901f6044812280e32cec0f8406f8c720274038884480a701c403e80da80a3069406f4023831a01bc0f48020803b00740288023042a0224071808f01ba035403e80ad077a2c8408d405183b2008c0898051006e1f32028c02301ca044c082811d014a041418485fd0112038c0478121006e205439680e107be033c013829f01ea05f4028805282430c2442a880d051e0f7a082c10501fe0ffc077807d042104761ed84eb013a02b2072c02301ca0e5a00ec7cf0ed20b0c16088db003a20ba01ec03d005d00ae1c8802a8237042416340c981a2009e064802680130d6400440978836002200bc017012d00ae015800880d701ac004410d821a002208cc575001104560ea8008822710a4004407380e60022087c2fb0011006600c8008808b0114004410990da0022083c3a90011041612f800880ab01540044101970a002207fc349001103f61a78008802b005400440fb93e6002207cc509001103de19d800881df0e8400440e5878a0022071c3190011037e200800881bb0e0c004408981120022005c00b001103661f4800881ab0fcc00440a38146002204dc09b0011030612c800880cf019c00440bf87ea002201cc039001102f60c28008817324dc00440b394460022058c4d7001102b6440800881572fb400440a7935a002204fc97f00110276534800881332b54004409595e20022047c9850011021e2ac80088103105c004407d8abe002203cc4c3001101de2b3800880eb104c00440718ae20022036c2f1001101a6179800880cb1304004405d898e002202dc4a30011015e2508008809f0914004404185a6002201ec515001100d6174800880530bac00440258a2e0022011c023061a009418680288047008c01a402580120224012837f007a0c2201ac035104200de13980ce806b002441087e707d2033c45f837f02be027442e40238046033c13c8029801208540448319130a0fcc26d806701b60ef4590886d058d0096004821501120c641c184c305b20bc411d82ab08f1008e1bd800906fe0fa401780cf0046015c06880c90526080c3c7402384ee058421a89a91019007600480890079005e2568009809e0024404801680130024011827700e1005e00e8009004a005c192401d9042009400480a70046007430c843501161cb418687cd02c2001423f8a05102a0d8429f802916da0e6c0b9880c8053029c27a80090bfa125c0128291004610d401b861902c211fc4798b9d02e600940118161149e1722011c09f003b0f2400e8023001200942da801d079202341cb8820803b002430c83c9004a029c357801c804b0024012808d103e00940458009006a005c012808d061a029c014807f02aa186448f88090ae6016c318853703da06dc02e80410fd501761538031082a2c2202dc025006a005c004808d0ae60c34053802900fe055430c8809084e012e01881190fd501060488350806317f40204029801200d400b8025011a1cb42fe80a709fe016c30c81710a8605544068a05084e195401482cf04f60a6c025803080b7002401a8017061a029c27f85b5004a023441081df02321fac14c81ab04122c2c529805b032e161440a83eb101a0b5c4ea8b2880b7002405384ff004a023440480350bfa0a640d582a716160a5c529829b0896102c22b843f0dfa314c35a8a9a808313a414b8923054e082406c80fe8053029c656801700121b1c36486ad068e12645368b130b12149c0148180806f00240538543140900d6012808b00120c34046872d0bfa005c053803500fe20842da84ff0c6e077c0a88037090a120431c853703ae2e9c6058ba10082034c40682cf062e0d3402d8332806f00940458009014e16d404681df02a200dc06e880c806f00242da8025002e02340ef808b014e18dc27f872d0bfa00dc3f586390a6e075c5d082cf00820c5c101834d066a0cbc02d8483174e1e3a020c0170012029c24b858d11ae0fb201bc62509d20a6449182a7102a29240ac4035802e0024012808d011610ec31580a7016a09c429b85430fd600bc48f814103e207b447d880d006a071c0e68815074a146403b80630ba9009600481d9004a010401b805d019e09dc1d9405d801216d431582ef014e150c27f85fd07fe005c0ce858d0406034404740378082029c27f8009061a00941ff801700e2208406886390f9a023c29b81d713020b3c2588065092e205410184e90fd50096004802500ba01c2012c81f00d2065400480a7104200dc31c849701620092029c15100da014c03e4069903e0024020830d0e5a00dc025c0a7001217f427f85430c32005c24b858d0c2202ac538404180ea00240ec802f061a01e41d285190082017400b8009102a1f3427487eb00d220543e680e107fe020419b804b01e9010602e80a7027613d424b83ff002e051406880cf04e21fac064878f012214dc02084b080f30024186807503b2005c03c8087006e0a4c02b80ce810f002418680a7092e0174012407987760fe4004830d002e033c02b80d1019209dc3c7851d03a100de00b8009006e01a610180d100b3) (q (ReplayFast.packedGroup 6 0x1f9c0758b0a8017001c0678273001600643c080098012033a005c007019e09cc067800704ee059c0028019108e00ac42e804701a2002c3f3810903862cfc07b82070a162262004c277000f001c0078013002a0522003c013000a02a400080090022022c00780130b6a001421d827111f6001c1e98ba30fd607f42f985f700ae0b3c29b80c3067a017417c847505a202ec59b4017821a0322008c001103e0064410800909f2003c0098767000a0044024880d016e20543e6800105fe207c2ff872d01c22dfc28f80a107ce066c09b827105490046008802901fe043c51c4015800a0622007c0010026207c00485b50ece001400a8821002e09bc3f580cf01161f3400780cb00b6044401f801d041602cc1a28b77035a07f4596818d040e0be408482d10782097400d80a700410076000805b0bfe009403980b900f211e41678bfb165a0f44140819701d1005e00280151042033c08b4015922e18da009c001103e002427c85ff0ece20240028013011600540b08a6711a210bc4d48a6b01e601ec09a80f0802b000440f801301161d9c00484f90e5a20240028015002e20843e6801d0416012420381cf03fa081c5b083c100dd0076002801301160094007801d00b6081c03c897d03f90076009808b001e016c0848079075e23ba00bc54b085a2e8a00ac013002a005c08a80b1023200940d88070802f004c045805f1041004e3b38009000a000440f802b101a13e439688090f9a073c40a82070776034408480268013002400e807f04f2000440e8005003a0d8c009808b0ece00f407d8017041600e403b80db00460afc3e68b7703f9008e0028363048e171401f839e802f00141b183a5002e176c03585d9010e036c123803305c600fc0b2401786c6005a00ec81d000a0024009808b003a008c13c80991041008e5488148803b00f4041801d1041005e1158233007e049a009c0050012013406740098012207405f82cf0026022c48e83d3087601fa009c81d017e00f4020806901720162004c81d007a00d2002c009002609cc3e68001002e001440e858d0026076427c802f01160c34004804b00460bb4396880902a200dc1058b7700ca019c2f288d70a5d00de000858d03b213e4025830f004a02ac46b80370a5e087c5f94037800216340ec84f90c0a13645248045047e321200bc30d03b200bc04580090e5a202400b87cc805f00040048013000a207413c882103b2202427c802b101a00ec31c805301920ef408484eb008500ae08385cd01f9004e004830d0026057c002802f04ee000c00c88470192041c42e8b5503861f9a009c005103a0024186802b0116004c018c01905d9004e396880900261f32015c81d00020064410861105021f3401587eb09560322004c30d015e0004002802f00120c3440480cf0116008c17686370616077c31c802b00a61fac08582630502155c524402380020764302872d0b1a1864028810300c2033413785b300aa087c22a82a316ee008a004c001019e023400a81d9000a00bc302858d00320bb406684f90c3216cc09b872d03be00ac14f87eb07da14dc004800f03620242002c037011a16d4002807f011600c413c843b132602fa018c5b5007a00d407d8037011a001403f861901160c34190803101b601dc01cc0b9001d00c620481d910121f3401887eb0216099c13180a3050201e456b88ee806b00540274005806e001408082ec800b18ac1808037011603ec01a8279085a001201ac0010b6a00f402080bf028a026c2e9836900c600d404281b5065a0eb201bc039006e01b201cc039071e20841bd806d81ee032201cc06d006e0064180803880db01b4080882080db18ac180837b007300042da803d0082026c05f8145007201b407d85d3075a02140314035806a0002002c0c50196025c0024067800216342d98a49152e0a7c063406582ba2b9a030c0010a9618640818a49089e281410b821f026e102c16f8c8a80770004302858d01ae0e4427d803b0b7e05a42a6853d043e11cc1d58a4102562d6a02ac00103ea07dc17a40518c32152c498404b954a1142022c00109f217fc5248a7109ba2a2403d8a96806b083403140238002152c27c802280572f1400040238c3218442c6810315f216ec14f82a1043e0f5200ec051002b031402d80cb0599004601280750069001e21d8005812a2e8a000c01d073a00140008189000a000400e838f03be0184045800701c6022405280110fd60fc4274832703f9004606e805301c6044c00e8089094a02f402280d3011203e407780e3013a18dc31c80db094a042c1a98263022220c40de85f508710006000801d05d9003e076835080030074002800101160374071808900f20db4167800f087626940fe801101b609e4040401181120854574400f81ba038c044807906da004410a801508f20aac21c800e802b00ac01f80dd01c6022403c836d042a019c06d8b21002a032c1a9401581ba02240d180228003005400e888f1042000402a8128802b005400e80dd0a6e133c0454015800a00742b9801d0116186406e808901c601e41b68537002a03640338129061a036c05a8809081210dc025401581c6007404480bd003a022c0718275061a0d4403283b710290046044823b06360d8c03e83a501820054008407d842a022411d836301cd01960708991057211540494005800a) (ReplayFast.packedGroup 2 0x3800100120032000c001001e002404580070006002c0ca800505da15cc38c8769005a1df427c821d023e0004003821d03c9003e004803100170024003800317c500260038009001602945464009819e001c13980010032002c00b800910ba001402480b7113a001c3f3801f100a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461438 : (runProg 6 (evenMask 217) (s2461438,get4 s2461438 0) p2461438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h44 h58 h64 h74 h84 h90 h92 h110 h122 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u89 := (R u92 (R u90 (R u74 Z1317 74) 90) 92)
  have u94 := (R u92 (R u90 (R u74 Z1326 74) 90) 92)
  have u82 := (R u92 (R u90 (R u74 Z1328 74) 90) 92)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2461438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4061,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u7 Z1149 7),(R (R Z2272 u76 76) u124 124),(R u57 Z3002 57)⟩,⟨⟨(R u71 Z319 71),Z4131,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1553,Z2467,Z3328⟩,⟨(R Z623 u5 5),Z1787,Z2659,Z3755⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z1997 71) 101),Z2804,(R Z3958 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4077 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1202,Z2330,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z343 7),Z4147,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1572,(R u121 Z2519 121),Z3445⟩,⟨(R u74 Z683 74),(R (R Z1843 u44 44) u164 164),(R u37 Z2712 37),Z3901⟩,⟨(R u84 Z944 84),Z2052,Z2833,Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4096,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1353,Z2354,Z3231⟩,⟨⟨(R u65 Z424 65),Z4164,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2589 u82 82) u122 122),Z3551⟩,⟨(R u71 Z742 71),(R u37 Z1880 37),Z2760,Z3923⟩,⟨(R Z1044 u5 5),(R u121 Z2102 121),(R (R Z2885 u64 64) u184 184),Z4012⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4115,(R Z271 u5 5),(R Z271 u5 5)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2411,Z3292⟩,⟨Z503,Z1732,Z2632,Z3665⟩,⟨Z771,(R u37 Z1908 37),Z2786,(R Z3941 u76 76)⟩,⟨(R u30 Z1093 30),(R (R Z2191 u44 44) u171 171),(R u57 Z2921 57),(R Z4045 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4065 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1171 71),Z2276,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z327 71),Z4135,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1557,(R Z2482 u110 110),Z3359⟩,⟨Z631,Z1813,Z2676,Z3820⟩,⟨(R u65 Z853 65),Z2022,Z2808,Z3964⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4084,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1212,Z2336,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z362 71),Z4151,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1594,(R u121 Z2532 121),Z3488⟩,⟨(R u7 Z710 7),Z1852,(R u101 Z2729 101),Z3907⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2056,Z2841,(R Z4000 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4100,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1362 u28 28) u155 155),Z2385,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u90 (R u74 Z476 74) 90),(R u101 (R u65 Z1698 65) 101),Z2594,Z3602⟩,⟨(R u71 Z749 71),(R u101 Z1890 101),Z2767,Z3927⟩,⟨Z1054,Z2117,Z2891,Z4016⟩⟩,⟨⟨⟨Z289,Z4119,Z289,Z289⟩,(R u30 Z1502 30),Z2420,(R (R Z3312 u96 96) u124 124)⟩,⟨Z519,Z1750,Z2643,Z3689⟩,⟨Z775,(R u101 Z1932 101),Z2792,(R Z3946 u76 76)⟩,⟨Z1112,Z2198,(R u57 Z2925 57),(R Z4049 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4069 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1177,(R u37 Z2287 37),(R u121 Z3036 121)⟩,⟨⟨(R u71 Z332 71),Z4139,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1562,Z2486,Z3384⟩,⟨Z644,Z1819,(R u84 Z2683 84),Z3825⟩,⟨Z883,Z2028,Z2815,Z3968⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4088,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1224,Z2343,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z386,(R Z4155 u124 124),Z386,Z386⟩,(R (R Z1602 u91 91) u96 96),(R (R Z2562 u58 58) u178 178),Z3496⟩,⟨(R u7 Z720 7),Z1866,(R u101 Z2742 101),Z3912⟩,⟨(R u92 (R u84 Z1014 84) 92),(R u57 Z2067 57),Z2856,Z4004⟩⟩,⟨⟨⟨Z156,Z4104,Z156,Z156⟩,(R (R Z1366 u28 28) u155 155),Z2392,Z3246⟩,⟨(R u90 (R u74 Z486 74) 90),Z1723,Z2607,Z3632⟩,⟨Z759,(R u101 Z1896 101),Z2771,Z3932⟩,⟨Z1067,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z2906,(R Z4037 u91 91)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4123,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u30 Z1510 30),Z2435,Z3317⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1755,Z2647,Z3742⟩,⟨Z780,(R u101 Z1941 101),Z2796,(R Z3950 u76 76)⟩,⟨(R (R Z1128 u82 82) u94 94),Z2219,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4073 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1191,(R Z2299 u173 173),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z339 7),Z4143,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1566,(R u57 Z2493 57),Z3390⟩,⟨(R u30 Z655 30),Z1831,(R u84 Z2692 84),(R Z3895 u76 76)⟩,⟨Z932,Z2033,Z2824,Z3972⟩⟩,⟨⟨⟨Z88,Z4092,Z88,Z88⟩,(R u57 Z1251 57),Z2347,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125)⟩,⟨⟨(R (R Z410 u10 10) u137 137),(R Z4159 u124 124),(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u30 Z1620 30),(R (R Z2567 u58 58) u178 178),Z3506⟩,⟨(R Z728 u143 143),Z1870,Z2754,Z3919⟩,⟨Z1027,(R u57 Z2080 57),Z2875,Z4008⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4110,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u30 Z1451 30),Z2406,(R Z3259 u125 125)⟩,⟨Z496,Z1727,(R Z2616 u179 179),Z3645⟩,⟨Z765,(R u101 (R Z1904 u69 69) 101),Z2780,Z3936⟩,⟨Z1076,(R (R Z2164 u110 110) u122 122),Z2910,(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4127 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u30 Z1520 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3322⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1762,Z2652,Z3750⟩,⟨(R (R Z805 u76 76) u96 96),(R u37 (R u7 Z1971 7) 37),Z2800,(R Z3954 u76 76)⟩,⟨(R u7 Z1139 7),Z2250,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4062 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1163 71),(R (R Z2273 u76 76) u124 124),(R u57 Z3003 57)⟩,⟨⟨(R u71 Z320 71),Z4132,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1554,Z2469,Z3351⟩,⟨(R Z625 u5 5),Z1788,Z2661,Z3756⟩,⟨(R u1 Z825 1),(R u101 (R u71 Z1999 71) 101),Z2805,(R Z3959 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4078 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1203 u20 20),Z2332,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z344 7),Z4148,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1574,(R u121 Z2523 121),Z3446⟩,⟨(R u74 Z689 74),(R (R Z1844 u44 44) u164 164),(R u37 Z2714 37),Z3902⟩,⟨(R u84 Z947 84),Z2053,Z2834,(R Z3977 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4097 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1355,Z2355,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R u65 Z431 65),(R Z4165 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2591 u82 82) u122 122),Z3598⟩,⟨(R u71 Z745 71),(R u37 Z1885 37),Z2764,Z3924⟩,⟨(R Z1046 u5 5),(R u121 Z2106 121),Z2887,Z4013⟩⟩,⟨⟨⟨Z285,Z4116,Z285,Z285⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2412,Z3293⟩,⟨Z509,Z1734,Z2636,Z3666⟩,⟨Z772,(R u37 Z1910 37),Z2788,(R (R Z3943 u76 76) u91 91)⟩,⟨(R u30 Z1094 30),(R (R Z2193 u44 44) u171 171),(R u57 Z2922 57),(R Z4046 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4066 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1172 71),(R u37 Z2278 37),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z328 71),Z4136,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1558,(R Z2483 u110 110),Z3372⟩,⟨Z635,Z1814,(R u84 Z2677 84),Z3821⟩,⟨(R u65 Z856 65),Z2023,Z2810,(R Z3965 u96 96)⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4085,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u84 Z1215 84),Z2340,Z3158⟩,⟨⟨(R u71 Z364 71),Z4152,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1595,Z2537,Z3489⟩,⟨(R u7 Z713 7),Z1853,(R u101 Z2732 101),Z3908⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2057,Z2843,Z4001⟩⟩,⟨⟨⟨Z141,Z4101,Z141,Z141⟩,(R (R Z1363 u28 28) u155 155),Z2386,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u90 (R u74 Z483 74) 90),(R u101 (R u65 Z1703 65) 101),Z2600,Z3604⟩,⟨(R u71 Z751 71),(R u101 Z1891 101),Z2768,Z3928⟩,⟨Z1056,Z2122,Z2894,(R Z4034 u91 91)⟩⟩,⟨⟨⟨Z290,Z4120,Z290,Z290⟩,(R u30 Z1503 30),Z2421,(R (R Z3313 u96 96) u124 124)⟩,⟨(R (R Z540 u76 76) u91 91),Z1752,Z2644,Z3690⟩,⟨Z776,(R u101 Z1934 101),Z2793,(R Z3947 u76 76)⟩,⟨(R (R Z1123 u82 82) u94 94),Z2207,(R u57 Z2926 57),(R Z4050 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4070 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R u37 Z2290 37),(R u121 Z3037 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4140,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1563,(R Z2487 u110 110),Z3385⟩,⟨(R Z646 u69 69),Z1822,Z2685,Z3854⟩,⟨(R (R Z885 u20 20) u26 26),Z2029,Z2817,Z3969⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4089,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u84 Z1227 84),Z2344,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u1 Z398 1),Z4156,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1604 u91 91) u96 96),(R (R Z2563 u58 58) u178 178),Z3500⟩,⟨(R u7 Z722 7),Z1867,(R u101 Z2745 101),Z3913⟩,⟨(R u92 (R u84 Z1016 84) 92),(R u57 Z2070 57),Z2858,Z4005⟩⟩,⟨⟨⟨Z159,Z4105,Z159,Z159⟩,Z1447,Z2394,Z3247⟩,⟨(R (R u74 Z488 74) u76 76),Z1724,Z2610,Z3633⟩,⟨Z761,(R u101 Z1898 101),Z2772,(R Z3933 u124 124)⟩,⟨(R Z1072 u69 69),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z2907,(R Z4038 u91 91)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4124,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u30 Z1514 30),Z2437,Z3318⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1758,Z2648,Z3743⟩,⟨Z782,(R Z1957 u110 110),Z2797,(R Z3951 u76 76)⟩,⟨Z1129,Z2220,(R u121 Z2936 121),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4074 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1196,(R u101 Z2317 101),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z340 7),(R Z4144 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1568,(R u57 Z2497 57),Z3425⟩,⟨(R (R Z674 u10 10) u142 142),Z1837,Z2700,(R Z3896 u76 76)⟩,⟨Z935,Z2034,Z2829,Z3973⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4093,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1253 57),Z2348,Z3211⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4160,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2573,Z3524⟩,⟨(R u71 Z733 71),(R u37 Z1873 37),Z2755,Z3920⟩,⟨Z1028,(R u121 Z2093 121),(R (R Z2880 u64 64) u184 184),Z4009⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4111 u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1473 u157 157),Z2407,(R Z3260 u125 125)⟩,⟨Z497,Z1728,(R Z2618 u179 179),Z3651⟩,⟨Z768,Z1905,Z2781,Z3937⟩,⟨(R u30 Z1081 30),Z2170,Z2911,(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4128,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u30 (R Z1521 u26 26) 30),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3324⟩,⟨Z599,Z1763,Z2653,Z3752⟩,⟨(R (R Z809 u76 76) u96 96),(R u37 (R u7 Z1973 7) 37),Z2801,(R Z3955 u76 76)⟩,⟨(R u7 Z1141 7),Z2251,Z2999,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4063,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1167 71),(R (R Z2274 u76 76) u124 124),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z321 71),Z4133,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1555,Z2478,Z3352⟩,⟨Z628,Z1791,Z2664,Z3757⟩,⟨(R u1 Z827 1),(R u101 (R u71 Z2000 71) 101),Z2806,Z3961⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4080,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1205 u20 20),Z2333,(R u57 Z3118 57)⟩,⟨⟨(R Z360 u136 136),Z4149,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1577,(R u121 Z2525 121),Z3449⟩,⟨(R (R Z702 u94 94) u110 110),Z1845,(R u37 Z2716 37),(R Z3905 u91 91)⟩,⟨(R u84 Z950 84),Z2054,Z2837,Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4098 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1358,Z2382,(R (R Z3233 u64 64) u191 191)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4166 u124 124),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2592 u82 82) u122 122),Z3599⟩,⟨(R u71 Z746 71),(R u37 (R Z1888 u5 5) 37),Z2765,Z3925⟩,⟨Z1050,(R u121 Z2109 121),Z2888,(R Z4014 u124 124)⟩⟩,⟨⟨⟨Z287,Z4117,Z287,Z287⟩,(R (R Z1497 u94 94) u125 125),Z2414,Z3298⟩,⟨Z512,Z1735,Z2641,Z3668⟩,⟨Z773,(R u37 Z1913 37),Z2790,(R Z3944 u76 76)⟩,⟨(R Z1099 u150 150),(R (R Z2194 u44 44) u171 171),(R u57 Z2923 57),(R (R Z4047 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4067 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1174 71),(R u37 Z2281 37),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z330 71),(R Z4137 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1559,(R Z2484 u110 110),Z3373⟩,⟨Z637,Z1817,Z2679,Z3823⟩,⟨(R (R Z859 u82 82) u89 89),Z2025,Z2811,Z3966⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4086,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z1220 84),Z2341,(R u30 Z3168 30)⟩,⟨⟨(R u71 Z368 71),Z4153,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1600 u91 91) u96 96),Z2541,Z3491⟩,⟨(R u7 Z714 7),Z1857,(R u101 Z2736 101),(R Z3909 u96 96)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2059,Z2850,(R Z4002 u96 96)⟩⟩,⟨⟨⟨Z152,Z4102,Z152,Z152⟩,(R (R Z1364 u28 28) u155 155),Z2388,Z3244⟩,⟨(R u74 Z484 74),(R u101 (R u65 Z1704 65) 101),Z2601,Z3610⟩,⟨Z754,(R u101 Z1892 101),Z2769,Z3930⟩,⟨Z1058,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2896,(R (R Z4035 u91 91) u96 96)⟩⟩,⟨⟨⟨Z292,Z4121,Z292,Z292⟩,(R u30 Z1504 30),Z2430,(R (R Z3315 u96 96) u124 124)⟩,⟨(R (R Z543 u76 76) u91 91),Z1753,Z2645,Z3691⟩,⟨Z777,(R u101 Z1937 101),Z2794,(R Z3948 u76 76)⟩,⟨(R (R Z1124 u82 82) u94 94),Z2217,(R u57 Z2927 57),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4071 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1184,(R u37 Z2291 37),(R u121 Z3039 121)⟩,⟨⟨Z334,Z4141,Z334,Z334⟩,Z1564,Z2488,Z3386⟩,⟨(R Z647 u69 69),Z1825,(R u84 Z2686 84),Z3866⟩,⟨(R (R Z886 u20 20) u26 26),Z2030,Z2819,Z3970⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4090,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1248 57),Z2345,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u1 Z401 1),Z4157,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u30 Z1608 30),(R (R Z2565 u58 58) u178 178),Z3501⟩,⟨(R u7 Z723 7),Z1868,(R Z2748 u125 125),Z3914⟩,⟨(R u84 (R Z1019 u82 82) 84),(R u57 Z2074 57),Z2859,Z4006⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4106,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u30 Z1448 30),Z2401,Z3257⟩,⟨Z493,Z1725,Z2613,Z3635⟩,⟨Z762,(R u101 Z1899 101),Z2773,(R Z3934 u124 124)⟩,⟨(R Z1074 u69 69),(R u74 Z2152 74),Z2908,(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4125,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u30 Z1515 30),Z2439,Z3319⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1760,Z2649,Z3745⟩,⟨Z788,Z1958,Z2798,(R Z3952 u76 76)⟩,⟨(R u7 Z1135 7),Z2221,(R u121 Z2937 121),Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4075 u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1197,(R u101 Z2320 101),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z341 7),Z4145,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1569,(R u57 Z2499 57),Z3427⟩,⟨(R u74 Z679 74),(R (R Z1839 u44 44) u164 164),(R u37 Z2703 37),Z3897⟩,⟨(R Z938 u20 20),Z2049,Z2830,Z3974⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4094,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1254 57),Z2351,Z3225⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4162 u124 124),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1659,Z2579,Z3545⟩,⟨(R u71 Z739 71),(R u37 Z1875 37),Z2757,Z3921⟩,⟨Z1032,(R u121 Z2096 121),(R (R Z2881 u64 64) u184 184),Z4010⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4112,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1487,Z2408,(R Z3261 u125 125)⟩,⟨Z499,Z1729,(R Z2620 u179 179),Z3661⟩,⟨Z769,(R u37 Z1906 37),Z2783,Z3938⟩,⟨(R u30 Z1087 30),Z2185,(R u57 Z2919 57),(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4129,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u30 (R Z1523 u26 26) 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3325⟩,⟨(R Z620 u5 5),Z1765,Z2655,Z3753⟩,⟨Z811,(R u37 (R u7 Z1974 7) 37),Z2802,(R Z3956 u76 76)⟩,⟨(R u7 Z1146 7),Z2254,(R u57 Z3000 57),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4064,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1169 71),(R (R Z2275 u76 76) u124 124),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z322 71),Z4134,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1556,Z2480,Z3353⟩,⟨Z629,Z1799,Z2674,Z3816⟩,⟨(R u65 Z849 65),Z2011,Z2807,(R Z3963 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4083,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z1209 84),Z2335,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z361 71),(R Z4150 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1579,(R u121 Z2529 121),Z3469⟩,⟨Z705,Z1846,(R Z2722 u181 181),(R Z3906 u91 91)⟩,⟨(R Z969 u91 91),Z2055,Z2839,Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4099,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1359,Z2383,(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R u74 Z473 74),Z4167,(R u74 Z473 74),(R u74 Z473 74)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2593 u82 82) u122 122),Z3601⟩,⟨(R u71 Z748 71),(R u101 Z1889 101),Z2766,Z3926⟩,⟨Z1051,Z2112,Z2890,Z4015⟩⟩,⟨⟨⟨Z288,Z4118,Z288,Z288⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2418,Z3304⟩,⟨Z515,Z1749,Z2642,Z3670⟩,⟨Z774,(R u37 Z1915 37),Z2791,(R (R Z3945 u76 76) u96 96)⟩,⟨Z1106,(R (R Z2195 u44 44) u171 171),(R u57 Z2924 57),(R Z4048 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4068 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1175 71),(R u37 Z2284 37),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z331 71),Z4138,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1560,(R Z2485 u110 110),Z3382⟩,⟨Z641,Z1818,(R u84 Z2680 84),Z3824⟩,⟨Z871,Z2026,Z2813,Z3967⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4087,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u84 Z1221 84),Z2342,(R u30 Z3178 30)⟩,⟨⟨(R u71 Z369 71),Z4154,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1601 u91 91) u96 96),Z2547,Z3495⟩,⟨(R u7 Z716 7),Z1865,(R u101 Z2738 101),(R Z3910 u96 96)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z2064,Z2855,Z4003⟩⟩,⟨⟨⟨Z154,Z4103,Z154,Z154⟩,(R (R Z1365 u28 28) u155 155),Z2389,Z3245⟩,⟨(R u90 (R u74 Z485 74) 90),Z1712,Z2606,Z3613⟩,⟨Z758,(R u101 Z1895 101),Z2770,Z3931⟩,⟨Z1060,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z2900,(R Z4036 u91 91)⟩⟩,⟨⟨⟨Z293,Z4122,Z293,Z293⟩,(R u30 Z1509 30),Z2432,(R (R Z3316 u96 96) u124 124)⟩,⟨Z551,Z1754,Z2646,Z3696⟩,⟨Z778,(R u101 Z1938 101),Z2795,(R Z3949 u76 76)⟩,⟨(R (R Z1127 u82 82) u94 94),Z2218,(R u57 Z2928 57),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4072 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1186,(R u37 Z2294 37),(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R u7 Z335 7),Z4142,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1565,(R u57 Z2490 57),Z3388⟩,⟨Z652,Z1828,(R u84 Z2689 84),Z3868⟩,⟨Z917,Z2031,Z2821,Z3971⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4091,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u57 Z1250 57),Z2346,(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125)⟩,⟨⟨(R u1 Z402 1),Z4158,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u30 Z1609 30),(R (R Z2566 u58 58) u178 178),Z3505⟩,⟨(R u7 Z725 7),Z1869,Z2753,Z3916⟩,⟨Z1023,(R u57 Z2076 57),Z2869,Z4007⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4108,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u30 Z1450 30),Z2404,(R Z3258 u125 125)⟩,⟨Z494,Z1726,(R Z2615 u179 179),Z3644⟩,⟨Z764,(R u101 Z1901 101),Z2777,Z3935⟩,⟨(R Z1075 u69 69),(R u74 Z2158 74),Z2909,(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4126 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u30 Z1516 30),Z2444,Z3321⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1761,Z2650,Z3746⟩,⟨Z799,(R u37 (R u7 Z1962 7) 37),Z2799,(R Z3953 u76 76)⟩,⟨(R u7 Z1137 7),Z2222,(R u121 Z2942 121),Z4056⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4076 u96 96) u124 124),Z35,Z35⟩,Z1198,(R (R Z2325 u110 110) u125 125),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z342 7),Z4146,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1571,(R u121 Z2516 121),Z3443⟩,⟨Z680,(R (R Z1842 u44 44) u164 164),(R u37 Z2706 37),Z3898⟩,⟨(R Z940 u20 20),Z2051,Z2832,Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4095,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1352,Z2353,Z3226⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4163,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2588 u122 122),Z3550⟩,⟨(R u71 Z740 71),(R u37 Z1879 37),Z2758,Z3922⟩,⟨Z1041,(R u121 Z2100 121),(R (R Z2884 u64 64) u184 184),Z4011⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4114,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1494 u89 89) u94 94),Z2409,(R Z3263 u125 125)⟩,⟨Z500,Z1730,Z2623,Z3663⟩,⟨Z770,(R u37 Z1907 37),Z2784,(R Z3939 u76 76)⟩,⟨(R u30 Z1091 30),Z2188,(R u57 Z2920 57),(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4130,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u30 (R Z1525 u26 26) 30),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3327⟩,⟨(R Z621 u5 5),Z1773,Z2658,Z3754⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1988 71) 101),Z2803,(R (R Z3957 u76 76) u124 124)⟩,⟨(R u7 Z1148 7),Z2260,(R u57 Z3001 57),Z4060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461438 ok2461438)
