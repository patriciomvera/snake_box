import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2462517 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12482723847) (lf 286725) (lf 286725)) (lf 102815948431523) (lf 7315628109) (lf 1007667)) (node (node (lf 13825851536) (lf 109962706092076) (lf 13825851536) (lf 13825851536)) (lf 97318390276241) (lf 1794139) (lf 69826975227967)) (node (node (lf 10478164980977407000588) (lf 123158724870216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 9224227824150620029082) (lf 53332689952801) (lf 3424537)) (node (lf 1351717) (lf 9445602264933595480224) (lf 16712016041) (lf 3244369))) (node (node (node (lf 2483200005) (lf 12885426200) (lf 2483200005) (lf 2483200005)) (lf 130304007577771) (lf 647239) (lf 140754200363192)) (node (node (lf 14027202705) (lf 123157382692916) (lf 14027202705) (lf 14027202705)) (lf 1482805) (lf 9224371956933029675162) (lf 1148555359906676926)) (node (node (lf 8117288054694580748428) (lf 17047347326) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472885) (lf 7181492323) (lf 3227943)) (node (lf 95119098552453) (lf 112713432342661) (lf 9224444023324234498218) (lf 3342687))) (node (node (node (lf 22541666230281) (lf 105563585773596) (lf 22541666230281) (lf 22541666230281)) (lf 7449485359) (lf 114912724066449) (lf 16980599019)) (node (node (lf 29139004465157) (lf 139650460008506) (lf 29139004465157) (lf 29139004465157)) (lf 846776247694688404) (lf 139103322218715) (lf 3187075)) (node (lf 53330676293663) (lf 69823350956091) (lf 129757943185572) (lf 3424565)) (node (lf 96218610196643) (lf 5436416009) (lf 139104127393965) (lf 3408241))) (node (node (node (lf 9887797121270329483268) (lf 11274838056) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1450033) (lf 121510330785989) (lf 141304224768237)) (node (node (lf 1269787) (lf 1695939) (lf 1269787) (lf 1269787)) (lf 106115288703145) (lf 8265136760400524181660) (lf 3195149)) (node (lf 123158188531856) (lf 17114325167) (lf 1071984270166999206) (lf 3522881)) (node (lf 128104447402149) (lf 12175328519692063703106) (lf 7449976937) (lf 3416479)))) (node (node (node (node (lf 9518817198302440767492) (lf 1695751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167055019) (lf 14027432133) (lf 13651140118577370775602)) (node (node (lf 3288473613) (lf 123156845821996) (lf 3288473613) (lf 3288473613)) (lf 864788446912512144) (lf 6241869851) (lf 14093884496544902398014)) (node (node (lf 103914654638235) (lf 139651399532616) (lf 103914654638235) (lf 103914654638235)) (lf 106115557187765) (lf 6510223393) (lf 3244315)) (node (lf 29140078370853) (lf 565315) (lf 7449976939) (lf 3424597))) (node (node (node (lf 11074084997) (lf 647192) (lf 11074084997) (lf 11074084997)) (lf 130304812884139) (lf 1695943) (lf 140754200363192)) (node (node (lf 5570207763) (lf 139650057355316) (lf 5570207763) (lf 5570207763)) (lf 1387137825643986964) (lf 68725718605909) (lf 141304358969569)) (node (node (lf 8117414157133615890572) (lf 138552693194836) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103915996946589) (lf 1859747) (lf 3457321)) (node (lf 11342749829) (lf 14295867589) (lf 68726792478765) (lf 3228003))) (node (node (node (lf 79791760605864921497911300) (lf 10469629980) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449600047) (lf 941365585509941392) (lf 17114816731)) (node (node (lf 99516339626117) (lf 12885549120) (lf 99516339626117) (lf 99516339626117)) (lf 1564857) (lf 139103053766813) (lf 3285391)) (node (lf 53330676293661) (lf 69823216705567) (lf 1892455) (lf 3359035)) (node (lf 11745419427) (lf 114912455614601) (lf 8523735147) (lf 3539313))) (node (node (node (lf 112710479126669) (lf 13892911144) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605737) (lf 120960574963908) (lf 139105067180221)) (node (node (lf 50031738707987) (lf 15033983072) (lf 50031738707987) (lf 50031738707987)) (lf 1116998273120764072) (lf 1826911) (lf 3211535)) (node (lf 3422855203) (lf 1441187619047604256) (lf 1908841) (lf 3342663)) (node (lf 8560118005452542083208) (lf 1925325) (lf 1657385143260479568) (lf 3539325)))) (node (node (node (node (lf 13020446852) (lf 2031623) (lf 13020446852) (lf 13020446852)) (lf 1053944579064430763) (lf 15906480325) (lf 1859795)) (node (node (lf 5436088337) (lf 139649520484396) (lf 5436088337) (lf 5436088337)) (lf 3557187603) (lf 14832853203) (lf 141304358985919)) (node (node (lf 121506572230805) (lf 15034081376) (lf 121506572230805) (lf 121506572230805)) (lf 103916399665325) (lf 141302345474257) (lf 3490077)) (node (lf 10773096719422698307588) (lf 1614019) (lf 109412288176133265261609002) (lf 3359067))) (node (node (node (lf 13221666949) (lf 15435874328) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488486564) (lf 5436448841) (lf 8389615707)) (node (node (lf 29138736029715) (lf 109963645616186) (lf 29138736029715) (lf 29138736029715)) (lf 99517816152213) (lf 53332555767837) (lf 141304224751809)) (node (node (lf 4228112411) (lf 138553498501216) (lf 4228112411) (lf 4228112411)) (lf 7084401006900703232156) (lf 15906709731) (lf 3309867)) (node (lf 12148056197) (lf 7822338331541218279556) (lf 68726792233005) (lf 3457383))) (node (node (node (lf 110512261177481) (lf 126454307012636) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 12470404363979179180050) (lf 9372081034554964132026)) (node (node (lf 98966516703364) (lf 126456722931776) (lf 98966516703364) (lf 98966516703364)) (lf 1564839) (lf 139103322218701) (lf 3416479)) (node (lf 87046200935750735069642768) (lf 12953575611) (lf 108203214782563847118798918) (lf 3309887)) (node (lf 1384489) (lf 1044949476249747592) (lf 69826438324327) (lf 3539315))) (node (node (node (lf 385041) (lf 16644374568) (lf 385041) (lf 385041)) (lf 4362477613) (lf 120960574849172) (lf 141304224522429)) (node (node (lf 120409073885339) (lf 2031811) (lf 120409073885339) (lf 120409073885339)) (lf 11585104749883086422042) (lf 12913288357932668928030) (lf 3326223)) (node (lf 11476967587) (lf 1441187619047604256) (lf 7047028777) (lf 3195211)) (node (lf 32438613270563) (lf 1925315) (lf 1657385142991847472) (lf 3441023)))) (node (node (node (node (lf 2483101701) (lf 11274616856) (lf 2483101701) (lf 2483101701)) (lf 11068532859376786292772) (lf 15906480269) (lf 8523800679)) (node (node (lf 11879456905) (lf 109963242962996) (lf 11879456905) (lf 11879456905)) (lf 12148170915) (lf 16846151899) (lf 1153061709118554334)) (node (node (lf 121506840682637) (lf 2031823) (lf 121506840682637) (lf 121506840682637)) (lf 139100906021037) (lf 9445746397716005126304) (lf 3277089)) (node (lf 99517413499043) (lf 1613893) (lf 16040943843) (lf 3211615))) (node (node (node (lf 319495) (lf 92369446043676) (lf 319495) (lf 319495)) (lf 8707709976289488437388) (lf 5436416017) (lf 8523833403)) (node (node (lf 29139004497941) (lf 123157785346106) (lf 29139004497941) (lf 29139004497941)) (lf 103915996881045) (lf 68725718556701) (lf 1157564759124213952)) (node (node (lf 18144022470681) (lf 139653412798566) (lf 18144022470681) (lf 18144022470681)) (lf 9298023808193998979228) (lf 15906709701) (lf 3522861)) (node (lf 56628003282983) (lf 1035941177416278210) (lf 139104127639725) (lf 3441003))) (node (node (node (lf 24740957921293) (lf 94569274638376) (lf 24740957921293) (lf 24740957921293)) (lf 12819226791) (lf 1744981) (lf 208915598884956)) (node (node (lf 2214797333) (lf 13422362691) (lf 2214797333) (lf 2214797333)) (lf 16711622837) (lf 121510330736797) (lf 3547567)) (node (lf 123708011454609) (lf 17114341567) (lf 108203214782563847118569510) (lf 3408193)) (node (lf 10920940892388331929636) (lf 745549) (lf 140203773452463) (lf 3187075))) (node (node (node (lf 9961593105864873607174) (lf 102266124582956) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4362477585) (lf 6510256153) (lf 1153060609606779068)) (node (node (lf 1286173) (lf 17047249022) (lf 1286173) (lf 1286173)) (lf 102816351084699) (lf 17114603743) (lf 3522835)) (node (lf 12013854883) (lf 141300197728417) (lf 136904835915977) (lf 3457357)) (node (lf 10994736874783114616866) (lf 7315529805) (lf 974931) (lf 10469212167))))) (node (node (node (node (node (lf 548869) (lf 12885426183) (lf 548869) (lf 548869)) (lf 129204227498147) (lf 6241755149) (lf 811091)) (node (node (lf 1187857) (lf 11543371820) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 6376104027) (lf 69826438225983)) (node (node (lf 10478164982626875768844) (lf 126457259802696) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 9224227824150619963546) (lf 6510321745) (lf 3490073)) (node (lf 24741763391523) (lf 9445602264933327044768) (lf 15638012073) (lf 3342673))) (node (node (node (lf 4630683653) (lf 548888) (lf 4630683653) (lf 4630683653)) (lf 103915460059301) (lf 778319) (lf 17181909176)) (node (node (lf 7674638256168252833928) (lf 126455917625396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387137825643986964) (lf 1810525) (lf 141304359002361)) (node (node (lf 8117414157133615939732) (lf 123159530176596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557073053) (lf 13060772241828601151522) (lf 3375401)) (node (lf 11611218085) (lf 14295834821) (lf 1941613) (lf 3408225))) (node (node (node (lf 40134926016521) (lf 10469531676) (lf 40134926016521) (lf 40134926016521)) (lf 4228243499) (lf 123709085556881) (lf 16980599003)) (node (node (lf 46732801187861) (lf 12885450816) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 123709890977949) (lf 3195139)) (node (lf 35736342732825) (lf 69823350956079) (lf 127558517031076) (lf 3473717)) (node (lf 11342766243) (lf 99135754491495030974873608) (lf 1135037413930401964) (lf 3441009))) (node (node (node (lf 86321394720901) (lf 13087604776) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622121) (lf 121510330785941) (lf 141304224768221)) (node (node (lf 32437673631771) (lf 14227767363) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184565) (lf 9298167940976811344028) (lf 3244301)) (node (lf 1335331) (lf 1144019871287689390) (lf 1044962122311188646) (lf 3547567)) (node (lf 6789194545579406164104) (lf 1695949) (lf 7449976913) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 14227767303) (lf 1335429) (lf 1335429)) (lf 129205167022243) (lf 14832771277) (lf 2056419)) (node (node (lf 2214731785) (lf 126455380754476) (lf 2214731785) (lf 2214731785)) (lf 1466419) (lf 6376087579) (lf 14093884496544365527102)) (node (node (lf 121506840682651) (lf 14227767375) (lf 121506840682651) (lf 121506840682651)) (lf 106115557187757) (lf 12986944728738600452128) (lf 3326235)) (node (lf 24741763391493) (lf 581699) (lf 7315742763) (lf 3490133))) (node (node (node (lf 13221568645) (lf 1695768) (lf 13221568645) (lf 13221568645)) (lf 130303739125901) (lf 1827023) (lf 2056315)) (node (node (lf 5570256915) (lf 105565599039546) (lf 5570256915) (lf 5570256915)) (lf 1387137825643986964) (lf 51133398294557) (lf 141304358969537)) (node (node (lf 2214846491) (lf 139652204838996) (lf 2214846491) (lf 2214846491)) (lf 139100905971885) (lf 15772475619) (lf 3522857)) (node (lf 99517413499013) (lf 117111747289221) (lf 8389501005) (lf 3359079))) (node (node (node (lf 92918464454789) (lf 13892812828) (lf 92918464454789) (lf 92918464454789)) (lf 91277957943850287122169894) (lf 1728595) (lf 17114816699)) (node (node (lf 117108525670533) (lf 13893107776) (lf 117108525670533) (lf 117108525670533)) (lf 1515687) (lf 123709890928845) (lf 3293443)) (node (lf 35736342700049) (lf 11732417495893935505438) (lf 61029808365607) (lf 3522875)) (node (lf 15503515811) (lf 1044949476249747652) (lf 8523735143) (lf 3359091))) (node (node (node (lf 95118293049477) (lf 116559507521576) (lf 95118293049477) (lf 95118293049477)) (lf 26941055115281) (lf 120960574963860) (lf 139105067049149)) (node (node (lf 10404224882845128286226) (lf 15435874371) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1531963) (lf 69825498701915) (lf 3244303)) (node (lf 6644080675) (lf 175926223028272) (lf 7047274569) (lf 3408201)) (node (lf 8560118009301034107016) (lf 1794255) (lf 1657385143260479536) (lf 3359103)))) (node (node (node (node (lf 1089541) (lf 16912449543) (lf 1089541) (lf 1089541)) (lf 1053944579064422562) (lf 13758931085) (lf 1859763)) (node (node (lf 9731940489) (lf 102266661453876) (lf 9731940489) (lf 9731940489)) (lf 3959840803) (lf 16846135515) (lf 141304358887615)) (node (node (lf 121508719730843) (lf 15435874383) (lf 121508719730843) (lf 121508719730843)) (lf 103916399665309) (lf 1153045214564942032) (lf 3522845)) (node (lf 95119098552483) (lf 1630403) (lf 16040960235) (lf 3490139))) (node (node (node (lf 13221798021) (lf 2031640) (lf 13221798021) (lf 13221798021)) (lf 8707655931444491223180) (lf 6510223437) (lf 8389615675)) (node (node (lf 46730922074131) (lf 12482895930) (lf 46730922074131) (lf 46730922074131)) (lf 103916265447589) (lf 68725987057741) (lf 141304224555201)) (node (node (lf 6375596059) (lf 139653010145376) (lf 6375596059) (lf 6375596059)) (lf 9298023808194401697964) (lf 15638225093) (lf 3391789)) (node (lf 6641602578041397330052) (lf 1630279) (lf 13429788191944845393964) (lf 3506535))) (node (node (node (lf 92368641532036) (lf 16644276252) (lf 92368641532036) (lf 92368641532036)) (lf 11745452199) (lf 1745107) (lf 2072701)) (node (node (lf 116558702747780) (lf 16644571200) (lf 116558702747780) (lf 116558702747780)) (lf 104465954128038) (lf 123709890863261) (lf 3449251)) (node (lf 106113677893777) (lf 106115691405487) (lf 108203214782563847118798886) (lf 3326271)) (node (lf 26940786663461) (lf 1044949476249731208) (lf 69826438291503) (lf 3228023))) (node (node (node (lf 647185) (lf 138549740404776) (lf 647185) (lf 647185)) (lf 35737416572945) (lf 1827015) (lf 139104127525053)) (node (node (lf 12483526811) (lf 16912449603) (lf 12483526811) (lf 12483526811)) (lf 105016045559979) (lf 12913288357382577569822) (lf 3358995)) (node (lf 12013838499) (lf 175926222913568) (lf 16712016103) (lf 3244363)) (node (lf 58827831877675) (lf 1925339) (lf 1657384043480219696) (lf 3473791)))) (node (node (node (node (lf 4630585349) (lf 11543085080) (lf 4630585349) (lf 4630585349)) (lf 11068532859376786292748) (lf 8707854109071898083468) (lf 205617131085926)) (node (node (lf 14026940553) (lf 12080242740) (lf 14026940553) (lf 14026940553)) (lf 1532083) (lf 14967070875) (lf 1153061709118554302)) (node (node (lf 121508719763613) (lf 16912449615) (lf 121508719763613) (lf 121508719763613)) (lf 139100906021021) (lf 1153045214564843680) (lf 3178789)) (node (lf 11611185315) (lf 46734412161093) (lf 16846282987) (lf 3277151))) (node (node (node (lf 581639) (lf 94568469331996) (lf 581639) (lf 581639)) (lf 1433647) (lf 6510223377) (lf 8255266875)) (node (node (lf 46731190542357) (lf 126456320278586) (lf 46731190542357) (lf 46731190542357)) (lf 846777897163571364) (lf 68725718491165) (lf 1157564758855778496)) (node (node (lf 35736342749213) (lf 16913465468) (lf 35736342749213) (lf 35736342749213)) (lf 1564735) (lf 15906709669) (lf 3457327)) (node (lf 56628003266595) (lf 1646665) (lf 16980484301) (lf 3195245))) (node (node (node (lf 24740957888517) (lf 98967321215016) (lf 24740957888517) (lf 24740957888517)) (lf 16040452263) (lf 5704933445) (lf 1711436586065690716)) (node (node (lf 1677893641) (lf 13423370312) (lf 1677893641) (lf 1677893641)) (lf 12953526441) (lf 139103053717661) (lf 3178761)) (node (lf 105563922071696) (lf 140200686117039) (lf 108203214782563297027211302) (lf 3440961)) (node (lf 10920940888539839889416) (lf 876621) (lf 1076488969238724782) (lf 3219847))) (node (node (node (lf 1433745) (lf 105564659515436) (lf 1433745) (lf 1433745)) (lf 97318524526761) (lf 5704851481) (lf 1139548160517701820)) (node (node (lf 51129237020685) (lf 13422420040) (lf 51129237020685) (lf 51129237020685)) (lf 138001260044443) (lf 17114587355) (lf 3227925)) (node (lf 15235080355) (lf 7121298999747529801888) (lf 136904835915945) (lf 3490125)) (node (lf 10994736881380318601250) (lf 5436448781) (lf 974899) (lf 11274616839))))) (node (node (node (node (node (lf 286739) (lf 1597447) (lf 286739) (lf 286739)) (lf 129205167038635) (lf 7315496973) (lf 811059)) (node (node (lf 1140957193) (lf 13892943916) (lf 1140957193) (lf 1140957193)) (lf 106114751733905) (lf 6241869907) (lf 14093884496544902529118)) (node (node (lf 88521223397525) (lf 16644636744) (lf 88521223397525) (lf 88521223397525)) (lf 9224218816401005428890) (lf 6510321697) (lf 3522841)) (node (lf 29139809902627) (lf 9445602263833815416992) (lf 136904835670185) (lf 3227987))) (node (node (node (lf 4630814725) (lf 1597464) (lf 4630814725) (lf 4630814725)) (lf 95119232770189) (lf 909391) (lf 16712007864)) (node (node (lf 1812111379) (lf 16644472884) (lf 1812111379) (lf 1812111379)) (lf 169328347856932) (lf 53332555817045) (lf 141304359002337)) (node (node (lf 8117414157133615939724) (lf 126458065109076) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472877) (lf 1892579) (lf 3408169)) (node (lf 99517145063557) (lf 117111478853765) (lf 8389501035) (lf 3490145))) (node (node (node (lf 40134926082057) (lf 13087506460) (lf 40134926082057) (lf 40134926082057)) (lf 7449468971) (lf 123709085524113) (lf 16980598971)) (node (node (lf 46732801122309) (lf 13087801408) (lf 46732801122309) (lf 46732801122309)) (lf 12416606375) (lf 139103053766869) (lf 3227907)) (node (lf 53328528777241) (lf 69823350956063) (lf 129757540286628) (lf 3506485)) (node (lf 11745435815) (lf 128106595147973) (lf 1957999) (lf 3457393))) (node (node (node (lf 95117487743109) (lf 109962437656616) (lf 95117487743109) (lf 95117487743109)) (lf 3288719401) (lf 117112149942421) (lf 141304224768189)) (node (node (lf 32437539397651) (lf 14228676692) (lf 32437539397651) (lf 32437539397651)) (lf 136901614280873) (lf 9298167940976811278492) (lf 3326221)) (node (lf 2617548835) (lf 1581121) (lf 1071984270166769830) (lf 3211591)) (node (lf 8560118009301034123428) (lf 1679555) (lf 7449976881) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 15033171975) (lf 1597573) (lf 1597573)) (lf 837765199746654370) (lf 15906513101) (lf 2056403)) (node (node (lf 5435957257) (lf 16644407340) (lf 5435957257) (lf 5435957257)) (lf 3959857203) (lf 104576584825608357357961242) (lf 14093884494345342271550)) (node (node (lf 86322065875085) (lf 14228774996) (lf 86322065875085) (lf 86322065875085)) (lf 106115557187741) (lf 141302345490653) (lf 3391773)) (node (lf 29139809902597) (lf 680003) (lf 7449960491) (lf 3539285))) (node (node (node (lf 10000375941) (lf 14227767320) (lf 10000375941) (lf 10000375941)) (lf 130304812884133) (lf 1958095) (lf 8523849851)) (node (node (lf 10109185075051814354963) (lf 12482797626) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 169328347742228) (lf 68725718605853) (lf 141304358772929)) (node (node (lf 4228128799) (lf 126458870415456) (lf 4228128799) (lf 4228128799)) (lf 139100905971869) (lf 15504007331) (lf 3195179)) (node (lf 12148121765) (lf 13758931077) (lf 8389500973) (lf 3408231))) (node (node (node (lf 110510650499205) (lf 116558702215196) (lf 110510650499205) (lf 110510650499205)) (lf 11879702695) (lf 6107603027) (lf 16846250171)) (node (node (lf 117110136348821) (lf 116561118134336) (lf 117110136348821) (lf 117110136348821)) (lf 12819259559) (lf 139103322218709) (lf 3326211)) (node (lf 53330676293657) (lf 11732696719620923834398) (lf 65428391780391) (lf 3244351)) (node (lf 15503581351) (lf 936859236700815496) (lf 7449927727) (lf 3391859))) (node (node (node (lf 112711552966797) (lf 123156577386536) (lf 112711552966797) (lf 112711552966797)) (lf 3288703017) (lf 117112082825364) (lf 141304224653533)) (node (node (lf 10404368998033204142098) (lf 15436636262) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11585104751532957909034) (lf 69825498701855) (lf 3260687)) (node (lf 6644129827) (lf 175926223028256) (lf 7047274537) (lf 3490121)) (node (lf 1400875) (lf 1925327) (lf 13577299093589848621104) (lf 3383707)))) (node (node (node (node (lf 872488965) (lf 17046683655) (lf 872488965) (lf 872488965)) (lf 1417261) (lf 15906611405) (lf 1728691)) (node (node (lf 10805715085) (lf 105565196386356) (lf 10805715085) (lf 10805715085)) (lf 1482931) (lf 14832853147) (lf 141304358756543)) (node (node (lf 103914654638229) (lf 15436734566) (lf 103914654638229) (lf 103914654638229)) (lf 139100906021045) (lf 1013431976714698912) (lf 3178785)) (node (lf 99517145063587) (lf 1728707) (lf 16846266603) (lf 3277149))) (node (node (node (lf 7231862348606289805445) (lf 16912449560) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8707709976289488486540) (lf 5436448785) (lf 8523833451)) (node (node (lf 29139004465171) (lf 13893058618) (lf 29139004465171) (lf 29139004465171)) (lf 103916265447573) (lf 68725987057693) (lf 141303956119745)) (node (node (lf 6375858207) (lf 16644882534) (lf 6375858207) (lf 6375858207)) (lf 9298023808194401632412) (lf 15906660517) (lf 3440941)) (node (lf 1368103) (lf 12027628456416746422278) (lf 16980484331) (lf 3539303))) (node (node (node (lf 109960827576452) (lf 138548935098396) (lf 109960827576452) (lf 109960827576452)) (lf 12819226795) (lf 14698586323) (lf 1711436586065690716)) (node (node (lf 116560313417877) (lf 138551351017536) (lf 116560313417877) (lf 116560313417877)) (lf 12953526453) (lf 139103322218653) (lf 3482023)) (node (lf 123705863938193) (lf 140200686117051) (lf 108202919607636519910162470) (lf 3350935)) (node (lf 26940786647049) (lf 647245) (lf 140203773485287) (lf 3252619))) (node (node (node (lf 647199) (lf 139649252048936) (lf 647199) (lf 647199)) (lf 4362477609) (lf 14899888326) (lf 1153060609606910172)) (node (node (lf 14631010459) (lf 16913031292) (lf 14631010459) (lf 14631010459)) (lf 105016045559963) (lf 15101321435) (lf 3424531)) (node (lf 15235063971) (lf 141300197744829) (lf 15638257865) (lf 3260747)) (node (lf 58827831861283) (lf 1053962173398220994) (lf 1007735) (lf 3539327)))) (node (node (node (node (lf 1409392645) (lf 12080021528) (lf 1409392645) (lf 1409392645)) (lf 11068532859376786243596) (lf 1695823) (lf 141303956185273)) (node (node (lf 11879587985) (lf 13893009460) (lf 11879587985) (lf 11879587985)) (lf 1466531) (lf 14698569883) (lf 1153061709118423230)) (node (node (lf 121508719730837) (lf 16913129596) (lf 121508719730837) (lf 121508719730837)) (lf 106115557138605) (lf 1153045214430625952) (lf 3227941)) (node (lf 12148056227) (lf 117111747322053) (lf 16040943787) (lf 3293535))) (node (node (node (lf 1122313) (lf 98966515908636) (lf 1122313) (lf 1122313)) (lf 3288719403) (lf 101553310987325458780586000) (lf 8255135803)) (node (node (lf 29138736029701) (lf 16644522042) (lf 29138736029701) (lf 29138736029701)) (lf 846777897163571348) (lf 105180088500219139439820828) (lf 1157563659344150720)) (node (node (lf 35736342749209) (lf 17047683198) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244527) (lf 15637979301) (lf 3375413)) (node (lf 10846892702916925472774) (lf 5436416069) (lf 16980484269) (lf 3285391))) (node (node (node (lf 42334217805837) (lf 102265856147496) (lf 42334217805837) (lf 42334217805837)) (lf 16040583343) (lf 6241820693) (lf 1711436586065690716)) (node (node (lf 2214797321) (lf 1695811) (lf 2214797321) (lf 2214797321)) (lf 16711688377) (lf 139103053652125) (lf 3227913)) (node (lf 123156108116112) (lf 12819325103) (lf 131407277777095) (lf 3473729)) (node (lf 10920940892388331929608) (lf 745551) (lf 1144045712696787118) (lf 3375485))) (node (node (node (lf 1695889) (lf 11543273516) (lf 1695889) (lf 1695889)) (lf 106114751783085) (lf 6510157849) (lf 1153060608667254972)) (node (node (lf 10477894764999764770828) (lf 13893173320) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 7010609527555859234970) (lf 1144037465621479630) (lf 3375385)) (node (lf 12013887651) (lf 9445602264933595545776) (lf 128108608430249) (lf 3178833)) (node (lf 96218878664867) (lf 6241755205) (lf 1007715) (lf 11543085063))))) (node (node (node (node (node (lf 548899) (lf 13422362631) (lf 548899) (lf 548899)) (lf 102816082649251) (lf 100344827939109294114897932) (lf 679987)) (node (node (lf 2214731789) (lf 116559775957036) (lf 2214731789) (lf 2214731789)) (lf 864788446912544912) (lf 8255152219) (lf 14093884496544902529086)) (node (node (lf 88521223397517) (lf 138551887888456) (lf 88521223397517) (lf 88521223397517)) (lf 9224227823600260169882) (lf 53332555735073) (lf 3195163)) (node (lf 29140078338083) (lf 1597507) (lf 1925227) (lf 3391829))) (node (node (node (lf 10000343173) (lf 13422362648) (lf 10000343173) (lf 10000343173)) (lf 130303739125925) (lf 1712335) (lf 140754200363192)) (node (node (lf 3422724115) (lf 138550545711156) (lf 3422724115) (lf 3422724115)) (lf 169328347856916) (lf 68725987057755) (lf 141304359002305)) (node (node (lf 8117414155484147122316) (lf 16644735060) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472861) (lf 1925347) (lf 3424553)) (node (lf 12148088997) (lf 13490495621) (lf 7315742765) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 109961632350236) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243495) (lf 1008921229322191048) (lf 17114816747)) (node (node (lf 83418980732527781374738436) (lf 109964048269376) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1515699) (lf 121510733455517) (lf 3252619)) (node (lf 35736342732817) (lf 69823216705583) (lf 129757942939812) (lf 3522869)) (node (lf 15503532199) (lf 128107132035271) (lf 7449960551) (lf 3482023))) (node (node (node (lf 95118293082253) (lf 11274936360) (lf 95118293082253) (lf 95118293082253)) (lf 4362477615) (lf 121510330671253) (lf 139105067180253)) (node (node (lf 50031738724379) (lf 15033172035) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184553) (lf 9298167940976408625308) (lf 3162383)) (node (lf 2885984291) (lf 35738356162593) (lf 1071983720075411622) (lf 3227975)) (node (lf 8560081976655523119240) (lf 1794253) (lf 7315529777) (lf 3506557)))) (node (node (node (node (lf 1597603) (lf 15435874311) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 14832738501) (lf 2056371)) (node (node (lf 3288604689) (lf 138550008840236) (lf 3288604689) (lf 3288604689)) (lf 3557187619) (lf 14967087323) (lf 141304358985951)) (node (node (lf 103914386186389) (lf 15033172047) (lf 103914386186389) (lf 103914386186389)) (lf 139101174472891) (lf 141302345490593) (lf 3440925)) (node (lf 29140078338053) (lf 811075) (lf 7181459499) (lf 3227993))) (node (node (node (lf 11074183301) (lf 15033171992) (lf 11074183301) (lf 11074183301)) (lf 6936768500368374268044) (lf 1712209) (lf 8389615723)) (node (node (lf 1220629) (lf 13087752250) (lf 1220629) (lf 1220629)) (lf 103915996995749) (lf 68725987057749) (lf 141304224751841)) (node (node (lf 6375612447) (lf 16644833376) (lf 6375612447) (lf 6375612447)) (lf 139100905906333) (lf 15772442787) (lf 3244331)) (node (lf 11611185285) (lf 14295801989) (lf 7315497005) (lf 3424615))) (node (node (node (lf 110512261111941) (lf 123155772080156) (lf 110512261111941) (lf 110512261111941)) (lf 12819243183) (lf 5704933395) (lf 16846119099)) (node (node (lf 117110136283269) (lf 123158187999296) (lf 117110136283269) (lf 117110136283269)) (lf 1466535) (lf 123709890928797) (lf 3350935)) (node (lf 53330676293649) (lf 11732696719070832476190) (lf 61029808136231) (lf 3277119)) (node (lf 1035923583082487970) (lf 1044945627757707400) (lf 8523735087) (lf 3424627))) (node (node (node (lf 253969) (lf 126455112319016) (lf 253969) (lf 253969)) (lf 35737416605713) (lf 990909030104334484) (lf 141304224653501)) (node (node (lf 10404369013426501148690) (lf 2031683) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11585104751532957909018) (lf 12913153249393756454942) (lf 3293455)) (node (lf 11208532131) (lf 1441187619047604256) (lf 57731273269289) (lf 3162443)) (node (lf 32438747504683) (lf 1794243) (lf 1657385143260282928) (lf 3408255)))) (node (node (node (node (lf 1409359877) (lf 10469212184) (lf 1409359877) (lf 1409359877)) (lf 11068262641749675245580) (lf 14832738445) (lf 137454121795762)) (node (node (lf 10805715081) (lf 13087703092) (lf 10805715081) (lf 10805715081)) (lf 12550840499) (lf 14967070931) (lf 140204578693311)) (node (node (lf 121506840682645) (lf 2031695) (lf 121506840682645) (lf 121506840682645)) (lf 103916399599773) (lf 1153045214564941984) (lf 3244321)) (node (lf 11342749859) (lf 1859779) (lf 15906726059) (lf 3342685))) (node (node (node (lf 73735) (lf 17046683672) (lf 73735) (lf 73735)) (lf 8707709974640019669132) (lf 6510223433) (lf 8523833435)) (node (node (lf 46732801122323) (lf 116560715481146) (lf 46732801122323) (lf 46732801122323)) (lf 101716973625493) (lf 68725718556749) (lf 1157564759124410592)) (node (node (lf 1318945) (lf 138553901154406) (lf 1318945) (lf 1318945)) (lf 9298010295745849426076) (lf 15235326117) (lf 3457325)) (node (lf 56627600613411) (lf 15503794375) (lf 15906726061) (lf 3359083))) (node (node (node (lf 1155085) (lf 139648446742556) (lf 1155085) (lf 1155085)) (lf 16040452267) (lf 1794259) (lf 208915598884972)) (node (node (lf 116560313360516) (lf 139650862661696) (lf 116560313360516) (lf 116560313360516)) (lf 12416622761) (lf 139103053717709) (lf 3514795)) (node (lf 123708011454621) (lf 12953575599) (lf 108203214755541699262988326) (lf 3375425)) (node (lf 10920688686960707141640) (lf 630851) (lf 140203773485231) (lf 3449251))) (node (node (node (lf 647215) (lf 98967589650476) (lf 647215) (lf 647215)) (lf 3288670225) (lf 6510256201) (lf 1153060609606910140)) (node (node (lf 14631256219) (lf 17046683715) (lf 14631256219) (lf 14631256219)) (lf 105015911211163) (lf 140202833862875) (lf 3490067)) (node (lf 11476983971) (lf 106115557171361) (lf 15638257833) (lf 3342667)) (node (lf 10994520702001000833058) (lf 1679437) (lf 974947) (lf 196615)))) (node (node (node (node (lf 2483134469) (lf 12482723864) (lf 2483134469) (lf 2483134469)) (lf 97318390292645) (lf 663631) (lf 17181909224)) (node (node (lf 14027071633) (lf 116560312827956) (lf 14027071633) (lf 14027071633)) (lf 12550824099) (lf 16846119067) (lf 1153061708313116862)) (node (node (lf 6936696433977169445004) (lf 17046683727) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557138589) (lf 1859683) (lf 3211559)) (node (lf 99517413531813) (lf 13758963909) (lf 16846250155) (lf 3318163))) (node (node (node (lf 22541666164741) (lf 102265050841116) (lf 22541666164741) (lf 22541666164741)) (lf 4228259887) (lf 123709085556937) (lf 17114833147)) (node (node (lf 46732801155093) (lf 138550948364346) (lf 46732801155093) (lf 46732801155093)) (lf 828761849185206420) (lf 123709890978005) (lf 3162371)) (node (node (lf 53328528793625) (lf 139654889193596) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244511) (lf 129757943185604) (lf 3391797)) (node (lf 10847144907794593103878) (lf 57729796874309) (lf 15906480301) (lf 3375473))) (node (node (node (lf 9887797112474236461060) (lf 105564391079976) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8781505959783715651750) (lf 12544200348022960848916) (lf 208915598770268)) (node (node (lf 1261025489527668744) (lf 1597519) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16711622825) (lf 9298167940976811344076) (lf 3178765)) (node (lf 123158188531868) (lf 17114325179) (lf 1071984270166999238) (lf 3506497)) (node (lf 10920940892388331913224) (lf 876623) (lf 1144045712428351662) (lf 3391869))) (node (node (node (lf 1695919) (lf 13087637548) (lf 1695919) (lf 1695919)) (lf 106114751783081) (lf 189122443116616) (lf 2089087)) (node (node (lf 10478164982626875818004) (lf 116561655005256) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 9224227824150620029098) (lf 1843297) (lf 3408153)) (node (lf 8338730055520019054755) (lf 9445602264933595545760) (lf 16712016073) (lf 3211601)) (node (lf 102816082665643) (lf 5167947789) (lf 1007699) (lf 12080021511))))))
set_option maxRecDepth 524288 in
private def p2462517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a6a55bc6b10c412ad616a82ba956700bc0694ab18d620b8c3104aaf881a102c33e4aad92ca077a393c7d70e4d2aae0d682c095531abc499496592ca1c9a552c3b30ac51dce3b983e09547050c1b64a9b85ae0aea4a3c8f9128d2a5e3588a8385c6188a368ca9f0da128de23c8836928b09d41b9473f88f224ca368c63f11522a6c31f88a9154a24f439f8933128a1ac446b86d110ea09d454146d18c7e24f44a286b111ae199439f89330da2215c4548aa511f224842c08a37112209c4541ca831429251631f873f126623e432089210da2215c4a288a9154a24f4513867d064e2a5c46b4a998b020b7c3104a978c162a5c29f8477073e242254bcaa91507053441b495986760b4a39fc63f0da2215c454864511820a3455282a5127a248447c86af15062a5c19388d68da318fc454864511820a3455282a50e7e1b44392893d124223e43208aa311ae1ac4555893312b22a9c55089091122187c2b48581153221d2555c61f0afe11dc4844aa38c7e22a4061864511820a3455282a50e7e1b443ac893d0c162a5c3578aa3126609d4138814910ea224455481a30a812aa62c0887504ea285254bc73f0da21c9455389090c3e15a42c0887504ea2a5a553c57f0c3d2a9631f893d0c1606042a0857f121211ec41b4aa38d5e0dcc0a4893295430c94358867c953f18fc47c89210b76289a54ec60b0b06150254dc0bf106d2a661368a9783be011441b4a958b761502549c1c305a51e561d485448317062c0ef47758f2a1b261f086c90ee92a460368238951f094c0bb82128e071e9c3814a8d8c16149c4ac867495170e9c2a14a898632081411b4a87851a25f2542ca65035207a42a08543082200ac1d84a838cfa19dc3208958950314941db85750ac529fe32b8a7d92d20daa4eac6010bf6275253dc2ff05fa193c07a4a79829a26cc32b4a6d898a29b253bc0bf05590c261848297057529d603c834f14e71bb43de874e94e306a40f44a678c1a299a537c3a908d129b622a846e94d70c8433c4a698a4a0e8c2ba854294cf11a4320864307520fd2532c1a9075e150a531c4f508ae11d2530c1810549297e22a84688fd71fac3f6873c94bb149c29f476f813a094404046c18d821dbc1f04a5b8c5a195a52cc28d0556295e4b9865694ab1f5c3f1468d8b26177412e825705fd1a2e34685f50d15294e31c82ec94a317ec30086888f131f5c3c44a4f8c021962526c0810e2307fc3884a4b874614fa524c44d0952117a523c5cb0bd128de0d18a36948b182c33d4a438a5215023b8c77107c1290618883008e230d7417f46d78dae1c4251fc6a30cf128f60da817e94771a9451cc4f90d3928de2de85410c16149c4a2867a946b08041824a3389b628c6229846a945f0d4c0404a2d863619e2515c217043a162c0fd4a298c2211aa513c6410c860fd2512c9a50fb9271e1ad80808f57271c3d54a238d46187a510c19703d1287e4f38372943b149429f4a1b865606641604a198b7a150250bc19914211c363f0870c942b0dcc509c9e70559284619582ba941f18fc33a4a0d8c960c1a505c6330cb127ee10e89fb0cad28261d185428383064c13d81c103cd281e0e181e2940b0d6434d4a0380220e441c983ce9403093c04049ff832e150a4fec6d50e850f46213842907a11c4e36c871293f71f9439bc7c70e6d27e610e87330f8109fe13f808093ef065415d49f585320aea4f9c45508d527c633b867d0c8225724f7c4b5020527b625c865c93d71f6c38347338fc21cca39ac7410fae1cd24f4c5bd0ced279e4a7875893cb068c0f149e38fb61cb24f0c39f0a8925b64b6870c91cb239400849df874614fc308846893bb243404049db915e00424ecc895114e1ac445249d7924624ac354892693ab26ac1b549d38ae6187a314c5810c510dbe4c8836e93a3115c30b49cf852a0aea4e6c5bb0a8a103c33e49cb852a0b024e4c5290a85271e3f687be938b01e41f086e913871f6c3b849c185b2188a4dfc76106e526f6267846a9377136c33c49b98c7e19da4dbc4cd08d526d62b98620936725a41b947a58f4e1e924d8c7df0f8126be2f58685135b26943df49ab8d0e26464c887ea8f5f1f5c3d749a98b0215024d3c3af0a8926963f687ea9347191430b49a18f56154a4cfc5250aee15824cec5cb0bd5266e0a18372933306740d88010932f114c30b499589b619ea4c9c4550c2d26463f68756931f0a9c3a3c6d90e8d2636229847493171cfc3f086fe9313168c32b47cb8c1219643e587ed0fb9261e25c8658930b1f2c30446db80f2012437387d90db5260e06682c09303019c11c46f18ed21b3e03c86cf0de125fe033808092fb0624152497b82a602024bcc159010125de146865d12eb0a9c4b9c6d30fc51e2e36b878a92e30a34153496b829a25aa4b7c96906d925b63f0875892d70db432c89698eb21f7e3f087de92cf1fb43d549658fae1d6a4b1c10301fe016c07280e312c3002403c86c30fb61ba2363c0090d8b1b1c362495f851a0a923b0c6d90ec1257626284d707e9256e1ac835f06611e1e3f0878692b3130426883f492af00241f086c50faa1dca4aac4cd0ce9254e19086768da71b4c3a049518c66195a4a7c7e10e7d253618b82f70469252e323864907e925260aa8080928f06540d2801087e30fc40084945899213741fa4943874611a24a0c27106d5) (ReplayFast.packedGroup 6 0x2d3e23c8900969b19e433e86410c8617045a5c00f11c91e6e3cd84ee9693003c3e34af78d621abc4674adb83de258252cc26d0be529362bc8850941b0c8417182bc91f312d40a480fe91eb0c5c033822e91e3183423548ed91ce243c406896091d3099c2d289c48f270c5c4c04387870e1e4c4b048e184022cb400748df8c9e128246dc5270c2d231614d835f1419225e14f83ee90ff03c43278af690c70a3c14886c6908b1054208846e904b1844236480585360d7c32582fe8fdb012c05147e18cbe195c25684bb0c5e1dca3edc4950c9e0fbc3ecc29f06091f5e30a846e8fab24341008205001a23923e9c1ff04021e7404047d1862e2932349c63314b110863218ada87eb097434943b988520ee21dac42107160ed2007c00f07e9003600683f4802323a400847cf91ea00423e6c82500211f1e47880108f8b231400847bb912e00423dcc8ed00211ede42280108f6323e400847a990c600423d3c87f00211e7e46d80108f3b2384008479391be00423aac80500210fbe1f7801087270e4c0084387870e00421cac39500210f961f2801087230e440084397872e0042366c7550d991d4e3aa87528e171d5438546e58eaa1b9203cc79f00f100263cf80088f231e7c3ce461b8faa186a291c7d50a4511463ea84508f1f1f543c747218faa1c8238ec7d50e391bee3ea86fa8ecf1f543b347718fb61dc2361c7db0d851d8e3ed87ba8dc31f6c37046e78fb21b9a056c76301591cae3b1872a8e731d8c39c47798fae1de2377c7d70ddd1cee3f0873a8def1e9c37b46f58f4e1bd2375c7a70dd51db63d3876c880f1f1c203424b8f8e092a3c2c7c70f891dee3e387b08df31fb437c448d8fda1232379c7ed0de5186e3e9861a8c131f4430447798f9e182239dc7cd0c1116463dc85908df31edc2c845238f52148a246c79109191bde3c9848c88a31e1422844078ef2101a37ac77b080d092e39d824a815b1be405646f38de602b2377c6f501591bae37b80ac80f31bbc03c46e78dce01e2365c6eb00f1002636580088d9b1b3400446938d26164c2ee4b478a4a185a542c00d1509293614d8a4c8d1b10b434646db806e1b6a546c39715192bde1a88af695b7115456d4a898b722a22388c29b0e21286e14c8a1a837f00e40df41bd807206f2228c38d08a1148e1c7852289e7108c27944ef884613ba024c0370091011e01b8046876b00ec1da443d883e10f2278c42309e12d061af8b408edf10b43b74a178532285a1d8c391076111262138448888f109c22345db885a176a27ec42b09f9177621685dc8bbf10b42ef43b987260ee2579c25715e52d1627c851696870edc2af4303860601e2539c4b914e52d0632586a0967f0a44147818d0d8d1bb634385eb04ca1a142f5813504ee1bb41a54b3d817e25c24e1c125093603da1f0c4ef07c2270c3cc46c38d86002259dc04b03c52ce61018230966f282c07087e905de1d2e3b1874a94030bbc39e87498fda1d2204ec09d14012cd6294817e966713e428c471b805e035a35fc00903221afc3ec871a9663103405149858fda2612597c20105fd2cb632682fe9657080c0bf4b2981da1b1600486c50e112c9e2228514964b1a14396c4e908e91c1e3ed87070e5a03b400281f89647124c247869c882f105420b82349643196458fc97305592bee57d869d038a183c1694b1d89f21a8258dc29b162f0c5c58b4b1985362c5e326820505fd2c5613d828101012c4e05f8820962303d41804b0f8b8a17a238ac0790dce1f6438a4a73818629523dec62d0cb11bb6539807886071ef437642fd8606183c17e4b0d882a137a585c493092a0c021c0c30b06aa0e024d0c7ed13412c26154872903b12c1e1cc80af08bd2c160e282d28e8318b43a04b038b8a1a1a580c491091e11d257fc35701012bf6142827e95f71a7c34e842d0c1e166c16981c70bb52be61b0808095ef0a6c186830095eb10dc2f944e78a4a157a271c4e707ce138a538c04f14e129563a082a69297192c51c48af8c9622bc4a547418e82295432c4af38b3a083a578c28d05552bbe31686888dbb1f5436e4aed8a5a185a575c2e505852ba64b3872295cf1d841b64ae58c662b8e25a86588eef1ddc1f04ae188a611b24c5c2a71316037a56fc29706220b0256ec6b90c452b6e26284a095b3133c2384ad788da185416049fd857e1854236472993fa1ca256ac6b50c452b360da81dc953f195c533c9b10be5289e2c0854284fb0a0c13e808093e30c7415d47018fae1c024ccc47d106d257631f89210c8223e4368892b12ba299a382c63f1242190447c86d112562574306846b0c7e23e449086d112562a7c4f88705159a24cc320895d144e183423489990756045608a80d08e0b18fc490864111f21b44495895d144e183456a8ad113e11b6636c870495ab18fc56689330da224ac49e860d136e0ad43114ad3953221d2374c6e900f12b462088468959b18fc41b86d1125623e44908a27159a0e74567c47d12112b3631f88f912421b44495864112ba18342344acb81ee0492564c14d12652666306851d081211a2368c63f0c1e1b444cc893d15920b6415d4ac98c7e24f4368866513812b1e2bc861e958b01b411b49998da218fc47c89988dab1b543944ac3836a0b4a560c0790efa1f643734abf927a2af61728abb8b0a189255cc2d7038e0b4a54dc32b033e)) (q (ReplayFast.packedGroup 6 0x9d45cc893508f62f7c4824be1906622f420986090c8224643218b490b7619f2304c2950cf20c84196885311a609d40a183730eba1e1433a85a3123216ec2da8b490c1224d42b68b990bd624f42e284fb0d31182629289d08827104c469832105aa18225efc39f0aea14fa304c2950576182415e49af8ada172c4d74609805e034c0ce8b70882709d44198295117a249c209888d0c1211ec482857517bd258e23d89048f8719042da867a8c13249c41987c3030209d4304866f0a8214945ef4609924e20cc3e1818104ea18243ac873312c62f7e49a8b99127a2dee3528acb88f224ba4b1c2950582246429285430a82104401885a30cc216d430b8b49093a0e4406981250396015c0bf81ed04351f0e13a86090eb61c9c14a8b81120a2b2c2ba893517321f0c3688853065a258c33d4acb852a2b2c337832d10a61f0c49a852516dd1f0e05d814304ea18243ad87270eb21c3448b881111de15b45cc81df03b224f402081b9036e1a943e14b6f8a822d360d8819d0f8d2b2e13a86090eb61c9c5c089051232258c33d860b0c82190c29f839f1691258e13a86090eb61c9c3ac87330e1a246448b881111de168c33085bb0b6a08645a481f103de115c30b85250a5214d449a82c10ada2e640578b7103be24f442980410d4a050c3e1c92f0962258a304cb5906e60d040a6893d0d4a24ba209c919065606b42de82c10cf6182c32086430a8a2d24018841315950a8e30488b7105a2dbc44f828d16f62d344668bdf113e2de4443826d031215a42b9857f124a23fc5c087250e4e253c3e182a317c202e4193884c969b22dc5a6882c97cf279c1524b4b801a2d2a5f2c34115452d3644f8275169a221c0c4861f13a62a9c2b4892511fe2e645c0870512561b5439386750eba1f0c2d1836b0bd62f8e19d8bdd8b8a1a6a5eccaa711fd2d364868b4d065e21345d8c0b902862f4a5bdc6b10d5e1a8c4668923125609d40a68b9906e624943ac894f12be06040c48a19110d2dbe45b882d13820b6435886af0d462334491892b029a0d0413a83710eae26945d68925170a2b2623e88fe8c1318245bd46eb831229dc3a187370e8a087410c805d00b61baa31ec0f7024118265b78ac917622f7430f85730c120984136887b10f2222c14682dd16d20e0c39e833b06b2269431e46098c3e15fc304818917b118f65d688908c13187c2b9857f0ad202fc30488b117021c944a782ac8c1302fc1468b6916121cf43a287430e8e06d44d286d50e6e1e145c081df1102231c47d88d9120600fc16e8be1064e211c30485a30cea183c38282d306762eb2304c039051a087410c85eb00ba1bac2a5854d0c7a11343044be18cfa19e42d1899d0e091bae05f828d03e207cc3b986c7089e03943754bdf85ba18825b9c8cb16e52f765d8861f0afe16f45508bdb88f6231a5ecc47b11012f5e4b88341176d2d864f3836a96a300345a84ac997622f5c2bf8ac908f622c2564c56904ea02fc4b88743129e1e143ac836b06760d0436886750b4617ac2e2869b16c22b225ebcbb10c3d2f560c48b8097a7287c4b84bd186822f3e4b8814d176f279c1b64bb1976e2ec25e6c19b0f892ede35186af017e09d45648bb697971d5c4d2868a9793062450a4ba186860d143654ac992e2253c3ac836b06e60d045644b7b97422dec4e08b9d11292b2e56580d296f72dec5e3c9c111252f160a6837296f72dec5b74bc38b7616d45bac89d16e92efe2c985da96f709d44e08bbf0eba1e145e186d10cea11e45bd88a0978709d45cc88a3158e2f0623d8898977f0dcc1b5814d06760d0445088a9177b1b4451c4bbb829a2ee60a1884e97432dbc5d086af176f11e445c4ba196de2e845d84bb589fa11d25d9c1b10f892ec623c8af697432e845b74ba78a4a15cc2a04ba197422e9a5d7c47912592e9e35186af174e09d435186af06d61d5c23c89a5126624b45d6c63916c52eae23c88a097530b2c2b14ba786821cfa5d0cba508f62e825d2cb8517470b2c5404ba18ae622645cfc2d90c492e5e16c89ce9717157c2b1825b0bb92dbe40f8b8b172e2dbc4108b9d85ba188a5b7cb9716dd2e6e2d18b9a96df09d414689d3106215b45cc88370da219d42d185bd10362dbc543833b0e8e1a6c3e48b9b8b8a17aa5ccc639068226461b5899116c52e5e14686b10d46208441b8639068209d41b58b6f0eae1d644d2894f16c6257c4188b9583022866292857314312e2e40e8b8b17212e4e21785189723270440e4b8b903e1ac43518821106e18e41a086b10d461abc5c5882104ea20dc41782d90b9615b45b187f30f0a17c421b8b8f904e2e362bf862497171abc41782d910622e145c4c477104d2e1e2b98624970b15e43124b638c32172c3434b53801a2d4a5a4c00d16912d5e48c8b6316ad2e0e27584ed13892e06022857103bd2dfe2b485710abe0edc4824b7d825201ac3e34b7b96c2187a5bcc90d064a2d365b18b4c96bf00345af4b778d621a8c46b4b75801e00343dd4b73801e00343e24b7181921f1a5b7c81b16db2d645b5c759129e25f25b4c0bf054d2d9e14c819905752d9621989c48013002439881f896c719e433e86410c8617040064b618ad2168c28e842f0be52d7e00787a696bb0edc2af8b5b8c2211d25acc26906d52d5e33c867d0c82190c2e08b4896ab003c3e64b53801e276a5a8c00f0f6d) (ReplayFast.packedGroup 6 0x15c42f84d138292030c1b98d1193ce0a9a687c5690c3d343630f857f08fa22c2683cd070c3d342e2bf88b09a0f15fc68388b09a1305341b84d07999a341645c8d0388fa207a3d5c7ab0aa109fe6818aff04fe0df2681c153050a0e12680c2dd19ed33fe1368b80999b1abc666861e99fb279c5b44ce58e522e02666cce5199a15cc2bf83b914c533ee3958b8099f30b7c42e4cf78d5e188a67ac6af0c3d33ce4c2873c99cb339467988b699cb1abc45a8a8d099a19d43068ce508d214f430f4cf3903e1abc678c47b154e22c2677c3af005e151a676c6ab0c4533ae274898c99d31d6c38080de99cf331c2f54ce5916a190c3208ccd0f2a2d4a592c4531649338e018839699c3103c2a34cdf8d461a6a66ec75b06d1336e26686af0cf13366351862299af09d45c04cd5998e0dca666c8b50b6a16ec5a949fd857e27f414c8ccc99a714942b14aad955a0dca668c2d7057d333e3208616999b0ebc1c8465b8cb626c42f74ccb860e0bfc18680f48ef31de43f14cc982820db2663c7850eb933164b4865699870db44f38b3c9983317443d4cbf8d52188a65ec25319792cbe14f8b2e997b05dc1074cbb833e0a5c18882ba997315fc483477b86e21dec3ae4cb78afe2fd2637c18d18dd018607f81030262018437086e88de3154c2a881b90de20ed265ac0b9054d32ce14e839099630e8c4128542995f13e44c649b39366197a656ca5b195726c42f54c3b8f921fd42f88c3b0d0932a632b89b10bd1329e32b8ca592e60a92651c1ad06522e5a650cb3d193f25cc5054c9d852a0b646328889172e0af40cc8c628e170bb4177858b01da1c2c3bb4c9b8d522d1264cc5ad04da2a7a56ac2dd15a9325e4448323109d325656a892c99272b5444447b990a203243dc4c918d522a9a647c2d9052a0afa62ec32918b9266e13a899a991b038c09c80fe96671ab45994c8b895e3212644c3b70abe158c5da825b07e6177262ec2d9052a2e5c15e802f18b9321e44c8579114525ae257896a990b18cc0a68275190726cc32c4c81874e0e424c0c283130131ce6348c7298ff00bc1f84c79867e31e41b64c7d8192239263dc633130d31e609582ee98ef1fe442189c498eb09a45e24c7384c6271409e834506d9098e131834306d531c629681cb0ac127c60d689f098a331441bd4c6f8dd231b60c286c298d71f7c4a84c6984e6319e0a5837298cb213c19488888eeb1dd425e4c63909e03240084c61896e16ac32a4c5f836206b40ce87a698bb06643e24c5b8a4a15d42a04c59833a1ea262bc5bd10b131561ac8a3898a7171c2a84c5193022bfa0c5c03f0315313e0a586ca989b14a41cb4c4b8a5215120b2c1df02ca0772624cc2b0ac1311e0df81dc988b2b0421e4c43923a003c00687ce988305341b64c3f868230f613a836a987713a42178514969724345a54b558c861904415800d16a930e61cc8544986f19043218b7284d709ac0ef4c358da219e2619c26d04ea21ea618c8630ee52ad614a8ab4985f03e40694b55905619043218b54985b0c8460f4c2b836a06040ec4c2982920db2613c1df03ba1c840b281be984b03243e64c2386822d62610c06b0f61307e14a82d50579307620f84250be1306e381875f06d930661ca83970c2d305e48f86a71191305638f81be982704f419f836c9823098c19e836a981f2244606c5bd0cf5302e181879a894b113425284eb091904be096812f0d11302621284230d090e361c6838f13092f8631c84ed17c1301e31c83470b9e1a1a522ca450a892c3e1518873161e21c25fcc86917f130162e28560980703240d582c2980302fc5eb4b0f90ba21ac40c8c01161e270442d4c018d5e2ffe23c886c961f21ac587881897fb0d043444bf9801a003c3d44b0f961e2f4623d8864961f02fc5de885f17a225c43a187850e7a2694434861f0ad215e4437847910da1474217844517de21d43688af90cea1a6c2d18b0e97df0d045d64bd18d5e1a8c4368bd110e92ef63588b9c85470a8c49d88bf12522fbc16c8623106a2ef449f86a90c112ef65de826d04ea223c46a831d17f22e5a5dec2d9106a2ef446a8b99126e2fee5c28bf497f306ac0cc87ce977b2ef441a4bf385b22e325f7c8bf106a24a445380bf17de2e7446a827512e22f4c4a7814d0eb20dac1a08bf297eb11ec4834bf3927e2d144984bef906a24a445380bf117e2fbc49f86ab0d5223544988275029a2f4a5f7c8351252229c05f88bf17de23545b0c27512e20d045b04bef8d6a24c441a847912512ef635a860988f224c2209c57115e90a8e15188bd082618244198927114a02fc5f788d304ea25c45e9894f029a1d64497836b06760d045de893c97df18244528833124e2fbc3688679064a0c9c446885304da2fd433a4bef8c1220cc4938bed17de24bc31c88a5051a02fc5f98325064e0a9c44688530e7a1d0c0c489a50daa2e044828bf512322a3433a86410c862d2421f8bdf0a3224d42748bf78b9618643424bf59232245c40888ef0b4616ec2da86eb09022d225f9c67d123219e4320864317e316ec5a44bef84da22341928b5697db249c5f5c479106518264528833124e02fc30488d30d662b2a5f4c1af03361f1a5f0c3490d11182613a897117a6253c0a68759125e0dac35283411279104e20988bd123220cc49386090c161904321870516922f84190866911a6))) (q (q (ReplayFast.packedGroup 6 0x35fe31980ac93ef0a644fb4aeb81922baa030c71300c135f63228297062a0c02575c1a515d535ee44786a3112135e64668271110d35de18f8c1e9aeb0a743e24d73919a1ac44944d71872211a26b7caf7126135b635186209ad710b421586989ad3172c492405180a207aa4b0c14f06ce0bb40b3823d12c1359e27b86490d392ede5db82ac9acb0a741c94d6388f6248a04cc1e5013207a26b0c0f50609357e06180b910592b8e3168ae29abb14940d481970726158a520c29714812d464a787df054a180432e484b90962d426adc29b0a4a15cc2b18b8b0abe072c32685930c2e2e9c29f8033072935662bd862497e324642da8bf09aaf19143278c4284b3095412c817e93a319244e84d55833a27d26a9c00d01a135461d28ad69a9f0ca44c14d4d8b96154a6a5c773116312b44584d498c02195a6a3c7210d953516081848901dd350e27c84749a8302d41534d3f86b20dfc3b7837c917b02b445e4d3d8c5e16a432b4d3b8d522a6269cc6a90c3d23a613c85ab11d134be25384b30ee134ae1538d390cb133b61718cec9a47133c4a14d0d891e13f2678c4a913892f1e05780de917f1f7c39248b7934a2d8a459c5810c4922c63188658915b196432b8401094e1dca32ac62d0caa26c4523450184e6348a056c0ad0a022f1a400c26d14cd1406280885d05be22fa280cd2b1156343446080ad19e222dc40f8801115a22cc6978275116215c4022861f13a6114c28087230e7a1d5c0ef816504c60dac634818d068a34ca686ccf1116e02b430f8d0d1a5e22e427c898d0ae60ee269cc0af1a6f128c2354d35855a0a9405e88629a671ba436586c31a63218c05882a69a3b1d843958d1c9a5f02b45534d0d903e02b46864d2b815a2e7267cc15315fe33e2533ca670cbd345e16f8d169a530b2451c4cf1903e02b46784d1d83ba31a41b9836b048e04f453a48bf815a188a280c9a51176186428088bf0c5a172c3428d1d0e59346e1d18a6908e2341e0c08d03815e0ab261dc343184f0d144e24ac38ada17342f849458b4a25124edc26711d227144a2c62f0cad22be1d1854690f3173c2e489c48a1f0a9c59f82ac87c3296c32c8c610b4a12a463940db88a6250a056c81f015a140445f80db0b5a21e431285690b0215cc2bf885d11760ee4458847b008a11f445b88b9131a114c35a86a90a1e143445588c11a0e11ac23482750c5a18642e583e100620dac61d8cb306761cac56140db815a189405680db1a5622e2449c14d1289036e2b48501117e036c32f87e50f0a1fa439587610fba269440088b30d6a1aa445588c1115e21742bf8275116217ac1b58c6904c601142e58c271741036e44980db1155224e05686b51a05036e0568501117e0d9406d89db0d52224c4608295173e296c2b487dd0fd226943b0872b115e217413a837306d6037419d8ac3958607724edc365015a140445f8801115a22cc06d86a9118218b452d87dd1a5a269442e8625115f140445f862d0b0a15ec45883b9117611ec30c85cb164a22da06dc4a3015a140445a88b90d7211e423e88b71162114c23584690c4a00c41e2839d1966276c68d88af0c2e05ec34a82d2815b140445f82df05ba0b6430e885d1156224c40f80ad11821aa445c8275029a11e41b988b70eb2114c4a787df01b629e44d9860109461e3e153847f815e11aa06dc47d116211e445b85a307461e3c2a38a4f14c102b628088bf05ba22ac40f82d911260b7c42e8801115a22cc3168d2d0cb2128c056827508fe02bc05f80db01b222dc55684710ae20e8c458447f8a0222fc31688b3115a200469686590cae0ab4369875b142a11fc1b5478f88f211f469488b7149622c223fc6d30eb631a440088b317421e3c3a186d50802140445f88ad0a0a335c2d28c73095211fa056c501117e0b74455862d116622b440082df10ba0b64449881f1a5a195c32c84010946168c30e8181031a06142a08ba71a5222ec45c86190b9609d41f085a50ada0dac1b98c6918e62e8409b80d9090a122443186c7015a30ea696c7dd0fd226943b0874718d2098c697818d030a34b415385fb10c61b2c5d0812f06d934b605880d90d8e34b2697c2ad054a02f406c88631a5b2e841b64d2b88fa2e344584d298a52184425184af116e11ac677839687c31d643ef8757134a22ac28088bf115a22cc33f862d14b61ae432c85a30802169427f8ba7117618642e58b630d0a0d1424183e09a4f172c6564d1f895e197a684c31d1569341e0cd81af13b5341616e83590d5633e613e837c960726945814ccd9a223102280cccd1a0a347c67c8501116215b45d288ba8a032ef44558ccd1172349c13a881f029a14043ad83728a032ef44558ccd1172341c35188c10a02207c0a68343068a22c46938275100222b445987af174a22ec2e583730eae1d744d287850be218642e5843b08661bc42fe852117061a12280cbbd1156341c4588d2704ea1a8c4608ccd11722004459881f1a121d5c3ae89a50f0a2e9445d85cb0c322d8c34585f10bfa13b42804d2799f2347a373c6e70dbe017a3bdc6350ef5349666a85f09a47053c1b94d2188a611a23bdc6371389140613a843b0a021dec3784d1f999a340e3128d031171342e31b86849a07340c6854d1d8afe0ee268dc98d116e11e440f4b6588762d9268cc24314e9345e2bd86208f571eac2f84d15886e) (ReplayFast.packedGroup 6 0x10ac216803f12421a7c5a08d6b067622d4315863f051a247408dcc3d0eae1d643a4894f0fbe0bbc176895f054e195c32c894502ce063405285ab0912255a01fce49007e09d42e58119110a18644d5891d07c62e6445e8d57023504664ea8b6b06d500fe72485cb0ada09d41f583ed07c60d0445e8119123a355c415803f0bd6168c33b83190636221442581891bf100fe19d8341117a392408c891d1c6e20ac0f683e31aae0d141a1856d04ea202420e87c90e721cac18183c1007e046c4428189042e109c6fc86e6884f16bc71643c1808220aa181c27503be0624442811b863227a208cce490c32172c2b6827511ba202420e8cad0b56169408c85f10f9239343b08c728233046421c8aa711f9046613a8e490ada0f042e58cad0b5a22142d285ab0b4618b41a283430c3201f40e8807f06ca0a2446e8809083a109c21589c506061a1427589110a36144c720815b0236046411c430390121074181871904ea23743fa87ef0ec21d1c39587df06e6077c0b286591162141c0c68d3302a10f062e58cad0b4a16ac31683450686186446e8809083a109c2158d25138a1b3c3c18e4d0be20f045fb87f50fde1d843ef83730cb204dc28384a30a3224421e0c4eb078210f2726c62d0f7e1f044d287df0d0a120c32c4d25811602346924e4b998e17c2724c4e71229391e4258df9105538be36185cf1829139e2b984e69c4f10a42158e271c5d2cfe59f8a769c8b06241564e4389aa0c6c33e4e41835e066c3ce4e3f862a0af23e9c317046208e403587d29c7b06b456f4b5b96b6159a639cc73105538ee066846a9c73068401682389aef03346bb42d185a2159a71bc29b0c8a0fac17f8307063603d21e8c42900fa109c1e583d1074a014a71ac3950c2d38ce5cb81ab03321e72718c34106d938be4c6890c89cf10a421684e6939f0b5c4e74e2d84d2062410c4e2b85c60aea0f2c2df03c938a626e84c9001d26a629489a89c4f11e44154e258d5e135433c49a9832e26a2711cd9f0101388625789b29c3f0b944fb4e1d919a208423c88ce935718b44d58c3c9c1f1fbc3434b0396061cf2701c2dd1b4d28d60058317146a08047018e0e8e5b2fdc1d9872c9c372f6c4104e1988f6242270bc0bf106538563bf843c9c27136420d4e118c8a26ea1fac579158e0fd42b04e0f8336380411b4e0d84ea216a3cac19b0b7e1e52705c4371211382613a886c9c0f207444c8b8110b538164cc890884b3114c12c4e018b6e3802701c00b146a01b4033800f0c9a1f426a7c1991a9d38062df800e92ff2d8c45148e188d2044423642598402002c51a8317053e23840cd852904b238041d4800f0b6e25fc11b4e018a52066c234854509b216dc00748e1801628d418b88e109b229ba6ffc39d09b211a26fec53f006700cc1c84dfb9a920a9a6fcc0b9028628526fbc6a30c7e37d633b84150cf137ce44686a9112137c640a86a9101937be46b86a9119d37b64a787df149e0a9a6f5c0c110c537a619785bd0c8619ea51ac31701e2193c44b8a349bcf0d4c17e4c3589aa30d26f2c06d0469378e0578a309bc30ebc3eb4ddf835a353a6eec18f10c51f6610587d89bb703c40924dd983e21b1a6ebc3c71319375639581de9ba7149c5044dd182ea06ca3ecc64d0fb1373e0ff822e9b9b193c0788300965b165c5964dcb9a5a19626e4c6d30eb6224a6e3c4b30cbd371625389c484ab0b4c0bf825506c5194660c83f107de19426e1c18d030a1b1a38ac71502a137060a183689a0b03c409348df81e2237a67cc8250a7d2e0e38284c50ce926de22989b68ddb302437649db84f2276a028c2db00a12d961918cf890f3109443c49af883e2d923aac619135d0e1e3aa83868847108c5c14ce38c22338a13fc2db04fd31de1918d04950b212463b48e1853e2382538ca71150936fe16f86249abb15dc6ae4ac384ca2b0a59cc5b7167136a61408da8809f160c027463785be3562252c63709492f7e2928bde93030c8c4c04c7d819a31f25afc88516bd2d4e45a8b52969324645a44d578c9a355a59cc19b167136f618b8c21025136be1b58373067a053c3654c53924200346d74769889a113c366876882ef05dc0e747698ed21ddc1da8c529b7715b413a81d89b731ca41524db7874611b26dac5b90ced36ce4b9865e9b6312fc265800e9b5f248400787b088930b7c55d440985ca27dc57587b0844f11a428a84090891088e2298926843f019401980290446087c11383010146106c08580f4811f024404785ee98a30c8c628428594e21f1a028c9190b06020414280509b5b16f411c4b3b850a2cea6d5c0cb0f8d369e1a88da69b53068459d4da785360b4a538c58314e1369622a89429b47160c29f4a5d8746160c52e4cd38aee334a6d0c5b50ced084e358862283d3084c1194055813201540f44d9f853607141ae82d299c711a4671846a9b3b066c0d787ba916f0cec45b4d9b864e137433e4a25944a2eb26ccc64b06be1a6a6bfc3131afd16462e381f30b21365e01581e29b2b0d7c51c4d938bea195a6c8c0cf0f99362e53283af1b16149c26c84c7001935fe6bf8656850f079404c82869b1f07141b082d29b1b0a0402581a103d52a4e14e8a929b172994065861108dd362614087929b0f16741834d8580ce04926c1c5ad14b5174e30c83430ba61a1a6c0c5a30bdd013e02781a903d5)) (q (ReplayFast.packedGroup 6 0x348e2b98b61110a0aa46918d2d1c4e1d0c36986d50fc6296c2d18ba70302335a713c5fb1b73378c1534d2d8bea17ec25184cf099612fc32c87e90e8e0a94153897d030202e441d8ba70b6e212a691c3650cfe0aa4688c6530d72187a5b0cb61110a011415485f508f6242c40588e304ea15c46448181174e168c6968a5a96c3221430c8d10910b075430c8885122623ac407892d12062d841f0892496c3114c5408d2310a1221601f81d5110a0aa42fd8a4d11f6201c46c8a81108e0f8447f84cf146202bc06582a70f3e1b4c3ad87e3187e296c45e85ad04b222021f0c2a90bea17ec5b486d30eb61f8c1f04a4d8af218942b2c2cb007e0edc53185790aca158c2cc852d072e0034488c3a1087e0f2a154c1d50c3219fc2fd8911149a24ec4988937150221545b0882b055236e436989070eb630fc6adc8bd19cf0edc6ad482b815e02fc4154b61927609d433f81810312223c5c385250ae62e9c2d185b70b7e310c5c584f508ae0edc46f8907059622f42b88561187e17146734a4d9222075430c8a4d16c224b43578dc7154e240c6dc8a8103122144445832f0b7a19f26f5cc3f1179371e05780bf12392d860ea8b611a42352c49180bf170e2e8c29285730a8624040c08db98bf60aa43948cd696c307545b08d4b174a35ae23d890096c307545b08d4b8d5e274a5b0c92308a628c4057803100220a7429686170c8a2d8445c4a4d9222075430c892f126a29344938223136e11a40188d478f8e0a7429686170c82349632183a91691333e4db8031076e0e743e38a6316920a742968cce949b24442fd8b690da61d6c0e8836505420ba45408c3f187a214c45e833b0c8a0a6c18d82ff181a0b4c3e18cbc922318644888a4d127624dc5408855099e24a45c38ba317e9293626684d50c3229345408852949b1abc30f8d25150229344234d2593a6344623d8924991317ec6dc81de9223075449889111502213c26d8d62950317ec05c8d11133524460ea892f0c3224b4442cba51201075630c867f09fe11f423c8c7312222a0423c847d09fe186433f8c8903aa22142298d24910b0fcc26288849a4b351c26d89371a4a241a0eac14d0bf602e46a582a70e8a1b4c381875b06e6075406f4d4b829a09d448c4d4790a2211c692c3b71769322630c847d15020534229846b128602bc481890717ae22f414d8645168d31ce49a8223124e24141db8809131a2ed424c848f16d7185c234846b006232ca540c47908fa17d4540891711de20441118927120a34b45b54a8188f211f430c85f51502244c475880f124a240c6968be788a62dae3de84a312852a0632984ff133b0d9433f89218d72274a48eca31124924662fd891597ce0dca488c925174a23fa486c9351502241246ec3a308e1232e49a8223124e24144048c88916b3034443489d924e214c26d893a910b24a442a84d9098e310a434c4db098a135c425482b946224a22d9c5b30bd520262968611076e26345da848f19c51f4e72583708d0b053c32ac27906e5139e21b856b095e1952216c2710b5a32b2215c48911d100fe01f8869123210a616f88b2883b16ac6e343ed8b56197a1f5c0c900d6049a1f1c5ab0976197a1e8c5ad0cad01fe6f582ac80fb351c0df403f807e2462023cdc310c602dc153403f808e00fc0e8842900fe01f4215898d121a20ac1e889211c4e244435786b5123a232c144827509ce24542b685cb173232b445e85a30b5a221472087d287a31aa423c8910816b191433d404787a22274023891d007e02d446586ab12420f8c1f583ed10961ad448884b50f7a1fa43a387dd12ce18b4214842b09ce24542b685cb0c32263448680c314e625c430288bd0aa603060da8e02816b0f4444e83e307d60fb44258047123a00fc46e8809083a09d4060842d12421aa448884b502920dcc4d987590b4a16ac3ef8ded116202d46e18772885b10b436983d1113a03040c684e7122a15b413a83e307d60fb44258047123a2374404841d0b9632b42d285ab1056266c05c8759054e1f7c4318d4a885b0f8c1f583ed10961d6c4ce40c187a2227413a83e307d60fb472340479c9200fc35888cb07c60fac1f6884b0d5e24440a4827506e61d743c286a3124210a4215856d0b962e642f588bd0b4619140238885063219ec4c684e0808f00fc35789110ada1ac446583d1113a052413a83730eba1e1435189210b9617c421d8d15101210740c48119142a37e45568ba101821b7402343d1807e0fac1f683e30d0a232c13a842d09ce24541e8891d065a1abc35183151096244449088b502920dbe1a0836f17590f4627389150ada10b434288cb04ea00fc1f583ed07c60f441898311109622142d6899d0eb21d743ef87850cbe17ac25a85cb12221aa449048fd833a06c41ca43d1916a139c48a8685119609d401f83d112221aa45cc892087a318cc27389150ada1a1446581d116d6221464c843711fa15fc1e8882b191624325b5c42d0d0a232c1f583ed07c60ca44258ae50fd21d844cec99b105510b616c8295172e10b415e46858d0a0c747194685807e1aac49086b1123a1ad448883eb07da0f8c442826d0b5a1a1418f884b096a197c3f2878509ce2e7c48a879d8ad22672342c2e3172e307c216c02f1aaa1e721e0c181155900fe01f89c1113900fe01f8b9d11950c0e45680b11b8500fe46e8809083a) (ReplayFast.packedGroup 6 0x392663c8c111a65391e03e8e33127e235c43a891f102a17d41758e471212011413a85711a3a32243f4818116c2195a723c07d0c3a293449981d51c8311e44954e3380fa235c43a8c0f13d20cbc71988569c6f11ec4954e3380fa2a0443a4c0f842a01f42fd86af1266053413a8a8106e6215c3ac832f181e253c26d8b691255389e036822f082e00bc09444418b7e351a1d0c04d074211041e94e1181960eac2384d47835e0eb42a3423d807e2c2c11e4565807e2c6411ec00d183101f62b28619126a01f443881c7047a351c2eec91100a908f62b2807d10e2186449a8d471222241423d85650bba24ec03e887105b6234c6a3881111de245c2fa85fb124e088c71382a70e7a1b4c70887490eb61f8c45e8e3118261ef452d83410296100417682ef06d6162c244823d1389389e05780b9137a214a708c29b1276186449a86d30fc61ef42518dc708d1351e2b2892f08f215942ee8619126a01f443881c71a8e249c70887e90e8e17ec152818114d20152708c223124e186449a81c712761ef4251894300a937ae4a78dcb8fbe34aa6a3c565125e186449a807d10e219fc23c8d47124d371e29283a90c2e19343278b489a8f24bc23e89050afa07522eec5dd0aca01f44388619126a351c6aec91112c501562bb80549223071c2be83b714c6158c295852d169224443e34d478bba159456545dd8aca186449a8927044617742668469199e351a696c31b1c2117762b2892f0aca249c33f86190ca611f42ee4ccf88d200c42354afd807e2bf2639c0af017228cc4294a71898a135c5a440558a4a35745388054943f09c42cdca1f16d1159603e86190e8201f42b2863710d6166c5268bd08b3701f42b286370af72ffc43545658af6186403e84530cfe15941dd859b10de0ee416f898d0c46123c2868bb48b3715ec251807d0bea17ec31b8c73099a133c439859b107131ce31b867f0c3201f42b2807d10b915ee30c807d0af61d02552c97314b515ee2bd807d1462114c2348031015e17ec2b986250c3e36fc35788730a4a2ea415386d30fc6296c2d185ad174e2164465c19b072515ee30c807d0af61d0242ec47d10d9202618c80b48af715cc03e8a3108a611a401880af0cfe189430f8dbf05ba1ae442f886d0a4a05345eb885d1966268a2b2c8cb0af620243128dbf0aca2192465c86f0892240a404c57b0c4a36fc0ea88648e8310a4437457b8af615e4432468b8932185a2eec93b08b2088c49a890518e613346678468855317ec113c7410549075640483b7175101f603e84a30bba22f40ea8619044e24d415485fb14161fa43a38971054a02e40c0885314d2133c2f1c9050a7b11f4497407d844e0aa422c82230bba22f40ea88cb125e12f436987e30e861b543a2876d0e7a269423580af1a420ea41d78399128624140228619126a149440889170bea17ec2b886570b5a2234552853d0bc60ecc1e18dcb00f9178e5318b4919661f1c0e58b2a80fb15c421784390bc6179c28a816503ba13a43458349068e01f2552c5a30ae214942a081811912076c2f381b5154a0f0a465c2270552116411189430e0711f448241d5844e0aa422c86190cfe24ec0ea84cd125e11f463941d5844e186449a81d511a60aa4465892f07c21acc02285711a420ea438185390cea263e32086431691232e27f8619044e24d429282a908b2088c0ea88d3119615a42ba8905008a263c19285bd181a1f0c3218b4907521e542378a451a4b00bc3e348cb8c32089c49a81d511a60aa422c867f119601142b887038e06263e446818904da3222381c3250b7a30343e18d251439177630c8227126a14941548459044617d42fd829b0c2e1914326864f12762d2453784a309b21c0a2cdc0b914a9089e0ea8619131e234429285730c4a2ea41db898f03aa231c022861911a20aa42b9862508a6149433f85711a5a371c16582c70ac2185c2cd85dd00f6089c26584bf16e5089e22985fb1462089c0578dcb826e262a6e3c9d30a4a15cc22984f50a1a28c423480af00620ea46598b730c2e1654326859b174e22ac2b0818112e206d43a186d503b534b60ea898f1a47231c64ac47d119d263e30c8ad505ba2e1c4968885971a11f448142a98c320aa4442898f124a0b7423c8c9496c3168c5d3498f8552221448ec2dd170d237e16e8624910b0aa40ea861911a223343c788cf149a2f6a3cbc45711bd1e3e23c88cc88ff11ec5a742a9924e2b2c154893b0c3211ec1f0c935120a24341db85750396298c3e38bf1074e287213ec03f04f90aa62fd8b690da61f8c52d85a30c3224d423d8905121a15d40e587c70b5a0e9c44681af0a8d0756442891711de20440ea83e1124d07560ea8885125e0aa42fa85fb08fe128c26787038cb2214c3f480b9131d11fe22982a9097a1b4c3f1847f0f7912f62fd878e88ff221422982a914b61004381847f09791c0e22980451286241225ec5fb054e1d1438180df0da61d6c63482630e7a1d2444281d508b207441b282a105d2186449a8811122e04f40a186cf0f2e12f4240848908a617d42fd85251a420ebc1d487c716920a740e5861705a6193419d82ef1179221601f81d50c3217ec44283bb16c21164691892d0772114c5318d2d1b8e247469082a700620ea41c886d3196614a4007875b0c2e19346f54d2d8c32348c40788eb12260aa42fa84a31b95)))) (q (q (q (ReplayFast.packedGroup 6 0x347443a893f12122ddc022857112ba15346078d7a95533994554893e9ccb1a8c35489309a3b15fc181862498af24ac351892886070b7c181457b84e22f122a6c18904d23222181c3030a9a0b74466857b154e11ec68e43038af61534181886b17472a9c5e843038af6187c2a68ba30ae6315c55383b90ca617d42fd8275060639945b486d30eb61f8c1b98659026e128c23d8c9b120139964918d2989f211d43068d289cc701b4269841a98af15ec2a68ba318ae11ec23e8929124618fc6944e619252221c426863f1c670cbc4f44c578af62a9c2a68ba311fe241c31f84791a5224022a6cc570a9a114c2bd8ba3154e0ee468e847509f2153423e8be29bd7135c5b94d1d85ba231a62bc57b13a52f8e16e88ce90bb128c238454d85be15323dbc4cf168915362bd861f0ad21edc5d18aa713a60ee4229847509f22ee43ac87250f8203a442e886481d301f42fc85fb04ea20ac40688e7121e24044968045191206340c2837306d631a40ee813d048e29d42a68d3311da17c42f5873d01621bcc1fc85a501d227125dcc5f50bf637aa51ec7430da61e143ad85f117c60daa101c203147a0772415c2750bf605345e289190eb2253c15380b11c651ede16f8d1d0af62e8c2fd8bb9054e0a9405780b90f6e24c442a84cf10551ede0c087b70c3d2ee6369875b1a3a15ec5d18bb910e624c413a8a8106e6215409b84cf19352ee6369875b0e861e1431f861f0ad2315c1b9836b0676337c2e285eb0b4619d44aa84db1771315e704827504e2315c4aa4e5f8c7e0cbc4dd4d478946142a68ec57b174601f42fd8d1d054e0a9405780b9030215ec5d18d470afe343c3dbc63f1cb2136c43485b51cba149c46d8545053a0ebc3db4e5d8c2211842a24e5988e2392629c86749a8f15ec30f4d1d829a1d1436986d70f4a1d6c1b9836d04ea09c413382df0676053443988610ff6216431f85bd13d21a7433a8b8306320cbc27484a309ae22f441c850b17f20cfc05c80ff01ce161c4d7457b85be15ea2cdc4a3146115ee5d186a90c3a1aac3518d1d0af6166a181c3031a8d166e03e878f1bdd15ee2cd857a9a8f11e4435459b8bea17ec181880d11ce243c49189311c122da453986d3109e1d6c3f18c69187a0dcc32b8659128a318419d812d0b4616b425489c51112304445e829b0c9628d458d8317060230640788d4700190c0e2fa85fb029a166c23c82751216202c4718a79178a24642d28759129e1f7c18182a68b3724a413a859a9a3b18745d186ab00fa17ec68e8def1c920a9c15280af030232c46e44e4997461aac35188d50bea01f46f7861d0da61f8c32b86590b46128c4ef8dc988fa231a68ecba30d52347443686a310e618742fd8dc9054e0a940578181196234aa6e4c5f50da61f8c32b86590b46128c4ef8d2b88fa219268ecba30d521874351807d0bea17ec6e4880d11ce243c4988e091cb20a9c15280af017a06040c28cb1120201142b88d2b0fba1fa43a487611a3a31a47244d2b8bf60a940c085f51a56195c3088e5b8b46150272cc5f50e861b4c36a87e30cae19642d184a313be240466b81810a8e15041d78e538a5200426e4cba30c3a1a8c2fd8dc9054e0a9405780b1030232c46878e3388fa17d447d880711b2370c13a8a79178a16943ac87df1159343e23e8906974701f42fd8ba3112238cc16f8875031225f43a186d505ba235c1348d0f03be0114728caa7121138ce16f807d174622442fa85fb10ea0b740c4897d11ae1b4c13487e31232053449986af07a224fa5d1c2df05ba01f443a8ba31ca638cc4e98e5100fa187c2b4860d0c1e182c46b8aa712120ee472a804514c609d442b82cb1912133c0c08ccf08d21ec41d4800f1caf167c0bf4e539746182c03e88d710ea247c47b88150bea17ec30e895d127e394c72a827510ae395c4958b690e861b4c36a875b0fc631a41b98c3d0cae19644a28c61027a168c25489c50a821dcc12381811b76186a72bc60d0c1617d42fd84cf137a333c05782a70f621b4c0cd87e313121502729c07d12ba1ae25d1c07d10ea2e8c72988571cab01f454088d69ca701f4719861f1c963946495807d1c9f2a9c70c4e4b899e114c723cd21199e32cc29986169c6701f44998e15954e2b3a5d1c07d11ae21d45d18a8110ad2e8e03e8e3310ea2e8c03e89390c3a24fc46b86b91c8e22f470a8909077238dc53184cf08a6348416383a911b6314a70ac07d04ea38a470a892b029602fc5e94e4780fa15b413a891f102a17d4175829b0fa228d404181551c2a24240228d1d19121fa40c086570cb2168c25185471b7a00c460c4e1580fa09d427f891f11ee20542fa85fb077638a44958b690e861b4c3c2875b0fc630f41b98659128a318409684a9138a1dc470a8ac29c53133c06d403f807e38a2711c03f1c45380601f8e009b6300fc6d84c51807e314251ac03f1469096601f82589aa700fc6a94d8b807e362a13fc03f04fd2d9601f8b6498ef00fc63b497b807e25ea006c03f00192c5601f8b14801f00fc0074aff807e2bfa04ec03f01392be601f8af8938f00fc4e34a8d807e2a324bcc03f12f11f4601f87d0945f00fc5174081807e02024a4c03f12912e8e03e8e33127e235c43a891f11ee20542fa85fb1c8e22f413a8ba3121201142b88c89030206340c28ba70b46364c54f87dd0fd210e43a487610e8e) (ReplayFast.packedGroup 6 0x209c21b8a9f0b5616945dc82a7015e17342fbc47710591736229898d08da13ec1d78cb31ce915562b6827500fa1fdc41188290bee17d41dd8a55105a12bc32c87dd0fd2259c3b08747187a0dcc3428c27025a1d9437483b5048e17342aa4a558bea17ec22989430746295251ec07d103220bc03e86a3154e209c31f867f0bf6336451e82a712fa02bc40d85bd13d20cbc40b8d5f08a62e0c23682c7174b236c1d44a6180fa20842b982a9144601f440c883500fa20bc3fb8823105217d42fd8275174a209c21b8571153e168c2d285ab174e2ee45304a3d84ea10dc2b88a3c984f17ec15382a5004202dc6364bb984ea17d43a186d30f0a1d6c3f18b89187a1a141b98659049204b46e24961828225825d4ccab0cad2e2613a8d14855301f4154883300fa18dc2f142a980fa0aa44194a4d8e92294a48cc4d104790c0e1a088bc85eb05245eb42a997122ea417a807d103220dc41085e3106a293441389d300fa1fdc41188290c3a09d42b88303105a0aa40c08ba70b46296c65687e90d021d8461e42a984ea17ec15482a51232322425484b70da6022c3ad87e3187a098c4a28c26860701f4292827508a62ee43ac8c3f187a207c340829b195a185c2d1864f0c9a0c0a5d4c2f500fa352c2f142f580fa178c4e982f5171301f45abcb870bc720dc30c883085eb1ae403e88370c3220c417a882d105e2e945c442f580fa20dc30c88310c3a114c2928ba905ea359430b86410c861984181c3a914390bd666783af0cda2872142c3a1169103a60e38a93050a015203ecb570bc60bd4074807d127a1ab418184f906b20b6c34e869f0c1e191c6c785da96af17ec07485e3060601f449e88d31b4624ec5ab892716d21b4c3f1875b0e7a1d2405f881111de245c17a85f518c229cc6c9865910a6168c2d684a9111a36c40d188bd0c9636243e84db18bea17ec63c8d93128a23a45e9836b02960cf44e24b5788b2392c5ab4da381d20c0c2f1807d127a13e417a82a10bf217ec31f86a5022a2ccc51c892706c202fc5b487450f16176c2da8527141e128c23d845f120a0e646d14b338c7e1a9434c4443897e110a181c30301d22ccc49382f50bc603a46ae4b338bc60bd4074857708a613e44c6852514ca2ccc1c986470c9236c420b4e838baa2d22740c5b9169139fe3528c349ac7358c480427f864e09fa73ec5c1169139ee2da85449cf3131c5a44e75875239ce32388da99a715dc2928a6519a537fe26b8e7099a7185c0e38d6519a5315665989af8c2e14a41c844f389e626bc285456581e21592599c5770a4a299472d8616938f0c6c180497988a637fa3b7c4d70d2f13146294443899636c400683931319105e1d48d2085eb0bd42f183030d5a03a462a86470c922d2420b869706b6271c4bc84430a35105e73982f50bc60c0c73c80bf18aa192c45e89710da61f8c32380e90c922d24306860f0d5a17d459984f90d3e39d4251840b0cba146c2ed85ad0ede096c12b888d05a60ddc20b4e7588ea144c21f83b896670bd42f1830318aa191c074864916921ab427c869f0bb225e4599840b0a352cce35684f90d3e17644bc8e75166539e6074892718aa191c3248e7796920ea42658d209ce7178c73982f49ceb110c0404c558d5a31525b5c4cd08a62daa739c0e900fa24f449d86ad0c7e3152738c00d001e0042737c3910a8539b600681b287530ebc1d4800f072139ae2298e549c23135c2dd8a0e930326043e84dc18a52185a561c7c715031364708461b8cf237d42628b48822b1a9431f84f908a613344db8ccf0cf2045428b44bd899a036a17ac5e3060603a443888d305ea24ec25e84f90bf62da436987e30eb61d0c3c280e9102223bc48b807d0bea09d46308c3d128a31a432c8373025a128c2548137138a1dcc28a842f1586186a25ec0e911a60bd449d88710bc612f41814a01804e034225ec0e9124e204448b807d1502214c72584cf120a2d5c02285710a92088c25e861b14012d5e1dc82231a85280613a87430da61b543ad81dd187a31a41b9812d048e1b2a1f0cb5711190bd62f183030d4a18fc07488d310e217ec17a892716d21b4c3ad847b09f228e434c833b04ba0f8413a85db1b8216d442984d50ce90f862a483e085eb1a9431f85f50bf613344aa867917e216f46b384f70842223419d80e105ea25f450088bc8bc7178c0748e69925e399623c89269cab192c14d86168bc7178c074892f127639543814e5b853a1f1a72ac0e91c9711642fa85fb0746088c4a18a5588da128c0578a548bc7392c07485e2859f0b3c30b4e4b860618fc0748453074631fe4a1846d09ae13145a48bf10a4e236c2a2829d18fd0c0e03e893d01d30c0c07486229a7f34fc5024e379212161443a4def8e0a26ea68ec92309aa2132607c4c9169515362a68dee81d303a418188b2905711e4554454d8d6a1aac49942038a4a15cc0c08e5a81d301f468e8c0f1056080c35586a91bde21b448080e908f6275a074c9010ae20c0c312857308a62ee43ac87250f8203a2101c82b181e3474181807d10ea24cc48486b5008a235c72a885704ea15c42a68df31c6e21d46448181099e18945c383b91c96114c6908a630c16183c5dc8ccf07521c943d8820318a520ae73286ab181e34746e4882b1a55399e1d78cb29ccb347403e8ace981f347403e8aa9181e1a8c6874c0f80fa)) (q (ReplayFast.packedGroup 6 0x6042de8ed291db0cec1a080ad0c8a0a6c18080e106860d1405f888904e225844278bbb1bf2287c1b98187031e0a443ac88ed0e1a016407e4961911209c419d8341015a191414d82ff03da0d0c05f880d11ce243c07c847b12021124436818917920ab40a580dd0e862e844b086d50e4200040c581d70ada06fa366cb691bba29da252c03f105e20344878e690962129445c8b3d198618e4146873d029604f43a489a505de301c344848b181512c65dd836d0eae1d644d2894f16d229dc300818116c624b431b886d0312286444444a5817e11ec48086cd111212c4369875b094912c63228ee314ee060425884c91bd11b365098565889221b2252c6451dc628d43e8844900ce1292258ca351ce22a2403583f0894b38241b88137094a39c476483f0894b13246ed42078c8a3b8c51a829b0aca271a01fc4791cd21b341a080ad007e0c6418d881b102e357c0a48bc91dbd00fe1a080ad0536191419d87f7104620a418080e1007e2c6410388171abe052425880ff0e1e1c3436987591d363b7a103c6451dc603c4744403f868202b4322829b06760c04070881b007e205c6af8149096203fc386875904e20dca01fc81b068202b401f80698852206201fc64505360cec18080f101f2038417f81ed0fee208c41482a1094a004c06280d70f9a2f241058207026e00fc7448069010112960c4827112c21a143ab8759094a1ccc4a78219084e0a942d38c3092c306241388343068a2e84431897d0e861cdc10b84270dcd1b367638e690d9a258440f42f59abe0bd24b0ca511dba25844b8873d134a3ba24b0c7f7104620a406280b712c21fd47744961851a2582774c6391dd13b760c088191d5a16f45d3883094a318e44af8e970e7a20644d28ee88d9b1fdc41188291dba205c6af8149096230a43ab8759134a1c344a7878702060ab4153801f0c02181c147829114a21a1c22f86cd09d617241ff87769dbb3b74763ce6910363b1c775881e9dd32d8c7744eeb9d2a20641388b991dd318dc4184ec79d8e39a276fc81905be1d92763c2eb103611dc4138ec703123b7a763c9410eb2253c3ab89a50fee208c41482a50c0229445b184eb10623b1c773c63710313b9629385409dc71374770c5c10cf53b7e22488189dbb28d476487cc9db7071c4cf4e699cd220ca76ccdc31daf218c1524ed58e1203ba769c57f0a8e15041d38c4c95af0e8c56b88fd08d909ce3b0874706e635041394d379a6e1ef2768c63917de2e643fa827904ce1d843a3874b06da0a9c63c8ed09cf7149c73d4ed181861c526e5c7471b9525863b087470e962582767cabb108d258631c8e3112c2257a0f3c1a103cd3b36431818705493436518846d07460ee4686898c98b3184455383a30afe292c33684709503185462c82be84b3096418b86150c1a11541ca82ff150208140064eb988e202bc50a47d38afe292a378c149096a25ba2fec3a70a8d13b62e58eb88847172c13a84ed06e21f4c3ab8437087610cc4b389a50de217f42114bcb84ea172c5e583709d970cb419788769d93191418d8c0d0992137403581af15120032023c62d095e19643f4876104c61d1c3658047014d3b1e13a8b5914262db408c8759018a0a3c43185cf0b921ccc762c72f0ee607ec2134dff898a37fa4b7c96f0f7938fe14b8e3e9d87024438a4ec1852e268a75fc5bd19113af651a87c698b306c462c4d2f9a5e1ba275dc971118228d4722889098df30446374eb992ce26942a985fd17ed0bce0e18a930a520954179817e8aab160c1e785551901396626d88f11cb13ade00683b09d6b12e474f87e90f792ba657485588b43149c2d04eb3862206ac758c1990ca13abe62f8b969d5b09d45cc4deb898a37aa755cae31d531fa474fc7610e8e3a6a509c18914262d6274dce9f1a833a6c1488d409d3f098c74e836d1d3e0dca707c4b51bd9058e0b181f88ba70c5415d427384e61b2a2e8c193162a078a211c6870ba61744211473b8a42174439d8e0e991319146444ea784d20dac3ab8759134a253c528897c84a70a6c17f82d302ef094c0bb4ea581161c52751c26906e53a861978dee9d3f09cc5d04e9d8276051c3654e9b9b8601fa74cc319181901fe03f82a492c325841b54e97987e279c4af4bc984d22f2274ac1891d29029e31684af0cb21fa43a387dd134a0a9415680a7051e031436186c70dd22e842768aee9d2b257c4f38c229d2706540d287c695bb0b6456e4d2593ee0af469282ba944314b45104e91819a28ca747c0cf18313a3626b8e889d170c944f4406980d204a2744c00d001e1f32743c6470c92003a742c0310a89159e29685669ceb16dc2a242a9895e282a03ec07d055220ca2d7c5af00ba0872725c64909f61a826e2c3af0bc706bc2a242a98552178c5ce4db18a3624761e383b88bc70aa403e86ab123a178a6d1c93f0c3224da48ec91d055136260d481970f8d352e2df85b7169134a65f88c5a99bf131c1d44c89863219da636c8890b7239c2613c63f19bd0aa603e82a910652ee62658b4894c3022c0ee4a558c8e19241d44a3d8a8a16fc2db8b49097e297a510c1cb0ac50aa621482a88ecb11dc55d88268aab070c51042a9855215542e6c5cd0d522a9c31183b91a51173635489d28aab0aa403e8a61104228f403e8819105e20d403e88310ada09d43fb8823105217d42fd85550772) (ReplayFast.packedGroup 6 0x11c45085cf126221e44368ddb125d173e3b2892f0eca21e4436867f06ca116402388a105ca20bc4e386d90b9e03e414a81a705e6318c64746d995d62224487834106860d1445c8315062624c44278bbb0c5a12e405d86590fd21d8436c871306e6040c137805b01be11ec36d4aeb862239a41a088b8938f1d9433f836508b22bac4e3893095d737a43b2887910da19fc1b28459008e228441785cf15d624ba43cc765125e1d941b2867f105e116402388a119063874734888903a23a9c498832d109e057c05d88789d4f19fc1b28459008e1d94450882f19063874734888904d2173c6bfc36b0eb21f7c2d68d7e9d37052c3744e6986560ca42e789309c3b1d94497867f06ca11643b28c83138e24c43168e1f0eca19fc1b28459138e24c44178c830b9e03e402388a11c3a1d94444867f06ca116402388a103322e5a70fcb590eb21f7c1e84a43833a290a70ecc63143d320e1b2867f0eca20bc22c804711420d0445c8de9062a0c4418989311112213c5dd862d190537a633f836508b2011c3b288a1068222e414b833b1bba24ba641c2690972320a6eec2d9172e287c169802f02de00426bcc871153622322e9c2970ba530965b8885294232234508885294a30ca415d82bd005e3ac2516c311035a0aea3b2c67f06ca11645f58047145a11e452882e50ec92c560cc87a894a32fac02389c7145a20d440c84af14a20cec1a080ad052a0b6416987bd0fd21d8458a881702920dcc134881b06222aca58ac313143e2e5c0b78c2494a3271c41a84af008e2fac51686f1102e2c5416c86f114a2205a58ac83506521ef440d87df0eb22d62528c2950576287c0ce8c24945b11e440e4a11946a2dc24e3ca2d14a22c546bc89c701f2057c6148a111bb72a6c31b8889125a09c45cc80ad062a069c5cb4c2986760d0405682950c8a0c546144a11817603e4508887981f22acc18a88b90c72050c436826906d21d643868757134a20344738653161e1a1c251896d191a040c073805900ba21e2559ca1f15662e5a508c2d9052a22241958a111566287a575ce1f15d600424e3cb1514a2376c6bc44dd89ba271a6edc84f065a287c5cb819d18c535e658a892e9a630a5416b89f718c60af2678c02701a5330e14a8e93057d30a617f8bcb943e2e5c017817118312e5600a86e696db0a545b6496d86e625b407f4a9b852a2a6a5b6c2d71a492c5623c8a2c951318dc451479789921e5a528ca2d008e2eaa516c047106620bc40e847717e6209a50fc29505b20af250ccaa7104d011e0238e1c93bb16ac43c4247848e154a4e3c5bb0cf525863228a2c816b2e840418080808f011c73480b5105a248c494862d1216238c40586b912c225bc13a818d178a29e43ac85a5129e1f7c4568d311b852586316890b11c6202c4b0827512df2a644354961978a29e43ac85a5129e1f7c69a88ac916b373473845cf909e2eec103c4b912dd029e316873d0da626943ad87e30d0e0db41318c6914b61ef409e86e9080216242548770808f02d47348207068a0d0c05380470d7224c454c880d11ce243c4368e09096308240c2818d084e296c3f487610e8e31a46994427817e16ac2d284230eb231a469989c50da612a43f187bc8847253c6f682a7095230c2104c62d017e29dc50a86d302961f8c3de8c61128a33c2053ce69016a081c1a2834308f2011e35c882910461fdc4178835095e1ef43f487611532206434280a7031a011a103c0b51cd2081c23c82070d7224c410482f5953221b2104cc3d13561d642e5894f0fbe24b4101ca770406296a103c82f106a18b425787bd0fba1fa44d2876116c630f47738830816b00fc491882d1cd202d410380ad04120bd44264209924620b40a68e310eae26945f7832f0b9e221a103c3190636221c6bc884d1bf2062408cc42910d502d601f89231cd202d4426811905ea02b208cc84d02be248c416814d0c8a046419d829b060203841038215165e1c44104886b05be2aec47289dd01ea2c54025806501460f9c22342098172266c3ac870d01fe128c45a42078c8a0a6c18080e105fe02e40a688870af62f243ac886b0e1a0b7c07f8d9f1526128c3e1820e8233213405c814d18521d644a782ad02320824435884d18521d644a78757134a18dc10382a68413242c471880b172a24941048bca8233213405c814d110e35e45e4886b109a30a43ac894f0c6e0a9c49285cb13a902d605a803f124620b40a68e69023202b47188757134a2fbc49284230c6e21aa211c923029a38c43ab89a517de24945ca8e96823300fc08c80b4841315b42114119946a3b2447240b5807e248c4168e69110e35e408c833b06820d141a180ad0536191418082ff01e212c40f689230af61d6439980f9029a242c4058189179238b42138217017a168c37380b5010613744ee82091695046601f88871af239a408c80ad1732173e49286371d2a21aa08cc2eb007e20b44918e69023212c6435847d089223fa103c60116c6249208cc887124615ec3ac894f0e6635e448588e31016062408c85c90b9e2db47538d35051e13ac762403f9cd200fc10384b1105d03b6226844f01d912c64b08319065e22e41a084b092c302fc44484a5015a0c6c5dd8bc911db10a443644a5967a0d04369875b1281081e01f882f1cd2129419d8341015a23b4103884f08f624042248e091bf2))) (q (q (ReplayFast.packedGroup 6 0xd04056834506860cec1508ea704ea19fc14d83870fd2360c4a28a5b1bb6168c5d38181035e066c50a814b150a2c6c1c98b8a870f14942b98341015a0d141a1833b0c5a3a9c3b0874718d22da453b828f052206040c4818d174e150c20886c50b6e1bd451a83171b9a00341c346f58ff2210c69946c590fa1ff425846838fd21cac06e81dc891b0234246839a8cb7168c0e7448d8116123404645e18082037a246c34506862e1c16c848d0b4616b45d38d9d1bb5123633f862d068202b45c382d90a4a15cc13a86570fd21d841b9848d0ae2339c44c448d8c5a195c3f4872b195a171406e8acd0ac1022e4148819011a022c1cdc2750c5a0dac3ab87590eb626943ef87270d0e296c2e285a30bc2073e2b9852518922e9a045c7f7011503ae4a787df054a2514618408b868202b41a2834304ea18b404685cf09fe073c4118eb5102e03ac25b85ab18c226cc3f487e50fce1c540458091010e1cac3c286f5011e2a7c1cd85c50ad2209c292848d0ac206d40eb40eb868202b433f80eb0ae2339c413448d8a4a06040c4854310360e9c51a87cc84c719643f487e30e8e1e2415682a70302181c2a1839908bd03ae41185490ef6031405b80eb0952196c4a787df128a3b643b940eb8b9e13fc1318eb5068a0d0413a862d0cb21f743f487df0ec21cac32d8eb106e61134341808b091a059436280ea8ef7173c27f882304c609d431685490ef612a432d894f16b20634156465b8b9e13fc131834304ea1d64392865b1d620dcc2e4808b0ee2059460a477b8cb237b43f487590e8e0dcc156809103022d8454f47638b5626ca32dc7590e4a29841b942639d6a18b413187590fbe19644a284a91875073e0e782d91039073e5c3808d839e0234439881311e6246c49b82d9114e0e2c41a45b3808a07721c5c5cb04ea0e2c1b589d519f90e2e05f85cb0ada09d41a18345086a2e8422787430f0a17ac2f883f90ef60e2a227cb3f16d110d60a58c69008233a21c5c5cf09fe09d42b685cb017e0d0c1a2838b030a06340c48ba10dd21d8c6e188631a66113c39e8743130a1e1429085b287170ab44a7838a811b073c2e784ff0c5a02343fd886110ce21bc2e582d910b6206405f801916c61fd43f787610e8e1f7c6f6836b06da2cf40fbcc610952099c09e81f6803318b41a18345003209e45d086cf0f4208244748a5b0fba2694211c4ef17ed07de47482790dd2278c13889db0ee21f743f485210df21d1c0fb828f16d1082605f84a908462c8200cc345068602fc2e5862d00320f6425b85ab1bda196c3f7843518162fda00cc3450686082405f8a4902960dcc3ac875b16b21c0400c80de94930d141a182090b9618b45d086cf0f06108c61d85a5128a32b43f2856b0f0a26b621e85ee884702fc25486590fd21f8c3a3878916d229240128862814f0dcc50a8759031a108a046c62d039e0b64046880f122623ac4518831017e12c405389ab187a29dc2e48759031a1f7c6308422896309d41a18345096102360e782d904ea2e6404680ac884f15b413a8dbb03be06e421347ab83fe0a22213c041008a31121c5c7250f822e040ef85f100823112046c62d04ea15b41c7838b01190e3e60489ad18390e2e13a856d0b9632b42d5862d13220d141a188490b9e13fc213838b071e271c3d587b50ec211ec6348c44909300ec01b803915d20772213c62d13220d141a182750ada172c656842704ea15b42e58cad0c5a26441a18345109210b46ed85ab0b4a168c76287590eba1f7c3c286590be212a461d80830296010421c87d1155a226430581810afe1502762c5cb0ada09d4656862d13220d0c1a285ab0b4a173c27f8c6918761b3c72687830be211ec21e4ddb84ea21dc43e87fd1106109a046c2750ada172c65685ab0b4a18b44c8881d0fee208c4148eb10eb21d743ef87850cb217c42548c3b0ee602440468ddb15593ac613a8cad0b56169475a85cf09fe0dcc1318091011617c43e487c11c9a1cac3b981df1bb706346e180b716b1073e6ed81cf171a2f420e7cddb039e2e346f2c47b12052d663ef894508451ee6428824d06260ca4056888b06822d644b48d82849b2e5c50f819d0f71081e0a18206839f376c13a8b99015a073c5c68bf4839f172c2b682750c5a3a9c2168eaf10922e340e789ab195a0d0c1a2847b11f623644038426839f15b42e5842d10ee0c5c51a862d053609d465689910b460cec1698b1b04a6073c32781ff049a37945ba48498c5a3a9c13a883d0ff2212442189ab195a0d0c1a28427841206340c284269d5f0a6c516883b06263aba753c99b1cd325a44c34ddb9bb6206270ec28d06823b426edcddb1069098e13a8263187a0dcc1a287149bb7376c4184de989a604a26eac2751b0606246ea87e89bb7376c13a856d0b962e64056829b04ea1fdc4118829103a3ad44d58817195a0cec2d185ad05a6206c51a83171636073c12981ff049a193c11a806d1d11264613a89909bb7206414a883510621e9e13a856d1d5a172c40f87a71959093e14a82d31d2634942e9832d06c6034c1278c83804e078a631c6d905852c5654987c6962324d45f9890295d706ac0cc87c6938f0e2c1c7855090f312a432c47a7945a16b440d4765997a0fcc3268b108db716b469346d99d2621c20cac6d9033e06540d287a68db321640d58b148b9f1d9433f836508b2) (ReplayFast.packedGroup 6 0xd0445e833b0b9e059414a8019062a35f407083b087d700340078c188763006432286f704ea24d42e5856d06c6214c0a18387017619ec251896c870f09d42d185eb0f921d844cd43638c8a13546e684dd0f862d220b2c6f70032022c16c861902ca33dc5c28883169d059667b8bae8033006403e861902ca229445183630c6e216a1b1c01902ca186403e88a3114a229c13a8363117a0d041b580eb0eb221dc3ef8d930b4636745d3436382ca006403e86f70cfe186445188a519ce2f020b2c0190c321bdc33f8365052a0e1c49a816510e2071c16b82d31d260ec41b1825d133d0ec616b81c71c4602642be896282cb006430c8387126a24ec2fa85fb0dee116413a8ea710a6059445e834101d60dac44687570eb20ca43a487df05de294c6c9865901c207b42d184a30a4a06b41f58c5b0a8a2b141d84165870e006437b85f512763a9c175816501d61a06474888c891b2bac56f41658dee00642fa893b1d4e09d430c807d11e605942d68a78870f1bdc16c848d0d0218dc1c34681891a0b6400c86190dee21bc55d8de4891b006433f82d9052a17d437b873b0d0222f41a0848d170a220c423890714a203ac440488388f61bda340c73b0dee0b645c2868111060c4c50f80c908f6241c3cf80eb146a2202441c6f7003217d439d8681091a0b6442a80eb11051236753848c8d031cec16c86f7170a0a5419d82d303961a041898a1f01921ee623d879e8d031bdc00c85f50e760b645c287b90d0221544238571085a220e3b4883a8f733a9c5fa473b8dee006430c85f50cfe368c75387b88def220c03e881d10660b6433f8b56889b113437b4427883e109a10fc3e7043d0bce0cb82f28c6b18d439d49ab80fa26aa042c037010916462d385908ed30a5c51645f98bf21da2157c2af1d6506fe18b81be96430a545e542f3853a0bca12ac29d04a91cee30c873a95d3107c7614acd862a2db2276c61909d902160428b948c7728d46de45918c76164254fc2951bb92a361978ee294fb15fc4ef43eb86520faa3cac5290f2929862668dfe93ab0a646a74655928209c43ab8759134a253c153860113aa2d8c32a49cf9872117a48dc0b709df0a4415343f981ea361a0fbc5eb0be20fe421e412f828e0dca03fc7470e2601fc15380fd003e218a00cc08b003224ea053c5a30bd500660458811122e006409788ef110607dc49a84ef014d195649a85c51db5006609780a70116173c27f88ef1022245c4198019126a13be0e3847b121912c61478654825f220c097820701d6029c04588a5111a214c0cf8329139d06fe51a8dcd05fe07fc10287c7129206fc5a4412f910604bc05341bf80d637a2097c3410c5a022c45288bd052e0b5c097885306263492097c143130e1fa43b0837304e232ec44640eb84e229f46c140a7811624ec0df808b01d621c4316808b0b9e13fc61e89ab0eae1d6421285c9134a1f7c57787bd18c212a447788110ee2029c3cc812f09dd03ae04588710116220c4778811122e12c2053c2750c5a0dcc3ac87df128a1ef463080a70952031405b87731b8603aa0dfc08b1276022c4388883123609d404585cf09fe229449a816506d61d643ef8d83111a06b452d85a318b6258a0b2c9350a4a22943168ea710a6245c408827506760d041a18345117a23cc14b83131b0616b46e687e90fca1d843c28c6906e62e8436787210f0605942b481bf07ee2d245968b6e837f15c421e85ef0b8a2dfa0b2c7e90e561a0c06e8165037d292601b8ea49237022c441893b011621c42e5862d011615b4753842d1d5a23ce452888d117a23a65088e3c910720cc045c4290115204e3578a988fd70b9440e41f78c5a07dc5b1878d8fd62cf20fbc0bf0c5a172c5b187f50fde1d843ef8ded06d607dc1b6477b827a3a6a32ac8631a661bd432a438b8e4206f2045c38b0b9e022c40c86af17450e2e2e7808b0d5e2a9c1c543bd9d5a222a1c5c5cf01161abc32983bd0f1a1dec47d88d9100e274c1c589028fe73ab4428478d8ef622642e7844f01151dee23d83bc889f1abc4e043bd8116113c2e786af13a6209c418857104ea20a441187f70d5e13fc2e58e1d015a0a6c1de85a30b7616d42f58e890f92130474f8961102d0ef6322857104ea20a441187f708b22a3472186750c2e205c251844b1abe3a7c3c687c908be0ef42f845e589aa2582227c5cf01161abc5c842638b46296a046c1ab15bd022e046808b10e6098c2f2844f0ae6149413a8c3d0eb2253c5b489d508f617145a189068deb04f462745e1987a279c53b444f8bca098c0458873011a02fc48d88f310261bd43ac875b129e1c042278ba10296178237ac813123623cc33f8341015a0d0c13a854918d22e84390844f0e861b5467389070ae20114362c165188d1796131808b011a229c246c2d917f5098e045883484072e9c5cd8560811718b4046867f0116080c3fd886110ce123442d80bf0dea15cc2928263096e12a4362894514b61dcc2d18ba7030234d439e86d3134a1d6c34385e506d51b163f486c50e8e2cf405646f58cfe0d0405686c588f6339c432448d85b20e1e5c28bd08407022c316808d04ea080c20f842518120e3c3fa87ef0fe615a43a387df0f0a360c2f785251106168c2a08181035a29dc44d4203811602342468387187a1d644a787df04050e1e3168573017e149413184a9096e)) (q (ReplayFast.packedGroup 6 0x133c2b3c469199e0e422abcccf01a1129647f842d88fa248a1cdc39b08fe0dc21cdc39b12450ec616182bb053231f21cdcac906e10e1e00c889e86e30214419436f897e2ee21b1c6451d310d76316807d1d3e1fa43fa8a5b0cb222c434384010b121dcc6a086d30eb630f218acdc707710b461d683e4858b1abc55342af8e8e340a0e7c60d0c9a193c0bac3a908d102d6327800e810b02d4034881d010a20d403e808b105a0b44417827502ea135c26284db1d12205c2da852702920dcc3ad875d0e4e1e143e98827171215c42e285cb039e20c20bac07d011620b413a82d1105e0d744188b8713a60b140a4881702ea1d64157894f0ae2209c53489431a0e31620bacc3f187a207c19d829b0c8a05d2162c9d3170e09d41b982af0ae2209c53483a303023ae2157c75d0f0a1d6c39385250ae60c542e281cf0ac219842dd85b5058a0aba1aec07d011620b413a856d0b963ab440f829b0c8a0c543e48761187a0dcc19d8149102e05d618d87c309ba05d218acd15062a17aa168c07d011620b435784cd0c3e15cc4188ead103e0a6c32286750a6216ec2da82af93263a22042c81d055e021416841d58af20752042c0850ca62672168c0850ca619fc1b282d1104e0c0e35c8aa685a301f4045882d010a19fc1dd83b908a626345da8499058e185c247852919c5021603e808b105a0b441818085104e29f468d85a31549021603e839b0682207c14d8343068a0cec045882d05a220a441187f7028e205c042881b16360c5c6e68416810b15c413a862d0b5a062464c8dd513f610c404241478ae20d1413a8e9f05ee1fa44588a5b13ba168c0a3804307822e9a181c07d011620b413a82d1106215b42e58303195a0c5641385a314f90c0e418856f0c5a20a441187f71322172c756833b085a207c40d82f7102e28d412c80fd08d50bde13a8cad0b4a16ac74f87c90fd217c4458843918750b46316882910461fdc25184cf0cb23aa440b42af8ca619fc1b286230d722074316807d055e0e6c4c88830855f207403e808b105a18942b4862306760d0440f8b870afe20c41dc803b1036114c4c68a630a1a28c420b8ccf16360342151c8bf14b5093e14d8317163605d66e68e8881fb032c3e640b5816a0b6441940ef857a0abc15f40b5816a20cc4598818816b006405a882d106620d4077844f105e0a5413a84531d22205c0a4836f103e174c71f89a30c8a05d474740b5816a20cc077cb871061035e200870a816b0a543d340598ada00ea01fcceb15dd00ee2e5842c806300ec01c85568033006403e808b00b200fc37b88bd1022245c59e8c010c721294146873d028604f43a489a514a60bbc60386870d12122c3bd85c90e0d006601886f7175600c4452808b0c32006412786f680b30c0c01fc6f700b201f401880190c8a00fc0774059816a00fc01880190dee11642e7808b114a214c05f80fd00b21954446405989aa0c6c32287d100b205540338281024a04a417b80d7005e23d207ec08b0032173c01f885309aa0c6c32286f70062229405f80b510e2284c606888c816b00fc00c864500621bdc05a807d01df229441e831b1c4a2eaa05ac33b007e00642e7808b10a60c6c14d836280b30c6c14d8dcd0c8a1f4451a81bf16320a043e38e7d1c7100fe05a86f7017600c400c845905a201f401f808b05461d5c3ac89a5129e0a9c300805916c6357449a4059806202d416886f701760a8c3ac894f054e0a2c386807d0116245c47788110286006432282eb0676016444683190602038407f84a3181901661a2891b0176050c36687091742016407e8103095603ba151c6f702860a8c1b642d1914a022c30c8a88854702d401882a300fa186454488a485471bdc0a183730116006419d8271111a173c18c8645165e2c6414d8919181902d605a803100321bdc18a8759129e0a8c37b80310176050c00c88a510e2083c2f082a708f6060430089050b7a316c4c88934816b0c5401880190dee1d644a782a305a21bdc01880bb0286006432288a5102223bc48b8871041e143c38880b4862b1bdc0188143062a022c03e8e0d06e50c564cd887085a31bdc01880bb0286006418c820f0547022c03e861908f22284127c47b190e33d2107c8a510e22f24446416590e227dc5b88c6280631bdc0b28019052a00c443882d70546214c0a1820f15362234138867f08b20d941b88757134a0b440e3824f19850b4616b8295126a2eb445e83151a490a8e1968d24841f0d0456688bc80631bdc0b28acb00621bdc00c81650c3224d423d8905076e298c5a68d2880630ec42e781650dee09d400c865308b200c410788bd0c720b4442984d5054604dc4a48371039a1d5c4d286890d0e13a42e28963076e2d6a168c165076200c410788bd0c721bdc551847b0eae24144d286890d0e13a42e2857516b9083e01881650b9e0a5400c86f70cfe191418a857d070e0d7432280f908f624141db8a631ac2083c33d84d1169214ac2ce82d0841f191434685971692170465e8567041d00c60b28275126a00c45cc88bc8063059449a85cf00321bdc322831500620e1e42984d50cf62fc427a879680630c54322856d0b960a5407c83870cf613442608b4901ea2d343ec83f11cf600c416043b1868222f41d8833b0b9e059400c857d862a0a5422c852506c62d3476082c108ae034c5f88e848763) (ReplayFast.packedGroup 6 0x227c03e8046885b1c2400c842c8e13006447f47078c1a1904321817486bb3ab449240478cfe011c44f42bb806219fc1a088bd06ba30a408c82ba86bb0dc40188341117a19fc61485d30233114c322829b134614941dc835d099a04622e9c5d300fa0e1a2e9c08b0cfe0d94435889f008e1abc2f28ebf109a221c0a1857d81722f2215dc67f06ca0e1c03e8813008d081e6fc8846806300c449d8905122e0dc42e98711040e2294383888d034611ec49382230576214c38488bd01ae0a34620892f0afa26f40e1829d0a5202bc0bf82a703da293439e4707806224ec38880ea857700c449d8207114a0dc438882f70de222f4383892e840f00c449d87110ba60dc433f8365034e0b5c14a82bb057e0bcc5b88853040e249c390c0cf0f8d1c46018890506e20d0445e829b11061c84493468d894e1c422fdc18f030e17ea2e9c0311276245c1b888710e1222f41a0868d0f2e22342e988530ed2229406b8c3c8ba700c41a0890506e2011455187590eb61f7c38083710286114c018893b0f7a128c2e947978d1a00c449d8709117a21c43cb8371122e308c06b88a510a603343ac87df08a634da3cbc03106e224ec38488bd122e21c461180d7114a1d6c3808215120a01141b280f902860cd45a68bc713951da614a8dde8e7728d418b8b7c8e4306f429e47118b6216a43bb470b88f6249a384c68d006224141b8853d00621c1e14d81bd88a606f41b783158c9a236a0dec4531a420c540de40b59c7a0c440678b190f8e1e5405a8b2e8def0c4c5a689828d1b00c424589268cb70b5c0668cc28ba72f1c235448b92c60dc21deca3515860c5c14d8b1b1b9a2d22101c94f028d00c6018820306e2343c4984203885200c44398031003224a44838371077a22f414d848b04060ee2245c45314c606f42658c431aae236a1dec27506823ab41b58937007f1d6c3ae87270f0a00fa050c0cf002100c601880a10cfe0d941c789210771035e17b828d00fa18b43ab838d01ad0e3e229898d176a123c24c8d21199e31521aec45305360ee44c68bb5091e193c6908ccf135d03be32786168077193c1d44031885200ec0508371006222f417b80ef0ae60d0403e862d04c620e42678453146215f40578c71160625c217bc14301722f5a131c341187a3a5c3ac81810fbe098c5d340d7851a0d0403e862d0eae1d643a489a5129e1f7c1778aef12e2296c5058133091602c406b40ef851a0d0403e862d01de03e417b886f11d6203c61e8e970eae1d640c2818d0e9226944a782ef15de25c4099848b01622ca217bc28d0c5a2fbc3fa87ef08a6372a018c03b01420a6c01882038a4a274c22986170c9a073c286844280630ee414d83710062080c077c0ef10de244c475880f06ba2142077c62d13222d8c41c87f502862b9a018c0ef07720a6c27f83710062080e26781bd839e04662298a6311b6105a077c05910de15c448140598ad615b44324031877200c4437891311d6203c42880b9133610d43ac8ba1129e3502018c34300fa116431685cb00b21d5c3ac8967134a253c3ef89c718122fdc52d87bd128a16ac24187730eea1c8405c82a70c0a0a3c2a980311a8206f202cc3450c5a016443387fb10c220e40a180b906e626342748bf70fde1f7c6f688b10976276a02cc5cb00fa18b413a899b18d221241c78cad108616ac2d2828918761fa43fa87bd09062fda01dc429007500fe13a85250ae601142b8803f19ad00ee02c88bd06820dc401d889910b638340228ead0ae20dac451875b0eba15cc29287270f0a381c01fc1dd030206d4101403b917a0d04316837105b22e7c5c38569007e21bc01d8b6319461fd441c876117c900fe16c8b8707722e7c2b4867f06ca0a5445e834101420dc408c83bd194606b407787f3019e2a8c328875b0a521c9c12a81b5007e240c022827503b900fe1a08371154600fc3ab41198682085408c403f934a186401f405981420dc414d805910b6383420d82f70a4a265a17bc62d11460bdc19d89908837193432781cf09962dd217bc62d0772228c17b88770b1220f44cd8757073726946758bf685ef18b42d6824d99d61d5202cc29b05b22e7c5c387690ad200ec02c81b505a60cec08cc62d132203ac445405985b21da41b88119008a2c4402c8880823309d40ee87270eb6266c08c8059049a0c4c428403b90de00ec42c42d180fa011a050c0a10735046616c8eae81430dc405088bd06820bdc03e808b11fe04641a082d085ef10a400c86f710d50286346842900fa022c43580a100fa022c47f82d180fa022c3168275135630f42b889910b8a1d643ad89250fbe1c9c32d8a5a814301f404580a111fd0a263b0874718d22e840a3cd351b8602c428740a186860cec14d807d011621ac02288e31216202c1b282750ae2174c6ea8181110e051c4268b1b146a0c5c6e68b4b0b7e134c0368ac5152207fc14480a105a2106a0a3c57100fa022c471890b1016051c6b482f68def18b444f82d913222e1c492468d88521a3400c886a8d1b1bdc0a1868d0302006447f889f008a323c4cd80af19d11bde00c889f109a0b641898b871d5e0164126468d803209d44cd88ff12ca2e0232ac0cb025118de19d83410b1222f22fdc345068634ca2fac38d0e79174e55681df0dea1c944a78d348b1309642c445cf828602e45db45c984d22ab22c4ca350afb))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc018867f06ca12f40ea888d040603ac26b898f0d7627a2101c03f00a602d401883a303aa223410188a506e20cbc18c8853117a0d042e7818101b608a673d8a70840716f419581ad1cf629c452241d5807e0dc401880b500a612f4497814d08b2194c10a81d5114a03ac2628a71113a2fc405c8a5d041d075601f80b500a6116414a80eb09ae29c44c7822311b503ae01880db00a5035e13a82711af102d601f893b06e203ac497814d00a6245c01880b5114a07541b686f101ae214c10188bc83ab00fc0298031068222f40ea885304070a6c22c822301b625e418a8e7883ab0d0445e829b067600fc05a88a506e203ac0298031074624ec497814d08b2245c40888ef1d5612d417b80b915c621c40c08ded0fd2088c2c187590e8e1c4c06d8547141209bc07f8315082a182c294888d01c208f41148306816b014c01883a3007e24ec075892f08b20dc405a8c410eb21f7c11180db08da128c067865f169a1f1c2d18c4a816b0dc401f803100a60a541318871127603ac497833b068222f405a888d04d20ad45e240eb807e03ac0ea88a481d700c401f805305120e8c075888d17d228f2075c203007e03ac49d4203806200fc029828907460abc101888d10e2068c51e41d5807e24ec01880530c5a0a5413181d510e22644162c935169a29a2144c6110a4e0dbc4a14203807e014c157888d0c6e214c49d8917102223bc1b882890fd2296c3de840104050abe01f805300620e8c48b881111de0dc415787e90ec21d1c14488710b0609bc42984cf15b2250c6d5861113fd09be1b8803f122e2044477814301720dcc156826f0bf507561a088bd053600fc49d803100a60dc40ea86f7111a214c0a1826310e209a41b982b58eb21d743ef87850b5a197c25189430c222d345348a090f3a24d2157c03f1b0624ea131c3a30b06069c2a18cb10c16011a0eac295006200fc19d8341117a0c4458c836f03aa2cbc306864f08d20e745a441d58ace1834747848c814f290c5a685fd0f8d01fe3a582ec80a700fc00c8926807f00c4224803e808f14a4747403f80a600c4023867f007e07545c2403f80a6114c0188047007e19fc2bf8aa701b60e3c6868b9f09ae131426d866d0cc633bc6a98d6511b500a62bf802880a7011c1b28343089d011e01f82c5006100fe33f803100fe011c01f88a700fa022c4948263006100fe33f836515ba011c018803f0032014c4944047814e00c41a1804704c7114c2bf8aa70746036c714846d0a2228041e94047868600c433f838700fa022c4358047124a098c6ad404780fa022c471880b121613fc3168371056a09d42b685cb0fd21fd465687bd128a2fdc2d58483008d014e2bf8b8d154e036c56b850d08860adc6e9402987460f3c1e5809b00a600a40138cb0808f080c3ba403f80620abc01f8365068600640238303154d0d0e5f98030860719bc3388a7c85ef2b8c05c8b1e8597279c75142af807e029e018867f00ff0d94181403f80620b140188449006215fc165803f05420d9403f8873014e133c4a18a7d0c222824157822d06650abe26789430c2a0e8c56c80af062e223c509833b055d029e13a803107460a841b88365067221541ae899b1bf224dc3ae81810b9615b43c280a70a8d0abe1d1857f099e2b644a181cf0196043c3088307183205c4504407f859600c41d1857f007e01f43168be70fba1fa44d28c09055e0bdc1a0807f11790bde31680eb16c621641ae886e80ff0bac018803f05960dc41d18be70fd201f431687dd134a302415788610ff61c4c3a38761068a0d0c17b8859062e20e40a180b906e60ab41538279052212c45d086e9003e01fc4f58d4485ef15fc1508365042a09c419c8373099e1bd44a18d350c22060450442af8ec20dc41578c3d187e266c19d88bd05ee0a243fe85890ff10bde421858910f90abe1508365042a360c0c483390fd20abc56c42cb807e01f40458929007e01f404584ff00620b2c224886a859718b4471890b101601f41b882b50fd21fd452d8d830f7a25142d58887040621343ba831709062ff445e4203928a266c458875904061dca15ac761051230f201fc031058a00c42248031007e0ad42bf88a70c5a13fc1b2885b05ee133c165894314fa0ccc308822d14110bde706885b00620e8c453862d0ffe0dc41b2883d0672266c3ab89a506ba228c4bf834505ed0d761d18a69045a287217bc75d0f0a1d6c39385cb0ada17ac2f885a30b56151c0c084268597106c1d1857f099e2b644a18a7d0196043c30886150f7628240b8816f060e0cec1fa899111450ad601882b505662e3215ac57f19620ad45c6403f807e00c215dc313062220ea01fcbf3070d00c61b8803f120a14f401f80310576249c11184cd0ace1c1c2948b6a857700fc24541199b561cea01fc429057600c41b8867f007e0064435870910da053417b885b00fa04641c788bd077218e471885730a4a2e1c3ab89a50d0e0b2c60242f7806200fc00c842d10d500fe15d803106e219fc1ae85d30e1204641c788bd077200fc44c8901051a0bdc66688470e2302bc519403f807e30fa384c6af19ea133469087071c91174e018835d085b19fc21682d9071e2e1c1dc442d8d5e33dc4db84cd056a1c1c33c435d80620dc421685d3117a0d941ae844f8032011a1aec6af13a600641ae442d86e200c4227842c808f) (ReplayFast.packedGroup 6 0xcf445e829b05fe23140848853028612e41b981139bda1d62084c10902262c9c04041e7814e079c104cb3d0da61f8c149819483cf029c27f8031117a29d41a788c5029609e43a6875101c20dcc3b387910ebe0ed427883450411070627c847b120a24440d2893503a2171448b8811014e006c329833b06ca2d242ed848114c608ec03d825b04ae09441d98209067e22f414d82ff118a03c424a815b067214541e383c90382079c501420980fa00c40ca86d30f5e2da459e8605051e0d3c2ad838b0e9906563ad87e30329069619d83e707d210fc2ed823b00f6095c0d2833f117a0a6c17f88c501ea044c0848514834b0fdc1f389171022029c05f820910a603d40a188c5034a22f413c8bd284130fdc48b8811017e00c42698515026e069413c837317a61d6445e834f129e1f443a686cd1119069605f80310d9629d43198b3d17a60824369815f8fc6276a053c01b06762294053860d0d5213e430f8d430d3e157464883b8814f006c452833b06b901862b8802d9922226200dc33b0062006c016860f0c56018449e82d905a606d40534061803622f4016862b0c1e0cec03081a5057a0b6416981b502be2ffa15ec92f191621c20f4cd4b11190696030801b117a0cfc19e802d0c8e192427c80c9169221c43158ea710a6134c13a83f7122e2044477847b120a10fc28a813706e61d643ef82930cb2251422e84351389032616c8cbe80c300b419d80610c1e0b5c55c860d15962aec1dc89c10d1e11d2030cd3b122e0cec016860f05ae363c54981d1003622f419e86470c92194c1b28d3b01022c544088b4901061b64692801307ee0afc05780c9184a0cd40a18c7b0972085403087e8832b251415a89c513b6319a016c01b067600b40188295127a0b6416981b5117a18cc053c0310ca618942b480a71d4e09d442b8a51112216b432b87e90d0626fa053c03108f638da016c01b117a0cfc19e833b014e0d74016829505b20b4c0da863302bf057c10a8c8b1d4e319454f415f8c66322c13a88890b5a195c3f48761171a0dcc48085710d0500b6053835d034a085416c829508b20d940ca8b97191e0ca4069815f005a2ffc0058abb1b1e020414087ed088e10341f481e8834b029c1ae865308b20d940d28335156506965ff82d9052a2a4c60c80b3034a323a053c8bd0c660af44298143017631ec25c87e90ec21c4c081805715960a5427f80a707a6266c438819f15720b5c6c780810bb60a042c9859d04650af656588bd0c660d0419484ff01f20a5448b881111de0af413a83430b4616ac2d28aab015e30942948617089610d44e284a905261f9c3c581ad139d0d0e32b89b105ed0d0631980a7911a13fc48b88110ca60f4c2e285ad04e2195c3f487e50ec21e142f785eb014e21c46348ac10ada15c449a8905087a17545a68c5b07ee170a053c569052a2ae416b8d8f126a176c2b58593014e241217bc0f907a617142f582bd0ada15c449a890d03962d3461289ca857b21c436c82d70586032458a401b8676006c48b82bd08f2243a15ec03105ee247a15dc49b01e902ce0648c18809312dc024401b803605340a18137067600c405982bd052e0aec17f834306de0e241ae8a10857b192c326864f1266224442b8c53146a134c31d80c90f6102ce00d8367029a052c09e814300620dc419d82bd05d60d040598a74857b0a5c3258857127a0b641698313172e0af4017816f0f6102ce121824906760fd42d683bf052634f415a87710eee1dfc37283cf0e661f042f5857101650efe3f287850fd21ce410d85eb0bde15c41fd843d079e1b943c1437180360d9c0a6814b027a050c018833b06e216b4175834107ea29d412183cb052634f415a87710d821dfc36f83cf0e661f041df43cf8436086400f805e8797090c12485ad0fd21f9439c8785043608642f7801f07f6017c370877f077f11ec05943718c9621d442b893d062610220c1caf30d3502ce0388249135901be03882490bde17ac1df843c803701bc25c801b06e216b44d9406f80360dc41b987590fbe0a4c69e83cb0b5a388432b86010c5617fc1b987590e661d6c14b833b00620d041e7830105fe03840f6821b0432007c037818307ea255c05986ee87eb23bc473835d11ed01be1b987590e660a5c19d83cf05fe07b410d8219003e0bac1b7838907ea1ddc372875300de017a1fac8ef1a7621821e9cb1d125d0f3e1898857109e0d7442943cb896e16c44d9406f80e201bc1a74389964224f21b8c27100350dbe54f892e809316c432f401b86760dbc0248759003608fc1b94049817600c423c839c80370bac1b784b901760cec018847906820e743ac837300361fa438980ff020604c40448a74803700c419d836f017611e41ce875906e61bfc23d89870c5617fc317827509720a4c05d82eb06760dc452082b501c203fc387878908be0e2436487730e9e1b741a7806f01be006c024439d89721c343ef80ff130e03843158a4111220e1e4448df314710dc64468859157a22021b7c33b006211e41a18a1106de224417b888886df0aec0d68b9686bb1aa451c43458c6212a422643438d020aec50f4341902220544068df112950bde354894a856b12dc1f642938c6221e20f8c29303e2294a157c28d19e625c2137c1d5049f0314101c18f0559075676686c681d7030c1564053849e206a018c053016a)) (q (ReplayFast.packedGroup 6 0x2cc030805b002602ec0a1803111ce243c40688a101ae35ac436825115522a9a06bc061034a016a059c47900b60b640308b8d1ad5018602d86a913a6016c6488060813b044c1b64061832a016e02d8013159602ec00d814306da1d643ef803109fe1a9449d84b918f6197c6f688bd0b5a22941af839c80bb21c40e385dc80b72b2c018801300c21b4402d847b057a241457c83b7088a13e453185130d321344741405b91de245c40880310026018436880bb028603e400d893508f60af4482836106be2be422284f9117a020c34c851b0a2617142ed85930b3a027404a84a30b0e19dc05983690eb21d74386894f191a0d140818b3d01ca039c452832b111a017402d89c512ae07bc0dd824a81670d9406b8275066221c411981a103260fc2030c143003624ec030862b0c66365445e40619cd20db2009c0130166052c12b814b00c200c400986d1003605a456580ad167a1b4c3ad8c4101ba22241978a8d0cee19e42648c6c81bb006c59e86d30eb631043a186d505ea09c41b4847f01ba187c224856903be21b20b4c31b06be0a6c104414b8026052c42981f709a2130442580610062004c368801b147613e467b835f16660b7c41f85d510722cf40b482750da604dc66e41f780621b4451d84f919362be404f85128297018401880130da239fc2f2832f117a2cf4369875b0296006c446827106d204dc26a8b448297135451d81f719350186009806101671a8c5bd406181662eac059883d002622940188e7f1d9609c426a801b00c20da409b8c9a80c300c473f8ecb04e2135450785a30eba1e1454c885b00c22f0c26a84f71ace2ccc1b085c512922e4c2f640b3802602cc0a586a31595052e4e08aca816700c400986a50296032442940138026182449d847b197234e2009c0b300262b2c5d58479017e239c487880d050a1d644a787df08f629dc15a890116b206342b2428588f2006c61e886d034b0b7c55d847e805b18cc15740138166004c01682f70686004c3548ac7034a006c23d828485ef02cc009802d05ee0d0e3ac894f167a02b4325835f06b90bde059801300360db409b8168850b30f443241698d52187c27c8db102d106561dc8168805b11ec01641698d52188c6a1860d05920d72009c8a510a620444778917017e13fc01881690eb2253c3ef8a77167a0ad445e8b590c960d7c009818f1d7a0e1a0b4c81111de245c00d836d06d6250409e8267111a065437a86d31a6a246c5b48b3d02d21b1c45e80131d7907de0aa8af882cb22ec3e8888a8167059405980c90c1102ce0b281f70166032412bc479109d02ce00d80c9016622f4319896b1c3e3272059c2950c960d7c18982ff172e287c0b880b283ef05940fb883905ca11ec76741f782ca006c0fb8313117a18cc4b580c918ca09c46bf41f7819211e40fb416582ca24ec00d8853062622f43198329111a09c42d68a7e82cb059449d41f79a6221b20b2cacb10a6059414a801b09fe13e413a836b0eb21d743ef8785050a22f431986570cb216b4251888d155602bc5b8852913a207dc1b08af901ee25246c241f7803609d41b587590fbe18cc32b85a30b5a22342948a430ad2251415a88ef122e0a4c360877d0eba1e1421a847b120a07dc12b85c51d0e1a82142c85305420bac325835f050a0bda0b2c87105ae0592142c5ad11e5006e14280310686006c415893c868b050c05d80fe86870a140188e4f050a00c449e434189a20ce62e08a0e850b11e4018833906760a143688a3b08f6288c2bf890085eb062417a433986760a1401886d1057b11e451d892e850b006c142803108f22aa465b861e850b006c49d4257835a2782104c69b0cf22c8c6fa86770b260faa0f3c59d04ae176a0a5c32d1869042635189c0814f0194119401b8062006c0538815123e22a447b82090062029c46081090c9a193c629862b003622a449e84791266247c40a847b1212112421f887502963a9c44888570b7e0e7c7314109814e00c419d801b1152230449e80bf11ee247c40a847b12120a6c22488750296094444881430afe215c51a831716361f446e68c5307421ec2053c0a7021211e448788e7101a079c104c33d067e08220f3c0a702122b2c23c880d11ce243c05f833b117a0a6c0f388ed029622241288bbb062e2c6c45a425184ea0dcc50a820f8eb206343ef82b516b1079e053810908f211ec48088bd15962034487833b041e21b42bf839f029622242df84411ca614fa0a5c5ad017e00c45e481e7027a052c68c420f85be367c2c28a9301020e8400841e7831238b439a8a768213006c5d580a7814e01f419d81090c1a18ac32588bd067a0cfc59e828d0e7a1b4c1c687e30cb2128c0e081958fc60a4c40889170329070635484f90c3e350c34f85130aba2472084c33b06ba04220d2c6a91a2d0426018833b09fe0fd41e98109034a17542ec847b0a9224144868575076e072c0408a63050a1f1a0d2c36500360ba443884f9122e204405380bf067611ec48281a503820fcc2eb859d04a2079c19f812d117a083c4628b1b01e9079e05f8031041210d453a41c1922e204419d8b490bb6120411d825b05a60a2c14d8b69117a1b4c19f819482130cec27f83d30b8a13e448b881100620fd40e8847b120a244449a81c107e6175c2ce825103ce0cfc45e829b05fe231408480f484a3029c05f833b047e) (ReplayFast.packedGroup 6 0x242c10a8d3b124605340538d3b12460b7c45e835f1b3e2a4c04088e51b1a03262c28ac8814f082419f820e8113004c44f801305ca032455d84a4807b017443880a7007a03744528013124e31cc4528013124e03cc45e86a5125e2f3c4528013124e03cc45e86a5125e05344778917102219fc19e833f011203642518a710b0e2f4c4b882790e8a1b3c36b87a50f4203fc07384f281b31a94009892708a611ac009892f029a229449380f3117a022407c8013124e114c2ab40898676249c229863f0ca6214c44e832f0cf616e406c80891c962f4c130846b1b56043414e819315da08bc0fe85da81e70c641af8b1914e20d8a06ec03d10e22a6c02e40d98b823a02044c4fb084100f605383650d7a022449d805d10e200f44528013124e23bc48b881101ba04dc0a1813d10a6046445e80d904a10376044893b00ba21c401e88a50026249c4778811042a08241b688bd0eb2192c14d835f129e037405780b9037e214a06ec29b10e20ab40c080dc8113017443880130112050c0a6892f10a6249c0d18113024d0226053836501e6192432386bd002639dc493401f847e02e43a38713055a0a9c4f788f9051e007c04481311a6503ce05383650d7a0174079887082bf099c13c8a7481e7204448b88ef127600f445280f30172057c0b088bc82bf25c419f824b17a61b4c25d84ad02bd058600989270536068c06ec0dd037903ce0098853024e249a053c013124e21c402e867f02c218fc54d8ea103ee22944298319017222f4079892f179e017443881610026249c19d863f0d3a1a6c22984fb046616e42ce85d70b32020430b82811cb60684053423394e20ce45a440f38c7e07dc18c867f1d420d044aa85b9169213dc079842082c3004c493823302c10946146863312e2092c39e86d30e921d6c3f182ef06d610ac32b416180ba21c40b0893b007a22944778811042a082445e864b06be1a741af8013124e0ef427c8853125e02e425a809c82c3004c4938161046704dc0a1814d10a61edc4974161927600f44528013124e058442980b90466192c3248647117a092c251841684670cec48b88110cfe1a7451c84e9125e12d46f6824b0eb21e8c34283730a16099c2f38a750cbe04c43f4871311f1058600989271276058432486471692136420b41618026249c229833b007a2294477891710220d9434d869d147213ec49783bd117a0cfc10780af02c216742c985d70102019c14081a3046505865a484d900da058403d8cd30bb505860b0863c841f25c41258bd30da612cc253815e84130a34319836d0eae1d643a4894f05da0bbc4b8895f02ce029405e86be807b004c4938b6d052a0b5c0cf8329057e214c05780cf02861f1c0e18a930676174401e8c1b01bd07de6da861a8233133c51a81188227182c32486471a960ea42a240dd8b060a24504405d8226017406e86a30d5207dc41c885910e6094443641f7885201720e0c47d1101037602e82090c460b7c16c80dd10e604544368aa71a550376089805d0412188c16f883905b2216c0a188590ff62184433845304e216b406e81f7136621b425181c08413004c02e886b0412044c009884d110e19fc494820f13ae094625a805a841f004c4b7805d8226214c4468013124e21c4128805d0d4a24bc1388257041e229212bc6a5125e004c493836516da19c414a82d71b1e2db42298d2108d6333c2b382b9162a070c23e8695050e24141e2898c80bb044c43882510026249c429888d04e201744528115125e083e6fc818108a611f4482820f1285017608988710026249c128805d125e0a54009892708fa098c482405d852a21c416b8d8f0c7e13e44aa805d177e2cca128c013124e114c4298143111a0d9449d82710b5a0dcc3ac894f0fbe197c2518251114a02e46fd425196da0b5c2b3833506be2a4a125ca0b045325cc4b8415b89f2144c28b809f02b5083e1d1822883df10542e1405b8b5a016c2bd41138026044c0f7820910d6136c31f86a30cea004c4358e110b6a2fe422a861f0a7211a2104c6a3153107be08981ef085221620fbc33b06be0db445e8c6b0eb107be08981ef10e616b4009886b0ff6218443385cd10da15ec3ac87df0cbe128c06e885b05b2033454081f714aa11ba0fbc2d9052a033415f8a810c2e14dc23741ef8852044a0d2c4d9098e39c2089c871111a044c009892709b618fc0d2892f03de168c23e89050b06277a0f7c92f0026249c2bd875d0f0a09c426d845301b6334c4828935037710dc2b585f2834b18fc093414b8432090c37a411390e2223449d8113114a004c49381a50296182c306862b0c96192432388bd075211bc0578dab12e2065c36985450fc626220d2c013124e21c449d8113114a23bc48b8811099e0374497414b90e2223449d8113114a23bc48b881101ba052a0cac7730c6222b206bc86301ad03762d682710af629e43ac86010c62253c3ef82a7017a03720a5c013124e24bc093c45309f238a466983b91319044e009865b124d037669e86570cbe1804259877301af0a9c05881d4816738042a24061824e0254091401b8096068401a4013802600c439f84ff002600c449e8061115202cc43a801b15522a9c01880131c31006e05f8013006223dc48f8815003630f410785e08167004c0188429127901860098031127a11ec5f9890880b725a432f401388f2))) (q (q (ReplayFast.packedGroup 6 0x45449b8831068e24b44688013124a056c25184cf046a21420adc367068e24b441888d10026249419c88a3076a04dc0ad815504ea2f245e988bb039e05920adc347125a2344018893906d2056a1dac8d1006224e41a38c9b12590da61a3892d0d6a1aa41b4433990620d9c45180bf124a02bc1a3892d01720ce4428411590620d1c4968367076a23440098031124a045449c43b5868e3404496434790620d1c23e893512060dbe16e8b8c868f234449a840106de128c1b388a3122623ac4078031068e0ed449c87590d46253c3ef89370cbe051c2d585a50cb218c43b9441b8c26373220bc35105360bfa208c43b04ee17ca204c3251b69100649a847d154e240a1fdc28d0ec21d1c61e891b054a0cfc1ce43f58a0614244d943e7865e26521e9c33f067a34bc50543cb832e281a107c27504150416082820e879316b4400436f86de20c423e80db12050f1e29483bf853a185a1dec6ab17390ed64498346846b0d9c45188d1068e37b43ac899a820f25ec10781ff020e08d21d0c28d05e10e762808c6e871b183417f438b8b5a29621c4c26d03150e1e06782c286e32bf41c2436786ce24d2059c45508ca02ca1b7c92508f220c21b3c2d906ce24b456a8cbf06d324e401888d086cf20c416c888486c701ac32a43618d561a721aec317041e04921a3c031003e24e21a2c57f19610d0e7008c4a8167184405983948683196434686568673114c4de4333816213ba198ca771041012669e804905261dca18dc4b504a1038e31c82ef14a6038c0728ada85ef18fc51f42e9837a008452982ef0d0e16340b380a500110b4635484f9147234843238442825f251445883e3138a276c09742bd801e0034157c391072a11a2142c01f15a624f20fbc0211a65010e021827703b9079615781f7099a1abc383867503ca16ec15e41f783ee0a1215ec5b50a7219cc52f8b7283ef1a8c0fb89c111290a1615785730afe0a12157c2af0e120a22157c2af0c22149c6f58942855f0e8c5258a090b6a043c6f584708513348c41042878b7e16dc5b941d983120762142c3b9071d0a0635786a304c5082606583af08e107de35188210c7e2a6442f81f704120ebc6598a230a6614e430b8461141d09ee2b785b284f311f4410426588f62082131c2d111ad098623c88208077193401d425784ee09944e242518b5a197a122c64b05fe079c34d423d946a206a099c34905de04cc3444233898a3a32116c3211569083e18b897b03fe379a105c14906e5082610488c7192a1334690420987460824305860d0c8230dc6f585bb08de043c2a2420985420794104833109b6036a104c5bd0cea37ac29387d311a507de6968ebf108221ec05c8189055a1d0c36a8193118e2a9c469419390f630cc5ea417184160bfa0afc0311256004c41b410f91a6043c0c9885f02c222540578181154e0ab446387430daa0822087c19310be058444a80af03020ab43a186d5021e0824463410f815e057c0b0889503020ab436987e3005e0c0c46a8be711ae043c08e80d0821f00bc4a18a7d072a08b406881710666043c46241bd868e0bb41228686831f2c7c52d415f82c2057c10788c70466065c0c7857f05d1063e119817302e214a410788c71496168c0de818f0b6a16ec0fb41bd82c22254057818111aa0ab436987e314b61a4c0de4233805e1f12107c161112a02bc0c082ad0e861b540c9885f041300bc0c088210f8a2e040cd8c3283cb19e433b8df5098a16d45b941bf805e03420afc15f032700bc0cb87c482bf06fc0c988d303ca2ddc0b088d319b600bc0af87c3181a19ec0d985bb0a6a05cc0fbc99316e5079633b853b0c4d06fe0b08895005e060446a87c5033605c443d85ad037e02bc58f8656837f18b431981bd91ae20144554193831e23543158161112a02bc0c08b1f005e195c2d68bcd10f5063e320864316e6060e26b870682c300bc0ce87c482bf2084467847d118e2a9c33f86b90cda135c2628b73026315fc2938a4a824f00cc160411980622234358887a8227033451840c988a6032207bc2951831032614a80cd1ce6032206ec45501ed035e14a82d505a5027606b818f1a6900f632581831189007e06e805d003600f4009886b0d46188c229863f0cfe16f47088b8317f20b1c46d401b807a007c45e80dd10e61734436801b107212d404e885b0172092a04ec2d9171a34aa00dc0dd007a006c2e6886d029a21cc229801f117a1fec430886700ba08543b4885b04120cfc10780af019211b43238e6711b5011e14d8a35062e2c6c2b384d90479007e06e8873007a192c1af835d10da053400d84531caa0a6c17587fb10c2219c33f805d008e0c54294885b022620e405c84b5013a37b43ac87a3178a007c0af87e9026a197c2f3850a8227032406587a8808f0a5c0238e3c821b184c53283ee81e711f442340dd885200f206cc4c71a0903262368cdf08d5029e2db8ee48113068c6c583971cdd006e01e805d002621ac4948089015e029c44f8d5f007a004c43582df00ba029c44f884d003622f401e801310d60b7c471880b00ba085469d8923029a082419d8a9311ca0684064808105be16046c640c9802609ec0e280c903c9006e14d835f1b3e28d418b8dcd0102006c47240a7833e323a00dc06b03420a043c9801b11ea10443ea4089802624a402e803d002621ac04488e31016) (ReplayFast.packedGroup 6 0x4ec13987e9025d08862b1886d00ba243c473880d125e144401888a112660e04427815b0eb208821c0c35f0c960044023814a82b71f7c0ad4221933620ba008c9230022102a06ac50f1b86031476b40118aca22e42b989330c96052c1858355165e00442ab857312660354355892e81ab08842b785651172052c2b98933070220bc06a815d012e02540d78923006a0e9c23f456f84fa052a110c565117215cc499864b029615d44c085651172052c2b989330c960c2c1aa8b2f002201ac2ba822f03fe08142bb805d0ca608842b7887f161908be185822e8aef0c2c4bd827d1b9d15d62b288b90ae624cc325814b06160d545978011035e052a2b9c5651172248c0a58019119e0c2c2b985750aee213c1a8827d020e0dea2bbc92f0a22228403e89230032233c02e862d0aca22e42b1886d097229cc06186050c0e15dc3de4575925e1444450807d12460064467805d0c5a159445c856310da168c2ba884f097229cc06189ed0c0a181c2bbcded0fd21f8c3d68e030e8e1e240da82ad08be06041cc821f0ada35322bac56511720a6c2b288b912460064467814b06a20c2c58b8dcd0b7e39c22b9c92f124600645f1456f829601ac185812906ba009c0788081166239c22b2c82f124611fc4918565126600644978be317191596417805d1246155c450828d0c6629cc427814b0026233c63b892e85d30a3403e86330fba0ba43f4419f863a067c1704563885224ba2b0c1a30461157e02e833b02960c8c2af806715fd157e14686330252047c2518b36846f08142db82368abb0a54668455b852a0b5415f4557924620bc2888aca8297052c2a4c8a10a2224ba29ec1cb02fd0b8617089f485f7160c54542f58eca105a0a5c8890296240429e892f00ba16b441782f515322e7443688cf0062004c66b82fb126514f60a5890100ba16b4497882f0a7a1604436818904da2e04392894f0fbe35244be453d925e052c480805d0b5a20bc32986251b7e2f8c16e886d04e2004c35c818917020bee45f82fa829701742d6892f105e194c48788e7101a15fc553862508922f8c16e886d04e2004c35c818905f61fa43b087470e722504751809d029514de2a38cef1ba114ce25c865e8a2314444174515806611b2288c5151246004c46782e3091614544918013119e2a0c29985151246004c467805d0a9a172c2b68511063a22242d6826d1959144628a89230026233c1718d55183e144455a453390da14544918013119e0b8c55d8d628a5700c449945158a5624cc01888cf05c6122c28a8367071d14ae295852d88762e7a295c4530a2a0d9c4c684fb13820a543478617174a14a4050846c8a2b114c5c6857f074611b415b89c9014101764978515119e00c4554805c8a4b074400f4515926224bc358805d80ba27044504511805e00420bdc17b05a514360198d9683e307c4071450986f619c41c143bf887a0efa1b6c0b9105d04ee19f813b06d9140e40688e7121e34cc38a440b8816233a279ca2f060108d62da8a0e83b309b40ec405d80ba24ba045c29f0021017603e893100ba248c11a8af701162aa211ac05d124608d4205c013105d10261cf857f0a7d017602e80311ade1022098c5b5026110260188235973a233a02ec93112662aa4382882f046a02b402e8aa70812233c205801e89e30d9c4c64409864a102453082f68817397c42780b91776102a277c453058e39ca205c901008a0a344c5405d926624c4554882f11122e74467805d154e062413489011702102c392884f129e136c6f182ac890f0b9c3144235926634b424384ef06aa0c3c11a44ef9266121c4448d2d109e20bc467840b00b9121e18c8c8905ee16e4530440b8172062472287430daa335c553890084e71d1c1398d411d390bee32b8633117a197c243862b0c022514491880d11ce243c417801f04ea0d7c17d8889008e213c3f0899b13ce051a023c259008d0bee473890f031225f46fc87430eea1cdc201821c85f3080451a8d60845f09f4117421f86d210ec2a1410b862e102c20a806b021609f47138239129a07fc17d82f9043e02021d5c3ab1c2513263e680f78026239427787cf072a0e4401887b101ee132426d80d108d903de01887b109de03dc3e744ef80621ec43e3801311ca13bc3dd865307ca0e441f782d9019232fc2728d2089df00c43d8801311ca0e541cb83e507220fbc1f8846d057a02bc251824b09dd03de31f80f689df39545a944c987ca0fbc1f887c709921f1400982bd11c913263518b9c83cf15240f342458a92091225ec549177d04566ac811484a7152412940e981d2045225dccd3022912c6510811482ef15240bb405580aa0452256cb43022912965c581148937287408a448d970a0452245cb87022911ae5ef811488bb2e9c08a444f968e0452226ca690229111e4e98114839b073408a41cb839604521dbc3b70229110e2ea8114887b14b408a41c7838e045221dc573022910d62bb8114885b15e408a442b8aea0452213c5490bb510862b081148803158c08a43d18abe04521dcc5490bbd0ed6295811486d3149408a43678a920ee21a3c9b502290ce60d685271ce90ba63a489a50e8e25c417482a482b722c44a283e3129e056a11ac64b0d361a7411a8af305760bf211ac29f05760c020b2c63307a1056e6a08772822b24d43a08115068e2b5449641158672)) (q (ReplayFast.packedGroup 6 0x3e41ea81bf0a890f563208643075218342dd8667001a034423743cd8c8221a438342338466190c3208b4b10d616ec49386b10afe366c47f884d1abe0e344438aa108fa0d221c6c26d031233947224233905a190c32083a9046634821c2c6430c82182c29f85430b7616f4122c00f1cd908861c683cc82972d9413e8384822b125c34540b5893a127c30b40759036004c43d4073871a05640044043922e01cc03a80430c4501d603a857f0c4a01ce08a80728087010c48b828504b2232405a891e8213123c24b8468813f10ac1b48a4a8117107c04f840a80ef0d2433e4075848a20a2039c2d91135010e48b80730086226c03a8109123d01d603980430996226a039c829085a23ec0a5889b01160c8446483df00e601dc03a83d507ba0cb45428143099a247c29288670ae20882045c4cd123e18fc0a5889b052a133c045890b06d2265a267c4cd123e18fc0a5889b1192305c16a8d3e899b052c44d8917099700c454b88c8885b132c4648917006210b4511891e8997052c44d8917085a2ac211fc2bb0cf101be11f806e837b18e40de41338c7204ca016c07d005900f61af803c82db194c0b6437185b60dc2261c2bb1a39130627f86b8897f13fc35b415d89fe0572252c4ff09c9121627f84e088ff13fc26f444589fe13f221fc4ff09c5002628d8008884b1464004441f8a2e0022205c5130011100628e800882b3056400443d189ea00221dfc4c300110ece2608008871f12fc004438d888a00221c0c4f700110db627c800886c7132c004436189a600221a4c4d100110c0e21f800885d3133c004415582aa0022168c4d500110aee266800885131a9400442858d6a0022139c6ad0011055e0ab800884c71abc00442598d52002211dc6b3001108be20a8ce08297245c08ac1150086111a08ac25905ba08bc414823b1216002412c861d022a219c212841f119209d4449847d0eba23ec3c28d810295096641480430c4608bc0048625085a091211dc22f08f200220b6cd6d156e1884357816c822b0b7c0218114844309d466a8c1c808720a411d800904422324021801f0ada09d44498cc71839088611d800910520884122c47d11f5088648b822111bd08ee11d822f922e1aa435a822f123d08ee48b8b9d1052245c46480130062242c48f861f197e32bc1b383c505920b42117c031119108862bf891683ef1ac424341db8e520762045c0131051010e0218031127a022c0b6843b1a210696145828d0c2e193c45e416d8116010c0b68031088e24f20b6c043006224fc045815f08a625741df8031127a057c229843b0f62333c1d7866d0935056e1e884a50b26126a0a5c3a30fa633e42948cef01ed046e51a82590acd022e0218031127a057c08d890901160a8435c895d02770c0c098813b0cda16ec4a18455057904ee09883a30afe29f467c899509ae13146a9411b80860eec1b3838f02bd03060c485c8814302e40a6803117920a12048cdf50cf216e434b408b808600c40048837159e00c4553893c8087010c46986b9154e0a22021c8d303ca098a008c00b01a100260a58043119e0024450831d183e002445080110086233c0a5831d01160282046c0cf0119022e0cc8ab480ff0d8c4bd83af03fe1f5c1c6846e80bb0814326841680130024021892f08762f8c3124009925e010c467814b001222e4185805d126615343258355048a1a6c1b0808b03ce0bf415d81af00d608ba02ec043119e002445c80c10ac621b42b6805d00fa19fc31685cb012215643da87ad0f661cac3ef876d0cb2195c251807e812300441d9838e80130174021863300121d143a186d30eda1b543f186590cae128c497807f8022168c53e890100fe0d9c467801117c6188c355838e80ff158c43685710b460da422e843b0302126c1cc882f008a2e040ed85e7036a0f0c1d98400801324bc4af8181002200244b880af029610ec053882f0172213c0d28a30801325c41b6892f109e25c40578043119e052c004823b12f609f4048400980ba25c42b1886d0c660a344af884f030a008402188cf02960854473880d00fe02a408d8c7712660d245b182e90fea25143a5800914a501fe03f811b80ba25c405780110ac621b44af8181068a24044278043119e052c48788e7101a31dc499882f0b9615b40c2802100fa0ccc0fb82770872349c2f885ab0b4a39344ab407f80ba25c42b1886d0c660a344af884f030a008403e8043119e052c10a88e7101a20bc1998c771266172c1a486350d0e002403f87f48123052c10a8043119e325c427855f17c60dea021c56310da017448788e7101a382411088b9027603e40ad88a102360cf419f827306e6010c3f487470701010e02e856310da088445c813b02b62284205892f0f821c94704827306e62034473890f02360cfc19e8633051a01f407c801108b2052c10a89450cb2195c25185a30b5629f43ba8901091212142b8847f0e7a1d244c283a102da07e439787310a4601e404880430a9617c223fc0111bc625c2205c05d044222e42b18e0904e60dcc40688e7121e21b409d815b1142046c19f833d01f2253c1c0c97112be00840c2850318d220ba139c2211172017409d815b114218cc0088759129e1f7c4b88659015e166a08dc28d0c66046a0adc011019214aa09dc05d044222e42b1886d121e239c406884f0a9204be0ad87591822) (ReplayFast.packedGroup 6 0xda4256415582aa02021d6c36d083d0e161af820686ff1d8463a882c85ff28bc17f4349869219d21b8c5251059039e57f815906e1039607280e709ed0cfe19f8cc8868f0db423a42c7865626e2122c9c1124d08d60ac8080846718cc4bb420786da1a720fbc01f1059025e04b80808307130c33c416d88aa0e3c4a1413b86c60e3c629411781720e32058c2950c2d028603b80b102da168c08b801901421a8c50786770946136c15d895b029a2f1434e875f09d21e9428540a18b4600c400c88910142098c09d8ace814300c400c80a082db168c018801902da060c4488233014319d426d82bb0142215a0c1c11700621a8c00f8a0f154e07dc26d82bb031210dc103416d8b46045c00980310ca624ac62b8887003e283c0c48df9098610dc5ec40b180ee045c00980310ca605b40c1892b1016238c62b8887003e062411a88ff086210dc21c8b810e4a1ccc4a78e2d043a0ab400e80b90162130c426805f12c21b8c6ec80ac846b00c4009865318ae2a9a0c1c0310306007c43a85810c3e08ce00c82348307045c018801903ee060c119823584c604ec7054233885e00645538909086e0aec20586750c3e16ec2da85390212314a0c1c6a3154e06242178a230306053421b8bc91bf2211c0578e58830738440c141f7885e194c6bd8891154e3844440843703070aec11a840b07020af20b6c077003205b40c186a303ee1f2439582331c222a9c1b3898d09f613bc16383ea8467045c009888703122e045ec41f7822e17ca0c1c16d022e00c4448818903061f242f9418380621d843958bc51702098c728416d822e00c400f88750b0217cc3e48761178a098c30f4117806209d4138801f112101de44a803f83ca0a04466861f0afe386a00cc65312ba07dc03b803f0032069c2c083ad05be05b200cc1f70c86190411981b1033a00641f28bf8803301dc4ae803f03ee08cc0ce8bb303ee08cc0ce849f035a06c403b80190306257432186410c56183c3588a0d05c60c841a3867d07ca2d7c3cf826d01a6172c16881171a2a0dfc45b87be846701dc4ae803f0306091444f886b119a08cc0c180190ca601dc4ae803f1ae6233432086431696366c426840911fe182c29f840f16f220b46af838d110d09160fb824503360e1424fc077003207dc305857f1bf90e1612281f7035e066c3dc87cc848b07dc3218641048a10241c2818300ee257401f8281093e2e7442f449f83ee060c03b895d007e0a043208643048a10245ce807712ba00fc32280ad051a07dc0c08c33118e127c410440980ee0064305840880ef257403b81958062234a021c043032904be021812e83e3010c0f8434180860d021fdc04307f50f4e02183d2873b010c1ce40498086012212bc04304ad13de021895689eb010c3bd44e580862922271c0431d391386021871489bf010c2fc44d5808636ba269c0431a65134602186e6899f010c37544cd80862712265c0430ee9127602186c0892f010c364448780861dc2235c0430eed10b602186ce879b010c3744079808601e21bbc0430ee50cb602186ca81c7010c53a4077931e038c0c1801917da01da155ce17124d065e482818b88fa20ca071c183065a07dc49383250c82190c0cb81d1048a0064071846b0859038e0c1832d114a191445e828d03ee06041938853124e030c15587430daa1cf43a48325111a1904321819703a20914335801912ba183c30586531066038c1bb8b0e81c7258c021828d102223bc1cf853f0ad209b40ec818b03be06d40db804105a60cec071419790e2263c0fb81a9032e0f9203bc23b00ed0cb65a681f680331904321895d03ee14ec2dd800d001e060c5a580190f8a0cb45e18ab116990cb60fb86430c8216ec006800f12ba060c5a580190f8a16f433082a10366121c5f841f78c861904322860b117a0cb414681f7079a127424b85bb0b7a003c0068bf916be0e440c4826d0a8615fc3cf8b55093f02fc67282aa892f060c4ae8031065a0f3414084970c86190430585450a8219f42bf840f1d6d0a063588280893b125c1e6895d0062060c32186410c16194c5a58d731399125e0fb832d12ba00c40c1860b0cd2150424b82331199125e02183cd0c1619a42a0857f0ad207dc32288bd065a0a344ae80310c1e125c40388d9118e21941938325108e2204061818904da209c155873d0e862c243a486d5036a077c0c5804105ba25640f84497879a19944ae8031173a09921e6c1830c86182c4938bf1131e15141cf842c83ef060c32183cd03ee2fc454e848f924e10b6482847b10650f364ae80310c86190430588d316e6160454a43ad93b2225424388a4865b257401883cd045a234c4ae80310306190c320860b172e323c3348321065a15145b983ad01a50f360c186430c16227c5e188a50a8215fc1c2c89908f620720c1c6430c82182c1d481830a8a16ec334800f001a13245b983cd156a2f0a0c1c18307090f560ce83e4870b190432183a9085a0e1429d800f09921f141e68b7506420f5433e8a8314e10f56358898e870b0f54320864307521834305853f0a860e14333866108de0adc3108bf0885b190c320860d005e003426b846e87bf2dcc1eec00f001a13221eac6410c860ea430583d50a7e150c0d383cd17850f562c0864114e21c1a068c0f901a10f36320864307521834236860b0c82190c1d482a1079a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c1ae840d013220cc0698927004e071404082db06b22c540e2802b06f600f411a402b85b60d6458a802b064a0c8c1858d8d00ca24ec42988bd006a2bec1b6803d88fa013c482403584e60de45728145096a1fb43f3842f0f4a11f4285890509d2375a015c2db06b22c5402581c3038a00ac3538273006a0cdc01e829b0c962d0417d810a806b012c6d58063006900f623e890508e61552015c2db06b22c5457d838309f625ec07a803d066e18fc50281a9075e2fc421385990a89009e4388099081a0d7400580d3124e070c0e281b505b620cc013893b00560c94030837b162a21c4005835d0132103406989270106184c1a9408383420b6c24f809501c100ae0da81c50386034c013893b0772249c16d883300560184041832712f60dea041c0d3124e070c04b80830c2211543e38d8917e2269a04bc29b0c8a0c3c17a408381a6249c0e181c505b6083400c808306f6039c04d809681cf0064074867a8107006406989270386071416d808306f2039c04b867501d31684538409780322fc408686170a6a025c0f540e78032078458a83af1cf629c433a809b8a620b3a041c83301a6249c16d83830cde020c2c18702810736242a383af162900ae0e282db04760aec0418235059a2bfc01580190cea2fc422a86170a6214d40f54027927a0b6c329809b06a203a4185888d01ce009c48240e78c5a16b432b87dd077615ac1b380e681d30dec1be84bf0469026e452807d106622f4146809b10a602e4114893d0c5a249c32b816515c625141f188b10b4622340d180e9120a160c45740e991de121c3cc893d0c5a172c493856b01d21ed43d7874b0fe2052e099842281d3154c28f8dc50f8d026e49e862d05b625ec04d890506ce03a43ee865702ca168c44681a318a103a62b5893d01cf13b4274822308e9034e45281c5106602fc069893b01d224f423c823501ce11ec482814b117a0564191888d0b5a1a4c0c0805082b30cdc0d1805082970b6c1a8804f1629039e16d837b01ce0cec1a888bd051a097c0a5888c81d320cc0e280e908f209ca085cccb07e6109a074c35905b60e0c23c823481a720cc0e282db01a622f41a884790105034e22c81c505b6034c1ac86a70c7e2814041827f097a109c1f483f3090a283a069c1c501a60cec16d8beb0105034e07488328107020c040409b85b6009e02787c6801721c41ae80990016009c49380d3013620cc19d835906a222f4074c8a5127a1e345d640e1864a36b2069c027124e21c4419810b12c5024e1e884a0804f002c438835d05b6103404c8833004e24ec030809301360a7472d850d01d2142426d815d0575026e16d82d2812720cc03082db05a60b6c72d8d891675020e0ac823b070501864528351117a0d6449e863915fe0cec49d80d30fea1d1c3a58061111a0a3417780e1010632d44294083864a136c0a98d8480c30d4445e828d06b224f431c8aff01060cec49d845905b6204447782ef01c2026c429889d064e054c092806101260f2c6d5409b851a02e410181f080570aec04d8400804f002c452887106ba0b6c2068099033e2234013833b15fe0d641a888bd051a058c01581590296100404d89e482970d6449e862d06a222f419d837501a61fd43f7874b0fbe0bb432b81ed0b461582015c88d0ca60b6c01584b510a60c8c25f814a805722346d480830055058e1a8835905b6223457f8da901060cec251802b917a0a3449e862d1cb6194c03e881114161f743a489a502660bb40de86870b1a01e439881630ca1009e0cf888d05b60b4c30a8e5b0342078c013802b08d9097e5128164833f085432982db08a6369c6c488bd03c616b44a887dd134a034c58a82d3004e0ebc59d86130102151423781ef0b2e164c12f40d386760d645d6893c80171b641ae829510e20b6c20681e300160afc1f88b7119e1002e1ae887100160b6c14a8da701ae0d5c0cf82e1063e2cd410882bf086a114c06944c3882a2b4221ac52f1cae185a206c87115fa0d721f8c7210ab90d76469835d10650266419809906ba234a074ce5b0fae00bc641409990e20b6c0e380e9086a2bfc6c48098875702d4250435d8062007c49e410b8c26042c72d4035875e06a401a42fb83ce0bea1a9c5bd1b890bee3508b410c8e2a3a137c3f107de0f9425282bc847b0d9c11bc453068d01263ef826f0091022e0458af90d39036618b83af00d600d406c8237001a16fc1d58ac51522026c3d541838c8a060a112cdc30659047e40f8817047a03f2085c1a905f5041e1b48540820b033c1f240a3892e1e6a03fc99915510176185805d0616041c13e807f020a028c629864f01e20d74033806b112e13ca051ca3500da1ec40178e27004e08e40ff840d0146020203fc107146a0c2c31d815712f620dc1a987b100fe3902083c107082a21fc6294107820e0c2c13e84c2820f0d44085830b05fa0894083410b81e2042c6294107861609f4083811e821728d408587b0823f28d408f802f0f6113be26c84c718a5130e51a8c210471024638280910ced12b621d836908410e1e0af88d685e702e441b42d78b062822012c94705ae20dc1c38013125600941b2855d019e0bcc07b438791ae0e1c49e854d1505127e57f8b0501010e1e41b847d157e2422012c9f7128e0e1c3d84023804a008c156426f923609ba207c2bb0ce9102e16482068813) (ReplayFast.packedGroup 6 0x9a0fec1fd004d08161028026864708542e1431d8b72009a18cc5b7004d01ae0358026840308040134317865e009a0d9c2150365084610a821080db01b401343118b7e009a118c231004d08e611c80268617085419a42fb8b7a009a17ac319004d0b9e18880268333066401341ab8356009a0d7c1af004d0a0e141802685cb0c8c01342e1862e009a16dc329004d0b3e18e802684d7010413542cd86a2094a12ec25d084d0afe2978b2a8407080c013421380323a2a0ffc1ff004d076e192821303b6009a122c245113d0a461a1802684270c944be8026812b1f7c04a41699066084c0b4420f886e15c413a8149041e1d743af87850f4a2e2457a85c50b461a6433a84e91a8d084e35186b1052105a64198a1910660afc16e882100621c1441b82d9103a084c40c827504fe1fdc41182c9184e17145c487c90ec21d1c105881702d238cc40f802707f63914388882c857f188c41942b38656009a109c83305be084c66c8836842720cc16f803104262082133c685067e1354133832c852320dc018882084ff20cc13f882104c600c438288370816336213fc263173909be22d898484bf168c2d68c5f0a89091e0d8842b151509061b480b0847f1154058423d942e009a11ac339004d070624184ca835b3034013406988a612ea00dc069104209d40d6801b105906b60a483730eb21f7c18d8027096a197c2d18a4f0f0e344c63d898708ee068445e85ff104e06b471e857f160e151a00dc821029209d41b987590fbe0c6c01384b50cbe168c3af87a50eba1e143ad8727006220dc32981c1104e15fc1d18a7d19f2006c0578ded034107061dd84370ae2345428585c509d226341b381c08433059c0fc42178be609042f441d78b5a329a0cdc57111fd038e12c844680bf066c01340399b6e237430a8455082a0faa01bc571104d003e007800d0725005e64f895e802b006c0134007887a0e5a001c2690ec20dcc0a0850106d61cac3a38a87031200040eb803901c50006280818904d2001c000895f1d2a25cc0014007806e09a45e2850106d6082c0c48243000e1f943a18d3d1c8a0a9400b8291051e293c25384b3104613da003c03703121cdc10b8219002a10142d4805f0dc61b7c372882310c6329424e86310681000601b826906e60504280836b0416062411a83cd065a1cdc4f18001000e218c15286d30fc600c400142358a0209a41b98141006e06241b5874312be00c4071400386d60dcc0a080371a7a000c0714007879a278c00383d709a228aa001c07d12be18cc14685f507a5000601b80030002005c00a82ad0e861b4c39b87e3145634f41e9420d84da1b6a101c01913d1023617388b280370834101808d015a006c11a823d08fa2fcc483423d8946321211ac203191e364423183c70f2a3a1a114c01f1031006e106822300362062111c2e51165023614b831115be02343258e8f04021f6c17c420d83d62084101820d044611f446380e70afe282429483ee844707ac62e8c8f094a1e54082420d88aa0a1c72e4203833206ac0f581f18f9a03dc3e241eb863a0b8c5b38a83050a07ac0f881ab07ca0fbc6bb84a483e3116416183b103e107ae18e8b67087e300c0f541f1819e09ba0f5c3e507de11fa0f3c5210b21078e0d088a4838f172c37641c38bc6009a0d0c1a1115200c444a81c300a101560e3805482b70da40ad41c1895a30ac22e41a1903a0ef40e081a107762254009889f0c3e10ec1b3847d046d07861af8046838b0c2c01341c18382070e0d0847d103907061428259112a00c445440ab815611420d0c1a1112a00c445481c304b21a8c45388990afe2074009889f038200a406d84a300b6009c1d1845308da38345e287590fbe197c2d1854719de232a0e1caa71131068e25a81a28383161429287eb0c4906a60f38306834705244d941a186de22620cfc2850c45062e1428a8283070c9401341718da61f8c4a8416389d6342a0a7c141029e0f320aec249048d025e04b88cd064e194c4938d730032032426e8c0f023319046d04097812e0c9c0f2832711a5025e08c809709b61ac406440978316025a0acc529053e265a08cc279012f025c00c81191375051621c85f28233098c469409789b603e411d8157012e060c3208643057a136c33e8aaf0832270c212410d8c9a0a7c0b8410b85d21002074cb011461039e1d280cf08d903861448e1081a718bc31883768193006433c409b8032113a04cc4530a29025e11d823e812b0f8c4588d41128a0dda03acc6909a501962948e6a80c30e8c22980db08da128c057824a809f15fc1a28ad705661892015c147128a010c2598762804f0184015888f009e206c43e87fd00ca21ec03a84c1004e221c42c88930eb2253c3ef8095096a12cc41d80c910ee051c4a28042812b019443d804f1036009c42c88930eb21f7c03a88870056223c446847d0cbe22042d1857f0fa60e8c5cf853719f1020e16e848a80cb223416e804f103607045c6888c80c710ec24d4061809e206c23e8063111900ae446865300560184031caa71101018640d847d009d01461428b9c809f22340278c9305ba2232027c88d10f600c4448825900ea221c025caa7007b08f422340358c5e171c5d4402b911a223c08c8d7a804f00c42928890801721c40138e9306ba21c400581c5004e070c41983f1124e01444b1402790e2)) (q (ReplayFast.packedGroup 6 0x20540e78b9d0406235a0e7c93d029203e40e882e705b20b3c46b82dd0916073c05684a3127e009445482f304950b9e49e815f125628dc2a642d9927e03e40e882cf11ae153416e848b039e02b425a80251152378c12542cf804a22a449f822d91ee2054101c0950eb2266c41b4095929e02520a4c93d004a22a43298019040608b45bb8aa9029204c40d6857d106d04c63b781311c0908b600c867902321dba101c019127a0094454892b018608b46fa86790406046462983b305020b1e5de88d6850305245e4422d804a22a449e815f0501067e49e8b9d070d055e13681890b5d044e0ab802a804b20dc49e822d058e057c14182c7022600ac0a18015004a21d41b2826d121215c402289c104c62aa44cd8aad0eb206043ef8b9704a20c2c251819e858f062c46b42b7998e2bd2116c22d11ae057c49e8acf050715fc02783a30c4a035415b89c8845b24f4171818b08fa2e3448441cf85360d441678da6832308ec20740c7838a312c100829f00760bfc141823080eb257c0c681851822304c03a40058322001406341b183620f520cfc1cf08a628c41e380d4813b138404e832c824f0a2420740f3874a0e5206ac0cf01ee3642046c91b05260ad44a280d506ed012e1b48019045a23f4058402b90a6012c311802b10aa1ac4351808c80570b1c079802b04b20a14046c85700622102015c08d107215b401581a1002a16b4136804b102e049c42b86ab108231d43ae878515ea2e3442341278056068400a85ad011a20e4136804b0c5a1d542748b8d108e0d9c273898d109903ce02586228057012c07988410062215c09388410062215c150802a81e7012c0cf804b171a03cc40b42cf82ee29ea163c43b0c4a012e40b82dd1082004c42682c705b200ac12c804a8057205c420808d107209d40d088430ff205344498759129e1f7c0798aa70d4600ac42a42c790ae00c416e8840811b0234420803110ae149440b42b985723482148c05f05210b0e05780cb019a22a475d87b0857328c40578465019a159c75d88a88533033c1d2861306b9044e174811284ab0ab44b8818900ba230211ec9eb079908561218e2c84270a3403e8633095e1f2a000c2690312077c52787e90ec21cac00040ab8c660a3403e873d0da61d243ad87e3067e30442808a0b12a20cb421684b3094e11ac290858b130a02ac17841df831209a415287430da61b543ad80018002077a0f8c01302d107ae25782a904961fa405b87610e8e0e744af41ab8172383a0ccc835002624a20bac2c90d3904ee413801311fd0456146807d0e9226142c783a08123317c17d8544802b0b6431182d9002a04540488175033211e409d4199802a0b3c1be8199066a06ac472419982ea11e408a4175802a02440af8821052a0cba048c015022a1aac0488175105a11dc5c74175802a0454009847d171a23fa0b0c8c70d62241a048c015022a1e3c410407f8afe2a2a00ac11500fe058416788211b92013c03f8161059e066446380cf05720acc08a8091002a05d20ccc07f02c20b3c410847d02290586048807f143e33b40b08b9682eb02cc4a1409185b205d404882b3047a07c406781ab058505d654b809181220664163817503d6159a0bac091033206ac03f87c4812302441738b96812305d414a8091191d05d603f8115053205d41678e2a82eb20842608aa71b9101fe08a8365006205d403f883709823852048c0cf0ca101fe0ba80310566194c048807f1212084c12a87b08427033c0d58d5082eb0a540ba417b906a006c40b4175822a084c00a817b042a114c30b864702e90b1e0d58199072909560cc8b96842b19244c94213856618fc35182c705ee37dc262831d07d505ee16c86230c16084c08a86a3002a28a47478d2105b205ec5cf8695131a0f141b3421386ca084c0d5819903e1084e16c8295191e033c00384c903960b4c4cb86910c45045616c8115024f096431141159382098c1098215006224fc12a892b024e033c08a87b108a60d0e14c8dc084ab085422c815e842b084c14282631042235416c8cc1042a2e345ed4215852a0a1409d8115019e114c1e38c188427317c647413986a61502093c2db02720ba406683430c2a049c238413b82be233209cc2e91c750456306811510ae00942a68837125621d44cd875b0e4e317c296813908d208d409d41398a9a009443a82750c1a182c142803b07460ebc484827b036a0b64647825508ce35c208ac28500622104466852d050a00c4306822310be04542ca84c316e605b424c84f0822b15b4018880311862084307860b18be15142a087d3074a00ec30e8367118e27f402280af0f8a09540da898d09d2045427683a90dfa1c8c3ee858701be09ec1f181391162095a013c213004d07ae0f5802683c30784013405d80ba009a050c21501410b1e163802687633b8401343a59b8a009a048c091004d046e08d802681b3036401342f985f2009a1c1c3e7004d011e0238026816702cc013437d96ce009a0f7c21503dd0a1e1438026832708540c942bf857e009a044c089004d029e053802686f720240134379951a009a1baca35004d0d76555802686af110401343539c02009a1a1c9d5004d0d0659c8026867318ec01343378f2a009a19acd09004d0cbe4f8802686570854619427d84fa009a194cb19004d0c9650d802680cf019c013422b8456) (ReplayFast.packedGroup 6 0x5bc2b8890c805f0744105819f0ada027c22681e9036600bc069421d9b56131c237420b833e15b416241f183e205d20a0c27106d60cf41058685067e13342d38140843313ec012421585c200aa107c313005505d6493814f8062053c4eb8447006200940a789d7154e0d9c1a3836d0c4618340ba41f38c960e120a7c82d043221ac0a78015113e00c4471880b0086315c0f98bd883ef02543ac41f3843221ac0a78031004a24a462b81f30c7e083a0f9c02518ae39820a7c031004a07dc018814f18ae09140c481f30eb61c9c10a8bd883e7224c416414f843221ac10e88ff02920dfc3e4414186e605042808c11029e133437081f3079d087610c886b11c6202c2bf882d00862e7c44f421980620dc40124215806200944168cd7003d080e1af832883af0d7c01241d58ef2195a0cdc2e91a41025e05c80bf012e00aa0c3c0d5104904a6094802a82b7061c2b4815b0406075c0ea819b006d0756142861e833707540ad84790335080e0ea815b091d00ce02f8032831f16b40c7417182e225c20adc56d0ad20edc0ad84b1190107562b681d483fb14a40ce8a0883f735dc01541d583aa15a41d183b702b506fe0b98dab056206fa014c029089a017c0d7839283af15c446341d580b2067c0c385710106231a0e1c3190749068e0c481d6833f15c4482405983a20162077c29b01dd0666263802a830f00c4012416586c629ba0a8c0bb054d03ae1d381c2817702bc05c80ad80ba28c2047c19911a9022e1b68024810f0e3c1c08649011501c643f802a80df02ec05c889e809304ec4634003906a208c3fb8031004a09c42d6806f0312000c0d688330092059405080ad04b21d643f4864b06d61d1c39c833b01d638b434d82430b8a067a037c819106a16b413888230fee01243ac87c106d60dcc09681650fd21d1c39c824f12360754371806f03461a14196824304920f3c21985ee80df05943f48747049e208c3fb891b03aa1e0438b87e30f121ce413880490eb20dac1b9812d0f8216b422c807102a20cb425c8d5f0486011c22f821b07fe01ba038c1650fd21d1c12788230fee246c0ea872f0e7209c4024875906e61f042d6845900620094038808f010e087410d81870b1a07ec4b882ab039f096454c416584e21fdc41180490eb20dac1b9812d0b5a00c44a2865f02ca0ad41498533092e12bc38c874f02a201c41a74049929e01220d6c14706e61804662419f825a1384047808713f1000e0c485ad04e212bc32f8b510fd21d6439c8003042a0daa0afc8c7029223520a3c2cb12f90336066802a827b04f442f80310452009209ec87105c604f45c68864827b21c40c5847d1031046e11b802481a7114c6db40c1874605b4148409d84b6035a046c73d0fba023203cc31d07b901d6172802a804b009449e405d85d200aa012c025085221d2023c6070bfe295c1534025804a22a447b881500f200ac02e8837002609d4023818900ea24fc2d680430182180432b87e90ec21d1c39c89411d4631a4716813d04860272060c5ad054a075c3a186d30c6218bc39b87e3043a197c20184ca81430a3431981d680eb00944548837002624ac1b284db127a028405780751791028601288a9002624ac1b288dd121201142b880c100eb05340504047802624ac015819f057200ac03a881511ee009445480131256057c49f8043033e09d43a186d3008e1b543f1860f0c1a18ac4a289430cae24242d58cd7008a15c4265856708d206040ee8481075206d415f404780ea205447b80251152004c495815f127e067c13a873d0e861b4c3a486d50eb61f8c6348c3d06e6251419d812d127a011c460863312a230442d185ab09ea133453e89e3091224241d0821919ad01d6009892b02be24fc0cf80750da61d6c3f18c3d14160cec08d88c080eb004c495815f127e06b42d5819f004a22a413a88f7102a051c16180d30cb21fa43b0807506e6230409b8338835b067c01288a9002624ac0af893f04ea23dc40a865f13661fa409b87610e8e01d416183391181010e13a8bc50eb2253c3ef8147128a1074021419f802624ac27782e908fa149c18c89090fa624f20afc3170032136c0d641318fbe023207fc1c903fa2cd202ec93d11ae01e40158131127e03fc41b82dd00f200ac0e884791256122c02e80ad061a380c1a882cd02ee183401d88e105f9017603c802b004a22a423c892b00ba25443f4874704aa257c057815e80bb11e449585a30b5a0174056819f094629f4567419f804a22a423c892b1416092c3f480af0e8e257c0afc181068a2b3a0a4c26d0b5a104a098c8d7064e2ddc6f7819e80f324f403c893f058e24f401288a906ca24fc41b815f01720284140813108fa242417d8a7c8143006401288a904c6103c311861f088e0bec41b8569014101e649e8025115223dc40a8079096a080c07fc8d70a9a2e7203cc93d00f215b42b8890901fe235c16e848c81ff009411688a880f3009445488f7102a0b3c101893d0b4a16ac2d680251152052447b881511ae0714056828d0c66282c3ee87e9039e1d243a3871315e206340c280e507420bbc07f8101048604b4043834d00f21d42167c93d0292009445488f7102a197c3f487e50ec21d1c3c281cf059e235c1258e45038a02b2167c275187a0dcc6a085eb0492138a0e7c02505e622a20a4c0251152052449f893d11ee))) (q (q (ReplayFast.packedGroup 6 0x11c42f8189050e0da422b81a500c72da44104033888e04c444a803f11aa04ec36987e3104211e405f854d14b6063c2d180630066117209dc1310662225209cc54d0116075c02980dc808f20842248bda805b011c01640938a86151c3058287023e024a03bc13100ed04de2a68aa682632fcc70d40e181c2097406e412f811611d207cc0f90615049607c84a481eb03e407a402b824a00aa091c123005504b616d802a824f0b44015412186c200aa08fc3bf0055019e033802a80d701ac0154111822200aa065c0cb0055047608e802a822b054c015410b861a00aa07fc327005503f618f802a80db01b401540f789b200aa078c0f1005503b633f84c081c719fc22240258d420092070c6990049037634e802481b31a6c01240c78d3e009205bc273004902ae12c80248153110c01240a586b60092044c3550049021e1ac8024810b1a9c01240798d560092032c64900490156323802480a7192c01240438c06137a01ac5a5006900f62b6820c807300440c9403780be031a014c05f0271008614f82f8803f0da4123401b8766056a00bc1751199000e08288448003004404280250002038c0088085004a000c1148823003e20d43fb8017117a04bc015828d0c66068c0008259154e00dc13a882700fa006c0a7808d00521d243ac87250ed61f0463c8c1106e6139457481dd0be2153c2a5826f0785006e12c808705d208241578291066e3a1c02f83c7053a119406e80ff010205540338120802f00040088085000b009412c81f2800700440428025039e0006008801f106a001413885ad000222f4146863312a2068c3f288190f0a112416f882703760152000c001000605d40088365010a009400f817b0c96005c0ac80fc80030014008801f106a021401285690b020004114401780220214012864b000a000c0ba801f106a005c11480010ada00dc04f80390b261022000c2710b5a06b400081df0a0e180464c401780220214012801f000605d41b2817b1b1601942644005800605d4008801f106a0d9400d817b000a0bac1ba811f099203642c08088800b004400f883510461fdc45e828d0c66001400b87dd0fd21d243b0874718f21a141338c11054e0a941e68dc3030a278c05280a905e204540fc40178022001400f8835117a18cc146800302ea208c3fb89510cb2168c2518017030211740558db8802f004400f88350c66196413a828d0a0a2452002c011003e20d445e800302ea0d9400d817b0fee20642c080050fd225442d189a90111001614680110ec21d1c13382a7054a1bec38e80210009000e008801f106a0d9400d88230fee000c257803d008622f4154828d0c66005c12587dd0fd2031405b87490ec21afc63c868502ce05ac17682f104260cf411e80ec80870044042802506be00441b2801f02f6000c1ba803d103216043e6835700a500f6008801f106a0d94001845902f6208c3fb827500521d6461e8373067604b40f5881f05c20dd423b813b0f9a15fc1d381af06ae029c2a1841b1d1100a64a78130803f05a4008c01302ea00c401280110c7e007c093828901c216d404383dc803f05340188025002201e400f826903122854057801302ea28cc0188025003e004403c802b01720a02008c03d002200a40098175075e00c4012864707e632cc2298ba4807b00440148031004a004c0ba83af0752115432483c707dd00a6021803d0052004c0ba80b910ba092a021c043007a00a4009817501ee217450540f78062009400f87e90ec2224a01ec031004a007c45e803d017200ac07b814d0216128c0b78c75026e051a0b7c01302ea131c26c83dd006200941708202826f1d643ef8a4e8217004c0ba802908e103de01e80b9008700ac014801302ea0ba4238403d917a00a4018801302ea010c07b88ef102200f405640f7804a192c12c847108da021c17483630c2a0d7c6cc83f907b9010e0188025003e00a4009817511261d6442e8dec805300c4012801f002605d401488ef1022010c01e819b005500f60188025003e07dc4cd4029802605d40188025003e09d4057802904b205345e28bc917a61d6445e8ded0356128c01580cb06ea0aba014c031002605d40578025003e00a40c4803d12e222f4325835f03c200ac4cd87590356081a01ec01302ea187c2b482750e861b4c3c2875b112630f44cd8373067600ac09b82e9021611a4217860d17ba17c2014c031004a007c009817504ea02bc6fc8a15005604dc0a682e90759004649d8031002605d400883a3120e11f41d18025155200f2008c01302ea2b840d98031004a007c49d827503a2004c0ba80af0022241c553857f155218940a68893179228543ae802903021e142b685470b4605bc2f585c50592392a008c01302ea00c4012801f054211f41748363071e00ac0088c43022e149c0e180f68367004c6908174833f0e0401241738c2211942a24079802605d431f807882df0c4418c83dc80f305a403c84c50062009400f82fb07060dec0158173117901e60b78079117a00ac0b48031004a007c0b9c275176105be17a816f07ba00c4101802482df135c1d8407987060de403c40d9835e03620adc23b0c8629aa017c15b0416078c0cf856d07460da404f844d005e0fcc22a86490c2e05cc10e802b037e11bc53684a303de24ec41981af0172092c44b88bc805f067c2b6844d005e) (ReplayFast.packedGroup 6 0x2254014801706d20ebc1d48455034a00744f98025015e168c15386d30fc6296c4a880651156225c4c9401d804600a400b83a9000a0da40278895075e011c46a84a3092606644c98897115600741254023800a00a400b83b500460ebc01684611aea185a016c00508760ed40148017004a164c210899702f21f12012c0050052005c22e810f1461008e02788950c9a165402a88ab051a011c46a8005009e2254014801708ba06040878227094623c2002c04711aa00a400b8005004a008c306862b11e201546db84a30f7a0d9c1cd87dc804b001402388d50052005c012847108da2094251845516e60d8c07b8415006614fc46385690b0210dc42f83c9066e03ca012c0050052005c1d183a906ce03a2011c0050052005c229846d11b60ebc6ba40058852217c012802d118e15ac011848107e602bc002804711aa013c44a88c31006208401a873d0e861b4c4d286d50f0a1f8c4a2803900ca067c2a680e0807318b42e58bf716c604d412b803e806b01f415682a70a1e18141bb8945006a171c3ee81d31341009601180770052005c01981991b49008e0148017021e008c2938025019620843e2803900c60e8c6e440639042013c44a8047144e150c148885f0afe057c0c4832b118e33ec3e440398052005c012805d1a4200b4463856b0052005c01280cb0f8a008c2c3810f015e00140278895008e235446184651aea0f1c21a831500aa06d445589710e7a13b40e0824a804b008c2938029002e043c01c83af004900e601988c7009e22542a28a27050e217c08b8820804700a400b810f16e60ea40118033118e00e4143817304f2059201cc0230066231c0148017021e208402788950052005c08b847d10be05943088a26804b013c06840238052005c07b8d20800b10a4002401d81722082002c85f00c600e402388d50b56008c201856d009e225432f87e90e8e00143f28785148e1f9c3d288c310060a944af82ad051e22ac00e8053004a2082002c0050052005c0c0834500ed018e42f856d005a231c05a80630fd21d1c02788950052005c0a8882080c7008c201804711aa16ac52d865d0c66018a011c0390046011c46a85ab00fe101c3f2865e80ff0014014859b002d00e6218843300fd0016002804f112a02bc023842910be062446a8821055a1d0c36986d50fc600e420e807f805a231a002c0af0852001403f804f112a25d4214800500fe15fc1b38029002e043c02388d50b56197c1f18093019602ca03fc57f118e10c442f856d008e23542d5804f112a0a2c300828d115632a42e285cb014e01fc02981d70c3a094c169821502ee086407a8306816b1804218804711aa16ac05a854d0b9632a205ac04f112a0a3445586010862011c46a85ab1952029e2e285cb00a6075c06c4005815e10a442f856d0052005c087804711aa16ac1fb804f112a01f44618803014e02d45b987dd0fd21f943f38455134a1d1c3c287a5054e25c415688210c020a3c0d288ab031a182c01281c7000900962b685ab096610cc5238a670bd2085c0eb82770b8a009426984e9027e142a05ac5ab083a296c2a6861e812702bc02388d50b56013c44a84b3054e1b4c3f18a5b025d008e41083ff07fa011c46a85ab07b2013c44a88c31006024c05c823300461fa405a402381721d1c389833300460a9c080810310c604ac76a40b5808e0fb446a409387fa011c46a85ab1b660e640148017016a024c08e8ae0816b013c44a8029002e11c423480af021e032c3088a270166391442f409387320fdc014801703322dcc570804f112a00a400b80af019604444b887c50fb222aa027c04f0446217a027c52d009e14b41b388c7002a0cac02388d50b5a2084014801708fa27042a6862d0499013e0148017009e00cc066407f80a6075c012407784f2231a023c02903ca005a019c029002e07941d1857f005a00cc3e98a09021e11c42368491082a0492019c029002e079446a802d096a15fc1d1860b0c22184c2938529104a2a9c2348e8f015e043c0768895045e092c5b988ab021212540eb81a9004900b62bf8029002e0e8c0b680db01a60d8c0878b730a4e150a014c8c3100604c444a807d008e217c019856d0052147c3088265118e01dc46a8261154e15342e5862d005a02543d687ef0e5a1542016c131112a011c42f803304ca231c03b88d504c22a9c2a6803d1626099446380290a520e5c1d382610262225403b88d50afe149c308851f06ae06bc5b98ed30126168c078802d1155018e09c88aa805300a470d403f8ada09ec01a85f1037210e42664029808e217c019802900ee235401e882108f204da014c131112a00fc01488ab11aa18cc0988895051a15fc03f81810a82168c32b87e90e8e018a03fc8d5005204c444a88ab0776011c42f80330ada230c401807f0c660a3403e83db0b4a14844a285c70d2607543ee80c512ce1be40fa804280ff04c444a895f0c6604c444a828d006601f4461873d0da61d244d287e3056a0a4c1548487154e1e640a5854c805304c444a80bf018601fc2bf80290f8a193c44b820100be150c2a083990b460bec46a84b90c2e02d4225830708be1e243f18a5b03ad02fe03f857f042a00a432780f1112e0c1410087c480ff06bc03f4029850e00a407587c4806710ec30f843b0262225401f88d50066060408385a304c2153452d87e90e8e)) (q (ReplayFast.packedGroup 6 0x249c03787bd0fba1fa44b389a50e8e2d8c5fb800b026a15b401c8a731a8218143a6815d069500ae01080050972249a010c003001205b41d1845301b60594251802f0056039c6268021027a172c2b6825f01b209441368caa805718b406980af01b6128c00581e30cb2092c3f487471c8a2d2445e81c5005500be229816502da02dc08d808b00e6003c01f807e80130dbc49d800500122fb4011c3a308a6036c06980e7189a02c42498125020a10540d88c4a8043069c16b400997da001406980af03c6002c0048e450da602ca004c00501a602bc0f1800b005e23bc40880db00c222f414d8351038a2c2c09283f70012014c07a83008013000c25a8ded0fde01f457185cb0fd2058c3a38034800b0dbc01b8003000a24ec010800b007a0022010c1e3106623bc4088023124e0aac0058021117a002401cc00312e21b4c3f1828d00fa18b4650808d095212dc3a489a502662fdc4a280a280430d440104023874601740608471004611a2002cbeb0009004614887c6800b249c0fd893b03c6002c00880050312028445e8351021601c406d810d0185004606280d2800b14a41d1807500be0a442a284550332168c008846f117a02bc0b84003800a14b40014005800a000a01bc0fd169a2ad2019c0190cee03241d98bf0806301140f140038066241441980030e150086089807500e20ca40f48b49024201b413e8031004100ce01983bb121a0edc0e681cb0f8e02041d3804d044100ce41980031cc900c638d8238805300642dd8348804f08ec00c812701fe19e2012c23b004d00460788025022a28bc06e4007803200c2001c0030a5a00160418004800711640038003003205a403480290542004400e808500f6024405680988053000c01481e2806316ec2da83ea800723bc0038003127600c4005818906d2028407988bc8063001c022808706d200c401c80b703d202a41d28b49066e0f92018c833008a001c1b4809b0b4607a422a803300ca22f430b89511cb61fa41d781af0e8e150c4b880af017200ea003c8ef000e05a40058031032a0244025890503c600dc04b838c806f194c23e80e8805300642298240800f000c49d800b032a20cc3168007031200dc01485a3031e09b405080af017227ec45e805d0226015c08581288053002c04f89050b5a0a8c014403780160624017862d0062204403e809b0b46296c3ee87e90fca26943a3872b0f0a2a1c1528333055a0a3c05e81d91c5e1bb2003c00b005e000c419881112760da405f80070b4607a422a816d0066069448288bd12a21f743f487e50e9226943a3878512be03bc0c6818500c5001e49d8003106602fc1b483a51cb602ec4cb80d5032a002c017881100fa0da42a28037117a0a344b8824b0e7a1d0c36984a30e92269436a87e311e2301c0998951128a01042d58487090222c41d4859f000d035602f87c6817f002c017881100fa0da404d85a303d200cc45e89510fba1fa43f289a50e8e1e146038be112be0ccc20882248137027c381403786d215141d28e5b006d026600c80ff017d02461d1809f089a2fc422a8a6d037e026a03dc085004d019e17d83a500ce0242035c5b50579019e17d8019056619ec1c8846706490016002800180020682022c8330022234a01dc45300ea0da40328199132e11bc6f08539072209f40be82308053062467f4003800614b40d0400383c601ac49d80ed00f60a540018369007606740e5817f03da0264469800b106600bc48282750b5a011403380290286266c3ac875b0e661f7c380821b0cbe03ec06f4099857e007a03dc36900ca08fa01dc0ed00060da4067881111a6002c419802f120a09d4022807b007600a404c8143078101ee14a836918be11f403d40cf819e035204cc029052a0b0407b80f880f7040c00f805508a6236a00fc3a907be0c442a24003813e113421581fd003e317c1ca824100061654191406b83c60a5416a832f06d2114c04c819d039605fc21a806b061201ec10840f3853603ca01cc0b700ca00e201dc43702920f243e484b50966129c3b08739028222f41078100806f0da41d28037007638d2081c065033e0e3c22a83aa82030a5c02982c111fa185a07bc369052e03ce029899681af2b2441640418e3e0f3402082770d8901ae57f80810392035a010c129024601b403580f1169200843e340e99276060c11d80e88043193401040ef84ee0512076c031003903a615d83e081ab03543e240e396020386071847481bb02040ff82fc819711f441a40078196396c003853d0f8d036662f8334814f019405340d180ca086406e40c581961f1a061c0f7169102fe329889d0cf102d6066812d18be272a059c7e3063502b643881e3022e2412054c0550152036204cc7210132156a023c053008d00260458113016e01cc004841f007e0c0c08f80dd014f01545a440a5802a20ca049c83301562702044c06500aa0f7203cc079173900ae3268205082d00960788025005628bc11582fc8073067c01c407f80aa037203bc08b01b900b614a802c80b7016c49d406784e20adc2bd406380fa06f409984d28027004c0ba404f86ce046a023c08901b900fe05280808073021c06e403388aa03ba016c01103c500a606680ac804b019c015401d91a600160148017003a2b840148017000a0074087821e8047032c1ca401d8046001402388d5009e) (ReplayFast.packedGroup 5 0x280110006004c419800b015627040004003800a0004005809300060014005804f002200b40078005800a00240068007011d0036008800903e1001e00280030022001c0048271002e16b468f87e50f0a00340dd8048801b0024008801310662fcc00040098006001c0008011001220cc0068271104e15ac0b488350b5a2bd43e087df0636197c066859a8013000c00380010022002c016847d001210a40068271027a0d9c02c898d08a6086400a890700320d0c30b8ba5030d0056008800718ea16b43ae83f50f0a0e2a004c47d000e0044482800901b6128c02d400d80020a0c008400780060004008800b014a004c0068011000202940098015016a001c23e80231209003e0b680110016114c08d8165001e022446d4001800a004400080308023001400e400d809e001462f83a302da030411a80cf104a007a005c00501d9001e159802a800b0034002800b0316004449d800500160a5400c89530036001a008c0050016062c006823b12750036002800b052a0b540068087016e0b4c001808b00ee031c02a825b084d0036002800b031600440054005800a01e4006400580160b5400686230042003400283650d62032c0b040218006003400582d5000a0d9c010800300160a5416a832f000a035c2d684e708f2209a005c00b00f2002c0288027004a17dc23e8027804a0014413847911fd0096001800b000a0d9c16e8021931a114c31280e101c61264723400b800600340058005120a0d9c419811b0e15002e002890503c60034419800b004224ec0128117004d00860f1883300160014482800d00521c2c00185cb0c5a0014005807d11de20441b38021012a1fbc5924029807a000a010c075000a09f4001836708a601740b28ccf055e0d0415e83d1131900360cb8005800a2ef40028021004e08ec014802f00660c8400d8119001a30bc61640338006008401780050476009c012827f00320eec037881111de078c0198927061e22f4146800b031215b41368e4503b61cf43a287430da606e40db89670dae1b5439b81e7071209ac0ab804301ca00d464684a3095619d42d184ce806b0f3437986c2805f001411d8029003205b415d806b032100ae17d806705323132010cbed000a00261d1801908a631fa002c00900a224ec00180050042002405b808b00e600fc03b80c700aa02742134021800a004606c8003007a002a002c021001200140158833124e01bc25c81e3016e022c0238073117a00fc11980d100ee168c2d6860b014e03ac1cf80108057000c0108009000a0d9430c862d00562044477883303c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462517 : (runProg 6 (evenMask 217) (s2462517,get4 s2462517 0) p2462517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h56 h58 h60 h64 h75 h91 h107 h114 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2462517 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3907,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1054,(R u37 Z1913 37),(R u57 Z2925 57)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4005,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,Z1220,Z2276,Z3229⟩,⟨⟨(R Z677 u30 30),Z4107,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1496,Z2444,Z3434⟩,⟨Z864,Z1656,(R u114 Z2688 114),Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3945 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1106,(R u37 (R u7 Z1971 7) 37),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z370 71),Z4027,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1288,Z2325,(R Z3263 u123 123)⟩,⟨⟨Z700,Z4131,Z700,Z700⟩,Z1539,(R u57 Z2499 57),Z3501⟩,⟨Z902,Z1751,Z2748,Z3757⟩⟩,⟨⟨⟨Z158,Z3965,Z158,Z158⟩,(R u7 Z1139 7),Z2050,(R u121 Z3136 121)⟩,⟨⟨Z457,Z4064,Z457,Z457⟩,(R Z1339 u122 122),Z2358,Z3318⟩,⟨Z768,Z1557,(R (R u114 Z2589 114) u122 122),Z3566⟩,⟨Z944,(R u44 Z1836 44),Z2799,Z3827⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3985,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1182,Z2148,Z3186⟩,⟨⟨Z599,Z4084,Z599,Z599⟩,Z1431,Z2377,Z3373⟩,⟨(R (R Z809 u76 76) u79 79),(R u91 Z1597 91),(R Z2642 u123 123),Z3619⟩,⟨Z1000,(R u37 (R Z1888 u5 5) 37),(R u56 Z2860 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3918,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1064,(R u101 Z1932 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z337 7),Z4010,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1233 u120 120),(R u37 Z2285 37),(R Z3234 u64 64)⟩,⟨⟨Z681,Z4113,Z681,Z681⟩,Z1527,(R u44 Z2453 44),Z3445⟩,⟨Z875,(R u37 (R u1 Z1666 1) 37),(R u37 Z2703 37),Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3949 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1111,(R u101 (R u71 Z1997 71) 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u1 Z396 1),Z4033,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1312 u28 28) u58 58),Z2335,Z3296⟩,⟨⟨Z704,Z4138,Z704,Z704⟩,Z1543,(R u121 (R u114 Z2523 114) 121),Z3512⟩,⟨(R u114 Z906 114),(R u114 Z1755 114),Z2762,Z3769⟩⟩,⟨⟨⟨Z164,Z3969,Z164,Z164⟩,(R u7 Z1149 7),(R Z2060 u120 120),(R u121 Z3143 121)⟩,⟨⟨Z483,Z4068,Z483,Z483⟩,(R u91 (R u75 Z1373 75) 91),Z2365,Z3324⟩,⟨Z774,Z1569,Z2594,Z3589⟩,⟨(R u91 Z954 91),Z1851,(R u56 Z2808 56),Z3832⟩⟩,⟨⟨⟨Z288,Z3989,Z288,Z288⟩,Z1193,(R (R Z2164 u108 108) u122 122),Z3193⟩,⟨⟨Z618,Z4090,Z618,Z618⟩,(R Z1446 u76 76),Z2382,Z3384⟩,⟨(R u1 Z819 1),(R (R Z1627 u28 28) u30 30),Z2647,Z3651⟩,⟨Z1020,(R u101 Z1892 101),(R (R u56 Z2880 56) u64 64),Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R Z3933 u60 60),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R Z1073 u69 69),(R u101 Z1937 101),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z343 7),Z4016,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1245 57),(R u101 Z2307 101),Z3241⟩,⟨⟨Z685,Z4119,Z685,Z685⟩,Z1531,Z2475,Z3456⟩,⟨(R Z887 u50 50),(R u101 (R u65 Z1692 65) 101),Z2722,Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3955 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1124,(R u56 Z2023 56),(R u57 Z3111 57)⟩,⟨⟨Z443,Z4053,Z443,Z443⟩,Z1322,Z2342,Z3303⟩,⟨⟨(R u7 Z719 7),Z4151,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1547,(R u114 Z2568 114),Z3524⟩,⟨(R u114 Z910 114),Z1760,Z2773,Z3789⟩⟩,⟨⟨⟨Z186,Z3975,Z186,Z186⟩,(R u71 Z1165 71),(R Z2086 u43 43),Z3155⟩,⟨⟨(R (R Z487 u73 73) u76 76),Z4074,(R (R Z487 u73 73) u76 76),(R (R Z487 u73 73) u76 76)⟩,(R u91 (R u75 Z1384 75) 91),Z2369,Z3331⟩,⟨Z780,(R u91 Z1580 91),Z2615,Z3611⟩,⟨Z970,(R Z1869 u108 108),Z2817,Z3841⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3996 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u56 Z1197 56),(R (R Z2169 u108 108) u122 122),Z3200⟩,⟨⟨Z635,(R Z4098 u60 60),Z635,Z635⟩,(R Z1472 u30 30),(R Z2407 u43 43),Z3390⟩,⟨(R u65 Z843 65),(R (R Z1631 u28 28) u64 64),(R u56 Z2666 56),Z3663⟩,⟨Z1028,(R u101 Z1899 101),(R (R u56 Z2884 56) u64 64),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3940 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1098 u30 30),(R u101 Z1941 101),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z366 71),Z4022,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1270 121),(R u101 Z2316 101),(R Z3258 u123 123)⟩,⟨⟨Z693,(R Z4127 u60 60),Z693,Z693⟩,Z1535,Z2485,Z3472⟩,⟨Z895,Z1712,(R u101 Z2738 101),Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3960,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1128,(R u56 Z2030 56),(R u57 Z3118 57)⟩,⟨⟨Z452,Z4058,Z452,Z452⟩,Z1331,Z2348,(R Z3314 u120 120)⟩,⟨⟨Z759,Z4161,Z759,Z759⟩,Z1552,(R u114 Z2579 114),Z3534⟩,⟨Z924,(R Z1814 u67 67),Z2788,Z3805⟩⟩,⟨⟨⟨Z261,Z3980,Z261,Z261⟩,(R u71 Z1172 71),Z2117,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u44 Z559 44),Z4079,(R u44 Z559 44),(R u44 Z559 44)⟩,(R u91 Z1424 91),Z2373,Z3339⟩,⟨Z804,(R u91 Z1586 91),Z2619,Z3615⟩,⟨(R Z992 u28 28),(R u37 Z1875 37),Z2850,Z3866⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4001,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u56 Z1202 56),(R u44 Z2236 44),(R Z3207 u122 122)⟩,⟨⟨Z652,Z4102,Z652,Z652⟩,Z1490,(R u107 Z2414 107),Z3410⟩,⟨(R u65 Z851 65),Z1648,Z2681,Z3675⟩,⟨(R Z1046 u5 5),(R u37 Z1908 37),(R u57 Z2921 57),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3909,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1056,(R u37 Z1914 37),(R u57 Z2926 57)⟩,⟨⟨Z334,Z4006,Z334,Z334⟩,Z1222,(R u37 Z2278 37),Z3231⟩,⟨⟨(R Z678 u30 30),Z4109,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1497,(R u44 Z2446 44),Z3437⟩,⟨Z865,Z1657,(R u114 Z2689 114),Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3946 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1107,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z386,Z4029,Z386,Z386⟩,(R (R Z1309 u28 28) u30 30),Z2329,Z3291⟩,⟨⟨Z701,Z4133,Z701,Z701⟩,Z1540,(R Z2511 u50 50),Z3508⟩,⟨(R u114 Z903 114),(R u114 Z1752 114),Z2753,Z3759⟩⟩,⟨⟨⟨Z160,Z3966,Z160,Z160⟩,(R u7 Z1143 7),Z2052,(R u121 Z3137 121)⟩,⟨⟨Z459,Z4065,Z459,Z459⟩,(R Z1340 u122 122),Z2359,Z3319⟩,⟨Z770,Z1562,(R (R u114 Z2591 114) u122 122),Z3568⟩,⟨(R u91 Z945 91),Z1841,(R Z2803 u120 120),Z3828⟩⟩,⟨⟨⟨Z284,Z3986,Z284,Z284⟩,Z1187,Z2150,Z3187⟩,⟨⟨Z602,Z4085,Z602,Z602⟩,Z1433,Z2378,Z3375⟩,⟨Z811,(R Z1603 u79 79),(R Z2644 u123 123),Z3620⟩,⟨Z1017,(R u101 Z1889 101),(R u56 Z2862 56),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3921,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1067,(R u101 Z1933 101),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z339 7),Z4012,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1235,(R u37 Z2291 37),(R Z3235 u64 64)⟩,⟨⟨Z682,Z4114,Z682,Z682⟩,Z1528,(R Z2459 u64 64),Z3449⟩,⟨Z876,(R u37 (R u1 Z1672 1) 37),(R u37 Z2710 37),Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3950 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1112,(R u101 (R u71 Z1999 71) 101),Z3105⟩,⟨⟨(R u1 Z405 1),Z4050,(R u1 Z405 1),(R u1 Z405 1)⟩,(R (R Z1313 u30 30) u58 58),Z2336,Z3297⟩,⟨⟨(R u7 Z707 7),Z4139,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1544,(R u121 Z2525 121),Z3515⟩,⟨Z907,Z1756,(R u56 Z2767 56),Z3784⟩⟩,⟨⟨⟨Z179,Z3970,Z179,Z179⟩,Z1151,Z2064,(R u121 Z3144 121)⟩,⟨⟨Z484,Z4069,Z484,Z484⟩,(R u91 (R u75 Z1375 75) 91),Z2366,Z3325⟩,⟨Z775,(R Z1574 u27 27),Z2607,Z3596⟩,⟨(R u91 Z958 91),(R Z1865 u108 108),(R u56 Z2811 56),Z3833⟩⟩,⟨⟨⟨Z290,Z3990,Z290,Z290⟩,Z1194,(R (R Z2166 u108 108) u122 122),Z3194⟩,⟨⟨(R Z620 u5 5),Z4093,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1447,Z2385,Z3385⟩,⟨(R u1 Z821 1),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2653 56),Z3653⟩,⟨Z1022,(R u101 Z1895 101),(R (R u56 Z2881 56) u64 64),Z3880⟩⟩⟩,⟨⟨⟨⟨Z35,Z3935,Z35,Z35⟩,(R Z1075 u69 69),(R u101 Z1938 101),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z361 71),Z4018,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1253 57),(R u101 Z2310 101),Z3246⟩,⟨⟨Z688,Z4122,Z688,Z688⟩,Z1532,(R Z2482 u108 108),Z3458⟩,⟨Z891,(R u101 (R u65 Z1698 65) 101),(R u101 Z2729 101),Z3739⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3957 u60 60) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1125,(R u56 Z2025 56),(R u57 Z3112 57)⟩,⟨⟨Z444,Z4054,Z444,Z444⟩,Z1325,Z2343,Z3306⟩,⟨⟨(R u7 Z720 7),Z4152,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1548,(R u114 Z2570 114),Z3528⟩,⟨Z911,Z1765,(R Z2778 u50 50),Z3791⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),(R Z3977 u60 60),(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R u71 Z1167 71),(R u121 (R u107 Z2093 107) 121),Z3158⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R Z4076 u60 60),(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,(R (R u91 Z1389 91) u123 123),Z2370,Z3333⟩,⟨Z798,Z1581,Z2616,Z3612⟩,⟨Z971,(R Z1870 u108 108),Z2824,Z3853⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3997,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1199,(R u107 (R u75 Z2214 75) 107),Z3204⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z4099,(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,Z1475,(R Z2408 u43 43),Z3401⟩,⟨(R u65 Z845 65),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u114 Z2675 114),Z3665⟩,⟨Z1032,(R u101 Z1901 101),(R (R u56 Z2885 56) u64 64),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3941 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1100 u30 30),Z1957,(R (R (R Z3024 u27 27) u43 43) u60 60)⟩,⟨⟨(R u71 Z367 71),Z4023,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2317 101),(R Z3259 u123 123)⟩,⟨⟨Z694,Z4128,Z694,Z694⟩,Z1536,(R Z2486 u108 108),Z3488⟩,⟨(R u114 Z897 114),Z1723,(R u101 Z2740 101),Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3961,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1129,(R u56 Z2031 56),(R u57 Z3123 57)⟩,⟨⟨Z453,Z4060,Z453,Z453⟩,(R Z1336 u122 122),Z2349,(R Z3315 u120 120)⟩,⟨⟨Z761,(R Z4165 u60 60),Z761,Z761⟩,Z1553,(R u114 Z2580 114),Z3540⟩,⟨Z930,Z1818,(R u114 Z2796 114),Z3811⟩⟩,⟨⟨⟨Z264,Z3981,Z264,Z264⟩,(R u71 Z1174 71),(R u44 Z2119 44),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u44 Z561 44),Z4080,(R u44 Z561 44),(R u44 Z561 44)⟩,(R u91 Z1425 91),Z2374,Z3351⟩,⟨(R (R Z805 u76 76) u79 79),Z1588,Z2620,Z3616⟩,⟨(R Z994 u28 28),(R u37 Z1876 37),(R Z2855 u120 120),Z3868⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4002,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1209,(R u44 Z2238 44),(R Z3209 u122 122)⟩,⟨⟨Z670,Z4103,Z670,Z670⟩,Z1493,(R u107 Z2420 107),Z3415⟩,⟨(R u65 Z853 65),Z1653,Z2682,Z3677⟩,⟨(R Z1049 u5 5),(R u37 Z1909 37),(R u57 Z2922 57),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3912,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1058,(R u37 Z1915 37),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z335 7),Z4007,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1225,(R u37 Z2281 37),(R Z3232 u64 64)⟩,⟨⟨Z679,(R Z4111 u60 60),Z679,Z679⟩,Z1498,(R u44 Z2448 44),Z3439⟩,⟨Z866,Z1658,Z2693,Z3701⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3947 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1108,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z392 1),(R Z4031 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2330,Z3293⟩,⟨⟨Z702,Z4135,Z702,Z702⟩,Z1541,(R u121 (R u114 Z2516 114) 121),Z3509⟩,⟨Z904,Z1753,(R u56 Z2755 56),Z3762⟩⟩,⟨⟨⟨Z161,Z3967,Z161,Z161⟩,(R u7 Z1145 7),Z2055,(R u121 Z3138 121)⟩,⟨⟨Z460,Z4066,Z460,Z460⟩,(R u91 Z1369 91),Z2361,Z3321⟩,⟨Z771,Z1563,(R (R u114 Z2592 114) u122 122),Z3569⟩,⟨(R u91 Z948 91),Z1847,Z2806,Z3829⟩⟩,⟨⟨⟨Z285,Z3987,Z285,Z285⟩,(R u56 Z1189 56),Z2152,Z3188⟩,⟨⟨Z605,Z4086,Z605,Z605⟩,Z1435,Z2379,Z3380⟩,⟨(R u1 Z814 1),Z1606,(R Z2645 u123 123),Z3644⟩,⟨Z1018,(R u101 Z1890 101),(R u56 Z2863 56),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3925,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1070 u69 69),(R u101 Z1934 101),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z341 7),(R Z4014 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1242 57),Z2299,(R Z3236 u64 64)⟩,⟨⟨Z683,Z4115,Z683,Z683⟩,Z1529,Z2464,Z3452⟩,⟨Z878,(R u37 (R u1 Z1677 1) 37),(R u37 Z2716 37),Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3951 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1120,(R u101 (R u71 Z2000 71) 101),(R u57 Z3106 57)⟩,⟨⟨(R Z410 u11 11),Z4051,(R Z410 u11 11),(R Z410 u11 11)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2339,Z3300⟩,⟨⟨(R u7 Z713 7),Z4148,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1545,(R u121 Z2529 121),Z3519⟩,⟨(R u114 Z908 114),(R u114 Z1757 114),(R u56 Z2768 56),Z3786⟩⟩,⟨⟨⟨Z180,Z3971,Z180,Z180⟩,(R u71 Z1161 71),(R u57 Z2070 57),(R u121 Z3149 121)⟩,⟨⟨Z485,Z4070,Z485,Z485⟩,(R u91 Z1378 91),Z2367,Z3327⟩,⟨Z777,(R Z1578 u27 27),Z2612,Z3609⟩,⟨(R u91 Z961 91),(R Z1866 u108 108),(R u56 Z2813 56),Z3835⟩⟩,⟨⟨⟨Z293,Z3992,Z293,Z293⟩,(R u56 Z1195 56),(R (R Z2167 u108 108) u122 122),Z3198⟩,⟨⟨(R Z621 u5 5),Z4094,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1469 u30 30),Z2392,Z3386⟩,⟨(R u1 Z830 1),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2654 56),Z3658⟩,⟨Z1023,(R u101 Z1896 101),(R u56 Z2882 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3937,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1076,(R u101 Z1939 101),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z362 71),Z4019,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2311 101),Z3247⟩,⟨⟨Z690,Z4123,Z690,Z690⟩,Z1533,(R Z2483 u108 108),Z3469⟩,⟨Z892,(R u101 (R u65 Z1703 65) 101),(R u101 Z2734 101),Z3746⟩⟩,⟨⟨⟨Z87,(R Z3958 u76 76),Z87,Z87⟩,Z1126,(R u56 Z2027 56),(R u57 Z3116 57)⟩,⟨⟨Z446,Z4055,Z446,Z446⟩,Z1326,Z2345,Z3309⟩,⟨⟨(R u7 Z725 7),(R Z4159 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1550,(R u114 Z2574 114),Z3530⟩,⟨Z917,(R Z1787 u43 43),(R u114 Z2784 114),Z3792⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3978,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u71 Z1169 71),(R u121 Z2096 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z489 u73 73) u76 76),Z4077,(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,(R u91 Z1421 91),Z2371,Z3335⟩,⟨Z799,Z1583,Z2617,Z3613⟩,⟨Z982,(R u37 Z1873 37),Z2843,Z3854⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3998,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u56 Z1200 56),(R (R (R u107 Z2217 107) u108 108) u123 123),(R Z3205 u122 122)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z4100,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z1476,(R u107 Z2409 107),Z3405⟩,⟨(R u65 Z847 65),Z1636,(R u114 Z2676 114),Z3666⟩,⟨Z1041,(R u101 (R Z1904 u69 69) 101),(R u57 Z2919 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3942 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1102 u30 30),Z1958,Z3096⟩,⟨⟨(R u71 Z368 71),Z4024,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 (R u91 Z1276 91) 121),(R u101 Z2320 101),(R Z3260 u123 123)⟩,⟨⟨Z697,Z4129,Z697,Z697⟩,Z1537,(R Z2487 u108 108),Z3491⟩,⟨(R u114 Z899 114),Z1749,(R u101 Z2742 101),Z3755⟩⟩,⟨⟨⟨Z141,Z3962,Z141,Z141⟩,(R u7 Z1132 7),Z2033,(R u57 Z3124 57)⟩,⟨⟨Z454,(R Z4062 u60 60),Z454,Z454⟩,(R Z1337 u122 122),Z2351,(R Z3316 u120 120)⟩,⟨⟨Z764,(R Z4166 u60 60),Z764,Z764⟩,Z1555,(R u114 Z2583 114),Z3563⟩,⟨(R Z938 u27 27),(R u44 Z1829 44),(R u114 Z2797 114),Z3823⟩⟩,⟨⟨⟨Z267,Z3983,Z267,Z267⟩,(R u71 Z1175 71),(R u44 Z2130 44),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u44 Z564 44),Z4082,(R u44 Z564 44),(R u44 Z564 44)⟩,(R u91 Z1427 91),Z2375,Z3353⟩,⟨(R (R Z806 u76 76) u79 79),(R u91 Z1590 91),Z2626,Z3617⟩,⟨(R Z995 u28 28),(R u37 Z1879 37),(R Z2856 u120 120),Z3873⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4003,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1210,(R u44 Z2241 44),(R Z3210 u122 122)⟩,⟨⟨(R Z673 u30 30),Z4104,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1494,(R Z2432 u79 79),Z3432⟩,⟨(R u65 Z854 65),Z1654,Z2683,Z3689⟩,⟨Z1050,(R u37 Z1910 37),(R u57 Z2923 57),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3915,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1060,Z1931,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z336 7),Z4008,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1232 u120 120),(R u37 Z2284 37),(R Z3233 u64 64)⟩,⟨⟨Z680,Z4112,Z680,Z680⟩,Z1499,Z2450,Z3443⟩,⟨Z869,Z1659,Z2700,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3948 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1109,(R u101 (R u71 Z1988 71) 101),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u1 Z395 1),Z4032,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2332,Z3294⟩,⟨⟨Z703,(R Z4137 u60 60),Z703,Z703⟩,Z1542,(R u121 (R u114 Z2519 114) 121),Z3510⟩,⟨(R u114 Z905 114),(R u114 Z1754 114),(R u56 Z2757 56),Z3763⟩⟩,⟨⟨⟨Z163,Z3968,Z163,Z163⟩,(R u7 Z1146 7),(R Z2058 u120 120),(R u121 Z3142 121)⟩,⟨⟨Z462,Z4067,Z462,Z462⟩,(R u91 (R u75 Z1370 75) 91),Z2362,Z3322⟩,⟨Z772,Z1568,(R (R u114 Z2593 114) u122 122),Z3570⟩,⟨(R u91 Z952 91),Z1850,(R u56 Z2807 56),Z3830⟩⟩,⟨⟨⟨Z287,Z3988,Z287,Z287⟩,(R u56 Z1191 56),Z2161,Z3192⟩,⟨⟨Z609,Z4089,Z609,Z609⟩,Z1438,Z2381,Z3382⟩,⟨(R u1 Z817 1),Z1614,(R Z2646 u123 123),Z3645⟩,⟨Z1019,(R u101 Z1891 101),(R u56 Z2875 56),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3929,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1072 u69 69),(R u101 Z1936 101),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z342 7),Z4015,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1244 57),(R u101 Z2304 101),Z3240⟩,⟨⟨Z684,Z4118,Z684,Z684⟩,Z1530,Z2471,Z3454⟩,⟨Z881,(R u37 (R u1 Z1678 1) 37),(R u37 Z2719 37),Z3727⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3953 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1123,Z2011,(R u57 Z3110 57)⟩,⟨⟨Z440,Z4052,Z440,Z440⟩,Z1319,Z2341,Z3302⟩,⟨⟨(R u7 Z714 7),(R Z4150 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1546,(R u121 Z2532 121),Z3521⟩,⟨(R u114 Z909 114),(R u114 Z1758 114),(R u56 Z2769 56),Z3787⟩⟩,⟨⟨⟨Z183,Z3973,Z183,Z183⟩,(R u71 Z1163 71),(R u57 Z2074 57),(R u121 Z3150 121)⟩,⟨⟨Z486,Z4072,Z486,Z486⟩,(R u91 (R u75 Z1381 75) 91),Z2368,Z3328⟩,⟨Z778,(R Z1579 u27 27),Z2613,Z3610⟩,⟨(R Z966 u67 67),(R Z1868 u108 108),(R u56 Z2815 56),Z3837⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3994,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1196,(R Z2168 u122 122),Z3199⟩,⟨⟨(R Z625 u5 5),(R Z4097 u60 60),(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1470 u30 30),(R Z2404 u43 43),Z3388⟩,⟨(R u65 Z840 65),(R (R Z1630 u30 30) u64 64),Z2657,Z3661⟩,⟨Z1025,(R u101 Z1898 101),(R (R u56 Z2883 56) u64 64),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3939 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1097 u30 30),(R u101 Z1940 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z365 71),Z4021,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1268 121),(R u101 Z2313 101),Z3253⟩,⟨⟨Z691,(R Z4126 u60 60),Z691,Z691⟩,Z1534,(R Z2484 u108 108),Z3471⟩,⟨(R u114 Z894 114),(R u101 (R u65 Z1704 65) 101),(R u101 Z2736 101),Z3749⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3959 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1127,(R u56 Z2028 56),(R u57 Z3117 57)⟩,⟨⟨Z450,Z4056,Z450,Z450⟩,Z1328,Z2346,(R Z3311 u120 120)⟩,⟨⟨Z758,Z4160,Z758,Z758⟩,Z1551,(R u114 Z2577 114),Z3531⟩,⟨Z921,(R u107 Z1799 107),(R u114 Z2786 114),Z3801⟩⟩,⟨⟨⟨Z247,Z3979,Z247,Z247⟩,(R u71 Z1171 71),(R u121 (R u107 Z2102 107) 121),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z4078,(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,(R u91 Z1422 91),Z2372,Z3337⟩,⟨Z800,(R u91 Z1584 91),Z2618,Z3614⟩,⟨(R Z991 u28 28),(R u37 Z1874 37),Z2847,Z3861⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3999,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u56 Z1201 56),(R u44 Z2234 44),(R Z3206 u122 122)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4101,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,Z1487,Z2411,Z3408⟩,⟨(R u65 Z849 65),Z1644,(R u114 Z2677 114),Z3670⟩,⟨(R Z1044 u5 5),Z1905,(R u57 Z2920 57),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3944 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1103,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z369 71),Z4025,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1279 121),(R u101 Z2322 101),(R Z3262 u123 123)⟩,⟨⟨Z699,Z4130,Z699,Z699⟩,Z1538,Z2488,Z3500⟩,⟨Z901,(R u114 Z1750 114),(R u101 Z2746 101),Z3756⟩⟩,⟨⟨⟨Z155,Z3964,Z155,Z155⟩,(R u7 Z1137 7),Z2048,(R u121 Z3132 121)⟩,⟨⟨Z456,Z4063,Z456,Z456⟩,(R Z1338 u122 122),Z2356,Z3317⟩,⟨⟨Z765,Z4167,Z765,Z765⟩,Z1556,(R (R u114 Z2588 114) u122 122),Z3564⟩,⟨(R Z943 u27 27),Z1830,(R u114 Z2798 114),Z3826⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3984,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1177,(R Z2142 u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z567 u11 11) u28 28),Z4083,(R (R Z567 u11 11) u28 28),(R (R Z567 u11 11) u28 28)⟩,(R u91 Z1429 91),Z2376,Z3372⟩,⟨(R (R Z807 u76 76) u79 79),(R u91 Z1592 91),(R Z2641 u123 123),Z3618⟩,⟨(R Z996 u28 28),(R u37 Z1880 37),(R Z2857 u120 120),Z3874⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4004,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1213,(R (R u44 (R Z2244 u43 43) 44) u60 60),Z3211⟩,⟨⟨(R Z675 u30 30),Z4105,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1495,Z2435,Z3433⟩,⟨Z859,Z1655,(R u114 Z2687 114),Z3690⟩,⟨Z1051,(R u37 Z1912 37),(R u57 Z2924 57),Z3903⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462517 ok2462517)
