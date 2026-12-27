import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 136351925076026) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 1117015867454554312) (lf 3178761)) (node (lf 927837191354318982) (lf 12550856883) (lf 141302345490641) (lf 3342667)) (node (lf 14563877015) (lf 581699) (lf 136904835670185) (lf 3473789)) (node (lf 15235063971) (lf 14027432133) (lf 25233924200) (lf 109961632350236))) (node (node (node (lf 13221568645) (lf 13422420040) (lf 13221568645) (lf 13221568645)) (lf 11068532859376786243596) (lf 68725718605909) (lf 3178785)) (node (lf 1204243) (lf 170427993702422) (lf 15772459235) (lf 3359067)) (node (lf 1279072873855819788) (lf 117111747322053) (lf 8389501029) (lf 11543085063)) (node (lf 88253503491431971867082756) (lf 1958095) (lf 2056315) (lf 116559507521576))) (node (node (node (lf 40133852209157) (lf 16913129596) (lf 40133852209157) (lf 40133852209157)) (lf 16040468655) (lf 139103053766869) (lf 3424565)) (node (lf 12147957893) (lf 136901614297257) (lf 1044961022799544484) (lf 3408231)) (node (lf 12819095707) (lf 40136939708425) (lf 16040706222) (lf 14228185172)) (node (lf 125905692565637) (lf 679955) (lf 208915598884972) (lf 138550008840236))) (node (node (lf 1155085) (lf 401425) (lf 6510338079) (lf 3440961)) (node (lf 3691192343) (lf 1126004372998078618) (lf 860201) (lf 3424627)) (node (lf 87046200935750735069642768) (lf 1794253) (lf 2056439) (lf 13087473688)) (node (lf 783718705347707014) (lf 990910679573217476) (lf 17249042680) (lf 109963377180726)))) (node (node (node (node (lf 1597573) (lf 1695811) (lf 1597573) (lf 1597573)) (lf 58827831861283) (lf 6376104027) (lf 3244303)) (node (lf 3288473609) (lf 12550824083) (lf 141302345375905) (lf 3375445)) (node (lf 32437673631771) (lf 1630403) (lf 1925227) (lf 3383707)) (node (lf 8338730055520019054755) (lf 15906480325) (lf 141303956299961) (lf 125354795368476))) (node (node (node (lf 1613957) (lf 125357748158536) (lf 1613957) (lf 1613957)) (lf 130304007577765) (lf 53332555767837) (lf 3227943)) (node (lf 1269907) (lf 105015642742935) (lf 1876069) (lf 3375457)) (node (lf 10805813389) (lf 125907571875973) (lf 68726792429645) (lf 12214255623)) (node (lf 125905424130211) (lf 6510223433) (lf 8389615675) (lf 138549740404776))) (node (node (node (lf 40134926082057) (lf 138552693194836) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 139103322218709) (lf 3359031)) (node (lf 14295474309) (lf 136901614280857) (lf 6644359207) (lf 3539303)) (node (lf 1318945) (lf 12101532526851584983048) (lf 202317388120144) (lf 15301927012)) (node (lf 1368103) (lf 981901281160872082) (lf 139105067180253) (lf 13087703092))) (node (node (lf 918820095555379332) (lf 1466419) (lf 122610177917086) (lf 3547567)) (node (lf 100615582834835) (lf 105015911309487) (lf 8121032805) (lf 3408249)) (node (lf 123705863938201) (lf 1794243) (lf 2056419) (lf 116558433779736)) (node (lf 10920940892388331929636) (lf 188021991850006) (lf 3187075) (lf 123157516910646)))) (node (node (node (node (lf 1597587) (lf 15033172035) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 14832853203) (lf 3424537)) (node (lf 9731940489) (lf 169328347856932) (lf 9445746397716005126304) (lf 3490133)) (node (lf 102814874558611) (lf 46734412161093) (lf 16040943787) (lf 3506559)) (node (lf 29140078370853) (lf 8707854109071898083468) (lf 141303956185273) (lf 98967321215016))) (node (node (node (lf 319495) (lf 14228774996) (lf 319495) (lf 319495)) (lf 1062946280693907596) (lf 51132995575837) (lf 3457321)) (node (lf 12147957907) (lf 9076653869361651925158) (lf 13134550210374361710628) (lf 3514795)) (node (lf 2214846491) (lf 8412634141899923931268) (lf 139104127639725) (lf 1105987)) (node (lf 99517413531813) (lf 123709085524113) (lf 16980599019) (lf 11543273516))) (node (node (node (lf 110512261111941) (lf 136354743648356) (lf 110512261111941) (lf 110512261111941)) (lf 3288719401) (lf 139103053717709) (lf 3506487)) (node (lf 954848893111255172) (lf 1116994424494424216) (lf 196819561267238) (lf 3408241)) (node (lf 2214830105) (lf 7969930299079227113608) (lf 1657384043480219696) (lf 16912539772)) (node (lf 3154452519) (lf 186922681647172) (lf 140754468946140) (lf 116560312827956))) (node (node (lf 1302673) (lf 3557187603) (lf 53332689952801) (lf 3375433)) (node (lf 1253401) (lf 21475229728) (lf 66527500738601) (lf 3506553)) (node (lf 1008894837821472912) (lf 1679437) (lf 1728691) (lf 138548666662936)) (node (lf 128104447402149) (lf 136904298930389) (lf 3285391) (lf 12482797626)))) (node (node (node (node (lf 2483101701) (lf 16643981379) (lf 2483101701) (lf 2483101701)) (lf 129205167022243) (lf 1810525) (lf 3195163)) (node (lf 11879587985) (lf 101167217918116) (lf 827491) (lf 3424599)) (node (lf 981871590655615122) (lf 55530236715013) (lf 7315742821) (lf 10469212167)) (node (lf 55528894308389) (lf 778319) (lf 1153058410315186360) (lf 13087604776))) (node (node (node (lf 1368199) (lf 15302516836) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 105181121531399715726917660) (lf 3326251)) (node (lf 14295670931) (lf 101717107974313) (lf 130307766132933) (lf 3424613)) (node (lf 6375596059) (lf 598087) (lf 139104127393965) (lf 1695751)) (node (lf 125906229469349) (lf 696403) (lf 16846119099) (lf 116559775957036))) (node (node (lf 110512261243017) (lf 3288702993) (lf 1826911) (lf 3522875)) (node (lf 30238247673875) (lf 105015911211163) (lf 7047258185) (lf 3506545)) (node (lf 2214797329) (lf 8560262142083443753096) (lf 811091) (lf 98966247473176)) (node (lf 88858040197222780681601030) (lf 14295916741) (lf 3129466) (lf 138550545711156))) (node (node (lf 1433735) (lf 12282405043) (lf 12986944728738600452128) (lf 3162443)) (node (lf 153933305790472) (lf 21475229728) (lf 7047028777) (lf 3375485)) (node (lf 3422855203) (lf 5436448781) (lf 2039929) (lf 100066027552796)) (node (lf 6789194545579406164104) (lf 136903762026649) (lf 3449251) (lf 13893058618))))) (node (node (node (node (node (lf 1106053) (lf 138550948364346) (lf 1106053) (lf 1106053)) (lf 8560118009301034107016) (lf 1008925627771322520) (lf 3211529)) (node (lf 1187857) (lf 12282388643) (lf 141302345490593) (lf 3178833)) (node (lf 14563877001) (lf 680003) (lf 136355080077480) (lf 3506557)) (node (lf 11476983971) (lf 14832771277) (lf 25233924200) (lf 13892812828))) (node (node (node (lf 1155205) (lf 13893173320) (lf 1155205) (lf 1155205)) (lf 130304007577771) (lf 68725718605853) (lf 3244321)) (node (lf 1812127763) (lf 1396146124410372118) (lf 15369789603) (lf 3244381)) (node (lf 10805813403) (lf 125907840344261) (lf 7315693613) (lf 11543830572)) (node (lf 88255274378863047984037892) (lf 1712209) (lf 1024123) (lf 123156577386536))) (node (node (node (lf 22541666230281) (lf 123159530176596) (lf 22541666230281) (lf 22541666230281)) (lf 11745452199) (lf 121510733455517) (lf 3473717)) (node (lf 14295441541) (lf 136901614297241) (lf 1062975421309026468) (lf 3424615)) (node (lf 14966579355) (lf 44535120453641) (lf 7315726385) (lf 15033171975)) (node (lf 125906229436549) (lf 14698586323) (lf 208915598884956) (lf 100067638165556))) (node (node (lf 95118293082253) (lf 97318524526761) (lf 778331) (lf 3473729)) (node (lf 3691175955) (lf 1126004372998013082) (lf 8121032777) (lf 3539315)) (node (lf 123705863954589) (lf 1925325) (lf 2023651) (lf 109961363914776)) (node (lf 819750800901554310) (lf 6375923735) (lf 17249042656) (lf 12214460470)))) (node (node (node (node (lf 1204359) (lf 1695939) (lf 1204359) (lf 1204359)) (lf 10994520702001000833058) (lf 6241869851) (lf 3326231)) (node (lf 5435957257) (lf 1482805) (lf 9445746397716005191888) (lf 3391829)) (node (lf 10404224882845128286226) (lf 1728707) (lf 7315742763) (lf 3408255)) (node (lf 1351717) (lf 13758931085) (lf 136905775456473) (lf 136349911810076))) (node (node (node (lf 1105927) (lf 136352864600136) (lf 1105927) (lf 1105927)) (lf 130303739076749) (lf 53332555702301) (lf 3375401)) (node (lf 1466515) (lf 135802505322647) (lf 57731139018789) (lf 3408225)) (node (lf 14832378013) (lf 125908377247941) (lf 68726792429613) (lf 12214919222)) (node (lf 99517413499043) (lf 5436416017) (lf 1007723) (lf 98967589650476))) (node (node (node (lf 79791760605864921497911300) (lf 125359358771296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 123709890928797) (lf 3408183)) (node (lf 14295670941) (lf 136901614182553) (lf 196819561496646) (lf 3359083)) (node (lf 2214846493) (lf 12101532530700077023240) (lf 202317388120112) (lf 16643981319)) (node (lf 25841275035683) (lf 1744981) (lf 141304224653533) (lf 109963242962996))) (node (node (lf 918828891648401540) (lf 3691421747) (lf 1843297) (lf 3178821)) (node (lf 100615985504407) (lf 105015911309471) (lf 7047258185) (lf 3424633)) (node (lf 123705863938193) (lf 1925315) (lf 2056403) (lf 123155503644696)) (node (lf 10920940888539839889416) (lf 188022797156374) (lf 3195139) (lf 125356540198966)))) (node (node (node (node (lf 1597603) (lf 15033983072) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 14832853147) (lf 3473689)) (node (lf 10805715081) (lf 169328347856932) (lf 9445746397715736690848) (lf 3539285)) (node (lf 120409073885339) (lf 55530505183301) (lf 15772442795) (lf 3539327)) (node (lf 24741763391493) (lf 1695823) (lf 141303956054201) (lf 100066832859176))) (node (node (node (lf 581639) (lf 15033172047) (lf 581639) (lf 581639)) (lf 1062944631225090188) (lf 68725718556701) (lf 3506473)) (node (lf 14295441555) (lf 9076653869361651925142) (lf 13134568226422339960868) (lf 3539297)) (node (lf 2214846487) (lf 8412670170696942895236) (lf 139104127590605) (lf 1597575)) (node (lf 95119098552453) (lf 1008921229322191048) (lf 16980599003) (lf 13087637548))) (node (node (node (lf 92919001391241) (lf 138553766936676) (lf 92919001391241) (lf 92919001391241)) (lf 401455) (lf 121510330736797) (lf 3522871)) (node (lf 954862087250788484) (lf 1531963) (lf 1908841) (lf 3441009)) (node (lf 53328528777241) (lf 8560226109437932765320) (lf 1007715) (lf 85772107743256)) (node (lf 3691323431) (lf 1531274456545771588) (lf 139105000063196) (lf 123157382692916))) (node (node (lf 1433745) (lf 3959873587) (lf 53332555735073) (lf 3408201)) (node (lf 18143619768329) (lf 2621488) (lf 57731139051561) (lf 3539321)) (node (lf 1335331) (lf 5436448837) (lf 1126035161941164210) (lf 92369446043676)) (node (lf 101716705222823) (lf 123709622493337) (lf 3293443) (lf 13087752250)))) (node (node (node (node (lf 4630585349) (lf 16644595832) (lf 4630585349) (lf 4630585349)) (lf 1053937981860438178) (lf 53332555817045) (lf 3244315)) (node (lf 14027071633) (lf 1499191) (lf 7181475939) (lf 3473751)) (node (lf 981886983952621714) (lf 55531042086981) (lf 8389501035) (lf 10470088732)) (node (lf 55528088969221) (lf 1712335) (lf 1153058410315055288) (lf 109962437656616))) (node (node (node (lf 1630343) (lf 16643981391) (lf 1630343) (lf 1630343)) (lf 3154468903) (lf 105181121517887267174711324) (lf 3391789)) (node (lf 10537345157) (lf 101717107974297) (lf 130307766132901) (lf 3457381)) (node (lf 6375596055) (lf 113263053914246) (lf 1067481769849749676) (lf 1105999)) (node (lf 125905424130181) (lf 6107603027) (lf 1135045110511911098) (lf 123156845821996))) (node (node (lf 6198790635083801870468) (lf 401453) (lf 6510338139) (lf 3350935)) (node (lf 1677910035) (lf 138001528610971) (lf 7047258153) (lf 3539313)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 811059) (lf 100065759117336)) (node (lf 96218610196643) (lf 121510599237829) (lf 25636585566) (lf 102266795671606))) (node (node (lf 1433759) (lf 12550840499) (lf 1585320401457250336) (lf 3195211)) (node (lf 1261025489527685128) (lf 21475229728) (lf 136904835899593) (lf 3391869)) (node (lf 2886000675) (lf 6241755205) (lf 25233924200) (lf 102265050841116)) (node (lf 8560118009301034123428) (lf 136904298930377) (lf 3482023) (lf 116560715481146))))) (node (node (node (node (node (lf 1204357) (lf 13422362691) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 1117015867454455960) (lf 3162383)) (node (lf 5435957261) (lf 12282388627) (lf 141302345474257) (lf 3211601)) (node (lf 7969822190145161576584) (lf 811075) (lf 128108407095464) (lf 3539325)) (node (lf 15235080355) (lf 15906513101) (lf 141303956300009) (lf 116558702215196))) (node (node (node (lf 13221601413) (lf 116561655005256) (lf 13221601413) (lf 13221601413)) (lf 130303739125925) (lf 53332555767885) (lf 3309861)) (node (lf 5570256915) (lf 170427993604118) (lf 15772442787) (lf 3277149)) (node (lf 10537361549) (lf 125908377215173) (lf 8389501005) (lf 12080021511)) (node (lf 95119098552483) (lf 5436448841) (lf 8389615723) (lf 125355600674856))) (node (node (node (lf 40133852274697) (lf 125358553464916) (lf 40133852274697) (lf 40133852274697)) (lf 12819226795) (lf 139103053766813) (lf 3506485)) (node (lf 14295670937) (lf 101716973658265) (lf 1062977070777794724) (lf 3457383)) (node (lf 12819095703) (lf 44535120437257) (lf 7315529777) (lf 15033491552)) (node (lf 6641602578041397330052) (lf 14295916691) (lf 208915598770268) (lf 102266661453876))) (node (node (lf 95118293049477) (lf 97318390276241) (lf 778271) (lf 3506497)) (node (lf 3691241495) (lf 1126002723126591642) (lf 8121032745) (lf 3252619)) (node (lf 123705863954585) (lf 1794255) (lf 2023635) (lf 10201194520)) (node (lf 1384489) (lf 188022797254726) (lf 17249009888) (lf 13893025846)))) (node (node (node (node (lf 1335431) (lf 14227767363) (lf 1335431) (lf 1335431)) (lf 10994736874783114616866) (lf 6376087579) (lf 3375385)) (node (lf 3288604689) (lf 169328347856932) (lf 8302034753247350751392) (lf 3424597)) (node (lf 10404368998033204142098) (lf 1859779) (lf 13355992207901063921706) (lf 3441023)) (node (lf 29139809902627) (lf 15906611405) (lf 136905775325369) (lf 138548935098396))) (node (node (node (lf 73735) (lf 138551887888456) (lf 73735) (lf 73735)) (lf 792728653582860428) (lf 68725987057693) (lf 3408169)) (node (lf 10403111059) (lf 135801968320663) (lf 13134568226422340206660) (lf 3440993)) (node (lf 990879889489084556) (lf 125908377182341) (lf 139104127639781) (lf 12482723847)) (node (lf 125905692565667) (lf 6510223377) (lf 1007707) (lf 100067101294636))) (node (node (node (lf 92918464454789) (lf 136354475212896) (lf 92918464454789) (lf 92918464454789)) (lf 3288719405) (lf 139103322218701) (lf 3424567)) (node (lf 14295670917) (lf 833265998702641304) (lf 196819561496614) (lf 3391851)) (node (lf 2214846489) (lf 12101532530700077006856) (lf 202317387923504) (lf 16644104312)) (node (lf 30239321546787) (lf 1531274456545771588) (lf 1153060609606910172) (lf 12080242740))) (node (node (lf 9961593105864873607174) (lf 3959857203) (lf 53332690051153) (lf 3195205)) (node (lf 711652314142883974) (lf 105015844126878) (lf 7047258153) (lf 3449251)) (node (lf 123705863905425) (lf 1925339) (lf 2056371) (lf 125354526933016)) (node (lf 10920940892388331929608) (lf 1540282755110715414) (lf 3227907) (lf 136351656640566)))) (node (node (node (node (lf 873787397950718084) (lf 15301640259) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167038635) (lf 14698569883) (lf 3490073)) (node (lf 11879456905) (lf 20669964324) (lf 9445746396616225063072) (lf 3359063)) (node (lf 120409073901723) (lf 55531042054213) (lf 9224444023324234498218) (lf 10200743943)) (node (lf 55528357437477) (lf 663631) (lf 136904835801273) (lf 102265856147496))) (node (node (node (lf 1122439) (lf 15034081376) (lf 1122439) (lf 1122439)) (lf 1062946280693858444) (lf 68725718491165) (lf 3522857)) (node (lf 12147990675) (lf 9076626847213796245654) (lf 128108474425541) (lf 3375461)) (node (lf 6375612447) (lf 8412670172895966150788) (lf 139104127590573) (lf 13422362631)) (node (lf 125905692598437) (lf 1008921229322190992) (lf 16980598971) (lf 109962706092076))) (node (node (node (lf 110511187435657) (lf 138555109113976) (lf 110511187435657) (lf 110511187435657)) (lf 3288703017) (lf 139103053717661) (lf 3359035)) (node (lf 954862087519223940) (lf 1414197357163462698) (lf 860261) (lf 3457393)) (node (lf 2214830097) (lf 8560262138234951729288) (lf 1007699) (lf 92369177608216)) (node (lf 3691307043) (lf 186923151433796) (lf 140754468831452) (lf 125356405981236))) (node (node (lf 1695889) (lf 3691405347) (lf 1585320401457348688) (lf 3424585)) (node (lf 1261025489527685128) (lf 2621472) (lf 8121032777) (lf 3187075)) (node (lf 2617548835) (lf 6241787981) (lf 16712130743) (lf 94568469331996)) (node (lf 128104447402121) (lf 136903762026697) (lf 3350935) (lf 109963645616186)))) (node (node (node (node (lf 4630814725) (lf 16912449603) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 68725987057755) (lf 3326235)) (node (lf 14027202705) (lf 30239992635415) (lf 876643) (lf 3490135)) (node (lf 1286173) (lf 55531042021381) (lf 68726792478821) (lf 11274616839)) (node (lf 55528894341157) (lf 1695943) (lf 1121531562716496056) (lf 11274936360))) (node (node (node (lf 1122313) (lf 16644694136) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 123709890978005) (lf 3375413)) (node (lf 12147990681) (lf 136901614297269) (lf 1062977070778040516) (lf 3539301)) (node (lf 12819112095) (lf 1646665) (lf 1135037413930401964) (lf 1695879)) (node (lf 99517413499013) (lf 5704933395) (lf 2072701) (lf 125355869110316))) (node (node (lf 7379382255801213173892) (lf 3288670225) (lf 6510338139) (lf 3375425)) (node (lf 30238650343447) (lf 855786745484361882) (lf 991337) (lf 3359091)) (node (lf 6509830169) (lf 1695949) (lf 679987) (lf 102264782405656)) (node (lf 100616656707747) (lf 14564368581) (lf 3129438) (lf 12214362166))) (node (node (lf 1695903) (lf 12148170915) (lf 1585320401323032608) (lf 3244363)) (node (lf 153933775577096) (lf 1597507) (lf 136904835899561) (lf 3416479)) (node (lf 11208532131) (lf 7315497029) (lf 25233924200) (lf 10469531676)) (node (lf 8560081976655523119240) (lf 136904298930329) (lf 3514795) (lf 123157785346106))))) (node (node (node (node (node (lf 1335429) (lf 13423370312) (lf 1335429) (lf 1335429)) (lf 32438613270563) (lf 1794139) (lf 3211535)) (node (lf 2214731785) (lf 12550824099) (lf 141302345441489) (lf 3244369)) (node (lf 1269787) (lf 1614019) (lf 136355079848104) (lf 3359103)) (node (lf 15235113123) (lf 14832738501) (lf 141303956299993) (lf 123155772080156))) (node (node (node (lf 1351813) (lf 123158724870216) (lf 1351813) (lf 1351813)) (lf 130303739125901) (lf 68725987057749) (lf 3211559)) (node (lf 1237139) (lf 135802505339063) (lf 1053967672365564066) (lf 3318163)) (node (lf 14832345243) (lf 117111478853765) (lf 8389500973) (lf 12080701492)) (node (lf 99517145063587) (lf 6510223437) (lf 8389615707) (lf 136350717116456))) (node (node (node (lf 40134926016521) (lf 136353669906516) (lf 40134926016521) (lf 40134926016521)) (lf 12819226791) (lf 123709890928845) (lf 3522869)) (node (lf 12147990661) (lf 136901614280873) (lf 7047012391) (lf 3506535)) (node (lf 14966841503) (lf 12101532530700077023300) (lf 7047094321) (lf 15301640199)) (node (lf 8412490009117514285188) (lf 14698569875) (lf 141304224768237) (lf 12080144436))) (node (node (lf 112711552966797) (lf 97318457409680) (lf 123710025195679) (lf 3522881)) (node (lf 84022336846697872777953286) (lf 9224227823600260169882) (lf 7047028777) (lf 3375481)) (node (lf 88521223381137) (lf 1925327) (lf 2023603) (lf 13892780056)) (node (lf 26940786663461) (lf 188022797254678) (lf 3162371) (lf 116560447045686)))) (node (node (node (node (lf 1335443) (lf 14228676692) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 104576584825608357357961242) (lf 3408153)) (node (lf 5436219409) (lf 20669964338) (lf 9445746397716005191840) (lf 3473749)) (node (lf 102815008792731) (lf 1613893) (lf 15906726059) (lf 3473791)) (node (lf 55528894275619) (lf 15906480269) (lf 141303956185305) (lf 94569274638376))) (node (node (node (lf 188423) (lf 14227767375) (lf 188423) (lf 188423)) (lf 1062946280693907620) (lf 68725718556749) (lf 3424553)) (node (lf 10537345171) (lf 7010591510958326464662) (lf 13134568226422340206628) (lf 3490145)) (node (lf 1302559) (lf 7822338331541218279556) (lf 130307900350637) (lf 12483354682)) (node (lf 125906229436579) (lf 101553310987325458780586000) (lf 1007675) (lf 102266124582956))) (node (node (node (lf 92919001325701) (lf 138553498501216) (lf 92919001325701) (lf 92919001325701)) (lf 3288719401) (lf 139103322218653) (lf 3473719)) (node (lf 810733705035399300) (lf 1116994424628641944) (lf 1612345847780524070) (lf 3375473)) (node (lf 6509830175) (lf 8560262142083443769540) (lf 202317119488048) (lf 16912449543)) (node (lf 30239724216359) (lf 186923151433810) (lf 140754468946156) (lf 13893009460))) (node (node (lf 1187975) (lf 3557187619) (lf 53332690051105) (lf 3227973)) (node (lf 819742003734659206) (lf 105015575691422) (lf 66527500738633) (lf 3473785)) (node (lf 1008894837821505680) (lf 1053962173398220994) (lf 1859795) (lf 136349643374616)) (node (lf 10920940892388331913224) (lf 123709622493385) (lf 3252619) (lf 138550679928886)))) (node (node (node (node (lf 1089541) (lf 15302418532) (lf 1089541) (lf 1089541)) (lf 102816082649251) (lf 9224371956933029675162) (lf 3522841)) (node (lf 14026940553) (lf 12416622757) (lf 1859683) (lf 3408215)) (node (lf 120409073868947) (lf 46734143692805) (lf 1941613) (lf 10201653272)) (node (lf 29139809902597) (lf 647239) (lf 1153058410315186392) (lf 11274838056))) (node (node (node (lf 1237127) (lf 15301640271) (lf 1237127) (lf 1237127)) (lf 3288719403) (lf 105180088500219139439820828) (lf 3195179)) (node (lf 14295474323) (lf 9076653869361651826838) (lf 130307497681093) (lf 3391845)) (node (lf 2080595991) (lf 1630279) (lf 130307497500845) (lf 13422878792)) (node (lf 99517145063557) (lf 1728595) (lf 16846250171) (lf 13892943916))) (node (node (lf 110512261177481) (lf 3288703017) (lf 139103053652125) (lf 3391803)) (node (lf 1237015) (lf 1414197357163462682) (lf 8121032805) (lf 3482023)) (node (lf 6509830173) (lf 8560262142083443769480) (lf 1007667) (lf 94568200896536)) (node (lf 3691372583) (lf 121510330785989) (lf 25636585566) (lf 136351522422836))) (node (node (lf 1302663) (lf 3691405331) (lf 1585320401457348640) (lf 3539273)) (node (lf 153933775577110) (lf 21475229728) (lf 8121032745) (lf 3219847)) (node (lf 2885984291) (lf 7315529805) (lf 16645021878) (lf 98966515908636)) (node (lf 101716168319113) (lf 119311307448473) (lf 3416479) (lf 12482895930)))) (node (node (node (node (lf 1122437) (lf 16913031292) (lf 1122437) (lf 1122437)) (lf 11068532859376786292772) (lf 53332555816989) (lf 3391773)) (node (lf 7674638256168252833928) (lf 170427993702438) (lf 811043) (lf 3539287)) (node (lf 51129505521691) (lf 97926090784102505085681668) (lf 68726792478765) (lf 11275395112)) (node (lf 55528894275589) (lf 1827023) (lf 1153058409375531192) (lf 13892911144))) (node (node (node (lf 22541666164741) (lf 16912449615) (lf 22541666164741) (lf 22541666164741)) (lf 12819243183) (lf 139103322218715) (lf 3391797)) (node (lf 14295474329) (lf 101717107875993) (lf 1062977070778040484) (lf 3359079)) (node (lf 10671579287) (lf 44535120453701) (lf 16040935630) (lf 14227767303)) (node (lf 125906229502117) (lf 745555) (lf 1711436586065690716) (lf 136350985551916))) (node (node (lf 7379454317793297612932) (lf 401449) (lf 794719) (lf 3408193)) (node (lf 2080579607) (lf 1126004372998078634) (lf 860233) (lf 3391859)) (node (lf 6509830161) (lf 1679555) (lf 1666398938913718322) (lf 10201096216)) (node (lf 100617059377319) (lf 14832804037) (lf 141304224751841) (lf 13087719478))) (node (node (lf 1695919) (lf 12148170899) (lf 141302345490649) (lf 3260747)) (node (lf 10268893321) (lf 565315) (lf 128108474212521) (lf 3441021)) (node (lf 11476967587) (lf 7315628109) (lf 3080313) (lf 13087506460)) (node (lf 8560118005452542083208) (lf 136903761928345) (lf 3547567) (lf 125356808634426))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26841e74a258b8223a42a84a2383ba23f24abc0e105411aee4ab86ba8c2f14842e046118dda18422ffc5ff0c2d181e303806c916722cc07e4a218672287e24c84ca943b0b2c44849cd939a160250dc56b092a0e041f04a198cc219344ee4a1780ce08ca4afc95f0c6117ee2fd8630942b055c4964a1382fa23f2508c38507061752491c3b90b02248c1e74a0f8ada15a425f8591053118be376862e941b07bc17c8881910218ba4ffc3a908f919f633e835a925724ac4ff4a0b82ba184e12f804903de03f431886d70c25282649f862c940f0ffc2ce4a05862a13ac2594a0382ba03da500c315126527fe18a83d493fb096c17d49fb8ac227e61fd89f789f6165a4fac04901f927ce16189f187fa166a4f7c4e30b012196432857e93db21942c149eb8656130a33fc6a50be30d6c2f8867e93d3073c14f49e78de21856358861490e715a425088730b99279607b89e385e22786440861093bf08541194021937e06ec0ff84bf09820e24010832e82db05940b649dd83a60a7a4edc4d313b31264256486590ca0a3a4ebc5c1112f225c17949d5805e00c415149d389b6074c0f449d18aae24324e7c26b11150b9e2b982e7078604fc08c41eb83a6139c0f549cd90ca0a324e5c45f0a9e0f9436786958e121a524e4c0a9082604624e3c4e90a4221aa4e2c8690b81270e27e89c1837607fa4dfc1bb065a13024dec3c307c126ee25084bc8cf30c841f045e98bd219e41ad49b988be17724dbc26d0519075624c84ae81c70a8414f80e303ae075443f49b584c20eb42a849b38dda1bfa42fc4e110bd26c61dc83e6935f0a3c2ae83d0935b16bc16a49ab8aae176a4d4c5530aae12c44d3c87d051926963eb819910a1268e2b0859c93431bfc346c6ed0d1917e62fc86eb0afd267e2ab85c2933b264c040899b821e0bac1704993841e264a4ccc325097919ee33d835a932f145c4cac5a30b81264e17482de8bef17dc34583d0932306940fc498f825626362f285d093170844172498985de0b824c3c8650afd182e305835b0beb17d4340498588be176a4c1c263010126060ef82e9055d25d6165850112e9228e17d86678cce228c2bf497f8112021c17d497d91aa1be2481c20102fa080a35fc9030d7d25ee45883d092f315d42ce4977842208ba4bac3ff0b3d25ce0d481fe92e300ec19d496f8afa21944a9496d8a6a12fa4b5c1ab0531187e37e861e92d317dc374857e92cf0e241c385cc92cb06c414c496387fa247a489c2950c7f244c31f496190ce0d541ab83230769257e2fd86ee92bb168c29585c09137226c259495b886616a42e149598ac20b824abc6d70e0107f619284c083b7069413181db03f925560ee82830569254e135829092a3126426b84b0929f00544a6c30706120d524a5c6bb0dae1a3a15bc567056d25260ee8283055d251e11f8945827a02024a1c5fb0c85219e1cd839d06ad1ade43386b692831b4449fc6fd0d6d24f60d38298927709f414c493986ae0d541c08334926f11f449ac5f90d592456251891492670ee41e8493189d224b2497c5f90dd615f2496c2f90cce228c2be46198dee186231dc6fd0c7524ae23e88f191e21a2a44dc89b0d6d24a629a85ce924f218c32f46378dee18da233c467082d24962b784c0924721d4374492189ae15f2407c80f0029247e2ef859e923b0ffc1fb8846923713742be4919864a12f42b783e0922f1d044188080922b02cc00a46b98dda1ae23f9c7f30e5e0052489c5f70cbe0bc2488c2c9058a1e9a487c4ff058a06e40ff490d91be0bca485c2bd121315d42cd4907858e13f42cf490591aa1aa2315c8870c55240e38486ce920303dc324c6490e12183247fc06d06b6181c37b867a91fb0ac415a814501d923ee22a85d091f3225c17d488b91160bca47bc6650d5f1ac435748f587f21672479c4770df623c637e86aa91df097c17948ed82a20bd2475c4d30a9523a644a86d091cf198c472c5fb0daa152a471c54b0bae238646a86ce91bf1c1c2ec48b785f21c1e45b87068d871bb436146538bfe194a46ec15705e9236e27e84be91b310a40ab847691af1ad446ac7090e0d234e12f82f891a31b0c376870c919f09e415948cd8dda1baa465c45f08ed23260a882fa918f199c2eb85ff0e25231622a85d291871c34326c6ed0c9923061f388bf8e1a22f6376869891770f0c2b948b982ba0be245bc7090cb922d62ff8646916718fc37e860e916317f432248af8866170a0b6c16d01011b7636e855e915b062c25f48ab80da012c30286f50c0122a60318080914f064414648a5833a0a32451c5ff0de5228618783d08d2321b437f45fd8bfa1a4244fc26d051d22660ae8898913b225c17a489b8dfa197a44cc2f50b86225e32f88958dfa1bea449c2c311230fe42cd488f857a1662446c7090d7d222e14f88898cba221e3848648910b0bd4441c6eb11031bb4330487f800201b42f586f70c0d17be00085ed8bde17b243ec64310f71b5c35d487984d60a3a43bc5ff0ccd21d637e868a90e710fc226836e90e300041ad85ed0dca19f2437c4490b9921b62fc864090d717042be88698df6219e37e86e890cb1ba4431c6fd0c7d058e0b58163010121863fa87ff0ff60c541e6436b86d6005242fc1d3099a156c14f485d87ce1574150485b874e10ac23e445b883e116c23b4859864a0f8242bc25b05e5) (q (ReplayFast.packedGroup 6 0x4c00886e29523298423b4a818ba217542d885b30a7227a600980110fe5222600980110da91bf613988888bdb004c37e413f827e1e543c98a930ee504fe54885ed0f7e1d5c3d68775027e23b41fd86610f7618440708a028bdb2a444f485ed0fda1d6c3bc825502a20bec33086650c221abc07e80490fc20fec54e45ed952217b45404a978852055c46541cd839e07322f6c2550bda20043c58a3382a228ca2f6c2550bda0fec545877b0f0e05745194a8982a22a222f6c255027e2a5c3bd420784e616bc4d682d70bb6081c206c40d0bd92a6e00980110dc107360e68a2c952327a454887ad0fda1fbc3c9875b0fb61de412a815105f61994357865d11aa2a6c2ef8a9d8fd210a44654a9b8b5e176c22c845f091e1fa2548ca910eea1dec3a987731533095454bc273152b22241794a9195221e54549ca8f0ea92a465418a8b0f5e2a3e1398a8d911223b2545c15104aa2a2617d86610c22038407b4a87898212fc542c389065d04fe0a882f50cba1984443861101ee03f401f80490086201441087f5027e09cc51681cd053d2a0e3ab8a818eba09541398a1994320bca4f4c7fb0fce1ee43d087850ed2054412a8a32827f09cc4f440ad827e02b40774a3780c608b24b4c84b031e2044419874310fd2566129851b11fd207e1408211034a07740c48563056a0ac407582e90102014c13281f89037084430d8012902f0ec404f481384d61d04147880f90c6192a405c5b9082d201e25085728fbf0a2414383688f9309bc13885ee8f6716e438482e088cf043c17582dc822b0f0c2dc8115087a119a3ccc56712b11dfe29087a48e471c8c3b0c28705c91d0613582a08e6709ac14f47238b720da4384871b85120b92384c11706d11bf600886f48def083c108865b01010096012806886130e7418440158e8a0052372c7510dc91b8e38b86e28dc31d3437046df8e561b7a36bc7270dad1bd63a0880e8dab1c6c36a46cd8e921b32358c71f0d611a9e39186a68cf71cdc33d46ed8b6625a21b7c73d06dd0bf639882fc86770e7419d465b8e7a196a1b7c73306dd004e009836e801300241b7401180220dba00ac81300291b9640f80148dc71d8400a46e19036005236fc7df00291b5e3e480148dab1dfc00a46cd902e0052358c79900291a9e3d980148cf7201c00a465b901600521b4c36900290bf617e801486170c2c00a435f86be0052183c30700290c3618680148c3b196c30e40018d4e0002314c6e50c5119b637b867a8bd71bdc2f546698dee19b2036c6f500d918d633486348d431bb435046758dda19d2304c6fd0c11181637e86048caf1bf432b469d8d621a72365c6d70da91b1636b86c48a1b1c24286440f8e12103a2afc6e30abd1a86370855e8c131b7c2af450d8d961432302c6cd0a19103e350840e80db181403645f38c1201b2000c5f30001282e27c8a0a945b00bc516461389f2184a010c00900412676140899c929b0c1451b46eb89ea1baa48ac30d122924e64a68938943724cc48e48ab805a22aa4b8c447143521ce186887286130c244b84969878625a24efc53113bd264e140899293030a044c0496b84e60a82487c059121d076601881d881cf00bc073431f85fe0c7a025c02d00950ebe1ca83ae85c70e6c17148cf8aea233a29fc27d12d50cbe183832e80b700d402d405d806a01721dac39b07690ece1cd83b281db00dc07640ef806e03ba0f0c03903c1078e01c81e287930c2c1e44331860e0cc2199c30706650e861d0853e8a830e842a044a7861a129a234c39f08d10cee184833a80bf00d402f49c9824e27224a3c39f0736251a53fc499099929f61dc80e107cd1906219864094f709c413781970bdd17ae2f58000809b01340fc4a798cae1bf43854947891a20d2109c213045d196633486588cab1c2432a40998132251a53bc55b095d29d613280808dbb1c2436e4a738a2e08ca538c21105bd186e2db82de8bdb043400085ed0c3518e652885f591aa1b9a1adc20d06b617d431c468b800e0352323c6f30dd219a437e86470d16289e513828e934326842e149b38ff226ca537c2810b6e085416f4a6d8eaa06643b64a6b89de1602534c46508c623fa310c62100d90cfe23a833f07c9188630286f50c41299e0da84c48adb0e7c1cd84928707168c2e142e387060ed216ec2e30ada0b72532c1990f79298e13589dc94c3117c3fe4335860e0cd252fc065036608ca52ec3b9079d296e0ce81910f4929661dc83e8938313dc2be405180a22702320c641051d295e2d18a558df6170a4d9c72f0101190632089b30b85294e0d28211045929462d185da8bcf1bd42f380008cdf1b943374a4f81ae0fa2526c3ff0a0201641ac467189be0ce41a383e50d2a19c249ac4770d3324d434c4a4b911a1be2524c28f116322c41e74a478afe1ba437e868b144e2192340c68106b52916163859c9487178c2cd4a41833213b40f748cf857a233a51fc9e301f5282624c84db13a6282425749698882105a4a2c2b50566091c4a246fb92d21bea51ec8850afd24de12a892c8dd70ea42c189370dd51aee35d84ae94770ee418a83d1129612b251cc3ff0a0201641aa4a37893a127c4384a35884e0f3a519c27305e22226444895694630fec2cf4a2f8aaa0f3a516c0dd01b221fa515c1c9056928a618a89d8944f15741e74943852a18c64a186309343) (ReplayFast.packedGroup 6 0x7341504b8582b217ca5c1c4a309852e0601f819b03dd2dfe3798877155d2df64208013001200443724b7b82ba0bd22f6c8310bd92a4e2d985b10ece00245494b7184aa2dc25bcc7c90cf92dde05a8b75818e1fca5b9c87711dd2dc60a8892c96df2db40304a938ece16c42d98a9296db13dc5b5c25f16d315f45b3c6f316cb21dc1794b6387760f3c5a7cb51169d2d8605a80c70dc52d7e20d847696bb11ac2bc85e496b700bc01680fa96b30e542a74b5789ee097c4964b5586160c342b94b53874e109423a4b51879e0dec1e84b4f8be21a9421c4b4d86060bfc1e84b4b829a0bd2127c24f05e52d2629a85d2968f010c0ac80fc968709740ac82f88277053409d80f687770eec20483ce942311ac2f2440f8776106c22e840e871f04d42ed41438732175a030c0610f2a1ea43d38b430eaa2cdc0ae81510f461dcc2ea85d10b6216cc5998a11071e1244096814308d12cce3cf8b32968b03844094b438eaa177c3d18b4182ba2cda59fc70f0d8a132a507c1bf0a6a283c2e94b3d89322cee1038b398d421c32501c0e108be280a59bc11b05e92cd656f878e9667002400980110d612cc644f8b2d95de18f2030c06116592cbe38382f4965b2b544014b2b8db2153a58bc17d004e02d4372406180c22c5a594c519093612ba593c3bb08360f3a238c54f08e21772592c4ed0a95238e27088e2964711642ed4a6594ca174a590c8e10a952c5e56a880095b716c429685d280c3018456a87fa8bdb00242f64677957e229a318c15d04be2b6a030c06115b218c433b4ac18baa299628b854a94272c5c44f488980122222456c19114c918c6509825f115a18c456087ff163f066458ecabf05292c66017802d01f118c6269825f09f62b043fa80490c6128164f189f4915b097c50988ad1632057456087db0ffa1ffc2ba81991502165c3d783fb052a148c3fa864310f6281258ccb190ffe066448948ad84be284c456815d15821f6c3fe85750b2e0fec3fa804909f218c654087af03220a5431881ee9637036c2f748ad96322c2c29a85cd122615a44564b198c7e227a58bc92705e92c5618783a306a5284e2ef825f14261ff45308b1382ba2c4612f82f9161f1974586c8d50bb92c2e3d78b098322244a509cabf113d220624c84db095d19de440806114250e9619c83b90cee1a7c364834b06920f941f484cb074a0c5c23180db12992c1e31a85ff1605284e56a87db0f8a15d415e859904f21cbc54085d514262b8a563c7cf158d2c160ca84ae960709e40f681c9056a035c07c4b0185620ad40a280ed814e03b2562c15d02a21e1a035c7cf0ba216cc2d885d500d614e45624aff8fca004c00480110dbd2bae12f815d15d522062ef806115b22b543ed87c50ffa097c53084e102ba09e415e857515c6062c50180d7056a072417c888103d1280e1dc8a0307ce1a543064afd82fa0782575caeb05f51b6635786d8916f22dc1034afb856a2be612381e095ef197457ac8d5156d2bce46382f295e30af42ce4aef91aa081a576c70705e52bae330861115792ba612f804909f22b9e0f78ae58bf6198c1794ae3857a2b8613c829895bf06fc14c4add82ba2b6e2d78aa195420be256ccad50eb92b4e12f8ad295af175c45f83e495ab097c4864ad3957e26da486c5af1219284e01384bb038e003c5094ad1927e1b442a54acf8cea1b4a566c499099d27a600489e89537002454d4aa9907a01ac5544acb88ba118447f415b8086056c07e4ac9809213e40f74abb80122aea1dec3bd079d2b1e009801100121b5a562c01300221b5a54ac8c30bb1018603088011582018440082730ede2b1454a87be958b01843eb880104e60a6c167876f158a2a343c54ac58a7e2b0e06380b50dc10186559806095832ad444f4abf90c6197c1794a818ff22a0255ccaaf0cbe218c4534ab590c6197c4774ab384d6097c1798a9d8cbe2a2e431828e80c3018454588029533148c5024a8b91a61dc2541c46b0bc501860308a830ff21d745458a8180d62a02545c5df0ffa057412f8ab29507234c3b38a830b5e177c3b58a8b0c9a1c344c24a8b84e62772541c06b1539234e13986fd92ae195e326870d040f16bc2ec4193874e23fa09fc8ed023716bc46f406b8ba217542d885b30a720022030c06100d6046c06387c482372a0c54c80c70f5501ae035877b0f5e2a2c3ae406b950609cc54c8a8d0ee9018609f806106ba01d403e83650f9e01ac09680b50235018603087af0eba1f1412a81930bbe2ad43fe419384aa17442ea85a10b6216cc4f48385071e04b405a811b028612443fe815d05f2197446a8a610bb5018637e87570ebe1c54557865d11aa01842ef8ab880c32abc32e88d50caa221c139811d0ba217542d085170cae25ac03080a3026e064c10346fd91a6177c37e4abd82ba27d2469c5d10baa16842d885b3155a221c326865d0e1a2abc2ed845915760e1424888d29577004400986a695731dac55bc5af13092ad60ae8ab385f2197444388d512ae29844d546fd8dfa234e55787bb04430574469406184aa195c17981070cbe04b431d80610441195e12a82f305ae195c32f4ab18f762abe12a82f2955b09cc4ab4aab91aa176254ac255152904fe14d813e955317442ea85b10b6614e454d4aa78b5e2a9612f8aa385e62a8632e8a9f91aa261254ec5d10baa16c42d985391527))) (q (ReplayFast.packedGroup 6 0x1f6c51d87fb17de301413b87ff17e216cc5f5c4410ba128ee24a87fd14761dec0ab8bcd8852097c17d8aa1979a197a51dcaa117f61ffc5f58bf50ff22a0429c8a3a97eb1ffc4e58c1697d7272c3ed853104ef09dc3d74bcf95021eba550c25f092a1ff42e78c0d0b421dec0ab8aa0939713844e54b0b90ea0f3a4e5c57513961d74161859b092a1ff41ff87f50752097c548c54f15172d9436d49cb892a1ff40ae89cb0a2e30142ea8c0d0ff610643bd8bcf1521272e2ba825f092a1ff44e5861d0b2e16643e282c30eba05745f587f507ea1fec1dc8b0b150210641e7868d0d5a2a424e5c57504be12543fe89cb0f5e2fd43ae82c30b3622441ff87fb0fea1b641d4877b0aa22a043688bfb08322a2a5fac25f092a1ff40ae8bf50a952fae0ae825f160b0ea45f549cb960a272c3fa4b0584be13ec3ff849915a22c124e5c25f092a1ff41d485510db617fc4e58abd0eb9272e1d48575058622443fd83b9139530762a48c1b8d7e132a609c4cb0d8e1b0c34e870d18230f94607c555130930363fc85d50b9e111422b8c0c92570ea40a9842912552fee5fd85d10baa16cc5f84bfb8ff2111422b8bf113d216c42e74bb78ff62b061fc875c951721d46094a3b888a27a224ac5df181e12543fd83f10892306a4edc5fd0ca112566078517092a0fec3fa88e70ffe14d43d7825b09be12e2473c4d90b29125624a8c0f0bbe167c4738a3b13b61ffa51dc4d511cd276e29a87af09c2096c3ca82f313a20b1c32f8a8b0f89239e24a85df0b2e158460785d10a2e1fe4226843f13d214c43d7825b0973239c1794495981e145c2ef84d3092a12e43fd8bfb0ffe165460887f49297252c1e64595893228ea25cc495181e177c1f884490b3615941f084b9071200a46088330892b177c5fd89db0b2a134c60785df0ff22a042e887af0b6616c44f48385092a096c0a482fb0cc61b2c56049db983a1fec3ff8c0f0a2e1fe4226844f087e1dec4f485310f5e30843fa8315176e1af44ed4bb7916a2edc3ca82c70f8a067414a4bb78bfe22d40ca8bb70eba0b2460f4c2189a614043ca8195093209dc25787db0d7a0af445a8c1f852a1f1260ec5df0892303c2ca8c1b8ba21fe42b585b30b620f841c489e8983318d45644c0f8bbe303a60bc7af04ee1f6a55fc26b157e0a32407c19903a609ac14f880f0519305636e863c98270ee41e58860982314041fd87950b36097c2ba87db1433274450c4c0f8ff2173c2ea85b30b6211344f44a1984be2862606c5b113d1302e06080b10fe51b6621483a902ae1b62604c33915ad2fbe6028a810a622fba603c66105e530162e785d50b622fba601c04917c9281612f8a04980309f415c8a22830b158c0c2859d03f607fc1fa809500b92fbe3fc844117dd2ffe25f84c50ac60f742ce4bfd8d3a1b1a4e5c339139527c616489f097f71fe45fd85b30b622fc44f4844d0ba92fee2e885cf087e2fc25fcc4490bbe174236cc47d0db215425fbc25f15912fd65f482fa97e706b40e0836a97e31fe4296853313d12fbe22889e897db053c17a4a458a0229125f5c2f70aa22fa6365866297cf0b1c5ee4be58c2203f25e9cbd301fa183c4318875052200741e84be3833e0a425e9c01900362f4a538c28714e12f86144811105c12f7e18a8499067224cc447868897bb06c45edc27b05312f6632e86610cc6223430886cb099603f41a1854e97af218c43a89ae97ab09e415a81c905f2133436286628c2b185433288c88c2b18545db4bd392f60a425e8c4590292123a5e7c4290d562f3643a8a5c979713445e4c6c50c9d2f1e1f08bc580520cc25e1c5570bb12ef613c82bb0569282610c81888cd30a0c142830681b7037c06d887e84ef065412b8523141109d613a82770bd5180e18f86690c052b960ca8a0891f323e42e24ab58b46175c470c8e10a9119fe26987fb177a1ff433f87c5144a1ffc27d87f50092097c5b287f70e5a0e92512c1990d032ad414a467f8cfe134c5e087ff09f61fd42d1804904be1a043ed81d315ca07b2340ca250d021eba5e0c25f178119fe12f84d30b1e168c5b286db0e26153c2eb83a30cfd2f062698bbf8a421c064ca88e50e012ef63fd815d084e097c57582fb0fea197c27d88950ffe14842e24bbb95c606ac5bb4bb990f61c042e046918a4206642e086910519289619c85270b82289437c8559111f22342654681837e2b8a30ec575111d142e25685590799043616b80a305aa0b5c285810d0c3a1a025dbc15113e928962938a250b820e8c37c84910d2a11641f24a3189f628c2512c52704ae28925dac4fb07f62bc25d9c69d0ca12ec6470854e975f06fc0e181af17552eb60e186a697571dd405a86a697531de406386de974f031c33d4af18aea2bc25acc395072e2d64567834a9193097c4644ba584e62adc46189569743152c0f384cc9133109c44c465784e6195c4ee49c5938a15fa52ac42714a92d0e5a18ba0826304c417a4ba3818e02d437a413182620b5a128c2510a952e861278b4b11fd2e7e29087fe973b119447f4b75853209fc13e8b748cff116424644378cfe10da09bc13705ad2e6e3c38b99816a031c00a4b97885e14942df4b6f86060bfc1e6406196de1e540308b9589ba2e225c9cadb0b6614cc5994b9184b62e3e5b3857e971b096c3c74b8b90ae1e3a5c4c583170f2bbc37341cd853e) (q (ReplayFast.packedGroup 6 0x313e45a828c989b0bd44f080fa9897007c01381fe8e5f0b042ba82790e5e0ad2611c3a91845307608588030a42134c28087f509320ea419c8c1c989313f40da81fa988f1354257472f959e09e42ba872f014e23f2622c52b1887168c620c995187f2aac37c4c3d83921342585cb0b0d5530ee280859c94f70a3c53d82949873168c4ca85c3172e146c2108b429287250c5fb4c37933e0a3a59fc5d90a422cfa61ac895132930b612f8c2905e52cfe4be8994959f0b0c616857507fa167461787f50697134c08588030b461cb43f887f706721c0c3ff84fd0f2a097c380851b14c214940238a6915ae175c2ac8b3e808f011c1d5834b159e153a530c1d11497176446884d08e0714845108a4b13290d2e26f833906950cfe1dc87fd084e29842d185c30df21bfc38186950d1a1abc19f83cc986706640f44a1f89aa287a53fc4d514fd30c612f8700985f042c40184fb0a021ffc5e087949507042c5414c2d8216178a615c10b1006168c30b4a078592281a614c65d11aa042c4018c218b46176250cc25f1431307e216838297d322744ca4bb3861e12b254ec25f09322ecc35c8a9c976712bc0c5819917632b8c3e24a9d8aa2198437f85c508e60bda339c10b10061fec1dc867310ea28d224ac32f0a660e1c19dc5d30ad212fa13bc3a908f5042e24a810b067609da480c9010e81272e54e8b7a86771ff41d48a6113961e5427c833a93970b2c16382c10eba1f143ed815d01c211ec3a086530d651a862ec85530995064e0c983378b56176213bc7f5021612545308277066e1a8412f879505960b1c160875d0f8a1f6c070874117660faa350c7f504ee0cdc24a8a610d421fec1dc83e5118322f446046a1892a298413b8337092a1ff446088bd07ca15542ed871310ee272c17c427784ee1254530810b0b26164435082cb05861e543ed885f91821934361885e91831c342ee46a18ffa1d74350825f0f2a0b1c16087c50fb609ac07089570ca31944326885d8d3a1c3433846a18ffa1d740ae82fb0eba198433286110d5e11ec1d18357007a03f230cc2b501ae23042ee410b892a1ff408586a110ba1864230814f158211ec2a38bf095832c34354485d892a298424a87fd074e21745d88b5308f61fec0ae8ac09763042c42e8bb10ff60fd45dbc4df0fe92ec6355887507722d42576c5550bb51a8642e84950ffa11743508bb115da1aa25d8c47b08ea057420d8bb695db16b454f46a188ba0ea461387f50d520ffc1fa875d0ff605745af46198216217424a87fd0c321fd41ff875d14c2057435085ab130a1c4c38888770d5e11ec2a382f68d43057439687f10fee19b4350847b0d6621dc60d860711e3098417d46a18e5a1fc43fb8c270326197460d461989be042a263c2f917d2153214ecaed0bb9042e13b885d0b1e125414e87fd0e5a1fc43fb8c21098e053c0ae815702be1d741ff83f90fea1fec1d483b90622103c30386190d42042c336440f84a62ec42ee4311884a0c445a988f10799042e2d6841b08ea1aa434a840f1362028c08546a187720ea42d589850e161c3c43a86cb183e0f42263c4c707520eb41d387f507fe0fd43ae87fb184e19743548c1b08ee106c1dc872d0fe21fdc4dc87110e1e1c3434e86c514fa26c43ed80d701be23fc2d5849d0d421334515c2691455309e46a89b897eb16ac5fa4c2587720f9260fc54f04be1e5418783150ffe153c2a4825b0a2e299c3d74c1b84a60be2540c3ad15012cae06b81049503057c1308b2b08f5217613b8495053a16742698a810f2a140442e4c178bb217742d58aca950312545f78a80981f0be433286af17f7117c23d4bf58b5a23fa5f7c25f15d92a0653085dc90bb0cec3fa44c78bba241423d433b8ffa29844dc83390e221c3c34e86c507ca15642654193875a064a14ec7fd0e5e15d419d85850b0e1f6c53089b90e261c3c32986c510be1e543fe89b90e26194c388869d07ce1d7438786cb0d8a217414e829f098e0f942ac83b909961fec26f84d50fea1ffc1928a38898f072419c84c70fea01641ab82010746092c2a7429d8aae156c2ae826b053a2b5c3e284cd067213543fa87ff00b206e41ab8961013a080a1f3c0e112ae15741f3488183322202495cb7b0cba1a5446a8671981e0f9a13bc4950ffa09dc3ca8c1717f61fd41d48c1f0b3213f43ff892b0eba22443fd831507723084338492b84ee1e5460b8c1f0b3213f43ff8bfb0fea2fd412d87af092a1ff454087c503622dd45f7877b12561fea540cbf504b61ebc5408c1a984711ec35486b30d2a22d41f2855d051d308624a8a60950312543fe815d04ee1e5460b8c1f0b3213f43ff8bfb0fea0ea45fa825b0f5e0c545eb86ab08fa10645404c1f97ea096c3d782770f2a0b2c3ae82c10fb612543fe8a0318372fbc3fd4bfb982e09dc3ca84950ffa14044ba85970b321d741fa82c117f5305e13b8795092a1ff42ba87db14c226e438987110ca61a7460b87f512ea306c3ae82c701c21d043e24c17892a1ff41d484df182d306e28089750b3e1d741fa8a7d0ff5305e24a87fd13721c3c36585610a92303628b85ce97eb12543fe8bf50fea0ea426f8a90980b306c2a748f791ee0be25fac2770f2a12543fe897517ea1d725fdc7fb14061f6a5fac15d17e30be4383c707137128ee1d484f90a9d272e0ae81570eba02fc3bd42779396) (ReplayFast.packedGroup 6 0x30fc61540db81e6042c40185a316ea068c39687f10fee036c32e86f905e625fc17a85c3176205341bf8bba81b7036c3ed80f316ea00f46168795110e2fa412582f30cbe218c61081c903fe062c5dc89530f892ee6616879502162ee44014c2181b61f6c0d18c1d81c20a925f4c0db0fb62dd401e8c2d0f2a042c40182030402072439987c5177306e40d88bb881e7036c3ed810b1006168c5ba803d185a1e540d185c10df2221c60e824b040207245f480f305493076085880313af168c4eb4c0b8496080228fc5a50a3e17025bac10b10062dd433982f29783135419f4bbb884231525dcc7af0a561ffa5bac1a301b61f6c0708c2d0f2a096c3d788130f8a0b1c0d88b750ef605446264bb181b61f6c0d187fb0216200c2d18b770f8a2aac0d1865d05ea0544065877a973f036c3ed8c2d0f2a068c0858803058e1f145bbc26b0b462a544ab4b4781c231324acc2610a4a25625a1c30f007a0d52590c0e106722c841f4855d0ab20a8c5e484ce96431a7c34d86530d8a0a8c2ad84ce963709f413f87f2912322f44484ae984ea181a545c1d315161762567c55d07d12a762ed890508ed2a2e46182a495070384503c33914b1267e0f6862b0549250e21088fe867f2c842ec41a381b61f6c0d18a190f29079e1358877116a194c0f382f28347250c0d187f50eba042c40185a30a02281c2b18a831881068e3ae81a30f2a042c40185a318820cfc4a182cb0216200c4cf859d0ac62a0e28b85270a421ebc3ff81b1097d267e085880309fa2e7a4a1c7c501b61f6c0858803121309ac2df863d051d224638685d88db313f42ce433f82160cfc401468f8b4e170a339c65d0b7f235461041e7853e079c1464347951615421a0c6c110ea0f3219fc3fd07f20cfc3fd41eb83a607ac1a084ce84a3148425941d58b46148412f89d68347036c3ed833909ce074c08588030b46292a06dc1a301b61f1430e84d30aea0af42cd810b100607543ca834704a21fd41fd83f509f61ff43fd87ff084e297434786cb153916562a984ac84a307543ca82510eba16540c58ae88b2b036c5d8434784a21d740ea879501b61f140d1861d0216200c29385210f5e1ffc5dd84fb0ef618543fa42518aea036c3e281a3057a166c30e84d30216200c44883ff07fa1fec3fa87fd07720ea42df87ff067219cc1a3830f04a2145c29387af037e2e0c60542518346036c3e282bd0aea166c1fe87fd07fe1fd444887fb03aa1e5430e84d3017a1dec12f86d883ab036c3e281a30c3a14043fa8a350ffe042c401852109a607542ca87fa83ab068c51a87ff01b61f1430e8575057a166c1f88c1d0ff9036e06d87950582094206dc10b1006168c0d180db0ff6224c3ae872d0fe21fdc0ea825f0fea13e438085250a36011a463c65d05e5011e27c825f067230240238a61168629a446348b382a222cc14a48938aea224a474c5f311cf1f241474861833229043168863127e190e53b828c83ab036c3fd81a30aea07543fe83f10b2e094416087950216200c4fb8bc10ffd075612882c10f2a097c161875d0216200c06d87fb034615d40ae82fb0cbe24fc57587f507ea27dc2cb87ff09a614840cc81d484a3036c3fd81a30aea166c44883f507e21d743fa87fd02ba0ce422f8c2281b7190c48483fd0eba068c43087ff146a1e5447387f50216200c39687f10fee012427c867f084210bc4a1899f150603e40c681970cfa2d1c06d851b18a623a41284a358aea0b044d4c4fd0b31267e0248943150603e40c681971635242647387f502160cfc40148e78c86042c40183fb0ffa22c6213867e90c3190c08588030a4221843fa83fb0ffa28d4213868d0dfe1712430c10b1006148447345bf862a13ac19e852109520f2c21388610d1e1a3443d86ff095a154c2df467f8cfe1c1437f88b50d1a289a33fc99f0b860a3c2aa88b08c87068c2ba859712120b0c3ae810b10060b043ca83cb034615d439687f10fee190c3ff89f70fea2a0c4fa89a902921a4c346867f116a1bfc20c8c369507183c30888950cc230e24d4c10b10060f2c4fa81490cfe0ee420c83ce8c87134c08588030332126414a864310f614842574909834624224bdc6b90dfe26521ddc199096626a45dc434b89da30ca0d1c1a30fea30bc4bd8a830ffa068c3fa83fb06961fec08588030b462b3c3ae85750e5a1fc43fb859d05821e5461885250a360eec6148c3887771be438286ff11aa21dc34685d707762d0a4bdca830ffa068c3fa83fb0aea134c2ce82c109c21e5248cc607032e063413885ea8e5f25ec14a41a389be042c4018c2d0f2a31641a587fb07721cb43f8872f0f8a24644ca87050dfe22d43468295051e0f441378271062a0c5c00086250346096c38049198216200c28b85270a421ebc3ff81b5098a12fc187849706722f5c36084ca8e5f042c4018c2d0f2a0d2c3fd85a30e5e07240ee833909a21b0444a85c316ee10cc3bd434b86960b0462d434b92321fd454187fd07e215d41a5859c98b730b43ca4c5989a6042c40184fd0e061ffa48cca830ffa0fc42ba8919185e167248cca830ffa0fc40858803058216443ca8919112f097c44b4c5783160a5248cc5a30b86265420c85170a4224643ff4c09877e118c6044c518a023142629c51b18a53156129895911fe314e2d285c098a30fd42ce4a35877228d2479c8f30b85)))) (q (q (ReplayFast.packedGroup 6 0x12ca50bc0e11515282e4c287e893bb1e9463587a891531f5455987ea90fb08fc177466b89c213543d2438b8fb2214c3f784b304d631544ee4387850e30841774127824e0f82198c325070d0946108800d000e1f7c1438251066206b42518c21070e0cac009852f0ec208cc0a088a8870f128c0d683e10986114c297801286630944108800d000e1f7c19883e108a6049c3b0801286630844143800d000e0cc41c483870716285c1188181013208fc09682db028215cc2ba82ee84a3084400680070fbe29c440d85b508a602fc06583e1061e0e241958a170316069412887a90ee220b43ec885319822fdc3168863127e19aa128ca0b0f221e6c3d284eb04a221f414a4a0b9416330627684f91051282e5058759022e1db2505ca0b0c5a2fdc3e581171051282e431893f04a20a543ea451d941614743ac87cb15d61e42505c7a90ee2282c416451d852a244c436814f02be057433086ff0ebe1c543b287550eda093c28e4cbf8642114c1f04cbd82a2244a65dc5cf071a174261bc863112a30da4c5c5350b66174a3efc1130b721f7c4c54ac987ea21624afc4f70b06257c5644ba9853209f45d44cb9822604b265bc26d10c91d862db87608c3716e408982e08a53143c30d451d8b4614744ca85c30a52107447f4cb590c60a52659c42d02ae32c622f8a9c995f05141588189048a0bb22ddcb5506d60da42dd4cad832e06342f746218c420582655cbc3053d32a605a893d0c93031c37245fb835606f437242a381f6192415241eb8332126413581d30546192c327893f0bf61b140f584b098ab194c35e4c4f89320b2c16187a90fde066426d826b03a6133c62786c89813044c4054bd58ade12f21cac2bd17a9064e1ca8192874b137c1d24b63969a2d8a5cec30117390616003818497bf00345ef481f801a207a483c2c7120d00160058004941312945044427884e168c2e18a9f0df12f562ba8bd497b3098462a4ba189be2f625b1c39916c52e761cc8b9c83d7139c0f5492b88be24aa0c2c18103092ba62708ba0892b00b4574431385fe0c4a199c495066529a61cc8a6895970e6456545e785fe179a600c5ad18112f7e0078c00928b137c5ef481f857e207a40dc287103501466428944804301440104871801a21c2483ca35120d288626a8a20842714bc10940058b720012026c265009928a626c8a2898b30b2c62c4a09850e28225d1c0cb17452d8605e8b6095771edc55d49e98ff227a254dc83d1535308e2db8c22963709ec58d402587160092400c0db1001084e0d68212902f018c40b4ca783060782574c043007e2ba22afc9570ca6157a4a5c3150ac2173c2e885170832252c5144ca580b224e24e1c563150d08f6027823d1385328e06089389943158c27d81fc993f08541724c658a62173a5d9cbb307c103be0e98c6480e301c402980ef02090c6618c819f096131962738b2093b726a43e547b3935220a21ddc9db12ad045e29083ba800b045c144800f000a0db43d98c6505c932762b184be99370a143704c998a6a08d264bc0c90dc1238647085dc809b06cc026405189fe014264ac4ff097926ee19284ff1375324e06480b70dad2e4e2ea8b930ba1324629685ce9143125c2ac88a1098125064a0854891fb321447e4c8f986601740ff41df8502077c17482b0991b1abc13b4c8b88be09da542c19d0a46311a4d4c4df1825241e27e8907135206e42b18acd098212fc1ee8a84959b001c00f8c4b047b080c11e81e292fb25f41034a2389b22b32438c00f14450c4e189831910e1304622f8c10828b0ad40a282b099131e240638c74990f0f242b94b0582ba2c12642c03700720ad2133c1fb1866099a511c28314451afe35f854a9907149c4ca4c818e16261263fc38507692c2e0ab84291615247e1fd891e9783168c2908bc098fb0ee463c493d84fa24f263dc18b0372311c4254c798866268263bc30f126531d636680b50f1131ce2da8c2e98e310642e8433587120cd2634c3b908be31a40e4861898df096c3dc4c6d84b61ef2635c52112f6318a634ca7f0d86319e38689b898cb091410d4c638a42311e24c8c4696172c2c23b4c619206078a62fc429153931762ce859907f6178a42ec45f14fe1b1c361885c98b7096c3ab4c598a0201641014c39803e0412619c1fb012a07fa53ac23f14e923ce21688f2985f09ec17048898f06222215bc5a30a4213ac19f42af856e0aba616c6c30e1a1b1c34e8aed95da0f92609c33908be304c2a9855915ad30ae41e852d0a662a6a614c3b70aaa2c8c20b4c238b6a16e45be4c21848a091c0c4493b835e24ea1e3c3c70152105a35bc7ad03221e4a28ec5a50a3a17022c0c19d0b022732347c3d10ab212b22c0c55b0d6e160223ac3a908e9108e211868e8cd70f841878b748bcf179c335831e90d321a44ca46b78d6e12ba5f4c15114792e7e2148a46910b055c44289208fef198446689208217042c0cf849901b6200439687f10fee135c2be86f310ee2e7c179410b852a042c06d84e910012eee15f80eb0209042e43186e902152ee63798bb1916a0a525cfc57d0dce1bcc4468877116a0bd40a5815511d208e426648e7833e239a5bac28d0ab612c22cac18f0bdd022e0cc84b2811302240458550834716542e0410b81b615f440040f38116021c23d40db973e042c40185a3185a1e5406d84fd0ffe) (q (ReplayFast.packedGroup 6 0x8c412588c703b60844119818b0462092c00680070fbe285c42981ab0fb206943d484970fde20743a78181111a235453f85d90bba07442d085ab133a1454041801306e229a2120c2410a8118ae2da85d3042200340ed82310b6a08cc14382df047e0b940a0818100be001c3ef800f089e173c17785e50aea321a238c6610da611c417c449793a618ac531438783d212bc0e4849703110b6e00680070fbe08440ed8a17070e294c11885170426214c16d87a889e31a141d74387870e13dc1258b68870f003400387df0422076c50b824b070e06ac0d2818b0f221e942748bb90af911a62ec855705210e1e00680070fbe08440ed8a170466145c109885309d215f447286ee85b713c42be86ef0d96097c2a541eb930e0a520edc00d000e1f7c03381eb10350256434857c80bf0e1c02f8211001a001c3ef809514e2206c16e856900ce27ac08781db04a21e9423487a905b6135c3d34469801a001c3ef80951036019c10882dd021e09440ed8a710ad227ac1c38467845a0d1e0c589dc85b7092c5df4251801a294c132898283b70a1c065809514e215a400680070fbe206c4f5805f070e019c0ed8211017e079412882d10b42158427282db0afa22a437482b1112a05f453985c085b7032c04a8a710ad2003400387df103627ac02f838700ce076c05f82510932270437386e90dde223449f86cb18c61484574425194e21584108828710a61f640cc84d703ca0b444e0896f0dd21fbc49f82b1110205f453941db812a017c5388569001a001c3ef881b13d6032c4d2838710aa31ac4284095812a0e1c02f85e0812b07ac0068125012a119c0a081db14ea294a0edc0cb03d6003400387df0422285c02f866b03b6062c116824b16d226943d341db83d6049400680070fbe084450b805f03b6017c00680070fbe08440f58a1703e609445b687a484a3017c00680070fbe08440f58a17012a119c16d81f30a2e08c40a0823f0102027411981810cd614843d489c109321ba449f84b1061e150428a801308a60e420f9c8510a4221520edc1250cd627745b68c3110a9025600680070fbe08440f58a1700be02640ed8231045a145c0c58149012904962da88fa812b277404a8b5710a902564ee866b1861024612f893080bf0a1c108805f07ea04942b582e50246003400387df050e032c1c3805f07ea04942b5821105be0b940a081eb142e02442b781f304a2062c04a8231068e25ec2348a8b102e1e8c3d287a910fa235c631481780be0fd400680070fbe0a1c092856b04220b7c0f58a17012215bc0f9825103160d1c01e88169517112c246497b8cd6025c4bd48178cd6097c573434780be0fd40928287042215ac16f81eb07b200341728141012a08c428b80910ade07cc065838706a20e8c184835509a625ec40b8a8b04be0d1a545c7a30f52117c55a497b8746145c4ce80bf068e0adc12f897a8e072f043d2409587ea08fc04a435186120d42128c05f07ea04942b78287042215ac16f81eb05ca0504006822d184202560408095013a0c241ec835083e708441438c51034a294c0f9818880bf0844143800d00be0fc4128856f0ad60b7c17281eb02821c0c0d28a5304ca30840404703801a001c3ef8211050e017c1f882510ad60b7c0f58a1701960e1c0488702942f06b419882328e070fc4282866b0b3a285c3cd87a50e061ea250bc25f142e1f545e087d8942f097c28e882d10a60ce40cc8a21189e1b2460c87708a3b19cc477405f817e017a15bc25f0f21017e00680070fbe017c40d8a710ad227ac2d083870a3a0ada4f5c1ad0a6e27aa15bcaa3056d1476065805f14e2084400680070fbe206c03385a10496294c116818b0a3a240e12f87a28a3b097c3c88cb51901017e0f58211120608cc0d6818b00be003404c8467028208fc040826504960e1c065851d056d240e02f800d03d602642338141047e0204132824b070e001c3ef851706620adc179865f0cc2225430889950f5220b455e877090fb168c4c242b7904e213c15b884a8b17330427587a488cf084400680070fbe04b43b0845300250cc62978330871709ac4ab405f83d6084402f81db046208b425d8504845720a440787e083d7084400680070fbe0a1c0338063002612943b085b7028226741778c21049208ac28a41db8422003400387df050e06945298a3700ce004c2528761184207aa02fc211001a001c3ef805f034a294c51b806700ba004c0ed876103d70504040405f870e0844006800700be07ac23382e90102018c51b8231035a049c335858b070a027c0a4838b0b1b213c4d4882c8b170844031800d000e1f7c00983b30ec2048c04f438b859a209c381884a859b097c5f841eb870e032c16681ea870f003400387df0b6a11542e982138a7214c400941eb8122178c2cc4091850e032c108800d000e1f7c2b285610aea049416f82e507e20fe41fa858d0b16161c0a088fb10fa084c04881eb024d0246003890314a6024402e4213835a084c64e83318a6e004a0f5ccc10aea0cc4413884b0ed61f4c3f480e103d50cc62ba89a9105a1d8c3f085a3142d049e3d189a90f350496108800d000e1f7c1438251197e004c40d84a50ec216dc0a085730aea0cc443e8125070e08c40c581ab0a62294c09282310a2e049c18785750cd602fc1c5879112f71ea43c98b770ea90e2e1c588a912f6) (ReplayFast.packedGroup 6 0x14f457287e48a7b0d9c1ae853b00fe01f415e827915c6009c0e3817f02fa0ac417685b505ca27242e941d381de0d941b3835d0f3221042ef883503a62b8c29e80b9016a20c444484718772117c58541d381de1e6442085df106a097c2bc807f00fa1f9417784e103a6195c40085b5185e21a441c8a7f0d861c3423848699392283a3ccc12b06ca0d9c1ae8ae30b4614f405c80b5106231f4444426783c2099a319c4e104ae184e29387008adb15d409540ef825603bc3cc87cf04be15b42ba82bd04f2079403f807d15c603b457e82b48adb15d415e859b06ba0d941b3888913e2224c1ff88351062208c0ab84290752124e47b847c81df1e643e780ef121604ae50c87e481df03bc41a825f02561f9422f84930ece125645c865d110e1a541f3449387fe100e4d4882282571e643e780bd0f321f3c13c861d057a03bc41a886901de1e643e780cb080503be3cc87cf02560b243b382bd0fca124c1fd80ef1045124e070825f10120e4c1cd839f0926122c0a4844b05f220c432e8661110e1a5430882a512ae29f407d81cf08ca1252095c7990f9e0e6c1cf856d02d21d9c309882307f604ac24546139102052414c818b0c2515b63cc87cf07360e7c2b6849107f60fc41fe882310621d9c44084190532062c5fb863314b9220613c80ef0fc921a62ba83f5106231a427d883890cf0d3c433832900b5206e0a480608f3315e412f86770f6e1474420835d121a0bcc400865f184624fc3cc467793a219da3ccc5cf0a2e14d444088388ec3066414a47038672208a32dc44f0ba918ae2da889f0ff1162612582f28b0f06cc01182348b0b09cc14f453d835606f432d44a58892122a233c93f14510c9e1ce807507360fd41a78867064e016a1c2c05910cd0cd612c88fe83c701fc13c827d03c5099e15a80a70cb5086616081fa842f04b408880c70cb5061622b84450025060e29e85b506c206142ba818300fa01fc41a82ef137229c438987b710ee215a0c1c1850aea15942b1828703060cd40d48467184214cc29682ef0026051c2228c088307076c2da82870f320b7c089817f0306086410b8013197616242c28266866b076c0c283090aea15942b185b506c208fc1438007094a174c2e885170b0a161c19a83e1071214ec10c8761021e0e1219ac51712de0cd41a78939012e31fa252c24903b606142ba85630b6a0d8411f828708ae111400982190ec214540878517070b0bbc610818b070a311c26a86b50d72235436985dd0a96096c22f87ba830b16d41b0823f050e06142e9845508ae1114233862b1036129410c851504920b7a315c28706ce01f403f87cf106a20c441c862b15fe0bbc40b8a710f6d119e25184668c570b0463441858b6a0d840c285b506c220d411f87cf06ca01fc03e836706ba1c0c57f82ef04d629c43db853b04b618ac16589cb0ecd1c0e1ae836700fe0a1c16087030a6a20e44d48c6910463144418470383ba0b04381853a876706a40d2853a86c3177c22785d0849309242a04185850e16d40c2881b094a15cc1b6800f06c20f221c2cc6d0faa2afc3f54361830a206c29682870b6a12942b9836d11f60c2428b836118fe0ecc02b850107ea0f641aa436183b60f64434418583b616d411f828706c232ec22b85df0ba6145c2998389070a21a42b988e507c2164c2c783f903092396472896f92de1eca472c007001e29340694869847e003c43488e518a20f224b7c4d512de096c63787b514521ae436982510f7525be26a854b0da224fc4b787df0f7228a43da496f8fa228a43e548e58f66235e46b87d3070e1eea46bc9db11ae1f7c45448d784b622a2434c23f05820b2c2c8859306120d3c3d9886904b622ee3dd88a993521ed2434c4d50a961b3c44388691117276c3e948698fbe1eb41c587568f671ecc425481b83b616d411f8287000e003c0098113088a0b942e98183042e061c29d870311760b2c069481784d62a140ce89a68a7b08fc42081db0fb21f0412d87df10a6128c0d484fd097e13041c4853d141207240ee89cf0fdd1f7e29187de8c5718ac38147df950a13545684703835213f413344678352236a1c3ca850d721b4c1a3c4d505bb148c12d854a828b05140ef808084a30ea42a4423f858e24f2118cad1188d076e1188083001a001c3ef821103b6285c11f82dd08ce02641a381a504a208cc0878386868f00340ed80070fbe084450b8083047e0d1a342c92710f1119e529834685bb08fc04185bd001a001c3ef821103b6285c16e810f04a21c0c233423f8a3a020a118c00d000e1f7c10881db0026206c25285b70d0a08c428a823f0a811a1600680070fbe004c0ed82110ec2043c1288a1701061a141a3c5bd068e0844116870384961c0a342c1db0422003400387df00261d840878251142e19ac0418517186118ce2fe86328c5b13b45b5462b8392222a24bc8df11dd08a638585d88107003400387df0106084c10881db045208b40d587d914a61ea450b8853071b145c12f82db89da2b44440424187fa1232114c007001a1f7c10881db142e020c16d821310aa145c143822904821ea4128810f05ba0b9404c8c23070f0e3409642418496214c12087d9017a1dc43ec8ae30fde074c3ec8ae30fde307432786c514fd09062768211050e06641208ad1070d0906316893f1101020e10881db046218ac120821103b6))) (q (q (ReplayFast.packedGroup 6 0x80604b809d040116962d885b315351296554844d087e2a6c245c5b118c9114e16b8800883b0ca4183439f8f722d24422439b908e1e2c22a885486cf11dc1ba847a868321243c6845308862df214ec4550882114444440fb8bfe21dc15a80d701f60be401e8c0a80fb0a0415a4001800220f403e857e80030004420839b073e0d9c41a85df053a20c41f884a4853b0d041b38835053a1d9c31582c1058e1f945a287ce86830d9c41a8341053a1d9c00088410bbe166448f857510461f9419c84df07172a0c34f869b0ca61b144ab855b09950d0631584fd0a0220e44a28822853b000442085df0c560e6c1cf82cb07fa0a744b1848b104613f420c8449067220e44188a1f062a0ee41a0438588be19421b3c9a910460a743b3836582ba2cbc4dc435d858225e214ec62b0a020ffc1c2407f928228a203ec07d107a1b9c443862b00fe0b0416382cb0fca1f3c1c5876680ff01fc41a8217984e1b9a03fc001108201f441e807f0fca1b9c46a88870bb2155c2a9821712c6255c3b3421780fa20f4373888d0c56134c2808703099507fe1fe81778bbe166a03fc07d107a000442086e711aa01fc2ef89b9106901fe03e883d0aea1b9c446862b146a166441c85010e06287a03ec1770f9e07fc14e8367000221041b2807f00fa0d74611827b0ba6107417782df05c229c411380a90232048c10b4491803622aa20ec5170dde1b2c3db825b09ba152a1b3c001108218ac1b3835d057209e44b2841d0ff2308c2e98299037214ea20ec6e711aa0b4c10387f883ff05dc3e781ff053b2e1c3fc41ff8de621dc42b87b700020d74611827b0c5601fc03e8bdd057227244c441a38bca173a0bbc17700022104379887703461e0c22a88570f6e1b9c46a82f5029207fc3b3815d106a251c1f78823053a0e4e2d085d8853b1b9c446800110822d24510883883ff1bcc43b8177034602fc3c141e38bca23ea0d1c00110820bd40a4815102ae1d9c41a83f30892251a0d0c6f302f322d443c417790620ee4374887507a21bcc45a88770dce2354404873907260a3c14a82f305ea155c0bc8271003a098412985ef071e17ca052c6f300bb22d444f4047803222aa000c5a300ba20e429085c10e0a21dc00088570f6d000624887e50c560a740d1883d17ce1fe42d4827300ba20e429085c10df2195416a82d70dfe1ae410e828b008e202439c849909aa318c25686dd003a05dc05280010c4a06820d1c05d10721484274886b0aae16942d381a280bb017420e40758b52271202ec62b053a06e402e8567058e0a6202ec5bd0c5601d420e84fd09220a740dc82c7159a16740f181ff0206317402e41e38c560b1c0dc81e30531107641e84dd083a1fe441e84dd0afa1bcc43b862b053a06e4179824b04b61edc32b85170129195e315873d00fa01d41ae8235045e161c37b80b500d118ae023879e883b12443f2857d0dd2225437988770dce19544048739072616a4139813110d610742e1437b8caa21dc44a82d705e604c42e1840b17b1068e29084910fca202439c839309d2248437386f30dd2221c43b893f112a0a8417982f503461714099826104a60dec47f44918c56011c3cf829d057216f424884d309ba137c41e8c5d10451246023879f053a0ae41b3836506ba12444f48bdd0c261eda315c36706ca0d7424889e9008e1e7c14e82b90aea2f7441e87b709ba184e12d86128bc324bc3864491853a09e4023879f0572124441c856d83720a6229ec0ff03f112462d1852112fa1702231c33907c9107616b82f308162562201c25311d10a762d1829d165e176214ec7cf0b46310c14e8c3f07050a7620c814910121ce41c98403029e11bc20e89590539100e29387b7008e1e7c2908839036a145c2d18835128e100c41e84fd07e21314418830f0bb22f5c38544358b4630fa201c5bd07360e7c2bc85e10922106452b404784be011c41e839d96ce27020b4c525086a1712095c5270b81011e095804708be05a45898766864f16d42e941d382ba03be12f88f704ed011e0e981690ece03bc4048739072620d42ef88410b46097c19383fb07e2208c41884f9085e011c28d8700864f03bc41a85df1082097c20c853d023a202439c839d07260e6c1cf848d02920bec32e865f11aa21d444a8c53132a0dfc29088390bae011c2318823086e13ec63b834e83a7074c3e7853d01de0e6c1cf8327080620d42ef884104be23e433f814910620fc4545440382d21d9c22f825f02ba23dc23b432783a61f3c0b487670a7a03bc19388390a4221042ef883502ba117c23b86b30d5622d443a862b14ba15b422a8830864f05a40f2839d00ea0e6c32b8327106a26a4201886710450c9e0e987cf02d21d9c07781e510121ce41c985df1082168c28d8525008e208c33f84fb064e20c232bc1d30f9e03bc32b88350bbe0fc4420867f1061195e0b487671352117c41183f510620ee41e7868d0d5a057423b416982d20ffc1fe8823135220d22b6c5170a42174c4204169858615d40e987cf01de05a442085df0b3a20d42018a25107105a62de853d01de0e6c1cf85e302d2090420c88970705100e27d84028a7b14f428e88408a7b03bc1ae836506ce22242ef883504cf055c16641d383a6099c42086330f6d099e2b681e500fe14f409582bd04f22b8c49d81c304cd14f60e987b704be15b40f288390a46) (ReplayFast.packedGroup 6 0x69c0db86f4880327a420080ef08be0fdc05e82bf127a02c406086d513221bd2200c9e9018a1002531c69515d927a64f48bc514e929360a48a3c94370ce427185e10af61b9c34a8c1093d31cbc4f480d708be26c445e8c6693d303bc53183cb13d215845e287d710761d2c22f83b9133a1e2c05780bb0dc22ac440085af04da2adc52687130e1622d432c88750c120a4c16b8a1b164e2d44051801d12992ac639c87bf0bca096c2e885cf0fbe1114615885094931c2c24c8608941f10645ea49e981de0f2c5e2845f133a1e2c4f480bb101127a615f82b503ba242a49ac55309990ac6646871081df0ac407789350aea2b8c05880c10202283c00a493585621e8c077884d0a0713942c186f310ee0aec05880c1002a14fc55842b181de140c5e287a70aea0ffc1fc879b0f42117c1dc833907ca22f43868ab710020ac44f4450381de140c1ff83f9181a0ffc524845f017a109c416878d0672055c214893515a12afe19c8ad094930ffc2ba8579017a0ac440085af08be2adc388869d15a230640ab8c5e8a0703bc2818a4914b703144234a498576296c05880c1018a1bd429f8a4894b702f4062878494931ee42728c0a941f05f45de45f58afe17d455f472f978a296a281c0ef017a2f1450742b1857609e414c8101177a05f45bf40ef8a0603bc3e9884d0f460b0c2ba83ff07f2209c421833909ce1cbc4278a490f4619043c382b115f21eea320c4330c812be60ed8101142d1cbe426872f14932004481890c8e5f1e8c1ff882709ce0ce41fc884307720b0c397884b123b16d41dc87a30aea0ac43dd8b49120610644e88a4881df140c07787d707fe276a077c50301de247250bc28100fa2be415942b184aa06441588aae923b285c48e8a7507f21e84606c82509ce304a53ac91d144f26a44154a1794b60ffc4d48a168563197433086950c5e29640f480d7039201f2077c50301de1e9c1ff812681df140c1588a27123a29d407783f918492c4e2da85ce81df055c48e882b08be03ba53ac78b07f21e12513ca0f07fe269a507c4710f1527764318875144d269e4d48a0e8563140c1588983123a30bc53a42b18a060ac44d389d31001269e22f83ff134e229c3df49a78b6a179412f892918190ac61e5840113ba269c589424385020b7c1588243194d30be1fc891d184b26a44124c0d90a2303416d4b15842a1452589c3cb0b6a1004161857511520ee422f828103b6264c0f086188a07140c5e28afd909e2ba62bf85bf0dcd18e631c857e8a072f143e9883310221d0c3d1857f0de621dc45a85030f0e2ba457e8951849e2c4a281c7d30afe1bbc36586e9127e1bcc43b86e70caa1e8c2728743106615e4078811d15ce1ff414085b513360c2455787bb132602fc20080550bca240c494884b0a06153c0cc8b1512a1021e043862095cf16bc13682f5049e2b9a610c1571479307610b858298330ce43c04c0b84aa28525fbc5b513192ace559879497e317d42bf4bd58ac22632586c57f161a1b9a5e2c2170afd2efe17482af04860b7a02ac03500a927264e4898c977314d45c148f382ae23ca5bfc2bb04f232142da80b101822d524f4c9e90f512da605d86d696cf117c34a88d513622adc06b807d0f892cbe2ab898496270bd4584c14b02aa17ca57eccad05292ba6138886495cf04c41798ae5811a1882568c45f18492b3612d88a29107160c44188dc957f2adc3bd4ab582ae2d5a559ca990afd2a9e55b88029547160c54ccaf50dcd2a2e5bf857e94eb26242004a73829e11da52ac5a314a9298e1e5840094bb02c406086e094b7109c42a4a538b4632ca526c45f156e22fc4d84a17884e20b2397c199062a1cba507c4710f0127a621387a0915b22b454c49dd954e036a4e9cab700bb017438949cf815e02ec37249a788be229e4538aae93432bdc46e48a78cba197c46a88631356229a4cec84713230ee458549898bca04924c3c3c31811260e553880092fb095433b497b8f7e25e612a8b088c83168c320855d1341068e2f28928826f14c40d1410d826e04324b7c93d12de0a624b9c0b9019a2d524b8c43f15fd259e004801312cd25be01386e092db06d44b6496780221b8a4a3c25305e525060b38080921702ec05786e091f7013413289910dc123e62238a9a8a6f130c29b852f153610f44de48f783ba25ca0b7c07302dd015602a808091cb097c51d48ad96e61af2440c6cb1101047e08f82d6912f02fc3c548818cc623ba439c0b7192d086e29c821a90d3111422b8a9a90cf14e454d48418a5a130a41ec451106920e627a84e910510d061e5829d068120d60088009002600520e2c00903890cae196832b10630dbc0088013060d208e2e88cbb08822a6a40fc7eb16921eb2404c28319351fe601b8039055d1f96514884a8f9f210c22787848f6f1744298879f888a17b23ccc25b11710d4618783508f0725c45994767889218fa39eca5b115a1e3a23cc41908f10f5e2b783d7098506161928bd5159100060008184828b00040a241db8002076a109c00104250cc6000833081070004041405f8002017a004c0010011004600080108e73000440f40138002004a04cc0010131014600080508e070004439416d800205b237bc00113390206000808082c700040b1465780520f82328c44108a22a6a31fc3e112ce2f12315c51911fd189612d863f051d)) (q (ReplayFast.packedGroup 6 0x1e144d880d7065f293408242ed80aa014400082bf049e028405f82bf015e0bb43eb87d109ae15ec3738b6703ba2da2176c2ed108e12641dc832f06a320042d7826d16722ada197c2bf050231a2176c2bf015e15fc37386e90d2a235449f845f156e0bb43fd89b101ae255405d87f285db0afc02c80af0502077c2da899b0102059c05d8105082a035c4d88a850f7101461768055057e02841278a270afe1b9c34a88d500a2117c55b87f50672298a028c2bf0502077c2da899b0102014c0b3810501ae117c338400180aa0afc12780a100020bb4184805110a230843c4405180b20afc27f88f706ae0d54194894f0cd203a4082809b00a10bb6513857f0dce1bcc34a88d510ee304446e8c188003015415f824f014200041768bc510a10bb615f8059015e13fc47b80bb129d093e01b803900ee01e43fc807d05d900060008851143620a2000c0bf0bca000412785b50ba2173c22284dd1855093e197857f049e1b9c57a8bb6865f20ac4238c2f100100062f28001049f26a44158aa30fe900062da898d1976173c222852d000200240088bd483030024197406d936e18f443686550cc22b9a02ac055049e15d416180a11485015602a87a3049e15d416180a10b3a0d4405e80c50f0e210c0c087fd0b5e097c26987431066081c19f87130e221c3c43b869d0d8a1b2c17b854f02aa052c1bb8479067a13ec1d7884b0d0629fc0e8806c88f31d0c408882707720ce41f28a6109961274534435180aa1e8c12785750586028412f859d0fa60d4427d8b1f10950d4602a87d3049e028441387a30aea0b0c12f859d09a6141456a87fd06a2210c23c86770f7511e62da85351692264c22084510a8220d41e4c215094214521a8c3390f462b5448e87fc80ab093c2ba82c30142166c2f18055018a093c2ba82c30142015405e8af104f2060406d85af06a213ec22f89850e261c4443b86af0792055c17b88d904be1e821e4cc1f0f090d4612780550302036c05e85af08be2614388869d0d5e0d440ab88d908f60ea441243518f0a30645684243975e2b8a0c0c2790aea2dfc2da800f15c606041e4420d87862f1a02ac24f0a06224c2f1824f0a062bdc3c8871d0f2e15d416188f509a60a6c09384fb0f4a126402a80db0b5e09b455b87130e161c3c32c893f0c121b1416a8a85078229fc11d817b03b2189c31b85eb041a067c5944055849e15d416188f50142049c27d87a50932117c26985b5017e309c3b9865d0d521ad43678157150a1e3c4c9824305d60bdc02a84790a9212b41d1835088f3145c2a28479064d2cee0cc8ad296170bd432e865f11aa218c6234af797de26e2559c9a90f01140e050824f0a060b0c2ba8a428d17003c3454503849e0284281857505861e842ce8127077213ec3d2849918d209a414080db0b5e2cea281c0a1049e15d4161859d16be0a045598af705022c2c3c285030e2626e2585c45f0aea0ee458589a709f6307e634878896bf2b5406d4ab38aea0b0c2ce828115662bde3e889db18d213ec3ea4ab38aea0b0c140859d017602bc4be841511521ee463484fb0f79105614085b503b632145aa43c982fe15cc17284150791272657b82f4885b21dc45a842c9307249c14a49518de615f248ccab70f89140e45a8877105e1cfc406842c849f03c4127883310221d0c3d1884d12a21ff448c85030fa52546127884d0f4613944a887d3017a03143c38843124610642198bf7109d25463a18811106627043798877116a10b43c38aaf14ea076c3dd491993821b9c379865510ee22d42168ae68d8f168c2fac57d0bcf2aac373442d94f62542200c271051d093e127840113061e9a200c24f080202fc2fa8ab51565093e20080c5017e030c05986c7107620643a587a70fae1e2c37081570bce21542168c1f186e1c1432f88b505f6093c5f689188d8f100405f8b5f0802031405f84e50b061bcc43b88dd0d8e1dda4cec8f30f1510062008bc5108e200422f8ab70e261c4445a86af11b21e2c05e889f0fad10065e2884708be0ee420080bd16161e2a200c45f0f4e1f5c4ce84010f15246614a828f04ba24622f3c7d712f21efc10882810b6a29c417282eb13910df61be85e6988f26ac1464b5f98421dca363c9c10de622d437388d5165e0a3a350c87711b9182e14e8784880302ec05786e103b606964be87be820726743c5410188ba2d7a077c88d11aa1a82073c1a503f2098c1328080814303bc15f84010aea04046238955181603bc15f84010aea0404623895507f2210c1dc83ff104e0ce44088833053603c40818a750bee137c60089451096039c05080d481cf312c01380290392080c26284d10496145c35f40a181420a1415a81c909a21b0436386c3185a21d434e870d08ca2d4452c85d901ce16ac30545f7877213f461f884b0d820c542fb4c4787fe209c19c83f91086035c52c869b117a1b1438684df0d4130fe27e8a2110950406200857501de0afc080895507f20ffc0b78c31817602bc5ea416f934e309209ec13d02de0bb2617cab706721c4434e8ad097ab26a433d440197aa09e420080ef057e02c4609cc0d05312bbe3738aef0ff930360d381b70029302e05880c100292f562008b278fa62be64268aed8afe1b9c46a8bc310c929d605d8a7495630afc4c08745009e014c00a808105d62522531c8d514c529d6057801493d3) (ReplayFast.packedGroup 6 0x17720c9c19308f91b7e11c846f984e0a1631e887884730154000885d0472015400087e70dbe1eb4142825b08e21de423787df0fd511be16584fd061203fc02c896100e3059c0578070837706ec23746df80021f9c36f84710ef11b7e000805504720b2c14282590fd61f9c2de80af01761b7c0c180db0b5e09b450583b91491096636c84fd0a6a06d464e423980021f9c02a885d00021fb42de8b9f04b215fc3bc87ad014a1f6c041823890bb21743e1485f8b5e32c242ec2c5127a030405886de907b069c0db86de84b31fb43f187dd0e5209642bf446f83521b7a12cc6f310ee2fb437388d505e60bd412682590c8e10942378bf50bb5208e29389d683cf168c0f3405580aa1e8c00087f394321fa23f2c419124511d622f84748d6b21e43c8412b8cbe2254095405f80be13261e280c906150156264805508be02fc3b98671961e2372264c67109911a0e20c88ca8ce3117c42f466985be19a4172462b95762b6c3de46098a620dba264c0550002117c5888157017e1de2207c4fb1331053e1c2874080ab01540a7845f13221e820a7c45f029d099e5fa85d8829f01543b9814f017a1e420ebc4eb081e18ac470414f80aa1e84000879304d61c743cb879d0bba1c4c385871110ee194c34e86af0e66075c17a814f02be0ee45688b5309922fd4304405584ce0152334c1410231189e49a85d880ab117c02a41e783ce17de38985d880ab217c02a45eb872e2304568459b8512044464f8010833716d45a4844508ae01940e089df0011015602a80010ef2117c000819b017a1f0a0cdc8a703361eb406d845b83b608e605d80af0dbd066e2d7805d80ba176a02ac00100aa055c0cd87970e3a1e4c3d087a7085215fc37386f30de2221c46a88770d5e0be446c845b08fa11840c982391955145629a851501620304358419b80aa055c0cd8bcd108d14560d5897683871a1417a419b956a015602a8bc50f15015605e80548143066c0504137835e070c370405580aa07d45e288470fae12ec4e98427100204dc42a44bb8fae1efc1358ab883eb00040fa4479888220f2215c7e914321e8a20fc195115910760aa82f887d722741c14351805e00c4152431d83921c4c3298732855b00bc1c289d48527109c3f7428587fe03fa09bc5b5131a04dc43441f5978a1fb20efc90305e505be25d85ce820714d458940ff93521f82050c31d0961015622f8b0d0f4d013e0e181af0d6100a650c87ec8003028402a82bf000209e406280290aea291436c8af10f6625940278843104e1eec61f85230d8224fc3f2404f8aea309413c8c68805300040628055009e0004058805901fe00a44268ab115de246a027c001018a028402a82bf000202c402780c1020624f400a41038612030408184d3183a117c423813d817a26443c5410381620d5449c82bf121e23dc1948039060d013e02a82bf000202c413c8c13005326a441584dd08be20ac412857b0dce1bc435788d9017a0a4a000c0a100aa000401482bf0aea1b64425804f11ea31444138c3f11ae1b0c38682070ffa1ce406180b30029013e15f85751086013c61d8826809f0afc2ba85f70b3900a60148055057e00042ba80a11876276a014c055057e00042ba8029009e016408188f503ea03fc4aa81df0569040e02a802900b2040a014c055057e00042ba824f01421b640148c510f6604f406b80e901d6030c4d4885d11ae19ec0e480e6827b0afc4aa80b301862f52014c055057e00042ba80a10db20c240818501147200a449c410382de0154081805300b202fc02a82bf000215d4127828501ae03ac09e8080850b15d415f89551861077e1428bd4820702fc0508055057e00042ba8c3b0142015400082bf0aea093c08180eb01ae1b6422f82bf186204240ee80e70d3e22f445488b50e1a1ecc0ce8c46827b077c06d845f156e1c4434e810882070afc05783090aea255405d8307147230c2028c5e70afd00065938001178a21542d1845f133a215421380bf108d000602a82bf014200040288351178a1d343eb845f020626a44158059027a03a407582ad01861b8407383c0827b016415f80b3018604143708949027a0f3639c83c1870e1efa1a8c051061201540508bc510a2117c08189a910560bb602c82ab864a13fc1aa42939832298a11bc1a903f1085e610878480a3000402a80a1017e08dc10b8bc50fae211c24c83b906a21d3402c85610ace0afc02882ab0bca17442e7852910d1085e10b882b108e117c19c83150772298c3448a0f079908de1848055057e028411b8059015e2f143a6885109fe0d5447b841c846f02fc5138001042f15fc37388d50d2a015410b8237156e1fec55f87f4846f014c01a85610ace0afc4cd80811302035c22f8108842f15fc37386950ac2015415f80a108be042406b898f020904264d883eb06722092028c5610ace266c0828bbf128100060008051042e1f5a028c0a100aa0afc000805100b20bb423c824f042e1e2c28a80d701d203ac08442098f7e2c4c29888228213055c22f84990e96206441d859b021616bc1368ab7153a1c4c38587110856107c43b88b50cb2182435782f705ae26b41e0847b021208dc04788ff0526181c104819f0bd5166e0ef808110ba309c0e486b511f62a143df4515857e2554281c0b301861b8210bc217124111e622f810308be15fc37386951842))))) (q (q (q (ReplayFast.packedGroup 6 0x1da40ae882f101a16f45bd845f0479053e070814e847b1994357865d11aa0d9c11e84768127227c436866110ad005e00080930ed60fe421c801716621ff221ccac502e20bd200bc11d0b6a04bc3dd86a50872197c32586c10c1e1c2c00b4439823a1d0c40885bd10c621d44ee828f052a1574137827103160f445a88547003a101c2f786a3087111a632f88630135005e3c385b50d4a1d1423487e904d61d0406c80dd0c0a05240ac8017088a044c23d849b0ba5005e2da81db0e8a204441988350b3611b41b587a3002e0732302c26b0b6a1d0c408883318360be4481826108da11140898c2904ce2d245a88bd312d21a4c45a895288db16d40ed8745106a166c2a381b306d511a63c385b50d4a1d142de82810dee018c236814908f620d42a385090316177423486450bfa2d8c2aa85d88a8f16d40ed8745106a166c4ef806506d508be2988215045d131e280835c89370194113872288f7111465c446d8aea0be407b824b1206035c16082b5039229fc42581b519310ef627584ed1155024e049835982ba0bd44e5865d0aae2a7a181c425074e11f20cdc19b04cd080e60b819b8bba094c23684c68327306c60b40938002024c4e9875c812700040498753031f23740b8c65d0cbe2354094c86302472f0c1474093800205c41fc85b5043a066c352876d031e0c0c2e883270c8e145c29881490252048c4b382f50cbe218c0498294831f1d54536868082e300043ab812f90ae197c431825b013727441474093880e05240cf818f03161d5c38a875f0eca064c21283bd04960984129822d040a1ab4385871110ea24fc357849b025e11840b8827708f6024c04d87630a8e14043478203061e164c1ac449b97ea23fc24d86048d5b094c13087150ebe1d9460b43bd82920be432e865f0cc6235443a86cb18520f44255854a83271c1c60d82f904c2064c385871110ea1abc1de88d910fd064e2038c29079e1a3435681928e0f197432f88d510ea30a41e746a588ae19c629c85d28c8f16d42de80830ba614e42988967022604b403282270e361b8a0cdc5b50b7a020c5a4819b08ae11142cd86e2832723640c943f980020fe43b4884308ba211a1fcc3f90002191c57e884c8c8f17ac45885f188ba21522f5c76f14aa1dc21fcc3f900021dbc426815d142620042da85eb083226322f5c00107f21dbc426884713ba197c5bd43f987f2210c2bf86f3116a227c3fe83330c8d11d656282f488df17741ffc5550b562d8a1fcc3f907fe11762bf86f3087721dc5bd43ff8afe000405283330eb90fe6000857f0de621dc5238b7b0ed108f611e843b0d4a0cdc2f8433388322fda181c5bd010616d422b84450b36259c3718531042a297a11ec5ad08ba176a039c30305fe0f4440640718186245202ac54313290006038807300aa2bf442680010665001e003823c855b29e44d6400180e200043f480731212213a12cc24b18b107d6555828480e701c403987d3018a0ab2039c2ad00e200043a18811106601540fa83f905960c24039882709be0ce4077863d0cba215c3dd825910960e0405f878687030bcc17a8947011a052c0bc41f580e207d442642ad80e201541568333000201c43f4826b07021ff41038713116a0a3a1c0c07100021fa4135884300aa0ab43a1881110660e043c381c3051e05540a5863d0c8a21b446a85fd0cc217644a383b58aaa0ea65a88bf4870316f40c18a7486671f4c11f8c0a8623096c486423d89fa0b2c11e42b189422102156c07100aa213415887d3058a0ab2158c07103e90ab649e8c0a83eb000410087e880d314c410a89df045e0994034407180e2015400081f5055a0c2403980c513b50ab647d81f511c10a4e1588ab683eb01c402a800103ea0c2403980ff017e0a4c559407385960fe402c850114720d5c190807283eb07d4038820108be19c444b420184d621920bcc5f302bf239c14a407182be015446b815f00021f9c038884910fa059e0bc871282bf0154038815f0402059a149c15703850806038846f040108e604189ce840300041494167884e1f6411f80c101621b920afc0710e5d04f63c580bd0fad01c6038809d8e0e2372038c07100aa04f41658239013a23043e887850612053c4d480d7104a01642808a3902be0d5a04ec3ff184901ce1da8073013a3184100415f87020ed40b3810480e304f402a8071047e02c406080bd08e21b52038c4710472015409e82cb02be01c43bb830913b6117c4dc80590a0228e438883570d3a0e041da89b102ce2caa038c055027a08e4156807106210ab618482cb029e269c06b80590a0228e4082835701360e041da407180aa04f4165830900020ab402c850114720d5c1c0807107690ab615682cb066616f44548083015e0ea405d867a8753309c34480bb14021b32199c259055a22a20afc3ff13b6057c188c9d301b5057e1ff82ad02be269a156cc2703af197442b415f829e039422f85eb077209ac15683ff0b7a22a404180af184e1aa419980bb05fa19ec36683a9062211d413b841b02be075a199c4fd0a6a06d40cd83330989243e250852d097d23ee02a82c5178a22b2470cbc50fad23662308a728dbf057c17c808f08f904f602a86df027a235e3e888c1858a24f445ec0b101821bd2456c93d14b904f636f8bc50fae117c09e456d858a15b2453c5bd113b020c48547df8732) (q (ReplayFast.packedGroup 6 0x56c0ae8841103220ec3d3878b158605cc49e82b90fda2dec32e866115422354308841b084a03dc07e80d9003217bc19b867c8327057437988770dce23541108425032508863748875145e179a0adc0dd02b6088421dc65d0cc22354466857f04ff081c400415b805e037421385f1066621a206ec0010b3600be13f843b057a0b1c0178a030f25011e0238aab0d51011e0ae84931542306c4ff830303261c4c2ff804701f900be21d802f0c62036a017c5eb0876056c06e802f16f5037621d827f02b617ac2da815d057a0b1c39584910cc22a84308842918e227d407e877901ba164c2c887e1007a02d406381db129d124624888b88bd710ec13f82bd084e1c8a21dc00104fe0af4215c75b058e28643aa42f18f1a02d449e843a84ff0bc42158471007e062c14c827f14062ea221dc6490f190bc617880db007e062c000829904fa2d84351442b807e062c57142f1807e062c5ed418f8f7e10ac3c5403f8796063c39783cb038e063c01f87a9002e17ac65484710f1900fe1e581c7002e17ac0c7803f08e21e3421d87c105e20eb221dcaaf0cba235455343ad853202d42fd42f1816a09f4324403f8796071c1d680170bd6063c000877102ba20fc40e827b087610a43c682f1016a0a6401386e502b6020c3e082551172279401f80d70fde15d403e443b8796071c0c780010ee210ec1e581c7031e000438d877085e309ec58b8298831f0f2c178818e90d32a8411047fd97ba24f45d5472f875a005c0e385eb057a063c391ca030fdd181645f89aa807f197433086050c2200fa302c8d5110e21a20c7c1c70002063a2f5c0010fb2168c44c87588857076c56143ad8002071c2f585f105e3168c44c41c78002181439781c7075a1c8c21588a904b6054417887e9058e054417a865f0c7622c451987fc916316d413d8299181a06e4054884b05ca148c102821e91531eec5f3813f0ff90bc61d387bb04b60bc432f893f15c606e463d8523109505fe13c85b518e605fc16f442b8856047415e82790aea2b8c01380d1001e029c57d88ce8e470eb40e3872f0f0e1c8c43fc23f17311c8e0e3872f075a0004391842a8a3f115c28f486997860732391c7870aea09e415e8ae3016a2e6c0be88fc875b071c42686050afe1bcc43b88ed075911be5f4884c88731bcc43b88ec875b071c426857f0dd221d437388d50b7a0e4e23785d885fb2d3c51742038fd2080c55687fc84071e1c0f4c1db1735071e1c986050e5e071c0f4417f815205fa0e3c47102ba10e4501821d02ba096c17c86610cca184435780fd01ba03ce22f80f281bb0574330861101ee1994357830316b6197446a87df0b6a2a8420c85d30a2e037411f82fd040503762da84190ba6145c06b87df02ba21fc13d85b50aea0af457182b5049e009c0be81c716aa14b42998005002100be0ae86610c2203dc06e86650d5e0c0c32e88d50fbe197c43a802f0b6a2a8420c85d30a2e2d340cd425d82ba0be432e88d5110e2cbc4ab417f8aea0af4571824f004e05fc5aa41e98c0a0eb40f4415b82ba056c12e89e2875b057413083ad181d07a6302872f07261c8c5a081e885fb1df405a80c705f907a620c80db0b6a174c28b842902ba07a443482f90cba198446a861116b603dc2128a030fbe057443fc7dd01be066a434c0db04f610a412f887d047e0b1c5f38869053121f63b9878f03b602d420ac0c70d6107a613d8575057a2b8c43e8027175e105412f82f90cc2184431780f701ae0ad40e4817d03d213b463a44158ee61e3c05a8414892709841d6849290fb08fc57183a710d3009c5d546df88c2236454e86ab054721d4517402f805e00b401882a28923097c3c9448b8fbe099a13ac27503990f562e885b5179d0e9e13c82b912c90e4e1c983a70f1610a4302883b02ba122c389870b0e2221dc2ff88750d5e0be460d80fd07aa236436f89ff04be1242245c3a707261e2c21486050916197c43a8868891723b43c543a7872618140ae857f10821b9c37988d510ee0e9c3ef8429084a1df40c943a782ba15fc37886af0dce23543ef86e910ea1bcc43b8b6f08fa0e9c0c943938c0a179422e848b0f7e096c0ae82f90cba2354550841907261742434ca2f0bb1122e554848b10d121960dc885090831d2c5ad89e70afd20d632e88d512311d1627e853514cd1cbe00b860506ca1f4a19dc1b506751c8e38d843b88761aca38dc15d11951a3e0ae87d70afe1bc435786f310ee1b9c46a87cd0f8e1c94181819385f209840c942cd82ba0b32346c93d16c1192e0d381b70dc51816000876b002e1d64302868d08521d4c35687550002005c3ac876b0c0a1a34214875316c2192c3b6868f09da097c00081ab0eae1c1e29182308c97192c49d46ad847e2d82346c0010ed60ee4633868d079d1a8e4d087528d1f2b8c323464b857a191e50c875a8c0b00043b5859b978a1dba2a3cc5b05e5147e29985d2867713f429a833a88db176402585ab0bd21802219c4fd121d0d662da85d0866b147c19a401786b2005c0008769108621241fcc5a311be2dea1f5c787158a10cc1f5403f807e03f21b3c863186e0a3c2108b7886b3005c1fc800106ce0d642f1884f0b4614743d1846d03ea1fa224dcaab0c7911b62d18a35167e212a1b3c76b031f109c3b84017802e0d9c421818f0f0910e64e480da86cf047400b88430002) (ReplayFast.packedGroup 6 0x5345c241cd84be0bcc330862f09da2e0433a865d110e012418a834d075627440e64415980e0eb6308862f16050e9663b84c087270bfc18284ac845304d4572411785fe205427681168107020c11487a914321fbc15e824d0fb10d9e43a8932849b097c23482f28453020c2d1851d0e3a1e5c3ce82290f22093418bc5d90e261c2c43b88b5112a30dc17982f5113e082e5cb842104a605344ac82610c0e18dc12d8bd90cda1be4382849d0a1a22d4105826f051d09f600e87c8849b1d54161824392121e4a114c79d0f2e1c742d182c90eaa17640d5c7130e1621dc44a81018b462e5c179894705ea170c6298261029a250a041c0830202069e3d4819394321fba080c0830b4614743c985d90e261c2c45a8895190622bc3b986b5016a037414c827d082902ee13d8ade810700bc2ba80830e3a1e5c3ce87a90b4604043c8815b01d21e6c114867f085e2f5c18b80ba821b05640228a3e8203168c2138c40817722546298366810702ec2ba802f08d6097c48680db0a3a04343ec810101d220b40248193023a25f43e08083142e035c07c860d0c1e235443a8392832718543c6410d907e1d3c27080f10aea0f2c086820310a62ed44168049160e0e92086c2810aea1f041d68ae3004e06ac06880a7142d03a61fd84fb0b39037e12187890f7a076c64440bb8aea00bc06f810d0eaa1e443d483fd0b3a134c309878f1662036c320877303b6285c07480bb0d61043608680df0aea00bc28e877107fa097c2ce890d09f6036c41687d90326273c0ed897d0f81064e3ec883f103a1d3c1e5878d085a1a7c0c9868b142d064e06b8a06821b04340adc7a90257168c3bf8c40821b037c28e87d90203289442940df84f200bc08680df176a20b43cd825f09c21c0456f85270f69037e231866b03aa1474429825f01be04043e0410d805e0cf4126846304f204ac2738193021a097c0d3815a8327097c0c944638eaa1ea405e877308c3168c63e412b8ee2097c270812b0e0109362ba824d07fa1d540eac77103aa1db2229cbdb01b510a66258c8e884f09e43bf85271669109605880dc8837140402c830919450fae1fe86d90ace15b2110c3fd01820f2c18482210a0232921dec95d0a560cd637f86b914510c0e16e852308ce1b42151c553111d028e2ec87130e221c3c32c869d0d8a296426584d101ae156c4a681c9014601f42294251911a12645118a2b0db902be0578b68849b14142ce42418aea0ff436c404f97b602c40274221816224f433d420389b6037a0f4c53f14b9077e05e8780838f02f43c4415b8bba1c4434e815a834f154c0178459067203bc602865d0d120e8c17b814904821064517410d8aea00bc1fe8177107e20743a785d90e221c3c34e86c50d96097c19c815b08ca2984086419b86020c1426541938b46176438786cb005e0ff457884d30a9e0e8c388869d0e16225438988770b4600bc2e182f708320524120845902b70ee4231410195c602c42fd40f3805e177c2ba817707f61d8c19c83b90c3a134c3aa82790eca1d7c38a825f01de141436780f3056a186406b8465020229640e8869b0d8a0432079c1c901e6035c467824712760782095cadf0a4e1d5a086c33909be30042a7854b09960ddc1d5849d11fd040626f80f3867229645fe84d081bf0654383404f8372013a06ec0dd0362069c0db86a681bb1e3c0de81ab0d6100be00c80010ed603741e580170fa6037c42781c7031600bc3d180f3109a15fc379887708ea047437488750dce23541c940f3858e2f6c18880da81bf037400c802f0f460f2c00b87d300021dac408874310660fac43f884d0afe295c37986e9085e108443b889505e60bd4126814d0669037600c802f0f460f2c00b87d300021dac3dd80dd109a15fc3738887074e11bc10140dd8796005c00c87d3005e1e8c000876b047e22a45cd404782b2181a017c019005e2db4426402f803200bc1e580170fa6062c57187f2807f1b2c592402f879600640e3884f0b4600fc00c83cb038e213c000876b07d6047400b87d3173600643dd83cb038e213c01780db00021dac1f5811d0b46005c3e98811106606ac57187e904e610d41c185c1085e1084023865d110e1954086896a808f07940ef402f80320f2c0e3884f0b4600bc01fc12b155d00be1e5801700321f4c000876b038e213c1f5811d03d21eea00cc3cb002e000401787590d1e00041e58017005e1d640ae87cd0f8e1c9421387d9007e062c06e8791008e2dec32e86610cca235430886af02020c0c465841901be03f400c80f30bb2066c2d584610bd209dc300804a81bf145c29185d30faa15a446d4047805e0f2c00b8001084e1f643ac80dd0f2200fc3e687c70e4a1eac0ad80db0b5e011c20c841b084a0cec3ea88350b5e05743e687c70e4a0be460d82610bb21c4c38785ff0d9603dc07e801901be23fc45583bd0a320942023c15d0dbe011a0adc02f0796005c3d5803f00021d6421387d901ba1e440ad877702ba1f343e385b50d4a064c20c841b084a0c9c19d85170a621f54563811316f6197432f86610cc6235443a86110d9630a407e83d100320c5425589b508d9064e5508b7a82b705743e687c70e4a10a454b86df0d560a8c02340dd805e0f2c00b8001059a1d62017c02f01ba0574420815b0afe1b9c37488d510ea1f7c5a6819282b711c401f802f01ba))) (q (q (ReplayFast.packedGroup 6 0x882178c5df0a0225d448f8251858e1d62110c7630f960b2c1104239968a1f82105c26d182a227a0ecc3b914021a2419c8695149e0942084c5a3062d0186030810901b6076459887d483b3034459887d88213018416981d910a61d1c40a88370faa04242d185d90e261c2c43b8895186e0bcc10582f48213168c41b8747009e00bc23583cb0bb21c4c385871110ee194c44a869d05e60bd4457826104a6188409a81330e821fac0ef810883b3076406887d9009e00bc11c8b450fdd08e60ef89451059077e1fd84c6808f053402341d981a21d3c40e883f0ee21f641c387c104721e340e3c1ab0d261c4c2ec85570aaa16ac2d6828f10da198417982f504c2094c0a588ff063610c41e941ab90ee22d41c040d18a42310a035c62903b10186030804f005e01ac06d80d110a620dc40a87470356081a068c04f01b616bc16382070e261c2c43b889511da185c178406b97ce01ac42987bd18da208a035cbe709aa0344035850107f62bc40e387c10f1a1fbc12d8a88838f13542d1861318fa1dd2068c2c7023a32a430980c70ff90186027802f00c2036c2d7804f005e0f2c103870b112a071c0ef80d107f6106a0e3c8530eda256c0e341df840e1c2c44a85af01a20934416895b03bd09362d7830081a3185c3b8406187962f9c06883fb08360182068cbe700c202f4035c06b105a20a462287b480d701ac3c68789077a1dd2035c4df00d6214c041c6130f7901ae03587c10b4622bc290833480d7137c18140618ee21db46228756809f034403580830b7a00bc1e5804f0f220934078839901b6284c0a4815100c10e6603583cb005e020c068804f0f2209342ef846d02061dcc3c7815104b6189417d855b073215d44fc8ba10f3509361e5804f0f22177c3aa842f0f262cc406d81030f1e04863428856809f177c0278755049a036c0908bb511a61e4a1a4c65312ad04862ef8121049b16d45c985cf197610fc2968b32809f177c1648a31009e048606d890d04b604843c740d180d600bc04180d1049a1e441a4886d0cc203c42ef85bd07960edc06d8a1311da0524030c773089e01821dbc46d044a1dcc3c7873d04b632f21a4c5df113e0a5406d82250e79093601780830bbe01ac12680db01a20f2c1a481cd0f2609cc54680f10b7a1dcc59b844f10350d262ef824d01b616bc3d283fb0f360c062ec88d1144109362da846d044a173c2e88cbb087e0d22068c06b005e020c3aa87a501a2036c035802f0106177c217879304e616bc1dc8b3c81a3177c217879301a21e44135828f10da19845c582258b6a2c4c18085310ba210fc59940d18bbe11b42da82c917b602c42e885cf1976037421f821d069101ae01780830bbe01ac06889f913f615d42ef85d10b9e32ec21f852d14322bfa068c24d010600bc11280f1079603445af41cd8aea0af40bb40d18bbe16d423685d10b9e32ec21f81cd07aa0d24298801100120342112c083005e177c035822513f228c42ba864705920edc2314225810600bc5af85df044a0f3c1c6c38d16250f3e2ef876d085e0de650c87ea844b177c2da846d0ba2173c65d843f039a0f5413d83490a62259c00882c90cd208945ed43498a76143c0b741cd8a2e087412a853b0a1e05bc3ea819509da08c20b7c27b05ca02a4334406b849a01aa045c0db08da1e02035c08b005e020c03580850f960adc2ef890d0c2a11bc06d40858bbe021450c825f121a1f8406d861d057a16d40b741818a662aea042c5df010a2d7a090c535037e0c044948703098616c42d98180810b16d423685cf0ba232ec296843f0c2a2222035c06b0f96097c4148cc1011600bc04185df039a1f84179865d0cbe198433188870c3e18bc3658b810692097c39a8805104211ac2da846d0ba2173c3c084190a2e05442a88121010a0de413a84f0839b00bc04185df0a0a1872035ccc10116020c017806b0106073412f802f0bbe185417987890cba113c1ac888706932ab406d4301889a14e42ea422b93c223b20e6c3150092097c1798b590cc219d41a48301039901ae0248cc100d61f543f58575057a08aa035ccc100d60f3c12f804901e2177c2de83cb0c2a1de4227835906c201842ea85b10b66052457f8a0d0a7206543d6406b8bbe0adc02480f10b7a0f2c30a8777089e0d640308149141a065403587aa879f330415e8575009208ae12f841481e710fc4b3408b805e020c2ef80f3011608ac21783b7943200bc2ef8b3101b6040c4be87ac845700bc32385750bbe2cc406d8281045614cc2968967087e0d62115c5b50eca1d7c38a87030cb617342b9875308320edc2168693079d022e2ef841f085e08ac20f8cc10bbe10bc12f808b0d0a0bca045c7eb03320c545b98ad30d7a022c06d441f9982177c38a875f0eca1d8c3b68a6d15a6036c20f86bd085a119e2368752883f0c54045c08b0a2e2c4a079c02f010603cc20f864714320ff42ef87c315aa0b244f880db0b3e15840b7c16f17b5107e079802f0106119c20f43d58f560b4c2da8b1307aa32ec298846888df1ddc236c44f06b111a621f8ac688cf14144b182c908c728643e1441f805e1d8c3b68ad90bbe16d42e785d1197610fc4b3841f0a621d5a079c02f0106177c2178759057a03ca1cccb450f250e5e1dc839707322b5a217c57513e5109e461896a875b0eb433043a58cbe062c43a83a4869b) (ReplayFast.packedGroup 6 0x72e0a880f683770bd40a883fe81ab021c06a87d9000e2bb442a4133826626c20b0c57d0dce1bcc46a88b5024504262ab828e81ab021c06a41018bba03bc2ab83e3054103563b8800710aa20fc40e874f077215fc37386f30dd2235443b887505e60bd41308253017a1e340a583a90bb1021e2d18051000e1d2c41d80d51032042400380d5010e24243f64087800e1dbc01087bf01aa021c21a810102b32cc440041018e72168c457890b0f15035657480d481b7056447840d581aa001c40c874b107616fc32e86f9020103562d1800708c2014409e876e810f021c06a40938b5616b404940d58f52001c5b6885480c301840b081cb0bde188a049c55505f9021e003851d0e3a1e5c3ce87a70df6168c4ca8383172e108446f82f305ea2f642a185e1071d01860168086809f2b54400402184b6208a003c021009e018427e802f000e177c51a807301aa2d14017804f00c213f400385df0416008451a807301aa1eb4049825b0376036c11c846d13f21de42b18151197a0e9417d420b8a6a1c0c4b641bb805e01840108007009e177c51a84fd00e60354049825b01b611b43bc81510c4a0bec2ad8ba081ab177c3ad8b3101b6040c090875680e70b2c4b1400780e6001c010804f005e03541fd84c7168a086206ac82d10421cd4402810880e70084027820b000e00bc027806100420a2c27e8309079601cc4848771105a2cc41fe897500b228e406d83570652122408280a70dca060c06a40559556197437c805505e501ce27e830900e61d6c3f087ef07fa25d402c85a306ae17642448713020a21dc05382f303760962039c1df04821d8a003c0070042013c03084fd0796137c1dc833901de183432e86890d9e2c6442b83d100e62d441878221107e1f040da84c51142145c265854b0d8630b413082530e1a119413342218b460e5c08442198fde1f8c39487dd0211001e010804f000e082e16582c10ee207c6484875a800f07c414d802f00c2013c27e833d00420f2c26f89090ee20ce41fe80ef0cba215c00387c083e30cf4027806109fa00bc1e584df03e2137c0178061009e09043b887150ebe1d942d183b90672300421a8ad701de2654232865d12b20bca0f8c7ef0eb6184c1fe87ad000f1b640da8007138500860278061005e00842ef8a3500fe02b43e180e1066a036c0ecc427040d02b62ef82c7062e241a03fc5df09fa0bc4483825112c61d62010c02f009e0184010807f09fa0c2405681d90fb21f0c3e585a307f6176438985ff01c207ec5a180f883b3013c03081b9058e13f401781d903e220b4074856309820c3c0fd85d90aae0eec49941fb86ce1c2a0f8c0e10772168c2ec87130e161c4443b8653112a1a7417a894706a22e5c1c18c5314fa0fa40ac8421173907663f781f10fc102b6184807f09fa09440ec81fb0fb21d643e585a307fa25d40748059147217644d1856506ae0c8c19487130e16120424284890ca622540828c8301ae02b405387ab12d60a9420b86d7036a036c0e48a09158d07ee27e81b907d61dc43b181f18b4603a42ec8c9d0e16145c61a41d984a21d6c1f587c280ff15d416081df048220b43e585a317be0ee463c8781016a2e9a010c02101e20cf4030804f00fe076406f81c9014507663ec87c30b46224454140df89fa0b1c0dc84288147137c19c8b211496168c3f7407f80420ce426f8c0100fd022e0dc8ae280ff03bc37c865d00c2013c17a82f302a20534125825b00fe1f1c39287cd0fb225644ca407f89fa12a40dc80df0432036c0e485af149500860278251067a018427e802f07960ce403f83fd07d61b643ec85630b46137c525861303921eac01081b5150d01fe3b887590b4606e426f8a4b01de072432e858903f5018603f802f00c2177c027808b0faa028c3f581d9105225d45a2876c83b3137c03f80a30fd6022c3ea833901de0a12051c02f00c201fc04587d5106e1d1c2ef804f0af215d416081df0b3220a42698c0107720ce4077863d0d120a3c14a89af16a2155c00e80a2811701fc01780610bbe013c163831710520ce426f808b0eda07641c587ea83b30b1c2ba861d074e07c4636890d01b5022e16383171052137c2ef833913e2159c07789650cba31b4179407f80c2088403f802f009e076404585df047214041fd85970ac2082c59880da841700bc5a283870f5a2c4c298853912e21742045c5df070225d44108735100a2cc40e3808a83b3126401785df009e077c1dc81d901b616bc10541d9900a1cd4410802f08da071c3c0407f805e0184110831507322f5c34b81d915060c545eb870b0c1e1b042ef820701b611b426c8779143e054407e8b130686145c03f41d989b2013c2ba82c1067228040ec82a30d110e6626c802f0bbe013c1c083fd059605dc1dc894a8703177c38a875f0eca2cc406d81c708cd0cd623683d50eee096c181c15113c907c613c8bdb03e22c02110c0610442013c0178303128a0ee424c85df066a1f0c26a83810aae16bc4ab80db110e075c1ea43818bbe17642af870f04e61b2c06d82dd07a90cd624c82c7062e1f8426a83810aae16bc4ab80db0c9e2f9c19a43818abe1764134870f12ca0cd636582dd0f690c5e280891e860700bc2ef804f0aea0b040ef859909a625143e583a70f6a096c2918231067e062c2d7845284a30b2c1284221805e013c03082f1128a)) (q (ReplayFast.packedGroup 6 0x235410385dd10020f8c5ed8a1f10c9023612f8b8f04be02344868800811b021c2da800709c220ec40c802f08d6097c046878b089e174c28b833f0a961b4443a8092811b00b4270825f02a20be44f28b110cba0f8c07740618012004c5aa402d814202bc016865f0cc2218c466857f000e1dbc3c580bd025e1f5a016c0af00c20284017846b000e023426e8061000e00bc23580a1015e00b4046857d034202bc0308007005e11ac050811b011a048405e809b8afa1b9c46a82f0805b001c017846b005a028403080af01e6023604d82f505e6251c04681228243001c3b784dd015e1d740038b890edd046e3c5857f02032e1c3bd40af800e00b40508061015e13740808007005a028403080af0afe01a43734101800e00b40508061015e1de43ad857f0de621dc42b845b0f5902be3f6876f0f16026c05781210f7d018612f839d009e097c050800700c20e743b7878b017a12ec057c1db1215018604385b5014200b4003802f0ef21fb4394875b0afe113c27b86e70de61ba446a8877116a18d449f80bd0f86215c030881e814302bc3338101015e0284179825b0262046c57687c482632e54057411b8eba1e543d782c512ca030458d410196da02ba079c57f170e1f6a057c0a11002046c079800705e60bd4057809a81e7013c050c0a10cc223342bf80a10cbe218c01680070fda21e4003802d0fda286404d40a181420bcc17a8aed015f052c1298261005a001c3f6874b103220ec43c863d0c8a23542fe83b50bb101a646a80ae8047277c0118068814300b400382f305ea092c130825304be096c0a5809b01422fc4080885d09ba03cc2be4109858a03045ee80b1127a1a9a080c08704b6097c12587930f221e3c28a87a5124213a4079c6e7015f221c08085d88143001c043809b0b6a00bc38a875f0eb21d543ab81b1045e03cc5a485d30eda145c49084e90dce1ba446a8875127e071c245409b8f4e1dbc12887d6805b028404d80af005a197c3308863119a0424466857f025f227c4004109800e15fc09e402d805a02bc04d802f08d6001c179826104a6048c26e8007005e11ac04d80af005a0bcc1308253024615f437386f30d2a235445a889f0fbe00bc23582f50e5a0422091c2f510021d2c41d8130805b02bc016809b014200bc2358007027a2fc4179825b04a61f7c15283a70f8a1c942d781ba815f028404d8087000e048c3338087013602bc00380a115da048a084c10902661882057c0a1013600b40f2885703d21eac3bb81db015d048e2de878b017a1f5c44e806d825e1efa016c06d0cce00b404d802f08d6048c09cc2f305ea23bc13082530f3a1c743ca81318c4204242d7826d0bb629e4098412381360284179825f056e02f43b9406d805a026c050802f08d6001c40087a70e96206441d878b0b5e02f43eb88ef00da09b432e865f031a065c32a88d510c60b5c2ed840102721032016c09b0142021c003802d09ba069204dc09b08760a4404d82f3054613742be86e70de6235445a81230afa1b9c46a825b054a0e9c178c2070f890a9610387ae8547026c179825b0522001c40087bf074e2cc43eb42918142026c1488b8f04be0a8c59687948547097c12d87950546227c15b42a3857609e421282988523001c3d3809b009d0286003876f014208a62bf8b870eb906ee2ed810985ea08a417940a1800e1dbc26e809b0ea600bc003876f08d606ec2be80a10dce1bcc3ac88d510ee22d4084414585020512147c1ad1771038e1a880e28127168c049427d850632ba118c4d5046101a61b18068828b32140a2426789c2298212cc2bb15c1094616288ac81cf00340734241858609020c2c4fb030908e6222898a8443128c4f540af817a02ba10cc44908f1080e19e858a82131d9438a82f305ea0984129862102120e3a050c2b90d1900b604d802d010d01860cc806105fe0c14258406184be0be43ef802f08d606641a58a4112fe0a442ab855b04e20e3c0508060805b00bc00381bb034a15f43798635005a1b9c46a87df10ee11ac09ac2f305ea09841298621026a17720d2c5bd0f4e1e2c05e87d7113a06920ddc0070ede2dac3aa409b8136021c003802f0406086426e81ba8433001c26e876e8407001c26e84e10f4d026e04382190136001c01781bb0afa1b9c37988d510ee22d417982f504b60984129814b024607940f487ab0afa1ba449f88750dce23543f285b516921f542e987250f8e1f7c28b8267038f10c418d850a83770afc2da88190e9620ec45687d7025e1efc4c98541038e21445a48535089a10fc1e48a9a8137021c2da80070406026c2be86e70de61ba446a8877116a18d443a87df05e60bd4016825f04a61e5c3c78b0903d20adc0d581bb051e1e942ae8b4908320f4a0f4c2bb084a2f6a04dc7a70f7e097c179865f10c607a404d87d683d30aec0f44203800e096c11082f30cc223342be82bb01622f6c3d3813704062142110c00704b60bcc33088cd0afa1e9c4be87d6843308843aa80070ede15f437988770eca1c5417982f504b60984129814b0eae17cc10c83a70eb108860038b6b0edd07b6315851f0f7900b601680310e3a097c27b81ec84331c543af857d0de61ba445a8875037624ca079c44d01e506ee14a827d051d035604985d8810f021c06a800710aa15fc37488750de621dc37388d5005e11ac02881bb0bb9) (ReplayFast.packedGroup 6 0xad461c82830dad01ae2d1888d0d861b3c386854b0a9e175c28d8525075629a2026c07300a2021c000804d00d6214c07187a505960392071c05100e601ac000804d10a6177c449837880d70134014805100e6038c000808700d60b2c072812f0fde02fc3a7881d107e1e340d586c90e26287c2ee83e3102503962ef8449062e03940bb412f80020b2c2ba81df03fe20b451083870d861f04386820710021ce4059812d81861b92090c857124e254a035c02900a201cc071804d00d60004235838702421e7438e87970f521e3c2ef82251002081c3898877035604e2090c19904be286456982310fde200428b85df162501ae00088930bbe28943d4404d8052014403980e3010e0484068804d12121faa026c001106e205416581e50b460a6c2ba81df06ba20a426983390c261ef42ec80ef14961c4c38786f90392196436289950706314c26585250ab6127c059804d10020b5c16a840b047601ac33e404d8e72051402686cc8243048428e87a4824300a402880730256018c071411b8ade15ac02f82e681c7021c3ea800101a21f642ef844901c60b2c18b8a1d01cb15942b0863e81c703443ec80010bbe224c069c4630f2101ce028808701a6000400380e30fce039408d8849023e13f4039411f94321e8208dc0070b46079c3d082cb09fa1b6401085d90f721c2c0da8895132e3272072c00701c61f9c406882f0e7e0004235884501a2212440787a105960c5c4128a210d921b0c43b81ab0e1a04d2071c007000215d416181ff1092168c07188450482125c3d040e3800e0b0c2ba800103fe034442440638332018a069c029017b00b43e8408787fa0002028c029010e1d54028811b0ee202f4069876b000e1da44d489b90ec61c4c19288770e8a151a069c4fd000e1da42ef84490b2e082c2b2875710b21d8c19c84df10ae03bc32e40bd80521d64043875500a2046c3b68771017a1d6c3b2875f01a61dac22f826b09aa26e438988b50ca61d040728a8117c6038a05ec575098e0b040bb80bd0ec5046e02880870eaa1d64068876d09fa0d740f840878eb2014428e8771000e1da4069876b0236097c0438451088211544b387530a5a12840ab82fb0cc61b2c20788e50ec5021e08d80d30ed6001c3b4825f09c2220451d80870a95046e0f28a6d01a61dac0038769023611543a9815704be244a08dc76d03ca29b412f8ad304621d74088c517064d034e00387690bbe112406940878ec6145c0c240638b4613b434885210ab61aec4ca4051800e1da41f880870ed500a602880630ede0aec0148910821f13b40ca852311362aba069c5d10baa15ac549838907c1018e15e82c90855014603180c500a101fe50c825f17821faa028c02d00c6014403f88c10f4101fe50c87e680c70144145802d0ed21dbc323875501a61dc435680630ea61d742d7807f13421daa03fc07f062e1db4180876281a7034c32385a30eaa03443b686d9037213f465084290ec603e60e4833909be292a069c6470eaa0fc41fa876b0ec6117c356875302ae018c149875c80c72f6c05c864a80a300b40318a5b00c600b4069802d00c6014406287a100020904079c0d11089018e028802d0ed21dbc3aa857518a21d8c031877100ca02f64d4876a80c715d43aa80630db203443b6406387e2018c3b54051805a02f452d802d00a202f4069c575000207fc0628848817b00b402887690ede02f43b840c1819a02e437140bd80ca1dac0438af1017a26a43b684fb0ec502f62ba827913721c3c3628a7f011b0724580408787ea26a43b1406587e20732031c45f0b4623cc031405180a200b4032857514b50196028802d0002168c06280c101621bd442383fd09c2097c5e0863315e221143dc84fb035e128c05d882504fa072419c8a4a80a300b43b4876f00a2018e065875280a315d42d185bd03aa138412f86130eae06fc05d875d019a02e410388b70dc61c4c385870f094609f432c88950d8a0724266855b023e170a019cc33028900c60198031099d00b6016805117d202f2028c05100c60562028c063011a1f142d78051011a03ca031c0f9017a03e40468087005a03c41e5802f000e1f5c3c5812100da113c3a685b503b6018c08886e100ca034c13282630102058c087812c82231d34144811117c20b94122821502c60bbc096814700ce0f1c54d40d38e9a06cc032822f045a08d4107853902c611ec54d4063889e1d342da86f7023605ac0318265025a044416c80d3004e28da090c007010e00bc07c878b089e16d404687d70f4e25f43df8b49134a1a0208dc2810c3616d45f0874d0dee076c53782650dc2219c2c340f9805a054451e808d01e605c4476802c81e7001c3eb40d58fae25ec3d3408d807a023405ec57f0dd221d45a6857f0dce23543ef86e910ea00bc23580870b7a0352057c513030e129a046c03d005a15fc3748875169a1bcc2ff815116b621dc60d86e711aa1f7c06d80510bba04ec1da403d811a001c3f6802d01c20c2401e809383b2200201ec087011a001c3f6802f005a0384050860d03961e2c22785b50ba6145c367868908d620ec40c818f012603e412d85d9067e00f42a681fb09a6137c1d1830f06a620aa050c88711aa2f0c4ab408d800e09e404687a7057202bc050878a815f02d44b740a1805a001c04687a7074e1efc12d82b902a20c0c17c865d111a)))) (q (q (ReplayFast.packedGroup 6 0x16bc3a7881d107e17643898877116a243406d8b4b080504a6046806b10a6021c09c819d0f8204a4014411b8ea205b408d878c82db05440e1412987e21d3c40e883f00be1e340a881ab05ea1c4c094865e827300a409c83f1070e1f0402f810d0f1905960e48a7e80bf1d4402f411b83b605141e280c90dc90236035808700521474068816b00521e940b282c10aea20a441b88150b4600a407883f106ba134c19c811b10020a040468a4a82d72ddc3f5414796ee1fa202fc05f028d058e05b80c9002904360a8898305e9020e19c8a1f06021b242ab834880d7020c3ec806b0f5220b442984eb0672287c44686c30d9e1c3416e82070f822f9c4004047809213cc4cf81cf05e63134086865d0cc2011c443862f170209d2035c0830fb2021c416816300520124035416381961e32041c0d10faa00a404381630f4a20a42d180f10672020c3f580e10bb21c4c38886530d3a059e5678956810720a426f87490aea09e45ef808317ce033405c85ba82c700a40b1816587f2212a0b1c829005201240b180cb0f11058e0a88163168e1faa0b1c3f10aea0af457884d304be0eb4464415983b61c9c1f8805f0289051e0ed8145889604ee1f08657016e0c1a091c3f90f4503ce070892a81d310241df83e4810f001c079884880e72ddc3f3407184a60d32035c02902a208ac07e405383b62e8a027c43d11f100a6014804d0fae1dbc035804f00e6014c00080c301661b8404387a70e9a062c0388851033a1efc074880108d620ec3a58819040e2434389826104a621dc0d5812281d300041f98449018602cc370883b0e96206445383270f16145c109849909aa06ac1e186bd1765021e3eb89a503220c9414787be80e7013c029818b009a1dbc035874d10aa01cc3d3808700e313fc03881fc80e7013c029818b009a1dbc01487d7000201ac1f9874d134a064419287bf0186245429b404f809a1dbc01487d700d603a406185030946013c3d38073100204ec3f68167040d01ce02680e90ede01ac0008073089204bc3df825b089216d441584df067203bc3678a64809f01343b7806b00521f5c00080e900e6112402981910f7e04bc0274073809a00a43eb885500e62004415883b103204f626f8339023504ee014804d0fae20041368053031620240ee8189040a04ea039c0e9009a21542d180290fae014c0c5876f00d6140c251828700e61fb401087bf0422062418e85d880e701343b7806b0a0601cc42a873900421efa074c053009a1dbc01487d7000201ac1f9883b0e962064428819d0f7e03a42248069017e1e2c193880103561c4c1034121860220aa034c5390a62083454d4053809a014c42884d500d1014e014804d0fae1dbc035800100a6112409087bf027204be2da8b488243013401487d7025e04843f64139900204c659689b680d300a402687d7025e1fb44a980690c7904be026876f00d602cc09782bf0262030c02c86e10272214427f88f6827301343b7805900d600a43eb800107e602cc06186e103ba0afc09c80e7078104e60b28bba826304bc026876f00d600a43eb80b30262030c40486e103ba06a42518189040a04e4400826d02770ab41034139809a04bc029876f000201ac22480b301861b84415833909be03bc36785b50e721efc12d8a6482630134428882b026204ce126880082630134428812f00521f5c3b7806b0166030c1e686e0825f013401487d70d021e9a082c6c91441014e02688550b4600a43eb812f00d603a4039804d10aa00a43eb876f016604c40298801136e16fc31e4053857e00041f9874d05d60ba40b6808100a6041415480c3163a1b841258236826302cc15f80c3163a1b8412581dd035214f44a4412f8fda126c4a940e9809a038e42a808783e6310a039c04d10aa00a43eb876f00d620ec3a588190f4e225c2d1842d0bed01ae0268051805a211a026c02900a2021c039804d00d60b2c27e83090002258c17680e309fa0d7407487ef105a137c19c80ef0cba215c17987c1049631240e48bcb0e6503a627e86d90ac60d742d181f509fa1f8426f83390c261eb40da84bf0a2e265438086f90496223461e8c4881c71f643e585a309be0ce40778a4b0cba0724179824b04b631243d5406b80520144039804d00d6000404380e30bbe224c09780e90f36137c19c80ef0cba0bd442b81490f1e14d443785b10b661e0a097c4490bbe27e42b28ac881d3097c50c84e115aa200408185b50d6e21bc28b854b17621b6a071c02900a201cc026806b010e03a43d481930ea200042ba82c311ea097c4868801050219dc3e080e3087a111c611812f16f903a6014805100e6013403580870a3a090c3cb879d0e3e00042ba82c301d223d43cd84d30c260ce43c7811b0f2a0a04071843d088e2ccc2db812f900e14bc1e28bf307ad046e30985a304da081c0778a4b0e261be432c899518a60e0c16b82d50a4a102c0bd823b06b5038e059828101c604c409783a10492144408d82b2826302cc14080e3025e15bc098852f162904c61e180c306160884009412f87c212d42b940e38ad616dc2dc80d786560f82035c0010f2201ac3ec85df1126118a035c7910b4600043e38725010e097c50c84e10f8615d416180e90f960ce4133806b09a2132c0e48559093a1c0429285d901de1c4432e86cf0d3a0bdc2a78149075629a405983ed01ae) (q (ReplayFast.packedGroup 6 0x1154092858f099204ea04ec0df013a209a06fc7b313521d0c4088833018e1f4a05ac281058215d43d980b5104e05744dc87130e1e03ec3628164816b15d407882c110e21ecc0d98743102220cc3e98a210d9206ac0b18786810b0174023803300520fc407282c1010a200422483f10b5e037c05a87e081bf177c55685af110e193432e870d0bb62f4417a40b586021faa056c033008e017405682c7005203c405a80df0372072401c8bdb0196200408280d30b0a221c32e88ed02e104162ba8bdf02cd02d6019804700ba02b401480b5100204144138ab702ba1c4c43b8129074e27f43da4129974a1f82082c0ad0b5e0c043d940b5815a0b1c11f8bdb017206dc60681b30cf502b616380ad07e2039202ec0b50272011c0198029000e01743e885df020a13f40c6820b04d6255c3dc888703ad049e0a88900820b001c02e87d10bbe2114082878508da04ca082c80d105e1cfc063c1ab020902d60238033058e031c05681b917b620040168843016a26843c240c7824e04a205ac0c7016a08fc37a4129827200f44d48842824f011c16380330bbe04e40038845026616d413d8bdb0ba232ec2e789e9087e02a400880ff8a1e0b92024c02d1049011e0198029008e01244008ad5000e1e8409385df07e2112406b886f121a14d45c640d78ad616c42d980d68093012409380070f4202162da8bf8809301240c4808501fe0b3441340ff810a0694502815d158a1154097897d0f75034e07f87e8810b16d42ef846d10de040c04287cb0f02061c3da40858a2e13e412f84b8809316d4078827b010a012409c882708be05fc12f84950fc1012604280f10326063a023c0330052034c400804700921e6c3e58b3b1051017600b87d08093011c02e81bb0092069412f88ef0cba198446a862f156e2904425405d808e001c2d785df02521e443d083f10892284c0a4848f08b20172094c0470092019422483f10bbe16bc12f81c30292123c22c8af280cb001c3e88b3b1089011e09480470f36097c0328add104d019603280cb0fc228cc3c04047808e0564023812901960124562825f0385011e09480cb00ca011c3b98a8f0f25011e0328cc10092097c5ac81c302a21e2438c877d0ef2038402341c385f22f943304129825204e20c8c0071085063e00381910f4104e60038824825316bc00383011089034e069818f02720f2c2de81290f361f2c41088051052209c12f819908be057445c8cbd047904a62da812903771e8c0d9c45f0353057456082768253080c12f8049025211542e98517034a06a40ae8861109506a6024825f141a0664582884a834b2bac3e9412984be2b1417c86650d5e04a40cbcc8b0fa504e62da85df07e204e42b285050b2d063e2da80d317f203c413d817f031e065c3cd882704be09720cbc5b501a62fe4078827b032705fc0c781930f46240c02480e1147e032c562419382ba038422f838507ce1a6413b418f8f261f8457587e882ff15d415e8ae3049e2c040be897281a705fc00387a10fa2209400b85df01a505fe078817f000e1e843f3882501c201240c7819195d6210a0c7c7a10b6a0d843c2815104be28fa0bfc27b0aea05fc15e8ae305d62c04076817d142d06363f380170bbe28d20c4c0070f421f4400b85df08da040c3c287b9030f05444bc417b84b6067465e417195661e1a094c20304be04a209cc5df0ecd04a60248ac505f6283433081990c222af442540d3908a06643d08017009211b4459878481470ce409c4033806620ac19c802910aa168c41d874b103219cc17a82f3029a17643858711112a1a744ca838306fe03a45ec402180422152049c1db10e501ce05c896e80d7218c53d403380661634019806b00e600b442483f109fa0d743f7802901c2024c016884907e213f41ae882d0fde0ce409c865d01e2028c0e480df0fb2215c08d87c080e700cc3d48033105a13e412f833901de231a019c06b005200cc069812902e2200403983f90fd209cc5bb89570fa6221c32e88ed01961e1a0b8c07307f21fa45bb87d303720b1c5ed416789fa0d740dc83dd019a02e418684c08253034c094802882b31e8c0ae845f052504f62dc832a8253147409140f9893a132a069c06b00660fc407c84fd06ba034c01485a30bb21c4c38588d510ee225414282f505e626543f087e30fba1ca40a68c0112b103e601485a3092e17643ce871d0f2e1e6c389870b10ee225460082f505e626540a6895881a700cc1f8806b0052034c27e835d01f2200409487c30b462a54556412987e206e416386d90ace0a6207cc0f9025104e607081388253168c2ec871310ee0bcc17a825b02a21eac0ac877681f313f40dc82c717fe145c62140d3806600a4069880101f2168c56a85d90e2621dc47680cb0ee503e656a879081a700a407c812901a504e6443869502cd04a62d1851d0bb21c4c43b82f305ea096c0a8887c81f300cc03580f90a3a1e4207cc3f1057a2bc405d84d30a3a184c3c740738bc628d2019c06b005200cc40080f9000e2094003880d105e04f2019c0f9000e2094094807309fa001c2d185750582137c19c802114961ee40e481b5006504a6003812881f303c409c85a3000e20943e880f901bd04e601681298a3a1e82046c02d0f41021e00387d080d702342c6808d00d6214c04380290272067c0948171100105de050865c82e3) (ReplayFast.packedGroup 6 0x860038855004221341fc80288043007c003801907de00cc192804f00421f5c02387bf037e14da023c00700421f5c00c801f006621541f7825b008e0bca010c019000e007c019804f064a0fbc3a6802900421efc29b81c1035a062c370810d078a05143c5404f87de15bc250804f10b1011e32f8663112a1b2c29385c5083221642b783c5026e23ac0fe4033800e038a010c0070041007e0038050802f0bd417980db029a094c0bc40078032007c280830900b60fd4023805f000e0c94155834f00ae0b8c63f8184800f001c02e80f30051001e02e801708be00a43f587dd0e521f8c03187c302ba011c2de8007006608f417a405d80c6006402d804700be005c01487e90fa603843a0864d0e1a006402f85bd003e00a402e82071002060c0b140638032016c023805f00c5011e02d80170052011c032806900ce0fe40a787d880d3213c0a387d280cf1fa41fc87ee80cb0064031c3f5002e00a400f82c7017229142b38299181a03cc41e40478032016c1fa8309003e1404023832505560d3c031856519422b240fb84850b3d018e19283f50a02165c2ce848503ee2494564404780b600a400b804700ce0194031406790a605ac3ea4065808e00641fa802901a21f640708741102e19343e0870d023609fa031c7ef01a21faa023c01907ea007c0f282c7047e02e40238a450ace0a640db80dd0d9a3114372405b802e001c01487e701c2016c031819108be0212031c017000e1f9c01480e10032007c18b82c7102602f202dc017000e1f9c014808300b603cc0c8405b802e001c3f3801f003200a41fd8b77010e0b1c5228567053203440dc8844802f006400f857505823144014800700b6020c18b8191002e0574571808b074e27a44228c6f014e126426a839480b7001c00c801f0aea0b04628802901e221c40ef8191015a005a019c1ab13961c4c4d5401f8066006400f806300520194078830900b6019c1b287a280cf019c166802880cf00a448187d310960b6c0cc851715a632f4400878708aa0c9a032c033005203c403d806501461e8a032c02901e201ec01987f302ba019202dc3f500b5019617a865d11aa26e40bb87e880c700a40198191059a0232019c01f003200cc02fc3fb08922fe42b585b10b6600f632b83e1064220c2019c01f00320fec2ef8007005203c40468a190fce00cc03d89f7017a0194422838d1001007e02f803d109e01fc3ec802901e2006400b801f10a61ea40cc802908be0574585403d805203c400c807f00be005c01e801f87ea007a01ec05f0052048c03f8007005219ac03385a3154a00f202fc0630f52006401480f100d601fc3ec83fb00be214c00fc4fb064a0c2400f405f84be00641fd802903322b4c65e88010f1a017c1c387c080c701ac00c83fb005203c4184806300b713ec192801f86aa0d3c04b801f00b5018e014846b00fe001c034866b02b600f62d1811700c600f412f874716e61c14389806d0e0101ae03f80bd0106001c014882f101a11ac39f87a116e61c14389899518a60e0c292806b086e1024528407f805203c400c807b016a0fd4184807f09f60c941aa834f012e033402d407f834e01fc09540b5816a001c08f87e6816b00a4078807b8aea2b8c15e8279160205f403d81e0815b2e8c529878480f70af42ba8279160201ec12380ed119d028e0798792802f005c043409d96822002041c007109100f62d18143106e00f4385406d8706314c292806b086e10242ed406b98a62324211865f00d619f2034c7d900cf03443ea4047948a06e4650403d912a185a019c575000e1f9a00cc047006600a4034801910022d04426802d007a211c09f87bf08921e2c29a84a504722b6c5a48a9b0656035c0338487072100f600c8311100100660238029006616f42da803d109a00640ae845f131a10641cd84770d421aca01ec047006601a401e802d108e1124097804700da1f5a01ec047006616d4034882b005200f44238449025e174c3df8c2b04b6001409b8bdb01961e2c0a882fb0146198460187a680d3011c034884d08be00a441581a9109901a6023885101061f5c014883b0e96206403488010b5e237c2d780db16960bcc1298131033e126c4744069808e20ac428803301061f5c01688470b6a11242e985d110761d2c40c83870f7e01a4298853908fe2a6c3768113018e1e2a042c38512ae18141f3408381060272039c279057201ca041c085008e2144415802904f600f442380730572020c3f640a3808e00a415c87ed10560be4051865c810b011c042884d08be00a402387a703a620aa042c085013b20042d7804702422142042c0330b6a011c042844910a220ac3d384f30ba6145c12f86bf14410216023805080bb1fa40b68786808f02b402e8047006600a4042809d01a6200406980df01ca02d40d9826d0dfa1fa2072c4fd06ba03ec45d874507b60cea069c0e51116034c07d814f01c21eec09381b5025e10cc14e40e589fa0d7407288bb01f7215c32e88d51372209c19c84df01dd03963a283db025d0276042805d00660fc422480d717f10216056805d008e00cc0148085013a20042d78b41104e0c0442540df8f961f4c0ae8919120a065a05ac0df0fc102763d9809d01a602d406fc7cb029e209a05ac0e1016a053c4ed40b58fa61d045e48a20813b03c42ba82c1049e21c405a809d02e2))) (q (q (ReplayFast.packedGroup 6 0x257a067c01917e21f7a063c0830ba100f6040803c80fb020403e40bd8886261a05ac0830f9d02b623584048003123400040ab887e0002054c43d0001029e22680008147113c000409d88fe000204cc3f30001020e224800081030fbc000407d8ad616c42d9803c80f711f423b808f159501e6435855713d901362bc804c80ef0854297823280df0dcc18f807b075d016e184809c8077128c01d40018032000402d87d3005a210c065876b158a28f201ec2190079016e0038af880af148c04140038006016a023c0030e1100ee001830c8073000c1b4403780060d7a00bc00301310056001800d0dc60d7c1b4836b00020054051400d803215fc00686e5002e1b5c3798877005a2e8c01d40178006168c37488950de622d41868307132a145c14a818b0986271c366401588d60fcc10c8080801b2fa400185bd005a1bd4185836b0daa0d0409d857f0dce117400a83ef0cf6002e19c84e301dd000e00c801700060804393400380de01e403b8037122e000c0628716800700dc2bf86f3000621dc006800b007200ee47686d4807300345d140378796029a01ac1a10af9005e00b802b972a006200bc72b00f201dc03789b3002e00340058003003200ac023803b005e1d44037807900ee00b448b8125003215e42bf86f310ee179401787510b6a01bc03c8077001a002c0018281005a245c22a85d3024a215c35380570786044c60482e50906089c23d402b806e00e4006800b0006006403e87310e7600ac5de80aa805f2ba400c40178e5601dc0378079136615d400b82a7005e1d345748750805f1d34006800b000615842b280350daa00bc053844f118a13742c186e70de6235443b85dd10ae11643538c090d4a1822017c07900ee01bc01781e3122d00d63a6800d006a000405440358e9a0034053803501532fa402340358e9a00d401b83f3065d005e395807700de01e44d980a90aea1d3405687f90ac20a0403c807700de00b448b801705721c7c06584e50b061bcc43b800d0006002c46486d4802f003400580030e9a03c4168801700772fa436a40178e4e15fc37488950de61b9c037807900ee00b448b846b007600d4398873b0056047405a8751132a295c1bf80bd0e6e0fbc15580170e9102f644686950e621cec271833901d203e421b40b580f2003446282df0c3614a410d836e815b1fe42ba874d0e621cec015800d0006002c38b82bb01570afc393871f09ca15f4379842d0daa02fc05140a98152000438b40a98e5615d43a6800d0006002c00a807700de01e44d9815d015215fc37886af0666232a054c45f0c721d42053c00d0006002c051c02d0de9027e452819d0a4629da02bc0570a62231204ec3f705d9025e5f48018810f1ba444a86f310ee021a02dc3c307b2016a049c4390af9017e2be86ef0d961ba444a852718a621ac2e285510b4e11cc02f408d86622e0a02dc56f078a016c1854017916a21dc00b407185ea01c4179408b8afe0062043c16900d90216629842302d223fc5ec841c810713a42c0408186de004c0048011060e0c2c1f0407f8b6e04f203dc66f0d0d01ce0168768800f15e4003406d88460bcc17a814b17b1013e05480ab009d01ae276892e80d316dc33440678b5215f437386f306f61ba2032c6a50f6e173a031c521108901860da82b080bf0dd421b405d833e165202dc3310985015e352836f00220182028c5b701fd013e2db8c9e807f00b400c804f007e211439f882f08d613a42be86e70de6235443b8134809f00b43b4804f0f422114406873f105e23043e8801909d206ac4a8404f803200b43168844808f002c00186e2807f000401787688067168c4e34029911e1b9a00cc00700321fb40148033168a1f5a019c01f000e00643f6802901961e2c0a8817705e9008612d82f30cc61b2c1a34019803e00840038019005203c4019803f009e1efc02384510b4a068a027c007005203c400c8021003e00cc01f884d02ba087402780470882194461589bb01a9013e003802901e20064010801f006600fc426815d00e61e9c12a82fb0cca1abc3418047800e00a407880190042007c019803f109a26342da809c807f0c9422483ef009e21642b88565078a0f0c61584c3192a04dc01382d10dc205f45804033800e00fc3c58033109a008400f802913120272019c0210b7a007c1e58007007e0e6c3c580190066011c3eb85d300a21efc04986a50a62200454d85af04da227c31e865511aa0b5c2ed810708b21bb2028c00710a2011c1c387d6808f001c00f803f01961e2a01fc00710a200a40a88047007e1f5c5098801004216d400f8007005217940bd8208807f008400f80070bca00fc3df8aa908a219442d28c64807f001c4268051003e00a429180730f321e9c01f8662808f00640038021003e00cc1f784490052054408e88510e9a03c402387d702f6284c3df880105020c9c4c984a50a6214e454d83c3022a195c0678081078e02a41d8848305ca089c111810d013e269402b87a6808f001c023805184be096c3d383a70f7d011e00388510032008400f8033089200a40a882f90cc61b2c02387bf074e174c3d385171649011e0148151000e0be432f863b0032008400f803307de11240288047100101464288523023a01cc3d38195021e087c187820507c20f0c0b740478052054445b403387de11242b586790b49) (ReplayFast.packedGroup 6 0x1bbc446893f0d960b7400280bd010228843b140c79692001205ec083015a19c428b853101be12b418780ae815b020c2e940a9800e15fc3eb40a1819202dc366409189ee0062043c3c310b101ee0d6800480d700f44944051836a0012025c7d509de1f2a023c03d01462d22022c03d020e147c3cf85b11921001600c800501dd00de04080a8800b00b43dc802b0f5e16d400c857901d200dc02287ab009601442e98adb01aa011c00280cd0f6a03e43538bdb010e0b3a028c04b0eae01ec00c84190882020c22885cb02ba2aec37587b5137603ca025c045018a1eaa01bc7b901d21eb400c87b10e421ef449086e70de6221c01b87ab04d603940508774806f1ee407f802b0f5e1ee403d806b0b960144023853b06e2145c07487ad00321ef449086e9127e1bcc2ff88770dce221c27487b1015a306c048878f02121d5c06d80bd095e12b400e804b006e03d40b980d6817b03a43d6855b12ad024600c80910f7902b60a880c50ead014639087b101d21eb400c87bd12421bcc01587af00d601443d580e50eea09ac37388870143255c05f875680a30db413d852900a2050405c80cb023101ae00c807b00561ebc2bc806b064d01ee01587af0b6a173c01587af024a1dd42da80190f621c8405080d50f7a248437986f110ee1abc1ac80c7197610640ab8abb1836142417c885b00f5028601587af0b6a2faa04ec4dd0031011607487ad04020062020c041008a035a03fcbc50031011e00c810d008e1ef453586e701d21eb40508756808f03a43d6810d0eae01fc023801901de03b43ba84a9021a0cf400c8579007a0d640f683c3017a0f84056809c81db006408680ec808f03a400c832b008e15e42bb4047878604343ab8113008e1f0401e8573096e174a03fc10f0f5d011e0868757065a0f0c08980190afe168c37388d5022a1ebc03f85730946011c591880a822b03a43d6810d0eae043e139810e822709a4087c0e90f5a00644ab88870dce27ba086c01909ea03a43d68019018a00d43d54107807a1742074c01915da03a2082c7f705e5019e1468b750c8609bc138806706f903be57487c081d300b43dc87ab01d203ba07fc0cb0ee903ee0e8862681f306bc5d640f38f1e2d5c00c40878946021a074c2b9127a03a2077c01916da1e3a076cbe90ead03a605c80cd0d4d03562968180815f11044de40298932136419c8019005229aa024c0af01660122057c02d104a02bc061867a815f13742be86e70de6235443b82070fea1ce442b87b4812b04b44244093861e2762044c3f710b100de05c80cd006d021e27f81fc80eb040c097806b9422020a033c01d0529018e365887b096601bc2a8405f89c627bc19c8028803f006400f8c6f09ba1ee439f880d00c6017c42440638032007c63784dd00c600f42e88cbb0b9e14b403385ed00d628543c2405f8afa021c02f892c80d711142e840678156029c2f6401b89d215f403586f30dd21b4c31a893f0a46065412b81ef09661544044801b068a01ba031c845003e00843dc401f803e145c003884700c621242ea85cf0b6216cc2f68457042e029a031c007108e03541d3800700c61fec00f8525108e137403387e6803f007c00c406784e61cfc4068066803f137400f80951091007e00f85cf007a2114274801f0b9e17542d885b30bda029c22b88830f09007e00f88490a7214c42f685b300ca1e142e880ab083214d442280630ff6221442380750ed20b2429f88bc80eb054c42f401f803e211c03180750ff5007e2bc801e80c700640318ae904f6212407485b312521744209841105ca02bc2b940638ac200642bc827b0aee0e9c3d0809305c229c412f806304b2014c3b48785017705445ab4063831606f40df8047108a03a40318230812700641d387a109ee0a9c05d803f00a6024c3c240e9909216d442485cf197614c42f640cf8156029c06f40a9878602a442c404b8c06012a038c0cf00e1021e067808680bf033c02f4085819e0212036c0cf00d9019e067806681cb033c0d540e3819e2fd2070c0cf08590376067831281af033c516403d807a006206acb6d0f4100f600a85b5005a009e5ca87fa802b16cc2d885690656038401e84d301ae16d40c58027002a037400c80d50f2a1e4413689cc81ab005401380d501bb06bc05c803681ab00f426985830de622d443b818b052a00542d885b30656009c55787ab051e00dc64980b30eee23b43ac40158b6216cc01380110026005201ec03d01ae16c42d9832b0ac215a425484bd0982035429985350b92171c0c58b330c56095c14b80c50b322a4c4af8c2a807b035c2d885b3065615a401e84bd098203542998027035e037201ec5b10b660cac2da856909a6038c261818b004e00f43fa80e50cf602e43e5826d139a0062072c5b501c600f43fa85690b6216cc19584c3035e2cc43e5403d8b6216cc19585690986009c2b584fb007a03a4072801281d316cc2b585b1007a13ec06e80e588a228442ea40dd8b6616c406e40e381ae16cc2d885a10ad6145c29985350022004c0048b33157619ec12b803d08be238a06bc5b10b660cac2b480d7097a13044df85330766037206bc5b10b660cac2b480d701c3130c29980df8022004c004801481af06e406b40dd8022005206bc4d30b6a006404d818b03d503562d985b10ad212f426085330a6a004c0e240d384be)) (q (ReplayFast.packedGroup 6 0x3a4004403982120022019c06b001100ae01e800880530224004402180b60022001c0030011005e25f80098012034400b4011857203ca004c0210faa005402688510012214c2bf86e9112a1bcc43b8011102a1d1c036401180421f5400a876d00f60042010c0210022001c42880c517d21db2010c0370021007e00a87d8802f0074019800910a61f6400a877100321d3c00f80350fde0f2c01087a9057e15f40598029105a019c0c5819d002e0252010c0190afa1bcc45a8760803f13a400c40098066002400c8021003e15f4373888d0f9628843ea402581360062010caed0031002600c803300fe2bb40048019003a01f404180810faa13a42be86e9127e00841938039004a145c06f8093015d0026004802b00421f52015c01900ae00aa004c01d001200ae01587fe80130064274857d0dce2354178807d001201ec052810a807316c407680ac806700cc03980190afe1bcc43b801d11da00da019c0c50039009e00680fd01ee05cc020401783ba0fdc02c80e703f203ac5dd8017055d001622a80048047035c00c401f8096029a00ac0190afe1bcc43b802f005a003c0118be910ae001400a801f014a200a00ac02d001e03c400a800880472e4465b8be9000a00b400780390066008c401801f81ea007a011c03908ba00b400780f10012009c03e872d0fe220e43fa89210046273437986e90ab609bc1388877127e0c642f7807080732fa4002802d001e00ac3ff80f50141009e016800f01e216d4004c01900e6009c28b800909d2248437986e9116a17fc49f864307262c64011c9210de622d4200887700ba01c2004c019001201cc01380e9017a2e5401187fe804f231405e4009803200240028be900e50096228810e801323140838008804703d405b80c90071007e06480b70dc90076016800e8037139449b400f801e0064363800f0b460152007c00f0cc22334045400f801e0434179400f8032212400f8043001e1e8401387fb0e7e0114002804f004a1f4446080f901b601cc3f3801b0046054442285ed126213a44908407011e151437386e9110e235449f85d9066e155c2a9829f054212bc25680d902ea007406e806e804b011401387fb1092007c00787a10b6a00642bc803f108a0e7c0288047019e0394030802500ed00fe406873f0952019401f404f804e1fec424801f0b6a01d2022c0270ff6212400f80190146014c3e880690b6a04141cf401f909200642bc801f142201141b2803e803f00640028063007e013c00f4063812e0012021c043021a018c00c85791422010c02780270ff602443e8800f0f42212412580db01fe211400c80cf09d2248419386ef0a2e1b2c2a44091808601a6027803f108a1cfc40680658032248437988b510ee057c03840638086013c00c88450496009c3fd884901aa043449086f3116a018c03280cf18ae03fa032c849004e0d643fd40638086013c01f88450032248437886af02ba2fea027c24b001e1e8442480270ff600642bc810d008f040c084805101fe28440674043813a2a4200fc1571145006e0dc810900a6008c067400f804e1fec00c800f108a00fc021825f003e006c029800502a224c200fc043003e2d7400c40438fa200642bc800f0e7e2034048857d0de60384002884503321ba449f8635116a1bbc01f8849004e1fec2da825f013e034c5208b8100ca010c50880b50222018a007c091003221242bc880d0e7e003c3e8857d0de603840028047021a2d92007c849004e1fec00f80190af228440078a8b04f6042402980cf015603bc034400f803e00642bc8a111092009c3fd800f0212013c067400f8032003c002809101622dc4039400f801e2e8a013c0190af20b4c01340bd97d20012013c027108d029e00387d6806f032c0024013864a00dc009407b817e0012036c16900d90026076800880d700f4063404780d628440234075814e043a002c0750f120014003878b00f6135c37786cb05b901ee003857f0f150016003878b0226001c3c5857f020202f42da802d0f0a1ba449f86e7111a001c3c580750f12126426b8a11000a287c0408c1880eb03043bd80070f1601ec016878500ea044e574878c8183001c5ca878a817b00b458980bd06b102360038074801b031405c80cd001a030203dc25b180e001c2fc878a802701ec046400980260022043c08701d2130a008c02d108900260088009001a1b8a05ec0ed0c15001605e8004808f011c002405380a60012087c671000901d603a800480ef01dc002410d843a31ba001c0030009013e027800480c30184002406580ca0012011c0230009042609780048207040c00241078d4a001207fc22f000903e61d3800481cf039c00240f583b60012079cbdd000903be10a800481db14c400240e98a6a0012072c2650009036e0d8800480d701ac00240d79382038437940678de61ba445a893f00cd035600f87d0811b02340024087837e0012039c08700e61d7454c808a80e700bc3b88087003215e40398a110afe049437986a10ea5021e00c808715d21dc2043c0870b42006401e876d00e601f43b184ef0be9021e03980830032021c1938228810f036c039808301aa1db400c852d0a66037c04380d681b701cc00c808101af1d8c27a857b0de621dc06a876d01b614d406b40db815a01ca06bc8570009035600c80730932135c2bd86e70dd2) (ReplayFast.packedGroup 4 0x16800f00320014062800500f6000c272800113da27042ad86e7111a00c40cd802280030014009800901061c943e3800309ca01ec4e080070dce1bbc00d888d11aa1b2c0a4814b02aa001412f8013013203ec2a7854b07460ddc00080e31645002600287250f8e000c12f84e500f61f644e0892d0dce1bcc374814b111a235443b889501f60212001c4dd02c2000c26e8b91000f004c04180390049000e002807b09ba246c37386f30dd221dc44a8015006a000c3d480210015000e002807b12361bcc45a88770dd2225400a8295031613744f6855b0aae00d405980c30012001c0068c37138a000c20c85170052005c283805f002100563e3872500da1f62005c00b0021004e00c8c2100f60012008c00500921f82006c4dd0a4e01e2002c01900e6001400681511599003600c8579003a003400a802b005e00ea006c00500e6054400c84dd002a00bc2c18365003a00ac40e86e70de6235443b85ff040e306c40180110fde00340098027105900560398019003a005405486e711aa081c3e2804115d2007a002c0191722007401b8073000a00bc00f402b805602e40668008800b0014019402b807e00f401583df0ba500ee06287a910aa1dc405d8036801300ec0044041811a0022009c013001100fe0438008807b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h43 h44 h51 h56 h58 h63 h74 h94 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4062,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1021,(R Z2270 u107 107),Z3351⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1274 121),Z2469,Z3670⟩,⟨(R u74 Z576 74),(R u37 (R u1 Z1672 1) 37),Z2693,Z3877⟩,⟨(R u65 Z847 65),(R u101 Z1932 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3968⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4103,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1102 u30 30),Z2335,Z3469⟩,⟨Z387,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u121 Z2519 121),Z3733⟩,⟨(R (R Z678 u10 10) u30 30),Z1749,(R u56 Z2764 56),Z3901⟩,⟨Z885,(R u101 (R u71 Z2000 71) 101),Z3105,Z3990⟩⟩,⟨⟨⟨Z156,Z4129,Z156,Z156⟩,(R u71 Z1165 71),Z2361,Z3566⟩,⟨(R u74 Z480 74),Z1429,(R Z2591 u122 122),Z3786⟩,⟨(R u71 Z745 71),Z1822,(R (R (R Z2857 u115 115) u120 120) u127 127),Z3922⟩,⟨Z909,(R u57 (R u43 Z2080 43) 57),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4015⟩⟩,⟨⟨Z247,(R u56 (R u32 Z1202 32) 56),(R u63 Z2392 63),Z3616⟩,⟨(R u43 Z503 43),(R Z1496 u94 94),(R u56 (R u51 Z2654 51) 56),Z3837⟩,⟨Z780,(R u101 Z1891 101),(R u121 Z2935 121),Z3947⟩,⟨(R Z966 u115 115),(R Z2164 u122 122),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1041,(R u37 Z2278 37),Z3385⟩,⟨(R u7 Z340 7),(R u121 Z1280 121),Z2481,Z3707⟩,⟨Z602,(R u101 (R u65 Z1698 65) 101),Z2700,Z3881⟩,⟨Z859,(R u101 Z1937 101),Z3085,Z3974⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4108,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1115,Z2342,Z3501⟩,⟨(R u74 (R u65 Z418 65) 74),Z1384,Z2541,Z3758⟩,⟨(R u74 Z689 74),Z1754,Z2770,Z3905⟩,⟨Z894,(R u56 Z2028 56),(R u57 Z3112 57),Z3997⟩⟩,⟨⟨⟨Z161,Z4138,Z161,Z161⟩,(R u71 Z1175 71),Z2367,Z3572⟩,⟨(R u74 Z484 74),Z1436,(R u51 Z2610 51),Z3792⟩,⟨Z758,(R Z1842 u44 44),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3928⟩,⟨Z917,(R Z2112 u107 107),Z3192,Z4021⟩⟩,⟨⟨(R Z295 u69 69),Z1235,(R (R Z2434 u107 107) u127 127),Z3620⟩,⟨Z522,Z1590,(R u56 Z2658 56),Z3859⟩,⟨Z797,(R u101 Z1898 101),(R u121 Z2939 121),Z3951⟩,⟨(R Z992 u28 28),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3318,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4089,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1054,(R u101 Z2307 101),Z3434⟩,⟨(R u71 Z361 71),(R (R (R Z1312 u10 10) u28 28) u58 58),Z2485,Z3713⟩,⟨Z631,Z1723,(R u101 Z2742 101),Z3885⟩,⟨Z875,Z1957,Z3096,Z3981⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4115,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1126 u94 94),Z2347,Z3512⟩,⟨(R u74 Z469 74),Z1389,(R Z2565 u58 58),Z3763⟩,⟨(R u7 Z707 7),Z1761,Z2788,Z3913⟩,⟨Z901,Z2055,(R u121 Z3136 121),Z4003⟩⟩,⟨⟨⟨Z183,Z4155,Z183,Z183⟩,(R u56 Z1189 56),Z2372,Z3578⟩,⟨(R u74 Z488 74),(R Z1446 u96 96),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3827⟩,⟨(R u32 Z770 32),Z1866,(R (R u56 Z2885 56) u64 64),Z3936⟩,⟨(R u51 Z924 51),(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R Z3207 u94 94) u122 122),Z4025⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1245 57),Z2444,Z3652⟩,⟨Z546,(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),Z2662,Z3863⟩,⟨(R Z809 u96 96),Z1905,(R u121 Z2944 121),Z3958⟩,⟨Z1000,Z2261,Z3324,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4097,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1067,Z2329,Z3443⟩,⟨(R u71 Z368 71),(R (R Z1336 u94 94) u122 122),(R u57 (R u51 Z2490 51) 57),Z3719⟩,⟨(R Z647 u69 69),Z1728,(R u56 Z2754 56),Z3897⟩,⟨Z879,(R u37 (R u7 Z1973 7) 37),(R Z3100 u122 122),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4121,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1135 7),Z2353,Z3525⟩,⟨(R u74 Z476 74),Z1422,Z2579,Z3778⟩,⟨(R u7 Z720 7),(R u51 (R u43 Z1773 43) 51),Z2799,Z3918⟩,⟨Z905,(R u57 (R u43 Z2067 43) 57),(R u121 Z3150 121),Z4008⟩⟩,⟨⟨Z187,(R u32 Z1196 32),Z2382,Z3596⟩,⟨Z496,Z1487,(R u51 Z2650 51),Z3831⟩,⟨(R u32 Z775 32),Z1870,(R u57 Z2926 57),Z3942⟩,⟨Z938,(R u74 Z2152 74),(R (R u63 (R (R (R Z3233 u31 31) u55 55) u59 59) 63) u64 64),Z4032⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z1265 121),(R Z2459 u64 64),Z3661⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u56 Z2666 56),Z3873⟩,⟨(R u1 Z819 1),(R u37 Z1909 37),Z3052,Z3963⟩,⟨Z1017,Z2265,Z3333,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4063,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1022,(R Z2271 u107 107),Z3352⟩,⟨Z334,(R u121 Z1276 121),Z2471,Z3689⟩,⟨(R u74 Z587 74),(R u37 (R u1 Z1677 1) 37),(R (R Z2695 u115 115) u120 120),Z3878⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3970⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4104,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1106,Z2339,Z3471⟩,⟨(R u1 Z398 1),(R (R Z1365 u28 28) u59 59),(R u121 Z2523 121),Z3745⟩,⟨(R u74 Z679 74),Z1750,(R u56 Z2766 56),Z3902⟩,⟨Z887,Z2011,(R u63 (R u57 Z3106 57) 63),Z3992⟩⟩,⟨⟨⟨Z158,Z4133,Z158,Z158⟩,(R u71 Z1167 71),Z2362,Z3568⟩,⟨(R u74 Z481 74),Z1430,(R Z2592 u122 122),Z3787⟩,⟨(R u71 Z746 71),Z1825,(R u56 Z2872 56),Z3925⟩,⟨Z910,(R u121 Z2096 121),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4017⟩⟩,⟨⟨Z287,Z1209,(R u63 (R u43 Z2394 43) 63),Z3617⟩,⟨(R u43 Z509 43),(R Z1497 u94 94),(R u51 Z2655 51),Z3841⟩,⟨Z788,(R u101 Z1892 101),(R u121 Z2936 121),Z3948⟩,⟨(R Z969 u115 115),(R u43 Z2188 43),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1044 u5 5),(R u37 Z2285 37),Z3430⟩,⟨(R u7 Z341 7),Z1288,Z2482,Z3708⟩,⟨(R Z620 u5 5),(R u101 (R u65 Z1703 65) 101),(R u37 Z2710 37),Z3882⟩,⟨Z864,(R u101 Z1938 101),Z3086,Z3977⟩⟩,⟨⟨⟨Z88,Z4111,Z88,Z88⟩,Z1121,Z2344,Z3508⟩,⟨(R u74 (R u65 Z421 65) 74),Z1386,Z2557,Z3759⟩,⟨(R u74 Z691 74),Z1755,Z2771,Z3906⟩,⟨Z895,(R u56 Z2030 56),(R u63 (R u57 Z3116 57) 63),Z3999⟩⟩,⟨⟨⟨Z164,Z4147,Z164,Z164⟩,Z1182,Z2368,Z3574⟩,⟨(R u74 Z485 74),Z1440,(R (R (R u51 Z2615 51) u55 55) u59 59),Z3801⟩,⟨(R u32 Z761 32),(R Z1843 u44 44),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3933⟩,⟨Z918,Z2117,Z3198,Z4022⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1239 57),Z2435,Z3632⟩,⟨Z525,Z1591,(R u56 Z2659 56),Z3860⟩,⟨Z799,(R u101 Z1899 101),(R u121 Z2940 121),Z3953⟩,⟨(R Z994 u28 28),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3319,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4090,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1056,(R u101 Z2311 101),Z3436⟩,⟨(R u71 Z365 71),(R (R (R Z1313 u10 10) u30 30) u58 58),Z2486,Z3715⟩,⟨Z635,Z1724,(R u101 Z2745 101),Z3886⟩,⟨Z876,Z1958,Z3097,Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4118,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1127 u94 94),Z2348,Z3514⟩,⟨(R u74 Z470 74),Z1390,(R Z2567 u58 58),Z3764⟩,⟨(R u7 Z710 7),Z1762,Z2796,Z3914⟩,⟨Z902,(R Z2058 u120 120),(R u121 Z3137 121),Z4004⟩⟩,⟨⟨⟨Z184,Z4156,Z184,Z184⟩,(R u56 (R u32 Z1191 32) 56),Z2373,Z3579⟩,⟨(R u74 Z490 74),Z1447,Z2647,Z3828⟩,⟨Z771,Z1867,(R u57 Z2923 57),Z3939⟩,⟨(R u51 Z926 51),(R (R Z2142 u10 10) u58 58),(R (R Z3209 u94 94) u122 122),Z4027⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1248 57),Z2450,Z3653⟩,⟨Z551,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),Z2663,Z3864⟩,⟨Z811,(R u37 Z1906 37),(R (R u121 Z2945 121) u122 122),Z3960⟩,⟨Z1001,Z2262,Z3325,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4098,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1072 u69 69),Z2330,Z3445⟩,⟨(R u71 Z369 71),Z1341,(R u57 Z2493 57),Z3721⟩,⟨(R Z651 u69 69),Z1729,(R u56 Z2755 56),Z3898⟩,⟨Z880,(R u101 (R u71 Z1988 71) 101),(R Z3101 u122 122),Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4126,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1141 7),Z2354,Z3528⟩,⟨(R u74 Z477 74),Z1423,Z2580,Z3780⟩,⟨(R u7 Z723 7),(R (R Z1817 u107 107) u115 115),(R Z2802 u120 120),Z3919⟩,⟨Z906,(R u57 Z2070 57),(R Z3155 u127 127),Z4010⟩⟩,⟨⟨Z188,(R u56 (R u32 Z1197 32) 56),(R u43 Z2383 43),Z3613⟩,⟨(R u43 Z497 43),Z1489,(R u51 Z2651 51),Z3832⟩,⟨Z776,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),Z3943⟩,⟨Z944,Z2154,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4034⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1268 121),(R (R Z2460 u44 44) u64 64),Z3663⟩,⟨(R (R Z571 u28 28) u44 44),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2687,Z3874⟩,⟨(R u1 Z823 1),(R u37 Z1910 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3964⟩,⟨Z1018,Z2266,Z3335,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4079,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,(R Z2274 u107 107),Z3382⟩,⟨(R u7 Z338 7),(R u121 Z1277 121),Z2475,Z3690⟩,⟨Z597,(R u37 (R u1 Z1678 1) 37),(R (R Z2696 u115 115) u120 120),Z3879⟩,⟨(R u65 Z853 65),(R u101 Z1934 101),Z3083,Z3971⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4105,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1109,Z2340,Z3495⟩,⟨(R u1 Z405 1),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u121 Z2532 121),Z3746⟩,⟨(R u74 Z683 74),Z1752,(R u56 Z2767 56),Z3903⟩,⟨Z891,(R u56 Z2023 56),(R u57 Z3110 57),Z3993⟩⟩,⟨⟨⟨Z159,Z4134,Z159,Z159⟩,(R u71 Z1169 71),Z2365,Z3569⟩,⟨(R u74 Z482 74),Z1434,(R Z2593 u122 122),Z3789⟩,⟨(R u71 Z748 71),Z1831,(R u56 Z2875 56),Z3926⟩,⟨Z911,(R u121 Z2100 121),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4018⟩⟩,⟨⟨Z290,Z1220,(R u63 (R u43 Z2401 43) 63),Z3618⟩,⟨(R u43 Z512 43),(R Z1498 u94 94),(R u51 Z2656 51),Z3854⟩,⟨Z791,(R u101 Z1895 101),(R u121 Z2937 121),Z3949⟩,⟨Z970,(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4085,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1046 u5 5),(R u37 Z2291 37),Z3432⟩,⟨(R u7 Z342 7),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2483,Z3710⟩,⟨(R Z621 u5 5),(R u101 (R u65 Z1704 65) 101),(R Z2722 u55 55),Z3883⟩,⟨Z866,(R u101 Z1939 101),Z3088,Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4112,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1123 u94 94),Z2345,Z3509⟩,⟨(R u65 Z424 65),Z1387,(R Z2562 u58 58),Z3760⟩,⟨(R Z702 u94 94),Z1758,Z2784,Z3907⟩,⟨Z897,(R u56 Z2031 56),(R u63 (R u57 Z3117 57) 63),Z4000⟩⟩,⟨⟨⟨Z179,Z4150,Z179,Z179⟩,(R u32 Z1184 32),Z2369,Z3575⟩,⟨(R u74 Z486 74),(R Z1441 u96 96),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3803⟩,⟨(R u32 Z764 32),(R Z1844 u44 44),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3934⟩,⟨Z919,(R (R Z2138 u44 44) u58 58),(R Z3205 u122 122),Z4023⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1242 57),Z2437,Z3633⟩,⟨(R Z541 u107 107),(R (R Z1603 u96 96) u127 127),(R u56 Z2660 56),Z3861⟩,⟨Z802,(R u101 Z1901 101),(R u121 Z2941 121),Z3954⟩,⟨(R Z995 u28 28),(R (R u43 Z2196 43) u59 59),Z3321,Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4091,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1058,(R u101 Z2320 101),Z3437⟩,⟨(R u71 Z366 71),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z2487,Z3716⟩,⟨Z641,Z1726,Z2748,Z3895⟩,⟨Z877,(R u37 (R u7 Z1962 7) 37),Z3098,Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4119,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1128 u94 94),Z2349,Z3515⟩,⟨(R u74 Z472 74),Z1391,Z2570,Z3775⟩,⟨(R u7 Z714 7),Z1763,Z2797,Z3915⟩,⟨Z903,(R Z2061 u120 120),(R u121 Z3138 121),Z4005⟩⟩,⟨⟨⟨Z185,Z4165,Z185,Z185⟩,(R u32 Z1193 32),Z2374,Z3589⟩,⟨(R u74 Z491 74),(R (R Z1469 u30 30) u31 31),(R u56 (R u51 Z2648 51) 56),Z3829⟩,⟨(R u32 Z772 32),Z1868,(R u57 Z2924 57),Z3940⟩,⟨(R u51 Z932 51),(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R Z3210 u94 94) u122 122),Z4028⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z1250 57),(R (R Z2456 u44 44) u64 64),Z3654⟩,⟨(R (R Z567 u10 10) u28 28),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R u56 Z2664 56),Z3866⟩,⟨(R u1 Z814 1),(R u37 Z1907 37),(R u121 Z3029 121),Z3961⟩,⟨Z1006,Z2263,Z3328,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4099,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,Z2332,Z3449⟩,⟨(R u71 Z370 71),Z1355,(R u57 (R u51 Z2499 51) 57),Z3722⟩,⟨Z652,Z1732,Z2758,Z3899⟩,⟨Z882,(R u101 (R u71 Z1997 71) 101),(R Z3102 u122 122),Z3988⟩⟩,⟨⟨⟨Z141,Z4127,Z141,Z141⟩,(R u71 Z1161 71),Z2356,Z3563⟩,⟨(R u74 Z478 74),Z1424,(R Z2588 u122 122),Z3783⟩,⟨(R u71 Z739 71),Z1818,(R Z2803 u120 120),Z3920⟩,⟨Z907,(R u57 Z2074 57),Z3158,Z4011⟩⟩,⟨⟨Z189,(R u32 Z1199 32),(R u63 Z2385 63),Z3614⟩,⟨Z499,(R Z1494 u94 94),(R u56 (R u51 Z2652 51) 56),Z3833⟩,⟨(R u32 Z777 32),(R u101 Z1889 101),(R u57 Z2928 57),Z3944⟩,⟨Z945,(R u74 Z2158 74),(R (R u63 (R (R (R Z3236 u31 31) u55 55) u59 59) 63) u64 64),Z4036⟩⟩,⟨⟨(R u71 Z331 71),(R u121 Z1270 121),(R (R Z2461 u44 44) u64 64),Z3665⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z1659,Z2688,Z3875⟩,⟨(R u65 Z840 65),(R u37 Z1911 37),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3966⟩,⟨Z1019,Z2268,Z3337,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4080,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1028,Z2276,Z3384⟩,⟨(R u7 Z339 7),(R u121 Z1279 121),Z2478,Z3691⟩,⟨Z599,(R u101 (R u65 Z1692 65) 101),(R (R Z2698 u115 115) u120 120),Z3880⟩,⟨(R u65 Z856 65),(R u101 Z1936 101),Z3084,Z3973⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4107,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1112,Z2341,Z3500⟩,⟨(R u74 (R u65 Z415 65) 74),Z1374,(R Z2537 u115 115),Z3756⟩,⟨(R u74 Z685 74),Z1753,(R u56 Z2768 56),Z3904⟩,⟨Z892,(R u56 Z2025 56),(R u57 Z3111 57),Z3996⟩⟩,⟨⟨⟨Z160,Z4137,Z160,Z160⟩,(R u71 Z1172 71),Z2366,Z3570⟩,⟨(R u74 Z483 74),Z1435,(R u51 Z2604 51),Z3791⟩,⟨(R u71 Z751 71),(R Z1839 u44 44),(R u56 Z2878 56),Z3927⟩,⟨Z913,(R u121 Z2109 121),Z3186,Z4020⟩⟩,⟨⟨Z293,(R (R Z1232 u96 96) u120 120),Z2412,Z3619⟩,⟨Z514,Z1499,(R u51 Z2657 51),Z3858⟩,⟨Z795,(R u101 Z1896 101),(R u121 Z2938 121),Z3950⟩,⟨Z971,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3317,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4086,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1051,Z2299,Z3433⟩,⟨(R u7 Z344 7),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2484,Z3712⟩,⟨Z628,Z1712,(R u101 Z2736 101),Z3884⟩,⟨Z873,(R u101 Z1941 101),Z3095,Z3980⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4114,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1124 u94 94),Z2346,Z3510⟩,⟨(R u74 Z467 74),Z1388,(R Z2563 u58 58),Z3762⟩,⟨Z705,Z1760,Z2786,Z3908⟩,⟨Z899,Z2033,(R u63 (R u57 Z3118 57) 63),Z4001⟩⟩,⟨⟨⟨Z181,Z4151,Z181,Z181⟩,(R u32 Z1187 32),Z2371,Z3577⟩,⟨(R u74 Z487 74),(R Z1445 u96 96),(R (R u51 Z2618 51) u59 59),Z3826⟩,⟨(R u32 Z768 32),Z1865,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3935⟩,⟨Z922,(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R Z3206 u94 94) u122 122),Z4024⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z1244 57),Z2439,Z3635⟩,⟨(R Z545 u107 107),(R (R Z1604 u96 96) u127 127),Z2661,Z3862⟩,⟨(R Z808 u96 96),(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121),Z3957⟩,⟨(R Z996 u28 28),Z2260,Z3322,Z4048⟩⟩⟩,⟨⟨⟨⟨Z35,Z4092,Z35,Z35⟩,Z1060,Z2325,Z3439⟩,⟨(R u71 Z367 71),(R u74 Z1328 74),Z2488,Z3718⟩,⟨Z644,Z1727,Z2753,Z3896⟩,⟨Z878,(R u37 (R u7 Z1971 7) 37),(R Z3099 u122 122),Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4120,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1132 7),Z2351,Z3519⟩,⟨(R u74 Z473 74),Z1392,Z2573,Z3776⟩,⟨(R u7 Z716 7),Z1765,Z2798,Z3916⟩,⟨Z904,Z2064,(R u121 Z3149 121),Z4007⟩⟩,⟨⟨Z186,(R u56 Z1195 56),Z2375,Z3591⟩,⟨Z493,(R (R Z1470 u30 30) u31 31),(R u51 Z2649 51),Z3830⟩,⟨(R u32 Z774 32),Z1869,(R u57 Z2925 57),Z3941⟩,⟨(R u51 Z935 51),Z2148,(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64),Z4031⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1251 57),(R (R Z2458 u44 44) u64 64),Z3660⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R u56 Z2665 56),Z3868⟩,⟨(R u1 Z817 1),(R u37 Z1908 37),(R (R (R Z3050 u107 107) u115 115) u127 127),Z3962⟩,⟨Z1010,Z2264,Z3331,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4100,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1098 u30 30),Z2333,Z3452⟩,⟨Z386,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u57 (R u51 Z2503 51) 57),Z3724⟩,⟨Z656,Z1734,Z2762,Z3900⟩,⟨Z884,(R u101 (R u71 Z1999 71) 101),(R Z3104 u122 122),Z3989⟩⟩,⟨⟨⟨Z155,Z4128,Z155,Z155⟩,(R u71 Z1163 71),Z2358,Z3564⟩,⟨(R u74 Z479 74),Z1428,(R Z2589 u122 122),Z3784⟩,⟨(R u71 Z742 71),Z1819,(R (R (R Z2853 u115 115) u120 120) u127 127),Z3921⟩,⟨Z908,(R u57 (R u43 Z2076 43) 57),(R (R Z3179 u58 58) u64 64),Z4014⟩⟩,⟨⟨Z191,(R u56 (R u32 Z1200 32) 56),(R u63 (R u43 Z2388 43) 63),Z3615⟩,⟨(R u43 Z500 43),(R Z1495 u94 94),(R u56 (R u51 Z2653 51) 56),Z3835⟩,⟨(R u32 Z778 32),(R u101 Z1890 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3946⟩,⟨Z948,(R u74 Z2161 74),Z3302,Z4037⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z1271 121),Z2467,Z3666⟩,⟨(R u74 Z574 74),(R u37 (R u1 Z1666 1) 37),Z2689,Z3876⟩,⟨(R u65 Z843 65),(R u37 Z1913 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3967⟩,⟨Z1020,Z2269,Z3339,Z4059⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
