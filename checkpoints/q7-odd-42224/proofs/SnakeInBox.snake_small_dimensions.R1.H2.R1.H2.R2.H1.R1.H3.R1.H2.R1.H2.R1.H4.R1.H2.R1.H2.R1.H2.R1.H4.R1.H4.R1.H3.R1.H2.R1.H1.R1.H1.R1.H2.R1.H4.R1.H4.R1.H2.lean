import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2477327 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543969816) (lf 155653) (lf 155653)) (lf 3422904355) (lf 119310502125765) (lf 130857387475110)) (node (node (lf 6198790635083801870468) (lf 116560447045686) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318121824393) (lf 132505178579089) (lf 69826572574767)) (node (node (lf 5704458261) (lf 126458870415456) (lf 5704458261) (lf 5704458261)) (lf 132504104607919) (lf 5973385289) (lf 3219847)) (node (lf 10537361555) (lf 141300197744825) (lf 436899747296051232) (lf 3260747))) (node (node (node (lf 1089541) (lf 12215091254) (lf 1089541) (lf 1089541)) (lf 125905424130211) (lf 745539) (lf 7047258153)) (node (node (lf 385041) (lf 15436611686) (lf 385041) (lf 385041)) (lf 11611234467) (lf 51132995625029) (lf 508967238280806448)) (node (lf 47830433718291) (lf 3691405347) (lf 123709622395033) (lf 3260687)) (node (lf 990879889489035404) (lf 680003) (lf 9445746397715736690848) (lf 3195235))) (node (node (node (lf 13221666949) (lf 12886278184) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 14027432077) (lf 1080992019110461640)) (node (node (lf 5435957257) (lf 16107044931) (lf 5435957257) (lf 5435957257)) (lf 1062944631225090188) (lf 118761551593620) (lf 9445818464106941382832)) (node (lf 118209782145171) (lf 855785096552431766) (lf 6241820749) (lf 3178789)) (node (lf 14966579355) (lf 125907840344261) (lf 57731139018789) (lf 10201653272))) (node (node (node (lf 40134925950981) (lf 1597612) (lf 40134925950981) (lf 40134925950981)) (lf 8486322024707362447494) (lf 1958095) (lf 7584194637)) (node (node (lf 1204243) (lf 15302516836) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 999917878962077846) (lf 7986798679)) (node (lf 101715094462601) (lf 1400987) (lf 69825364451415) (lf 3309887)) (node (lf 88521223381137) (lf 127008023060679) (lf 1892455) (lf 13422878792)))) (node (node (node (node (lf 548883) (lf 13087473688) (lf 548883) (lf 548883)) (lf 11476983971) (lf 128106595147913) (lf 57731273498697)) (node (node (lf 147339658502148) (lf 126456051843126) (lf 147339658502148) (lf 147339658502148)) (lf 128105521160329) (lf 132506252353681) (lf 110620845065368920025317422)) (node (node (lf 117108257235091) (lf 131956697071716) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766673) (lf 53332287234073) (lf 3285391)) (node (lf 88521223397517) (lf 141300197695665) (lf 123710025113761) (lf 3211601))) (node (node (node (lf 2483200005) (lf 13423050824) (lf 2483200005) (lf 2483200005)) (lf 125905424130181) (lf 1679555) (lf 62129453998121)) (node (node (lf 1302673) (lf 13423370312) (lf 1302673) (lf 1302673)) (lf 97318390292621) (lf 51133264076821) (lf 141303419363561)) (node (lf 47832446984211) (lf 303125) (lf 1008925627771322520) (lf 3195157)) (node (lf 6375612447) (lf 1613893) (lf 6778806307) (lf 3195245))) (node (node (node (lf 73735) (lf 11274936360) (lf 73735) (lf 73735)) (lf 100616656707747) (lf 15906611405) (lf 1080992018976014504)) (node (node (lf 2951695242168969035784) (lf 116561655005256) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 4228259887) (lf 52232641470487) (lf 974899)) (node (lf 1253401) (lf 104465886920854) (lf 123709890863261) (lf 3326247)) (node (lf 8191210140627843104918) (lf 125908377247941) (lf 468429893160960036) (lf 11275395112))) (node (node (node (lf 40134926082057) (lf 14228488276) (lf 40134926082057) (lf 40134926082057)) (lf 22542605918217) (lf 62128917192781) (lf 132507057823917)) (node (node (lf 5570224147) (lf 1695870) (lf 5570224147) (lf 5570224147)) (lf 8781505959783715651750) (lf 48934106603593) (lf 884828)) (node (lf 119309428072601) (lf 69823216672799) (lf 123710025162911) (lf 3195205)) (node (lf 123705863938193) (lf 1646665) (lf 56631493189671) (lf 14227767303)))) (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (lf 55528088969251) (lf 7969930299079227113608) (lf 62129454243881)) (node (node (lf 112711552868493) (lf 1597632) (lf 112711552868493) (lf 112711552868493)) (lf 8560118005452542083208) (lf 5839167571) (lf 131407076245678)) (node (node (lf 117108257235077) (lf 16107159664) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607913) (lf 119311441764553) (lf 3178761)) (node (lf 121506572230797) (lf 1153027620231119024) (lf 123709890961569) (lf 3342675))) (node (node (node (lf 9463472261) (lf 14362574934) (lf 9463472261) (lf 9463472261)) (lf 25841275035683) (lf 6241787981) (lf 128108608659625)) (node (node (lf 1433735) (lf 14227767363) (lf 1433735) (lf 1433735)) (lf 130303739125901) (lf 396363501956268052) (lf 141303419347153)) (node (lf 84023517546408279781031942) (lf 34638307581975) (lf 423388948615282714) (lf 3277079)) (node (lf 6375596055) (lf 46734143692805) (lf 106993846205060452603936802) (lf 3244399))) (node (node (node (lf 1122439) (lf 123156577386536) (lf 1122439) (lf 1122439)) (lf 127005875314855) (lf 1695823) (lf 7449960547)) (node (node (lf 14026940557) (lf 126457259802696) (lf 14026940557) (lf 14026940557)) (lf 7449468967) (lf 4353854988144777773078) (lf 64877763379250)) (node (lf 396334361072549908) (lf 106115288604825) (lf 123160135041180) (lf 3178801)) (node (lf 1297054836638023696) (lf 7822338331541218279556) (lf 128108474179749) (lf 12214919222))) (node (node (node (lf 92918464454789) (lf 15436447846) (lf 92918464454789) (lf 92918464454789)) (lf 468400752277372964) (lf 62127843385361) (lf 131957302001836)) (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (lf 1369121227842846736) (lf 6510288983) (lf 69826907979838)) (node (lf 7969822190145161576596) (lf 12953575599) (lf 53332690051161) (lf 3211591)) (node (lf 123708011454617) (lf 57729796874309) (lf 4353900032388126785574) (lf 15033491552)))) (node (node (node (node (lf 1335443) (lf 131951596797976) (lf 1335443) (lf 1335443)) (lf 55528088969221) (lf 8560262142083443753096) (lf 7584161893)) (node (node (lf 918820095555379332) (lf 14228652116) (lf 918820095555379332) (lf 918820095555379332)) (lf 58827026554915) (lf 5839151123) (lf 62129856716849)) (node (lf 954848892909928580) (lf 8855301943827497287824) (lf 119311441666201) (lf 3244301)) (node (lf 720662262378037388) (lf 1153027619828400288) (lf 9445746397716005191888) (lf 3244383))) (node (node (node (lf 10000375941) (lf 16107405424) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 7315628109) (lf 132506789388489)) (node (node (lf 927837191354318982) (lf 15033983072) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739076749) (lf 121510599237781) (lf 9445818464107210014928)) (node (lf 118208171548823) (lf 531458844581576726) (lf 6241869909) (lf 3211553)) (node (lf 10805829783) (lf 97926090784102505085681668) (lf 59930162520101) (lf 3342703))) (node (node (node (lf 1122313) (lf 11275321384) (lf 1122313) (lf 1122313)) (lf 127005875364007) (lf 909391) (lf 7584194667)) (node (node (lf 11879587985) (lf 14228774996) (lf 11879587985) (lf 11879587985)) (lf 11879702695) (lf 122060287959238) (lf 974903)) (node (lf 101715094462613) (lf 105565532782744) (lf 69825498701915) (lf 3326257)) (node (lf 106113677910173) (lf 56630687899719) (lf 1062977070777794724) (lf 1597447))) (node (node (node (lf 92919001391241) (lf 12214362166) (lf 92919001391241) (lf 92919001391241)) (lf 97318121824421) (lf 123709085556937) (lf 69826572574827)) (node (node (lf 46730922074131) (lf 125358687682646) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783085) (lf 5973401625) (lf 17248813248)) (node (lf 1269787) (lf 12819292335) (lf 53332555735073) (lf 3342663)) (node (lf 1335331) (lf 3837283095438648967176) (lf 130857454854310) (lf 16107233392))))) (node (node (node (node (node (lf 286725) (lf 100065759117336) (lf 286725) (lf 286725)) (lf 3615787041520735256611) (lf 128106595147973) (lf 1908841)) (node (node (lf 7379382255801213173892) (lf 117659958689846) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128105521160359) (lf 132506252353737) (lf 69826438324327)) (node (node (lf 5704425477) (lf 131956428636256) (lf 5704425477) (lf 5704425477)) (lf 106114751766697) (lf 48933972287513) (lf 3227907)) (node (lf 10671579283) (lf 141300197744817) (lf 123710025212113) (lf 3293515))) (node (node (node (lf 1409359877) (lf 1573020) (lf 1409359877) (lf 1409359877)) (lf 125905692565667) (lf 876635) (lf 57731139051561)) (node (node (lf 385031) (lf 16107700336) (lf 385031) (lf 385031)) (lf 11745452195) (lf 51132995624981) (lf 508967238012370992)) (node (lf 30238650343447) (lf 3691405331) (lf 1008925627905638600) (lf 3293455)) (node (lf 1302559) (lf 811075) (lf 9445746396616225063072) (lf 3228003))) (node (node (node (lf 13221798021) (lf 11274838056) (lf 13221798021) (lf 13221798021)) (lf 88858040197222780681601030) (lf 14832738501) (lf 1080992019110461608)) (node (node (lf 3288604689) (lf 16107724912) (lf 3288604689) (lf 3288604689)) (lf 1062946280693858444) (lf 120960574849172) (lf 9445818463007429755056)) (node (lf 118209782210711) (lf 104465954168998) (lf 12839366271999406669900) (lf 3211559)) (node (lf 12819095703) (lf 125908377215173) (lf 59930162274341) (lf 1277959))) (node (node (node (lf 22541666230281) (lf 13423181896) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707295297670) (lf 1712209) (lf 7315693645)) (node (node (lf 1543675923) (lf 15436734566) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 122060220711062) (lf 7986798647)) (node (lf 101715094446217) (lf 12752076954) (lf 69825364418591) (lf 3326271)) (node (lf 106113677893785) (lf 7896134315035445444742) (lf 61029942616135) (lf 1695751)))) (node (node (node (node (lf 9518817198302440767492) (lf 109961363914776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 93469629776035) (lf 128107668906181) (lf 57731273498665)) (node (node (lf 95117487743109) (lf 131953610063926) (lf 95117487743109) (lf 95117487743109)) (lf 6789194545579406164104) (lf 8265082710607389065360) (lf 132507192058031)) (node (node (lf 117108525670547) (lf 15301853284) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607917) (lf 6510288921) (lf 3293443)) (node (lf 121506840682651) (lf 141300197695649) (lf 141302345490593) (lf 3342673))) (node (node (node (lf 4630683653) (lf 1278031) (lf 4630683653) (lf 4630683653)) (lf 125905692565637) (lf 13826097346) (lf 7047028777)) (node (node (lf 1433745) (lf 1695811) (lf 1433745) (lf 1433745)) (lf 130304007577771) (lf 51132995510293) (lf 132507192074417)) (node (lf 47832447049751) (lf 3355738132) (lf 6376104027) (lf 3227925)) (node (lf 2080595991) (lf 46734412161093) (lf 7181492323) (lf 3244397))) (node (node (node (lf 188423) (lf 13892911144) (lf 188423) (lf 188423)) (lf 127004935774371) (lf 14832738445) (lf 7449976939)) (node (node (lf 9731940489) (lf 117661166649416) (lf 9731940489) (lf 9731940489)) (lf 7449485359) (lf 47834326425623) (lf 811091)) (node (lf 18143619768341) (lf 106115288719529) (lf 121510330736797) (lf 3195179)) (node (lf 1318945) (lf 117111747289221) (lf 486444291670442020) (lf 1409031))) (node (node (node (lf 79791760533807327459983364) (lf 14362706006) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26940786663433) (lf 53331750395921) (lf 132507057627309)) (node (node (lf 3025491222364862709779) (lf 117661971955796) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1450033) (lf 5973401685) (lf 69826438225983)) (node (lf 119309428007049) (lf 1432179319744348190) (lf 123160269275294) (lf 3227973)) (node (lf 123708011454621) (lf 44535120453701) (lf 61029808136231) (lf 14228185172)))) (node (node (node (node (lf 1597573) (lf 123155503644696) (lf 1597573) (lf 1597573)) (lf 6778298403) (lf 8560226109437932765320) (lf 7047274569)) (node (node (lf 95118293049477) (lf 13423345736) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034123400) (lf 6107603027) (lf 1974385)) (node (lf 117108525670533) (lf 132503030800529) (lf 119311441764505) (lf 3211529)) (node (lf 121506840682645) (lf 1153027620231119008) (lf 141302345474257) (lf 3195229))) (node (node (node (lf 10000343173) (lf 15033663584) (lf 10000343173) (lf 10000343173)) (lf 30239321546787) (lf 7315529805) (lf 132506789404873)) (node (node (lf 1433759) (lf 14228676692) (lf 1433759) (lf 1433759)) (lf 97318390243469) (lf 414377900465750036) (lf 141303419347121)) (node (lf 100615582834835) (lf 65425170161703) (lf 1810525) (lf 3326231)) (node (lf 6375858207) (lf 55530236715013) (lf 1876069) (lf 3260783))) (node (node (node (lf 1237127) (lf 125355600674856) (lf 1237127) (lf 1237127)) (lf 100617059360931) (lf 663631) (lf 7449960491)) (node (node (lf 10805715081) (lf 131954818023496) (lf 10805715081) (lf 10805715081)) (lf 7449600047) (lf 4353827965996922093590) (lf 1040503)) (node (lf 396330512580509704) (lf 105565532897448) (lf 121510263619740) (lf 3244337)) (node (lf 1297089471455674392) (lf 8412634141899923931268) (lf 130307497435301) (lf 1572871))) (node (node (node (lf 92919001325701) (lf 16107536496) (lf 92919001325701) (lf 92919001325701)) (lf 468396903785332744) (lf 62128917192721) (lf 130307430383788)) (node (node (lf 84672462880915) (lf 131955623329876) (lf 84672462880915) (lf 84672462880915)) (lf 1369155862660497424) (lf 53332287348761) (lf 141303419248833)) (node (lf 7969822186296669536392) (lf 12953575583) (lf 53332690051153) (lf 3227975)) (node (lf 123708011454609) (lf 44535120437257) (lf 4353927054535982366758) (lf 15301640199)))) (node (node (node (node (lf 1597587) (lf 10201579544) (lf 1597587) (lf 1597587)) (lf 6778298373) (lf 630851) (lf 62129454227529)) (node (node (lf 918828891648401540) (lf 14362869846) (lf 918828891648401540) (lf 918828891648401540)) (lf 163834346455083) (lf 6107586579) (lf 62129722499121)) (node (lf 1237015) (lf 450611) (lf 123709622493385) (lf 3162383)) (node (lf 990879889489084564) (lf 1597507) (lf 8302034753247350751392) (lf 3277151))) (node (node (node (lf 11074117765) (lf 1278078) (lf 11074117765) (lf 11074117765)) (lf 56628540153895) (lf 14027432133) (lf 132506789388457)) (node (node (lf 1187857) (lf 15301640259) (lf 1187857) (lf 1187857)) (lf 792728653582860428) (lf 120960776315076) (lf 9445818464107210014896)) (node (lf 118209782161559) (lf 531454995955236886) (lf 53332555767885) (lf 3244321)) (node (lf 12819112095) (lf 97926681079912863791333380) (lf 55531981545509) (lf 3252619))) (node (node (node (lf 22541129293829) (lf 12215222326) (lf 22541129293829) (lf 22541129293829)) (lf 6715398561535624495238) (lf 1712335) (lf 7315742821)) (node (node (lf 14027071633) (lf 14362992726) (lf 14027071633) (lf 14027071633)) (lf 12819243183) (lf 999917878962077846) (lf 8523800679)) (node (lf 88520954929289) (lf 12819194011) (lf 69825498701911) (lf 3211583)) (node (lf 123705863954589) (lf 98530627489893313900199942) (lf 127558718357668) (lf 1105987))) (node (node (node (lf 110511187435657) (lf 13087719478) (lf 110511187435657) (lf 110511187435657)) (lf 92919941079177) (lf 132505178579145) (lf 62129856929839)) (node (node (lf 5704425491) (lf 131955757547606) (lf 5704425491) (lf 5704425491)) (lf 132503030849709) (lf 53332287332425) (lf 3162371)) (node (lf 155033153003538) (lf 12819292319) (lf 436900847076180048) (lf 3162443)) (node (lf 2617548835) (lf 3837319124235667931144) (lf 1071984270166769830) (lf 1106046))))) (node (node (node (node (node (lf 548869) (lf 12886147096) (lf 548869) (lf 548869)) (lf 11208532131) (lf 128107132035271) (lf 62129454243941)) (node (node (lf 7379454313395251101828) (lf 123157516910646) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318121808009) (lf 123709085524113) (lf 69826438324271)) (node (node (lf 10182981044251920580612) (lf 15033417824) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 97318390276241) (lf 5973385241) (lf 3252619)) (node (lf 86871888846994) (lf 141300197744801) (lf 141302345490653) (lf 3342667))) (node (node (node (lf 2483101701) (lf 1278019) (lf 2483101701) (lf 2483101701)) (lf 95119098552453) (lf 12175328519692063703106) (lf 7584161865)) (node (node (lf 9961593105864873607174) (lf 1572990) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 95669055742114) (lf 46734814781461) (lf 508966138500743216)) (node (lf 47830836387863) (lf 417829) (lf 977398781112287384) (lf 3326223)) (node (lf 2214846487) (lf 1614019) (lf 6913040483) (lf 3309923))) (node (node (node (lf 7231862348606289805445) (lf 13087604776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811084653856798556166) (lf 15906480325) (lf 1049465172316979368)) (node (node (lf 5436088337) (lf 1597566) (lf 5436088337) (lf 5436088337)) (lf 1433647) (lf 1761367) (lf 974947)) (node (lf 6715326495144419672198) (lf 104465954168982) (lf 123709890928845) (lf 3227943)) (node (lf 14966579351) (lf 117111478853765) (lf 486445941139456068) (lf 1278087))) (node (node (node (lf 40133852274697) (lf 1409103) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 53331750395977) (lf 13429734148749317144652)) (node (node (lf 5570207763) (lf 16107823216) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 1777753) (lf 7986667575)) (node (lf 119307280490633) (lf 1564735) (lf 105784551419033653416149022) (lf 3350935)) (node (lf 123705863938201) (lf 8486430125394151096454) (lf 61029808365639) (lf 1105999)))) (node (node (node (node (lf 1106053) (lf 13892780056) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 128107668971721) (lf 7584161895)) (node (node (lf 95118293082253) (lf 12214845494) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034123428) (lf 8855378520966094717072) (lf 131957436235982)) (node (node (lf 86321931657349) (lf 131956831289446) (lf 86321931657349) (lf 86321931657349)) (lf 132503030833297) (lf 5973286937) (lf 3326211)) (node (lf 86322065875085) (lf 141300197630113) (lf 123709890961617) (lf 3227987))) (node (node (node (lf 4630814725) (lf 1695900) (lf 4630814725) (lf 4630814725)) (lf 1026913085091496068) (lf 1679437) (lf 132506789404901)) (node (node (lf 1695889) (lf 1597519) (lf 1695889) (lf 1695889)) (lf 95119232770189) (lf 414379549934633028) (lf 141303419347177)) (node (lf 84022336846697872777953286) (lf 1499191) (lf 6241869907) (lf 3211543)) (node (lf 6375596059) (lf 55530505183301) (lf 6913024035) (lf 3309933))) (node (node (node (lf 319495) (lf 116559507521576) (lf 319495) (lf 319495)) (lf 100617059377319) (lf 15906480269) (lf 7315742819)) (node (node (lf 10805715085) (lf 123158724870216) (lf 10805715085) (lf 10805715085)) (lf 4228243499) (lf 52232641372183) (lf 811059)) (node (lf 13745439023113) (lf 106115288719513) (lf 123160135106764) (lf 3309867)) (node (lf 53328528793625) (lf 125907840311429) (lf 486445941139210276) (lf 1409159))) (node (node (node (lf 79791760605864921497911300) (lf 15033794656) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786647049) (lf 62128917192777) (lf 130307497500845)) (node (node (lf 10134659219) (lf 123159530176596) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 48934106603545) (lf 69826908110942)) (node (lf 6789122479188201341064) (lf 1432213954964602910) (lf 122609909481630) (lf 3260741)) (node (lf 106113677861009) (lf 40136939708425) (lf 4353927054535982596166) (lf 14362001415)))) (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (lf 2751766533) (lf 8560262138234951729288) (lf 7047274537)) (node (node (lf 112710479093893) (lf 1572943) (lf 112710479093893) (lf 112710479093893)) (lf 8560118009301034107016) (lf 5704933395) (lf 62129856946257)) (node (lf 702645114753925252) (lf 132504104607889) (lf 123709622509769) (lf 3227913)) (node (lf 121506840682637) (lf 1153027620231053472) (lf 141302345441489) (lf 3277149))) (node (node (node (lf 11074084997) (lf 15302099044) (lf 11074084997) (lf 11074084997)) (lf 56627600613411) (lf 6241755205) (lf 132506789404841)) (node (node (lf 1695903) (lf 14362001475) (lf 1695903) (lf 1695903)) (lf 130304007577765) (lf 414379549934518292) (lf 141303419314353)) (node (lf 118207768879251) (lf 279253416822489110) (lf 53332555817045) (lf 3244315)) (node (lf 3468267126628559306774) (lf 55531042086981) (lf 57731139264549) (lf 3285391))) (node (node (node (lf 1368199) (lf 126455112319016) (lf 1368199) (lf 1368199)) (lf 127005338427555) (lf 647239) (lf 1941613)) (node (node (lf 11879456905) (lf 13422805064) (lf 11879456905) (lf 11879456905)) (lf 4058562945784431853606) (lf 4353854988144777674774) (lf 974951)) (node (lf 396334361072549896) (lf 105565532897432) (lf 1826911) (lf 3260721)) (node (lf 1297089471455674384) (lf 8412670172895966150788) (lf 129757943210180) (lf 1572999))) (node (node (node (lf 110511187370117) (lf 1409150) (lf 110511187370117) (lf 110511187370117)) (lf 468400752277372936) (lf 101553310987325458780586000) (lf 1957999)) (node (node (lf 1220629) (lf 14228111444) (lf 1220629) (lf 1220629)) (lf 1369155862660448272) (lf 5973401673) (lf 17248944352)) (node (lf 7969822190145161576584) (lf 106115691372719) (lf 53332690051105) (lf 3260743)) (node (lf 8264866511433774596240) (lf 3837319128084159971396) (lf 128108608413863) (lf 15301927012)))) (node (node (node (node (lf 1597603) (lf 11275567144) (lf 1597603) (lf 1597603)) (lf 10773348921001831055364) (lf 745549) (lf 62129454227497)) (node (node (lf 139271) (lf 15033958496) (lf 139271) (lf 139271)) (lf 96218878664867) (lf 102157552558725185994768402) (lf 508967238281003088)) (node (lf 17044108140563) (lf 417827) (lf 123709622493337) (lf 3211535)) (node (lf 990879889489084556) (lf 565315) (lf 9445746397716005191840) (lf 3318163))) (node (node (node (lf 13221601413) (lf 11544100904) (lf 13221601413) (lf 13221601413)) (lf 30239724199971) (lf 14832771277) (lf 128108474212521)) (node (node (lf 2214731785) (lf 15302418532) (lf 2214731785) (lf 2214731785)) (lf 1062946280693907620) (lf 990910679573102740) (lf 8892402629997261095088)) (node (lf 100615985488019) (lf 531458844581478422) (lf 6510321749) (lf 3277089)) (node (lf 10671579287) (lf 97926681115943859833552900) (lf 59930430971973) (lf 3187075))) (node (node (node (lf 22541666164741) (lf 1573036) (lf 22541666164741) (lf 22541666164741)) (lf 8486285992611741450374) (lf 1695943) (lf 7584194661)) (node (node (lf 14027202705) (lf 15034081376) (lf 14027202705) (lf 14027202705)) (lf 16040468655) (lf 122060287959190) (lf 8523800663)) (node (lf 101715631349911) (lf 1564843) (lf 53332690001951) (lf 3244351)) (node (lf 106113677910169) (lf 98531217785703672605851654) (lf 129757741613220) (lf 1597575))) (node (node (node (lf 110512261177481) (lf 109963377180726) (lf 110512261177481) (lf 110512261177481)) (lf 128104447402149) (lf 132506252353741) (lf 69826572574823)) (node (node (lf 1677893637) (lf 14362329174) (lf 1677893637) (lf 1677893637)) (lf 106114751783081) (lf 6510288981) (lf 3187075)) (node (lf 87421711769747) (lf 106115691389105) (lf 436900847076180000) (lf 3195211)) (node (lf 6644080675) (lf 3837319128084159971336) (lf 127558852591782) (lf 10470227992))))) (node (node (node (node (node (lf 286739) (lf 10201096216) (lf 286739) (lf 286739)) (lf 11476967587) (lf 128107668906183) (lf 7047274597)) (node (node (lf 1155085) (lf 125356540198966) (lf 1155085) (lf 1155085)) (lf 128105521160357) (lf 132505178546321) (lf 69826438291503)) (node (node (lf 86321931657363) (lf 126459138850916) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833321) (lf 6510288969) (lf 3260675)) (node (lf 88521223397525) (lf 106115288670369) (lf 141302345490641) (lf 3178833))) (node (node (node (lf 4630585349) (lf 1597596) (lf 4630585349) (lf 4630585349)) (lf 125905692598437) (lf 1695949) (lf 7584161833)) (node (node (lf 1187975) (lf 13422362691) (lf 1187975) (lf 1187975)) (lf 97318390292645) (lf 51133264076869) (lf 132507192107185)) (node (lf 47832447000599) (lf 417813) (lf 1008925627905540248) (lf 3178773)) (node (lf 4228128799) (lf 1630403) (lf 7181475939) (lf 3342691))) (node (node (node (lf 1105927) (lf 109962437656616) (lf 1105927) (lf 1105927)) (lf 88859811120685952352403462) (lf 13758931085) (lf 1080992019110232232)) (node (node (lf 5436219409) (lf 13893173320) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 52232641470535) (lf 974931)) (node (lf 7895918115861830975622) (lf 101167352037526) (lf 123709890928797) (lf 3309863)) (node (lf 14966841503) (lf 125907571875973) (lf 486445941139456036) (lf 11274616839))) (node (node (node (lf 40134926016521) (lf 1695916) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663461) (lf 62127843418185) (lf 132507057823949)) (node (node (lf 3422740499) (lf 1032271) (lf 3422740499) (lf 3422740499)) (lf 16040583343) (lf 53332287348821) (lf 893021)) (node (lf 119309428007061) (lf 69823216672815) (lf 105785658223678075989245982) (lf 3178821)) (node (lf 106113677893777) (lf 8486466157489704943750) (lf 61029808365607) (lf 1695879)))) (node (node (node (node (lf 1204357) (lf 116558433779736) (lf 1204357) (lf 1204357)) (lf 2751766563) (lf 8560262142083443769540) (lf 62129454243913)) (node (node (lf 112710479126669) (lf 1572931) (lf 112710479126669) (lf 112710479126669)) (lf 8560081976655523119240) (lf 8855446076609906966672) (lf 131957436039342)) (node (node (lf 117108525703317) (lf 15436071014) (lf 117108525703317) (lf 117108525703317)) (lf 106114751733905) (lf 123709622509781) (lf 3350935)) (node (lf 121506572230805) (lf 869299194036617376) (lf 141302345474265) (lf 3277139))) (node (node (node (lf 2508919334607006007301) (lf 14228357204) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1368103) (lf 5436448837) (lf 128108608659657)) (node (node (lf 1302663) (lf 1695939) (lf 1302663) (lf 1302663)) (lf 130303739125925) (lf 414379549934632980) (lf 132507057856689)) (node (lf 84023517438318590189256710) (lf 34638307680279) (lf 6376087635) (lf 3227927)) (node (lf 4228112407) (lf 55531042054213) (lf 7181459491) (lf 3211631))) (node (node (node (lf 581639) (lf 117659019165736) (lf 581639) (lf 581639)) (lf 127005338443943) (lf 8707854109071898083468) (lf 7315742763)) (node (node (lf 11879456909) (lf 125357748158536) (lf 11879456909) (lf 11879456909)) (lf 4228243495) (lf 4353854988144777773126) (lf 679987)) (node (lf 18143619751945) (lf 101717107875993) (lf 123160135106716) (lf 3326251)) (node (lf 53328528744465) (lf 125908377182341) (lf 130307766132933) (lf 12214255623))) (node (node (node (lf 84122371432581) (lf 15302230116) (lf 84122371432581) (lf 84122371432581)) (lf 216195324652584968) (lf 53331750363153) (lf 131957302001868)) (node (node (lf 10403094675) (lf 125358553464916) (lf 10403094675) (lf 10403094675)) (lf 62125695639569) (lf 53332287348809) (lf 69826908110910)) (node (lf 7969714099905612644488) (lf 12953575607) (lf 1843297) (lf 3342661)) (node (lf 123705863905425) (lf 44535120453641) (lf 4353927054535982596134) (lf 14362402902)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 6778331173) (lf 8560262142083443769480) (lf 57731273269289)) (node (node (lf 112711552966797) (lf 1695936) (lf 112711552966797) (lf 112711552966797)) (lf 1400875) (lf 6107619411) (lf 62129856946225)) (node (lf 954846693886673028) (lf 8855234388183685070992) (lf 123709622509721) (lf 3326217)) (node (lf 121506572181645) (lf 9445602264933327044768) (lf 141302345441441) (lf 3211615))) (node (node (node (lf 13221568645) (lf 15436316774) (lf 13221568645) (lf 13221568645)) (lf 30239724216359) (lf 7315497029) (lf 128108608430249)) (node (node (lf 1695919) (lf 14362894422) (lf 1695919) (lf 1695919)) (lf 130304007577741) (lf 121510599237829) (lf 132506789224625)) (node (lf 100615985504407) (lf 531458844581576742) (lf 6510321755) (lf 3178785)) (node (lf 10805829787) (lf 55531042021381) (lf 59930162520133) (lf 3309935))) (node (node (node (lf 1630343) (lf 131952670539816) (lf 1630343) (lf 1630343)) (lf 127005875298467) (lf 778319) (lf 62129722712165)) (node (node (lf 14026940553) (lf 14227767375) (lf 14026940553) (lf 14026940553)) (lf 11879702699) (lf 122610110881943) (lf 974935)) (node (lf 396334361072533512) (lf 101717040758936) (lf 53332690034775) (lf 3309873)) (node (lf 88521357631641) (lf 1630279) (lf 129757943210148) (lf 548871))) (node (node (node (lf 110512261111941) (lf 12886392886) (lf 110512261111941) (lf 110512261111941)) (lf 468400752277356552) (lf 101553901283135817486237712) (lf 62129856929895)) (node (node (lf 1677893651) (lf 123159664394326) (lf 1677893651) (lf 1677893651)) (lf 97318524526761) (lf 48934106505241) (lf 17248944320)) (node (lf 7969822190145161560200) (lf 106115691372703) (lf 53332689952801) (lf 3293511)) (node (lf 8265006124671624741008) (lf 3246987285079943315464) (lf 130857454854342) (lf 15436144742)))) (node (node (node (node (lf 873787397950718084) (lf 1409180) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552483) (lf 876621) (lf 7047258185)) (node (node (lf 253969) (lf 15302393956) (lf 253969) (lf 253969)) (lf 11745468587) (lf 1744981) (lf 508967238281003056)) (node (lf 30238247673875) (lf 417811) (lf 119311307448473) (lf 3244303)) (node (lf 990878240020267148) (lf 581699) (lf 9445746397716005126304) (lf 3342687))) (node (node (node (lf 11074183301) (lf 100066832859176) (lf 11074183301) (lf 11074183301)) (lf 56628540137507) (lf 15906513101) (lf 132506789159081)) (node (node (lf 3288473609) (lf 15436636262) (lf 3288473609) (lf 3288473609)) (lf 1062946280693907596) (lf 120960776315028) (lf 9445818464107209818288)) (node (lf 118208171532435) (lf 105015642742935) (lf 6510321741) (lf 3326241)) (node (lf 12819095707) (lf 117111747322053) (lf 59930430971941) (lf 3219847))) (node (node (node (lf 40133852209157) (lf 1409091) (lf 40133852209157) (lf 40133852209157)) (lf 8486322021408760414342) (lf 1827023) (lf 62129722662989)) (node (node (lf 7674638256168252833928) (lf 15301640271) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745452199) (lf 118761685827734) (lf 8523800631)) (node (lf 119307817394327) (lf 1564827) (lf 69825498701855) (lf 3277119)) (node (lf 123708011454623) (lf 98531217821735768159698950) (lf 1062977070777794724) (lf 13422362631))) (node (node (node (lf 110512261243017) (lf 13893025846) (lf 110512261243017) (lf 110512261243017)) (lf 101716705222823) (lf 123709085556881) (lf 62129856897071)) (node (node (lf 46730922074117) (lf 125359358771296) (lf 46730922074117) (lf 46730922074117)) (lf 132503030849705) (lf 53332287332377) (lf 3195139)) (node (lf 10671595675) (lf 106115691389089) (lf 436900846807679008) (lf 3244363)) (node (lf 6644097059) (lf 3837319128084159954952) (lf 1071984270166769830) (lf 92369177608216))))))
set_option maxRecDepth 524288 in
private def p2477327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134a568c4290a992b3e23686a4959b18e42ea4acb8c5a17e2564c89710ba19a415e829f0d212b1e08d8ac58aaa1372561c21f15830a8415d4abf8542082a55ec20d043e0894498801f01ea2aee0c0819a8aaf125c2ab84ce957302340f081a0956f1ef437d800a956b1eec3b54ab3858e1a7a558c10103a12abe03f8292955b047c0a947158f761c52555c53d0dd12aa6225854c930b0d2c4c24aa7889602624b0c96101492a963c28424954708bc1a44aa186360cea54fc46f07f9261e1a3834505c6261a54ec10102ad2a6e4c28a998236054254bc10d020e007a54ac3af09612a4e30783b1152217c42f6823f0cee24ba548c5ab0b5a24ba547c53d095d2a361f085f69517048c08f89349513085c4984a51875e2942543c46d07fd2a1625a86e9075219542ee4a8386561b3c2574a818aaa138a525c65d149529fe117827494fb049c372833894f70dcc53cc17f06c529de0f3898a94eb0f642f84a7386120be405c4a71899a0ff2493c2f1124e0292537c6750d7d29b62848a5a8e031c04535c71d014929a62d285ec94cf025c1604a65827605ca531c13501e5298624884ae94bf111c2ee4a5d8c5a175a52dc46d0b0129660a0834694af1b644464a558efe1092529c3e50a52137a528c5a50b89293e09d84de949b15d40a84a4b875e186c2e64a4980b209da523c5c90d9612c2522c4fb075e12d2521c13b068929061d484b48a07140c51fc06902ad243e36a890e947b18f42eb4a3b82760d3c1a24a39841a0caa51bc6310bad28d608084b0946704041954a3185d60e3a517c15b051528b631f86c2945714844da4795879217723c0c7950e1310943848780945308bc2f84a27812e0b0a512c3bf0a2212ea511c0690a1a054a510c3c70bb5287e35183f50cea0f5c3004a1d8c5211b41fe4a1b82760d1a50cc3e10c5e17f249cc6e31271285e318828c942b012c026833a9427182c11d827094230d24507c363037a0612506c23b0c2e09ca505c449085528260f6830f06a20e5a503c7210f6a1d7a502c0d901711c9e00581050df61ef439349fd8456088c00f49fb879212ea4cfc3c30c5e176a2c1c8330c0620b441384e513f6267c41883e10b0620e4241840f082e10ac1df83c1105e20d428286210ffa01fc40e458387c21394301882d0f8a18643138835103a17f41278583105e14143fe807f082e121405c856909b1160e26c83c30976160c207499f8c06209c3e284f909d61ff441789fd107218643138835103a0f0c4cf82290bb527f6275882f0c0620b441389fd106a188440e8827105a13ac41788330906139427c87fd00fe10641df842a940704dc05c4a0186360ce24ffc6550dd127f61e185d50cce10aa4fdc8370c1a20e430388350c2a207430189fa85ff0bfc05c49fb93f619a440f49fb8bae089c40f49f98222130203ac075078a10524fbc315060202e24fac0d905ba02e23bdc3bb0ef61ef43b346fd8dfa1dec21249f38da212842e249f1827626824f7c5a50b8d27b63df86fe93d70f9c31b83e293d3116c23086bc93cf0e942ee49e58c9619442e249e3892213424f0c3fb01820fd2018c28d051e0d3c01880cb0105277e36486f093bb078c0f2889c93b714844e049d98caa0afa4ebc29f1389275617e838f05c60a4a4e9c3c30ba9274633e869c939f0f8427149cd853e02e24e5c18101e527261508362938f1df421249bd82fe07220c6c17f031a26f405c49c582fe02e24e1c53d096927060f2816e937f0dec1a249bd85ee0aea4ddc4250e1f1c3c3c2498b86e2262a4dcc55b0de126de17b80b8936b11e42d1499f8c7a267a4d9c4830a42168a4d8c293040a0a524d7c53d0b0126b61b783449357093405c49a985420af24d3c307044e0a524d2c931107d268e12882908eeb1ed43ba49a187c2137a4cfc51f078625fc110801f133b0424260499b84920d1a4ccc01f132f0e941d38414932b24c444049938db2264618d8336931f109c457845b08ba0f54209498d926222124c5c37301712616126898493130b6c4c3c1bb017126161ba834093070bf412682929303116c22e841692ff0f0c2ed497d85fa02e24bdc6690616120c37986c292f318642e4497792ee0c0c18388a292ef2174188887292eb089c31e828e92e7147c08481728e971efc3a5497186a20c0c14548b39166007a4b7c5a50c0e17224b6c7eb11b202e24b5c49109d612c24b4c89f03e223fa4b3c52103e205d24b2c1c10309258e052842512c31c743df877c92bf0d0c1a381c3028d25762a384be92b718c42fc4959837a03c40a249578ab615f24aac5550dd9254e11d85ee92a319a418682c301a21b0a4a7c5490855253627c88ca91a3042425f46ab8c2a2342353c2eb0d561a9c138820d0bad252e052806d0e361ef438849498dc617bc366833a928f023416149458ef2250e052870f0e49250604680de927f0824131493d86160e5249dc1df03e602e249cc23b066d24de1d484b092371b8c48d49358016029437f89338f7e1c72382c00b0e0a1c0a498c31b065524be005892d884a1c0c495c7bb0efd24a6005870f0e19249e38d87bd0ea124961ad82be924707a40ed80b8924307ac1ca491f8c6a0944149491d8e3a1c7c38087050dfe1cbc00582330259246e11d85ef0d9a0cda48cc2410cfe17ba48bc4d10d9e0ce248ac4f10a162042489c3c30975) (ReplayFast.packedGroup 6 0x2d0e21e848e961b250424f8af306122ba637a83949283127c579853312822c341be8ae900a601443f8817502da13f428c80f514c21fba586c94115d201444a0849f0a9e2bcc57c8ae900a61fc43e884fd0db22ce40b785190fde1fec2ad8b249283127c2a78af3061201ec04683d581be10f42a641c38a66127c1ea854f03862c34185894100a22d0c5a4830b16792d260f3807d168f0d5c1c74b438a660f540e18b0d1282014424f8af91686262a5a2c1fb005a2a2a5a1c53307aa070c586849f0a9e0c2c4ea81e71663023459c819916622492586c9d510b620040808931041a12d41d486e90caa170c43786390bbd25061ea81c3093e2be42a78533061625045868b4306ae0e3c0ca8193168a1f443e08101166e24c25a2c30b093e2cea5a1c49f0a9e250418589d50a6618fc59e80550f820a3c5a0c101167f08345414b3d893e153c4ea8b391677153c57c8b270316076405c829f06c52ce629980f5032e2a0c59bc20d166b27fc1614b0d8616275459a898b0fa21f043e481011262083410b87f5096a19a431c8b0c966b18fc4c580550fa21f04147810115fb083449849418616079c4a04a578da6295a4eac4fd0a0a204a0e1c3d503862bf44ea885a9653085c43749d5893e14cc43686d90a9a1124221831b00fe20f41f48b2910d627544388615160e2b344374afd87aa070c028807b15d2127c579830b1391263e58684b48387127c57983d507d214cc0e1898f10b621b441e86d906362bf4594886a95532aa40cc4afd8a6621b436c831b093e14644ea88710c2a08ec583833b10de046c31c816f01ea24c41068afd0a992ca627e885f0d262ca2599c365137221d24c7c49f07aa070c579854f0616263c59980530fa21f240b780f5032e24c41068217058619a43fa4b33893e2bcc185854f12822ba44e4cad10a9e2c9c083818f021a272400f4b27964e2cc6224854c965b08341614ae9893e2be44c549d58c662ba24e2c31b1271263e24f83d50a9e2bcc185894102922be434983e90a66139428c89d5131e0e541c78167138a1f6c3e887ef06362ca624886e90da2193458f49c5893e153c4a089c50d5a2c9e57c854f0a9a112c0cc8b1b93ae0afa4e2c49f15f22b442a7854d087a110c4a089c507ce104a4e2c66b08961af40cc868b13892be6213854c93ab1b5c36c8882931f2be4592898b0ff61fc42ad87ee9283121c4a041c395e60524568854f062218fc1a88293052a26c4117805513aa0e3c1b28af90386264442d41c38c7e269c112898f003e041c0b681c301e202e4046819887ab127c379848316460c2c58d83d5165a0524579852116522be42d0807b0aaa2c9a596c30b0de60d5c5968b3103d60e443e2898a96630c2c3798398965f19ac35f4b2d83e60e62594c30b09061bcc0a48af30a422be42d085550b222c9e1ca8b2586ca1bc43fd898a8b23037c2258b2487ab127c3798b1b0616120c31f86c3164e0f5402884830de616444bdcadf15e916462c8898b07290f56379848306162c6c31f897b07aa004c57a43d5890618fc3618449093e0f545948412965704043fe43d5874a0f52594c3a715e92c9e22481f300fa037c592c08d0aa52c8e4338861129e207a590c36507292c7e248876b0da212bc21b85b7020619941dd8ab50f552c7610b89ee9637120c185845f15aa20b431f81eb07321684290835696330d441cc4b0f817a252a57bc10114c116f644b88910b7a10aa3b5c49109d612b22dec5bd108221dc1a9876b0c42227c42e8627114619a430184430ba91dae44b88910a66208c3b58b07161d1dae41188971122253c299889d0dd213f444f8af70202201407d810301ea0c6c36c888f0fa60fa429983290e2612b4248889b0a321dac117823b143222823b5c33b04e6046c02c81728e27129421b86d1077619343b487670ed61efc3de87bb0e261bec3d5800b0cca08cc138827305de01aa58ac00b086e1c341dd87650edd2bde57b8b14962f225c448842a962b225c4488931041a085c44f85dd088610aa589c89f162319743744b0f929e2272586c3a90bbd16f643b85330b7a208c57b885d16122274583889f1617089c51e4b09912e22444a74b0789fa1b6418d8b05126212d42e186e8960b0ca45808aab095a2c0e2db86d096031b2c25285c895ff04d426e4af7912e22445054ac98caa170629986e88b7b21dc56486030a6616f44028101126212d410685c10752227c3748aeb8caa177a2decac900fe180c42e8897112214cc24f86e90caa2bac57b889b092212b41d485bd113e176611385d895d721743ea88a10c1a181c4bb889f044e25d415e829f127d2b26301885d112e224427e84eb0a0a227444d880515d622843068607114625dc44f8483044e19a456486bc95fb110c22485d893570d141a1813713552bee31d85de95f31b4c36b890f11d2231440d88fd0c662bde5758ae895eb282c3614af383c607c42a74af1807e0462577c3650cea1bba576c1c301712ba628c83e115d21532487c6d3121d2bae29083e108562ba6221843d081d2b9e1f085f709c2255633a895495cb0ddc1ba80b895c70d9449c45ff80aa015c2ff4ae1908a253c40e46ab8d5618ac309885495bf0e941d3840e8d571aac4234add8f9218ac3f0497d861e25f256dc13b02e92b6603c80de95af01440b64ad588c2116c3604ad38922)) (q (ReplayFast.packedGroup 6 0x2be4568869316ca25dc18682fb108202e431581d7152e2c1c1b2889f12720cdc45288a1045e1bbc31686750bf12d9624f854f113a14cc28087d515f22ce45b288410c562c1c44f8669139a19a42a787d515a22c9e593808d16d30664161818113f92d9624f854f0a022ce45b24b678cd217625b2c54f0faa2be429986e90caa2d944e6c19503c2075c4e682be96cb1f5459380790a9a10f42c84af7811a16f6492819887ab229437c86ef0cea1aea144c6030c76070e583889e832f14cc2de81c307aa065c52b828910c2219c4008505129e2bda144c53305122d8457bcaf70ffa20e43e18825105620745b1c10113772a0c2578215041e1254249800b0dd21c3432c866113752d8628287fc95ef1ff441c8101150612d410683a90dd2195432e858d10690a265a1853305120c0c57b8b5b0a660c0c57b8b57893e0df257bc80d15ee1414080851514c2236a1bec30905f207ac05c898b02fe0d8c154894f0332006c009811685132cf40f5853305120d5c1cc838f0b1e0df457bc31b101a212c282810115ee24c446d821716ae23821bec1eb131602341be8505164720244a749db93fe0afa1bec533167206644ff8924851314cc24f837d0511163631e85de86fb116c22e88e5101a141408084af096a12441d486e911b6197428a88e10c7a103a144c1eb06fa16344c58921071e164c4a783a5074e2b7c144841086fb12141be458d83d616342c7839513160df603e8590832f2c8c52b819706120df429981c3029214841818b6105f2276c41084eb107220ec5a887c501712d4641885210ade15a440e8583106204e45a849db86fa14cc0e181490a42065c1818b6106120be41f488390f8a20843e18825103a02e4313883b0dd219744ed8831027215a45a8cb5109b50df629981c3029214840cb830306fa2d861f487e31156239443f884b0636189c374865d11c22d5c46d84eb13b52d5e22e845f09b6046c19d822f04762864471437d8386065c17c830906fa127c579853316ae2d6e3ee894e96af02e454b817f11860d8c15382ab0dd219745aac9e711790df6290849f15e60e0c1be89671316260622f845b0b41259e029805112cd065e0cb8981093e2bcc0e1838f072a0d442c9858516ae2084275849f12ea20e441d831b0a4215bc29986e90cba160c570883116aa20d25abc49f12ea14840a483e90a6620e441087c3104a2b8441d831b0c4e1ba432e883513b620c45aacb5109b6046c0b0833b082e08ec317883696a30f5c1f08837169308ec33e85f2967b1f743f3894e93b70c6c59e4981893e2bcc0cb89210b260e3c1a885850a42070c29989db09d62d244a7845d11ca21fc42588db06361ba432e88e109b605840ac898096930e941d388b70822058426d49db93b62d0e43d887f129d276e59c85210a660c6c5a1845d11ca212c47486270dd21974470898100b205844ed83a9081e18bc471823b0cfa09cc2f783290d9612ba4edc45d0ed6136c46d49818a42276c4c0811b0c5e0cec11d88e296870c6c50a852102920fa4299877b129e0e941cd83a715be2114208860302c21ba426d865d116e2cf63b58a6102062d523bdc8c3129d065e290849f15e61dec0cb8b2d002a014c0068051023205ba596c49f12ea262a0cbc549032e2c563ee87e70855065e24f819689c30f8427041978ef614845798533131621fc18d89410dd203d40cb8655165a0caa4bac4270aa525061b2845f08b621fc2d0831b06720e0408d81708ef72bcc242807b0b210f562de81c307d214cc4a089d507aa217c432885b10e620040808931095e12d4249802d0dd2170c32c86610ef610921eac9d50a660f5436386d91006040425743d5893e2be42a783e90a662cc41ea8b4303b225d418182f9162a02e24bacb3107aa0fa42998b3d12ea2c5259ecb3116792d0e5988b4306060d5c5a94b1593aa1f6c3f887f90f821f240808627150612bc25a802d041e12543e8831b142a2c1c58a8aaa96872cc41ea8533071e0d5c59e897580a201543f887f90fa225d43fa8619160d0f5624f854f03ce0c240468b4907a92cc64ea849f15f214cc1b28b0d1316011c3f287db0fe21fe43e887c10ff60c6c19b833902022a0c25a86ef005a07ec37486950d0226bc0e78a8a961b127c2a781e706122cc24a0c49f0a9e16f40e183e90a66052457989410f96217c42d886d10e61b6418d84fd161a2d0c1758b5116b620f418b862716ae0b5c583886b06c621bc28c8b33031e0cec13a8b5f82362d7602c816e96b70d445a9c6f507252d46175853310da1b6427e885f0f9605241f4830f107a189c5ab8b0710d621bc5998271041a0ca45424b438a6621b443986d906362c3424f8b50966708bc11d8a1910e12c361b28b33066e21ac43a822f0dde1ba433e865d10e228644374941893e16f45798af915a2153c0e18941161a2d4c18182f916861b643e88b589687127c57c8ad10a9e2d6c27e8b4300a22d625adc7f116b12d0e175849f15f22d0c0a483e90a662d6c02980470fb6015c3f887f90fa21f245ab87ef0a3205bc20880f514812d6e24f8af915a2153c5acca9701712d5e3138a6116ae0ca413b4b578c4e2c1c18d876b14c22aac0138b5581f60ca43894a9782fe0d8c15082a9152e06625a9c5bd0386127c4a08b5195e62ba25a7c2ed05de2d361b68a07940e02925a5c7b50e41) (ReplayFast.packedGroup 6 0x83c24a8493125d1a5e31286d9063628544a082ed05de1a5c3768b2d8ac615844b1492d863628541b2898b06721bbc37880bb0d0206c405287250e3e1d943dd87850e5e10942498561095e03ec097477b8ef60c0c17585bd0db20c6c0a48533125a118422f845108ba22ac472884b0c4a250446d851709b6046c19d8b0d845e08ec57bc60111c5250636c831b142a12443b58a61076203ec194827704e2019c1f6823709a604ac48ec91d014924b618482f90606127c5798533159202e44c5817f152e0d8c1d2801d074e230c153868f04b61ba432e88bd15ee177a3bdc6d9167216f424f8af30a661dec23088af016e117447288e90dd2195432e88e1125a0d44425894116d20644049836305420ab412d8b6515ef180432349418db21ba431288ab08a20c6c50a814906ca250419c83370dde1bc428b82370d2a06c446d876b025213341d883fd123a019c052492d871e0e642c789408ef71b6459c85bd0636285424f8af30a662b2457b8921071e1dec2c9858f0b0a0d44312894f108a2314374865d117a24b40c88363055a279a496c6610cb222b41d3839b0a66127c0cc82bf058605fc14f820d01722a0c2c8810301f601640b0827304ee136c1198697116e002c376856112592bde57b898a8b7b16f43eec7dd0fce253c3e245bd893e2bcc18586f3072a0d9436c85330b7a2cb441d84890dde1ba433a86550d7d16f624f8af306161bcc2998b3913fe0c2c1ca85bd011a262c230845b0d7d2aa609f8891112e253c41149618a021f54448820d150603d40cc818113fa227c30f83af0e1f2c04256413f832e14cc09f885b0e1e2c34436885b1002040425a83a90db224c4106886312c221bc54786e90caa177c248886b09261254365849f0a5221d4554883d00d2288c598811b10e62874558c3d709bd2aa630183ab10ca217c3e5863b0c6221cc4388a930cfa17bc1f686ef0662054a387cb0d10da14cc431896110de0c6c36c886510be1f2c42e88750dd21c3c1758aa910e618942368a5b0cc219642bd86a30352156433a867d0dd61a042128871066e1df411787bf0c0217e438e83d70c6202941fe806710792aa624f8af30a9e21b429987cd15f20c444fb883d02fe2cc407a8aa88e1f21b42998b0d10ea1ba424f885d15e60524431896110de0c6c36c87cd10ca217c57c8add107a2ac437a8873072a11b452d86610cb2262c2bd81a9017615640e884250e1e1cfa558c8630c5614cc586886d0db227243748655093e05244b0886f06361a4c59880fb06522d4c55888710c5a1752558cab112712d4e221854c939312443b5855b13912cc6315865512c221bc36c886510be1f2c4988a8f096a083410a820f0d96125424983a90756002c2ef870d0c5a1d944388785047617bc325842495bb0d441cc838f0dea0d944c5863b066e01e411782928327079c0c98b3a827f295c09f47378e6e02922b3ca83095e085410784950926002c2b3870d0eca1e7a558c36906ce2daa39cc0fb0dd2196419484250efe1df43dd87bf0e061ce40058ab10466019c13949c98af60fac26749618c3e2c1a09fc197161a04fc24f8af90a9e14cc4b0830b060627242948b3106ae2b7402980570fe21f843e087f9020211b4530857b0fde155426d4add86120be418580b903b22d4a56bc11b14452726181830b05d62c344e4805500ae1fc43f087f915ba11b435186750c021fdc33e87fa9393127c579830905f2153c57c8ad115ae2d624b0c197161a04fc24f89610a52272402980570fe21f040808a8f09222dd626f87ee9393127c2a78b3915a22b5c59d81e7011a0e3c0cc83570a9a06045618449144e089400f4961827e065c58689c912c21f42586c50109fa233250fc233040525864e4853312c20d443f88a1f0fea127c579854f1672014c028816f0a461f2456e831b0dd219545868ae900ae01541b289390ff61fdc5b9c6ef0cea1802586c4c50fc20c6c24f81490a9e2b4429986930ff62c3431687f712720da41b3854d144e083454180fb16d52c3626287e100ae0154006831b093e2c341b4836716ca083454180fb16d617f43fb4b6b942a08ec19d8a0d04e2019c09782f30e621ed43aa4b65944e0f442ef4b0d80ae015449c86ef0fee19d42fd49c9893e153c59c8af315a22b5c4e4808d0a9a066421e81810b2201bc224801f05420afa56bc49f15f22c344c54a1f960e188430f884692c3127c2a78b3906362bcc57c838f06ca0dcc1b88b0d067202e408d8ad6827f065c29987d3111e22543ea8877112622742808a1f100a04045228931151e12d444f820d0d96124424983a907560ec4374889b0caa177c301813f05d6258442080691446083c54e8275039e2c9e11b8a8a92c3180c36c8895111e1f4c4bb863114b6196445081cd039e109448c8960827f127c2a78af915a22ce416182bd011a0644049829f0542007c05c813f01e5287e44e85330a021b6418d8895111e1f4c24f854f15f22b445b288a30c4a11b452d8b070af6072c44f8b2705d61a9435186590cc22dac42088a50ab219f4375842511420cdc3bf822f04661eec50f87030f460ec45b8c00b0b622dbe24a86d096db02940e887378e361ef439b4b6b8cea1f5417b830501722a5c1b288a5066e19f4117895b11412c9e24f854f0faa2b4459c8ac9164d2d9624f854f113a14cc36c831b0faa))) (q (q (ReplayFast.packedGroup 6 0x64c42e881f10ce21844a7837d0a9e26fc3f9883d06221bd24dfc86710c2253c2a7837d0dea1f34433838913ee04dc4df454f86de219c3e688611616200428281010a9e20f44a785331002273410b886f041a040428288670f9a2184432885f0f96127c2a6842d088611242ef8a6110d62cc425786c70dd2196432588730c7218b443a8a0b8a520f9437689758aaa13622a7c34b071e072c0f381d9153602e21bec36f10ce153c1be883d06960c3c17e839303b22c121bec54f06fa219c430894f0fe714cc40089cd042e21bc10681010a0a219c3e6886110ca217c3e5849f0a9a10b422184490bbe29844358b310dd2196443989f70c7218b40a18a528a9f14cc1b7837d1002219c430849f07220e541a581eb107a2734106821710de282c2a684430bb90df61b7849f15e60d341c94193827e064c2a7837c8aa7050c1a2454f893e2c8c3f9830b0606154c216849f12ea153c29987c3104a20ac41c8ae10ffa14140808a928fe7127c59182f915e60c241b78975069a1fcc05c813716730d341a24b358892112c15f4b239616127c29985530892112c161820d0ffa273628289cc9617127c5798a49869a237e1b7838e8fe70054029800d00a204640b6437d9046064e09f81930fe614cc0f588df06160c0c1b782eb06fa2394425893b0c4e22ac3f1845d08a2117c299834d0726163c37486610cb2292459884eb11b62b4609d84da949303d41948585949205da1becb5b11be0df41a68b5686fb07ac46f82f906120dbc24f83930b1e161458280af15a20df2582c0b915eb014c02a834095a304dc0e4818f02e1237e0f5853306de24841c786f306960d3446f893b88a21f8c45588e5101a212c2828b6291bf14cc591850502022a0c106893b11bd2aa63308b30927706441068363129e2b84158892d842e2d5246fc53316691fce5848192854f27f444f4193827e24b449d819315520be4184849f15f202e40ec8ae506062b44299817f14f62a5c50582a7055227542a68199085a110c07a85dd1622214c3f988bb11be2a4e54986e8832724b409f819315530154029836f0691064e4968193027d2a4e32c8b30927724b449d813e94df04040a8493b8a66127c1b7854d089224ec02980550fe21fe41a084fd06160d345138b410f8127360808a829277127c2a6844b0892110c57c853303260c2c18182f90612240c42b80b909fa07640bf8a7b03320a9c07a85dd1506065e10b89088327127c1b7854d089214cc513820d03260e3c1a5834d13aa065c07a8a82832f064c2a6844b08920afc5138207087a2b4459d8b69032e08b2496c49f027e1f5445286d31276227444a888f0fa62be456885330dd2195432e86610cb2227c49689cd0a9a110c225896103160d8c15385dc92c30bac27e86e90cba227c32c86610caa1f5444a888f0fa625844498b0b1082189c59880f50652066413b818100b227f402282c113cf0a8400f496185d61a4c27e8895111e1f4c312846d12c215ec35182c10bbe157c2ac867d0d020a7c21288a10efa18c43df83190e3a02ec05249cd86ca0de41bd86f10dde02e42af85590d0202ec4b1492d92762274299849f0faa13f4374865d113e195457c8ad1167215342258a2716d208344964197832e0b0a49dc13f114a1b4c37c88a3113a13f43ea849f15f214cc37486551276224c4e68977061a0bec42080b906f605fc2a6836308860a9c2ee889f0c42085c54183271609273624f8af915a2153421e844b15ea1afc15f863305c21a4249dc89d09fa2294369813f11461f5424f8af915a214cc4e4889b127625dc18682fb0172050c1bd834506b2075c54b493b913a14cc27e86e90caa1f5424f8af90a9a112c513820d12c224b654189cd020220122c8c6690bbd065e01a8590827f065c40f819710ce21844a7813e8ef7002c38687650f0a1e9c21285b109261b422dec31b06ca262c4968339066e1bbc05d810105a22a0c5a284b48b271bcc1ca836513161bbc2448a6e832f04fc3bd85330b26065c09f8aa90b7a127c4ba8b610ffa20a43e28101150612d410683a9075e1ba441a86550bbe2a4c41c830b13ce0af414f893a952714cc0808a83041a12d41d483af106a19542ef8603075612bc24984950d9600b441588250f86127c4ba831b0db21964598842515c21dfc3be86310f761efc41b87030eb62464549800b07da08fc54e8153066e17bc0d2867d06d9279e379863b0fbb0d5c1cc45bd8b7a0c6c36c85330a0228543ee845f08ba20340808a83095e12d41068491092a124c1d483af0dd2236c47086550bbe279c5a1c11b09c5279e1d788e1075622ac22885010db2288c0a9884b07da18ec31888e51526238a3eec5010a66253c4048101126212d410683af0dd222f432a89e68b2704fc2c9877b968620822c9c13f032e164c28088290a0216f646388a9129d164e09f81970b26231c454894f1051164e554813f032e1f742de877b107220ec31285330db220ac412849f12ea0c6c50a8af302921ba432c86610b260bac18182f90612207405c8697166220c407a83290a2e04e45ae82768b2714cc0a486d9093e25d4412882b0dd21964330892d0cba20d432a882715e60e541c785930b1e16141a8881d0d2e20c45a98b59057e0b0c14f89fd0172060c09a81c896a72d4c5acc44b0aa52d4e06f816109b92cc654184af042a) (ReplayFast.packedGroup 6 0x208a54dc14106892a5e0e3854f14e1071e1be854f038d2a4e04685e914e306840ce803f0302045a4a7c02d0df7002c10e86fb0f7a1d020c9c19310461f5444b889113ba07840eb853d01720a7c215809713b5064e0c98822837f13f444e87d5112e0de41bd86f7129e02e20c9c1930faa225c448813f037e22744a0854f033a05fc215843f0dee294a2f3c6190b1b171c2b3c6cd065506fe0c988a30faa225c448813f0a7a25040e18b1283271f5444b8891027e279c411418d904621dc0c988050202225c448813f093e06fc2f3854f031a03640e58891112e1f542a781010a0a1b6454e8151126208342b388a314e20b0414f89230632227429e8581096a11b41d48b111126163444f4a7181b21f5444b889105560d8c0db80b903860bdc44f82171081159e0918127004a072c080831b0faa225c44a888f0fa60c1c17d88411246018c1078269113a2a2c19b853d0afa0d9c2b3418d8faa225c44881a1033a05fc0c08117007e0104498818d05820a7c05c842b01ba113a0c6c7d5112e224415581c3113e085c420830503191ce644b87d5142e228c44a888f0fa614f437486550cb219841608b31053e210418280b88bcf201408087d5112e224409f849f126208341be86550a9e0aec0e3829f12460d76555889c838f1ecc0d0819d0302045c2158033087e037a0dfc80502021f5444b8891027e127c1ae82db037e02e404680d9060a06840ce884106b6060408b8931007e071a1aec80506ca040418d86d9112a223c3e98a7d066e0ce44988123023e083445286ef0de20d7429e82d686bb1ba432a835d05790b5e16881fb0a7215042b287990f2e1eec3df87030e8a1df40058425042a1a0c122419390ee064c44888970faa179c2a7873913ba03640eb853d0172285c17b82d7114621041b1862703022c1c44f86e913fa19541604739912e1f542f38891152e285c451813f0342067407a8361114a1bdc2158a71113a14f44b08739088a0b02538c89712620834160843f14a7168c2cf85170ad9285e18682fb0171279e3d7894093af046c117833a937f002c2d8870d0eca1e9a4a7c4e50a02168c24288928bcf1f5444b85e713ba07840eb853d01720a7c1b1818913b525064a0854f163606724a0c08d15720afc083810d13cd179e18d87d5112e224409f89410fe608342f3832a92831f54448813f0f611fce2a787b3833a275c15d47b1811a2ae407a8107021a24c400f820d15811ebe335842a8e73083449885e781ea1fca1beca270855064e0c98877027e0b6c3ea8897112206fc05c808d01b20c1455c819d108203d41ad8931041a071e10b82c1113e070e336842a837f06ec0df854f033905960468ab90912168c0b280de832721dc0c981c303ca1be20e1c37d10ee064c37c836510ee1b6409f88a50dee070c2808893038e10762aa86f083871bdc34988a50ade052418d86d9112a223c3e9813f066e0ce437886ef0dd2046c2aa81b105a2192c0e381c3108224e411986890f621ecc3dd87b50e061cbc3cd83d50aca04bc20e80fb16610f5653081290206002a1bec8770a7a277444e85410a72064c1b2831b0db22254447813f066e0ce4117811b114a1bdc37886ef0d26155433a82d1038e224c0e18841127218ac450826b0c9619444f98acb113d09ae21286890efa1efc3d741c78a42120c2cd41c38386145c26e41c38cea08bc3ea88971122226c1f184910da2179c45086350bf5064e4a781c710820d9418d86d90326072c4ee81e509fa229437489390dde160445086950386228a0c9c94f038e21041b2814906361b6444a888f027e0f541be83370672229437885550b3a148428b8893113618ac0c9826b12810f564a781c710820d9418d86d9112a223c3e9889d09fa24e419b88a1045e229437886ef0ab2156c2af86e91136192c0e188a30cc2189c34a865d1662160444f81030e72286444941c3913a1ba432a86d907aa180c31681c2929f0d9436c813f0a7a22744ee894f06fb13941be859c929f14f44ee889d038e21041b2831b0db204fc19b8339114a1bc42aa859d0b3e148428b84631126226c31584cd03260fd413484ab12611d560468ab90bd20a2607a8afc838f04fc0e382890ade253a144c9bf06ca1b643ea8897113a13f414481cb03c206ec2c080b908c6229417386ef0dd2195434a86bf11450a261b286d90636227419b822f137e071c3ea8891027e127c55e85e9012e023404982891146229437886ef0ab61ba433e889b0caa1974450889f0c6228645b2428986ca1b6418d889d066e08bc3ea8897027e0a24147816300fe066c245817f0d820b9c05c45e9833a0d6c15d41c7937e0d940e3831b0db21f5444883370672046c2f4820d043e0894498801f01ea272a2f4c22f09fa09940a486d905160a3402c807f0c060a244498b071146227c2368a5b142e15ec1fe81a9114217a448c85eb0d46030c17881d10eaa1ed439e49bf827e14f40e3894f93ba22741b286d9112e22444a7837d8aaa0df24a7c59d02ce1fce0d0854f812e10aa0e3c9dd113a1f5444b8891027e153c272850109d616742d188931136071c242807f017205d40bb82e3026a0434145821f003d153e4ee889d06ca0c6c36c87d511220cdc19c8abd045e0a2c146805900fe180c449819306fb1bc445241938aaa16742cf851708c629c444d413f827e)) (q (ReplayFast.packedGroup 6 0xb1414f82bd0caa19bc39286b10c06176a392c6750cfa0ba412788be8d631a7c34e85e9818e249a2d7c02f031a04fc24f8161071e17a42d783568bd3127c43d8803110a071c08085e88b5f127c1ea801b002622e440481170a7a06840cd89cd011a05fc10680b9053e0af432a8aaa87ab2af40e342b98caa1ebc55588b882c32a4c4c5402f831a04fc0b0802f149221fa043c59b11b900be18d86d911561f8c22888af08b6117c358859f0b361bcc27285210a2e23a447288c711b612440e186d10e4a212c1ea836506ce0e3c0b381a10336021c0498181003e0a8401782b9057a08344fe8a4b11c10ae631286d90caa0ae4374820b0a7215041178a2b067611c409485af014900be081821500c20ec401743d59096124418d86d90da2239445587e308ba11442308337067224e437886ef045e08cc47185610cf217ec32485b30b621e9c3d187650f761c343bf83d50f63150421247258db2117c22d86b10b3613942cf86f311ca1484463862511d2145c46d831b115e0d4455e838f06ca0cdc19c86f10dde08bc266867d051a0a2c471863100b223841d783fa8d630c6c36c88dd0d621c941a8884b15d211742308365066e24e43aac22f15ed1c9637a83988d6313f436c853d06361174457845f0d62212c4c488e10cd227a431c862d118e238c47489c9127208ec46d836506760e3c08d84db02ce06840cd80930302007c4fe89a88d631b6429e831b115e0d4455e838f06ca0cdc117828d0c0618ec58388e082c30634524816082cb19f43774161831a04fc0b28395071e0d4435886f302c1153e11d827284bf0e8c36841c386d20ce40d886f082c3295c0e189410026007443d88c5108a153c39c893101ea066c0bf80b9053e0af411685b30e4a139428084eb115222dc12f89a10c5e05844cb425f84be1a3417447258636230c422892d06d20b14313893101f6040c07a88ad0fb20e6c0a486430dd2198432c87250e2612b43658493084a1dfc3c287bb0eca1c0c3a7800b0536287a392c31b108a230c456839b002610a40a483e90d2e123404288b70a2e166c0b7855502361bb43aa833a8c8714e42a086e7094628ac39286d08a9f023455c82890585070e3d884e50a0213ac3f987b310f621f4441854f0342058c0ac84dd0856070c4d08587088a190c20c47b38a02139432a8a5706362694214839b0fb222b446188c5108a22a433786270dd214e42a084a9126208343d982b106c605fc05c82c5125a0da451584630b362b7c2aa862f0dda19f445f49618c42189c48447f392c210fc24288a908551ec632a8a570f621fcc4f386e88fe7195443d888b107e153c3f986270342083407a81c3065627fc44349e78a8214e432a831b142a26941cd88ad11862314422862713ce03d408180fb0652128c0d0819b0da20ac40bf80b9058a24b41b48a2b0e4b16bc05282ef018209da2d7c7250e3e1d943dd87850e0610942d7800a93cf189c4d288c5115a0e9c1cd831b142a1954498820d042a083c3d982b106c605fc05c82c5125a0da4515846313ce166c2aa856d0dda19d4174822f0676046c26f49e7915a0e6c2908517115222dc24889e712d528ae34e86a50cf20bbc4b149e788e20fac05284d30e3e04a438249a58a9e1fcc14481a0931b03d449847b18caa295c55c896101ea059c0ac8463087e161c215887b0dd2150429c831b0f6224c41cd83a7115a230c4628845041e085c26d8627116e1a74248867d0cf21b4421285b10efe1eec3d149898a7a18845834961811a2ae40b180de8d6306340b2838f06a20e540a4813f14ae1bd44f383a50026007445c887b118a211429e831b0dd219543588739037e03d407d819b02fe02e414f82bd045a24b41b48961159a22a24b0c2c509fa0e9c34989c90c562dac45f868b0c5a17da496c3370dde1d56117867505d11ce6106892c8d63023455c82c301ea17a610681be89af0ebc2e64165827e05940c642a78dd212ac2e6419382ce16720b2c98b011a2ae42f4819d01ea041c10689250caa064c0df82a709ae1bcc0b244d7811a17a426b808d0bd208343aa832b10f6222c36689fd0c4e171c44344d7841a2692153c20d131906fe29e84fd1505064e1a88ad9044e0e64358843f0cdd063641181bf032606343ea8897054e0df406c87390372261c1a4827f06b10df606c8988854f064c0df80d9031a1f5444b81d701720de416c834302ba0d220dfc823112206340df8897027e1f540c9854f033a05fc50b82a706fa227439c86f709ad1ce605c82f705b2179e1ac834289af0c1406e83590b3e168c2b684d706890a9e44b87d5032604fc448854f033a05fc50b88a30856060417583610dee0df444e8a2b112618945298463087e1a94533865d054d0df6452813f1122225c3ea81930a9e06741b0817f142e228c21581a101ea14f427e8961150611141068a66837f208c0c982db06ca06343ea8897027e0dec4528a1701721b4c0df86f7019e03740d080f50de215542cf889d0a7a2cfc39c41939596064c4028823158204043ea889711220df429e889d12460a7c1b1842b0312060415d82bf13fa083432a866b113e179c45149ff8d9a171a1bec193100a208c44b8891139a08344ff837c95972b040dd8193100a208c0c687d5112e0de405c8923019a227429e8b3713992b060c987d5112e224409f849f152e) (q (ReplayFast.packedGroup 6 0x20ec36987fd020220ac41287c3065a0b5c4d2883885af1ff4080882b104a1f0c413849f0de620cc29e8a8f037e2aac25a8491041a085c32a8437075220c439c8834838702440178b61005e1dfc048818d10421f0c412882b0ffa0c6c080893103860d5c40e838f042a083c1b2898b066e0ce405d8b2683870c6c017883b0386063404887fd05ae20e40808931041a20ac41287c307aa1ba425784b51622195433086590922124c1d488350b7a10942ef83950efa18c437a87bf106e15bc3cb867d0aca1bb21eac2650636070c0808931105620943e1853d0dce20cc1ea83670b06180c30686250c3220dc41488350b2620c428a87a88b27049c4b5815102a600b4587458386ce099418d882b104a1f0c39286b1106a19d433c867d0dd61ec441b877d0c621efc38e80a50b5e20a42528a8d10611296248812709a10b5e0808931041a0c6c41d81c30b26207416b86e9096a19541d485c315f620d216bc31b105620943e1853d10661bcc16b839481230634524802f031a04fc3bf874f094a208427584fd0a02052418d87c3104a20ac41488331062160c0b0883903861ebc40e8b510122040c07d84a90dd2198432c865d06521dec41a83670e0208bc11d8a19106d024618d81c3104e24c410686ff0dd2195416182bd053e02e4048842a894b1dfc0a488210f862094415831b0386129441c87af103a189c386810301f6190c37483290cc2196432e877b0e060d9c36884ad0e261a5c380823b046626fa321c627105620943e180fb02060c6c194864305da08dc138470d8c4e0c6c0e1882b104a1f0c15c8931106626ec37fc20f042a0c6c41588250f8614e42a086e712560d9c51584630dfe002c38686790cfa2472386c6ed0d3e1554133859b0676145c09488308dff1c3437f87650f7e1e1438e87b1014a19e4177869e92570c6c37789390cf224764a0892b0f611ebe18d8351071e0d944c58337067201e4117811b05160a240b644a58636070c41588250f86052449d881d0b26040c07d891d072a12943798832894b03ec08186930636070c41588250f86052429e8aab131220d41948997094a180c30a862b106e20a43d788310ab62c7c32586ec8f5f14643d4ca1913ae2b9a252c3670d2620ac3e184a50f5e1bac2be857b0866031433280a512661ea23d7c4a5106a20ac41287c30dda1ebc2ad8559106e20c43168701045e08cc50c85fd001620a41eb870d0dfe1d943df87850e3a1094052843713c11c0619d827104e604bc05f87310c9f2d2c05244a5906a20ac41287c30c96193c32686ed0f5e1b442ad8837094a20c431689a9045e08cc50c85fd001620a41eb86ff07f6019c38049a98676080c097800b13da1cb24cbc6f10dde0cdc19c89390ab6192c11b812f0d121ccc3b287b8923b0d944c58337067202ec11b891c8b2720ac41287c31262083410b88350cd2164c419853d15562a3c25a86cb075210dc2ef8b310c0618b43258953106d24ee18d835107320e3c3798365131620cc56e833700f214f441a822f160e180c149477f8db220823a7c02f10751c0e3658493084a1dfc3c287bb0eca1c0c3a7800b0466080c166829a8f5f08ec2f985ef04e61b2c25683ed0e251dee19b893904661dea15cc53d1375058637989b2805f00bc15c880d0202141445587e308a20584196818d027e0dbc1ca838f0696212c47486d30f5e237437988e51276189c4cb86e712591ebe3d781be934b189c4cb892d0cb21b9c554492d8dde1a7c176892c932f040433c86810cfa265c3dd877f0f6212d4374843716611ec629c87b0932f0404381874512821b3c18f831d146a002c123805d005a09ca4a0c7a30e060cac10a820f042e2dc2496c6ed0d3e06cc17787b3940e0daa39ccb310bbe192c31c862d14151c8601f811685730584196802f031a04fc24f836f152e0e541c7801b00261f6445688090696045c2828101108a06840cd808d02fe02e41b082c5118a1b4c15c86f31186189c39c86ef0dda06cc1b5875f0f6a1c84052806305de2a7406286a28e7319d433e82e904b222fa15cc8b90dea06fc15c873882c300bc0c6813f02c2117c22d84510fc622ac43f880d0db20c6c282810112621ebc46e859f0de623a40e187b306ae24ec1c782d786ca29f419b83390de21bbc08f82d68f67058443f86d9063600bc4068505031a04fc08088ab08a224c43d788dd08be116c2cf88e903861bcc472859b041a1174457849f04ca0f541b283670f66024c49682b10542007c0c0819b01da138c46d8525092225ac51e86d10b762382496c8af101a21fc22e845f06c606044ac801f09c6082c46d822f0fe7049c19d47b384ca23943f18451084e06740d082c3030219543378117006601043d986b10cfa238c31885da8f67117422d86030c4a104c46347af841a1174457845f151e124455588db0caa0af416182a10126007c0c0819b01da138a3d3c24f05d11c964f986cb0b7628d22d7c62508e2019435280c315390f56080831b142a0cdc19c86ef0de229f40fd811f05a219f412282d70e8612d43df802d038f1bfc00541618b5e00bc0c6813f093e05841ca838f0de60d5c52b83d510f6071c5388225043e0ab400f818106c50f5618d8265093e04fc0c6802f02c228541ea83a50852006c00988ad1012231446181170202070c0d0819b126202340bf820d0172) (ReplayFast.packedGroup 6 0x175a5b5ca79160e258a432c8650f96217c4b14b6981ea24da5b2cb13125d25ee19b897b06712d8e02e821904ed2d8613b81fb04e92d7604b844e8cf719ec34f4b5b8cbe195c2e18aa5125212545acc0f909611efe46c87be96af239400e80130036007a4f1c6d713c52d56175839496a7085c1954b5186d20d9c5354b4b842e16325a2c2110b8d2d060e68b3f835e05424fec6a513fa11cc5354b3b84e2009413a4b3780d209ca598c5350af910be218842f09692c9e22984570afd2c8e21b84b4963f0bb4034846d04ea0b443514b1b80ba00b413b4b13895e10d42584b0f8de22c2e5828564960f0e841ce84b0960b124c29584ae95f7124c29a85590a612bde38d8a6b0ece071c24a84af096210d41dd4737834e06a437841d58e6e0752579c45908ae1bb212fc3a104bd27f6352869f08d227f2574c6810ddd2b864258ae095cf197c52a4ae18026007400d878495bf155456ec67d0db61bb256cc1bd03392b3607781169597195c2d385c69583124c29a84ae87030d1c1c08348957b19e432b869e95530f045664a9d878218bc2ea47bf80261efa54bc1cd02a12a4e1cc839306ee29ca548c22f1517046c1a449978026265a53cc04b0092054a538c3d70cea17da531c5a50c16171a52dc11b02a5294e43f801d0026006c3d242e385c60972525c5f70bfa2926172856c947b0ea42e44a1d81f6040c4974a0b875e1722503c46f08ca27a24fec6790ef527d61eb83f493731b744dc41658db605924f9c70b0ee60f724f7c6e30476182c2d285f093db188c4f5c3af148d27a62ac855f12c5279e03181cf02ad2726034862904ed271e0ab815100c61c0a4dfc05d04e5269e00989a69377125425749ab88d2258a4d4c55507ae136a4d3c01b003a1e0a4d2c0691439265e00e801b0f211efe00e87be92f708dc4bd49898f3615924c1c127113525ee119870292b311544a283de929b176c2eb844507a1252e05483169283023415d477d87361df449a493f86de0d341c78a73026e0d1249dc30306a20e3a499c3cf008619bc161492b86161bcc1ca491d91ba142c40649198a96006a45ec8bd11b92316463850711b9230e3d484f90f3922fe40d850b120922f627888da91730d6c1c182be916f22dc4a6880a916f13d428688109167142c283880a915f042453148ad863a0c7c38248a991222cd415f8447098522462248445098521ee369890f04ae1e32430c3cf0bb921160bf837b06c501c603880de904f0be418487ea901315642ad8aa50e121c7c49485a90da11fae4c58a7901711f6640e821710691f1646c82a100261efe00d87a08f7b0e942614741853e0a8421580b8813300f404c421d956e1c143a08a550cc608723ddc2bf057619a400e801304591ed644b8013112e0a8400d87a28f63141c52d44a58dca129200fc7f9003d1ebe3f887ae8f531f043d447a58fa21e923d1c7d50f451e863f588b28f3b1fbc3d047938fee1e723c8c7c50f251e3e3fa87908f1b1fec3c747858f921e323c1c7cd0f091dfe3f087828d1b1174346477d8fca1df23b2c0470ec90e9e02b83a687371f6c1cd459380aa164a1f2c45d07c90f8e22e83e285af117416b442b8fce1dfa1efc45507bd0f7622a83dc87b711541ed43df873e0f7a1eec39f07b90f6e1cf83da803b00742154013802610aa00dc01b0855007e461801e8f5f22e400f47a99012007a3d2c87b003d1e8e448801e8f4322dc00f479d917e007a3c9c827003d1e4645e801e8f1f231400f478d908a007a3c2c861003d1e0e454801e8eff22bc00f477d915a007a3b2c7d9003d0e9e1d3801e87370e6c00f44298852007a1d2c3a5003d1d8e3b287628eb31d943ac47498eca1d2239fc7650e7d1cce3b287328e2f1d9438b44258f3a1092052c79d0149002e3ce800a8eef1e743bb47078f6a1c1a3b6c7b50ed91ce63dd8738893b1eec24e47458f761d12397c7bb0e5d1cae3dd872a8ee71eec3b947258f7e1c923bdc7bf138d071e3df81c68ed31efc3c9474f8f7e1da2394c7bf0e511c6e3de871a8b631e942d847398f4616c2392c7a10b6112763c6849c8e471e4424e471f8f1e1272212c7830849029639180a48e371c6c052470b8e3e0292005c70b00151c1e383800a8e3b18bc5734713869e26aa386cad512f51c0e0258a8a84d71164135470187462a4237fc4eb14c11ac6024894a894b13b425246978a0a2a72348c6e31231176631885d882c307c40b040758a3e01d2347c60713dd1a361d389ea8d1318ec4d346438696260a123c04d048d090e0268242825b012c0964245809a091224ec3a1093916c61d185b088ef114c23b43bb873a0eea2dec4590d11159622b8564877b0e741de43b9873a0ee2036c04900d901ae024806a87bf013c1ef43dd809e0f721edc04f07b511d622984748263012c098412f809604ba2d7c46113e90f461d283d0810b0144042408180a20202041c0510105123622d848c8917116c245448f88b6123a0a3c053028d051602981448b270b7c49f426180aa098212ec05504b9096e02a825a84c70154131456b88be15aa1e9c3a507a5160e230868c8adb118434743e788be15b21f2c3a707cd0f8e1d383e287ab118434842d7874e0f920e1c05312b1021e22f845b010d063633e80918b4a17ba017c02f105a00bc0488b61038606341b7838f06960e54048802f103a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8c11d833a985b0d4403c816c88af097c22b4a2b8dbe28aa5e3c06318312efe1d08bc692670f2c4994b9b80ca30b25bbc39f177d202622e84610bf5115e22b8808925b2bcc4964af7960e2bda515caf3173513ee5bb8a2a896712cc27d4bc78d962f1a61ccb2718712ebe3088bae926700f44994c0f8092303a616c509153d2fc61ce8c78940f115c50349ab88b22fc2229c4531355245e3728916926b013449a4b2d88ae2cb258fc629163d2d062858b408efb1d943be49e988ae27a25dfc457177d09261a58248963b184458e4bb78c5a30b255bc39d156d2e861d08bb6905720ac5d0498798e6261a644c51913e131363188c4c985f0d2c6444bef8c5e30ba528c4ff17dd18263048a509553199c55449e389d6278a4acc04f12b121ee43d8a56934f219c4d345f580aa17d204cc44701311a3602b868c87cb015c1f242d780ae0b5a652c1a10336024c0c0878c992f23a40098c969947082412e4c0f80c601746074a0b8b4a1824505408581a60212650c0d70101327e1e184c0993b11b430783f499370f6446a4c0d8476303264cc3b30436172264bc8e9003a006c3c64c958cba2fea649c5a50c12171a5ebc60f07b22f5c2694c9184a2322a647c36f0685323617586a4977f156c2ac8bbe991718c42fe49378d9624dc2ed4b5b84262d6a644c643049a0bf464480350519257e639895e87c7015c1f14c898156020c3214c87849a0de41a14c85854a0d12641c24b0bf132060a084e298ff11bc2bf4c7d8302067a53ac6090b4a29d263dc46f07fd31e61d683b3125d31de08d8ad298eb130425f844307a531ce0298055068d31ae14680350525316e5d384d2854b03c462d424986de0d0c126824918d60c0c18782a50fd531c633e8bb498df139c29e855b0dd215ec34a8bb498db016414a4c6b98660e3a634c38f05d230ca633c36f0721319632e860498c71b7c5a88a6b18c3157c37846058b4a18142e3418d8db6063262fc65d1555317603f829489670e841ce84b298b706f40a344078bf2101c3004c59821e147c25e4c5781fa017c0ab4c5584ae0d1a629c08502e92ef60b8803302e917d62fa82d6919b233440988ed10a223fc3118bbc98a3003c00c822c989f0a3406a8290989b08a411083a70bf9265e4168996940b06dc5024a8580d214240ab4a5f8a7a2a12226c44d14bd09a6134833a9897085c18f80f70655312625886cb0b892d6e2e18b5b092612c2623c5590af9311638f86d0988708bc1454c4188da15ea5d1c5a7174530fe33e85ee987b04ec28984de8acf12ec25f83a901ea159c2e44ab7956e1d9c1dc4a3d947a12f24d1c34f134530ee1a7813702e930e616485810afa031c0d9870a986f0ffc1fc84f507bd30d610987049867079c0ec80b89863144426c4c2f94320b945464c2d8cd2089c2eb4c2b817e03043524c2983c62c62613c0270779309606080bd0afd308e5d384ce98430c1c35d4c1f81fa03dc0e34c1d863629f260dc3d909a930660e78154926b08dc1198934982f14cc5f9426984d2054a0a2c1c502892ac608d8ab0982b040447b4c0d8dc6049c27b83d91819304e27f8c118a7a15f2607cb2f14d5303619d8c0b8d9e134a604c65b042224ba603c153180b03e407f81c6973b2e740aa4c038a6e2952600c36503960e3a5ffc0f517fb14cc25f4b1d8cba2c725dec3af17792fee10b85cc97f318745fbc21704e12fd62b086dd0cfa1bb25f9c3a909852fc6340867912c52fbe2488101151d2fb6236860f13a12fae11785f297cf019c2388be697d3038c0964be78c1e0f641fe4be58c0a1b6c33e8a68831b18140c64be384ae0d225f0c0e1038d2f7e236857e97bb137c26c81c501da05125edc3d90be52f3e5e785d495cf124426746578cae2b9a5ecc11b09b52f5e36585ec97ab0444260803702e52f4e1e289f8935711cc4d54a63842e298a5e8c3d709a9287629a853b14392f3e02183d0979b0f642f64bcb88da18a43514bbd82022ef25e4c51f09812f1e3638491092a17c45e2c1c70ee20f6a5e1c47b089d0c4e16f83129783086c195431384120a9217fc31305fd2ef610b856717792efe1ed877314a92ef610b85c8928b17bc2f68239128a0f6a5ddc4bb097e01041e94bb98982110c25f4a03869a2b941a1834504b2280a5dbc497093224ba597c3210646071a186c30d09022cba5dac6dd0ab61bb2538c6dd099e29c437644fb89f612d456083ab12c50b96172825a94c313b45304bb389fe11cc0e789ae976319443684baf8cfa1b6c34f82670bdd23de27f8a8e881b167c206859c919b23341f088f6928f0c244a34bad892a12c25d5c1a5036215f2165c2d1059609c25d4ca23034a140a5d3c6cb0be119ee176867a974b09c41178342974729542d4870497431f0c4128962973f0c2c0174b9d866209d25cdc77b16a22ba44b14b9985de2d425cbc2570bf12e561db8219148d1d5e53580a5038e1d5c1798b60972702943d6c75705e5028e33284250f590276552875912520124026809d01462e461798274971f030c0ab4b8d892612b25c5c1cd024605525c4c50d11912e1e33c86ee8aa70e3c2a98a728f031e042a14b8580d20ff25c1c541170319843744b7f818a1a925bec45308ae15ea5bdc14d04e52de650a87ce96ef114c22c869c968b16a45a24a418caa1b9c52085dc81d712540754b718c5e) (ReplayFast.packedGroup 6 0xaec4138abe867b3194444433586ca335216ec217120d0a9e19e86c90669057644282a1199a334c16e8abf054233346698885113e0b7420288a302ba21dc0c788990c3a19741538930880b221453b818f199a0a8400b87bb142e05fc1b1837d033a100e09f889885bb221453b884082bb0a846668cd3110a227c1508845002e057450b88851146005c1508ccd04ae082c0ae82b50bce211450b865d003a0b745cb8601080610142e0844e8bcf0a84422801702ba285c6668cd314ee192416e8b9682bb0a8412b888514ee333466987bb02ba179c1f18649172e15b41738be3068604ec1ac45e782ba0a84666825714ee1eec66986490bf90576150825714ee33343dd888502ba0f84300856d05ce32242f3415d919a26541508845031e333400b8011003205741bc835f0172067c0f0811682bb095c00c8be3068605740a3499585422652466c2a1119a265659a801c919b0044666818f003206740d0811706be095c5f18159068522160c78ccd0542005c0088019104e2214466893f003a045c59a81a0919b26541508ccd002e063c41382bb110a083400b88cc932b0a846668017104e221407a81a10a66276a46bc84d0c4223ba466c02f1329221600b82a1104e29dc66682bb0f760834669818f057e19546628a7b03f2072c0f581e3186615ac1b882e9003a0d8c33a842d199e233415283491109233626288d711da204c466810109c6136408d84e502a1235e15f865517ee0aec10682bf0caa235c555880e91af2aac4778aab11ae1fa4458861d0dd214dc54c80fd01ee24a45658aa495332a1446483e11532139426c4a999532273a667c8f312062064563c101037d2216563888497ef2aac4264ac7955623d45da88ea910b23fc42888ed110a204c0808a88918311240ce488d8d9a1b1419b484997ca2b741eb89748c472b1c37842dd85ba15b22b8c1c70f1211d20c7c01705423334669862314ee212466787bb031e2fdc105820d057e19544b083650bc215c44608909111a1b4c37486f10dde0b2c6688bfb0a56169c21a826a911b22344514571802e0a846668cd30c4629dc4248ccf0f76063c5fb820b041a0afc32a896106ca178424f8cdf0da61ba429986f115e61bbc34086790ae20dbc4c581e7034203d4498832b110e1b3466845718a560afc32a87d3111e227c6688bfb0d9a10d4195877b14aa1e040158771156a26e44f4857107720f7c54f4cdf999a005c150818f17ee082c1068ccf057e1954452888d86de262c44681e70dd224c407a85330341333e00b818f199a0df46674bf78c4629dc6668849002e0a84669822f040a0aec1758827113e18845fb418f8c4629dc6668849002e0a84669801d031e081412b82bb0582209c44880f519be2afe10b889e831f005c1508ccd19a6188c105820d003a152c1b18a77157e22a407a810f030e063c6704abf86c605fc4138a17157e068407a810f19c30d641a18cdf926221da55fc5af030e17e425f84c30816192253bc24b157d212600b82a1175e1f1c1508cd310a6212424f81f9057e0aec3dd8655041a215c30c88410dd214cc66885cd15961b3421a832b01ea00ac0d081eb03c621443ff853701ee2fc455b46238542005c53b801d06c6025c0bf8623136e2ebc53b801d012e0a841b1817f136e188c3ca82bb0f76083466d4baf904e21024dbc01715860c144db4623854229dc1b1817f002e00743ca82650c46043c0c3818f114229dc00b801d0f2a0a841b1817f0c46043c1328187031e227c53b8017003a1e54150836302fe188c0878265030e063c4528a77002e00743ca809705420d8c0bf8623021e09940c3818f0b4a18546688a171146319432e8bae99a30afc15d8655041a171a0c7c2a106c605fc00b8a73031e2d1a311c0970a96224426188a905820ea41df8827142e0834311889f12de3324486418f85420d8c0bf8017003a025c5398395057e0aec3dd86f5088a08140c783490a1e0a920cbc19710ad29de6668a77199f0d7c6684a77802e0a846668cd306fa333c3dd8a771082337666b88a299b7214c42b8c6510a933662a3859a99af228458e889e99ab215c42c816510a9334e1118ccb05811e56111866d0f2933460ce854b003932a60938ca8999f2b0c666c09700391eee15f866b0f75332e336801c831f12ec0c784c08c47188c30e8629119d188e484862311a5332632e85cc998f0efc2a584ba998b0814104825512821faa661c3c50226130254fc067153d330630b823b07b21b9427a89390be217cc36586eb099d307e5e38153183e29aa5adc10117822d6c1954cbf81fe2e5265ec0f9137532ee17782ed13d132e634a86810b0215ec0e789e8996f156437686950af518163138069139209cc30285cd168a0bb41d981c70e86091a576c37106c5249643f892503ce1f444c589250fa221fc61981d913ee216c14f8363031232dc15f492595da216c1858925071e1f4401788811972025c5294cb98342043c089810b06ae2b0c3d2492590b60c2c57687d110fe262c046819d124a32de3358a52996b187c1d78501189132ce08783569963024c1614caf8de20b4c3764aed827e22042a58a5285b70a7c15d40d580a20e641c982db01aa2bb2656c55b176a15f42bf86790a6e114a655c64f0e6204c2654c06902a9329e10a820f0e0931e609383de957f087c55f4c738636)) (q (ReplayFast.packedGroup 6 0x1e2447186830ef523363f184510f6522f63f1845113ce2d043d9438b8c06225c356880d0fd6237445e88d910ce0404444889700ee23943f3845b08c20c2c35f802f03960e2c1c2815102360d1245ec88911561f8c22e845108be136427185110236231c0348a23178e05540e680f701fa1d5c1948277058e09ca444c45d08be139427c89608fd7239422d807708c21ad2356c07711ca116c23086ad0d6b1bcc35a46ad80ee239422d84610d5a1ad635f86af8616219a356c8dd069a1ad4474867311b626e41b2833d071d19ce1a6813b135918262ad89b9180215f21aec45d08be13941ae407791ca182403b8896813b156c4dc84d1099e0cc41f6827280ef195403b88e1084e19cc45e87eb11ca18cc463865500ee1ab4444887f0dd214cc15888d9119a237429b87eb11ca18cc463865500ee180c5a286af0d5a222443f86d91156114410b85c70b9a169c1d983ad013a24c462580e3101a280419e8b20919b116c22f85990b3e143c28e84e50396236c654880c856314cc22d845f084e2aac15888dc917b22f44704889911222f653188e29113180c22e84610c66180412b888908b6117c21386e90a660ac2444c8c70fc6114421388dd1556236410b8b450b8e173437485a70a6614dc5f8899701c210ac049811303420cf4625880c8fd701dc32a87eb117a222447148bd91c2085c34788e08fd72394304c66910cd0abe27284f9117a0abc406435d95a222f2157c1f1130109fe10b827280ef2394157884b10ce09fc33488e106ba238c30385a5060e195422d842708c21a3c10682bb0b8a0ea403b86c10c7e231c30488d9132e024c3f586e90a66130a3f5c10b041610aa03bc84b041a2394433830704fe1ab41478059051a19a4470835d11c6181c32a85a50b8a00b43f5887f0daa22ac2288213065201dc44b82410de60d4446e891d101a054c0ab81cf0e051fae1ae88e30cd2238418386550fd61ab4347820d051a0d2c44b47eb860e0a0e44b834b18cd09fe47288670cd2212c183865508b6118446686c10c6a238c3f5830704fe0a0c117887f13220d941c8889692c3136446d48cd90962334141c6d50db20a0a466c22f11ca219c33488e110960c1c1578427112e265c466807710fd2336128834b06de238c1c783630b4a181c0c48cd080ef195447288670cd2238447486e9112e1bcc46e853d0a6e109c4cb86ad10960c1c157831b13220cec1b2836706c606044ca85a70da203a403b820d12c20aec3918189024e233203bc45d08b61a3c2e385cb11c6187c1d48a77118e104c03b842a932b109c47288670cd2238432a8997055e0d8c0c0831b0dd214fc29e8537112e212c18388ab0fc6114455289610d1e0cac471826b01c629dc376842b0042115a4b0c8ab0fc60834109821b057624a40c4811f119b24ec406480981c60cea141c8e304a221fa13fc28304fe2b52253c365137110161e1840e86bb18d440442af855e219a158c99703d6167a157c40511ca195421382a1055e0aac158866911c20d7456a88970de6237455588d90dd214cc4cb884503960e2c19e880d123a1a3c1948a6302ae31b4425435d91ca101444b8655055619a435687eb10fe1b8c30188e10b4a0ac445587e3084e129c31f88c706361b44347860919321ba4109832906ba14b44cb81cb067a07ac40688c502a2047c09386458e0e3112253c84b047623a4371860311c216942f0864507d217bc34785c5168a086411d86e30fc61a1c374843506ba072c19e880d094e2adc460c323023e0cea253c8ab08a2129c25589c68fd7238444b8c670696298c4254405884e239447187eb0ce60ac415588e10caa101444486030c661ab431a88c710961ba444b835d06de072c19e880d0a1a01a40aa821702362a8c139488988c211742fb47eb8cd218b41898808880b21fc47188e50caa109c2d9867305420abc15582b10fd6212c31a846108b61b0422e845f084e1ba429988970de6237455588d9132e21140e5838b067a0a54406891d00b21012422c19d03420604089842a8fd7109c2d9867305620aac47282a110fe238c32a80b704ca096c40486ad11c623944048633118e1ba444b845d08be0d740e5833d101a01a4286840582aa046c09384e311b50d762998427072a0d6c0ce8996867b109c0f1899682bb05740b1433592c2215a0b1c2a1066a005c666801d108a179c2c1816319a626dc1ae8017054233346698335108a26dc19e8405175d0d7666e8cda867b005c1508ccd003a0cd442285e7067a0d942c18163031e0aec59a820506860d2417487eb0342248c15082bf0caa0d7444c47eb802200640ac81168bcf285c33582be867b0cd42c18163114222940b288a282c70dbc0b14335803a005c1508ccd19a60cd441382bf05762cd4335820d0b06058c4c581e7034203d4498888b067a221a0b1c2a1199a005c41382bb040a007415f843f166a063c008801918d20ba43f58c3301be06840b18116866b007400b82a1199a179c444833506fa233410f89b7058205fc46048cd8bce210219ac2a115860afc33583349113179c1508ccd06c605fc4db88408bcf22242f3801d0542333415f866b114522262f38265003a0a846668cd305d62224160866b1212243444581971425222617582a1199a334c106889f1142284c43b4885981a234a2f3c2a1199a334c66b4405841a) (ReplayFast.packedGroup 6 0x203446c853d170632f4205426181c2064403b862711561f8c2288427132e225c158826111c2197410b8bfb168a1ba42e38acb086a14cc366819b065607ac01588dd0e0a300a130c2b1084e064444b899700ee038419e86e90cc2098446c813f0336078c406840b820210aa130c2b104c20644079811b081604cc43f831b0f120cea205c2b1084e0644079811b00ee225c474833d0dd21964330899704c20384007826511561f8c056880d0102163c0cd854711ba24745e38cb719721bbc37681b31976102a2c7c07708ba116c0e581eb11ba24743d8857d118e156c1e184110a22236a19ec2b1084e225c4cb81910a66066c0e5833d03d6203446e891d0a7a236407984c302360f0c3ab81548563109c0c8889710ce265c03b80e10fce03d4083810b101a236409f8b8308561b9c29e82b111ba07ac017819d07060aa41b1442b8a0a01dc45587e308a21ba44e684af0cb2329c2498a54881701dc31388ab0fc6114452a8963194e0b3c138426188ba117c36c887f0dae1ad20c8c191084e265a0c8c40b08ba11842c7887f03220d944e287551321064644b886711d206440f180770d261f9c22d845f04c20bac1ca802f0dea236428e8cd884c306440f1858f10fe0c6c03b81810c4e098437486a50a66239420580770c4e22ac3f1845d08a2117c0fc878906762cec13a83370236030427186ac84c3163c43f831b081601dc0c081910c4e099445587e70fc6117422880b7016a02b422f86550cba23844b086050e8210ac0fc820b0f12098419d8b3b04ea0cdc5b8811b118e138c03386ad91b62d4409481c68c0b078c049810d034204fc43088d88b1f225c1b788e9065a102c03b81810322189c132869311561f8c22880b7015a078c1a68393071e1bd417583170ade0d1409d88db0b1e238c33e816515ba24b435181b30ac2198432c84250dfa1d843c3836b01420b3c5ed84748b1f01dc3138343045e095c13a842b00b2024c08681770b1e0682205c6d311d1064603b8627101a22ac3f18451084e102c0c88867041a23a436986e9132e06044b088e1189633244ff8b450b1a10d407e8101038e2adc30289c917321ab2205c19100ee219c32e88e1084e25840c089968323219c40680770c4e109c47486d306c20d7c13287e303220bac4ed82bd112e19544cb81810312024c215838f04160d5c1968257125a19f4471419180ee189c1b087e3015a298c1608a990cba23842eb85dd007a02640c08191031210ac0fc820b045e09d459d8069118e2dc41e1840b11c623640438bbf18292a6603b8627084e23a436988ab08a21a7c33e8681132e238c0c080930d5e10ac11781f904ae09c413a8b3b10fe0c9403187030675298e03b862711d21a4c22e84270caa19bc34f867d11c61abc525822f0c5e1d5c13a49db85d60aec43349b7869a078c1c748e58856024c08681a084b716a410142098412096a356c6ad14fa236a1c5c11b09a901de43388e5071601dc22d84610d7a0c2c44b499582660d1a4b0c22b044610aa462c06b0e2a1c2a1aec35d1239222622e845f0a1e136235acc8111b5182611d82a68717180c03b88e508b6118444b838b109618ec31a863f0622238447188c70d7e1bcc47488dd118a16944258897084e1ad446c88891932219c4b089970c1222f44c0c2251961182621389970b4a1b5445587e301c20604079811b0c120cac10981c70e0e260429b8c450ab6306a4c0c7e308a21ba4331865b08ae1bc4657857d0af6069c0628a6a8c13117422f831b064a27fc43f86e70696320430488da92c3109c46688bd0216265a466c22500720b0a45ec7e7016a02b42158741043e0af2444c8890dce0ca464948898b4a1b5445587e308a21ba4331865b19320c9c19486d112de039422b86f1195e15f42bd81a7018a0fac4668b510be208fc0e346b58a7a0ebc522832912dd0e2e44b807711ca116c230838b0d6a23723c4c45d08c22c32357c45d08c218021c5c789071621fc36c86af13211d5e03488c68d5f1abc406838b10fe180c36c88e90ade247444481230fc611441b3875704e609c40318b928eaf180c474888906ce048c45e87570652279a3abc11f0246180c47288ab0fc6114438182110eae23840348639118d22f63f1845100522cec4f38b92911322ac3f1845106760a9c5e3836706d2318c6078b2f04e600a40a946af91ca225c1c5887f0d5e222446d86d9112e1f9c22e845f084e0c6c19d811b09b6144c45e88d89113225c35788e90c061b644dc836706360cec44488e31982231c31c88e10b4a132e36884cb0be122260a486030db2225c3f384270c5a18cc47088c7111222f6433899703c600ba444c7e308a20c6c544827f0676018403380e318c61ca4082478991ca225c1c5887f0ade109c30186af11d21b6445587e70fc608cc11d88e30c5a18cc47088c7118a2a2443389970f1220340f1802f11b2222446d89b90ab60cc426886cb09323264393488988ba117c3f5c51309b11e265448237047608cc45587e308a201a462580fd171624a449a8c1f0ef231e454f46ad88ba117c5a183388717225c19686ad101a22243f588dd0716236c36b88e90ab626e43768caf117a03dc2ad860311561f8c3c4809f00c6073c1b5857f0eba031c65382768f13156c47288ab08a223340e681250afa15fc0aa85370a7e01a446384770c66))) (q (q (ReplayFast.packedGroup 6 0x1af2037c10d00de23660f0816e815b236436980ad10361b5c47e867314ad280e09d890e93f30d3c128834093ef0f3c4fc49db83da07740af80b904b20d024dac3cf045617724d4c1ed03ba02e24d2c6351841262e00d87a8930f078405c497d8026006c00e878e92c3095c2fe495f80f602e2487c34f04a20d1a039c073177a05cc1be803f0515235608387a290f714145c4468d8c021a342fc4859842624a2364c11b135109261a5824900aa323a200c4bf0802130a2a9c43507e9114612680b883ef24642ed415d8336067c0dc80cd03ed02b60ae8a57121e094405688d888571444663415d8da621640ae84510da6242c21585530a8e20ea215c6d302ba242c21588f48aa71b4c36b88fd0a1e188410b86c906561b1407a8a3c82bb114446c86d314ae154c0ae88f5020204fc41d81eb06de21ec46a80690c56288c08d839506920bac53f487b8da61b5c47e8515136a257a2a9c6d30dae23f452b87fb02ba23d441d887503d600bc1b783890aa505763698a5710760dbc36b88fd0a1e295c0ae854712ba235423080f50216288c43d8a8a92bf1b4c64b493f8026006c00e879c920b006c009801d0f5d114622881010da61b1c47b8904924b083413949238c5618844674921924a222a48ec4770af524661e783c911d32c54470c01b003a0e9245fc01b003a004c3c944518da605243628905117e23d441d88e11216085c310845101ea21d42e483a90986063c406854b00261e32470c6d3107623d436b88fd121e05242d988e111aa23a4488862d10ea19a42eb85d5031e08ac1e4801b0f1923a6034862b0dae1b542368b1f134a0ffc1ef83a90ee21d3c47480f501fa130c1de8533086e1ba2474c9e7150a07344ac45e98a9617a2472c25712bd238e1e284bc91c30f0c317851107c210542078cc31941237600e877e91b718ac31388d291b31b4c45248c7835e0552444c0f50752222245ec2270bb522ae117889786ca0d02444c533097921fe41886e1106d116e594883c828b051426c415d8a8e116a03bc07702b9058e03b81628bcf01dc2f340d580ee0352433c07712f9218603b8cca8f7701dc3dd418f80ee063a425c0771409092603b8248908b01dc619482d80ee280a17fc07705fd154e03b8552904f01dc549401380ee004a406c0771231006e03b801a8fcf01dc53947e380ee209a00ec07700391e2603b893e8ec301dc572437d80ee0df23abc07716491c4e03b87128eab01dc50b474180ee261a35ac07713ed1abe03b898a817301dc05c46ad80ee248a34ac66913a5181604b82bb166a00fc0d043cd8cda0f322f4c113079612f21e6c22b079a177a2c7c225051e00dc01984bc88c312ec02084be88bf01dc4be838302860d0206ec0d701ba0a4a22ec8230a962c5a22dc511122511463648b528857085c3648a32884f18742e3440b81a60202202c3c309790d762be84310afd0ac61ec8c9c855f0304351428388da1a8a130c1e3127502b61a58c8e810f03dc07e892880ef23a415788d900ee1a4c05686f5010e165c44b82610fce0a0a043c077055e1a4c05686f5112e021c0f5882c810f236403b8693015a1bd42b7813f010d0abe15780770d2602b437a840b080a231c1ae88e30562222446d440584c2117422d863d0809102e15780770d2602b437a850f0a36236c46382b106ba238a157c0770d2602b437a889704c21f9c22d845f084e2384337865d0dd214cc433882d060607ac2cd802f11b2143c28d88db118e0ac44718a77108a024c45e810b15750a0e4338191860600ba056c82d032202b44064191912e09844338303185102b60568077105a0644369889704c21f9c2828867060600bc1c881cb03d60d9446e86ef15561a544d7419180ee225c13088ab0fce1f8c1a8834b101a21fc2828101105a219c5c18303005e072c0f5815111ba048c5558bb31582196451540ad80ee225c13080ad11561f8c22888d9055e236c14188e103220d441a5880d10fe102c272850f0a222374463846d0c4a0d74471867d13a22b740b286a30cc219642af855906ce249c52a8065039e2ad41ff8c570779102e22e845f09b1064615788db0506238403b889708ba117c444819109b2237428888c708da0d74471867d02ca1a8c1b282eb07210a0e44b8261081621fc141830310cd102e03b86190cba0abc46d86d3015a1f8c228840b11c619f42d281650d3a1a7c34883690bd1102e18d845d08be138c08d833b045e1aba157c6d300ee225c13088ab0fc60abc433882d060630a4141880d10fe049c500836506d20d9c1ca8921039632b446e435d84c21174230833d8c6217da157c4c5055e225a158c0770cfa1834369889704c213d41ec8bd70be6059408d822f06620d9443f834b06810986056884a832301dc22e84610c0618342fb88e2816f02f41ff40b587b2133a056c0ad10fe0c6c03b86d90322189c132845d016e117c230878906762644474811b06ca138c1b188db04121804471867d15ba13342f940ad884e265c44b836f04c2064403b87e7016a02b41b188670e82024c1ae81eb05620cf40cf89610a661ba432e88e086bb06440cc819d022604fc46c433d912e219c3f380ad016a09841b7819106c61d0404980770562067c2998af90dd2195432e886111c10ac61ae88dd0fce02b405a8261112e0dbc0c8836310ce1d0403b810d0226) (ReplayFast.packedGroup 6 0xda41b3884b113e188429a8a4f0ab222aa048c23b012122ae18d8217151203ec0818b01095a1b441da8ba28a6b18843e9888f112a14ec29a8217151203ec08184ab17461722425c00110ee2644420860906ce0da4411889909fa1f4c44a81490a7a212c52746099132000427e88770fa627e444f86210de215542ad889b0c12228453188ab112527e641188990de2212e2ad89f911350e2e5558655027e21744258077071518262d2860b0476182408d84db07ae17c217fc21905fd2ae659d806a94c70f84270811b054e08bc5b949a3820e268a4c8c823113a264428f851309ca000443b884111361be404ec8930c5626e40a488950ab61f4c55f853306d232bc376810f06363304450885d1572298c44f82170dce17342e386cb0139298e29b853f0cea224c31587d3111e2aec45186e714c52aee334862d0d72175421d848a94c711b427d4a599232130a4f6c03d07a5264644e88411322000443b836706d2139444c87d3112a05244f685191136156c29e8a4f8afa2aec2bd49ed89ca22643e9888f112a148c449862b13da227c4fcc13f1556217432a80771096235608688d4909701dc3ea89a30f4608ac04982c1058606840cf829f1095268e09a89ca932300040a48877132214644dc889a932313944c88237045e27144508a0111321f4c4478895112618ac29e8aab0de21bbc5d5864b0cea281c300858107ae2a7c5b648ab842e0ebc544870f0b9203ec081853b0a6a0e8c5798ba288a32e0c4d5443988721732172c5fd0bee0814172425d81860972204c675045e17ea17fc3b70b91034e43783af10c501ce63a8043098101be20482d68003229444e806f069e00043ea8073104622843ea87d3112a01bc1a780010292034c1f2889b0ab613c42288163026604dc44989a311320bfc45549a389e2156c29e8abe81cf25cc08883a680e701cc07348ab95ba228a228c34f0ab613c40b1889300fe05d40f081d715a211421c5c10d0f4507461288631189a268a039c251069e04ec5278a5913f2266c03983a681a70d3c069810703a10bfe03f863f05fe01d41c544a780fe0f0c31e8414871726c44cc41d1869e04ec0698a4f133604341d341638c260f641c588aa80df22740b1884103a2208c45087d3112a00040a4806f1136156c2788abf0a66129c42e406f821e298c3ea87d3112a0cb409d84df13e2295c1eb84dd11261554283862b0de232bc54f83650f662f8c0d183a700de02e20e8c1d111312c36612827492bf05fc4af416382c6227257ac3c30c72103a069c13b02e605c4069874082c7074444c8163158b043c41141638fa6223c44a85e100020cb40a4882302c6226c2ad84f113722ed46578add157e1a0c29f85370dfa1c243c3875f06d6027c39b81af0afe13541ec847682c704ec0b1885c91b318e44e9425d818e15fa0b1c16315ea236412e834891b3236402b84de83a3074408d813b025a226a0e8c001029213f41968ac51136156c4f1853d03a12b1627e87d3112a14f45628abe84bb0974059856b09b923661bd837901721a9c46c4af98ab22cc257ac2d7149d2b560868ad495cb071c3a1824295ab041c3d748ab899e1b2c37888ab0be1261e0eb898695a30d94378445195ea11441a04a818cd21d5416142e3868e0b8c1a2474f85be328a000c001114a227445087d3111e2254272832d02922a0444d855b13722ed46578abf0d0614fc29e85370ef622643ad851f06d61d3c4494a818fa6225427281490276144c28c889905ae14f45408abf995e15f42bd8737157703145b64a99984a09da45ac39f074222d42ad84ce94e72a043784a03976a179436841d18dfe15f42bd8bab17d20314397873b03a1257e0eb81988eef04b4435474f835e306a39fc83707b220a239ec04b009e1352353c05112bd04b62ad89e281cf039c44d4001914a0004501834f04a20d0c1b2889b13722272073c25113720d941a140019046000444c8513113a229442e845d094d000644e88a509ca1784196800107d2146444d855b13e6278c1ee87790ec626e465781af06d500064208001113a1394449812d01ce11bc4d7412d89ca2274452855f1821039e272889d1082224c452888f0fa62254000832d01ce193c3af836b0a7a2aac37886ef0b02192c50340e789ca2274449862b114a223c3e9889513da227c00086f90a7a2aac65785810f6219542ac846308ca228c051862d0d0a1ae436186ef059e1a9a000c89d114a13942f0832d02921cf41f485191136156c24889f313c60f740d287710ef21d3c3998be9025a2c4c4b5800101ce2d4c1dd473d893e227427285e1065a148c44984c50c561cf405080c300ce2a7c5b0877704e91cf644e8893114a127c291873709ca18ac44787d3112a13142f081d10e761cf439f87730c9e0f7c5558caf0ab215dc1fe83f500c20eac4568aa50d0a193437786d105920b3c24a8ca704e11dde12383df0eee1d1a4f9c55b15cd115622a89f2894f043c531818f094e130c1d283cb8796004a253c053001a01543ce84a70691291604987a0943b043c53949ed842e0ebc2e4870f13da169c2d48a1c8e1f0ebc3878a44952732bc13586ec95170d843dd4a73820e04343d04a638266272a52bc259147b0de41a44a2b806a010c20948e58032239250bc213038d281609d8513187a2f541d3498b802600744c548fd81ae)) (q (ReplayFast.packedGroup 6 0x330e24c849717422fc44ef48e186760cdc0d7812e878b0f141df88e099732c5400e801300360e9425d467f8cfe08e42f94cb180ce32b61778274995719b458b4c19812e067c1b0817f0bcd301e0328c1889a708344bb8294846f049c24884d3094a0cec53e8233047608dc0d9845507ba018c60387709627185c5894ca9817a0752141c283114926064bb8980994b0bbc17689629947196c3744ca180ee200264ec55b09a92fde03b80970126006c3de46778cee2fda576c845053e2bb2649c61919913226336801a98f3143c25d46c98cfa08ec3088c7915ba1b242f94c798cfa184411d894898eb044c08587a2923b18ec48e4c6d840a0d0a634c1b11401319e0f789a90001319636b83d90c2617c2631c03f00760662463c1a7118d313e21a85c492670394368473f8e7e20c2022c09312660112626c65d11dd30d631f8227078616425b0cc4f16c20a32600c91918011cfe39f84d49867046c5004c2d8a962412614c21b1869308e10a893097ab1b945ea407d80fa104a610c35906892cfe24984ae965f069c59f4ae7965e308436846a18dae2b9a1f8c017054602e2050c0a105a61a8434f83f108e9308636281ff067527ce29c89f2983f0a6c12d4c1b9746172260ac4ab0b6f1b442db86e898132e345d185c918121712608c09305812c7e37384b48967025c00d42fb890612ca159c2b305f62c7a01ec44700792f3e5e785d6981f01dc42d4c0d80ee1e4a5c6c5391719135e1d785010c3e135c1948c489817005400687a891d30cdc19c8241047e1c0a279c4f312ad105623084bb077e23a2207c3c3082a103c06b8081006a25fa600c6670ba92fde2d585ec8c1f183c308884697ab049c5ea4283815a0a0a5e9cbd3097d2fa608981a097b3042c08987ae97af27b425e4bd5981629f25e9c4bb08c2042c1d24bbf892e1342204c52b054f125c26741ad824e06b420482a6975f18f44bf48e38222238a4b0c62d14ba17544b08bad80860e925bec919097502de03080b694e7042c08987a882bb20340ae4a69809e01342f849df8cc617124bcc251069125060c0835b022e00fc4a048bb873a0e8c4bc88ba835b1b7c37741ab835a06ac4ef833893e7124c29846098dc6182226bc61f09ad0246371809089cf139c4f9478b96fa1e2a52fc04914d1188e056862288d713f452f445988b211aa455c6e111551b1e3638a7297470e8c5d149db869a276a22fc38908bd2e9e3708bd68c1701dc65240918c1602424f9c6dd13e52a860568aa089d31b842744455809e11525ccc51f17a529d63708a7493e314444f848bd8c6222f234ac62d0d292e4e0f68c2c940302b4500418f8ade063a4f6c44713d9082616f82089713189c13a4b7380a6050c05c4b6185ee02e2598c07716612d4e2a086630dd1237600d801311b92d0e0c0819c968305fc3aa4b31833606840c08093003d2c961ce83a30b892c7e356819c962701a413a4abb80f205da514c3d7145129461cf83a30bd913a624884e9016905760c0815d01e500f601e83d092eb012c655491d8cd21b0a2f7c14109b913fe034862b04ed0fde1fb83ff0c260f7a259c6390d790a0e0008899123a0a0c451820d113a201444c84ff0a7a04044478895155619545288ac1096a226c1d485c3086e227c05185df0c9618b431c86ed0a520b5c4ba42838002201444e8899123a12cc080820d0a7a13fc3e9888f112a2aac32a86590cc2197465c889f196e12d45d985ef14aa0ea40168963156a177c16483bb0c060a0a259c4ff020212cc29e888f112a2aac3778ac1096a192c2e18437014512ce29e84b2923b000444e8ac710091e2e4a189e90f1624722f7c55f034e304a217c2cf0bdd0fce27f84b50b02055c060842f07e611dc03689cf8e2e1e2a259c4ff02022b043e9888f112a298444d86f10dde05942aa855f0d0219e4450846b0b02073c2598abb1126054c08d89ce960330940aa4ac5915a12743684abf842e028a55dc025020212bc25a84930dde1a044d58a6907561ac229dc53b08d21602534c0250202085c0318069041e2bda4eaccbd194e273221cc5590de10e2e1d0839d116228d4403433d886a10e20c7c50b13aa203a000c0011149027604e8ad2816f019c49a409d8ee20f72000c89d000221dc1c5809d0fa622540a48ac5016e063c2ad84f117fa2afa0c7c0b71136063c41140b7958a1f4c44a814909ca144c28f889b11260f8c2ad8abf13721bb465785330a7e14dc1b48a690986228433a87d3111e22541d4833d113e187c4f2846b12c602dc2bf49e58c3e2792534c61307b213542678331174d298e49487228717226404e84fd0a7a208c3e9889502922aac42e865500ee2afc2ad889b13461e8c1c58093044a227c161865d12ed293e3038a688e1f13f430f870e93f3040c5e049bb81f62eb24c8c2f705b5027604e889c915713bc30b83d9184514d62ad84ef188102764118001108221dc3e988950a6a26440a4810f0df2063c44d855b09e22afc29984bd0752052444a855b09e21f4c55f809d0786227c31082170dce17320c7c10f097e1304299854b10ba1ba43da818f0caa22aa311c31b0c45063e4d1818f0f4522ae0498043058111ae22985bd04d61ee423589428c47188c19c484b81f626ea304c23b0c2a17cc4a483d717b114d644c8001108213f443b87d3111e22544c881490c12) (q (ReplayFast.packedGroup 6 0x1540288970800300042038017001a00543c88783021e078c3f8c7f1122f0684461c0971629000620384db0db200023f8c54b1629153e034854e8efb136c19687c906ae28c413a4407880e1fbc057805700a617fe2b584e2880f005c00680150f5e136c36c81191816058426284070a4d12ce0e78b0088b31a3c01685c4880f136c09380550ff62ed42ad8c9d0cea134420386cf033e17ac19d41618efa005c2598c0b001a00543d787fb08b205843f744f381fa2f0222cc4db0db2046460e812706360cec16787db008e156c64e836909e615ec26881cf092e2ed433a85eb0fee116422a85ff0cf20fac4f287f90c5a1fd23e0c10114c11df608c80170966302c00680150f5e05843f7877d01ea14cc00b800d002a12fc29e87a08efb136c36c8017001a005409381a902a6054405e857509a2245c367849906760b3c498802503f61df2364c123152d12ce00b800d002a1ebc25987a10a7a0034259801500a2014c364816f01ea05d400b87a100ae1bfc0ac87ee8d93005c00a800d0f22078c3d144b3802e003400a84db0db2014402980010f22043c0f1816e82c3015c02984de8233015c00b800d00a6005427281190f5e13c45ba411989ca015c00b800d00a6005408c84df118504663ea8119093e13940288017001a014c00a81f102de28743c8411989ca136c36c80b1015e029c02a8051002e003402980150f4213ac27e85010a0a1fbc3f887e10f821fec3ea896703e20d440b787c901ea04645848a8902c21fd43c187f914321b2425947d18c021fda26dc7d100aa014c1a4836f0fa9107636c805700a629f43f7850f09b610743fd4b09827e151c4b648859032215c47d888511152ba6188839495b7141408083af163e32d2562c5bb09421b4254fc0bd07f92a2e23982ef0d492a060f1835100fe14640bb4a67844a264250bc3c30985057e4d4815f1309129e28f84a6857313f415c49d983360e3c0de8866936f01fc1a88294934724c450b8b50930730a452a490d93561bb2483c56f0de9240628c8ada91e3061c57648d587320e4c18486ae917f0d2c4d648ab8a261372356c8a103ce211435786ac91430e4c1cc83150d5d22561a88c52901b20340cd488d86de26da438c84515da0a7c0c482be90ab144c25f4837815a2b1240bc5370dd11ed61b38ae88f2700d406f41a98246054459781a9122d1ab61808390876f0edc382455d87320e4c1bb88668967268c606440d81262fa21e8c1b106710b76576819c833f0b7442a87f7114221c441b8077117e025c1e8820d044a12cc3c988f1021606042a5819e87a3025c1818a2713220aec224884506c2067216ec2dd0fee2284438883707a222fc04b855d11e210342598845041a0a7c533455d917e01dc48c854b0bba130c115810b0f2512ce41b8871117e025c45087f7081a078c0f58817158e2402206c13f005e06741b087e285bb099448382dd09661884206890d0fee21c441b85c70dd222fc3668533065603d460c44b3920e1fdc32a865d121a21c441b88a1061601dc45f8097144e0afc116829f06c22114631440d920e188416e86e91926171c29983a90d9a0cac07a84ab098623c21e8c66d117d0c66277846f0af50bee43085dc8567073c0318581018e09da141c5cd182e1ba20cac62b0dae08ec1ec88ab18ca155c2f9855d0d9a16b42d5888d06760b4c0948a9e82bb217415981950506227c056807705f631d411587a30002057217dc07718ea29642a58cab05f50ace0ca889f04ca2c243da88d5093e040415988930a06072c42e87d500ee0f4420687a3012608ac0ce817f19562a0417d82c10586113c14f847f063110360c084b303390f46608807700820f443d1844716850ace0ca889f10ba01dc15983c1078e006c3d142b3832a227c42e8983032a227c31788a105661a4c3da88d50202141458487d30faa225445286f702ca2b740d98555081a072c3568697058a018c52f89310f65260e03b8b091956177c11587a3003611e45ae42b38f6a23540ca889f0a0a228c31c82b302020ea41e08a350d9e0cac42e820d0cd20bea159c2b30b22217246ac195113e2264584885d00ee31d452c47b5961215bc40289dd03cb217403b88d51821065610b86210faa217403b81e5100a334c44c8c75032a30442998b090a9605743da87a30dd2024c32a865d03320afc5a088a2832b188442e8077042e334c44c8c750faa260c29981950316152c3da83630dd20df44ec498390ba01dc4c187a318fa025c58b49838396188410b8cd3113221741328093033e06dc54585cd07521ba425e84e513052a2e04987d50cba228c3aa8a8a9307085c310802119a6226462587d3112a223c19e86e7168a171c34785cd038e2adc5d183a90e8601a427f8537097a09cc0aa82c7113a143c4c1824699a70404667c9cd0dce16320f2c0ad10ba333c0f28000999f01dc46a80ad18222c240004c1180ee06840cd809303021e8a4cdc07f0c6e0a4217dc07700361ed460887a281cf01fc289834f027630f44cd80e702e50ace411885d027e1f54111822b0f46060417d82b3112600bc0e581e5199b2014034869685f719a409f8181056600bc17d86ad05c20b9c1b1415982ce056426f4ccb85da0bbc3274cc7826a137a54fca9f12c629ac23281c700c20ff2629c399072207b43574bbd977a314a662c6d11932) (ReplayFast.packedGroup 6 0xe4c1cc83150d69267e1a88383104e266e09b83408feb19f430683d917d61fd24ccc34f04a21cfa4c3c29f008925e609b804492db26ec0818ba292cf00fc08a496180ee21c400f810b166103661c982d90372036402248c584760c6c056833b138a06bc509827f059202fc462489791aa230c0ee87889123225c448895d803e256e41c807710e522465ab8891021620e244bc897022620e2000c001173d1576000855c82bf00040af492b80022762478c00111e1235600088d48d5b000435648a18002228244ac001112921c6000887085bb000416e49218002319a48fc00115d9245e0008bf6878b00041e2490f8002261a472c0011759230e0008c52832300040c848bd80022d82433c00117a51f9600087e48f7b00043de4845800226a23b3c0010ecd179e00085e688bf000422f48278002219a3f3c001108918b6000862c8fc70004413478980021f9a1d2c00107491d8600089988eab00043f14429800210a2389c0010f1100be000802e8d6b00043b0437d80020df2357c0010e2519c600087548b5f00042d743cf80021ad2018c001006102e600086ae808b000405c40378002044c1e78043006e19c43f38044912f22445ab487f989a23ca416c00102fe062c3f383610c091fee60788208ff321dc49088208fef157c39b857c890f049c3ce407d8c7e121c03e47f58cfa2e9c08d889702c91fc62468251016105160a284de833f28dc0cf473f9336067a2f0c5e10e7d06b60d6819e8fdf25e40cf47e592c2067a3f0cc83033d1f6e648819e85c71784171406f8bc201ba0e8c1d1033d0b96172819e8fab27c40cf47d194ae067a3e6cc55033d1f26472819e8f4f256c0cf477d934a067a3bac5e110fd1d9e4ed819e8e9f22f40cf471d921e067a346c68d033d1c562f0874e89c313840cf46958d2a067a355ca77033d1a2e645819e8c8f2edc0cf4641951a067a31bca4b033d18d65f1819e8c672fbc0cf463194ba067a317ca71033d18b6416819e8c032a740cf45ff96e2067a2fecb97033d17ee3d3819e8bf3178435545d98bb2067a2fbc71d033d164e4cf819e8b0728640cf44db9342067a12ac255033d096612c819e849f093c0cf424b8496067a12bc257033d0f861f0819e89af1a2c0cf425184a2067a246c635033d1076318819e87cb18dc0cf43d58c5e067a1d8c633033d0eae2f0859284c7178413142d78c02067a0c9c5fb033d04662fc819e816317f40cf40af8bee067a053c5e10b0501562f083e480a717841ea40518bc21902023c5e105ad005e48f819e802b18b40cf400d8bc2191a000c017001a00543c884db063600043ea80a7016202bc02a896d0232005c0288c0b083a07ac00a800d0f060d943fd836706d224ac3fc856f0fb61f94029838f06061f24313819301ea24c4023820f042a0cc438180630ef9064e00a8017001a00043ea80a7016202bc02a896d03261e0a029c4db063600043ea80a7016202bc02a896d0232005c0288c0b083a0cb40f58015001a1e0c1b280570ff60d9c1b4856f0712014c28787ef024e011c07a87f0808f1f9402381511952054a029c0010faa029c05880af00aa25b426d81eb002a005c00687830a8e014c498820d11860b0c58a843f088a166c63c83e6832707ac3f84057872a0e4c181835680a31474087805080ab04fc26d86d9023200041d580f50fca1f6c3fd8055091a24c424f8015001a045c3ea81eb008e015c1b28a0113261bc40fd8555160a167428b85210fde1f84248896b02520ec45b2405789b6046400083ab01ea1f943ed8055091a24c424f8015001a045c3ea81eb008e005c1ca839305d6059c1a885a30f92118c10782150f0624f43fc84070c4e2e0c49786a50dce212a02ac015001a005c3c68001167a123424f8015001a0eac08b87d503d6136c36c805700aa064c33a86830cf2192c3fb87f90bf626cc31687e109ae1fd20c9c6ef0dda0d942aa81930725123626d86d902320eac07a8931041a127c00a800d022e1f5418d8001002e1bcc3fd87f90f062e0c4b387c90c4e2a241078215080e123424a89bb0da217fc26d87db0fca011c52a84250ef616c455a89c504760eec6588b508bff02c402b80550b5615b43e8448d842a083c26d87db0fca011c65381c714aa19e432c86ef0d3a1a7c0638b50880f14e459f43ab87561f321fbc4710d450eae00087d503d604fc48b4053802e03d4006801512ba1e42028c05100a627020b0c4710d3904be220848c8003005c00a800d00021e84203814902c21ebc08c84db0db2029c3ed87e5008e14f43ea884b0bfe0d9450089930ff61d5c5d589b90dd215643f7812f0dde1464396873105a2192c3f0877b0eea193c50383ab0b0202f41fb45ff802a005c00684070f221f543c187af00021e8429e8119027e078c2ff89e5096917fe3ea8407001a005400b87910f5e00043d081190f0609843e4813f03c617fc3b387151582279607a89168ecf003400a80170f5e00043d08437155517fe00a8017001a02bc3d780010f4214f426d86d90636015c02986e90c9a1b4424885ff0fdd1c5608c8017002a003400087a1080e1ebc29e84db0db2212c18d814902c21f6c3f280470e121bf452a87310ece329c4988103125e08cc47084c50a460fa41dd86210e2925c613880bf04e51c5626d87db008e1c54382823304e209cc05f806a92cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20b415689470172289c1b182a905b90ab61b9882d06c60ab416e482d992e01dc0c0882d0f19289e5138c96978308644df4bb780c632b25afc31b04fe2d7c19d4bad89062e8e4ee85210b450dce03b88a5017202341b887e706e61e2416e835b03021e343028c9685bb229416e8c970a9604fc47a49018c9a192c5d047418c32197462444198c7e120c20c471d920204ec471874080b70bbc02d827683a31c7409981d09743184c5e645998aaa118c2cc41e983d201125cfc1d906e60e52386c63f06221c323fac0bb0fe9058e27a855b02c52e5e35a81f30ab92e161f180ae945b0c1c5164b7586ca0dcc05c86ef091219d45b8c6710d7d2db60ef81f300892dae241841696cf12242d04b6583d60e52530c63f14c12d8646a839103e602e2522ca1d148924ce212892f0b6224ca522c077033606840c08a4496bb13e44754b5b8786151c62c4a4382760d340f8817500f61ad452148e98de607cc0ef88e896a307cc18a8394969f0ee45a6cab514a92d0e33a80ae91cf02f40ea481391ce204a476c8e711d925b6473896c918b239c46249a391ce268a15cc8e70571065647381949683239c6614b3d91ce332a32bc8e70cad2cc64738ca4964f239c6624b1f91ce3022497c8e7125d2c564738c1a8feb239c3fa40b791ce02da55fc8e7157d25d6473897494bf239c52f4b0991ce2e8a3d9c8e70f652c164738b6c9603239c5ad492791ce249a57bc8e717e124d6473893495e7239c5d04aed91ce2d324a2c8e7128927f647389fc83ab239c0ea497b91ce25ea572c8e715ed2b564738b5092c7239c4b140a391ce028a3c0c8e70f012b064738b6a884b239c21246fd91ce1bf2384c8e70e111dee473877a954b239c552494391ce250a327c8e70c9d29ae4738a6a814b239c052471b91ce1c6a52ac8e714a91c2e473870a938f239c4e3421d91ce087255dc8e7169d1c0647387008e07239c38146b191ce1ac24d2c47d0b451e9e12887a69297189442340b38166252a4d0c9a513412ace2428410955f018c0a981570236030c53fca7f068d1e5e47387990f2e1dcc3bd83db0ced2a7623e85450b312a5e1ea89d294ef0f846184a718b3a036c2cc4a6189061b0a104c209032523a602283cf09ae1b023d7c6df0f5d1fd637188e882c71b6c0b147758db61fd2050c2c9014117863ba85e08c2f1b844c1454f8c2e153a3dac6df0f6929760268ae483571b7c0d54a2f86a228ba4cec51f133926961a689a4816b1b8405a467f8c2219fa51bc62919611b7636e8c9c9453142460341bb8c7e28a20dcc1bb0371281e1a88a3692431464503455d86961572471c0ab12411be631d8b668deb147c471456f8ade1be2291c56f0a4514a62b7852883eb15bc0fa45518ade15422a6c56f0a99149e2b78526891715bc245448f8ade123a2b5c56f0ad516862d086f48b37166c37a459f8b3e1bd22cec59d0de916662cc86f48b47168c37a41ef83de1bd20f9c1f30de9076e0ed86f483bf077c37a41f183e21bd2287c50f0de9165e2cb86f48a2f145c37a45158a2a1bd2290c5210de911fe23f86f48913122437a45898b121bd22cac5950de9121624286f48907120c37a45698ad21bd22c5c58b0de9161e2c386f488fb11f437a45458a8a1bd22a4c5490de911e623c86f48a8f151c37a41e983d21bd2379c6f30de9147628e86f483d707ac37a451b8a361bd252dc3e1016128c6113819e941b18ac50648e7815a2bcc4734a29862228c2506c50d1709260e27a80b492832c9c61c853f1805231e03688c6920701dc433489d88ca14fc2c0486d965e3182419c4c90da1204e4c180a28f5f1bbc376836716591bd643687af1206227437c830b10261bd4419807714b6297244ec86d0f5e240c44e830b0dea20cc52d8c2d128224f23a9c0c30ea60bca482c90512dd26a610b896e920b28341f689ee91ff03b41a48a2909bd214600c80110229204e37a886d135220ca3d7c89d0d261bd4530886d106601dc5ec885111fe00dc11687af10260b6c4064037943210340ec8871006e130a47fc833185a1bd2476c31b042e02b462589c9038e0bbc5a8897a90a31bd461686f510da01dc5ec8a5887ef0bbc1fb47558eaa0aea16dc1d90fce1e2416d42ab85561d52409c86d012e29c237ac8ed14ee227443686f5152e20cc09f8a191026078c017481394c2214453b89030c4e21b4476881306ae04041b7839510e2241432a866d169623fa54bca770dea21b444e8833151b23540ec87e70f120dc41c84a7790da2274185883311da296c0004a7190da01dc049801b0f5d0c1618282f7008928be422824d145e26120dcc1b906892986530883294cf0f845ee4a61913a298443680770fce247c0c0818914ce1eba530c86d00ee2274181802f11da2f6452ec80d0f5e30b4206480d8302203252dc86d10e219ac48242e1844e19a431d82bd05c21aea52bc63f18b9292e31c897e944318f45104a3783da2aea316c1ed0c5926761e1807f175e0884114899d0ec128c61a88aae928320cc05c808d00ee079c0d082dd15aa2f644a04a198eaa1e24154817f05b926964d28a1383ba0f3a503c3e1198d27c6246819293cb144426d49db80f205d24ecc6b50d5d2706422817493670d9c3408ab31325039e0738047187926a603b8bd8802f094400b834700b2296a4d2c9a107220dd442249a1869a) (ReplayFast.packedGroup 6 0x156c1ae853704ba072c2bf83eb0dda19d41b2856f1046228c0ae885d121e210418382e1053e227c36e85fa84bb1b64278855b0636017c0a489b906d20d9c1968b7906ba14cc12e81e583ca208a12ec4f10ab626e41b483670db20cb418d8b7900be05241ae825f032614dc373853306ca100423b869309ce24c407a857904ba20f403b840d101a1e1212ec6d909e224c42ad84550636097c02f81490326127c37689b906d20d9c1968b7904ba2b5438d832f0e521d44315810505e6008c13b425d8bc21b64278855b0dda19d44dc8c2504ba1d34137860311e915e636c84f10ab61bb433a805f02920cb418d8b7904be26e40ca881d065e20a42f08c2504ba0ec447a826e89cf13c44dc836506d20d9c36c831b04be0cb45bc855b00be05241ae85330a6e064c373840108ee139c40f8195103a155e3ec88290bc21a52273c9b906ca017c36c84f10ab60c6c12f814903260da41b3832d16f20d7429b84010a661b9c23b810f0342064c02f810f0db213c42ad831b029226e41b48367065a2de41ae8533122e08340c9883d08b6178400a81f688ef241c1ca82eb08ca27f4313881d143220f2232c839143221ca22ac49902521342200c35105b6241c1c943eb8ab611cc473435d84322c142be42db86a228820c9c05f02920cb418d86d909e22de412f89b90ab61bb416d84e7065e2264417821903c614cc0c942db8db2156c376805f065a0c6c5bc825f08ca14cc29e8899105e078c0c9c86900ee291202fc32d06361b642788b7904be26e41b383690ab61bb433a805f05b6203c09384b308aa2a8426884d5014a15e4232822f0d96125c1eb85eb0e8e1edc132853f032609144d581fb0c150b6e2ad853d07d6139a02fc6d90ab61bb4262805f05b60fa42938a2685b713c453989b900be1b642ad86ed065a0c6c5bc825f10160cbc10c853305b61b7450b881485b71b64278855b00be29cc40589b90636097c1968b790dda0cbc10c8533100a1ff405d840106ca22d408d89cb0c0a19d40c982db0afe072c0cd817f008a0b641278b4685b7118c40080770f5228ac206809305b50cbe1b383690ab60cbc582855706ba11da302c9b9116a0cc453986d909e20d9c1b4860307ca0ec43ff88190c0a214a45aca730db213c42ad86ed0cea0c6c12f89b91542134426a822f092e0f5c2f58193116a0cbc1ee880b04321dcc1d8853f14aa19e440c48b58db2156c376805f065a0c6c5bc825f098a22d2539c05f0db213c42ad86ed065a0c6c5bc825f1372131422a88b587d211942938bfc80bf13c436c855b0dda0cb418d8b7904be26e407a89310ed6049c02f81fb15411dae3fe8ca114e5017e2ad84d1093212cc22a815315aa017c0e346a182fe0f3a2f1c15d104511562ad812709661354197c55b065e0d9c1b4845508de178c2f584ca87d713c4350876b07d615ea0cac195103915e636c84f10ab626e4197873d098a22d41b4884d101e11943158069024e054c0aa84b309a20cec2bc849907fe00ac49a4a278db213c42ad873d098a22d45fe846494430c441c7446593720d9c1b4855b09e21b64374857d043215ec3258b0508ca049c5df896285fb0bf442246dd8db213c42ad89b9065e11bc30384cb066217ac26a44778ab61c6c4a189ab12c61e1c3bc868308ee0f742bf86dd024e2c12501cca30dd2086432e86630f15139e4dc836706d2156c27886d9092214f419784e7140613c4350821908a917864dc855b09e21b642f04a1f8a3e244a4c4c2291441086610c857c91eb08bc1988bd10325214e2ad873d098a22d442984550aae239e5da89ab160a0d72429c55b0e7a2c145ef482d8c9616f23a6c55b09e2097454c465381a224d2305c6030b7a192c2e3860b10a61234484460b883a005442b45e18476185423784cb065f1b3c19784d08997132c19d446f8ab61b2c26785e517690c6603f851f02ed0866062857a832b26e426283e907c613c43e18825032a18ac2ad86d906d20d9c2f084d113c61b3c24c849706762ed41178233016e19d40c9821908de097418c83ff04ee10d401689290ede085c1de4219904a02dc3e1871b126a1d4410c846d188226ac21a83fe843320e4179801504ee086441a45e190460d9c1b484f10f8620940ca862b0ab6049c094832f06621ff43028b050e3602943858bdf0ea21edc5da85e10b7a1b2c3298b9100c21c1465382028bc326e41b48365176a1b4c2ad8caf0f860fa426283e309ea05244c184cf09a20cc42f0881d0c561814582871b0afe1d441f78b908c0b156c12e8b0c8bc320e433a8351062212340c9824f108a0e3a21fc55b09ea13141f486170bc21b2c4dc833118c909762ad825c884b0d2c18884250de60e42212c6f3172d0dce1b280b90de21bbc19b80bb0c960b444f442dd82a2239c0a942ad8de21bbc19c867903621c244c4429b8e121e6a108c34b04a2323a019c875006620ea068c21501fa24c2065c0d10196104a100cca30dd2198c2128a55125e1d34108820104660a6c166833684231c1458482110642287a0c5c35100f228044c9811b045e2e4c144828a806f062c48f4033855a286401b88f1192e01dc04b819d030205fc3c6803f0c0a00cc161829f087e037c0224037855a01dc305891f03d606dc3f3818903020a7c16d878d192e179c1158911121600dc62f88f4855b0ab42248c96855b)) (q (ReplayFast.packedGroup 6 0x2684028415f869e01d41878827050201f40f88177091e04cc0218137893e2234578407d82be01d41a7830f104e237a03ac36f069e0a04126884504f20e3a021c34f098e190c42283ed00ea010c3d0813306de0d04140827907d5010e26380750c8621141408211069e010c01f803b087e11dc09b813b104e011402a829300e20cfc50485950a4601f4208407587da190c4228281069e01d401f843f026e209c145829287db0a041a782051362209c187c377133501d603a830f13b101d603a84a70a3a0d3c149822f09920844073879d0efe0d3c1fb811b07da10fa253c075099208440738643108a0d3c2478c3b0236209c4d882930efe1e7411783f680eb084407380550992190c422834f0a3e01d461d8761104e26c2247c34f094d104602a8043007e0894434851f0dea132c5038411087a123a267c34f02c5132e0f8851d02ed13260998109087d131e140827d069e323a253c985138110fe1a78985108a05b213dc281069e09ec03c86b506810bf603f852102e90a06140855d05fa28ba1fbc4f507b2184c36a8c5a85170cfc1c7428187ee0a2c1268845069e129c0ba8079050210fa253c28b049a21141a78137067e209c1c74477908a0d3c503897902e10a2e1a7899f145e0a2c22ac079087f1ad41c7443380f2310a1f6c047187a0fb21fbc3f7061e0e0c35743f782be0d3c46f43ed82121e743bf81630f190fae1a7838e865f10dc21983f4860307bc24285a085e7296c270822f04df046c550418b82ba07ac379818b0906167c2aa8ba30db20cb4356835715a209720c5c19502ba07ac0c588c90002218a0c5c4c507c606540ae86f303d61b6419686ad03161bcc1ab852504ba168c104c4890171062e37986ad03d613141a8818b0b3a168c2aa84890dda1d5c33a893d16ca21a41e786b709d2082453d418b8de607ac13780a9031509be37981eb0d5a02e40b38b650d42066a0ffc51b0906168a0d1c51b13d9065619684c502ba065437986ad0a8e07ac0d183cf02fe32cc0cd41a38de61ab42a381eb072a02e424485a30a3a0d5a0cac5470de607ac188825d173e02e40c5c48907ce167a05bc15d0f8602dc3fe812709f22804411836506d20d9c08c882f05ba03d407b80fd0316065440e81a30de60c4412e8b5103be011440f829f1152265a0d1c0b70ffa049c27c826f02aa05744118a0106d21f0c1b382dd01ee03f40c58195103a03d408c882f154208bc41284c50db220e40d182f30d621c2c0ff83e90e0a20d41f1823f0d150bce05f80c100ca1a8c41486750dd619f41f288f483ff1c2c38281ff05c319742e3426f82ba02dc3fe812709f2208c50083690f860d9c16e80f701fa062c0ca881d01ea04644178aa106ca1b640e581d50186031412e883903461a9435186750dd619f447a841d0cba20d212ec6f315d1068e30c8625106a20a41e1851b098106563fe8a0106ca2a84412832d04ca24d41ab806302aa072c061839304ee1bcc3138838831702dc3fe815d0f86049c27c8a0106d20d9c19482dc82330c6c27c81270db2124451a810115a624c40a98151005a09a41f680bd0d6103962b084d0816f057405b881d104607c440f830312760d940c580b8816f02dc248811906361f0c412815d0db21b44376881f0aaa208c09f81f1000200bc41c82eb1706189c351869f08c619342cd87af0a4211c441440b782320c6c412815d0db220bc28e80e50346065441484f50c561bbc13786ed06d21b442aa88230932131c26481f1154202dc1fe846304ba166a137c26f04660574417851d01ca04640d18195105216cc3e186d90dde1bb42aa856110460b8441c86f3153a265a170c62b05c20fdc56a42e18ed21c9420f86590a861ba2137c15d105e1474072811903460654414862b09ea0c6c0a487c3104a1b6419b8aa110460d941b48367025207c437685550ac2133413786f3107228dc56a870b0e52329c498827300c20412137c62b072a16742d082eb0a66118c13886e90d460fd43268437157d068e36c8615047617cc4a484cd0dd9046618d815d098a1b6408c80550c2a19f411d893910721bac2658cc10d9617942d28829099e20d4290848309d62bd4417411986361f0c412815d0db2046441a8a8901ca20bc275849113f203ec3108b53182a2c7a072c835151203d441181f10c4209943ec831b02921f0c41286d9093e14745af8233103e068c1d4802b097a1c9c29980e50b6d068e5fd8cc90caa20e43798b7512790466411815d04de20bc33a84eb0636207c17084910db207c4379802f10720bac3c487b50c4e068c17983d5023218bc11786eb066d0b860ae882f09d6207c24882e11072189c411813f03e200bc175878903461ed4179852107aa16742aa862e85e71f0c41284c507c620a416b822f154228dc1388129194e1c2a170c0150cd21ae4241847d179d09be0ae851d16fa09762a28996832b0f542c989d3041a195449880f50b8210120aec6d9065a13c42ad89b906d20d9c18d825f16f2017c0a4819306ba14dc12e81cb0afe0fac0ae81e3103e20e41378195103a155c2bc426f89e226e402f825d02ba078c36c855b0636097c0a481930dda0da41b3832d16f20d7429b881f108a0a7c0e5857f07d620e4180867506ca13142fd8055087e1b7441484a71069057627889b906d20d9c36c831b04be0cb45bc805f0292) (ReplayFast.packedGroup 6 0xe3c1758ba4814f052403d803510c60364067820d0492127c42e80eb10e608a4153838f05d6272441e8279104e0d0422f813d0e42029a153c07b025a2172114c0eb10e60e4c1c881df05d6209c4e4883c825b07ac40f407b90ea01ec09682cb100104b642e8c8f045e036406782a718da01ec08d803510c60834124812d10d62a6c3c182d9107a09441148a0b10dd0b663158b3680f726b442e40358492217403d82a7006a21ac16c880110ea156c4f1811b167100d615380d9019e2a6c6368783007e00d416f82d910010b7e28c8a6485b301ec06c80cf041a2b1c124407b90ba0dbc06c80cf00f631b454d8783007600fc124849f08220d0c1a2881f05be068203dc07b05b20364067803f0492127c42e811701da26b216cc07b054e029a075c6f30726131c1c840a78492127c42e881f03d61044642819a80f70364067820d0492217442f87cb0086148452181f1107a21ac36b80eb0de621cc43a862706020e3c17580b300f60c5c16c83410266161406c80cf007e31b43c1407b89221484055807b014e2da40bb430186ca1ad437886ef017615842b1845081d707c42908a4307260ddc35a83e706010366124885d09ca141427e83ec819f21741b780cf06860d1418980f106c5033e1a183450626283c1a1831310ba0d1406c82df071e0b64124849f0822046c117846b107a03ac07a81a10336033c0de804488d70e3c021892b104e045c01c8ad881d70bac075862b0c4e188430a886310e621bc35985fe81d70994124885d015a0cb442f87cb167609c422d820f080e11ac379836310e621d40bc8b83148224b4192867901d624ba16fc24910ba046c0e584c905be283c0f18a6f100113263f3881e81b303641c844c783be0f3a165c249023604ec3bb424984920a9e1b7885c84931324124426b8de62982124c2490caa21d4273887310ba02b4434885f0f9620f413582a710de116c331865b103e131c26588630b6e1b9c1f5886b176a13c43a682cb0fee1e2a1f5c51107d5132e32d866310ba02b4196885f0f96132c37385e10a0e21ac3fb8673100201a427f82b304e60b1c4f487b30de1178627a8bb513721d3416587f70f65132e42e86f316ca268417584ff1001131e43480ad09ce21cc43a8249054e116c3e5883d10de207c32d865504d616944b784c710c6132c64c886b14ea08d45938b41063e260c2b08af6898f169442e865b0cc621a4439865504d621d4056885f0f960fa437385b7098e21ac33988010a160acc3fb878b0d0e2512263c4f1098d16de37981eb0a8e07fa263cbb50ab61fdc3438a02854f21cc32a883d098e23642d988730caa09ac0568863054e21ac265820d09a324642ee42a790be13d41ec8901065e028c2b082a68997217442f87cb0ce62004286806909fe09cc117823504720d2408d8a2302aa03f407b87050ea5131e00a848f92321752135c62b0c42218c46c886e8493139c434826b103e131c4378873049220f430a848e898f21743108607098d09ae273886904d61ba4299881f10e6132c124883d123229644d380f5021e199c40084d10bb90926124885c89972174437868f0492116a135c87510ba1ba4056887310d2217c3e58211107a123c437845b04d62d1419e85c70dda1b342d3852b06561e045528bb5010e132c435448f802a123a135c83d10e6217442f87cb10de116c5a2833d0b8e0b2c36685a70b7a09ac19587b9102e021c37989a11001165628d850f0aff19245c24579865a1f2c0b2867d15ba06cc2ae44e789ce21a22aec92d0d3e1a741648557818e249a273c4e710e9148e056892c89d309441a5834289cf132441e89a7103e152c27480f5021e139c40044e98c4e2964261886f07523252273c4c9107a207c31380ad09ce21bc22d865d0b19139e4d3854b0c4e0cb43e583c914b2042c089878309a217742ed8655125a19f41ea863515ae218a268c10b02261e0c0a489a70a962174103820514f60d240a3811b144a288c43144c989922172265c67310011326124881e861f197418744c7842220f2253c4eb10d5123e60089a688ef143c25d445587b617b42f882d1048510fe1148782882304fc43443f78ab22be465782190fee2c121f6c4eb0a0220044358a4310c50fae1f084db038a13621bac61116910d1e1d48aea838b07142b5430f9896187414584270b9a2d1455b86cd09e50a2e32e862918962d145fd8acb102e2bda142c10b022610a2140cbb703a909ee133869e82eb03a4093849c82bf1bcc5b6839682b70e3c1c8890716d904de28784de80eb18fc03a40e7860e295a053c0450d4e07bc559817507ae31da03eca1d105d01d603f852116d50146028813b00860d3c0568a3b190e0d1c1bd8365114a094402280e700f2238c44c871d02da05d402380f509ca145c3638a8e80a3226c021c28100860a141a7827b02b61152021c34f00ea286c021828100fa123c08d813302be0144053803f0f3a04b43c640a780fa281c4ec405180fa084403a834f061e209c1498281040e014431f813708ee0dd405382e8826f01d41a7830f104e0a04021807d091e04cc09b405185020884103804302be13f403e848f023601d41a7830f104e0a4c30182110daa0834028828b0d520cfc0bb80f507d62b4c0968c9a87d723e44f588ca867f21141c282e8851701d41a7830f104e0a4c14082210422))) (q (q (ReplayFast.packedGroup 6 0xc6c07a812f0dd221740f1813f033606840c5818102fe238404a892f0cca124c5818b8c812b08bc1e781e3006a216c36c885f0f96108c32589a7019e0254047837308021e0c022883d054608ec26b82e8825f1e6418d86d90a66128c29e85390da2295432880cf0316217208ec03510b61b64020881f0202200407d8103063603d442f87cb10ea217409f8b8303c6068408c8705038e0474251853d0a721b9c3688a550ca21bb437789a70aaa2b54220859b0a42218c3128160823b010407d87cb0206217c08c89290ede002c0e380f50202200440f887510ba078c09f819b02f2068401a885b0db22e0c349831b0dd2197432c892f09262e341fb89f30da20eec2aa85610b620fa443581650a2e2b542cd80bb025d0466020881f01ea0404400885d03c604fc0cd8181034207e43c18095134d00a64ef8b1e8047008c014827280bf0c8c404404180822aac43a81671002010408e8873006a216c3748541080e017c132885f0f960824597836705ba046408d886b04520a442288c2b01461a5a148c69f0aae1a72133c86b045200d442d86d910be218c28a85f715ba1e5c2b24229806a216c36c86250c1a1864431886f0a2a17da104c31b0db230741564167806a216c08e88730db224c410680410dd21504203885d103e07ac18d805f06a221d40b38209043b2b146244209806a216c18d820d06a2059c13286d910be1f2c437820110c608741148a0106ca0da4104422983f600d442d86d910be1f2c19882ad12d604a44a7421d866e0cec1b281af04130e3c17586a50d3e11c422842018c7a01fc17e89d70521059e01a885b0db2189430688630e7e275c17e411d90ba21d402f8041025a1bcc188803510b61b643748533072a03661b286f10aaa08242cf40d3879e2c82050c2eb04e9017e020803510b61ba429e881f01422774299805f10e621743798875031621ac28b80d90b45028602080350dd2207c29e805f10e6217437983570d59017e01a885b107a010442f862700be2004050867b0c4e1b6418d80d11466083c13489c70e06028e0618b7e8143010401a885b0dd214f42a084071512028202fc041107a189c02f8b4b10dd017e02086e90a7a207c2a08533080e017c42e40a1806a216c498820f042a0c6c36c885f0f96295437e80a7125e2ad43c3823b138a26ec19d80a1035e0eec51b886480bf20f401a885b0c4e24c41078215041a0c6c4ee86930db2217c3e5805f0146034c34f869d05d6099c231833706760d940d78abb071e1bb40b385550b35034e33c88748147068422689a680bf0c6c2d98a55014e24bc55a80d313760eec49b83e90019010601a885b10be1f2c02086590cc2017c41e840714aa24c4373884b194d017e02086610cb2197402f803510b61b6442f87cb04ca04742038a550e5e0c6c49886e70dfe12d4425802d11c208fc10e40418082028a0ddc6d90c2a254a09ec31b0da1034e1918b6e814721cc02f8801006a216c42f87cb10ea101c09e80a30b6621740dd883d0c422e5410086f303e208a443180d3152a125458f422994aa1dcc36c83e9090614842d085a30aaa14cc54986ff07b627ba100c03510b61b643108b95080e217c3e5853d151e125410041bb90ea127c02f803510b61b64203885f027a028c42e87cb14aa08a43978873100219544bb82a704d606ec0c98a8f045e125447042a7880e217c09e80a30b661f2c43180d30c3e2a545238495102508a6367832106460edc258405f8452101c02f42298cb20106325804110e60ea443a885d006a216c36c86ed096a270c2aa85330de6207c0f5859f01b311f44d3405f827a217432a885f045220f402f8873014625dc153826b01b10a9e09e885f00be028c01a885b1386170c498405f845220f401a885b10ea217c09e87090f361dec3e5865d023a059456e836706d22b5402f8bb30ac9017e0a4805f024e06a416e427995aa25ea124c0351512216a114c85f027a29543e58116823b00d442d886f0caa107449886e7041a263a06ccadb10c5033e37686ef06d21592020c65b10de1964439864b0c9a195401a885b0db224c410685df0c0618ec00a8953107900d642f87cb10ba092406c803506960d3441e88010202010420380cf0caa045c09e8a550cb221cc37981bf1386083422d83a9023a180c2ef413d8a822c8a08ec7cb10be092406c803510ba0d2c41e834d1002033c08b8655008202b408086590c9a192c43986f313ce270c29e887507521fdc37785df0e1610bc00a41178dce2752067c24901b2217401a834d100204040568407069620f4020832d10be1f2c37485410a7a1bcc43988750c4e148c5a585790cf21a0452a8745014e02ce18e8325115a091c4df40a7815a0cac1078ca70e722dba020c249006a21741a6880102020d2c41e804110de2ca43108cce8083092406c803510ba127c208834d10020d2c41e881f06de21d44d380a7155607ac5b282eb008213fc43184791552167c2d180b30a2a0f9a020c2eb0492036401a885d069a2004053842d015a040440f8407093e10441a5883d10be1f2c1068215041e11340d0819d01de05fc08b83cf008221cc2ed86270d3e15e41ea86a50cf21a044318471125e2b0408e8a22814f1b9c08089cd041a290203dc3cf072900d642e836f006a218c42e80a71002010c41e862b00f607c406c80cf041a) (ReplayFast.packedGroup 6 0x32bc3c541958ee61c2a0c9ca1f1592274a0bbcb2f0f6505ce33e829082e30e745a683bc82c301941fe80c502a905661ec80b509aa125c0928962829f143c26c411d8ab21bb208cc2d3085d03ee27e853d037e08343748347138503960ed81e8810b05c4042817281ab08845d7409596ee1bb2047c8eb03262202020c4710d4900460088863012a21a4020881f049200444318095035221a2020c01110c6010404a8869103e0474400811910dd010640f801110c602544348547011d00d619480f70dd2171c29f8b0880230044435803510b6065402088690a36035417e886f103e151c48940d5808221a4008886b01aa13e4400811d103d035601a885b01aa21d402088690a360044435885f0f96058440f8873023a200460e812706d20d9c07282dd10de03d420240d5808203ec43440418596004600884e50a220104434401190ba053c100886900821414400887502ee0f8426d8139027e207c06a835102b200420bbc81f10ba099c0208505100207c409f859d175a155456e887281ab21740f1839901aa0e4c413817706ca08a20a7c14f04ce21a4100c81f0856269a02fcbf900be008c17782ac83831a4c483414f898a217401a885b0db21f2c379887510e60704301814f07c20f941ea883d10de197437482010cea0b5c117803510b609bc26d42018dda1bbc34f81b30a562cf43cd80ce829f00d442d867d029e19f4301803510b61f2c41e863d10de19740b2836906ce0a420e0c2f310ba1bcc4398875066e0f5c01a885b068220f4306867d10ba1b643e5816506d20d9c1488be50bda1bb432a886f0d9a15544e988690082141440081f115fe0cec0e0820086831b641ba433b90ba00d442d86d906a20dd441e433785e6136442e86f310e62b7c43a42f390ea00d442d86d90c8225541794011802220f2151c9ab121a15cc34e41cd839a0da415143178a8a12ea189c69312ee18fc35d4301824e31ca13cc1c704f10bf642e86030c32181c30f862110e6218c41e86f30906146c474870d03fd0b7e28784be8597129c02042ad86362a844c981af14d61c2c3a581c71852307a153cab917110a8e09181ab0abe06d2145c3b90056009c0ab42878a36244a0e0c221087d026e1c78365017202ec4bd4011806a216c08e88690db2070414380110de621cc43a80410dd213ac32e886b10de2ccc550811b02ce17da008c28704ca047443481e3006a216c36c85a3175a16742318479090a21cc2aa862700821d5c2758b6510d60bac0d086a50d4621d404d865d0cfa0044319886e850f0474434826789fa01020e0c11d10d214f408e8869050e21bc1f4803510b60a2c379887310ea01042a08539095213ac0e0886b06d22ccc1378266851700d442d81e30db2168c5d6859d08c6121443985550c4e1d5c5b286e719190a1e01a885b042e24c42548040823b0474124c54b134d05b6619816c838300d442d84eb0a0221ac4318a81107a09240e0886e849701e405c4229821e21a441e804101ea043c124886f006a216c43484eb0a0221ac43181c19666264a0b3c67d029f2b742aa8608825f07042b5411990ea1f2c42f803510b6025443485b3025e0994114831b0a0e1b64279861f02ba059c65186e90fee19743318457043215ec2be8caf0de21bb44a18a6b029e1ee40e38119105a08fc55041678a6e1b9c0b342298636141c36c800701ee230408f86c902a2280451482cf128602945768747048a1694368849b03da14fc2ba89630d061bb20f6cca30dd2198c552414f863613cc032814f1345059e374853f16121b442e388590e45046601a885b06361b64279861f0232127c42f87cb023e059c0a581ed0e0e1c0c43a8caf0ab207e65848c4483db00d442d831b0db21f2c10985a90b8e196c373887508ae15f20b3c03510b60c6c27986d910be24c40ab82130aee21d46578702825f21bc01a885b063613cc30f811910be1f2c41e845b00d209fc625854f05162e2c11981c7126a21cc3b88b9b02c20f7a096c7450e15023e01a885b023a20040d4886f025a21cc30f8119093e217c3e5808f10d6049c60e8aa1059e21d4072c1270cba1b64374836905ba0ca456585c7067a1e0436580e4811f207c42e81eb006a216c08e88010db206a4437812d10e6197418d84f30c3e127c42f87cb0a1e269c21685e902ce21d4374812f0b3615542b486f115ba1bb41b286750cf21e0429686d10b5223b441e8827071e07b40cd819d06c6042c04783f10f0507b60c087830fc2092c1438361041504be2208587025e06720b3c1eb0b3a168c2aa846308fe1a943ab82eb16c904b60f6885d02ce143c4d3847d025a168a0f6c6f310b906a643a8919023a20040f6847710d6296401a885b024e04643e580f5035205440a98065183a0d9c0ea41ed806a216c08e88010232246436c885f0f96130c07a886d03da17742ed86550c061ba440b853f134e199c439846d17da26cc20e84fb107907b601a8afd10b504be0e184dc823b00d442d811d10d604bc28e819582ba21d20c5c6550b9e2d0c34e416790d6058601a885b10ba207c0ca8874823b047442a40df83da0c5406f41198232143440084e5025f12fc08ec10f103d046628380fb8a8e207a04ac50100830464020842d134d010643a885f008203ec08187cb0e0a071c39687ab0f320474439803510b61b6440f81011002)) (q (ReplayFast.packedGroup 6 0x52c1b286090aaa15a43768911114a07c4379807a809f00b401b80230a2e059c019c0331149008e0488037005a052411d86150db2052c0dd85f312921b3402781af01420a9c59e873100460f6447080e30181008e0a5823b0c2a1b644a481af055e17cc027802d029200dc15382ed0e361c44136806b004624c2153c2af0d3e1a8c33083ef08ea273c15342af85de0aba060c3ef0d4609b449840a1805a00dc05081f10c2a08ec13a82eb0022030401788eb10621474094c5471205030636c8615047602442f9804f04ea0bb40a58949035e0bbc385827314a204a465340a18c2a08ec048814b0db217cc4a481af009e06ec2d68a51006e226c5ed8129099a1bb40508abb04e9028655d869f0d462cec33080c10ae1024602a8091002223ec01b802d138a0d9444d81f10de624f2048c01101420dd4048802d006e1b6430a823b17b6224c0f88375087e27141b2893c887f1bcc4494091806e00b4290848315ea27140488365113e1bcc01b802d113e25a449e40a186ea06ec2d280a086eb00dc01688a303e20dd420bc8f3027e0f6e0088465005d0dd630a802d0db208ec5ed8091121200dc4698b5b10710c2e3368b5681430dd4050830b11dd0dd601b823b0c2a1b643798c730be6133437688a481431b6430a823b17b600dc01680110cd20c2c4648521090618e420b80a10d850c2e00886d90c2a27141b2823b17b600dc016830b03e224f2185c13f10462eb4449417b842e008c46240378db200dc272817b047618544a48ab10be50bee17d801082f708ec30a8949006e13c40dd86cd0db200b40a485070be60f6c3bc873311c2038c0a581af009e024427e88f911d6232c498820d14960dd447d414b8c2a246a01bc1bb0b5a1b3430a891b047625240d7804b0db229440168149006e08341388249167a1cc40a588e101c624c20a5c1af009604a421f4037829600dc0dd85ad0d96185448d823b129206bc02586d90be62944016814906160dd4094843f02f609c221fc2c905de1c2c382802318450dd630a826506ea0b2417789430ef20f6c1f4846d001a1a7432a85d682f706ec2d58615123608ec4a481af00961b642f98a51005a05240bd812906ea02fc55d811d16610dd65e586a307b611cc3bc8717054d05ee10a81bb0b5a1b2c3668615123608ec4a481af00961b642f98a51005a052465381c70e6a1cb447080bf099a1c040bd85370a61028602c80a08617004411d86150492228c194895b151e20e447981e3143a203444889b5003d052e30a891b047625240d7804b0d260924106814a849309c44b882c90329052e00880370cd200b42f1830b057a052c14f884500020536268882e829700dc334830b057a185448d83650476252408d802d0db2078c4a380330dda155414f8374806f024444f8615123608ec4a4811b005a09940a58037017625c4106845b106a0eec03b8a1d13961e3c049895f130e1d520a5c367121500de0dd85ab0c2a246c11d8949035e012c36c85f314a200b40a489430c9e1de43af836d160a057408e83db113a258a016c23b0c2a252401b86d914a211ac0a5850b0be623040258123037616b448d814d059210fc1ed854f00d211a422f8a87005a0922235c23b0c2a049c4a4414b806e052c11d86150db223044a48a51037617cc48d804b0b5a11a428683db0ee203440e344698c2a08ec025814d0592048c23483db0ee21de40e3894300ba008c5c744698592048c025854f032a117e0618329147d065605287ac829708ec30a86d9129229440dd891b176e065402581230b5a14340348b130296055c17681d4832b185411d8bb70db2230452881bb0be625242d6804f029a0f6c09182ed032911361ab8396887f1dc43bc81c71286008c4f3414d96262cec5e2414b829a052c0118b9d05921c0a155c2eb162500de01b8091102900de01b832d04ca0d5c40280110ffa2a340f586f3138a31cc40d881906ca046c56e838f0aaa26f43c44037865a09941ab89c518e60d9408d843f101e00443fe876b100a272c01b80770f520e3c15589b4887f1ff4402843787760042217c1190f650bc62d2867d0dbe2f94348811d07b61de43b987590cae1a7434f847305e110ae35a83908763120c1d888e8861b0c3400844118cd20042202c9510021100607784c287ef1b5452742278c7a089c4db43f195ba0fb6308867d08da11cc234855b0abe25142d589e916ee19fa01bc077006e1f9c48f88f1053e06040c48755079f239426143bb827e2aac50c865510e200ba0dac3fd184e0fd20d5c55f06d22eac0d5873703690c5e28d897d078a0c5a04ec127180a02721dbc12709da054a111c22300210e1e1c382be84c70074009801b074d0376113801081af122c06e80ab01ae26c41314375937a01121b9c05d04ed0d8612c8044868f10a42a643458c4a2b3a062c0c5153d0d06552876306d508a629b8cb7102d02fe29f8b80804f11b43bd89630ee20f7c4f083fd017e009c05e8229135e05c214dc40705362c2a19dc50f10910cde65e867d023a19dc2f681650be61b2c2d682cf0fee12bc256845301fe1a7421b892e85fb32bc10c8a6a85e716b411a8c3e85971644008426f8fc60042133c0ff01f22c220aac0c302a9092611d86e312a625242d6870284531974567422186160042100c6e90d3a1bb4299859883d319c43dd41a98432) (q (ReplayFast.packedGroup 6 0x7e43fe8101039614140a8811b060609943e182c502de261441089310246083415e8655049220e4306817283f306dc18181f1112a05a448341b7907607e40db87fd0ce60c8c0f88831039614f427e8956836f07e4196883b103a185441287c30a0a040420381b7107219f429186591706045c52a41b7820214140fc881d0306088400081cb02a228fc08d882906921c544cb8363055e2aa40db82bd18a206120fcc83b103a060c41080bd0046271441c86eb0002072c0b487fd06ae304c07541dd8d9604620c1c36506de2714410417986562fec44486e88263208c0bc87fd108a0be41b8813082f3072c2ac85370a1615f2098c823108a07740b7836302f20614077801b06a62bec4174025864a0ca4132883902d21ff428587c3015a06ec0a88157004a060c414889d00ca06f40988537188d06f60ae855b09f626e2098c11b04ca1f0c41281310da206f408f88bf0ff106f60fe8b090df504c607487230e3e1ccc3ac892912861c2409882f5053207ec1b3868505a9060e194883902d21ff42858157004a016413281bb105e0544192820d04421f0c41280ad092618fc41a829500da084c1a586e9102e1fe429f80b7023e1c1c0fc406d8a16198c32d86e70cba1f0c41280ad0fee029418f80f718960cac2dc85bf0b861b4424c849b01d207b43bd815102a61c5c3b882fd039e15dc036882b07ea0f7c34381190ddd0296056850b0fee060c21c8559023a0b4c17e8219014a071c3d987b7055a08fc2de418394aa22b4056850b0fee1dec17e8813139a115a0b4c169030619542e081bc82d31a4c0b483230ff20d9401980b7000220c414b882e8307060c349816906461fe4110836305420004019882f016e20c4289830f115e1e42187c11113ee2e64260807313da0aea14bc5130c4506f620888350caa1a4c0b483230ff20b6c40e8621151200040198bfb01ea20bc05b83a91062144c25e4183837a060c124c2af132d06f6349816906461fe44b28185037a0004019882f016e22ac41841838d2605a419187f9044203c40c18249057e05bc1ad8997008a0e541c784810de6037c097803302d602dc26e8830849305a400d844b088e0004200882e82d3088434981f1108a07740b7837106c60614078801b08fe0abc019812f08822ce43fc815d10622bfc27181690a320e4c02384d7067e17d435e42318c36211a116c62d0645081e13285b30a8a127c224844b0a6610b43e18825015a085c6258823061e20e411083750c42142c14b8ca305660aec103822d004208c43fc8587006625ec0d58935049108c6196823100650c3e10b830e8463085c05687c3104a1fdc2cc8a55125e20ac45682308b3310e42ac84fb995e1eca12dc4fb105108c6118825a8b230dbc22d42fb84460bea00bc3110696005a2c7c16f057900e601c81148b0f0c6c3fc4585817207cc450457b882217521c9c39311860c5405c43938726284c461449d893a29522bcc20d057515c60c988568ad7073c56a430b888a112425d401186160042113c22700210e1e1c3801083d307a400840e781ce00422abcb710021153e5b080108a6328b4008452d936a0042290ca19002113ee546801089f3225c0084305860a0042276ca310021139e3a78010899b176400844cb8d560042000c0010021132634a8010898f1df4008405780ae0042206c40d002112d646a8010896332ac00844af99120042130c261002112b648e80108953264400844a7917a0042251c6f90021124e61a8010890b191c008447f8bce004203bc077002111f6466801088eb163c00843cd879a0042239c861002111ae3dd801088d33344008445f8f2a004222dc93d002110fe3e2801087e724ec00843ef8f1200421ddc8b900210dd659a801086a722a400843238e260042017c02f00210c265618010860f1a24008408d811a0042045c08b00210a7614e8010856f0adc00842a98552004217cc2f900210bde17b8010856b0ad4008409381260042150c2a100210c0e181801085830b0400842bf857e004204bc09700210b0e3368010857b0af400842bb85860042157c66b002108961128010843f087c008422b84560042153c30700210a7e184801081f303e4556426d824e08dc569832106460f7404e8771076e01740e341ad97aa0f5c0d6424b94fa23ea0c9c193107106fe1b287f5017106ee08081bf0a7a1a5c01283f28327228c0c988f302f600441dd81ea8327228c448819316ae152c008897712c1064e4c0801083230d94125816c82f7064400841678a26059a0b7c29f0021059e25d88d108c20e920a5c2d105a6264a09ac1b318d1030618d80ad142a08ec0bd8a8880df142c28384fd1006220443e8b990a0e21f427e888109e2220c285880300de20fc41080c110ed04a631e899c80df01bc09484fd1102141c43e850b100604d40c98886826b2c743fc406f84ca13f444084f11106141c43e850b1006139403787fb0f4a04d4084816f12e60d4c0f1882080df04a403784f11106142c40184e509be136409c856a825313f4440850710fa142c4018b990a16200c27888830a0e21f449080e38ff61e92069c2bb0021030e43b8051108103060878a80817b19f401140a182520042048c6f30aaa15a406986f080f72c1405e806b818609d2027c8170a7e20aa016c0110f120e52011c04f005a00dc01185170db2) (ReplayFast.packedGroup 6 0x130c56a847d17c20452027c073107607e43fe81cd007620d418d84f3013220bc05b86d3104a1f0c076806d039e1ba440b85330aea118425f8caf022a1c2c02780e10b4e20da076c0731076073401c881d007620d418d84f3013220bc349882300da00943748bff126101ce04c882f107602dc4188039103a0174411822100761bcc287825d16da09240b78a61057a08344c6807280bb20ec3698823013220bc1b780b902ee20842aa80b710620174379850f03e62d9a02ec823017202ec1b7882110761b4c0bb81350f860d94377814b0e16250c50086930b0e00ec41a8099104a10e40f681f90dce1ff40278175176100e602e8099105e20ec01c8821007620d4310882301d6085c54480f503f21ff4068806d050501764118169007209941ab403984ca208c02e803906de323c4d6871506c603c4507405d807620d410b882306de1884110883b0f8600e40758c8f135a0e3c11782590236072c42282730ffa0174285815100da04c401a4039807620d410b882306de18841328221013220bc3e1834d0ffa312c0a681110ace060c26180f50b1a0cac32a86630d9a0c7415d85c9007206f40768ab7069208bc5e04183807620d4625821710461884110883b0d26026441788250f860ea42e48bfb04921b342d386630dce0aec27980a503450446411834d06de00ec04c882f18a2259c08883ce829b00ec41a8099105e081c4cb41118542081450840b38a3a0d444ed4087875227d40c5403b816620e4208803b01ba044201dc14d016620e40568087104603ac40e841104421bcc04c882f03062d4422d8b6d03be05bc1b18387057a24640c2803b154e10020d2c36502c902ce0d286610cb219540a6860d0d2602b40438823013220bc41287c31076059456e83650aaa06cc0fe882104061ff4104881d05e602cc106822b04461e440708227106215845988373125d089e28785ee84130374181834b057a05bc0ad41fd813220bc05e80b7103a20c406e8baf008e053a0d2c14d0c1a02b43e1883b02ca19f456e869f03660b242ae80bd052105de1b286f1107503ae379858501d505360568087013220bc48c81fd132e151423b8a59050e2df41f188290a3a18dc20e881d058614b42ee8115041a06f2088c63b0bad021e1368087016702640a64087822220a44118825041a03741158223103a1e4407081bd010e0d941b780b91076208405d86f10166264c2af86530ff9021e0888829041a037440e822304561e4441181bd010e02cc410834d026626b2043c1111052083406e881d044608ac3c88823037a038431585070b66026441788250f861ff427f82d900d20bac117817701fa0694410835704662e2c1c78087126a072c3b78c7b113a0ef20d2c3490282149c48c84c082ef0b6427f82c70a0e1f0c4988a23150a279c0bb81a512ea26e441d41bd9046026441780f5021203b449887fd10420b641b78aa2822302644178823078604441368a97037a130c07a88510412083406e822b126220743c88821030603bc07683630e2a0d22104c099041220ba0dec099105e089c25c80f50a6609b454b81110ffa142c41187c310761fdc138820d01ba08ac111881d0f2218544f3818312620cac0de88210d9a23fc4184271813220bc104826d8586265a113c551013220bc1e184c10a2220c41618601155220e4638883a84130f0c2ee4111813220bc1e18bc9013220bc1e1811102120bec3c841fd813220bc00a8c01132d05ce4a1879e827311b428383fe820710243c084310aa503ee208863081670264417883b132e02dc5dc85131061029e18182268133208c07d80a701321ff40f8817a8133029c13280fb013220ec4118b8302e620943e185050202101c1088821041224c40bd836506ce0da4106830303962db40ab824f02de016417482bd051e19d432a86030521029e07d809910762e0c0b988250f86207431381030ffa14140808407027207f452a8745022e2d2c29180a70d0202ca0fec6590cf2148a053c0a714a904e631380ad06361ed410480d11262083c134870306622eda081c0fb107604fc4118173040607c4410802f016e0fbc14f88310ad204e428b859d09c20e245de40fb813220ec4118b83015a05cc41287c30a7a13f41148c5f155631bc42587f70cb220c452a80fb103a189c15c8b31022e329c081832712661ff413886730466208207dc09918be20d43498823120e05cc181841d112a2cac07d415f8cb22aaa04cc823107602643fe81691071026604c881d10720c440af81bb8376072c017415f8132207441c831102e6057c0bd837f16da07ee26b816f0bf5057e41c8099103a0c440b9848d03f61b4c33a84d70dde0d940af41fb8de61b0424480b901d5026641c80990c061884315883503f620a40568173104a1f0c2828101104604fc07d86f30762120c2d18515106209b42c88820813320e40b981fd002a0a5410682cb08220a5c3fe8101104603ec11086f3080a026415d429783f220e214ac295146607ea14ac173002a1b3c0fc87fd0a0a28d41d4857a840707c419141fd84ca20d43ec81b703f71ff40fcc169104506de282810116961b9c541405f842e0c6c2d482331326080c166805e82e7208c0db82650daa20943e1817b039607e43fe8505107605cc5b6853d037615f45368aab0c1a14ec19b865916ed05ce41d81b702f6))))) (q (q (q (ReplayFast.packedGroup 6 0x227c01c897d012e0a1c0ce835f02fe00b204cc35103c6066c0bf8827013108de080831b046e01a41db438795ca1c0c511437f8b3e2b2435f43738a6e15640d44371850a025c0d0435b84e21cdc0a8434381261e3a19fc18100490cee36c87f284df09bc0ec81e707de10aa19bc1e700890cd62b18561165a250c3318c4f03d90cce0f886f30b4106a63fb81a8827301a409c408b8116112421e879305750c9e049810d03410c76039850f00720c565eb81a086171b3464c42ad86160ab2187c50f05350c2e4f681a085fb06040cd42f587ce16820a2c50f02890b9e173805285e7227c1d785010cba187c3e9874116a62e344b685c485e302340ce42ed811a0682170c19d05520d8a16ec51d01b601cc25f42d58cea0a42166c10b097d0ae61ec84f707f50ac608581130f450ab606d807309790a760bf836285370c2c5dd41c5838a137a14cc1810f450a5e15087a2844b1c0c5008b2f04e1087e10f82250f450a5608681070f4507261bd817f039106662ce8a7103b60112012c199004906760ce80248337066c01241db83b60092143c5490049075e0eb802483b30764012408d811a0092049c0930049043608680248227044c0124187830e00920f3c1e7004907860f0802483c7078c0124107820e0092085c10b0049025e04b8024850b152c012417f82fe00920bec17d004906260c48024830306040124179842e05e20acc73d02b10a0e583829a84fb1fdc17e409d8dca0272138ca7905b908de372823684db1b6c1f8426b8db60fb2067c6df019d098619988f484a7169422c40858da61bb2007c00f0109092636d846e848f1b845d041398c4a04e211ec22309a1089e1ce8b4e8417088423242098a1a28fa103c1931109013e111804e83fb0c4413541f9854e12b20fac043185d004620880108373064c19a41978326065a084c50d0371014602887db098a0f8a042c10901090396072802483e7012c0268aa10f9d07ae05483050116089415d41df983a22020e1c51b090618e457a8c0104c506fe024804d04e505de18886f302ed064636986f3091207cc5a8809106ca167c37785330cea1ba432a81908343068401240799146100c208802500f22c5a0b4c437004901e61e08078821f1d741b54079812e2f0a03bc1b9101606fc43e810f108e0d4401281e304c201dc0b483650172287403c410f837e21f40dc880b09ca070c464810f126203d401281e300ee20343bf85e911b9043e10b88cf004a043c0f18077101a27dc3bf41c38372202c27e802503e205a20dfc1b9101619cc46584f1040506e6285887b00e606e443d850b112606f601281eb00ee103400d877e8373224c43d850b0a8a00940f5809700ee0a140d041ab8a8a27ea0d1c0f500e60b7a0c8c489062a1afa0c5c50516b906164ff8a3283071fbc610417783e22c620b4c13f0a4200ba01bc1ab006e05a437589c482db04fc479416996f232bc1ae415b8bc62102099c225095102160998084829b144464f413587860bea098c0ad026a1cdc5ef411593ba0092088cc71109d03c608c81b305210286050882281df0ea429984bd01b7043c01240cd90ce009205bc1cf1856055a059c20f046624c45bd8aa0813306441c7407980f205b2039c5470049013e129829d041500ee27782b0807307ac012c04f104200ec01c87d9103a20d401288390c32208c04c882f104a1f0c58e865d19262c445a2842706de10d43668179065600ac03987fd0ece0c8a039cc4b038e2adc3a182d909fe017e1768246809f00ec41a80251072186401c87d9159620740568099104a1f0c544804f0ffa312c0688c931622017c21a8ab711da20ea027c025107200e440e803b106a1f6418d8619013220bc41d80b71062144c32e8178807300944118099105e00e43fe804306a2208427c804f07e6241c0f8404f86ca02e41c28a01120e046c0594039804a20e401d88350c3200e4279821b0d9a0b8201cc823013220bc027836506de00e441d8821016e20c42878622809f013c0394039804a20e4411803b04ca02b441a8619013220bc41287c306ca0dbc05c883b104202ec05b81cd170e10e418d81bf13262804418811b023e2794414846d0072197c4b1823d125d01ce4118025107200ec06688210606099441a8619013220bc41287c3107602dc4cb88310cba1ba4216805d0a662894414850d00e6036c40b81cd052203b633c802681b7143c23b8567061627b42bc4073816e20c40128839007620d404c882f00e60cea066c36302de0c0c1a5815a809f0094411804f06960d0c181824d02b501ce0128839007620d430c8825016e2fb4178406d86d20a42027c1490386208402780251072208c01d8835013220bc181883b016e20c428784dd09be25941eb801b01de2f942a284db097a0ea44f684450af2324a027c04f107501760a5869f058e0b244c9404f8292070c4108025107200ec13288350c32026441787c3016e0734097883109c613741eb8511105211b45cd865d007326cc49386a4804b208c1108039103a01740128821084a08441a580431442323c0dc824d03ea014c06680db04920aec13e86bc804b00e440e8823044220ec3698693007620d404c882f104a1f0c05b831b106201cc0fc87fd09e6073402785111052187c124806d0dd2205c01a85331262083410980250576073c2ba89ed0de2) (ReplayFast.packedGroup 6 0x2b2c19e84270f021b3429581790dda19d42ca41238032085c16c804d0656006431082170d9a17241ce84ff05b2082464c82c7115a1d4a036c12310820b7403680758a3601cc20a406d824601d434981330ffe006432e87c7093e042432486e90a6600e406c81450a1e213c036883f02c215b42bf406d81b200cc18d806d183a0cec33a86eb04c1051600c831501ea044c085858d0f0a0834150829b1776025c1604123828a048c18c82a88247048c15481448247043403a80190cba051428d849f0dd214cc01c81f301b20f9426582930ed609cc33a80f100db0064019865d0c32017403681228527068425e819b012606041d242738216044c1d380ae82470c6c00c865d0c3200cc3698b250dd20ce43788b87183a047c091852b0aca1e043cc8c2906790516156807500321864019865d0dd214cc0a288050fa6036426582b103d2039416282f702de09cc43b84bf0a1e226c60e836506d20b542fd42738142143c0b041e98342066c049829882c305bc3e88379054a0d8a0a2c075003219743748533007204340f980d9099605140d0819b012606043de4145803200cc36986190cba03d43b5810b022603c408483a700ba0514243835a81e3042c08987a481b3006401986d30c3219742d2867d02ca03c456e407580ea21042b881ff055a01d442080750ae2088437980d906ae153a06cc5710de6088405ac36f061901d62b880b50a3a036403f807508320efc13140d9855a02d606c82a901b215c405a827303d200cc40280190b4a0582139c50f014107a61f18355113600cc40281090996123436982a710ee307418d812706ce0cec039835b045e03d44f88c6b05261ef426b808303020394178416182121b4c449889b10ee0f641238127080102d606c8571054e07a405a837b04a21234153850f05a2132c03984750f46042c17e40b5865a00cc40281090da6006424f85a50c0e29a4139889b111e224c1238c9907b21a1c34181030dd2198c05a8561066a29540b088ad106502d61ec86d30de202d426a8497024a0d02139c27300661b4c4028109008e143c26f84d902361554657835b01ea0dc458b4273808e165c2c584d908120de407241e981b215c40f482e904e60dee1f187f085d315c406c81e904a20a9c168c0e509ae0de417441e98066201408486d3054e006424f85a50c0e29a40f482731136223c44983d914ea091c16886750d06040c37486550cc61afc23183fd00ca0cd40ac42738a1e09cc58b41e980661b4c02382a7080a10241b2837b06f21bbc022867503d1102600c85a51136224c53a824701ca08bc33a82e982de0ba2202c0330a1e13642aa8589010a19d40c386be880313543758bd481b303642b8417585da02e206cc0330da61bcc039830f00720362083c03300320c6c27986d30b4a181c08385370a7e1b9c34780350b8a084c1138ab70d06047c52686ec820f0c6c01980190da6169436886e91946198c1b981a914aa2ddc0ba83f70dd60ce203ec57103ae213444c83510442078c03e810683af05a42b8884112ee075c0dd880483af14f400c802f0802224c3878aab041a19542c781d68803072c2b7853d09fa1ba42c0865508c614c20e2c1c509b10c26022816f06c501f605c808d01160c2403e431986a20c620d6c50503590fc636f8ad50de10fb63208a4914b50c660f1831883ff1bcc01c807303fd0f9e1cc839103ce02e21e7c0e902a109166438336825b230408f8245145204b213cc6d3063602cc068827887870d9c35843bd82260ede085801e876306241b143af8cba205c30c858d01fb03f419243938f8e0d2c0f9438d86e22d5a060c2170c4203021c1c9ff0b8e1b145bc8b0886eb025c22740c1920a03021afc30311290cde0ec8336868f213402188808633036c18c434388a616020f0c11b0305075e0f081d70089087e1a78251132a087c4cc4325806a1632145c50b102e1ba42e685c70a7e169c5a6828a862f0bc456681a08373006430c81b8861f0c0c186424b8496222a186c039072909ce2a289a480bf01a44e4805f04e50bfe11087dc855f0d3413741ef83de2d9a156c11505590aa628d80a084cf141430c865d0e82099c2e2429d822a0792118c5bb0942081605683250da107a61868b16830f0abc58b40298d96125417f8028828f04fc0f241338032248c1188570821b0d2c1b7802d190e2db2069c17f0a9a01140b783748033043444f801901a60e141c681e703b201140b7836303020624099846b120d034e08680d3113e00644838221028e042c089878f054225f41578097057d051e069837112f9043644f810d03ce076402283ef01a602e40b78363030206240c382bf026607a41a9866e826704cc184878e821b034c44f8147021a0d7a0a3c89f072a051c1f782a10539051e0698343021b0a144be40d3913e00640b488ee811702340d08025030215341ba808b01a5041e0f1838f07de05fc1b182a1055200940ce810d020e0d1a069c2a1068d00b6181834b071d00661c9838311de01cc44f8039005a0ebc1a1801905420d8c0bf897d062e0fbc04b838f0612034c15f8357040a0c3c0a3838086870d0c08581130f1d0ebe1c182dd11dd0e4e1c188ef00e6227c01c835f81720d7c1784383913e00e4016813f005e0fbc1c1838982fe0b821a1c19b034206041a142ad80e6147406d82ac805b)) (q (ReplayFast.packedGroup 6 0x7340ae850b0da6186432e8229017e03b41d7832901bf084c06f41538066009400c800b0c42142c10b8c4b03e60ebc3fc80d104f20acc29b853f0dce0e0a06fc00b0a1600cc06080c7823e05445008153039e0f0a060c04d00322c2455b85c4808b07640f383ef017201140b783b1057d01f60ec83ee804b013401280df101d009605180250032169403e80c70c0e03043ff83030ed605d40ec81e7008a02e40b78363031211a2063c02500fa0304063816b0015031e019801903c6036c1b886db0b4a0c6c36880c7064e05b41e984c282db036c28f84be818f0064005803302ba078c06d8371009a14cc3748ca30cc62b841f98365067210e4074849c8183009400c82170d1e030432e87f880fb013400c880f1102030403e4025804a031c11680df8ed605d40ec81e707de037a063c025009a08b4407402583e6013401280ad018e203c40187ff0ed600cc005815d10220c0c026880f003205b4405861f0a0e03b440c817503b2079c02280b903f505d61b8898a81db00cc00580190cba11b4114805d017e04c4076869c82db0fac00540c7804a002c063816b8ff2022c41f40c78066002c0ae80c700f9043628982630389034e588801880fb0134005884d00fa022e0e0835e8093044c08587a8804b00643108049004a00cc369801910060134407862104ca022c3b583571032088405a80d303b2079c06fc04502de0d4c4c540d382ea0e3a05ac285131500960f180b500320134005802511021fe444180db0cba144c1f586e90a660c52012c025018f078c06d837100160266131893f0a260712045c31b0032085c32e80c709ca05e2012c1e30032002c01986210da6013410b893101ea0094479887f017e031c40b8507044d009602682210132002c045804d01a6017c01240c78066002c00c865d0f6a2b2c05f8229151627a413040b58032002c019804d02ba220440187f901b6078c32e86e90a66066c193818101c501c639780710e09028e0f1832280e308cc19088e0809b0134132815b02d2002a026c00b0032317c0eb402987120fba005c01900e2013401488990072002c101888101be21fc3748533042e24c407a80998342017e04b87be80170064038862104ca0134014889911621fa401986d3101e08d4479887f0dd206345a2821718962fec5658427067a1e04366852b09e61bc400581c7156e1d1c0208ad500bd01c60268029109a226401c801900e20d1c0bb88f30cba1ba429980990512031a038c04d0052213444c80190146187c0dc88c900e22b240fe40a380520134426880f1132043444080b5007222c43f480190dd214cc03888f301b2132c0a380f5014613940848a670315051e0d0819b012606043d040a3863613cc4988213014501c618180390de609cc244808d00e20c5a051c05d044a30ac0518156816b00cc014804d113200e443f825d084a0d940ef88eb032202e2014c029022a05ac0a34029803202d410f8019016a05ac44787d3100a18845a980290b8606da014c6210a0a32fc0148b59163d05ae01c804d0462065c06f816d07b5037e01980390da61bcc075845b04e60d94244808d01be1bc40b585550665065e1188019016a18841328235032e06dc40c423580721bcc2c8803300721b4c11086f3089a09cc1b284890dde1bc433a855506fd08c600c80b50cba087e374862117f612ac5a5421d8a0a1b4c1ad40b5843a210400c80b50ae225dc01781cb022a0394402850502022b6c449863f0d2e054402c811b043e093451e421f90ee0d542698930816b087442087d300321864179865d01b2224c37485390a8202d443b821f100a334c1188266816b087409f8235016a07944024133852a07a205ac0190c32087418d89f90fa6223c28281011602312409983b5167e02d211ac0190c32087418d89f90fa6223c0e5811501ca20141628505020228cc5808697042630ac112421d807208740008570843b00e400c865d0dd214cc0c2c02f02ab0a7c1f7817f01720b82099c50500661b4c00c8101030a0c6c10e40b58a0a00640198cbd0c321b4c05a89cc824719d42ab40c786a20c0c1f98365017210cc4c940b58032084c0198c29038e24bc32b8679170e2af434e80c715a901b63e9888f135624b2026c073016a0a7405a87d3111e04cc019806d003218844028217189608d4272850f0a36226c449806909fe01343fc812702aa09e2026c01900da02d410b8265100a08d428d889305b208bc27f82eb0266048c07a87d30a1e226c625804d06b2228c03987c905a207a211ac0b50141013603480190c4200cc2d2824714ea0ae4341823507662bdc1d68af30ac2185a024c049009a09fa05ac2dd016909ce05c845a844f006431080330f6a19743698c931596171c3bd82270d9a016c5358ad507a20fc2130c77b07e1092e2388c3683ff00e403981a1033602340bf835701720fbc1c7418d80321884019867d0d1e09ec0c6417d869205f41b0404185de01020a2c32d06de24b41a48681045e0a0205ac13300e600e405a81ff0a36256c14981130216257205ac0730266082c0a2824b10321bcc05a424b80e6082c01c806d06de0c3437988d3024603d41c64145803201b413280730266082c01c83570ff2161c1cc838f15121bcc1b280f510320c74125413380da00643108033042e1b4c132849f0d262c4432e8b1d1176) (q (ReplayFast.packedGroup 6 0x62e17d8004830f121400241838fca00120bec4b1000905e6257800482ef07e4002416d894600120b5c4930009059e5e7800482af103c002415391b200120a8c94d000904f648c800482770f34002412d88be001208fc97f000904665548004821f002c392410780161ce207ec2cb000903de183800481df176c00240e98c720012073c3c700090386161800481bf0f2400240d98ba60012069c5d10009031e2ea80048183175c00240a58bba001204fc5df00090256208800480cb18ec002405987820012026c63d000900d62b682d68043001400a8c01099210441f1801b0fc9006616f8039033606841528093011a1ad431a817d0f79005e33c86590d39003e00280150822123a005c5b300090026021834d0a261f5409d800f0f9a2812002c005111e0254019800500120cb400580190bc6056c00b868f041a0084061834f0ab6058c56e889301ce228a010c80500421ba200bc0050016056c2f1803300120cb41288017018613142ad80850cea1a3200bc009000a002c0ad82510fa6025401986d30032013444c88050a161ba429985370a7e132c15881e90396005c052809f064a00d4106886d02a2055c08d805900ca060c1b2837d0dde0a3c4d5848d1145029600c800b0a161ba429f85370fa6013444c828b1126084c10d83290182054408d812113ca226a00bc0050372061c00b40958032002432a80050cba228c00b86070b4a002c0ad82a70bc6198c32d80330ade0cb404a86e71932029440284cf0185029600287d30caa002c0198019014a038418f80f70656083415d82bd01260a5a00bc0050016056c2b784c70cea135c002800b02b600cc3698bb51136132c37783650fde2dcc0a081eb0f45002600285e3002e006406386070b4a00140058033009a226400486e9100a21dc0ae889b0b8a144c0774017800a178c00280190cba031c30385a50066002c2b786d3009a22642b88017100a07cc373887702b6057418d889b0da202541f485071932011c3fb80d302320d742aa87ea81a700cc005815d0da601344c98a01087208fc0748a62812b0064331865b0caa00cc369800b11260c4c33a809507ed031e00285e3000a21040198005002e20140268899001621dc0ae84cb113611740b34017800a00260f980c710ed001600b839d0032001400489a91085002607680d2800b005c06980190842106c1ce8009000a1f5c10888430c42085c58a40d3802e21e401986d3004b0e8c1d0813c802f0094005850b00661b4c00c80df065a013400b87e901b2213446b82171896034a06cc0ed01bd005e01980250016142c369801901be0cb400b8621042e312c0df80d3875e034c3748ca30fee0acc0b586630b32258c5b182c71781034e00c86210016085c0df85370dce03f45a5401780660094005850b0da6037c1968019002e16943038a6900421fdc07680d30ab208642cc40d3803200cc00580250b4a1b4c3038a6900421ba43318655194603642b882210a1607b452a877b0e921dcc13e855b01a605ac45680e101ee0cac106810681a716940018c9908a9008600c803300161694369860714d2142c29b853f0dce1a3c129803504260814436810f010a1bc465786830681005e06f801701da1f1a00bc0330016009428586d30032037c00b80d30dd2328c2b886550cc6088407680210c3e027c0b580e101ee041c18f8a38820f0aec15e809305421e1204fc30b09e500860058033013e06a200bc0190066002c012850b0da6037c19685330a6e005c01086e7020e169c2e3821304360ca4102886d021e1bc465787b3039e30940ab410f8016142c019804d0ab615d41e78a62820f00cc00580190a7e14dc28586d30e1229543af81070de232bc549836b075e0ca459741078ee600cc00580190dce14dc285855b0ae615d408383df108e0fd462b8035064a05442dd820501d230a204fc107108d008600c80330016009429f85370a66142c369832d009a180c30c861f108e1b9c08386ed0de232bc54986750b4e17f4010809f0772172c194820510da043c3d98c2901d212ca04fc76f156a1c5c087809f118d0086010821b0f0a172c0858bf2820f002c01985550ab629dc42740178016142c1a5826f120e13a400b86b5070a03d417640ed86960dbc122802c81bf054c01980250016142c369801903e6031c3fc86190cba034c11480bf075e0ca443680b70545031e019800b0a161b4c00c804d02ba073418d84f3018e169430380d9020e1b4406f85370a7e1b9c34780350426298c08f88c102a228a4120857512c61a0c04240df863600cc00c86d300161694368804d0a16041c27981cd0dd2328c0b58663023e230424d8a290482258a063c00b01da037c09685370a7e1b9c00c861f0066002c18d84f3039a057428586d3009a05b410983290b6a1b440638a6282db0064019800b063613cc0ae86d3009a24c407b8b090b9631143b683b8825b006418d84f30dd205ac2df80f71261037e07680190066002c18d84f3039a0574369804d01be04b40b585370a7e1b9c1928b09042619120b5c0190066002c3748ca30cc60292096c00b0066001c08f812d06ce280206fc31b0066006400584f3039a05ac29b853f0dce00d406f832482d70064019800b063613cc28586d30dd2328c33180a506e603dc08f877b02a215ac50040ed803200cc005831b09e6) (ReplayFast.packedGroup 6 0x18ac00287e91162041c38286d1093602a40b8896300ce092a044c7190e761c2c0e9806708e20bbc02080c90cc20222001c7b50c560c6c0018061042a09dc498805b0056188c1b48ad512b2250c08783f90f3e1b4434c86ed0a5e1592067c4230cb219e45c38041019e0da40b940a9885a1efa014c84d110222c401c80ad06ae203c06880b3015200a204dc0050135028600a86f3044202541ca8aef0d75027637982fe811f009400280ad00120fa40d480a1113221dc44787d30806023c44d809d053a2012050c00900720284057c13f03090286002888101420a1c3df40a1800a007c01c81b7041a07e449880f5028d0066379801904e500a61c783ef005205fc143843f06c500960128009014202bc08a80051132100c01e40af800a028444c8025037e00241aa840301ba00f40ed80e5049e129a01ec005005e0c140bf819d007a0adc10940a986ca02e450086ef0176052c3814025806600240508005080602b40128115099604ca012c00511320fa40df880510ee223c3e9809d11360704012820481430024050409d89d6124409384a5035a2b4c2b1836707ba09c43b880ff15ce0272050c039000a081418180e1005e1efa04dc1f902a1023e0d481970c8206440fc825501f615b2043c059013d009e09f820b005e00440224009801200ca00fc0e10f7d002e27e831b0da604040e680d11262279c107800b06ce25ea004c009002f001444c815b155619541024009800a0284047809b098a002400f86d3000a05a445887e91102232442681e300ee18ac04388f3045202fc098846d0f6a005c0134087800a005411080870276008404b820d03f224c421480f5067d026e002809b0143195407086e90a7a1efa04dc009003e0d5c3698005031e0e2c0b48045044e2204407884d120e0c6c06882210135007e00280dd0606007c1094009840a0022047c169011d021e002801502cd01be0f381d901720c22012c095000a06fc06e83ed02a1008607e801f807a0aea004c1a907c20b940db400580660024002806f003e01440ad401f800a04a40ad401981521bcc24482f4801301bc002800900420b7448382ae801f009443c40058066001440380e3111e0844421800f010e0e741cf88a7021203ba007c00501c6201c447821110860e741cf80af0a1603bc453400581c60014007880500e61dac00c400f800a02b40718087001e224c00f826503be061c0dc82050ae219d437b83e30caa18942878200803f038c1ac80a100e6143c0b087c901ca0ac40f4400f815a021c0848211001e034c00f865501c21ba429981bd1122006407a8113021629e40fd83a50f0a11dc5118209127e046c0928144803f021c0fe800f00e6006407a810b043208441d287850efe0e9c0528a23003e083408d810c810f0f140f581a90a3607b4070826302ad0016002808701c2262a043c8050ed601140ba4005815e22cc002889302b6178c0c380dd010e15c201ac141190204bc079400581c6084405788b3000a195404a86e901a614cc29f8891016e195440b80ad01c60cb40fd8179006902de1e58113098500d63b287850f7a24b454580f510da26aa002c0af01c607f405b852707c60014483801f0216036200fc211003e02941d2804f04ae00d2002c015000a006c0c140b781c607f410880af02ba04f405b801f021605040c080f2803f07e41068785003e1dfc4e4836f008a2d520aec907027b005410d410d85b208bc1c040af81c607ac070818d0352098c057408788da189404340ef8c5601a41fd406580ca064a071c06f0065036609e84c0816f04f405240998a3a0282037c06f013203740ad409983ae06fc0ad406f816e0b740078099016e241c06d81e306e201bc10b801b01c501be445819b10fa189403781e301b61f3c1af8371107e04344418535176a156c4dc86e70d022f7c0d38a8b0f65026605b809905b9034e46d82310ae1026604c80b680ef141c03b409983c6036c0ae83710131021e0df819f010e03ba05bc22303f203741ab820d001e02dc0ff80d3044e241c03984c301ea24c407840b783f2037410f865501b2224411880b70dd107fe11180dd03f2003c06388e5021608ac0ff4223844607ec10c423191b6252a111c00f027a088a115c357120e089e02284b48447087c11181d70c06029432a86e9112202de29980b70216130a05bc0ad016e00e423b88b7012603d43b580f102260c6c49887850f3a049c13440938f7a024c0d040b786ae241c261825b01ea1dac07881130a1211b409880b702ba01743c289591419088e09e81ec843f0f140f5819b035207b407082b506ae098c0ab851b0163241c1f340af816202bc12c856c8017002c1c34005980200120d5c1ab0009070e0e1800480f301e4002421b891e0012028c0510009086611e8004810f021c00240fb81f600120a6c14d000904d609a8004809f013c00242178456001206ec0dd0009029e0538004836b002c0da4213899a0012102c4ed000907f629680048023004400241fb88e600120fcc223000907de64f800483db139c00240d581aa00120f5ca97000905c6005817083bf1e9c00241d783ee00120e8c1d1000907064c48004825304a400241bf883a00120dcc7db0009067e0cf8004836f17fc00241a987aa00120cdc5930009065e31980048323160c002418d8992001200ac0150009)))) (q (q (ReplayFast.packedGroup 6 0x112002c00f01460094008800f00061b6c33e80150c1e29445da86ed017e001408888cb0fda2f2c65d865917d9001600186db0cfa1bb42aa8693120e0054459816506ca02fc02384e30236050c1f7839503960cdc162804f00262fb43d886550a660014028401380061b6c33e86ed0abe04743078a5110161f7c423803d178e19644b14011801e028c0018025001e005400d800d103215c42fc88b312b600442938013019900460018047003a071400884b7018d007605b83b7006d006e001800f004a00542fc88b3012a014401a852700ae0a1400e801300920362009c2850a66000c19686db0fee036400d893f002603d43b289e7007d015e00a8527012a0864066403580061b6c00a88b3012a011c02b80050a66071425c84b703fa00d4052877f0f521d9410682b305b213fc3fb82390329015e04a8218800b005405b803701ea1dac085877f074a288c034800506de2a42028c0150432015c05b80510f0a149c1664057850a2b82028c0b7006e042c3c240458d060562021c1f9018100de0018047016e00d43de4025802a00dc0c9802500430c440104037801e0d2c349890704dd009600a800f00860d2c0c98065062207d4001816d01ee02541e5808300a623f2007c003004a052403086db002a17e40f9800f119222c4440884d0a0e0c6c4e2823b004600dc375836906ce1a0c29b853f00f631fc4b1400f80061b6c00a85f9001e07cc0f180450d2619f40b28add120e0d94028800308da09ac42340458b0e005406d81e302921fe403b801100060dc436d821915c200dc299801b01250096030802500061a4c483835702ca0d9402b807d072100961ab80030db6161c12f81f30ff2009417c8221066e241c25a4025802a22cc0588095000600542fc86db008a0e3c0128365017214cc4e286ef13261bc405d86e9108e1a1c34185eb065e27a2030c06100060054181806700421a4c0b289071641008606e819300ca0082030c061011601bc03040718006025406e82bd07560a32037c193062201940f183510ff20b6c1b28993045e0374146406180c21a4c48380030db619f408e860d14a207cc00a88b304ca059437683650abe015c0e58337058a0a4432c845300db1b9c2c0406781ba0cdc03781890951018e06e80c080c3064c032805d80060c4400a809502da037415d83cb057a02341d58083051d016e02e8290804f07e40524017800602f401388f2802b005401c80af00ea005a026c0af1099005600a81e3015e078c1918003014e016c426804d110223cc05e803280b7147c06d81f6809b000c0538693012a088407487f902a6213401186750d7a11ec3df401582d2000c00a804d0fd222c41b780ed006621343df861501c2011408c88f3120e19f4136805196aa1a8a026c8810fd222c40c7880f005621343df803181ba013407080868057000c36a861501a202cc11d8023138a31cc460814b035e1c0c0e3870500c6073c3ad827512821a0c1b64015802a00c409a802a807b000c13689d08057000c36a802b065a00f407a811302161dac53c8785074e18544f3803310da00fc3ce8511038900fe00186d5049210bc4dc403d878a05342618533050a00cc37486550006006c009893f0ab6054c56e895c80630f1401884e50a1602d425d4031802a0f140c583c50062012405a84c28063000c36a803101ea044c078810b063624c41cd8785042a083c134893913ce008c169870280630f140a684c3050a000c529893f06022b82015c50b122a01240a64015809a037408f4005818e029430189248007000c002802b002a056a015c05100fe074200ac005045a000a004c13b002500160198015000a000c004889908062014080802b112600c442083590c5601a40148a23005e046c1758a7e806309440ef81bf007a03740ed80e50b5e00c4254402b8006001444c880502021b4c28284070fa6223c196802b10820d6403c862717062abc01f8b2f00da016608b865914a900fe28286d3080e1bbc378868108a206c410e402b8006001444c88050da6141412881df0372064433a83d711361bbc569836503c1002600a8005000f001c01c801f0f7e002404b81550342067415d803f1599005e00f87bf0012016423c8374802b005c0b48017000608441b786d3000a063c01588c9101e213431587bf085a0384022805b002a241c4798b55045204e41a28b1b0cb205c202dc09701c2001409d809b0f4206040ce8443018d01060738217013d00ae00b8169035200143df805901c2031a012c4b502aa0e3c05c808d07760bc2010c0950041000e001803280130a1c09f87be8007009400280ad0012023c001889910ee223c3e984031126210418d862b0a0200a40f2802f100a0bac0808069046e28cc13a8a23175203e465383310f322c3a014c1cb022a3332001c0090006001e01c80ae8007002401c808f004a001405687e911022134464862b014223cc0148003000e108c20f8659170e1ba402085430ed22b52003c0050fd200ac0a4862b0f6a0c6c02d836901121cac0338007041e0414498405b800a1fa401581490c561ed418d8993140208cc0958067011100ae27a862b00c2085413b893100b600ac1ff84670d321a6c37786ed0dd22b542b087690a85000e0a4862b0f6a0c6c00287e9116223ac28b80cf0006188c1b4808900ce001c03840678ee6) (ReplayFast.packedGroup 5 0x40443b831b111e14141aa832b0016003c4208023047618544e280d101661a1c1b48225138e297c035400f8d26019415380708017000444c87d3111e1a4c0ad800b001b0a9c0dd40058002201400280090042226c000800310ee0c0442040098d26004a002c00106aa20142b780050002142c43b888f0fa600ac42040078002224a002c0030d2601940b5817702da0a9c21d80d6800300cc0038001000a000c00480bd03e20b7410180188013000c0f886d500120b7420b400980061bcc1108017061a161c57187f8800f000c00a800104ca003c00d867d15ba158c36a81650d26003405e84c5116e001401c800700e600240de83d917ce2e9c33f804b0f65006e0018015001e131445b800104ca1b54002801b000e01cc00b88d310320f644ad80ef07520ef4261401b800600e400a809d040d003e001801500020994002800f0d26003401c8007004224fc004c009025a0dc40858428803302bc440400f801e001400c88fb0072006c17c829f07de2dcc2b481c8803b2b5c09b401b807200bc01088f28033000c36a80178de6088418680950de60d941bb86b50dde1224091400f80020994002835701d623ec4458021002d0006002801d003607c400080030c1a19f436a8015004a211c27a83d902ca2e9c2f98331107e0d343ba40018ae2003c0f884c50002213428e80188037000c00a801d098a22dc36a801b0cfa1834528801f108e1f1c3ff86ef07b22fd45d382470cee17cc09381250b5a0b3c1218291005b1d0c330877a803f007400d80050006005426288b715ba158c2b0867d0daa183437783650606294401c801f071e00b41c98035100621f41ec8ba7048e17cc09085ad059e29743d980c518ad00d600180390cfa1b54377836506060e3c1c9807302f60374306801500b6195432c866105761ebc52a8097156a06f41ec84710369009600181a507e5007600e8005004a000c33e8165010a06cc001816506ca213c18180dd0fda183433e8039005a220c02d86550576025c49f4025800a00e4012802100990096010801f8606037401c802f003e017c15d40218a1e01cc0d58cb8803b000c00285710de60254110801b03e2008400e884e8043000c0f885710de61b5428b8273012207ba00ec06506a21aec1738396803715c411080050de600e4007830d06de0272007c6f302ee1224032835f061e1ad40074013812a01940314005800a00ca007c05d001d004600182c902c900160b48004801f00540108192800b000c0078015000a2324008834d02c619cc47540118006009400280151192141c2fc88b10db6011c294880f0f7e10b40e288eb07b22ed42ad8b9b0d0e)) (q (ReplayFast.packedGroup 4 0xa0a004c0010006141408086db0cfa1bbc597860d0fa62ecc00488f703ba1eca003c00f000600044028005114609940068075008e0424003800100061b6c33e860d14a202142aa8165093e0044196814f11362fd41ec82470cee17cc08185ad0dd20b3c01682428023000400188770042226c0938ba6801b0004402800511460004001867d176a226c30680850abe155413287d3001a011c00384e308da046c3518a290022249a006c00101aa0ac40a64009800600043e9850b017e1b6c33e860d14a202142af822902ca0d9c02d865908a6258c0e7806c800b00040018805001222642828101001a100c00a88410c2a001444d805512d60ea400b88930a060f640628018802f025424180e90082104c040840b01960c5a002c0030002002444c8805001a04042828015108218541ac8005155e006400b88928033000400187d30202140c5d4802903aa00bc11c82aa802f0004001809501d2010402187a302820b8a00ac09501ba0a9c01782bd02de0392006c0010d26003c2f1800c8013000440280150012000400181c3000e184c023884100d2005c44d82b907520254039802700020ac426140178346007200ac0010ade002c007c00102b5002e001869300ca02540bb816d054e05ac06f86bb091602ac02940058002000c0028899100a) (q (ReplayFast.packedGroup 3 0xd9c0e58342801b000414e80048017002400088988013001400080990012036c0024009801a002400580030002004444d803b075211742614011800a144c06c40098012003600085e28017000400288410252224a004c0010ae215bc000800b108100160028032800f00040ad80010026228a002c0010006001c44c8005114620142828b830c1a19f43e9888f0db604042038009108202f402c892c8013000c00080dd04ca001c44c88050202001445185050c1a19f436d86ef027e1bdc0428b83165e1554004800d10ee05f458b8031012e12a415d80e503320c1429281430391003600081010fa6016c37386590f82) (ReplayFast.packedGroup 1 0x780090002100c0068265006600240058003000a000400384fd0daa057c29e84030fa6223c637867d0452030c37781e50fee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477327 : (runProg 6 (evenMask 217) (s2477327,get4 s2477327 0) p2477327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h30 h58 h60 h62 h64 h90 h93 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u93 Z3138 93) 121) 125)
  have u127 := (R u125 (R u121 (R u93 Z3144 93) 121) 125)
  have u117 := (R u125 (R u121 (R u93 Z3149 93) 121) 125)
  have u109 := (R u125 (R u121 (R u93 Z3150 93) 121) 125)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477327 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3941 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z828 1),Z1846,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z188,Z4041,Z188,Z188⟩,Z1002,Z2053,Z2815⟩,⟨⟨(R u26 Z456 26),Z4148,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1217,(R u60 Z2237 60),Z3320⟩,⟨(R u93 Z631 93),Z1639,(R (R Z2461 u64 64) u176 176),Z3666⟩⟩,⟨⟨⟨Z35,(R Z3963 u14 14),Z35,Z35⟩,Z894,(R u37 Z1882 37),(R u60 Z2662 60)⟩,⟨⟨(R u7 Z305 7),(R Z4074 u32 32),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u93 Z1054 93),Z2122,(R (R Z2883 u64 64) u184 184)⟩,⟨Z497,(R u57 Z1250 57),Z2267,Z3386⟩,⟨(R Z704 u94 94),(R u37 (R u1 Z1677 1) 37),Z2486,Z3767⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3984 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,Z935,(R u101 Z1935 101),(R Z2694 u124 124)⟩,⟨⟨(R u7 Z341 7),Z4095,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1127 u94 94),(R (R Z2167 u105 105) u122 122),Z2910⟩,⟨Z535,(R Z1388 u89 89),(R u62 Z2346 62),Z3488⟩,⟨(R u71 Z746 71),Z1750,Z2557,Z3896⟩⟩,⟨⟨⟨Z157,(R Z4004 u22 22),Z157,Z157⟩,Z968,(R u101 (R u71 Z2000 71) 101),(R u62 Z2767 62)⟩,⟨⟨Z387,Z4121,Z387,Z387⟩,(R u71 Z1171 71),(R Z2221 u123 123),(R u57 Z3013 57)⟩,⟨Z580,(R u125 (R u93 Z1493 93) 125),Z2394,Z3611⟩,⟨Z795,Z1799,Z2594,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3947,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u65 Z849 65),Z1854,Z2650⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),Z4045,(R (R (R Z272 u5 5) u14 14) u22 22),(R (R (R Z272 u5 5) u14 14) u22 22)⟩,Z1016,Z2057,Z2829⟩,⟨⟨Z470,Z4154,Z470,Z470⟩,Z1222,Z2241,Z3324⟩,⟨Z680,Z1650,Z2470,Z3690⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3968 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,Z906,(R u101 Z1890 101),Z2666⟩,⟨⟨(R u71 Z320 71),Z4080,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1105,Z2130,Z2890⟩,⟨Z509,(R u30 (R u26 Z1305 26) 30),(R Z2275 u124 124),Z3413⟩,⟨(R u7 Z714 7),Z1712,(R u57 Z2497 57),Z3811⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3988,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z945,(R u101 Z1939 101),(R Z2699 u124 124)⟩,⟨⟨(R Z360 u136 136),Z4105,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1137 7),Z2183,(R u57 Z2922 57)⟩,⟨Z546,(R (R Z1393 u89 89) u123 123),Z2370,Z3506⟩,⟨Z754,Z1755,(R (R Z2565 u58 58) u178 178),Z3900⟩⟩,⟨⟨⟨Z161,(R Z4008 u22 22),Z161,Z161⟩,Z973,Z2025,Z2792⟩,⟨⟨(R u1 Z402 1),(R Z4131 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1177,Z2225,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z591,Z1572,Z2415,Z3633⟩,⟨Z799,Z1818,Z2610,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,Z868,Z1866,Z2654⟩,⟨⟨Z289,(R Z4066 u32 32),Z289,Z289⟩,Z1020,(R u57 Z2067 57),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z481,(R Z4164 u127 127),Z481,Z481⟩,Z1226,Z2251,Z3351⟩,⟨Z687,(R Z1654 u94 94),Z2474,Z3706⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3972 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,Z918,(R u37 Z1907 37),Z2677⟩,⟨⟨(R u71 Z328 71),Z4085,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1112,(R (R Z2141 u58 58) u170 170),Z2899⟩,⟨Z519,Z1358,(R (R Z2299 u61 61) u173 173),Z3427⟩,⟨(R u7 Z723 7),Z1727,Z2511,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3992,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z952,Z1958,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z364 71),Z4109,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1148 7),(R Z2193 u171 171),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨(R (R Z569 u28 28) u140 140),Z1437,(R (R Z2379 u109 109) u126 126),Z3545⟩,⟨(R (R Z779 u14 14) u32 32),Z1760,Z2583,Z3906⟩⟩,⟨⟨⟨Z179,(R Z4012 u22 22),Z179,Z179⟩,(R (R Z992 u28 28) u148 148),Z2030,(R (R Z2801 u117 117) u126 126)⟩,⟨⟨(R u65 Z424 65),Z4135,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1203 u22 22) u32 32),(R u60 Z2229 60),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨Z595,(R u93 Z1581 93),Z2436,Z3644⟩,⟨Z803,Z1830,(R Z2618 u179 179),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3956,(R u65 Z31 65),(R u65 Z31 65)⟩,Z880,Z1870,(R u60 Z2658 60)⟩,⟨⟨(R Z295 u69 69),(R Z4070 u32 32),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1036,(R u57 Z2080 57),Z2869⟩,⟨(R Z491 u90 90),Z1233,Z2258,Z3375⟩,⟨(R Z699 u94 94),(R Z1658 u94 94),Z2482,Z3753⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3976 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,Z924,(R u37 Z1913 37),Z2685⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4090,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1121,Z2156,Z2906⟩,⟨Z526,(R (R Z1364 u28 28) u155 155),(R u62 Z2335 62),Z3470⟩,⟨(R u71 Z736 71),Z1734,Z2548,Z3825⟩⟩,⟨⟨⟨Z141,(R Z3998 u127 127),Z141,Z141⟩,Z961,(R u37 (R u7 Z1974 7) 37),(R u62 Z2755 62)⟩,⟨⟨(R u71 Z368 71),Z4115,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1161 71),(R (R Z2217 u105 105) u123 123),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z575,(R (R Z1446 u90 90) u124 124),Z2385,Z3551⟩,⟨Z787,Z1773,(R Z2590 u113 113),Z3912⟩⟩,⟨⟨⟨Z184,Z4036,Z184,Z184⟩,Z997,Z2048,Z2808⟩,⟨⟨Z444,Z4141,Z444,Z444⟩,Z1210,(R u60 Z2233 60),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨Z599,(R u93 Z1590 93),Z2450,Z3651⟩,⟨Z811,(R Z1841 u164 164),(R (R Z2642 u113 113) u123 123),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3943,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z833 u145 145),Z1847,Z2647⟩,⟨⟨Z189,Z4042,Z189,Z189⟩,Z1005,Z2054,Z2817⟩,⟨⟨(R u26 Z460 26),Z4149,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1219,Z2238,Z3321⟩,⟨(R u93 Z637 93),Z1641,Z2463,Z3668⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3965 u14 14) u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,Z897,(R u37 Z1885 37),Z2663⟩,⟨⟨(R u7 Z312 7),(R Z4075 u32 32),(R u7 Z312 7),(R u7 Z312 7)⟩,(R u93 Z1060 93),Z2124,(R (R Z2884 u64 64) u184 184)⟩,⟨Z499,(R u57 Z1251 57),(R Z2270 u124 124),Z3388⟩,⟨Z705,(R u37 (R u1 Z1678 1) 37),Z2487,Z3769⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3985,(R u65 Z71 65),(R u65 Z71 65)⟩,Z938,(R u101 Z1936 101),(R Z2695 u124 124)⟩,⟨⟨(R u7 Z342 7),Z4096,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1128 u94 94),(R (R Z2168 u105 105) u122 122),Z2911⟩,⟨Z538,(R (R Z1389 u89 89) u123 123),(R Z2351 u14 14),Z3500⟩,⟨(R u71 Z748 71),Z1752,Z2560,(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z158,(R Z4005 u22 22),Z158,Z158⟩,Z969,Z2011,(R u62 Z2770 62)⟩,⟨⟨(R u1 Z389 1),Z4123,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1172 71),(R (R Z2222 u105 105) u123 123),(R u57 Z3014 57)⟩,⟨Z586,(R (R u93 (R Z1494 u89 89) 93) u94 94),Z2401,Z3612⟩,⟨Z796,Z1813,Z2600,Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3948,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z859 u89 89) u113 113),Z1858,Z2651⟩,⟨⟨Z285,Z4046,Z285,Z285⟩,Z1017,Z2059,Z2839⟩,⟨⟨Z473,(R Z4157 u127 127),Z473,Z473⟩,Z1223,(R u60 Z2242 60),Z3325⟩,⟨Z682,Z1651,Z2471,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3969 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,Z909,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u60 Z2667 60)⟩,⟨⟨(R u71 Z321 71),Z4082,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1106,Z2135,Z2892⟩,⟨Z512,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3415⟩,⟨(R u7 Z716 7),Z1723,(R u57 Z2499 57),Z3813⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3989,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z947,(R u101 Z1940 101),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z361 71),Z4106,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1139 7),Z2185,(R u57 Z2926 57)⟩,⟨Z547,Z1425,Z2373,Z3519⟩,⟨Z758,Z1756,(R (R Z2566 u58 58) u178 178),(R Z3901 u22 22)⟩⟩,⟨⟨⟨Z163,(R Z4009 u22 22),Z163,Z163⟩,Z976,Z2026,Z2795⟩,⟨⟨(R Z410 u137 137),Z4132,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1182,(R u60 Z2226 60),Z3231⟩,⟨Z592,(R (R Z1574 u29 29) u32 32),(R (R Z2432 u109 109) u127 127),Z3635⟩,⟨Z800,Z1819,Z2613,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3953,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z873 26),Z1867,(R u60 Z2655 60)⟩,⟨⟨Z290,(R Z4067 u32 32),Z290,Z290⟩,Z1021,(R u57 Z2070 57),Z2859⟩,⟨Z484,Z1227,Z2253,Z3352⟩,⟨Z691,(R Z1655 u94 94),Z2475,Z3743⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3973 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,Z919,(R u37 Z1908 37),Z2679⟩,⟨⟨(R u71 Z330 71),Z4086,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1114,(R (R Z2142 u58 58) u170 170),Z2900⟩,⟨Z522,Z1359,Z2329,Z3430⟩,⟨(R u7 Z725 7),Z1728,Z2541,Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3993,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z954,(R u37 (R u7 Z1962 7) 37),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z365 71),Z4110,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1149 7),(R Z2194 u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1442 u90 90) u124 124),(R (R Z2380 u109 109) u126 126),Z3547⟩,⟨(R (R Z781 u14 14) u32 32),Z1761,Z2586,(R Z3909 u32 32)⟩⟩,⟨⟨⟨Z181,(R Z4013 u22 22),Z181,Z181⟩,(R (R Z994 u28 28) u148 148),Z2031,(R (R Z2804 u117 117) u126 126)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4136,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R (R Z1206 u22 22) u32 32),Z2230,Z3310⟩,⟨Z596,(R u93 Z1582 93),Z2437,Z3645⟩,⟨Z804,Z1831,(R Z2619 u179 179),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3959 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 Z884 26),(R u37 Z1874 37),Z2659⟩,⟨⟨(R Z296 u69 69),(R Z4071 u32 32),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u57 Z2083 57),Z2875⟩,⟨Z493,(R u57 (R u26 Z1239 26) 57),Z2260,Z3382⟩,⟨(R Z701 u94 94),Z1659,Z2483,Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3979 u14 14) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,Z926,(R u101 Z1932 101),Z2686⟩,⟨⟨Z334,Z4091,Z334,Z334⟩,(R Z1123 u94 94),(R (R Z2164 u105 105) u122 122),Z2907⟩,⟨Z529,(R (R Z1365 u28 28) u155 155),Z2340,Z3471⟩,⟨(R u71 Z739 71),Z1735,Z2551,Z3854⟩⟩,⟨⟨⟨Z153,(R Z4000 u22 22),Z153,Z153⟩,Z964,(R u101 (R u71 Z1988 71) 101),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z369 71),Z4117,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1163 71),(R Z2218 u105 105),(R u57 Z3010 57)⟩,⟨Z577,(R u93 Z1487 93),Z2388,Z3608⟩,⟨Z788,Z1787,(R (R Z2591 u113 113) u122 122),Z3913⟩⟩,⟨⟨⟨Z185,Z4037,Z185,Z185⟩,Z999,Z2049,Z2810⟩,⟨⟨(R u26 Z450 26),Z4143,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1212,Z2234,Z3317⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),(R u93 Z1591 93),(R (R Z2456 u64 64) u176 176),Z3661⟩,⟨(R u1 Z814 1),(R Z1842 u164 164),(R Z2643 u113 113),(R Z3938 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3945 u32 32),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u65 Z840 65),Z1850,Z2648⟩,⟨⟨Z190,Z4043,Z190,Z190⟩,Z1008,Z2055,Z2821⟩,⟨⟨(R Z462 u14 14),(R Z4152 u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1220,(R u60 Z2239 60),Z3322⟩,⟨(R (R Z647 u69 69) u109 109),Z1642,Z2464,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3966 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,Z902,(R u37 (R Z1888 u5 5) 37),(R u60 Z2664 60)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z4078 u32 32) u127 127),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1072 u69 69) u117 117),Z2126,(R (R Z2885 u64 64) u184 184)⟩,⟨Z500,(R u30 (R u26 Z1293 26) 30),(R Z2273 u124 124),Z3390⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3773⟩⟩,⟨⟨⟨Z87,Z3986,Z87,Z87⟩,Z940,(R u101 Z1937 101),(R Z2697 u124 124)⟩,⟨⟨(R u7 Z343 7),(R Z4102 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1129,Z2170,(R u57 Z2920 57)⟩,⟨Z540,(R (R Z1390 u89 89) u123 123),Z2366,Z3501⟩,⟨(R u71 Z749 71),Z1753,(R (R Z2562 u58 58) u178 178),(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z159,(R Z4006 u22 22),Z159,Z159⟩,Z970,Z2022,(R Z2776 u22 22)⟩,⟨⟨(R u1 Z396 1),Z4125,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1174 71),Z2223,(R u57 Z3015 57)⟩,⟨Z587,Z1553,Z2404,Z3613⟩,⟨Z797,Z1814,Z2606,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3950,(R u65 Z19 65),(R u65 Z19 65)⟩,Z864,Z1861,(R u60 Z2652 60)⟩,⟨⟨Z287,(R Z4049 u127 127),Z287,Z287⟩,Z1018,Z2060,(R (R Z2853 u117 117) u127 127)⟩,⟨⟨Z477,Z4158,Z477,Z477⟩,Z1224,(R u60 Z2243 60),Z3327⟩,⟨Z683,Z1652,Z2472,Z3701⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3970 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z914 u90 90),Z1905,Z2674⟩,⟨⟨(R u71 Z322 71),Z4083,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1108,(R (R Z2138 u58 58) u170 170),Z2896⟩,⟨Z514,Z1341,(R u37 Z2281 37),Z3424⟩,⟨(R u7 Z720 7),Z1724,(R u57 Z2503 57),Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3990,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z948,(R u101 Z1941 101),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z362 71),Z4107,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1143 7),Z2188,(R u57 Z2927 57)⟩,⟨Z548,Z1426,(R (R Z2376 u109 109) u126 126),Z3524⟩,⟨Z765,Z1757,(R (R Z2567 u58 58) u178 178),(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z164,(R Z4010 u22 22),Z164,Z164⟩,Z982,Z2028,Z2798⟩,⟨⟨(R u65 Z415 65),Z4133,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1189,Z2227,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨Z593,(R (R Z1577 u29 29) u32 32),(R (R Z2434 u109 109) u127 127),Z3637⟩,⟨Z801,Z1822,(R Z2615 u179 179),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z878 26),Z1868,(R u60 Z2656 60)⟩,⟨⟨Z291,(R Z4068 u32 32),Z291,Z291⟩,Z1022,(R u57 Z2074 57),Z2862⟩,⟨(R Z487 u90 90),Z1228,Z2254,Z3353⟩,⟨Z693,(R Z1656 u94 94),Z2478,Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3974 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,Z921,(R u37 Z1910 37),Z2680⟩,⟨⟨(R u71 Z331 71),Z4087,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1115,(R (R Z2143 u58 58) u170 170),Z2903⟩,⟨Z523,(R (R Z1362 u28 28) u155 155),Z2330,Z3445⟩,⟨(R Z728 u143 143),Z1729,Z2545,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3994,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z956,(R u37 (R u7 Z1971 7) 37),Z2753⟩,⟨⟨(R u71 Z366 71),(R Z4113 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1151 u151 151),(R Z2195 u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1443 u90 90) u124 124),Z2382,Z3548⟩,⟨(R (R Z782 u14 14) u32 32),Z1763,(R (R Z2588 u113 113) u122 122),(R Z3910 u32 32)⟩⟩,⟨⟨⟨Z182,(R (R Z4016 u22 22) u127 127),Z182,Z182⟩,(R (R Z995 u28 28) u148 148),Z2033,Z2806⟩,⟨⟨Z440,(R Z4139 u127 127),Z440,Z440⟩,(R (R Z1208 u22 22) u32 32),(R u60 Z2231 60),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨Z597,Z1584,Z2439,Z3647⟩,⟨Z806,(R Z1839 u164 164),Z2630,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3960 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z887 u22 22),(R u37 Z1875 37),Z2660⟩,⟨⟨(R u7 Z303 7),(R Z4072 u32 32),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1050,Z2086,(R (R Z2880 u64 64) u184 184)⟩,⟨Z494,(R u57 (R u26 Z1244 26) 57),Z2262,Z3384⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1666 1) 37),Z2484,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3980 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,Z928,(R u101 Z1933 101),Z2689⟩,⟨⟨(R u7 Z339 7),Z4092,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1124 u94 94),(R Z2165 u105 105),Z2908⟩,⟨Z531,(R (R Z1366 u28 28) u155 155),(R u62 Z2341 62),Z3472⟩,⟨(R u71 Z742 71),Z1737,Z2553,Z3866⟩⟩,⟨⟨⟨Z155,(R (R Z4002 u22 22) u32 32),Z155,Z155⟩,Z966,(R u101 (R u71 Z1997 71) 101),(R u62 Z2764 62)⟩,⟨⟨(R u71 Z370 71),Z4119,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1165 71),(R (R Z2219 u105 105) u123 123),(R u57 Z3011 57)⟩,⟨Z578,(R u125 (R u93 Z1488 93) 125),Z2389,Z3609⟩,⟨Z790,Z1788,(R (R Z2592 u113 113) u122 122),Z3914⟩⟩,⟨⟨⟨Z186,Z4038,Z186,Z186⟩,Z1000,Z2051,Z2811⟩,⟨⟨(R u26 Z454 26),(R Z4146 u127 127),(R u26 Z454 26),(R u26 Z454 26)⟩,Z1213,(R u60 Z2235 60),Z3318⟩,⟨Z626,Z1637,(R (R Z2458 u64 64) u176 176),Z3663⟩,⟨(R u1 Z821 1),(R Z1843 u164 164),(R (R Z2644 u113 113) u123 123),(R Z3939 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3946,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z843 65),Z1852,(R u60 Z2649 60)⟩,⟨⟨Z247,Z4044,Z247,Z247⟩,Z1011,Z2056,Z2824⟩,⟨⟨Z467,Z4153,Z467,Z467⟩,Z1221,(R u60 Z2240 60),Z3323⟩,⟨Z679,Z1649,Z2469,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3967 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,Z903,(R u101 Z1889 101),(R u60 Z2665 60)⟩,⟨⟨(R u71 Z319 71),Z4079,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1103,Z2128,Z2889⟩,⟨Z503,(R u30 (R u26 Z1294 26) 30),(R Z2274 u124 124),Z3412⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1698 65) 101),(R u57 Z2493 57),Z3774⟩⟩,⟨⟨⟨Z88,Z3987,Z88,Z88⟩,Z943,(R u101 Z1938 101),(R Z2698 u124 124)⟩,⟨⟨(R u7 Z344 7),Z4104,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),Z2181,(R u57 Z2921 57)⟩,⟨Z541,(R (R Z1391 u89 89) u123 123),Z2368,Z3505⟩,⟨(R u71 Z751 71),Z1754,(R (R Z2563 u58 58) u178 178),Z3899⟩⟩,⟨⟨⟨Z160,(R Z4007 u22 22),Z160,Z160⟩,Z971,Z2023,Z2791⟩,⟨⟨(R u1 Z401 1),(R Z4130 u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1175 71),Z2224,(R u62 (R u30 Z3178 30) 62)⟩,⟨Z588,Z1571,Z2408,Z3632⟩,⟨Z798,Z1817,Z2607,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3951,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z866 26),Z1865,Z2653⟩,⟨⟨Z288,(R Z4065 u32 32),Z288,Z288⟩,Z1019,Z2061,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z479,(R Z4161 u127 127),Z479,Z479⟩,Z1225,Z2250,Z3328⟩,⟨Z685,(R Z1653 u94 94),Z2473,Z3703⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z3971 u14 14),(R Z61 u130 130),(R Z61 u130 130)⟩,Z917,(R u37 Z1906 37),Z2676⟩,⟨⟨(R u71 Z327 71),Z4084,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1109,(R (R Z2140 u58 58) u170 170),Z2898⟩,⟨Z515,Z1353,(R u37 Z2287 37),Z3425⟩,⟨(R u7 Z722 7),Z1726,(R u57 Z2506 57),Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3991,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z950,Z1957,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z363 71),Z4108,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1146 7),(R Z2191 u171 171),(R u57 Z2928 57)⟩,⟨Z557,Z1428,(R (R Z2378 u109 109) u126 126),Z3525⟩,⟨Z776,Z1758,Z2579,Z3905⟩⟩,⟨⟨⟨Z178,(R Z4011 u22 22),Z178,Z178⟩,(R (R Z991 u28 28) u148 148),Z2029,(R (R Z2800 u117 117) u126 126)⟩,⟨⟨(R u65 Z418 65),Z4134,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1201,Z2228,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨Z594,(R u93 Z1580 93),Z2435,Z3641⟩,⟨Z802,Z1825,(R Z2616 u179 179),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 Z879 26),Z1869,Z2657⟩,⟨⟨Z293,(R Z4069 u32 32),Z293,Z293⟩,Z1023,(R u57 Z2076 57),Z2863⟩,⟨(R Z490 u90 90),Z1231,Z2256,Z3359⟩,⟨Z696,Z1657,Z2480,Z3752⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3975 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,(R u37 Z1911 37),Z2683⟩,⟨⟨(R u71 Z332 71),Z4088,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1118,Z2154,Z2904⟩,⟨Z525,(R (R Z1363 u28 28) u155 155),(R u62 Z2332 62),Z3469⟩,⟨(R u71 Z733 71),Z1732,Z2547,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3995,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z958,(R u37 (R u7 Z1973 7) 37),Z2754⟩,⟨⟨(R u71 Z367 71),Z4114,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1158 71),Z2203,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R Z572 u28 28) u140 140),(R (R Z1444 u90 90) u124 124),Z2383,Z3550⟩,⟨Z785,Z1765,(R (R Z2589 u113 113) u122 122),Z3911⟩⟩,⟨⟨⟨Z183,(R Z4035 u32 32),Z183,Z183⟩,(R (R Z996 u28 28) u148 148),Z2034,Z2807⟩,⟨⟨(R u26 Z443 26),Z4140,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1209,Z2232,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨Z598,Z1585,Z2444,Z3649⟩,⟨Z809,(R Z1840 u164 164),(R (R Z2641 u113 113) u123 123),Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3961 u14 14) u22 22),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z891,(R u37 Z1876 37),(R u60 Z2661 60)⟩,⟨⟨(R u7 Z304 7),(R Z4073 u32 32),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u93 Z1051 93),Z2117,(R (R Z2881 u64 64) u184 184)⟩,⟨Z496,(R u57 (R u26 Z1245 26) 57),Z2264,Z3385⟩,⟨(R Z703 u94 94),(R u37 (R u1 Z1672 1) 37),Z2485,Z3757⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3982,(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,(R u101 Z1934 101),Z2692⟩,⟨⟨(R u7 Z340 7),Z4094,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1126 u94 94),(R (R Z2166 u105 105) u122 122),Z2909⟩,⟨Z532,Z1384,(R u62 Z2343 62),Z3475⟩,⟨(R u71 Z745 71),Z1749,Z2554,Z3868⟩⟩,⟨⟨⟨Z156,(R Z4003 u22 22),Z156,Z156⟩,Z967,(R u101 (R u71 Z1999 71) 101),Z2765⟩,⟨⟨Z386,Z4120,Z386,Z386⟩,(R u71 Z1167 71),(R (R Z2220 u105 105) u123 123),(R u57 Z3012 57)⟩,⟨Z579,(R u125 (R u93 Z1489 93) 125),Z2392,Z3610⟩,⟨Z794,Z1791,(R Z2593 u122 122),Z3915⟩⟩,⟨⟨⟨Z187,Z4040,Z187,Z187⟩,Z1001,Z2052,Z2813⟩,⟨⟨Z455,Z4147,Z455,Z455⟩,Z1215,Z2236,Z3319⟩,⟨(R u93 Z628 93),Z1638,(R (R Z2460 u64 64) u176 176),Z3665⟩,⟨(R u1 Z827 1),(R Z1844 u164 164),(R Z2645 u123 123),Z3940⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477327 ok2477327)
