import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2292763 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 102815948431523) (lf 1531270608053633044) (lf 3375445)) (node (lf 14026940557) (lf 12685058197) (lf 9298167940976811344028) (lf 1884295)) (node (lf 119307280507029) (lf 139101174472877) (lf 1135037413930401964) (lf 102266795671606)) (node (lf 1318945) (lf 954875284410613892) (lf 141304359002337) (lf 17046683727))) (node (node (lf 10000375941) (lf 103915460010125) (lf 122060220711062) (lf 3490145)) (node (lf 1220629) (lf 450585) (lf 140202699612375) (lf 123155503644696)) (node (lf 10404369013426501148690) (lf 69823216672799) (lf 132507191877809) (lf 13087752250)) (node (lf 123708011454621) (lf 12175328519692063703106) (lf 3252619) (lf 1966310))) (node (node (lf 1188959098322862084) (lf 16040452267) (lf 104576584825608357357961242) (lf 3375485)) (node (lf 117108257235077) (lf 1548349) (lf 9445746397715736690848) (lf 16107405340)) (node (lf 51131384602653) (lf 140200551833759) (lf 2072757) (lf 123158187999296)) (node (lf 99517413499043) (lf 14832738501) (lf 3227927) (lf 99517413499043))) (node (node (lf 112711552966797) (lf 132504104607917) (lf 139103322218715) (lf 12080021511)) (node (lf 100615985504407) (lf 68723570810925) (lf 16040960235) (lf 139649520484396)) (node (lf 4228128799) (lf 1153027620231151792) (lf 16980353213) (lf 1638479)) (node (lf 8486322024707295297670) (lf 1513254010252525584) (lf 3359035) (lf 8486322024707295297670)))) (node (node (node (lf 1597573) (lf 129205167055019) (lf 990910679573102740) (lf 3539285)) (node (lf 11879587985) (lf 4228309043) (lf 53332690034775) (lf 17046757502)) (node (lf 119307280490633) (lf 9298023808194401632412) (lf 132507192090855) (lf 13423263798)) (node (lf 87045020344130017658339344) (lf 7896134315035445444742) (lf 141304358772929) (lf 16107864148))) (node (node (lf 13221666949) (lf 8707709976289488486564) (lf 123709622509721) (lf 3244399)) (node (lf 46730922074117) (lf 1531963) (lf 1585320401457348688) (lf 139648178307096)) (node (lf 120407060603027) (lf 106115691405471) (lf 1153054011731837136) (lf 117660227125306)) (node (lf 123708011454609) (lf 1794243) (lf 3449251) (lf 17047617662))) (node (node (lf 10268844169) (lf 1450033) (lf 122060556427418) (lf 3473789)) (node (lf 117110136348821) (lf 33539064504365) (lf 892997) (lf 100067101294636)) (node (lf 121506840682651) (lf 9371806279240076607646) (lf 8389615723) (lf 139650862661696)) (node (lf 99517413499013) (lf 14832738445) (lf 3195163) (lf 99517413499013))) (node (node (lf 9961593105864873607174) (lf 132504104607889) (lf 139103053766813) (lf 12483354682)) (node (lf 118209782145171) (lf 106115557187757) (lf 1941613) (lf 12080144436)) (node (lf 4228112407) (lf 1153027620096835744) (lf 1720444884832075870) (lf 1884360)) (node (lf 11879620745) (lf 132506252353737) (lf 3522881) (lf 11879620745)))) (node (node (node (lf 1597587) (lf 1417261) (lf 1540278906820018198) (lf 3490135)) (node (lf 1204243) (lf 105015642742935) (lf 69825498701855) (lf 100065759117336)) (node (lf 972865490711134344) (lf 69823350956091) (lf 140203907735727) (lf 117659958689846)) (node (lf 106113677910169) (lf 119310502125705) (lf 141303419248833) (lf 15436791894))) (node (node (lf 188423) (lf 3288719403) (lf 119311307448473) (lf 3482023)) (node (lf 86321931657363) (lf 94905178124557991190806554) (lf 123709890961617) (lf 102265050841116)) (node (lf 120409073901723) (lf 140200686117047) (lf 1153054011731607728) (lf 138550948364346)) (node (lf 11208532131) (lf 7315529805) (lf 3178761) (lf 11208532131))) (node (node (lf 7379382255801213173892) (lf 106114751783085) (lf 68725718605909) (lf 3383707)) (node (lf 7822230220957885309060) (lf 68723570860077) (lf 15973802182) (lf 13423181868)) (node (lf 121506840682645) (lf 4362575905) (lf 8255135803) (lf 14362894422)) (node (lf 11745419427) (lf 778319) (lf 3227943) (lf 11745419427))) (node (node (lf 1433759) (lf 3959840803) (lf 139103322218701) (lf 1638535)) (node (lf 7896026205551422750854) (lf 103916399665309) (lf 139104127639725) (lf 13893009460)) (node (lf 12819112095) (lf 811075) (lf 141304358756543) (lf 14227767375)) (node (lf 11812520072) (lf 8265082710607389065360) (lf 3293511) (lf 11812520072)))) (node (node (node (lf 9463472261) (lf 130304007577771) (lf 122609976533143) (lf 3342687)) (node (lf 10134659219) (lf 12282282134) (lf 123710025195679) (lf 13423018008)) (node (lf 32437539397651) (lf 69823216705591) (lf 9372026984762365821102) (lf 138550679928886)) (node (lf 106113677893785) (lf 936859236700815496) (lf 1157563658807279808) (lf 15436873824))) (node (node (lf 1237127) (lf 12819243183) (lf 977398781112287384) (lf 3252619)) (node (lf 86321931657349) (lf 104466222637210) (lf 9445746397716005191888) (lf 116558702215196)) (node (lf 981886983952621714) (lf 140200551866551) (lf 811091) (lf 12885549120)) (node (lf 1351717) (lf 14027432133) (lf 3260687) (lf 1351717))) (node (node (lf 86321394720901) (lf 12953460909) (lf 68725987057693) (lf 10200743943)) (node (lf 84023517546408279781031942) (lf 35738221912093) (lf 130857387475110) (lf 123156845821996)) (node (lf 8117414157133615939724) (lf 141300197744829) (lf 1711436586065559612) (lf 1966147)) (node (lf 15503581351) (lf 1827023) (lf 3522869) (lf 15503581351))) (node (node (lf 5435957261) (lf 4094074901) (lf 139103053717661) (lf 14362001415)) (node (lf 2214797333) (lf 106115557138605) (lf 139104127393965) (lf 15436513332)) (node (lf 14966579355) (lf 5704884293) (lf 140754602934462) (lf 1884367)) (node (lf 58826892337187) (lf 1744981) (lf 3490125) (lf 58826892337187))))) (node (node (node (node (lf 1106053) (lf 129204227498147) (lf 1531274456545656852) (lf 3391829)) (node (lf 10805715081) (lf 12148056213) (lf 9298154428528259072156) (lf 1966087)) (node (lf 119307817394327) (lf 139101174472861) (lf 1135039063399170220) (lf 105565330604086)) (node (lf 53328528777241) (lf 1630279) (lf 141304359002305) (lf 117661971955796))) (node (node (lf 11074117765) (lf 130304812884133) (lf 119311441764553) (lf 3514795)) (node (lf 46730922074131) (lf 532533) (lf 9371954918371161129118) (lf 15436283928)) (node (lf 87421711769747) (lf 96111964126363120197550110) (lf 141303419347153) (lf 13423296570)) (node (lf 106113677861009) (lf 1679555) (lf 3260675) (lf 16913318012))) (node (node (lf 9731907717) (lf 12819226791) (lf 14967087323) (lf 3391869)) (node (lf 117110136316053) (lf 35738222026797) (lf 9445746396616225063072) (lf 138548935098396)) (node (lf 51131384569877) (lf 7084410014100092207262) (lf 1745077) (lf 15436611648)) (node (lf 12148121765) (lf 15906480325) (lf 3277079) (lf 12148121765))) (node (node (lf 918820095555379332) (lf 12953460881) (lf 123709890977949) (lf 12080701492)) (node (lf 118208171548823) (lf 68723570810909) (lf 15906726059) (lf 100067638165556)) (node (lf 6375612447) (lf 1153027620231151776) (lf 139104127525053) (lf 14228717652)) (node (lf 11879637157) (lf 132505178579145) (lf 3391803) (lf 11879637157)))) (node (node (node (lf 1204359) (lf 837765199746654370) (lf 1761367) (lf 3359063)) (node (lf 14027071633) (lf 3691405335) (lf 69825498701915) (lf 85772107743256)) (node (lf 720660063086346376) (lf 9298010295745849426076) (lf 140203907735787) (lf 12214460470)) (node (lf 88521357631641) (lf 8486430125394151096454) (lf 141304224686305) (lf 138552693194836))) (node (node (lf 13221798021) (lf 8707709976289488486540) (lf 119311441666201) (lf 3285391)) (node (lf 46731190509573) (lf 94905178124558541550665770) (lf 1585320401457348640) (lf 94568469331996)) (node (lf 120409073885339) (lf 140200686117051) (lf 1153054011731837104) (lf 123157785346106)) (node (lf 8264866511433774596240) (lf 1925315) (lf 3514795) (lf 139654889193596))) (node (node (lf 110511187435657) (lf 35737416622125) (lf 1810525) (lf 3506557)) (node (lf 7822122132367603810436) (lf 33539064504349) (lf 565285) (lf 102266124582956)) (node (lf 86322065875085) (lf 1581121) (lf 8389615707) (lf 1638595)) (node (lf 810742502000967812) (lf 15906480269) (lf 3277083) (lf 810742502000967812))) (node (node (lf 1302673) (lf 3691421747) (lf 123709890928845) (lf 12885426183)) (node (lf 118209782210711) (lf 106115557187741) (lf 8389500973) (lf 13087703092)) (node (lf 6375596055) (lf 565315) (lf 1720444884832075838) (lf 1966280)) (node (lf 96768164659336) (lf 123709085524113) (lf 3547567) (lf 96768164659336)))) (node (node (node (lf 1597603) (lf 90673421238059478307651620) (lf 1540282755446259734) (lf 3359067)) (node (lf 1543675923) (lf 104465886920854) (lf 105784551419033653416149022) (lf 102264782405656)) (node (lf 972865490711117960) (lf 69823350956087) (lf 140203773485287) (lf 123157516910646)) (node (lf 123705863954585) (lf 114912455598217) (lf 1157564759124345056) (lf 16107880534))) (node (node (lf 319495) (lf 7449468971) (lf 123709622395033) (lf 3359091)) (node (lf 99516071190675) (lf 103916399583387) (lf 141302345474265) (lf 105563585773596)) (node (lf 120409073868947) (lf 140200686117039) (lf 1153054011597390000) (lf 12885450816)) (node (lf 11476967587) (lf 5436448781) (lf 3162383) (lf 11476967587))) (node (node (lf 24740957921293) (lf 12953460911) (lf 53332555767885) (lf 3408255)) (node (lf 1237015) (lf 68723570860061) (lf 15973802150) (lf 13892943916)) (node (lf 121506572181645) (lf 11806208975238779502624) (lf 2072701) (lf 15033983072)) (node (lf 12282290339) (lf 909391) (lf 3522861) (lf 12282290339))) (node (node (lf 1695903) (lf 3959840787) (lf 123709890863261) (lf 1105999)) (node (lf 1253401) (lf 139100906021045) (lf 139104396091597) (lf 116560312827956)) (node (lf 14966595743) (lf 1614019) (lf 140203773386943) (lf 14228774996)) (node (lf 11812503688) (lf 5839167571) (lf 3162443) (lf 11812503688)))) (node (node (node (lf 10000343173) (lf 95119232770189) (lf 122060287959238) (lf 3375457)) (node (lf 10403094675) (lf 104465886920854) (lf 140202833862871) (lf 10201194520)) (node (lf 50029725442067) (lf 69823216705583) (lf 141303419363565) (lf 139650191573046)) (node (lf 123705863938201) (lf 972888033719779464) (lf 3187075) (lf 16107962464))) (node (node (lf 1368199) (lf 16040468655) (lf 1008925627771322520) (lf 3449251)) (node (lf 99516339658901) (lf 855787295844155546) (lf 8302034753247350751392) (lf 117658213859356)) (node (lf 1286173) (lf 140200551866543) (lf 679987) (lf 13893107776)) (node (lf 3557138469) (lf 14832771277) (lf 3326223) (lf 3557138469))) (node (node (lf 95118293082253) (lf 11879686289) (lf 51132995575837) (lf 10201653272)) (node (lf 87421443301523) (lf 68723839311917) (lf 7449976939) (lf 15436447788)) (node (lf 8117414155484147122316) (lf 141300197744817) (lf 14020088513050138345532) (lf 1966275)) (node (lf 15503646887) (lf 1958095) (lf 3359031) (lf 15503646887))) (node (node (lf 5436088337) (lf 11363464594523139899412) (lf 139103053652125) (lf 14362402902)) (node (lf 10330320810210796666888) (lf 106115557138589) (lf 1135039063399416012) (lf 16107601972)) (node (lf 12819095703) (lf 5704818693) (lf 1153061708313116862) (lf 1966159)) (node (lf 58827831877675) (lf 46734814781461) (lf 3178833) (lf 58827831877675))))) (node (node (node (node (lf 1204357) (lf 129205167038635) (lf 121510330671253) (lf 3424597)) (node (lf 11879456905) (lf 103366241058964) (lf 9298167940976408625308) (lf 1966215)) (node (lf 119307280507017) (lf 103915996946589) (lf 1957999) (lf 12214362166)) (node (lf 53328528777233) (lf 1468216364241534982) (lf 141304358904033) (lf 123159530176596))) (node (node (lf 13221601413) (lf 130303739076749) (lf 119311441764505) (lf 3424613)) (node (lf 46731190509587) (lf 434201) (lf 9371950412022486253726) (lf 16107372568)) (node (lf 102815008792731) (lf 106115691405495) (lf 141303419347121) (lf 13893058618)) (node (lf 123705863905425) (lf 1794253) (lf 3350935) (lf 17047535742))) (node (node (lf 10268778629) (lf 16040452263) (lf 14832853147) (lf 3416479)) (node (lf 99516339626117) (lf 35738222026781) (lf 876643) (lf 139648446742556)) (node (lf 85837127663781805736280084) (lf 9371810785588751483038) (lf 16913170612) (lf 16107700288)) (node (lf 11611185285) (lf 13758931085) (lf 3408153) (lf 11611185285))) (node (node (lf 918828891648401540) (lf 16174817457) (lf 139103053766869) (lf 12214255623)) (node (lf 118209782161559) (lf 68723570745373) (lf 16040943787) (lf 102266661453876)) (node (lf 2080595991) (lf 9445602264933595480224) (lf 1153060608667254972) (lf 14362935382)) (node (lf 11208532105) (lf 132506252353741) (lf 3277119) (lf 11208532105)))) (node (node (node (lf 1335431) (lf 1053937981860438178) (lf 1540282755446358086) (lf 3408215)) (node (lf 14027202705) (lf 4228309015) (lf 69825498701911) (lf 94568200896536)) (node (lf 972865490711134356) (lf 1564735) (lf 140203907735783) (lf 13893025846)) (node (lf 106113677910173) (lf 8486466157489704943750) (lf 141304224686273) (lf 139652204838996))) (node (node (lf 7231862348606289805445) (lf 8707709976289488437388) (lf 123709622493385) (lf 3309935)) (node (lf 46732801187861) (lf 94905178124558541550665754) (lf 1585320401323032608) (lf 98966515908636)) (node (lf 102815008776339) (lf 106115691372719) (lf 1085498367919390896) (lf 15436562490)) (node (lf 8265006124671624773776) (lf 1925339) (lf 3547567) (lf 8265006124671624773776))) (node (node (lf 13490069641) (lf 35737416605713) (lf 53332555817045) (lf 3539325)) (node (lf 7822230220957885309074) (lf 68723570860085) (lf 1603340847549022244) (lf 105564659515436)) (node (lf 121506572230805) (lf 4362592317) (lf 8389615675) (lf 1597519)) (node (lf 1368103) (lf 663631) (lf 3522845) (lf 1368103))) (node (node (lf 1433745) (lf 3959857203) (lf 139103322218709) (lf 12886007872)) (node (lf 6715326495144419672198) (lf 139101174472891) (lf 139104396091627) (lf 13423247412)) (node (lf 10805829787) (lf 581699) (lf 1720444884831944766) (lf 16913072252)) (node (lf 11812520100) (lf 132505178546321) (lf 3211591) (lf 11812520100)))) (node (node (node (lf 873787397950718084) (lf 90673421238057828838834188) (lf 122610110881991) (lf 3293535)) (node (lf 1812127763) (lf 12752183462) (lf 123710025195735) (lf 105563317338136)) (node (lf 1269787) (lf 69823350956079) (lf 140203773452463) (lf 15436529718)) (node (lf 123708011454623) (lf 972891882211819716) (lf 1157564759124345024) (lf 138552827412566))) (node (node (lf 581639) (lf 7449600047) (lf 1008925627905638600) (lf 3391859)) (node (lf 117108257235091) (lf 105015911211163) (lf 123709890896033) (lf 13087506460)) (node (lf 981871590655615122) (lf 140200686117023) (lf 1007699) (lf 13087801408)) (node (lf 11476983971) (lf 7315628109) (lf 3211535) (lf 11476983971))) (node (node (lf 24740957888517) (lf 16174686383) (lf 68725987057749) (lf 3441023)) (node (lf 84022336846697872777953286) (lf 35738221977629) (lf 130857387475110) (lf 116559775957036)) (node (lf 6936696433977169445004) (lf 106115691421873) (lf 1711436586065690716) (lf 1884227)) (node (lf 15503515811) (lf 1712335) (lf 3424565) (lf 15503515811))) (node (node (lf 927837191354318982) (lf 1482805) (lf 139103053717709) (lf 14227767303)) (node (lf 1677910037) (lf 103916399599773) (lf 139104396091565) (lf 117659824472116)) (node (lf 10671579287) (lf 1630403) (lf 140754603065566) (lf 14362001487)) (node (lf 32438747504683) (lf 6107603027) (lf 3195211) (lf 32438747504683)))) (node (node (node (lf 11074084997) (lf 130303739125925) (lf 122060287959190) (lf 3408225)) (node (lf 10403111059) (lf 450613) (lf 123710025162911) (lf 116558433779736)) (node (lf 50031738724379) (lf 69823216705567) (lf 132507192107217) (lf 105565599039546)) (node (lf 106113677893777) (lf 972891882211819656) (lf 3195139) (lf 138553498501216))) (node (node (lf 1630343) (lf 11745452199) (lf 6376087579) (lf 3187075)) (node (lf 117108525703317) (lf 103366643761306) (lf 9445746397716005191840) (lf 123155772080156)) (node (lf 18143888187405) (lf 140200551866527) (lf 1666398938913718322) (lf 116561118134336)) (node (lf 11611185315) (lf 15906513101) (lf 3277077) (lf 11611185315))) (node (node (lf 112711552868493) (lf 16174686381) (lf 68725718556701) (lf 10470088732)) (node (lf 100615582834835) (lf 68723839311901) (lf 7449960547) (lf 16107536428)) (node (lf 8117414157133615890572) (lf 141300197744801) (lf 1711436585126035516) (lf 16913031292)) (node (lf 127005875298467) (lf 1712209) (lf 3424567) (lf 127005875298467))) (node (node (lf 9731940489) (lf 103915996881045) (lf 9298167940976811344076) (lf 15033491552)) (node (lf 88520954929301) (lf 139101174472885) (lf 1135039063399415980) (lf 138550545711156)) (node (lf 14966579351) (lf 954875284611965122) (lf 140203706269886) (lf 1966287)) (node (lf 102816082665643) (lf 1531274456545771588) (lf 3260753) (lf 102816082665643))))) (node (node (node (node (lf 1335429) (lf 102816082649251) (lf 14832803989) (lf 3490133)) (node (lf 14026940553) (lf 1499191) (lf 1826911) (lf 16912539772)) (node (lf 88520954912905) (lf 139100905971885) (lf 1648378493627121710) (lf 13087719478)) (node (lf 53330676293661) (lf 127008023060679) (lf 141304358904001) (lf 15436775508))) (node (node (lf 11074183301) (lf 6936768500368374268044) (lf 123709622509769) (lf 3211631)) (node (lf 46731190542357) (lf 532505) (lf 1843297) (lf 138548666662936)) (node (lf 102814874558611) (lf 106115691405487) (lf 132507057660081) (lf 116560715481146)) (node (lf 123708011454617) (lf 1925325) (lf 3416479) (lf 16913399932))) (node (node (lf 13490004101) (lf 16040583343) (lf 14967070875) (lf 3441021)) (node (lf 117108525670533) (lf 68723839311931) (lf 811077) (lf 98967589650476)) (node (lf 85837127663781805736230924) (lf 9371810785588483047582) (lf 8523849851) (lf 138551351017536)) (node (lf 12148056197) (lf 15906611405) (lf 3490073) (lf 12148056197))) (node (node (lf 918828892453707908) (lf 16174686353) (lf 121510733455517) (lf 12214919222)) (node (lf 100615985488019) (lf 106115557187765) (lf 130857723322538) (lf 105565196386356)) (node (lf 6375596059) (lf 1153027620231053472) (lf 2089087) (lf 15034024032)) (node (lf 11879637129) (lf 132505178579089) (lf 3408193) (lf 11879637129)))) (node (node (node (lf 1335443) (lf 1053944579064422562) (lf 1540282755446358038) (lf 3424599)) (node (lf 7674638256168252833928) (lf 11437260579116744491030) (lf 53332690001951) (lf 98966247473176)) (node (lf 972861642219094152) (lf 35738356244535) (lf 132507192058031) (lf 116560447045686)) (node (lf 123705863954589) (lf 114912455614601) (lf 141304224555201) (lf 123159664394326))) (node (node (lf 73735) (lf 1433647) (lf 123709622493337) (lf 3342703)) (node (lf 83417800140907063963435012) (lf 94905178124558541550600218) (lf 123710025212113) (lf 100066027552796)) (node (lf 120407194820755) (lf 106115691372703) (lf 9445818464107209818288) (lf 16107651130)) (node (lf 1335331) (lf 1053962173398220994) (lf 3383707) (lf 1335331))) (node (node (lf 13490135177) (lf 11879702701) (lf 68725987057755) (lf 3359103)) (node (lf 7822230220957683957892) (lf 33539064438813) (lf 131407143297191) (lf 13087637548)) (node (lf 88521223348365) (lf 4362592289) (lf 8523833403) (lf 14228676692)) (node (lf 1324083581831888902) (lf 647239) (lf 3178785) (lf 1324083581831888902))) (node (node (lf 1302663) (lf 3959873587) (lf 123709890928797) (lf 1638407)) (node (lf 7895918115861830975622) (lf 103916399665325) (lf 132507057873069) (lf 12080242740)) (node (lf 10805829783) (lf 680003) (lf 141304358887615) (lf 17047289982)) (node (lf 11141415048) (lf 132506252353681) (lf 3227975) (lf 11141415048)))) (node (node (node (lf 4630618117) (lf 90673421238059478307602444) (lf 119311441649815) (lf 3318163)) (node (lf 3422773267) (lf 12752183446) (lf 140202833862875) (lf 13087473688)) (node (lf 32437673631771) (lf 69823350956063) (lf 8855513644349823500462) (lf 16107618358)) (node (lf 88521223381137) (lf 7969930299079227113608) (lf 1157564758318907584) (lf 139652339056726))) (node (node (lf 1122439) (lf 11879702695) (lf 1008925627905638552) (lf 3424627)) (node (lf 99516339626131) (lf 104466222637226) (lf 141302345474209) (lf 13423050780)) (node (lf 981886983952629915) (lf 105015911309487) (lf 1007667) (lf 13423345728)) (node (lf 93469629776035) (lf 100344827939109294114897932) (lf 3244303) (lf 93469629776035))) (node (node (lf 42334217805837) (lf 132504104607919) (lf 53332555767837) (lf 3506559)) (node (lf 84023517438318590189256710) (lf 68723839311925) (lf 15503769766) (lf 117659287601196)) (node (lf 8117414157133615939732) (lf 106115691421857) (lf 1711436586065690684) (lf 1884355)) (node (lf 12282355879) (lf 1695943) (lf 3506485) (lf 12282355879))) (node (node (lf 1187857) (lf 3557187605) (lf 121510330736797) (lf 14228185172)) (node (lf 2214797335) (lf 139100906021021) (lf 132507057627309) (lf 123157382692916)) (node (lf 12819095707) (lf 1613893) (lf 140754603065534) (lf 1884239)) (node (lf 32438613270563) (lf 5704933395) (lf 3457357) (lf 32438613270563)))) (node (node (node (lf 13221568645) (lf 130303739125901) (lf 118761685827734) (lf 3440993)) (node (lf 84672462880915) (lf 532535) (lf 140202833862815) (lf 117657945423896)) (node (lf 10404368998033204142098) (lf 69823216672815) (lf 132507192107185) (lf 12482797626)) (node (lf 123705863938193) (lf 972891882211803272) (lf 3227907) (lf 139653010145376))) (node (node (lf 1122313) (lf 12819226795) (lf 6107586587) (lf 3219847)) (node (lf 99516071190661) (lf 104466155389082) (lf 9445746397716005126304) (lf 15436316700)) (node (lf 33537319477269) (lf 140200551833775) (lf 2072789) (lf 117660629778496)) (node (lf 12148056227) (lf 14027432077) (lf 3211543) (lf 12148056227))) (node (node (lf 95118293049477) (lf 106114751766673) (lf 123709890978005) (lf 11543830572)) (node (lf 118207768879251) (lf 33538661785629) (lf 7449960491) (lf 138550008840236)) (node (lf 2214846487) (lf 869299194305052832) (lf 16980484285) (lf 17047249022)) (node (lf 127005875364007) (lf 53331750395921) (lf 3506487) (lf 127005875364007))) (node (node (lf 10805715085) (lf 12685058213) (lf 8265136760400524181660) (lf 1884167)) (node (lf 84122774184073) (lf 106115557073053) (lf 9298240007368015970476) (lf 139650057355316)) (node (lf 14966841503) (lf 918844288368394372) (lf 141304359002353) (lf 16912449615)) (node (lf 129204361732267) (lf 1531274456545771540) (lf 3342673) (lf 129204361732267))))))
set_option maxRecDepth 524288 in
private def p2292763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe407647c3847a1f0a28bc3db0a2d078601d81e089470f64251437d86e60df21bfc37306fd14661ed8518894b0f64252438d86ea0e321c4c37507110e2e1ba838a91b3090446c487d829a21f24a7c3310b0e0d9a453c8a10ab120ee1c388a68b7316e403445e58b2220ea191c5e5064516762ce80008407080c11445e18ca21782404c0891011253607482969297013c39b4949824e0ae24a3c5210af51f2632887c8928b07f415b494384020ada2fac25b00e90e861d085070bea18fc3134941808a044249fc04911de044c1e4893d8042019a49dc1e7052524e60758296926f0f1c1e4822a926b1444297493387e624c644d8558925f00e401d8292925b10cc47e492185ea24821ddc3bb078e14ba495c085005924961c3874292270bac4928912925301240854927826a0ae2492c32b05d616ec43345cf8b0e1434295418980d206242d9863d0b9d248e036806b0691248610282b6923f144c2bb491d8a8e15622f2c5e500d116e631585b892371234466490786ee0f741c1839891ef23dc483454584ea154c1fc854492330a7448bc2a50d210e061b98380922b23dc1c0839e92270cac1b249118a1a14c2241c13b0905243e026808e921b036c086490b81be1072484c3f307fd241e2988533078e13841d74905861a14142b549038886106a480c0d3081d23fe1e083bb07291f5e28287d691fb013c08948fb8376233a47cc32f065a01d247bc37306ea0e5247ac263100923ce19f834100e923c61f584c091df012404748df8682237a476c3db07aa14c2475c4eb0ab9202e26383fc8c0f181c405855c91d3156429a83fc91cf0e0c472c3f30821238e1d6847c8a2b076428a84d2890b0a743894481890a0e9424048e1852a075c03a88df81c20a5a46ec1db0535236e0ed829891b3139410648d7824e055a46ac1d90a1e134a469c26711a301340f848cf84da0b3413d48cd8a8e15b2465c1db1193013c0f848c7853a1c0a462c2a50d29230e027839e918306e414246438a1a13422d3c5a70c8522fe12c8360917b153445dc4590ab122e60b78296916f10741c88420916322c40eb8298916b0cb4459c1d7052922c603a8171052d22be45288510ab122b6166882091570a9435448a985f60a12453c04f0735229622a83fe91470e1c26848a18a6a0ffa44fc487084122762ad889b90a20ffa44cc1d30fc1225e12f825100e9171e40585c6912b037c04f489387c614ca448c1db0529223e0748298911b0fcc1fe488b81ca107a444c30d0529221e0728296910b0994299488383a60a523e5c1930f95220607282988c171944305487f864a0ae243ec09b088a04d243dc1a304c60d9a2f2c5b90c56179243cc17310ef022403a487582fe01d2439c50b10e313b4294486f8a121342436c0e100e921ae2c881a709851f3e3e785e090d3095403a486784d2095c03a486587da01d22f9c3ef098108ee044823b00e9166e2cd85f30741218e2a3855690c309b4166827b0f7e155a42fc4e10a32091c12082b690bb0fcc207485b8a9e0aaa42cc5370ad9215e28882550a6121560cc819b0e81214e122823b03e1214632386058c761812423c1fd108d213e129835f048607c2426c3870841212e2fa83a090930bbc15c4847866e0ada161c2c30e610b2638082c90d91211614e871086770cec19e807490870c643a445af8b5e1784156480f864e203a420c48d0ad920fe0b6882f85720af40b8882e907b0ce414b483b87d210cc26148398c9e190241bc333066a01d241ac1f1036207ca419c201045120c612a81f0905f08fc03a482d838620ae12e81f29053076c0f74827870e107a412c547104713ac2ab48218a9a156240fc259038607ca40ec36902e20d8240dc1d3053120660e881ea902f0cc42bb4815802a204e1b983750735204611382290796018a407c32900e9201e0eb8806901b074c149480b8c46192a404c23902e201d2403c32d0525173612981d703e116b62d685cc900b094c03a480383e607c40d881ca90030cac15c45a78b4e187425647ff873a0e6c1dc83808ffb0b742ae47fb870e135a2e4c5bf0c7e17223fcc259038607aa3fbc7f704b209743a247f78d9a099436e47f5886202d408747f388ae100a3a7c74f00291c861f4839c8c4b18ec31246698e4219a400a45a98b52181420147f184ca14aa3f7c5410fdb150c3c547eb84ca14c23f4c5690fcf193c30d47e582f204d23f1c3190ad916d603483a10b6a18fc2fa47e1852a0a640bd80ee8c43188c31047df8956190c322861c8fbb037414b47db88ae061c255464f8ca2193a3ecc48d09551f5e24385688bbb18ec2ee47d583b6135a3e9c6550c1f18ec30747d182ee11222ecc5ad0bb118ce29e85590c661f3e32886408f9b11742ac47cb834a01d23dcc3310f711f26319853c8f8f0fcc22e83fe8b6309940c88366808301a402085b30c7a16c22ddc1250571169603485a50b751f1622c84aa8f8706d40f047b9866a099403a80490f711f061bb84008f7f175432345ab8b56181a3dec22d045606cc10745e78bce1eee32286428bb719442ed45a1800201a42ce863f0b69167e00085a10b3d17a62d685e88c07191430147b983e207cc0d881e08bab16a42ea47b78a9a155a3dac25d0a550ad617a82b504551ece28885768f63076c3b447af83b607c21d5c3ab00291eb6333829f0cd9) (ReplayFast.packedGroup 6 0x271e1f980a708ba13ac172889c8f670ccc3d944cd8aaa191c31284cd07f618ca0f0c1f1106a07824e2c48d0c16193c42e828d1081039e073863a9387116405449bb91f226ea4e0c305050926ee4dd80748b8f171c07d49bf8f7620924dec26f06320a3a4ddc0e7052d26e602781f2936f01340f949b582ea03ba4d9c01f070126c62eb85d50b56191c453408583da02140f749af830e123416e89ad8a8e26ae22c87de85ab0b8c16a87469177151c45d47c5830612343e2487782da21da4d4c23f048606da4d3c2cf0559080e2778202934b22842aa49a381ba0a624d0c26304a623e403a829b81c20a6a4cfc0dd0fe926760728425083d266e13281db0f5e234c02788f906ce0a6c0b781aa8b07160c2bc499985461c74391872d0e5e266415286929333099402787af053a1c024cbc4330e4526560708110932714342694991822605bc087498f83b62202107c22d044e13bc1074987833a261a4c6c5091145262e13281ec931314242694987831a01d24c2c5430e4d260e211841a930316441f4853090cb24444be886492ff06641b4423b86620d8c1b088b9047525f6286857502fe15da4bdc04d0731169e2d3855c8fcf13ac36540a98ada1f9c25540a3814602a42ce49798d2e055a4bbc199017a04324bac30d03020d7a4b9c0d30531177e0ce818d11f2177a457c3f308aa22ba3efc7df0ab1035600d802703dd024e04980d48ae315c420e497181a60604088495784ba07b226cc50d09b1177e44b83608bbb0f041c040d18bbe17742fb865501a114e61f9840c881f14e426640d1881e14d442040cd819a0014068480592de255c47c818d100a0d824b7c19d04c60da2392c6030c191b3e39284650d9d25b60e381bf0cd125ae0e383aa8d9f11d436749698e02153438c4967857e0adc17581348a7b14f4323489b814e117444d88f692cb08f40da820c90d3099c434496382de03b2436c3e9073d077e47c8295052e077c43646b185f61ac24b0c26105fe0d924afc48d0ad11d6e305864f081a1d6c2b445a9814e11742d488f692bb098417c83688fd31fa4254495b8d5a0bfc363416b8d7e03140b549598d5e031431c495791f20d8a4aac7bb0ab1058e08e81628b5316a432349538c8e18141fe416b8d7e02dc311415f82be05ac25549518c4e124a489c0c5016e18c247bc54d05a61f32476c50b0ae921e60ee84d290e70c642b5486185f60be435543cd8d7a02dc062863e86df0f341e884a886d70dbc1b583fc8f8302843e0485f83620a523dcc3690f720d8a3b9c5051145196e3b9865a8efb1bac279874489f313d427c877d002600240088014909702dc062863a86e30dc41378704907f113425545818b0215fc3cd44dd8b1e16343cd444189ba15a20a0c14107fd0fd61fa87490afe1d121fac5830b1a1ea20b1c3f5089a122c220416182c2058c2b6481387a60f442b4437186de0dc43e4440188020dec2ce47c383920a123dcc32f10cd1d7e186835e8ebb121c224465b8012196a39dc36906c60cbc44b46eb8e761baa3adc3830a0a13423abc315062e168a2cdc3e10b3617ea383c54f06222102378c6f10e0d1d4e38680130012004431c47518a9e21023a7c00f000e032a3a6c4d109ae091428c474b8ad21f4c20645ef8b4617bc1b646cf80121b3a39ac17702fe1122369c30109ea15922e4c6d30dba13cc00485c88e0f004c00880090c691bae0098011001218da2e4c0110026184a08fc095023e172406b46cf80260044334465b8026196a2d0c1f50b411ad620184ad06ee0f741cf45138a26134234bc175013a03c2344c2f500b6089a343c04900e919f619282e904b20d7a33dc339057d087e02583ed011d00b610f821d0059197e32f82b88cef0ce415b46738086023a15dc80f00ea049415d4671888a0af232fc133075119763b98201040a002432dc0110c61194619987b88c8b161c48940738a9a2182037c06f00e5005634280148c7f19f431f463d8d0e18f231dc65b0c7518e633386388c6f19b431b46358cc618d2318c6770e9d18ae33d86308c471a0431546178cba188a30ac6890c2d184e32f86148c2319c430943af8ce618421bac03d06e90e3601d87c287170f5c1c6438987ae0e221c2c3d707150db61e7836d0709004e00983ae801300241d7401180220eba00ac75b002918fe3a980148c7b1d7400a463b8d2e005231cc707002918de39a80148c6b1bac00a46318ea20052315c7570029188e35a80148c2f1d7c00a46158d9e0052309c74b002918463a6801487530ea400a437586ea00521d1c3a300290dce1b980148bfb185c30a45f18c2e17c2000c62b000117e631585fc8ba318e42e845c18c7217022f7c6390bdd17ae31f884a8b3b18fc2ce40698c7a01a22e9c5eb0ba514f631d853c8b6f19142db45e38c8a178a2d9c6230b6517de3118610876f18c41db44418ca2110229ec6370a7916de31a853c8883184c22043b78bee0eda2d9c5f9076d01a62d980688b4716dc03440018b4600023ffc8ed11ed0e861e983a08bcb0f6c42f407380e620fa020c8130ffd00be01780408a0f069c2f241cf8afe21ca06ac03101a900ce01981ce87c30f341f0449387a6141a1f8c3d109250e1601a838481b300c406c40d78062035a11dc3db04750f661ec887880a300dc02843d587aa0fc2077c03901dd03c601c80f081db)) (q (ReplayFast.packedGroup 6 0x31c00c86d30e32016437185450e1e02f448c40598032098406386670e1a080c0948139080e0d7c491817700b201d40a585b9047e089a094c203022a0064130875f0251080e00c80c704c2199c386815902ae0084030805b016e16e431c82030ea60d7c4d48875089104a606380190da61c644b4870104c2199c386840712ba0d7c38d89230b221c4c02c80a101921c3c22a891d1262190429d85ae80b3199c386815d02ae22a4030805f02ee086c0e0822500ea18e4123812909ce1d4a00cc0190e1a199c2e140198ace0064063832902ba01f40ab805904d20d7c4918127106a18e2194c01904d20ca414189fb0e110ca6371891901720124401406588aa100a00cc6670e1a0064380880f081900663868667080e1c6c00c80a10d9204ec13283690b1a1c6416888250c9a176447d86e3016e256419481b5037e07b200cc0c702ba055c00c83cb077e119c333870d10ce01d41af82470a590066063815d00ca1914386866700ea219c063815d0032008c1af824303d51916063815708cf05dc206c26506bd0aee2768564818f199c38680c705761b8c233859108e60684322886704c209a420683628c8b119c0d0859106d1119e333870d08ce170e38d84078b0e101a23dc8d50e29119e38984670a8e0aec371844b0cce1c342e1826508f61554320864f0e2a2354384898706be0c34420856b0ee61c4223dc1c308f508d62b682350ad1170e15d86e3018e0a1223dc4eb0d910826193820888ef071c31c440d82ee0a140aa802300c90b26333870d115a247423d87008577170c16484670cce1c342a2870f081a11dc32282cd05c21c04364826109de0814115805b0575191623b84670a8a1c3c2c3871b0a8e164438985c3018e112c2ac86410c9e199c386891904ca0d7c18688410e2210944bb811302f61a1a23bc4670a8a1c3c20684770b0e1c6c2a385910e26170c063844b00da095c32285590c821784327891906be0c3419388410e021c441368425055a25dc089811501be01140aa863900ca06f4101464580da199c38682cd0e02203c104c209056d170e0cc89168b77151438744798c061eec4d244678e321504371858d1232066416444078b92261c16441518b0e0b22063c0c70dc60544203870f0a8a1c640d9c58d0591031e06380c5016e18e40da81b31315031e06380c5016e18e4194c1bf036e075438a42c984ca0da2063c2650dc6031c364814d0142112c164870f08f21c6415e870105c213ac0dd83288593119c164447b8c8a1c6a233c1510b1a0da2206c47708ce1d4a194c54d0b75031e0a980a10896098406383290e02103427484f50e3225a423d8227037216e437182cd0b77233c3df855a8b7302dc0e0863888f70f1c277875308ce1c3c27a871904c208742a286e3016e18e40da81ec881b031c1308153045608b40d9840c8653031c1308153065208ac100840d8c7202c405b89f50d210ca627a83c709de1c643a9867108ce08043878639016e151437140c784c2054c06280c7004e1b8c387822d09ea0b262a28718833b071c142414989c60ada02cc19d00b2057209cc1390e320b04003800502761c0416882cd0d921b8c0e48959050904e61608149027213d416481ff8a821b8a09cc2c10292163400286670e1a159423d84690ea6150437182c904c2017c115822d03fe009c4c3815512c205dc09c41498b1a001c333870d081a16e42b2814906520da20a4c19d029116e627984ed0ea604ac4fe82b88a0713b43a9432990ce0ca42dd440d8b1a13d413086d300be11ec234822b040a1d4a06cc5b90b860362099c4e3057d002e005813282d311542a385590c82193c4af860b07e61234206864b0c42210411a885d02d20f4c01884ab095201ec2f744fd89fa0e9c28145df85fe177a2d3c2dd0b4d22c600589ba85770bac15d489993be22c2158c27105611ece00688988aa30b4c45e41638aa2058a2e4c5870f6513c627885c880df01ac037491390c2256a425c0c9122513e605d884a89e313c427c46d38b1a1b4a1c5c03d07150e1601e8384856315340fb82b090db10cc43649b588ba26d20a4c149105d280604c811093ff264407849c9840a0af24b3c2bf02ea259a32fc327057a06cc10641338266003c00283ad0cbe272415e49fd857a0c9c10649fb84c626da4fcc32505291fee0ed87fa8fc3277c3f04389807a0e224fbc8f9127201d219bc1d7066e0a5223dc30308f6159245fc301117d241648282948087098c02181f293eb0a9415086e293e70d841b18253130d27c60ea84d2937f26fc3294899801e22624d5c2dd135527be2a3856a93db03a421049eb91221a8a4f4c2f5024e056a4f3c29902f60a524f2c17f0841278e2a3856887ab14ac29883bd01160f524f0c3390aed1056321850d071210542ba45a788b2061c2d348e98c061eec47449df807200ec14c49dd830611642d349db83ae0cfc14a401d83da00740f849d984b6010c4ebc1c503e5275604c8296936b153444e49b1936224c23ebc09d13691c961c388a30fae106a303c1bf038e185207ac48d01e903e6053845d0c0e0ffa07bc0a708ba24c207ac3f301ea03e407b87251149274e1a787de93a30b6c41240f588aa12ac30d861d0c16180c42e80f51211273e1e18380939b141426a49cb85d6261c1af49b18a7626c413d47258e4a21724e4c23f0419) (ReplayFast.packedGroup 6 0x65c05c8101029a1bfc16a8607105202e43d24197809e1dba0a6c99b017302e40cb80370092150c0a681db089e279c4b78074829b065c02480b902020ef405980dd02990ef60808197009e0e1444587990092011401b87910f0e113c186862303a6206c10d80d30ea21cb20cbc0b902020b542a181970faa20a40df81c706e9065e3b4810101720b544ef83bd0716065c3d044078a821e9a0cbc1970082071c0f943bd81ca26b4445881b13950bde0e3862285ab02cc06e810e832f178c13380e1080e26520a6c407021902e63838101029a065c33686e70e8e1d0c43285350c821cdc02780b905aa1aca0cbc14d020225dc4ef886505ee0ef40cb80d312ea123415186fd0a8e222432b85f708260e0c3ea43bd92ea123446d80d305461bcc37e885d0fa6245a17bc975091a0a8c35689ab0df9065e05e810d133a101a0a6c101029a19b4373874310ca1cfc2468737009e02e435982f70e7a0ef40cb40b98cda02e41dec0e111f10bde22b83b50c021814305861f10ba25c42554197809e206c08787f5018218da05cc9e51036043c05c8636829b25dc0a6853f0202277c43281db12ea123415186f30d5a256430d87da829b04044bb89df03b6134c4f38295048e01d41a28049032e0bdc44b81130bca14641de84e5029a0af2432c1db01ca222c44788dd103621941ba49e581ba02c408749d187da0e724e6c0b3139702fc1ba49bb85de1b7a4d6c0e5021e0434041840685ab0b5445d490187ba12b2080c10112021e924cdc2a30e91093e0de81eb049e096c03a498f8162188a4adc5e303e5040608089010f311e2e0df81c70c7d1c1e4ad8740884b02e4058863e820324040808742820706fc0e386368203263c480810301a6039406e81010f1610c42128791091a1c1c44f86b9050a061c3f782c113591c1e246885d0c16186c3ed86be884b15043c88425113e0a1417883050e0e1c9a44fc1bf038e18c2212c48d10ba183c32a89170f45040e4c7890102061094218804f0f221e1c44f85410d7e266c3d149ab8a8e257a48bc8cd069a05a244fc0bb122d10964c7878b02072404212842b052e0e14081889f061a1e1c35f818708ae02a42a389a58a821e8a081c0bb0205263e4c789010e85226602280b91131268615186f2933b01240cb810a93370b740b44917922e042a44cc10b0317062c44c498f920225da4c3c2a30d5925de15186f8820703944ef82970532040c121810b0092279403a4141828212aa4bac2a30de921a601b886892e713cc37849019202277c0ed8299052a279c06e8105112e134c123851912e606fc4b5497383b60a64082882892df091c2694961816602fc31b495f830e26aa1dac457076914d639f848d03b614d2480c90103b60a644ef89e7020a23e24adc2a30ded24061518901131e076c21a804f03e2076c4ef89e70bc61bea480c4310dd914d6305864f111214d4480829892b31234305897310b922260ed8889108124c624685388bdf0f3c2f74679806200d447286789247017c318478b8a8610d23a8c48d0ea21f4c42e4707891a1c1c32986570f7617dc42e878b13a21b52081c103122f065c20348fb81ca10944ce8385009e1fd408780c11036188a47cc8970e8922b60048013115923d61f689108e1b076c38648f384d214ca471c1db0e1a07c2470c0450225233e0d1819100e922f625085749163037c08748ad802218ea44cc19700e9225e2f187ae811b14a4046852a90ef277c2cb844e90eb0e1444548678096219a434c04b00e9219e0cb811290cb01144a0810f0b5e214601381ea906f1eec48e482f8706273240bc953123919c61818670901301d40928808901f076c4c9480985ee0ae2402c0090022004c31547cb8a1a14a23dfc0130c211df63a284ed0ef91ee627983e30a511de628880748bbf0e1420d42c98bbe17d211dc81713be08ea112c2c90449086e164821a8ee70b2447a414b8592052a3afc2c913951cee16488768e1b0b244d04689859222c2343c2c913ed19c616488048cbf0b244cd45df8592177a328c2c910c9191616489868beb0b2439d41df8592077a2f1c2c910d1176616487b880130b240044011859200422e1c2c9112d004e16480128b730b2447c45af859220222cbc2c911e50cee164833a88f70b2441b444f85922382203c2c911310f6e164886687af0b243e543bf859220ba1bfc2c9101d0b5e164865080eb0b2403a42d585aa1b0c16b86b2803f007c1bf43bd8b2e1592068c48d01a10ed61f980ad07fd0cde062805f02b5050e32f82b8827f050c09f84aa865306641af4141827e0502175c8510aa90b3605d88a885930f5c1ed84d10ef10ad60e18284845f1234420897509550896175896f101e27ca10dc9e7066e01d20acc5450e79052e17a8943001a052c11c815902ee17d2101c7a912361e9a0acc20105ea0af20a5c201001a0bd40de8689057a26a40bb807482730e9c471401980321c5a094c32b056d031e371805b8a821c6200cc0190cce1c3423d898680b314c41de852a80330064130835f00b2006413080c70cce1c34407805b02b20ad409584f709de1d4a02cc0c70252055c08a801902ba016c38086d30e32016437182cd04da25a413086670e1a1c14203836906be1c6c2c8830d02ee1c4c15680750bc2178c11786410ca6155c164856b076a113c26d83a08253))) (q (q (ReplayFast.packedGroup 6 0xa7c38a41b1853e1c5a08dc04f086607bc0f982370bc60f5c071811081ab0a7c34840578152159c1fc805702360a8c33181b103b6035437641b1823625da06ac433009e0a640f880e10bc60bcc4298519036201d41d380d507d62452179c1db09a5046e02b80a90ace0d2c08d82f303b6277c14a89e709a6091c1eb80750092225c28c83ad094a15042ca876b086623c2179c0a902361da41c58433009e1c843d041b188660f5c086811301c221a2080c45d12a604020cbc1bf0c79046e21480e5135a046c40d89cc82eb116c1bc83fc823710a4445410583861fd2080c2dd0f99015e151868f106e0a8c34780570a8e1a8c0ed89df0532279c06986a50bc604040f6869f03861a3416d88250c82182c32788e5105e15aa080c9e7111e178c43281ec81ff11442ac40578626015c07f8057061a0a540ed897681ff0a8c37140d98cce07640ea83d7140218e204bc3ad124d016e151868e80af0c4c02b805b00ae0c3404b88370fba150414a81b10d69025e02b810104220c44186809701fe230c06c40ff861a0c4405480d9125e0bcc08280bf0166220c31e40978d261a9c179817480af04040cb80ff0626199c1a6834f0152015c38a871711aa1c241eb892c80af0c4c382870b0cca151c18b83150152129c05080bb017e02cc357863908ba06bc2ac86410c9a191c32785ad0c0a051c0a2890900aa015c02987570b4a167c30c83f70236025c2da83f1088218ca07fc19702020c44186892f068e1f7407f8295060e0adc4b64307836208444b5896481ff065c1a38285060e02ec07f434784fe0c3449781970aa6040410880a906960d1c18480bb02090d1e186892f032e02a41788307020a03fe18680bf0166185c0e9880d01fe07ba183c30d125e065c1a680a9060e041614b8105125e0d1a082c0e1086604144ad876a868f113c02481a502250c1e2a3845d0ab2191c302830d014202fc0598909052e0394441862a824310fc1fb8120832f0c4c348830d13d505d61428297052a0ae415b809902ea074c4b284f9075a04d2080c311061a040441b819711ba0d1c39883070d950d1e17989ba832f0c4c02d410186260c440cb83470cd2040417786c88cd30c4418680a910921b2c47c80b30cd123e6497844f009206944cb81128cd324bc05f866903a6203407080ff049d21262a3834d061a02a417782f10d5611742ac86470c0a221c36b83f307fa0ddc4978295089e1b440ed804910da1e821a3c69305de1a320cbc31306220c342b3834b1092237408086c903860d1c0cb828491bb1f7446e8285118602fc441866891bb1f74309c1c3037e071c30948c38fba24bc14280bb017e0a5c14a82b9056e03840da83a902692126186831106261a4c348868d052e212446187d6815302a42b3834b01120a9c35048378a821a9a3dec7bd0d8503662a087308153159c1a580a8806300c406c47d38fa62162054c837054e02243538455053e02a4348848d0d3e230e35187fb0d311ef6062863c881f103c2aa4241926e0f241dd82410f7922260e381bf002920de15388370112219e2a0868e90cb06fc0e3863a906f0224419c2a311891fd605d89c0817326442f1408981121d2405c829f0e35185605980bf0c290226044874101720a7c38945e58a821bda044c0890a8602e42f287db8e060a7437345e58112150c2f247c3906e194a35ac1c70c79179605c81ff85460a7c371408981720224057c70f053e1cf2044c0af058207fc05c86b50e061d1c22a8169053a247439f86e70c82176c39b842b009e17940e687c30fb607cc14080888fb709f445881028f870bc405d871d021e034c4de46b585460b0431287c30e0e0a7c0278455123a192c31086470c0a05a433387110dc602a4243890b08ee07cc0f782370fb61abc0c386b5014202260898991011206b23edc0bb10ce264403a47c3858218940b4870708561d4614f87108e0f0a7c3844625853e1c62207c647029b1894302840f07f902be0ff80b9029a02bc38387470ea20a7439b86e70fb61b3417287c302d21cfa3edc04f105a1d121a3c20112860af44d48177068d1f0e2a382e51176190432787250e851d463a384550a8e1acc14e86e701760a140e186cd09d6155432087430e6e193c4e287250e7d1c1e0a6829f015d14d608781bf038e037c31e40af8e061c642a3845505461b8c29a86af030e0b744af80af1176121c323864b121618143108477095a0a141ee80a108060ddc46187088a6b1c6415186e308aa02ec14281c308ee1b2416d81690e2214d4054414d829a1c1c14f8747053a1b9c39b842b009e1cfc3a2816905ca20b436647078e061c1c057414d8ea21f0c3a386b30a8e115414e86e701760a140e186cd09d615543208737138a05323e1c29f0ea31c0c38c86af05461b8c05d828503861b2416d81690e221c1e21587088bcb013c0f78925008107fe2f281ff0cdb150437341ff853e07fa2f2c29d03fd16f60e281bd0c7107fe05c81ff01720a8c3814477837e11da29ac48712150ef615b83bd05790f7e24983a10c5e0f7c2d242c78dbe0b1c36543bd82ee04d21cdc0bf0f850d4609389c9002102a62a380a9069a274a054c547119a02a4329835112a907060e08832832f02cc05f863880830104015839a815f1c644d78710800300042de80ae829b10ac39f410186260c4438040b98172) (ReplayFast.packedGroup 6 0x70c36d82d11045010e021809701221afa04bc039001a0b343d940438086024647b87e6807302444a682d50071010e00686bf02d622a201cc00d0122253414a82750ea215042a180a90d02220c0eb862301460284140816b018a008401c872d05a6010a01cc297007224e43b9835f0352220c4a6887f056e025c09a84e5041a0e9421d85df0459028e048800d110609d43a885430f0e02a435188a9050a1afc16080a70085024613a875101521a8c2a18787001a1ddc3aa86810cfe0c3419283310b721cb43d280770122028c4548285069a1afc16086db014e226c47b85a9008614ec320837b035e178408b40a381460284048800d064a1cb413a87510a8602a409d82d30e9e010a051c681001a0cbc3b98091017205aa048c28304ea1d4400683310f4a0c94396854d061a02a435185430f0e1d5433f81bf038e070c31186db012203a41688825013e190432381150bc2193c30282b1055a0abc2b5853b09be07d424980a30c4d0b5642f82f68087150c3c3845d001a1fd4329804306620b543d24043801a0a5414b894d03ae188c021803885ab1a0418685b9119a27ec0218487070a27b431140a981ca0a64054842b0f6102a60068681110e16e40d180e50222012c43a400d8e8600343cc80a9054e1a8c16a80e508390b563a182a70d4600343cc82d505bb10cc3b442d58e860a9c35180a910ee1da41c583d70f4103ae2a1803c81531e943a1854303fe1e1a006c743094e003405487e6801b1e942a08743001a0a9c351400d894e003435f854301761a044ed88770fba062c0358049133a044c072843502021e82006c7a30e860b7422c8877009200340dc81c3037e071c2a186db0c461e1c27582d50aba169c32383dd029a0ddc3b4880d0731003643b804900d6276c09d856f0d02003405980dd050a20f404f810b061204dc39d83ad088e204c28b8574801b1d0c3d1818705ba116443b806b009204ec006856f0c4602fc14289d906120ce41a884e50af1003644180eb001a0c3419c824906a6179c3bc47e78a861e1a2b7c2750ea21d0c15386a310ee012403589db0ade129c2a9859904ce09fc34080d90fcd204e0e185b50fcf1ec40f5456f8e860a9c35184a70a8216642b786bf01760a143eec0bb102606fc17b456f84ea1d442a082a70d4604ec43b806b04ce206c15a82850db606fc0e384eb0c46169c06e87dd013e0f7441e856f026e1f9c296481b850602fc059862301d7074c0758876902703744ce88768f9f0ab43e78556901b10ac1c542358a8e247411a8640878b142429541ef809e07ba012c025078a0e0220fc0df083d16861b4836103460dfa08bc54f055a216c08b81190b411f664df891a8c3f1e443cc87a30df21afc304c91b05c6194c3dd88ba87ab0d841b488cf048e0f5207ec0fd0132258a2e2c54f10e5105e22e85550c96029c2d58402876715343e440ff8c3e1f6207dc2f10d6501e6172855c807f060c22e80a70e721ccc3fa861d095a00fc30486050b5a191c0a380ff0ab201e41d985490b3500fe053845d0806060c3fa861d095a0ddc3a5873f07ba171415087030e6e00fc46d8742807f034c07d803f073e105c1cc47f58c061eec453456d87da14c218ec48d0825059e18e82ad02ce15b218dc29511a6165a119c31b055608cc2b547e7874a0eb428047e5800a003c06d81cb0166042a006c1d300191f36002802101e20d3a3dfc7470d9a1c7427587b6821f27fc08747bd8e260a7c3a0405780ae1d1c36682d10e391de62ac855d0a9a1f9a077c16f01dd1106132894f035211023aec1a5119e02221a8c3510cf513660ed84d88eaf15043d5441d893610722efc0d909f5056e0ad807f02ad10ee21d85de8ea31e8c2a086f88e97029c3e3472191b61e6238fc3ed0a65172e1bb83988883165c2e5441d8842110420e426b84d609b438046b582e20d0a200c3390529028e05184008cd318643d345f987a217be1e785390ee9172e2c285790aee127c3bc454b8bc6243a272c4470fc90d4646c8576858f17e42e542c389ca259207fc54b01fd07de40985470efd074613881f710b506de0e881b682371d74466406193d201841a84057858e0b6c161403d80ae1a742f78789053e0a8c38786f30ec610cc02782d50e42227c01e811a8cc7150437646198a821bea2f7c56706960224054869c8b6b013c416459591221da228cc54f022e124442c89a68a07013c41544f98bc620d222dc193132911460158372823710cc02787211052046c1c542358c9e08d2227c4f30a05065e2a1869c82cb071c0cb403182ca025401843718e3e153c1b84441884e0e121efc869072d093e1e983de8437277c10d400380062262006c00d049d10fe215883a806b00d42f743d7809a27420e0c2ef03810d4617a8350866f0c1419b434f834624a21a6c2f905690d1e3d088cb0ed503ae02481ea807300e40758074862f02fc059863c862b034c4724311802200243df43078eea0fcc1e783d307a21d2a179c6c3016e1ef20ffc2a700ad04062f180d903ae07b206cc5e3136e01d205cc1d303d9015e02b82f301aa07fc14f81b106961eb405483f90e0e10cc02783e90e4221b41c383770ea20fcc18386af020218942c580d9038e11dc4e780b3017214ca06cc04f086607cc0f785e3132202fc06c41018a8e0402183c19b0176044a179c057046f)) (q (ReplayFast.packedGroup 6 0xdc26a44cf806e133a112c0370449160e01b873a882b00dc20a457b806e1a1a21dc0370875107601b841c8adf00dc32244ff806e17d20efc03703bd13ee01b85e289e300dc2ec447b806e170a1b9c03706e50ea601b83a8880300dc40a43ab806e0eaa1d1c03707450f6e01b85b887b300dc2d743bf806e165a19dc03706750e9601b847a86ff00dc1ed42b3806e0f6211bc037077d088601b837e80eb00dc03a421d853a1bea10cc0370ee504a615086a4813b1d14195809d043a1bec2a0871702520cac27e821903fa00dc150835f119e1a9210ec745065602740a4c29d0e2d04ce397874505d20bb427e409d8e8a052410e83ad013a04ca10ec2ed05d213fc1d2809d080219ea04ec2b3013a259c41e409d813a20f20a4c745029221fc2b78211043a1e9c11b844709e1087601b87450cee15bc10c884710fe05242a982210df608743af8939129a13ec1d2813484431d1411082a50d4915be33b8149080325944fc4221806e10040a4867712ca08f4110421d85ce00e40948295029220f44b287d7043a230a08bc2cf022d006638180190d5d05862488161095514de1f6897a8a330bf41b445178a220ccc2bd43c588ba02b417183c504f6175c2ea85ab0c8e22842ad43c58a6e14ec44e4003878a000a28ac6430005144e40780028a1f264c00144d989b2000a286c86f000514264f880028a0f1c3400144e59122000a26bc8f50005135644b800289a7247c00144d18f96000a21fc43f0005133e4718002894b236c001448b8ff6000a22dc84d000511063928002882b1054001443b8cbe000a20ec65100050f5e451800287ab1d3400143bb931a000a1c6c98900050e2e4be8002870f1d6c00141df83be000a1c2c5cf00050d7643c800286b7144c001435191aa000a184c51500050bde488800285bb1f5400142d7904e000a0ecc1d900050b56267800283ab075400141dd83ba000a158c38700050abe28780028523142400141db83b6000a140c4d5000509a6269800284bf135c00140a989a2000a051c50d000500ee3d7800280730b9c400403780720a1c3d6803b006e07c413286848073277c333400d854e00f2001c2b104be000c3cc80390e8602a42c782690146069c00686f90d020a7438a80970ce20a043b9835501c224ec22d428186ce16e4024811101320a4442880ce84bf14fc054c7a10146000c3cc80390e861644054826910d60fbc13282ae8153000c3cc82810f0e117c3d0800d0df209a405480390e86000c3cc80a3034e164413283670d02110419788fb0b72129412f42b180061e6401c87430146069c00686f9053a1c541348681021a044c06e8049008a188c2dc888285030a043d142af80061e6405180390e86069c00686f90d020d9c2dc80a8850300342a286f884d3000c3cc82dd0145097e0d285f2846f0cc42c14221919e19f210fc4551041000e00187a083c30664027842b022506be1b4836304be0dfa083c363020e0da20b5c37f1011041e134837e81ff0c0c4bf4003801a1be400180a9853a1c52001c00301471a8c00682a50df1000e01c874304ca129c00686810006028c18683310b720cb419787a50eba01243b489fb11a6087c27c8291015204441b4842b0b1a187a051c7690d0200e43a18265001a013c0f988350b9a233c1af80a9043e028a054c2210046072a051c681119e1a2403a862301c2009c085400380721d0c13286810146173441a81f1015216e4148834f0006263a054c0390e86099405185cd03e60664006868106520bfc40180030046038403a821f0b29028e0278768807325dc006c0390e86003411b40438a9e1f8a01cc7a101521e6405186a300720b9c39682fd0f460be436d82fb0582003438a868101fe1e943b48591034e10cc2838043093e0f6c1b3833308f615cc434821f077624f408940ff8632153441286410c9e09942b5850513021da2054c03905fa1e8c17d86bf01461a8c17c86db05ce1cb4160800d0e2a154432586210c82193c2f084590a9a09bc3bb87550d0219fc05487a50632146442d88cd046615ac0fd848b0926093c31784ad030a1692054c26505ae161c2d8887b06ce01d40c0890110ad010e2c884c107de11ec4a383668073003438a82a100861a0435180a901fe00e43d08369119e090c46483d481ff069c01c83688153010c1ad835d001a1a8c3b4804f109e0782021c0430d46028e00682a10e29010e2a187870086060400682750d0206640d388cf0d7e1e64129845701521b6c07f81b90ea213ac172855d0c8e192c0a6862106ee12b43d0876907ba028c027879108560e7a07fc285017e02cc08388190c4502a60d1819903860d3405f810710220e343fc40a384ae0d842c384ab091a1e92021c35f007309943d0400d801a010c39682e7064a00e443f80a303a60a5c3eb80dd05ee230a051c00d008627e439640438086269204bc36906c60cbc3b940918c0a03fa021c00d00861e843b48265131627ec0f981d703a6011c34486228087010c323864b0c421814320864f0a9a003434081bf038e188c3d0876904ca0244351809700721e44006894f0f4a028c186891b0ad61e642828980814700344a787a500721e441af836705f6164435f87c50f31025e340800d01221a8c45a80390f22003434086450d7e1d2c3f3409181ba02cc0278807119e042a021c54d0086) (q (ReplayFast.packedGroup 6 0xace1bb8571040e0acc1be89b3084e106c29883af08661a6c15385b8875f15c42ca82070ee20f441e7839d05621dd41f985390c1a183c301865507fa07dc22587810972130c24b83d909a60eba20dc2070ee216543bf80a309c2106a213c571040e1dc42ca877f0a521344148841b8f020ebc2a38307092a0ac4213841a856715c410387710b2a1dfc1e083c30a5214cc05182af0f02151c1838761084e0aca1c0c571040e1dc42ca877f07a20f4c3b0877b0a1e00ac1c089cf0772134429987810a8e15a432b8621060e074c158842703d20102159c4c3056612e2287c761040e1dc42ca877f0a1e0fa40e9861b0c16193c2fc81f7056214543c0450f8ae2081c3b8859507a2178c2f7860f0caa07dc3c082f703c6143a2f1c761056210fc34d82a105ba1c2a1cac2b1084e0e522b8c5710bc61dea2b8c7610b2a1dfc103877103a6186c305864f0bf207dc3c085e50e720a9c14f869b0e16221c072842b0ae117962ca82070ee21dfc0e9861b0c9e07dc3c085870ef5178e10387710a0e135c3c081ff0e71081e2a1820683cf14c40f382808bbf028c45e83ae8b73099439c45b18562260a2d7c4bd011612e22ccc1c7017e0a122cbc3e90a6516562a08207840e1bba193c1d5064d164e03a837f055e14c22c8c433034e130a2c5c54d0f9d08ce2a7823282cf153c0b3458980ae1efa2a5c06b0a9516160b888b8883f10ac20f45178b0e145a2b7c06d0b2d129e2538592886b129c21a4437894e10da0d5c4a7035506b625381ac88ff129c23f447d894e11f2260c4a70b31128e25384a28903129c24040858982021225dc4bb010912fe25f8084897b12f404244b989720212261c4c3010906960d28084835306a4042418f831e02120c9c193010906560ca8084892b1254042446388c60212230c461010912de25b808488bf117c04241a7834e0212214c4290109109e2138084886710cc04244b5896a0212258c4b101090fbe1f7808487d70fac04243e987d20212257c4af0109127624e8084893f127c04244998932021224bc4970109126e24d808487cb0f94042446b88d60212239c473010911c623880848a0f1614042446f88de02120cdc19b0109067e0cf808489af164404244b389660212217c42f010911b62368084890b162c042442d8b1202120d0c1a1010910762168084879b0a4443843af8026004400483ae86df0bb42c680fe864f0ac412f4207854a0a74151869b0e161ce40efc5070849074e22a836e831b0994464415b85d2081a0a1c2e9035e06342b7847b064e0d82044c5870285021604481df0d42021415282a70dee1d040e1825903d902160ef86a1010a0a9415082a70dee1c4c3a081d302b5077e04286bd0112041437b85df090902160ef83cd010a10720efc3cd03be1072212c5b9007510761e680890e260a743de86f704b2070c4dc8766879b1a841e682a10e250f36350813b01120a9415386f70e82070c17c834d000e0f3400d863f013212921e6c0890d420a9437b82a7103e1d02107c07f041d08de12c82f906c1056e04483cd069905460ad823702ad022604486a102a20a9c3a0415182a21c4c3cd85af0dee12942ea81db05ba262c1c480e90f150a662c3841c82a3022415086a0819706fc0ea898a800f001c00782850a86032a044c089053205421d9c26f07650a663b3879b009e161c13281f109ae07641d285b100e905462ef87bc828705441b081a3074904e6173859481ff09942ca40898b5e1bdc36c80ff0aa602241a585e30d7a215417d82cd01761e2c2a1829905a21cac09381430272055a14cc5af0dee02242f186bd01760a640f08766853303fc3cf85af0dee177c04485e30d7a02ec17d86d9104a191c320860b059a06fc1a588550ece0a64027844b12f210922f1c6d901fe0b942d786f70f3e150c3c2845d104a1904323860b053303fc36c85af0dee13ac2a1878501121e6c3b3826506a2013c0f9858f03721e2c141814d0fca044c085837700ea10ac069853711ce1e3a042c0890b5e1bdc0ed8299052a0efc06e878b0109177e2d786f70e42038406e879b0ece1e2c08045af853a1c4c2d785df03be0222212c855084a042a0efc1df0ecd177e2d7829d0e26177c07085d90f36136626c84d5009e0e222efc29d094a1c4a2ecc0e5094917560ed88d307b613922e4c5c900e9170e051857685d71174175874a8323170c0c8837e883f0ac420f4423814615d216bc42305ad03fe3ce80ff0bc9173e00583488b030a442734419883204421a1c58d04ca13b4001408d8b02023207fc0ff05461d02046c0a30aee15d4295808d02fe0cec11c83bf068503fe15280fe81db03b4267c17b02de0d9221dc221057103fe267879d0d421e6c13280ff053a10ec38945cd804e200a2e1c4f106c20cb42c7443b88761d9a2dcc4e500920f6a2d7c2a50d41133e151874109ba1e721aec1db03dd077e0ef804b099d07760ee890506b9168617188ba840f06bc2ca819108f506de10381b6877b003c100814b077913f610884fc8267150c37d409d844201d4037835e812f1cbc099809c806f00dc04b41af806e06ba164c0370591041e01b810682d700dc0b54597806e1d720c5c03703150c6e01b831a88a300dc2284595806e16822a5c0370a9513e601b84f881b300dc06c4101806e0402283c0370a0d163e01b88ce89ab) (ReplayFast.packedGroup 6 0x129a060c541012a0c4c18c82a1053a0304372407b80f612aa060c68f03921b9a04ac29d01820a7c15080950d1e034437e86e7021e153c37281c986de1bea087c29d0182025437483f3091a21044e286530cae18042fb885d12620a2c1b685b70bda043c2268453098a0e5a068c3f3091a151c4668455138a195c300861b0bee1bb41fe84a91262013c48340c1818203442a385410ed90346060809507e6123442089c50ca6195c30085f710ba0a2c2db810f0a820342087c3f31015034622a876c818302541f9829f0a82030406887468183150404a83f30542030435380d18a8e11544e286010c820ff426485548183150404a8567009e0304068860f0caa080a068c48d0ace217449880d30706097c1ea81d903aa163c08580b3017e0eaa060c04f012a12341328351031a26e42c781cd0506042c069885d01a21f4c1474095853e0a8424685670182150c3f785410d3a001c39e8547119a129c329826506a21eec2c787630b6a26e436a8283113e1f6416884eb05ca1c9c2aa86b908960252060c2a1053a0a7c14386f30d1e1b9c37686fb01820d4405a858f02f10306205804f0862043c060863503aa063437d4179809e10c4089407b80f612a208ac4d7034e0d9a01bc4dd022a00da03fc26500fe135c1b0407f89ae01fa040c2a10d1626e435b407d810201f41cc412d887604b403a40d781ae1aa41538178835f0c9427241798e921ea43b785d501ae1aa4150871a82ab135c4ae40d78ede013c2a1878d01ae181432381af086610ac3d4814f032216d438d86e1053e1d242a080cb0b1e1eac30a810b09d601e434b81550d8901e622b807882870fa41cf40d78ede06bc3b7842b086605e41bb804f09921ea42da814f03221c6c06b86c50176062c0858697028605560c585410176150c17d88a904ca055c0aa835f0c0e0f240bd85cf08f9035e2da86e10a861e34215879707e610cc0278457121202842a087ab05ca157414f86410e92182c132858f1372035c08587e501a601d420883830a6d05e63b785430f1a06bc0bc8756835f013c3d48191035e075430a8991022615bc03a41af8f52013c0f781f10c0e13ec0598990832307644184179886610ac22a888d0f2d053e0ed89e709a9052e0ed838c82870a7c3a440d78c0e26e43b7409585e2235a01ec007134100ce0cf80748043125c21140078f12001c01e873c800f001c36a87890fde050c34e855304ca109409c870f0e4e00843c680a301120e1402c850111da0d6c2698309074a0d5c14c8049082a10641c440218a9a0b4413784eb063220942c586410bb61784327823303a20aac02185c502ce07ec28284930a6218a42e085d1006626f404a80d7091a00820a1c2a1026b1c3c2ea8762807b0a9c14f869d007a1c3c3c680e591be129407284d8825709943ff411b85a21eda08ac30700b901be1b0836300de0862057c33909c9026e19a83a5043206a41b4407f87b606a401b405d86c20d8c0ca8218800f1e24003802d8386076c4ab402187d21d8a003c70f053e1cf417c800709d2070c11b825900fe0da2003c789005a017400380210f1101fe116822900fe020a010c26105f2070c1a6822d12ba008403f814f00c5017e02f870e810705c4041405d800e1e243b1825d1125001e3f7878900ba1c3c003878d03ee00b639e82a70d3a16d43b14007805a026c09d80af04ba070c17c819109e208dc00383db065a083a04dc6b9013602be006873c81370c14164405d80ba1e3412e812a80bb052c02e82a10d3a00f439e81a712b90176016872700ba1ae4082805f85421a7202ec31904de154c09d82d30aa212042c58641022a193c08d402d805a1cf40ad869d005a1cf402e82a10e1d017619282ef035e0d842c2847a805b017c016857906560ce4057402d805a026c02e89e1015d026e39e805f801a1e32016c7ef005a08da01cc195035201d2016c02d00721e340bf847b061a121c1778547035e017c0a1818113861ae2016c179088e00b417782b4805b21f404d802d026901762b981c305de0ae422382b7040a196c0bc81fd00ea01744a18227026a18c4016884b03920f04495422785de0ae404d828483930bbc0168949078e18c40e4822c84130a7c387416b85da0aec23f820902d505761f4839c82a30fbc297414b89ee13bc32d412b853e0a8414e873d0d3a1bcc17c8088810708fc03a406189f614c202fc2e9035e0d840d48220805b052c17a884b02560544030863103920cdc02f812502ba0f4c1168227078607f4016808300e90f4e1ec89450b05057617a865b0cba24841ec822682a3052c0ab815d024e248a095c12b02a10f4626b81a9032a164a1e7c5f10c590eee235845f0ea5074e28280a8822f074c08b43af83a6166a018c1d300610c8e0e983228313074c0c4439783a617aa1c5c1d30b4901a60e980688703074c2d1402f83a600ba1bec3e509850c1e0d483da8323064427842f787d60e5a159c2a10e0509e634682a70d9908ee0ca8074840f15ec1ed88b283ef0be411d41d38ef61d840fb8571040e1dc42ca877f07a20f4c1f183e903a6186c305864f0bf2278c1dd85df0f0107de10387710b2a1dfc13c876105661e042a381f7060e195c1ca862103a50ace2b882f7071613ea13cc38106ee0acc2ca877f040e1dc422a81d30c3a180c4748403058209e405082850ddd))))) (q (q (q (ReplayFast.packedGroup 6 0xd6e11b870281e31a5c078806b08750c3e18788428677044404c8112866f069c0aac15500490cbe00386f2865b117c3754325871617fa02ec42d00b90c86192805b8d4a016c34a809b8baa1a6202ec09b00b903ae0758694800b0014352420787d20f42002c1cf0d5203ac34a8265090a15043478919000a0d9c1028698800b073c35480eb0d2a0c84242832d0a821b4c13281a906ae00e40eb820700090c860e786a901d61a542a083210d1d0cb643381cf0d5203ac34a8561064301fc48c41cf890a0cb419081cf095e23b2196c485065a13cc276802111590cb611f83e90d3108fe242853309f6127c2bc83d9097d0546276850b09ce23b42bb823f093e01d427d8150864b150448c868e86431184190405b8a82016a190c471115903ae1a5883301d61a3a0dbc2a30df504c609881b700e90c7e07086e685d30fa417440e1854e1a3c14f80e10dc50b2616486e286370fa421983d106020c4e221808486030fa42c842f7898e053217ac013001200441ba40f985ca03e2174c19301090b2614f86e6857709bc18c885a856f11542aa426184c2009214cc4ed12e508e611c857684f30fa41ca426391b2082c11e8268843f0c0401241f7854a0a7434581df0d5d00ce0c7803283c30a7434c81df0e11054e48c89f50d1d043e08786e2804b09e4364829d004902761318220811f0764464407d818605e2012c6c70a861b5401285410dbd009613c86c9043e0d2c13c86c90dba1fdc01286ab10c201f44bf82b681130fec3e4407d8d5601f405082790d92135c2c386e1012a1b5c36881e1056d00961a587f70dba01f405082790d92029c34680890dc200941738139050a135c30980950dae037c1a783510139009603e80a70d1a0d2c365802511ed022603e80a70d1a11741a587f70dba161c044813905821de4012c6410c16009203ec2790d92054c047845508f21834150829d053e1a3436380258d9a0fe436e87f70da2013c4dc81910c26163c05987e5021601d406980df07da152c36b802511ce01f2047c08f0db907a610c81e90fc9023e04786e103ee07fc36641f7811e1b8413c86c904ca135c14c829d06d21b1c16082e7122607dc36586530b8a141429883e90da10a6613c82bb0d91023e13c86c90532023c15dc1a7056f0a84346408f8532099404786d707e6141c0a982790d920a741b3836906560b0448989b50d950a6613c821f0d91023e13c86c9011e087e14f86cc811f141c24d82790d92099428b803905420d9c34683a508520fbc04741538dba13a413c86c9053e1b343fb815305261b420a9c21f02a61a3415b82790d92025436b85470c02193c368842b0881087e36e81530d1a09e436486e105320aec3028647053a0a7c36386cd0fee161c04481390582087c36542bb85320ade264806485331b8436e850702a61a3427482790d920a7c36687f7034e0d9c1d2819587de14ca0a9c27905421b22036c4d706c606541b0404b87e610cc036804b02a61f04089427984f20a6427242ab93aa0a120cac19506fd0a66368820583b60812149c4d70b2d0a3e2c38517007212fa13cc6cd054609e2146c487091a11b420e848507d212e213cc6c70da209e4146861301bb0374252428d84f21b3415380eb0dc2237c08086dc822f0fcc246838680ab0154029826f022d0a2626e85188477135c01c836683d70fb42a540ef89ba03bc11d836681df06a426e8366800b0a4c1b380ef035205bc002800f039607ac0808050850f060c2e388ba840b0cbc1ed821911a1069624b8461097d054e03a8869034a0bdc08883830629023e0d28049011e044c102815309850576027843302b9038625280e1050e01d402484d50df50a1e25280e1050e013c376428783ae07c427d86fa850714dc01580d8846f176411b838905b908de3c9823703b60c6a11bc1df0e7e1e5c079823701d61bd211bc1df05461cfa116c04900e9089e02289d6844b008c339420f8a8e26c2102c93f0985080e0d3842f0225045e0e8811683fb013c219811083ef11743fa4193834a064c03a41c98aea15e41df833b048e1ad20cbc4bf097a0fa421c418987de08820a0c3e90985020604082a10d15020614e86ad012a0a7c3598141017e02cc30b81bf0102099436041418d66069c35b80d1886623f2060c25703b207b204ac29d00d3043c060809506320c4c186848d0ace01a407d814107e60a84144828d10ba18340c480d10d4d0626301854708aa202c2db40d18e8e1cc406886c2828301a408780c1012a0c64189830d0ace05041508196828303ec09f89850a861cf40038329094e0ae4092837e80d3043c060809506320c4c186848d0ace0a34034845710ba050430587470e62186c173806f0956129c0c0840c80d3025414680c1063e0c843f6848d0a8e1164034861b0c3a182c32787bb0826278c2aa84db06da0f3c249406988b2123403d84a900d2182c01a841280d3151c320855507620f842fd80690a8619d20a0c4590a8e12341f98169138a180430d8140827f150c35c40fb827e0b9c07d413f8d621c72087c10f0dd903460cc80d0821f030437e809506261b9c18c86e50cc20c3408786f305421a3c02786fb04ca26e409f835f02f20ba42e6413f8322163a087c547012a0c7c1908313091a0fcc07a8169138a1154300861b114a01ec255813f03110346112835f04ca) (ReplayFast.packedGroup 6 0x4c004801106ea184416e815d1232014431a41518686099424281510a660f9418841a5834e0da20a8c2650b2d01461328289040e00e40d480510321023604681510a820a1c24f849706fe0a641528005034e253c14e844e82a309cc04681c9034e054424281a5047e11c42a086f103be0a743a941c9811a14fc2428273039200e40e7828f0472127c1bf8292839f073c1398485011a072401c81a50a82054423882a50de109ce04683ef074a12142bc849f0b9108e614784c3093610e20e4c25712690236242808d039209cc23883e506fa08e42a08193065109ce13981c9011a054424286eb00260024008822706e60dd4143849f06220fa41ef82398a2208e42974273811a121419541c9811a054424284f3068e09cc375849703910d1e151854101c10cae24b8461039312f42d781c8811b05441438497011a13cc3be822708660c42194c1cf054e0c6e41986e6850f1214211427388c211c43754151890a054201ec03d0e7909c614e863882b31b9c0ac874681930324040402f805e0a1a055c6290c5a167c2fe80ab12120fc2000c27304e20002185c6050b960ff2010c02101ad09ee16f81bb0612077c13d85d70b560c2c194830107d204ae18d812a86530ed43f98377053a10fc388430b886610ac1da88448613077c14e8708860b035c1fc800d0e6e0a741fc800d0e061d1417fc04f029d0be627581bb07890b4e0cd8080859b06f410f8368817b02f4040406f80de020206bc0d70dfe0a7416641f7885607da166c0d70dfe22ac06b86ff0e36077c4cd41ff88de02020d0c41d040e0502083c1a10101039626b810700d9016602c81c081030204072413f85b623aa072c6b3130e039409f41f7809e0c9c20f840081cb020435982a70d161b040ff86c501ca0b4a040c6c104ca020436280a30b0e14c42e183a507da1ada0e3c0bf11c10206166868b05f21abc04086bb0d8209940fb86ad01961adc02789b9083e10ac0e38400859b0be4166423b8a8e1414157856b061a08ea17cc6c10baa1ada17bc489107d0bbe04b859685a70a7c35742d189ae0c02166c2a10d5d0b2e26184bf092a10e2083c2210352041a07fc2e701fd0b1611b871085870a9c34c42b580d61c7c29b8283139d0aa632c866503be19aa113c013044d098e20280290bb909760168014814b0fdc05283fe81230244484425b8e060a9c348422780220024153863a804b089c01242118422098a12cc503004909061208024805b00b4012415b82b60092128c7b50049092610887e480af084402b422b84221622114c2b50049088e10882c2843b16d4012420d8b7a0092105c34d0049002e108800a840b22fc012420189fe00920f4c6d30049072e40f8024838b084440141c384a20092033c21100cd07061088500837b096401241b7842208320d8c2110415062e1158024829308440e5413984520092099c211061504c62778024823713dc01240f189ea009206ec223004902be0e28024813b06f4012409784ba009203cc1c3004901be17f802480bb0c14012404b85f2009200ac0150d4a012c02e8745035e046a02ec015054e1a9200ac04b002a1d1402e878903fe1ea405781b080bb0524099401582921bec2a087a70096037436082e703be062c2a1878908ba005402e81a70f52151c2aa86410c9e1dac027843303fa110419d80f0802b012c0a486fb00de150400a84a680df0b9c09c809d00dd005602581490df60b9c2a187890a821e9c0c5834b0552037436080970656005401280790c8e181416283090142163c142835f03d2222200ac04b05de070c1cd82850166005410083bd03820af412d81308317012c274834b05ce13ac01287f706da0e6c0e080148097062c025829d0265012e025821d0df504a621484bc8097062c0948205009606dc05980bf111200540ea81ef0ed506de0d381b6840b0814025872f031609bc3c480dd0d82115c12487a90a821e9c2a688f70c8e0a8430286a5058a0284184876b0b1e013c089842b0f260fcc4058632858b037436087c70fe61e4c1bb843f0ed50816102872e8493062c397878901ba1b043ac868304921544203424988ae09bc320864b0bc2193c0b18621057608cc0b385c509be124c127862f095a06141c5421d853a062e38b818b0095081606e86c105960b4c334404b8e5e0374360874505460b1437d804b030e150c2a081050f121e9c26087a9054e115c2a685510fbe1a9414f864d090e1c5c2f48579061a0d1c124835280971d1415186fb0e5e012c3d481058a860032025c2a30df6037436081050f4e150c3c482a711ee1a9432086470c16181414f8717046e237c4ed88770326012c3b541058546186206ec0dd0d4a041406e86a505421c5c0c5c4e5040a1daa08dc2a10e2d0416153874481bb037405d81490df5037608280dd0e8a077c38b829d0cd1041606e874503be1c5c10e80dd0e8a077c38b81990316041417d82cd004a06e444484eb0a8607a43c4832912fe06dc2a98455094e0cac3b5872f08561534168826f02361e4c457864705ee133206ec1b105461bec1c280dd11110e1611b840b070a0a8c37d818b0a860d7421a4385833606de068876a82930a8c3a281df0291062e0c587890266062c3c4814903be150c0db87448317062c089804f0ed5062e1fc819903161d1400687a913b606c21b6c0b30699)) (q (ReplayFast.packedGroup 6 0x14422f814b044e1baa028c3c7007a00440098078808301040ef83c708be150c070814b0dd501060ef83c7007a0044016801382960702008c0e102b100262c6800301460ccc192837f062201d42b6833500120c041c480a88013163400180a306660c941bf831100ea00241a1800e801313cc1f3852e8007163400180090abe1fc2007c2f5015100260f080af0a4200241c78050801301042c680af055e07841f680750a420f8c148800f00121cd4008817306cd004602082af03c202bc1f6807507c60a4400780090b1a1cd4290844902da0d9a007c041015e0abc0f083ed00ea14841f1829100060bf4181821f0a7e003c0098011025e11240be809e8027078400182fd052202bc1f180cd0de2004c2ea8270819b0ea40ea825e801f0334067800f029226e2057c0af0abe000a057c58d11090106001858d0ac602bc0208884815f095c0d4404187ba00f40f0804108ca02bc23a80030896087c17680ed0362066c367880505ea153c14681d30fd103b6020846508ea0d0c009404183c2010401e800306060ac40ab842b0b1a03b4147832e81db000c181821f05da06d44cc826d01d906d60f08041007a000c18182b102ae10ac17e81b50d1d055e48188ff02ad06d600182fd03c205ae2ea89f481db163415281cf0641010600182fd03c201042ea80ec808300f400182fd03c20c0c10f82ed012a17542c6870f0e021b8c13681cf1231000e0f080030b1a010411c8565088a10ec132852b06d20d84157817107b60cf2020c04103c21634132836906c205c40d98531071e06440b541b3855e0b54469807482d70fb4293881d00e903b6388829d0de9010605482af0082163c0d9404183c202a4157825f0b1a099402081e5103a0362020c53f03c202a4020851d04ca0e644e7802b03e501060f0825f0a7e000c2a080a903aa0994157858d007a07c42b280cd088a110c076809f08420ea421b8047008207ca076c26504ce133c03a400383c216340da80ed0006143411e4003836a14fc0f0858d05ae0b543dc82f509da066c11c800302d6084413042d7836a03b40f0858d071a08f61b28010836b07842c682d7036a0e3411e41b5836a0b540cd87b900250b5e05481e10b1a0a4411ec365002503b629f81e10b1a03b411e838d06e508f62c682d707da0f8c004829109da066c0b5852b047a06c413042d78b1a0f3416b800886e700241b2c3e305af13cc44240ed83c216341d5837506e60e8c16b83d7055e0b7429b826503ee01d4076842102fe05cc1b242d7870a00f2057c2d7015e16c21c2c805012a0b743a9436d863217843278233057607442e281fb0b3a25420f8c30303e215920f0c1e10cc50d6e152869886b306641b441e1854a0782140c0a305010d561658332867302f40ff8408815f05f419c409d813a02bc31b4353808e18da1a6c3f3006a10421a4c0c5016e18da01fc2e5007d08a605d805d0451086e2a186e6833f067c25f83450dd5067e0cf8341097d06ae469821a827704ec0d541ad827606b20abc13b08fd04ce09d8132819f04ec06740678276019a031c13b00c504de09d8136819b04ec066408182ae020202ec05d0101063e0c78080833f067c040434588e602021a0c4630101031606280808333066404043038606020217dc2fb010102c60588080816f02dc04040bb81760202092c1250101048e0918080824f049c040433f8ace0d1219ec56706910ce62b384a281af15f406b43358aea035a199c57701ad0cc624f80d6865710b406b4329867a035a192c33501ad0c4619980d6861f0cfc06b43058682035a180c4a101ad0bc619880d685d3144406b42cf8a16035a051c0a301ad0b2e19c80d6856b161c06b42838afe035a0b5c16b0079099e13382b480ab0b3c02a4241874e09020cac359032901ae0358282807f0a9c01f42b383be1f320a3c457028d0a4e21982e88413038416541ef84ca0a4a0cdc4ed0b01047e15382b280d3082439e40438e061cf4160804300d20a8434a404381020174021873680d309d422e8737009e01a439f842b0e8a0644193841f12c2040c4c880d880d3013c03483f30866205c1bb81430e89010e16082a10d2a09d404080fb0176010c034819b01a1010e41286410c9e010c2f08567061e151c13782ad087a121c0b382a10d2a176c39f811f0856242c4de8103039a07ba151c2a30e8d0b2e373829d06b50a8e01e8014806700cc0404299892e035a0a3c0a70306051a070c2a301c10a3e152869c85130bc404042098412005400682878a26035a13dc50701ad069629e855681ef126c06b403184ca135c0d2402f816622c200bc54708aa156432586210c82193c0b0864d0b5a17842d480f7014e060c29d8145028e08cc0188017005d09ce1f6852c84870abc1218280847f0c941f0419587b60d540ca423987da23ca0d0c4d7034107c6234808081cb0b9c07241c985220942094c495025106a6157852a81df0764140403d807a11840d481c907de09941a8807503e203ba0e4c1a9090a08e401e84610a7e07241e882ca84730724002854113ea17540d441f189321f420e7c0ad04f50726242803d08c206a42a0830106121bb20d4c5410a7e06a20a8c3e90a6102360ed87e080a30b540f8403d8a7e02340288485007a15040a841a9811a121401e815181ae00343738305106501461a1815109e6) (q (ReplayFast.packedGroup 6 0x2a600a80d5053e02a206ac041010a00040708541002a013c2a1806901f613ac0a780d481f7013c0798541002a0b640c3845701460f5c0a7829f01aa199438282c50282169c1f986410c9a191c32583dd02360c2c30585d30c0a18841bc837b07061f1c17b80e711ca03ec0528093099616fc109859d03f20e5a07dc24b049a08fa02bc17b02e2042a000c00100ae19b407d8057118903ee000854100ae1d1402b86e7053a1c0c39b80010506013c0aa830509a9015e1a38001802a015c000829f01520b0a026c04d002102a612d804d8272053c272804d037d0006000801500ae0a7c38c82ff0ed900060208085002a015c070810905b613ac22a813f0c82191c305829f01f6181422a80a300020f5c16284cb11190006051860506d602ec13a80f3029a0dec26380fb009e0f5c0a782c50cf20fcc48480a90e0225a400081a481530a2414280a908ed03ee38487b11102056202bc01500ae1a54150816c80af010400a808502de042405d874709d611540518737009e0f5c0a7873f0e060fcc02b855d0c82191c3058605111a131c1d9871d01f60a1408180a98152049c1c18315013d015e02781910146142405d82c100ae0a14081812704d20ae415e81e3065206dc03a84e304e505be00a86e7053a05b6143870282bf1b9c0588737009e13540ed8305053502160428347010a005407883f50381039e0af848f10b902760ed89a3013a0d72042c085054e039c04241578a8603820a0c4590ff9039e00a80e100f2025c0a080110d32040418280b903e60a5c02380e68283087401687068213150c0344085810a0a94373825d023d021634a808500d2150c3fb86e70d2a02c44a5803a81ef20d42284085802a021405ec21d0e6d02160e187468083010400a826502d9019e10c88ef05660f2c033406188d60df200fc1ff020e10bc05e83390986080c1dc8393003d010604280410586004400a827b07d2076c05189e700c10106020840b046e10a407b8085002a09ec383810904aa0a4a020c08502ae04e40c9801504f60564020814082b30e240e94157802a09ec0b7870682a3254c2ad411b92a604fa084c3e90352165a042c1b3032e046c0cd81e1010a01a408481570e8d04263a28109031e13ec0a841098d2a1cfc4e3854d0e3a04243eb8158810b02140cbc19b0d2a0a9410d4085833602140abc541063502160d981e10e8a055c07b8085027200cc0c7807507de067a0c7c3051271055e0cd87450e6e0fa40ab818f014601820c7c18f0662065a0f0c19b0021075e2a0874682af046c1a0834502ae1bac167852883ab02f40bc419b833606ce13d801483371cdc3a2816f87d205740cd81b300c1054613d80a302a21cda09cc1d70271046e08d80790e8a09ec0ea80110e6e0fa41778101001e0cc4182829702de12fa0eac7f7023601e44dc873682371b9c3a287f702361cda0e9c1db0501046e13d83e905de14c4098811b05d21bac14c82a505261a520e1c5450dcd0706051825081a30b4c05d80d0837f0c1403a410986aa0b2c08482be810b0b3c042419b80e2066a0a0c4330281001600286a6836b0ad42b680cc8363010416841a9801e12e20cdc331052505b6195816c8073080418380388317099406d417d85e21392092c43b024a01d20b6c0a30a620fbc066403986c20d8c0e1803882b30b2c14b4139861e0a52084c2230529018e10488328047062c09c802300c50336066810882af003c27e415581460cca084c0a3056a0cca082c2a50d4d03be15286fc811f023c2c740dd820a038205cc1bf017102be01e800f03de1db203ec04f00fa06440c9408581ee0cd202ec543065d0086025807e802703bc0f6400f878e00f4009800f0a36138428f851d004203bc0f681f3048a07040978011015e064c02e80bb02120c4c241405d801e147c01e83c709c2008407781ed048a004c28d851d038204bc0088193015e0a1402e84830886021406e80a2825f00e40aa4021801e147c270850500260f1c225803d02a60084018811505820c3405180ed0f8627ba086c12f0ea503be0e0807881b7041c17d836881ab18943a340cd864a0c4403a40c1859202c607088c680930fa426b87ea808310cc0604011823e035434a400f802600f4007804109ae148c292827b096612dc08f80eb018200440588049044a07ca060c04f01a2098c0a140b1823e03ac28480110756012419d4041801e04c41d68013078e00f406681570a4e12d41f784b107d21424008836906ce088406d83ab0082054c0a48133018202c4486807481b700740ec807502f625040a9804180820bea008c509023e03ac00883ab008a044c01381f28023004408680db01be01d41c480ee802302cc05a801082af14c4132825509f6047c075819301ba02140be849d03fa04441c481e681bb047c075842f0866033e0068736819b0cd419984af02fe0182007c3c7001e00f41e381c1012e004c06681ed03b2075406784d7007214c40aa83e9078e03b406e845f077604be14e86f081db1c6414e86fc81bb1bb414e85ba819f047c01080af001a1a543a3804312c20a12057c45f015e0eea066c013078e00f406e807902a600c4010c01101c20cb2007c27b0042003a057c29f0dd5004e1e3803d0026052c02881c1012d01460ed81ec8083150c2414013808201fc06e83c7007a004a020c041078e) (ReplayFast.packedGroup 6 0x1f7c4ee82a10c9a0de424885ad028e0514029801707c20b1c090401f800200bc00f82a100061db42ea8718805f007c00584570002007401784eb0a8e0b9445d81690c82191c325864f0c0a18840b080a506d600d432c86990d3e122c1588691007e1a4c173804d033a2304021840f06a20ddc29b812c809b0ac424580a100ca0ddc29b8221081a04ec07e817308b500fe32785e108ae00040b1831905761714137805503ea137c1b6824f07420dec2d94035801600bc17280011176190432785db02d2115c00f801d009a00042a384eb0b32032c01a82850372103c1bb805b03ee00fc162405b819600d42cc87650c22037c1a8834f013e163c2338074807f0a14065859904ca0004027808f007e07dc031840d04920c34110856b07da1414033852c809b000400582e502d2007c00e81df019600d4026871101461c22026c01d0016115c00082e50a8e05a400f80cb006a0b9c45d86470c0a0dac32586210c82193c0b085e10bb61924275803f0e46058c18c82bb0b8a07d426f83a10cde01541278379076d00fe132818d009e023c03b81cd021610ac06989bd0e5100d605f80b30c2207dc315402f803a20dc00f801d000209940ef80350b32150438c80950eda1e54027842b106a00bc200403583be099400082fd0e3202543b68795009e26e4215827d0a69007e00083f9001a002c00e8737006a1d1c172803f02d203ac39f843f003e00a40fb402784860cfa00fc04f03ee10ac07182b10322264403581ac8017009c00e801f001601342a182fb050a0d2c44f82a1003212942ea805a809b007400f800b019202dc06280cb0c61009e00e801f0016150c17d8027050a000434e889f0332077c042840d012a1e0c06f834f013e0884091802b86a20cf2013c0bb01921a7200fc00b00d2150c00e400b8002007c2a384eb003a0fe415b800d0c82193c01582fb009a002c15080f5003207740ce85d5094a1d9407486108017000400f84eb0a8e115400e82b70c8200ac17d83f9001a193c02682850372103c1bb864b0c42154c132822f004e17540058018804f0bec0ce80cb0d321d94308819901be009c206400b85f6067406582850002018c1a8800b0d3e0ac41eb85370a0a04942e28692801700040cc804f083e1034124810b00ea0cf434b81eb001602041e4847c80c7219421f862a809b0bec05d80b7018a010c150801903ba17543084043819618ea015c64f00020fe400685470e6e00ac02182850206045c39f848b083e0042021c00107f200342a382c1008605a4252814f0e7e0774074835280570d2405d80b7064e0234008401f809a000400f8003003a0bec01580dd054202a414285d502ca129402dc2dd01d20e22026c001003e000c00e80cb05e500d62a0801c8057007441b801d003e000417d80bb033209d40ef80c7012a0a140018795081a059406f8027813e0d3c1a8817700e9007e00080dd03ae0076013801d01821bea00ec027003a00ac00f8553002a20cc0a9807f035e04ca015c01d05be009c000802b0aa6209432080150c9e044426b803104ca04cc11d8115031214c2015c027000203741518015007a0352013c0270df60c7c376802b02d61a3a015c6ed063e00040ef8265009e1b8c4dc81c5012a00ac21f86f4804f000400e81bb05be007c27582a5002a0a7407082a905f200d403180270136054a013c063010a0c242188026806b151c2d0864b0c421164320864f02c2182c304848d046a01ec01a838106460c742e0809300e5009e1328077009e26e401381c4803f00741528015003e054c02d8104803f03340ef80cd053a03b42c6836f04d6073c026401d803a1bec00f80c181c21b9c06086ed08660fa417f82c909ae04ac168401f803a1bec18f801f01831a3c4fa80898baa1bb202cc0590a55007e00e831f0df6000413281df0dc6025437a86ed03ee26e4015843e803b000406b854705c22094320864f002a022400f883302a609940ed81dd00a200740a4401f853a030426b8545003e0212060c0e101860302044c0d7054a0a7400a81130112026c348408982260004170882503760a7432084eb03320c2404481d501090226000854708aa103c10784c704ee0222089c001054a03ac088c0e1018602c206bc0d700020374419829d015203ee08282a500b5039e15280ea81af005400080cd03be000c07640cd8002037414e870301870bfc39b40a98e320c0c00c408b80de06f41ac400180020052043c08b010e1e0c051c42b00ef013c03b81128117030c05f81f70f05021e0bc858f04a6023a000c0a900020ad405182650a620334045808706d209fc0f940a981521bec0548001014609940da86ec81530004054817d02a502a600080a9002903560ef80ec8153028c13281b5061102160ef870e80ef264410c808e809b077c29f870e800302a400087368083075c3734001802a013400a80a90e6600040428041009e035405183d701f60644284873f0e0625842a085430e8e01a427582e508b215741f986410c9a191c325860b0ba6181431080e7121222340ba8377098e132c08884ad09560bdc1ee84870732035c1c1805711ca01d41458077034a15241d741118302061409e810b042e085406982310699038e027842b022604444b080e309f1035600a815f015302a400a82c301aa03ee0a784e502720c1411640d58e0e)))) (q (q (ReplayFast.packedGroup 5 0xb438440198016098422a8001003e1754371804b041601e40e580cb003202844c580470c72060c0ec80990122008c388401f84c21a3c3488079039602e44fd8101008e01c4344863a8037006c15086988037151400a82a10002025400582610d1e1a7c025820b00f2072c00d898b0086076404c8022802f002400180150a8a005c2a281df0016000437687090096025402d401783be002c1308001043a013c3718025106a025431a841f0de900260018001002a003400480eb054a1b9c0058001001a002407582a1005a1c0a004c00b0a8a02f4373400380020034001800b0fee005400b804100121a9c3b686fd0096082c03c81cb003627ec150871901720f6c155863c802f010400b876d043a1bf200bc21f01e2007a001c29d0016000400687f7002a005c000802703be000c38c40278e6e1c0c027803a8047036445b817302fe0d7a00fc1e90b1a0dbc120808b040a0b340d18083004500761ad86ec802f03ec48c4013887e10ac0fb802900ed002e00a801309d6154c0058001002e009c26b801d00660b9443186410c9e0a8413287090476052c02c401d8002009c005801f003900ce0058027003a00be26b818a804f009c00b82a70e6d009e00e81090026000400b854709d6002c153802705d6105c39f837704f1009e000802f006613940ed814f13ce06ac1c880268067047c00b402f8016005c01a8033005d00d6153834506821bac0a5811e8067002c1a88032805f002c00985530002005c15383e90976121c08f84e503b60c340d588cd107208aa00bc00b003a005c0178001003e1a62017c0130002005c005801d09ae099406d82e5104a190432780e504ea077c08a830d13de1414024805d0002004c17288250c82193c46689ef06e2191c30285e10a8e002c22e866f0e461c240e8826f05760ab40b3823303f6046408e80ab0925005e00080eb003a005c084800107f2033a00bc01d0002004c2a384eb0016034403e843302ba013c1728069001a0ac40a1845d0e7e0ddc1f981508027005400e87ef0016007400080dd054600f426b8265002e03cc1fc801f05421c6403f84e503b6052c252805106ae06540098165001e0df40748438803f039413284d707d2081c02481ef0baa0d9c00782af097e05fc19e40178002002c06e82a3003a0014000803d09ae03fc0d38031015e09940ef82fb05a2045406580170712090c19e817b02ee0c5c02b8045013e18f200bc429025212f40e3849d0c7a04dc05988948017005400e800b0212005c15085430269005e084854300021a743b18085012a021a005c00b0002115c0178183014e024400f84eb0a8e0b9445d841701f2) (ReplayFast.packedGroup 4 0xe400bc4d7002900160028007001601bc00881530062151437d4005800e041c005806f0022005c0ef8039000a13740774017802e03b2008c0070016006411480108033001c0178014800f006400d800f000e1bcc152829d010a1a72003c019001e006c00384d70f11006600d800b0046012c01280190d32008c00d800b054200540108708804b0054036812f048e0122011c0230032006c00a8153004a0a9404440258a8a1a3a011c0190036002c00282a513ea1bf410f80368033006400d800b066e005200cc01b004600542a280190dd9008e00d800b004a002c00d81df053a008a012c1a7002e1bf2011c1a7002e1c6200fc1bd1371006e00d800f00d20004006800b002a0a8c2a380bd08ba1b9c10480ad05c624ca00dc001001e003418d800b00230974008401789ba0b32007c157002e003c2a187da802f005c217800b002a025c00d804f04b2267c07b81428037150c00780e10e6d005e00788330a860c7a007c015001e005c00cc1a70361005e26b800b066e056c21781a7012e0d9c0ef8019053a002c00b800100c20eec08684bd093200aa00cc00b066e1bb200bc1310391003e00a801703de003c0d0401786b6150c3764009802a002c0018069010a0a74379821d0ec5000e000800d0006002400b8545002a002c00d80190dda)) (q (ReplayFast.packedGroup 2 0x542ea801c801f2464001c0030022002c379825d001d004610d800f0a86022437d400f8006054c2a1805e801b027439b400980120012003c6f500261bb2001c3f900060016007800500d2002c0de8007020e01bc00b8368800b0004007800d0022001437385450002003c00682a3000b001c005806f000a) (q (ReplayFast.packedGroup 1 0x1e00281df00050016002827501620014001829d00160c24218801f00ee02d410640058436000c2a180050002043c00340038006000400780e704ea) (ReplayFast.packedGroup 0 0x603740004003800a00240014005800e000c002800b0019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292763 : (runProg 6 (evenMask 217) (s2292763,get4 s2292763 0) p2292763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h50 h52 h58 h59 h60 h64 h84 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u50 Z2649 50) 52) 60)
  have u56 := (R u60 (R u52 (R u50 Z2658 50) 52) 60)
  have u36 := (R u60 (R u52 (R u50 Z2661 50) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2292763 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1054,(R (R Z2141 u44 44) u58 58),Z3707⟩,⟨(R u71 Z364 71),(R u122 Z1333 122),Z2378,(R Z3930 u51 51)⟩,⟨Z576,Z1541,(R Z2804 u114 114),Z4034⟩,⟨Z758,(R Z1763 u114 114),Z3293,Z4130⟩⟩,⟨⟨(R u65 Z66 65),Z1119,(R (R Z2222 u105 105) u123 123),Z3762⟩,⟨Z440,(R u60 (R u28 Z1404 28) 60),Z2420,Z3953⟩,⟨(R Z625 u5 5),Z1572,Z2895,Z4052⟩,⟨Z800,(R u37 (R Z1888 u5 5) 37),Z3322,(R (R Z4158 u51 51) u56 56)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u71 Z1171 71),Z2299,Z3873⟩,⟨Z481,Z1500,Z2486,(R Z3976 u56 56)⟩,⟨Z668,Z1598,(R u122 (R u121 Z2979 121) 122),Z4072⟩,⟨Z895,(R u101 Z1936 101),Z3425,Z895⟩⟩,⟨⟨Z293,Z1223,Z2358,Z3903⟩,⟨Z525,Z1518,(R u101 Z2729 101),Z4016⟩,⟨(R u7 Z713 7),(R Z1654 u92 92),(R u122 Z3203 122),(R Z4103 u36 36)⟩,⟨Z969,(R (R Z2034 u36 36) u56 56),Z3589,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1064,(R Z2165 u105 105),Z3715⟩,⟨(R u71 Z368 71),(R u28 Z1342 28),Z2383,Z3938⟩,⟨Z587,Z1550,Z2833,(R Z4038 u36 36)⟩,⟨Z779,Z1813,Z3300,(R Z4136 u56 56)⟩⟩,⟨⟨(R u65 Z70 65),Z1124,Z2256,Z3821⟩,⟨Z455,Z1447,(R (R Z2456 u44 44) u64 64),Z3959⟩,⟨Z632,Z1582,(R Z2906 u116 116),Z4057⟩,⟨Z804,(R u101 Z1898 101),Z3333,(R Z4164 u56 56)⟩⟩,⟨⟨(R u84 Z184 84),Z1182,(R (R Z2325 u105 105) u125 125),Z3877⟩,⟨Z485,Z1505,(R u52 (R u50 Z2553 50) 52),Z4000⟩,⟨Z682,Z1605,(R u57 Z3110 57),Z4078⟩,⟨Z907,(R u101 Z1940 101),Z3443,Z907⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1228,Z2365,Z3908⟩,⟨Z535,Z1528,Z2753,Z4020⟩,⟨(R u7 Z722 7),(R Z1658 u92 92),(R (R Z3232 u59 59) u64 64),(R (R Z4109 u36 36) u51 51)⟩,⟨(R u84 Z1008 84),Z2054,Z3619,(R u84 Z1008 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1076,(R (R Z2194 u44 44) u59 59),Z3722⟩,⟨Z387,Z1384,Z2392,Z3943⟩,⟨(R Z597 u92 92),Z1557,Z2841,Z4042⟩,⟨Z790,Z1853,Z3310,(R Z4142 u51 51)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1132 7),Z2264,Z3830⟩,⟨Z467,Z1473,Z2472,Z3964⟩,⟨Z641,Z1586,(R Z2910 u116 116),Z4063⟩,⟨(R u65 Z840 65),(R u37 Z1908 37),Z3351,(R u65 Z840 65)⟩⟩,⟨⟨Z189,Z1210,Z2335,Z3881⟩,⟨Z492,Z1509,(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z4005 u36 36)⟩,⟨Z691,(R u28 Z1618 28),(R u57 Z3124 57),Z4088⟩,⟨(R u84 Z944 84),(R u37 (R u7 Z1973 7) 37),Z3501,(R u84 Z944 84)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1253 57),Z2369,(R Z3916 u36 36)⟩,⟨Z545,Z1532,Z2788,Z4024⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1678 1) 37),Z3247,Z4114⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z2059,Z3649,(R (R (R u84 Z1021 84) u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1106,Z2214,Z3757⟩,⟨(R u65 Z415 65),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2412,(R Z3948 u36 36)⟩,⟨Z605,Z1566,Z2856,Z4048⟩,⟨Z796,(R Z1867 u116 116),(R Z3316 u124 124),(R Z4148 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1163 71),(R Z2273 u124 124),Z3854⟩,⟨Z477,(R (R Z1496 u89 89) u125 125),Z2482,Z3971⟩,⟨(R Z651 u69 69),Z1592,(R u57 Z2926 57),Z4068⟩,⟨Z864,(R u101 Z1932 101),Z3386,Z864⟩⟩,⟨⟨Z284,(R u84 Z1219 84),Z2345,Z3895⟩,⟨Z519,Z1514,(R (R Z2646 u113 113) u123 123),Z4010⟩,⟨Z702,Z1636,(R (R Z3181 u58 58) u64 64),(R Z4095 u56 56)⟩,⟨(R u84 Z950 84),(R u101 (R u71 Z1999 71) 101),Z3570,(R u84 Z950 84)⟩⟩,⟨⟨(R u7 Z338 7),(R u28 Z1300 28),Z2374,Z3923⟩,⟨(R u28 Z558 28),Z1537,Z2799,(R Z4029 u51 51)⟩,⟨(R u71 Z746 71),(R u50 Z1729 50),(R (R Z3260 u123 123) u125 125),(R Z4123 u51 51)⟩,⟨Z1030,Z2117,Z3677,Z1030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1056,(R (R Z2143 u44 44) u58 58),Z3708⟩,⟨(R u71 Z365 71),(R u122 Z1334 122),Z2380,(R Z3931 u56 56)⟩,⟨Z579,Z1542,(R Z2805 u114 114),Z4035⟩,⟨Z771,Z1765,Z3294,Z4132⟩⟩,⟨⟨(R u65 Z67 65),Z1120,Z2251,Z3763⟩,⟨Z444,(R u60 (R u28 Z1407 28) 60),Z2432,(R Z3955 u51 51)⟩,⟨Z626,Z1574,Z2899,(R Z4053 u36 36)⟩,⟨Z801,(R u101 Z1890 101),Z3323,(R Z4160 u51 51)⟩⟩,⟨⟨(R u84 Z179 84),(R u71 Z1172 71),(R u101 Z2304 101),Z3874⟩,⟨Z482,Z1502,Z2487,Z3978⟩,⟨Z671,Z1600,(R u122 (R u121 Z2982 121) 122),(R Z4074 u51 51)⟩,⟨(R u84 Z901 84),(R u101 Z1937 101),Z3427,(R u84 Z901 84)⟩⟩,⟨⟨(R Z295 u69 69),(R u84 Z1225 84),Z2359,Z3904⟩,⟨Z526,Z1519,(R u101 Z2736 101),Z4017⟩,⟨(R u7 Z714 7),(R Z1655 u92 92),Z3204,(R Z4105 u36 36)⟩,⟨(R u84 Z997 84),Z2049,Z3591,(R u84 Z997 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1070 u69 69),Z2170,Z3716⟩,⟨(R u71 Z369 71),(R u28 Z1344 28),Z2385,Z3939⟩,⟨(R Z593 u92 92),Z1551,Z2834,Z4039⟩,⟨Z785,Z1814,Z3304,Z4138⟩⟩,⟨⟨(R u65 Z71 65),Z1126,Z2258,Z3823⟩,⟨Z458,Z1469,(R (R Z2458 u44 44) u64 64),Z3961⟩,⟨Z635,Z1583,(R Z2907 u116 116),Z4058⟩,⟨Z806,(R u101 Z1899 101),Z3337,Z4167⟩⟩,⟨⟨Z185,Z1184,Z2329,Z3878⟩,⟨Z488,Z1506,(R u52 (R u50 Z2557 50) 52),Z4001⟩,⟨Z683,Z1606,(R u57 Z3111 57),(R Z4080 u36 36)⟩,⟨(R Z915 u114 114),(R u101 Z1941 101),Z3446,(R Z915 u114 114)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1239 57),Z2366,Z3909⟩,⟨Z538,Z1529,(R u50 Z2771 50),Z4021⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1666 1) 37),(R (R Z3233 u59 59) u64 64),(R (R Z4110 u36 36) u56 56)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2055,Z3620,(R (R u84 Z1017 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1098,(R (R Z2195 u44 44) u59 59),Z3733⟩,⟨(R u1 Z389 1),(R (R Z1388 u89 89) u92 92),Z2404,Z3944⟩,⟨(R Z598 u92 92),Z1560,Z2843,Z4043⟩,⟨Z791,Z1857,(R Z3311 u124 124),(R Z4143 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1145 7),Z2267,Z3833⟩,⟨Z469,Z1481,Z2473,Z3965⟩,⟨Z644,Z1588,(R Z2911 u116 116),Z4065⟩,⟨(R u65 Z843 65),(R u37 Z1909 37),Z3382,(R u65 Z843 65)⟩⟩,⟨⟨Z261,(R u84 Z1213 84),Z2340,Z3882⟩,⟨Z493,Z1510,(R (R (R Z2642 u113 113) u116 116) u123 123),Z4007⟩,⟨Z696,(R Z1630 u64 64),Z3158,Z4090⟩,⟨(R u84 Z945 84),(R u37 (R u7 Z1974 7) 37),Z3534,(R u84 Z945 84)⟩⟩,⟨⟨(R u71 Z331 71),(R u57 Z1254 57),Z2370,Z3919⟩,⟨Z546,Z1533,Z2793,Z4025⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1692 65) 101),Z3257,Z4115⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R u57 Z2067 57),Z3661,(R (R (R u84 Z1022 84) u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1108,(R (R Z2217 u105 105) u123 123),Z3758⟩,⟨(R u65 Z418 65),(R (R Z1392 u92 92) u123 123),Z2414,Z3949⟩,⟨Z606,Z1568,Z2887,Z4049⟩,⟨Z797,(R Z1868 u116 116),Z3318,(R Z4149 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1165 71),(R Z2275 u124 124),Z3861⟩,⟨Z478,(R Z1497 u125 125),Z2483,Z3972⟩,⟨Z652,Z1594,(R u57 Z2928 57),Z4069⟩,⟨(R u50 Z882 50),(R u101 Z1933 101),Z3390,(R u50 Z882 50)⟩⟩,⟨⟨Z287,(R u84 Z1220 84),Z2347,Z3896⟩,⟨Z520,Z1515,(R u37 Z2703 37),(R Z4012 u51 51)⟩,⟨Z703,Z1641,(R Z3183 u58 58),(R Z4096 u56 56)⟩,⟨(R u84 Z952 84),(R u101 (R u71 Z2000 71) 101),Z3572,(R u84 Z952 84)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1313 u58 58),Z2375,Z3924⟩,⟨(R Z568 u44 44),Z1538,(R Z2800 u114 114),(R Z4030 u56 56)⟩,⟨(R u71 Z748 71),(R u50 Z1732 50),(R Z3262 u123 123),(R Z4124 u56 56)⟩,⟨Z1032,Z2126,Z3689,Z1032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1058,Z2161,Z3710⟩,⟨(R u71 Z366 71),(R (R Z1335 u89 89) u92 92),Z2381,(R Z3932 u56 56)⟩,⟨Z581,Z1543,Z2806,Z4036⟩,⟨Z773,(R (R Z1788 u36 36) u51 51),Z3298,Z4133⟩⟩,⟨⟨(R u65 Z68 65),Z1121,Z2253,Z3778⟩,⟨Z447,(R u60 (R u28 Z1410 28) 60),Z2434,(R Z3956 u56 56)⟩,⟨Z628,Z1580,Z2900,Z4055⟩,⟨Z802,(R u101 Z1891 101),Z3328,(R Z4161 u51 51)⟩⟩,⟨⟨(R u84 Z181 84),(R u71 Z1174 71),(R u101 Z2311 101),Z3875⟩,⟨Z483,Z1503,(R u57 (R u50 Z2493 50) 57),Z3979⟩,⟨Z675,Z1603,(R (R u122 (R Z2998 u114 114) 122) u124 124),(R Z4075 u56 56)⟩,⟨(R u84 Z902 84),(R u101 Z1938 101),Z3433,(R u84 Z902 84)⟩⟩,⟨⟨(R Z296 u69 69),(R u84 Z1226 84),Z2361,Z3905⟩,⟨Z529,Z1520,(R u101 Z2742 101),Z4018⟩,⟨(R u7 Z716 7),Z1656,(R Z3208 u125 125),(R Z4106 u36 36)⟩,⟨(R u84 Z999 84),Z2051,Z3610,(R u84 Z999 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1072 u69 69),(R (R Z2191 u44 44) u59 59),Z3718⟩,⟨(R u71 Z370 71),(R u28 Z1347 28),Z2388,Z3941⟩,⟨(R Z595 u92 92),Z1553,Z2837,Z4040⟩,⟨Z787,Z1817,Z3305,Z4139⟩⟩,⟨⟨Z87,Z1128,Z2260,Z3824⟩,⟨Z459,Z1470,(R (R Z2461 u44 44) u64 64),Z3962⟩,⟨Z637,Z1584,(R Z2908 u116 116),(R Z4060 u51 51)⟩,⟨Z808,(R u101 Z1901 101),Z3339,Z808⟩⟩,⟨⟨(R u84 Z186 84),Z1196,Z2330,Z3879⟩,⟨Z489,Z1507,(R (R u50 Z2566 50) u58 58),Z4002⟩,⟨Z685,(R u28 Z1607 28),(R u57 Z3112 57),Z4083⟩,⟨Z917,(R u37 (R u7 Z1962 7) 37),Z3458,Z917⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1242 57),Z2367,Z3910⟩,⟨Z540,Z1530,Z2781,(R Z4022 u36 36)⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1672 1) 37),(R (R Z3234 u59 59) u64 64),(R Z4112 u36 36)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z2056,Z3644,(R (R (R u84 Z1018 84) u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1101,Z2201,Z3755⟩,⟨(R u1 Z398 1),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2409,Z3945⟩,⟨Z599,Z1562,Z2850,(R Z4045 u51 51)⟩,⟨Z794,(R Z1865 u116 116),(R Z3312 u124 124),Z4145⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1149 7),(R Z2270 u124 124),Z3835⟩,⟨Z470,Z1487,Z2476,Z3967⟩,⟨(R Z647 u69 69),Z1589,(R u57 Z2924 57),Z4066⟩,⟨(R u65 Z849 65),(R u37 Z1913 37),Z3384,(R u65 Z849 65)⟩⟩,⟨⟨Z264,(R u84 Z1215 84),Z2341,Z3883⟩,⟨Z514,Z1512,(R (R Z2643 u113 113) u116 116),Z4008⟩,⟨Z699,Z1634,(R (R Z3179 u58 58) u64 64),(R Z4093 u51 51)⟩,⟨(R u84 Z947 84),(R u101 (R u71 Z1988 71) 101),Z3566,(R u84 Z947 84)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1288,Z2372,Z3921⟩,⟨(R u28 Z549 28),Z1534,Z2794,Z4026⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1698 65) 101),(R (R Z3258 u123 123) u125 125),Z4116⟩,⟨Z1025,(R u57 Z2070 57),Z3663,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1109,(R (R Z2219 u105 105) u123 123),Z3759⟩,⟨(R u65 Z424 65),(R u60 (R u28 Z1398 28) 60),Z2415,Z3951⟩,⟨Z609,Z1569,Z2888,Z4050⟩,⟨Z798,(R Z1869 u116 116),Z3319,Z4151⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1167 71),(R u37 Z2291 37),Z3866⟩,⟨Z479,(R (R Z1498 u89 89) u125 125),Z2484,Z3973⟩,⟨Z663,Z1595,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4070⟩,⟨(R u84 Z891 84),(R u101 Z1934 101),Z3417,(R u84 Z891 84)⟩⟩,⟨⟨Z289,(R u84 Z1221 84),Z2348,Z3898⟩,⟨Z522,Z1516,(R u37 Z2712 37),(R Z4013 u56 56)⟩,⟨Z704,Z1642,(R (R Z3184 u58 58) u64 64),Z4100⟩,⟨Z958,Z2011,Z3575,Z958⟩⟩,⟨⟨(R u71 Z361 71),Z1331,Z2376,Z3926⟩,⟨Z573,Z1539,(R Z2801 u114 114),Z4032⟩,⟨(R u71 Z749 71),(R Z1759 u114 114),(R (R Z3263 u123 123) u125 125),(R Z4125 u56 56)⟩,⟨Z1051,(R (R Z2138 u44 44) u58 58),Z3692,Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1060,(R u122 Z2162 122),Z3713⟩,⟨(R u71 Z367 71),Z1341,Z2382,Z3936⟩,⟨Z583,Z1544,(R (R Z2829 u51 51) u56 56),Z4037⟩,⟨Z774,Z1799,Z3299,(R Z4135 u51 51)⟩⟩,⟨⟨(R u65 Z69 65),Z1123,Z2254,Z3820⟩,⟨Z453,(R u60 (R u28 Z1413 28) 60),Z2435,Z3958⟩,⟨Z631,Z1581,Z2901,Z4056⟩,⟨Z803,(R u101 Z1892 101),Z3331,(R Z4163 u56 56)⟩⟩,⟨⟨(R u84 Z183 84),(R u71 Z1175 71),(R u101 Z2317 101),Z3876⟩,⟨Z484,Z1504,(R u52 (R u50 Z2544 50) 52),Z3999⟩,⟨Z678,Z1604,(R u57 Z3106 57),Z4077⟩,⟨(R u84 Z904 84),(R u101 Z1939 101),Z3437,(R u84 Z904 84)⟩⟩,⟨⟨(R Z298 u69 69),(R u84 Z1227 84),Z2362,Z3906⟩,⟨Z531,Z1527,(R (R Z2748 u113 113) u125 125),Z4019⟩,⟨(R u7 Z720 7),(R Z1657 u92 92),Z3211,(R Z4107 u36 36)⟩,⟨(R u84 Z1002 84),Z2053,Z3615,(R u84 Z1002 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1075 u69 69),(R (R Z2193 u44 44) u59 59),Z3719⟩,⟨Z386,(R Z1367 u59 59),Z2389,Z3942⟩,⟨(R Z596 u92 92),Z1554,Z2839,Z4041⟩,⟨Z788,Z1851,Z3306,Z4140⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1129,Z2262,Z3825⟩,⟨Z461,Z1471,Z2463,Z3963⟩,⟨Z638,Z1585,Z2909,(R Z4061 u56 56)⟩,⟨Z811,(R u101 (R Z1904 u69 69) 101),Z3341,Z811⟩⟩,⟨⟨(R u84 Z187 84),(R u84 Z1209 84),Z2332,Z3880⟩,⟨Z491,Z1508,Z2639,Z4004⟩,⟨Z689,(R u28 Z1612 28),(R u57 Z3118 57),Z4086⟩,⟨(R (R Z940 u20 20) u51 51),(R u37 (R u7 Z1971 7) 37),Z3469,(R (R Z940 u20 20) u51 51)⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1248 57),Z2368,(R Z3915 u36 36)⟩,⟨Z541,Z1531,Z2783,Z4023⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1677 1) 37),Z3246,(R Z4113 u36 36)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z2057,Z3645,(R (R (R u84 Z1020 84) u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1102,Z2205,Z3756⟩,⟨(R u1 Z404 1),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2411,Z3947⟩,⟨Z602,Z1563,Z2855,(R Z4046 u56 56)⟩,⟨Z795,Z1866,(R Z3315 u124 124),Z4146⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1161 71),(R Z2272 u124 124),Z3837⟩,⟨Z472,(R (R Z1495 u89 89) u125 125),Z2477,(R Z3968 u36 36)⟩,⟨(R Z649 u69 69),Z1590,(R u57 Z2925 57),(R Z4067 u36 36)⟩,⟨(R (R Z859 u89 89) u113 113),Z1931,Z3385,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z267,Z1217,Z2342,Z3885⟩,⟨Z515,Z1513,(R (R (R Z2644 u113 113) u116 116) u123 123),Z4009⟩,⟨Z701,Z1635,(R (R Z3180 u58 58) u64 64),(R Z4094 u51 51)⟩,⟨(R u84 Z948 84),(R u101 (R u71 Z1997 71) 101),Z3569,(R u84 Z948 84)⟩⟩,⟨⟨Z334,(R u28 Z1291 28),Z2373,Z3922⟩,⟨(R u28 Z552 28),Z1536,Z2795,Z4027⟩,⟨(R u71 Z745 71),Z1712,(R (R Z3259 u123 123) u125 125),(R Z4122 u51 51)⟩,⟨Z1028,(R u57 Z2074 57),Z3675,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1112,(R (R Z2220 u105 105) u123 123),Z3760⟩,⟨(R (R Z436 u89 89) u105 105),(R u60 (R u28 Z1401 28) 60),Z2418,Z3952⟩,⟨(R Z621 u5 5),Z1571,Z2889,Z4051⟩,⟨Z799,(R Z1870 u116 116),Z3321,Z4152⟩⟩,⟨⟨Z141,(R u71 Z1169 71),(R u37 Z2294 37),Z3868⟩,⟨Z480,(R (R Z1499 u89 89) u125 125),Z2485,(R Z3975 u51 51)⟩,⟨Z664,Z1597,(R u122 (R u121 Z2978 121) 122),Z4071⟩,⟨(R u84 Z892 84),(R u101 Z1935 101),Z3424,(R u84 Z892 84)⟩⟩,⟨⟨Z290,Z1222,Z2356,Z3902⟩,⟨Z523,Z1517,(R u37 Z2716 37),Z4015⟩,⟨(R u7 Z710 7),(R Z1653 u92 92),(R u122 Z3202 122),Z4102⟩,⟨Z961,Z2026,Z3578,Z961⟩⟩,⟨⟨(R u71 Z362 71),(R u122 Z1332 122),Z2377,(R Z3929 u51 51)⟩,⟨Z574,Z1540,Z2803,Z4033⟩,⟨(R u71 Z751 71),(R Z1761 u114 114),Z3292,Z4128⟩,⟨Z1053,(R (R Z2140 u44 44) u58 58),Z3696,Z1053⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292763 ok2292763)
