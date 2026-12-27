import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1568646 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3195157) (lf 141839281831940) (lf 141839281831940)) (lf 8338730055520019054755) (lf 175926223028256) (lf 141302345490593)) (node (node (lf 9731940489) (lf 3375433) (lf 9731940489) (lf 9731940489)) (lf 8560118009301034123428) (lf 15705260236) (lf 7047258153)) (node (node (lf 963870386419859607) (lf 3424627) (lf 963870386419859607) (lf 963870386419859607)) (lf 26941055115281) (lf 103367511432038939215151174) (lf 7449747505)) (node (node (lf 4228112411) (lf 1884262) (lf 4228112411) (lf 4228112411)) (lf 94905178124557991190806554) (lf 68725987057741) (lf 208915598884956))) (node (node (node (lf 11074084997) (lf 3440927) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 9445602264933595480224) (lf 15772475619)) (node (node (lf 10403111059) (lf 3473749) (lf 10403111059) (lf 10403111059)) (lf 1053937981860438178) (lf 15906480325) (lf 9224444023324234498218)) (node (node (lf 88520954929289) (lf 3441023) (lf 88520954929289) (lf 88520954929289)) (lf 864788446912512144) (lf 999917878962077846) (lf 811091)) (node (node (lf 1318945) (lf 116561118134336) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 123709890863261) (lf 14093884494345342271550))) (node (node (node (lf 2751668233) (lf 3522857) (lf 2751668233) (lf 2751668233)) (lf 10847144912193109418018) (lf 116561924366468) (lf 1062977070778040484)) (node (node (lf 117108257235091) (lf 3375457) (lf 117108257235091) (lf 117108257235091)) (lf 8707709976289488486564) (lf 14027423888) (lf 59930162339885)) (node (node (lf 50031738707987) (lf 1277980) (lf 50031738707987) (lf 50031738707987)) (lf 11437512784544503578662) (lf 15101272279) (lf 7986667575)) (node (node (lf 88521357631641) (lf 138552827412566) (lf 88521357631641) (lf 88521357631641)) (lf 69823350956063) (lf 69825364418591) (lf 17249050849))) (node (node (node (lf 112711552966797) (lf 3440955) (lf 112711552966797) (lf 112711552966797)) (lf 10920940892388331929636) (lf 7047012361) (lf 128108608413863)) (node (node (lf 47832447000599) (lf 3457383) (lf 47832447000599) (lf 47832447000599)) (lf 12819243183) (lf 51132995510293) (lf 8523735087)) (node (node (lf 88521223397517) (lf 100067101294636) (lf 88521223397517) (lf 88521223397517)) (lf 106115288719529) (lf 14832853203) (lf 8523833435)) (node (lf 8265006124671624773784) (lf 140200686117039) (lf 53332690051161) (lf 3482023)))) (node (node (node (node (lf 10872832132) (lf 3326231) (lf 10872832132) (lf 10872832132)) (lf 55528357404707) (lf 106115691421881) (lf 9445746397716005126304)) (node (node (lf 14026940553) (lf 3490121) (lf 14026940553) (lf 14026940553)) (lf 8560118009301034107016) (lf 7315529805) (lf 128108608659625)) (node (node (lf 13745439023113) (lf 3187075) (lf 13745439023113) (lf 13745439023113)) (lf 4362477609) (lf 103367511432038939215052822) (lf 1657385143260479536)) (node (node (lf 6375858207) (lf 105565330604086) (lf 6375858207) (lf 6375858207)) (lf 102816351084699) (lf 51132995575837) (lf 1153060609606910140))) (node (node (node (lf 11074183301) (lf 3424547) (lf 11074183301) (lf 11074183301)) (lf 1026913085091496068) (lf 5704884293) (lf 1876069)) (node (node (lf 7748434236364146507923) (lf 3408215) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 59926403915789) (lf 15906480269) (lf 7315742765)) (node (node (lf 101715094446217) (lf 92369177608216) (lf 101715094446217) (lf 101715094446217)) (lf 3691405331) (lf 5973401685) (lf 2056419)) (node (node (lf 53330676293663) (lf 126456722931776) (lf 53330676293663) (lf 53330676293663)) (lf 139100905906333) (lf 139103053717661) (lf 141304358887615))) (node (node (node (lf 92919001391241) (lf 3375405) (lf 92919001391241) (lf 92919001391241)) (lf 100617059377319) (lf 6912925767) (lf 1892455)) (node (node (lf 117108257235077) (lf 3490145) (lf 117108257235077) (lf 117108257235077)) (lf 8707709976289488437388) (lf 5704933395) (lf 139104127590605)) (node (node (lf 102815008792731) (lf 94569274638376) (lf 102815008792731) (lf 102815008792731)) (lf 93696104730988573316399126) (lf 14564368537) (lf 17181769944)) (node (node (lf 123705863954585) (lf 138553498501216) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705583) (lf 123710025195735) (lf 1157564759124213952))) (node (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (lf 10920940892388331913224) (lf 5973352457) (lf 1071984270166999206)) (node (node (lf 10256777031044749778962) (lf 3441003) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 16040452267) (lf 12544200349672429617172) (lf 140203773485287)) (node (node (lf 121506572230797) (lf 117659287601196) (lf 121506572230797) (lf 121506572230797)) (lf 12416639145) (lf 16846151899) (lf 16980599019)) (node (lf 2617548835) (lf 140200551866551) (lf 53332689952801) (lf 3383707)))) (node (node (node (node (lf 2483101701) (lf 3473689) (lf 2483101701) (lf 2483101701)) (lf 55528357404677) (lf 141300197744817) (lf 6913040483)) (node (node (lf 7674638256168252833928) (lf 3244363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 58827831877675) (lf 5167947789) (lf 1925227)) (node (node (lf 84628054144109948558278664) (lf 3416479) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106114751783085) (lf 122610110881991) (lf 1657384043480219696)) (node (node (lf 12819112095) (lf 125356540198966) (lf 12819112095) (lf 12819112095)) (lf 9224227824150619963546) (lf 123709890977949) (lf 2089087))) (node (node (node (lf 1122313) (lf 3211559) (lf 1122313) (lf 1122313)) (lf 56627600613411) (lf 6778560517) (lf 13134568226422340206628)) (node (node (lf 46731190509587) (lf 3539287) (lf 46731190509587) (lf 46731190509587)) (lf 103915728511147) (lf 663629) (lf 8389501029)) (node (node (lf 7969822186296669536392) (lf 102264782405656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12282388643) (lf 5973401625) (lf 1859763)) (node (node (lf 53328528777233) (lf 123159530176596) (lf 53328528777233) (lf 53328528777233)) (lf 35738356244535) (lf 9298167940976811278492) (lf 1153061709118423230))) (node (node (node (lf 15944059559941) (lf 3359031) (lf 15944059559941) (lf 15944059559941)) (lf 127005875364007) (lf 15436792007) (lf 61029808136231)) (node (node (lf 954846693886673028) (lf 3391845) (lf 954846693886673028) (lf 954846693886673028)) (lf 4228259887) (lf 14698586323) (lf 1135037413930598604)) (node (node (lf 120409073868947) (lf 116559507521576) (lf 120409073868947) (lf 120409073868947)) (lf 100617327796375) (lf 6376104027) (lf 140753059381432)) (node (node (lf 106113677893777) (lf 139653278580836) (lf 106113677893777) (lf 106113677893777)) (lf 96114251522628260181950494) (lf 140202833862815) (lf 3252619))) (node (node (node (lf 5435957261) (lf 3473729) (lf 5435957261) (lf 5435957261)) (lf 101716168335497) (lf 12101532535097922191368) (lf 1908841)) (node (node (lf 100615985504407) (lf 3408241) (lf 100615985504407) (lf 100615985504407)) (lf 8781505959783715651750) (lf 119311307415701) (lf 139654017663206)) (node (node (lf 8117414157133615939732) (lf 138550008840236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953526425) (lf 53332555817045) (lf 17114816731)) (node (lf 87650737709102135901454371) (lf 140200551833759) (lf 12986944728738600452128) (lf 3162383)))) (node (node (node (node (lf 2483200005) (lf 3244315) (lf 2483200005) (lf 2483200005)) (lf 125905424130211) (lf 141300197695649) (lf 6913024035)) (node (node (lf 82814444134824463330082835) (lf 3391821) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102815948431523) (lf 14027432133) (lf 16040960235)) (node (node (lf 10330573015638421438472) (lf 3539325) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106114751766673) (lf 122609976631447) (lf 974899)) (node (node (lf 14966579355) (lf 116560715481146) (lf 14966579355) (lf 14966579355)) (lf 106115557187741) (lf 123709890928845) (lf 14093884496544902529118))) (node (node (node (lf 2751537157) (lf 3408169) (lf 2751537157) (lf 2751537157)) (lf 56628540137507) (lf 117111747289221) (lf 128108474425541)) (node (node (lf 46731190509573) (lf 3211615) (lf 46731190509573) (lf 46731190509573)) (lf 130303739125901) (lf 663569) (lf 8389500973)) (node (node (lf 32437673631771) (lf 126454038577176) (lf 32437673631771) (lf 32437673631771)) (lf 1499191) (lf 6510288921) (lf 8523800663)) (node (node (lf 53330676293657) (lf 139652204838996) (lf 53330676293657) (lf 53330676293657)) (lf 35738356211759) (lf 69825498701911) (lf 141304359002337))) (node (node (node (lf 9887797121270329483268) (lf 3506487) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1035927981531652258) (lf 5973352519) (lf 108203214782563847118569510)) (node (node (lf 30238247673875) (lf 3539301) (lf 30238247673875) (lf 30238247673875)) (lf 7449468967) (lf 981902380739747986) (lf 8523735147)) (node (node (lf 18143888236565) (lf 126455112319016) (lf 18143888236565) (lf 18143888236565)) (lf 855785096552530070) (lf 6107586587) (lf 8389615723)) (node (lf 123705863905425) (lf 140200686117051) (lf 1144037465621479582) (lf 3326211))) (node (node (node (lf 3288604689) (lf 3227973) (lf 3288604689) (lf 3288604689)) (lf 128104447385737) (lf 181426532859980) (lf 860263)) (node (node (lf 118209782145171) (lf 3506545) (lf 118209782145171) (lf 118209782145171)) (lf 35737416622121) (lf 990909030104334484) (lf 7449976937)) (node (node (lf 2214846487) (lf 1736788) (lf 2214846487) (lf 2214846487)) (lf 11584834533905444192282) (lf 68725718605853) (lf 9372081034554964132026)) (node (lf 11476983971) (lf 1581121) (lf 123710025212113) (lf 3326223))))) (node (node (node (node (node (lf 1204357) (lf 3227925) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 1441187619047604256) (lf 9445746397716005191888)) (node (node (lf 10805715085) (lf 3408201) (lf 10805715085) (lf 10805715085)) (lf 8560081976655523119240) (lf 1679437) (lf 7047258153)) (node (node (lf 963870386419851410) (lf 3539315) (lf 963870386419851410) (lf 963870386419851410)) (lf 3288703017) (lf 103366625961301253300994070) (lf 7315726385)) (node (node (lf 6375596059) (lf 2064508) (lf 6375596059) (lf 6375596059)) (lf 105016045559987) (lf 53332555702301) (lf 1711436586065690716))) (node (node (node (lf 13221568645) (lf 3522847) (lf 13221568645) (lf 13221568645)) (lf 125905692565637) (lf 9445602264933327044768) (lf 15504007331)) (node (node (lf 12013723795) (lf 3490133) (lf 12013723795) (lf 12013723795)) (lf 1053944579064430763) (lf 13758931085) (lf 1941613)) (node (node (lf 119307817394327) (lf 3473791) (lf 119307817394327) (lf 119307817394327)) (lf 1466419) (lf 999917328870719638) (lf 811059)) (node (node (lf 18144022470681) (lf 117660629778496) (lf 18144022470681) (lf 18144022470681)) (lf 106115557073053) (lf 139103322218653) (lf 115457101795695841518534718))) (node (node (node (lf 84122371432581) (lf 3195179) (lf 84122371432581) (lf 84122371432581)) (lf 96218610196643) (lf 125358017388676) (lf 1044961022799544484)) (node (node (lf 117108525670547) (lf 3408225) (lf 117108525670547) (lf 117108525670547)) (lf 8707655931444491223180) (lf 1728595) (lf 139104127639781)) (node (node (lf 10404368998033204142098) (lf 117658213859356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437512784544503578646) (lf 123709622509721) (lf 17248887001)) (node (node (lf 106113677910173) (lf 139652339056726) (lf 106113677910173) (lf 106113677910173)) (lf 34638576148527) (lf 12913153249393756520478) (lf 17249050817))) (node (node (node (lf 918828891648401540) (lf 3506491) (lf 918828891648401540) (lf 918828891648401540)) (lf 89464347790445215167578120) (lf 5973352517) (lf 131407143526599)) (node (node (lf 47832446984211) (lf 3506535) (lf 47832446984211) (lf 47832446984211)) (lf 16040468655) (lf 12544200349672429731908) (lf 69826438324327)) (node (node (lf 121506840682651) (lf 102266124582956) (lf 121506840682651) (lf 121506840682651)) (lf 106115288719513) (lf 16846135515) (lf 8523833403)) (node (lf 8265006124671624741008) (lf 140200686117023) (lf 53332690051153) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3375385) (lf 1089541) (lf 1089541)) (lf 24741763391493) (lf 106115691421873) (lf 9445746397715736690848)) (node (node (lf 11879587985) (lf 3539273) (lf 11879587985) (lf 11879587985)) (lf 1400875) (lf 5436448781) (lf 15638257833)) (node (node (lf 18143619768329) (lf 3219847) (lf 18143619768329) (lf 18143619768329)) (lf 3288670225) (lf 103367511432038389123694614) (lf 13577299093589848621104)) (node (node (lf 86441664369572614550798358) (lf 116560447045686) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7010609527555859234970) (lf 68725718556701) (lf 1153060609606779068))) (node (node (node (lf 13221666949) (lf 3227941) (lf 13221666949) (lf 13221666949)) (lf 1026915284316102788) (lf 6778626117) (lf 55531981545509)) (node (node (lf 1220629) (lf 3424599) (lf 1220629) (lf 1220629)) (lf 11068532859376786292772) (lf 8707854109071898083468) (lf 68726792478821)) (node (node (lf 6789122479188201341064) (lf 94568200896536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840803) (lf 48934106603545) (lf 2056403)) (node (node (lf 18143888220177) (lf 138551351017536) (lf 18143888220177) (lf 18143888220177)) (lf 864795044787617948) (lf 139103053652125) (lf 141304358756543))) (node (node (node (lf 83572548509828) (lf 3391789) (lf 83572548509828) (lf 83572548509828)) (lf 127005875314855) (lf 179227241136199) (lf 57731273252903)) (node (node (lf 117108525670533) (lf 3514795) (lf 117108525670533) (lf 117108525670533)) (lf 1433647) (lf 6107619411) (lf 139104127590573)) (node (node (lf 102814874558611) (lf 1376296) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091751) (lf 15101272217) (lf 17181769912)) (node (node (lf 123708011454623) (lf 139653010145376) (lf 123708011454623) (lf 123708011454623)) (lf 69823216705567) (lf 140202833862875) (lf 3187075))) (node (node (node (lf 1433759) (lf 3375425) (lf 1433759) (lf 1433759)) (lf 92919941079177) (lf 12101532535098593296452) (lf 1044962122311188646)) (node (node (lf 10256777044239291965458) (lf 3211631) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12819226791) (lf 121510599237843) (lf 131407411994799)) (node (node (lf 103914654638229) (lf 123156845821996) (lf 103914654638229) (lf 103914654638229)) (lf 12416639129) (lf 14967070875) (lf 16980599003)) (node (lf 2885984291) (lf 140200551866543) (lf 12986944728738600517712) (lf 3178765)))) (node (node (node (node (lf 1409392645) (lf 3490073) (lf 1409392645) (lf 1409392645)) (lf 10773096719422698307588) (lf 141300197744801) (lf 7181475939)) (node (node (lf 1204243) (lf 3260747) (lf 1204243) (lf 1204243)) (lf 58827831861283) (lf 7315628109) (lf 7449976939)) (node (node (lf 10330573015638421454868) (lf 3441021) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106114751783081) (lf 122610110881943) (lf 1007735)) (node (node (lf 14966595743) (lf 126456051843126) (lf 14966595743) (lf 14966595743)) (lf 9224218816401005428890) (lf 139103053766869) (lf 69827243663455))) (node (node (node (lf 22541129293829) (lf 3227943) (lf 22541129293829) (lf 22541129293829)) (lf 30239724216359) (lf 55531042021381) (lf 13134550210374361710628)) (node (node (lf 15944596496389) (lf 3359067) (lf 15944596496389) (lf 15944596496389)) (lf 97318390292621) (lf 6510223437) (lf 7315693645)) (node (node (lf 7969822190145161576584) (lf 105563317338136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12282388627) (lf 6510288981) (lf 1728691)) (node (node (lf 53330676293661) (lf 125358553464916) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244527) (lf 1826911) (lf 1153061708313116862))) (node (node (node (lf 24740957921293) (lf 3408183) (lf 24740957921293) (lf 24740957921293)) (lf 819750800968704162) (lf 5436399685) (lf 108203214782563847118798918)) (node (node (lf 954848892909928580) (lf 3424613) (lf 954848892909928580) (lf 954848892909928580)) (lf 7449485359) (lf 14295916691) (lf 1067481769849749676)) (node (node (lf 981871590655615122) (lf 117659019165736) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 6241869907) (lf 140753059381432)) (node (node (lf 123705863938193) (lf 138553901154406) (lf 123705863938193) (lf 123705863938193)) (lf 106115691405495) (lf 140202699612375) (lf 3260675))) (node (node (node (lf 2214731785) (lf 3506497) (lf 2214731785) (lf 2214731785)) (lf 128105521160359) (lf 12101532535098593296392) (lf 7047274597)) (node (node (lf 118208171548823) (lf 3441009) (lf 118208171548823) (lf 118208171548823)) (lf 1450033) (lf 990910679573217476) (lf 131407344877742)) (node (node (lf 8117414157133615939724) (lf 1490998) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12416524441) (lf 68725987057755) (lf 17114816699)) (node (lf 11208532131) (lf 7084410014100092207262) (lf 12986944728738332016672) (lf 3211535)))) (node (node (node (node (lf 4630683653) (lf 3277083) (lf 4630683653) (lf 4630683653)) (lf 125905692565667) (lf 7121298999747529801888) (lf 15504023779)) (node (node (lf 10134659219) (lf 3375445) (lf 10134659219) (lf 10134659219)) (lf 129205167038635) (lf 14832771277) (lf 15906726059)) (node (node (lf 88520954929301) (lf 3359103) (lf 88520954929301) (lf 88520954929301)) (lf 106114751733905) (lf 999917878962176198) (lf 1007715)) (node (node (lf 12819095703) (lf 123157785346106) (lf 12819095703) (lf 12819095703)) (lf 139101174472891) (lf 139103322218709) (lf 14093884496544902529086))) (node (node (node (lf 22541666230281) (lf 3424553) (lf 22541666230281) (lf 22541666230281)) (lf 56628540203047) (lf 125907840311429) (lf 130307766132933)) (node (node (lf 10182728842672787832836) (lf 3277151) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 130304007577765) (lf 6510223377) (lf 7315497005)) (node (node (lf 32437539397651) (lf 138548666662936) (lf 32437539397651) (lf 32437539397651)) (lf 34638307680295) (lf 123709622509781) (lf 8523800631)) (node (node (lf 53330676293649) (lf 123159664394326) (lf 53330676293649) (lf 53330676293649)) (lf 35738356211743) (lf 53332690001951) (lf 141304359002305))) (node (node (node (lf 86321394720901) (lf 3522871) (lf 86321394720901) (lf 86321394720901)) (lf 1384489) (lf 7047094343) (lf 128108608643271)) (node (node (lf 47830433718291) (lf 3359079) (lf 47830433718291) (lf 47830433718291)) (lf 7449600047) (lf 1744981) (lf 7449960495)) (node (node (lf 10478164982626875818004) (lf 138549740404776) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 828762948696850582) (lf 8255135771) (lf 8389615707)) (node (lf 123708011454617) (lf 106115691372719) (lf 1144037465621446814) (lf 3350935))) (node (node (node (lf 5436088337) (lf 3211591) (lf 5436088337) (lf 5436088337)) (lf 128105521225897) (lf 1794253) (lf 7047274537)) (node (node (lf 118209782210711) (lf 3539313) (lf 118209782210711) (lf 118209782210711)) (lf 3288719401) (lf 990910679573102740) (lf 7449976913)) (node (node (lf 4228128799) (lf 1753174) (lf 4228128799) (lf 4228128799)) (lf 11585104751532957909034) (lf 53332555767885) (lf 2072701)) (node (lf 12013854883) (lf 35738356162593) (lf 141302345490653) (lf 3457297))))) (node (node (node (node (node (lf 1335429) (lf 3277077) (lf 1335429) (lf 1335429)) (lf 24741763391523) (lf 1441187619047604256) (lf 8302034753247350751392)) (node (node (lf 10805715081) (lf 3424585) (lf 10805715081) (lf 10805715081)) (lf 8560118005452542083208) (lf 5436448837) (lf 860201)) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (lf 4362477613) (lf 103367511432038939215151126) (lf 7315529777)) (node (node (lf 4228112407) (lf 2080894) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 68725987057693) (lf 208915598770268))) (node (node (node (lf 10000375941) (lf 3178785) (lf 10000375941) (lf 10000375941)) (lf 774711505958748292) (lf 9445602263833815416992) (lf 15772442787)) (node (node (lf 14161207443) (lf 3539285) (lf 14161207443) (lf 14161207443)) (lf 1053944579064422562) (lf 15906611405) (lf 7315742821)) (node (node (lf 119307280507017) (lf 3506559) (lf 119307280507017) (lf 119307280507017)) (lf 3959873587) (lf 1777753) (lf 679987)) (node (node (lf 35736342749209) (lf 123158187999296) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472877) (lf 139103053717709) (lf 141304358985967))) (node (node (node (lf 92918464454789) (lf 3309867) (lf 92918464454789) (lf 92918464454789)) (lf 100616656707747) (lf 125358554259588) (lf 1062975421309026468)) (node (node (lf 86321931657349) (lf 3440993) (lf 86321931657349) (lf 86321931657349)) (lf 8707709976289488486540) (lf 5839167571) (lf 130307900350637)) (node (node (lf 10404369013426366930962) (lf 123155772080156) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11437512780695877238806) (lf 14564384921) (lf 17248755897)) (node (node (lf 123705863954589) (lf 125359358771296) (lf 123705863954589) (lf 123705863954589)) (lf 34638576148511) (lf 12913288357932669026334) (lf 141304224555201))) (node (node (node (lf 148437157003280) (lf 3522875) (lf 148437157003280) (lf 148437157003280)) (lf 10920940888539839889416) (lf 7047094341) (lf 131407143526567)) (node (node (lf 47832447049751) (lf 3539303) (lf 47832447049751) (lf 47832447049751)) (lf 11745452199) (lf 12544200349672429731860) (lf 69826438291503)) (node (node (lf 86322065875085) (lf 105564659515436) (lf 86322065875085) (lf 86322065875085)) (lf 12953526455) (lf 14832853147) (lf 8255266875)) (node (lf 8265006124671490523280) (lf 105015911309487) (lf 53332690051105) (lf 3522821)))) (node (node (node (node (lf 872488965) (lf 3408153) (lf 872488965) (lf 872488965)) (lf 55528357437477) (lf 106115691389089) (lf 9445746396616225063072)) (node (node (lf 14027071633) (lf 3162443) (lf 14027071633) (lf 14027071633)) (lf 32438747504683) (lf 6241755205) (lf 15638241449)) (node (node (lf 18143619751945) (lf 3375485) (lf 18143619751945) (lf 18143619751945)) (lf 4362477585) (lf 122610110882003) (lf 1657385143260282928)) (node (node (lf 10805829787) (lf 117659958689846) (lf 10805829787) (lf 10805829787)) (lf 9224227824150620029098) (lf 123709890978005) (lf 1139548160517701820))) (node (node (node (lf 13221798021) (lf 3309861) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 6778691653) (lf 59930162274341)) (node (node (lf 15944596496403) (lf 3473751) (lf 15944596496403) (lf 15944596496403)) (lf 11068532859376786292748) (lf 1712209) (lf 59930565189677)) (node (node (lf 7969714099905612644488) (lf 1245208) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840787) (lf 6510288983) (lf 2056371)) (node (node (lf 35736342732825) (lf 139650862661696) (lf 35736342732825) (lf 35736342732825)) (lf 1135012671898730668) (lf 9298167940976811344076) (lf 1153061709118554334))) (node (node (node (lf 92368641532036) (lf 3457325) (lf 92368641532036) (lf 92368641532036)) (lf 127005338427555) (lf 1753287) (lf 61029808365639)) (node (node (lf 702645114753925252) (lf 3539297) (lf 702645114753925252) (lf 702645114753925252)) (lf 3288719403) (lf 5839151123) (lf 130307497500845)) (node (node (lf 120407060603027) (lf 100066832859176) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091735) (lf 1008925627905638552) (lf 17181638840)) (node (node (lf 88521223381137) (lf 126459138850916) (lf 88521223381137) (lf 88521223381137)) (lf 69823216672815) (lf 140202833862871) (lf 3195139))) (node (node (node (lf 11678236816) (lf 3408193) (lf 11678236816) (lf 11678236816)) (lf 128104447402149) (lf 12101460473105837752328) (lf 1071984270166769830)) (node (node (lf 100615582834835) (lf 3285391) (lf 100615582834835) (lf 100615582834835)) (lf 16040452263) (lf 119311307530437) (lf 140203773485231)) (node (node (lf 6936696433977169445004) (lf 125355869110316) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288604825) (lf 9224371956933029675162) (lf 16980598971)) (node (lf 2886000675) (lf 140200551866527) (lf 106389051217826615441096736) (lf 3195149)))) (node (node (node (node (lf 2483134469) (lf 3522841) (lf 2483134469) (lf 2483134469)) (lf 10773348923201055662084) (lf 106115557171361) (lf 6778806307)) (node (node (lf 1543675923) (lf 3293515) (lf 1543675923) (lf 1543675923)) (lf 10994736874783114616866) (lf 7315496973) (lf 7449960547)) (node (node (lf 10330573011789929414664) (lf 3473789) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 106114751766697) (lf 119311441649815) (lf 974947)) (node (node (lf 10671579287) (lf 138550679928886) (lf 10671579287) (lf 10671579287)) (lf 9224227823600260169882) (lf 121510733455517) (lf 69826975227967))) (node (node (node (lf 22541666164741) (lf 3260711) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 11953940565911115702276) (lf 13134568224772871192612)) (node (node (lf 46731190542357) (lf 3440987) (lf 46731190542357) (lf 46731190542357)) (lf 103915460059301) (lf 794705) (lf 7315693613)) (node (node (lf 7969822190145161560200) (lf 116558433779736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550824099) (lf 53332287332377) (lf 137454121795762)) (node (node (lf 35736342700049) (lf 126458065109076) (lf 35736342700049) (lf 35736342700049)) (lf 35738356244511) (lf 53332690034775) (lf 1148555359906676926))) (node (node (node (lf 24740957888517) (lf 3424567) (lf 24740957888517) (lf 24740957888517)) (lf 1035923583082487970) (lf 7047012421) (lf 108203214782563847118798886)) (node (node (lf 954848893111279748) (lf 3457381) (lf 954848893111279748) (lf 954848893111279748)) (lf 4228243499) (lf 14698602707) (lf 1957999)) (node (node (lf 981886983952621714) (lf 123156577386536) (lf 981886983952621714) (lf 981886983952621714)) (lf 7010591510958326464662) (lf 6241869851) (lf 2056315)) (node (node (lf 123708011454621) (lf 139653412798566) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405487) (lf 140202699579551) (lf 3285391))) (node (node (node (lf 3288473609) (lf 3522881) (lf 3288473609) (lf 3288473609)) (lf 128104984289445) (lf 12101532535098593280008) (lf 7047274597)) (node (node (lf 118209782161559) (lf 3457393) (lf 118209782161559) (lf 118209782161559)) (lf 26941189365801) (lf 990910679573217428) (lf 139654017663150)) (node (node (lf 8117414155484147122316) (lf 1523770) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 864792845495894168) (lf 53332555816989) (lf 16846250171)) (node (lf 11476967587) (lf 9371810785588751483038) (lf 12986944727638820388896) (lf 3244303)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3391773) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 95119098552453) (lf 9445602264933595545776) (lf 15772459235)) (node (node (lf 10403094675) (lf 3391829) (lf 10403094675) (lf 10403094675)) (lf 102816082649251) (lf 15906513101) (lf 16846282987)) (node (node (lf 101715094462613) (lf 3383707) (lf 101715094462613) (lf 101715094462613)) (lf 797232803100295312) (lf 999917878962176150) (lf 1007699)) (node (node (lf 14966579351) (lf 138550948364346) (lf 14966579351) (lf 14966579351)) (lf 103916399599773) (lf 123709890928797) (lf 14093884496544902398014))) (node (node (node (lf 1677860873) (lf 3457321) (lf 1677860873) (lf 1677860873)) (lf 10846928735012546469922) (lf 125908377182341) (lf 130307766132901)) (node (node (lf 10182981046450943836164) (lf 3318163) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 130303739076749) (lf 123709085556881) (lf 68726792429645)) (node (node (lf 50029725442067) (lf 139648178307096) (lf 50029725442067) (lf 50029725442067)) (lf 34638307581975) (lf 14564384981) (lf 7986798679)) (node (node (lf 87046200935750735069642768) (lf 125358687682646) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823350956087) (lf 69825498701855) (lf 17249067233))) (node (node (node (lf 95118293082253) (lf 3359035) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663461) (lf 5436399625) (lf 131407277777095)) (node (node (lf 30238650343447) (lf 3408231) (lf 30238650343447) (lf 30238650343447)) (lf 11879702699) (lf 51132995624981) (lf 8523735143)) (node (node (lf 10478164982626875768844) (lf 139649252048936) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 855785096552431766) (lf 104576584825608357357961242) (lf 8389615675)) (node (lf 123708011454609) (lf 106115691372703) (lf 1144036915530088606) (lf 3416479))) (node (node (node (lf 5436219409) (lf 3227975) (lf 5436219409) (lf 5436219409)) (lf 128105521160329) (lf 1925325) (lf 7047274537)) (node (node (lf 819742003801809042) (lf 3359091) (lf 819742003801809042) (lf 819742003801809042)) (lf 4362477615) (lf 1761367) (lf 7449976881)) (node (node (lf 6375612447) (lf 1835104) (lf 6375612447) (lf 6375612447)) (lf 11585104751532957909018) (lf 68725987057749) (lf 1711436586065690716)) (node (lf 15235080355) (lf 1441187619047604256) (lf 123710025179345) (lf 3358995))))) (node (node (node (node (node (lf 1335443) (lf 3277079) (lf 1335443) (lf 1335443)) (lf 55528088969251) (lf 175926222913568) (lf 9445746397716005191840)) (node (node (lf 11879456905) (lf 3457353) (lf 11879456905) (lf 11879456905)) (lf 8560118009301034123400) (lf 6241787981) (lf 15638257893)) (node (node (lf 18143619768341) (lf 3449251) (lf 18143619768341) (lf 18143619768341)) (lf 35737416572945) (lf 103367511405016791359471638) (lf 1657385143260479568)) (node (node (lf 6375596055) (lf 102266795671606) (lf 6375596055) (lf 6375596055)) (lf 138001528610971) (lf 68725718556749) (lf 1153060609606910172))) (node (node (node (lf 13221601413) (lf 3359011) (lf 13221601413) (lf 13221601413)) (lf 1026915284316102818) (lf 1613893) (lf 1053968771944571042)) (node (node (lf 14161240211) (lf 3359063) (lf 14161240211) (lf 14161240211)) (lf 1417261) (lf 14832738445) (lf 8389501035)) (node (node (lf 88520954912905) (lf 3539327) (lf 88520954912905) (lf 88520954912905)) (lf 3691405347) (lf 53332287348821) (lf 13651140118577370775602)) (node (node (lf 53328528793625) (lf 125357211287616) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472861) (lf 121510330736797) (lf 141304358985951))) (node (node (node (lf 92919001325701) (lf 3326251) (lf 92919001325701) (lf 92919001325701)) (lf 127004935774371) (lf 1630279) (lf 1062977070777794724)) (node (node (lf 117108525703317) (lf 3473761) (lf 117108525703317) (lf 117108525703317)) (lf 8707709974640019669132) (lf 6107603027) (lf 139104127639725)) (node (node (lf 87421711769747) (lf 139648446742556) (lf 87421711769747) (lf 87421711769747)) (lf 11437512784544503480342) (lf 15101272277) (lf 15638143161)) (node (node (lf 106113677910169) (lf 126458870415456) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705591) (lf 12913288357382577635358) (lf 17248821441))) (node (node (node (lf 1302673) (lf 3277119) (lf 1302673) (lf 1302673)) (lf 10920940892388331929608) (lf 5436383241) (lf 1071984270166999238)) (node (node (lf 10256632915856673923090) (lf 3391851) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12819226795) (lf 12544182333624451366932) (lf 13503584176538450182190)) (node (node (lf 121506572230805) (lf 116559775957036) (lf 121506572230805) (lf 121506572230805)) (lf 101717107875993) (lf 14967070931) (lf 17114833147)) (node (lf 1335331) (lf 105015911309471) (lf 53332690018337) (lf 3547567)))) (node (node (node (node (lf 1409359877) (lf 3424537) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 141300197744825) (lf 1859683)) (node (node (lf 14027202705) (lf 3195211) (lf 14027202705) (lf 14027202705)) (lf 32438613270563) (lf 7315497029) (lf 128108541542568)) (node (node (lf 10330320810210796666888) (lf 3391869) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 97318524526761) (lf 119311441748167) (lf 1657385142991847472)) (node (node (lf 10805829783) (lf 123157516910646) (lf 10805829783) (lf 10805829783)) (lf 9224227824150620029082) (lf 139103322218715) (lf 1153060608667254972))) (node (node (node (lf 7231862348606289805445) (lf 3326245) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239321546787) (lf 5704818693) (lf 13134568226422340206660)) (node (node (lf 46730922074131) (lf 3490135) (lf 46730922074131) (lf 46730922074131)) (lf 11068532859376786243596) (lf 6510223437) (lf 68726792478765)) (node (node (lf 7969822190145161576596) (lf 100065759117336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550856883) (lf 53332287348761) (lf 1859795)) (node (node (lf 53328528777241) (lf 117661971955796) (lf 53328528777241) (lf 53328528777241)) (lf 1564735) (lf 8265136760400524181660) (lf 1153061709118554302))) (node (node (node (lf 92369178402948) (lf 3522861) (lf 92369178402948) (lf 92369178402948)) (lf 127005875298467) (lf 1884359) (lf 65428391780423)) (node (node (lf 954848893111279762) (lf 3375461) (lf 954848893111279762) (lf 954848893111279762)) (lf 3288719399) (lf 14430150867) (lf 139104127393965)) (node (node (lf 120409073885339) (lf 105564391079976) (lf 120409073885339) (lf 120409073885339)) (lf 105015642841255) (lf 1794139) (lf 15571026104)) (node (node (lf 106113677893785) (lf 138553766936676) (lf 106113677893785) (lf 106113677893785)) (lf 69823216672799) (lf 123710025162911) (lf 3227907))) (node (node (node (lf 1187857) (lf 3440961) (lf 1187857) (lf 1187857)) (lf 128104984289447) (lf 12101532530699875680264) (lf 1071983720075411622)) (node (node (lf 118207768879251) (lf 3375473) (lf 118207768879251) (lf 118207768879251)) (lf 16040583343) (lf 121510599237829) (lf 140203773452463)) (node (node (lf 8117288054694580748428) (lf 126455380754476) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953526441) (lf 1810525) (lf 17114816747)) (node (lf 6644097059) (lf 140200551833775) (lf 12986944728738600517664) (lf 3326221)))) (node (node (node (node (lf 4630618117) (lf 3195163) (lf 4630618117) (lf 4630618117)) (lf 95119098552483) (lf 141300197728441) (lf 7181492323)) (node (node (lf 1812127763) (lf 3342667) (lf 1812127763) (lf 1812127763)) (lf 102816082665643) (lf 100344827939109294114897932) (lf 109412288176133265261609002)) (node (node (lf 10330573015638421454856) (lf 3506557) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 97318390276241) (lf 122609976631495) (lf 974931)) (node (node (lf 12819095707) (lf 139650191573046) (lf 12819095707) (lf 12819095707)) (lf 106115557187757) (lf 139103053766813) (lf 69826438225983))) (node (node (node (lf 1677795333) (lf 3375401) (lf 1677795333) (lf 1677795333)) (lf 56628540153895) (lf 125908377247941) (lf 13134568226422339960868)) (node (node (lf 46730922074117) (lf 3162463) (lf 46730922074117) (lf 46730922074117)) (lf 95119232770189) (lf 6510223377) (lf 8389501005)) (node (node (lf 1269787) (lf 125354526933016) (lf 1269787) (lf 1269787)) (lf 12550824083) (lf 5973385241) (lf 8523800679)) (node (node (lf 53328528744465) (lf 138552693194836) (lf 53328528744465) (lf 53328528744465)) (lf 69823350956091) (lf 69825498701915) (lf 17249067261))) (node (node (node (lf 9887797112474236461060) (lf 3473719) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1035927981531660455) (lf 4765294601) (lf 108203214755541699262988326)) (node (node (lf 1237015) (lf 3506533) (lf 1237015) (lf 1237015)) (lf 4228243495) (lf 14430134419) (lf 7449960551)) (node (node (lf 1286173) (lf 125355600674856) (lf 1286173) (lf 1286173)) (lf 855785096552530086) (lf 6376087579) (lf 8523849851)) (node (node (lf 106113677861009) (lf 139654889193596) (lf 106113677861009) (lf 106113677861009)) (lf 106115691405471) (lf 1008928926708973726) (lf 3293443))) (node (node (node (lf 5435957257) (lf 3547567) (lf 5435957257) (lf 5435957257)) (lf 128105521160357) (lf 876635) (lf 57731273498665)) (node (node (lf 100615985488019) (lf 3482023) (lf 100615985488019) (lf 100615985488019)) (lf 35737416622125) (lf 972894631594852500) (lf 139654017630382)) (node (node (lf 8117414157133615890572) (lf 1572928) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1531963) (lf 68725718605909) (lf 16846119099)) (node (lf 15235063971) (lf 9371810785588483047582) (lf 123710025212121) (lf 3260687)))) (node (node (node (node (lf 10000343173) (lf 3522845) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 9445602264933595545760) (lf 15369789603)) (node (node (lf 14161191059) (lf 3424597) (lf 14161191059) (lf 14161191059)) (lf 129205167022243) (lf 14832738501) (lf 16040943787)) (node (node (lf 119307280507029) (lf 3408255) (lf 119307280507029) (lf 119307280507029)) (lf 864788446912544912) (lf 972895731106496662) (lf 1007667)) (node (node (lf 14966841503) (lf 139650460008506) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 139103322218701) (lf 14093884496544365527102))) (node (node (node (lf 2751602697) (lf 3506473) (lf 2751602697) (lf 2751602697)) (lf 10847144907794660253730) (lf 125358554316997) (lf 1062977070778040516)) (node (node (lf 86321931657363) (lf 3342687) (lf 86321931657363) (lf 86321931657363)) (lf 6936768500368374268044) (lf 15034097868) (lf 68726792429613)) (node (node (lf 50031738724379) (lf 92369446043676) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579116744491030) (lf 119311441764505) (lf 7986798647)) (node (node (lf 87046201075363972919820304) (lf 126458199326806) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 69823350956079) (lf 69825364451415) (lf 17249067201))) (node (node (node (lf 95118293049477) (lf 3391803) (lf 95118293049477) (lf 95118293049477)) (lf 26940786647049) (lf 5973270537) (lf 131407277777063)) (node (node (lf 47830836387863) (lf 3424615) (lf 47830836387863) (lf 47830836387863)) (lf 11879702695) (lf 46734814781461) (lf 7449927727)) (node (node (lf 88521223397525) (lf 1409068) (lf 88521223397525) (lf 88521223397525)) (lf 855784546461073558) (lf 14967087323) (lf 8523833451)) (node (lf 7084274890716363292816) (lf 140200686117047) (lf 1843297) (lf 3449251))) (node (node (node (lf 82209907429036952849055752) (lf 3342663) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 6789194545579406164104) (lf 1925339) (lf 860261)) (node (node (lf 963857191877664914) (lf 3391859) (lf 963857191877664914) (lf 963857191877664914)) (lf 35737416605737) (lf 52232641470535) (lf 7449944113)) (node (node (lf 2080595991) (lf 1867876) (lf 2080595991) (lf 2080595991)) (lf 11585104749883086422042) (lf 53332555767837) (lf 208915598884972)) (node (lf 15235113123) (lf 175926223028272) (lf 123710025179297) (lf 3522835))))))
set_option maxRecDepth 524288 in
private def p1568646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e7612583569737127424d878e973327ec134483b920e20ea5cbc0b516c92e5652d85f4972709a420289fb93f620ea5c8c4b5037211d42028b8f93f622125c6c4b50be92e2e55084e6971303e41ad4891912211e25c3c1ad08012a365468b6e94530c240208269023220f447b8810913b28a444e4b85952220e25c1c6110c5d2e063b487670e522d725bfc0f50a3d2df63b3898496f710b433f863696f314d40dc811296ef10b45bac6330e42139a5b9c57f16df14cc5b74b71885a2a3a5b7c42d09d12db607a835896d70dc45b4c5450e992d960d78b6496cf14dc5b2c04102312d8e1b5854b0e992d861d287c30f1d2d7e1b3835896bb19ac33382ed0de92d6e1d782f308350486090827e96b31b3c3c74b57848a0d5a449c4370c891f5623c87d511252d5603082c896a708cc1e1834096a3232c40949ef8e5218744f78786969f044c1fe8b4d93f6203a5a5c54514fd2d2658f8221050a190432184a100461102511c1c914452d1e34284b508e52d1607a835a96871cfc11b834096830c1435c8b3e94270e8c20e842507c6284a59fc75d07621dfc487ca0b07fd2346468890f167b18c438d877e967719dc11b826095031c7c38c8a8096731a1c3344b37846e19f41324b35837229743bf4b338b36151c27d4b318a0223bc453c91d114d08ae19783d3071d089e113800504552cbe252869b09012cb604e87cb8aca054a16bc1d706360db421141bd80f6098413482d700ca1fc43e58825008206f2595c06507a21fdc476886696531a341108284964f064c592c08b00d92c8e39584f30ed21dac590c43709012c7e110843d0c852c762e484d50a352c6e078806c963306842004b17877a0ffa58ac69d0e692c4e06484f6911b1f2c446847896231b742dc879e961f0c3425d8710961b1d5c3bf4b0b8d321bd417782e90719079639d83bd0dba19ec4f041e183c2019c0f246958d261a543174b09833215ac2ec47a1898a14123cfc7a10e261e7a583c76306f52c1638c871f0f392c0e17682e3050d2c06489889f920e227a57fc73b078e0d0a57ec71f0f012bee578806d15f305241f3838e95e30a5c5784aa586e22a9257bc6dd0e0d298e3dd8a6295eb052c5424af395261c42447c88f08f12bc61f2838c95df1edc3c547dd8fba22742734aed87d60fb40364aeb8f722ba62e687b095cf0a641c94ae5818e2b8e2d484cf09e92b8640484790fb71f6c44b43d787aa0f5a56fc5b90f392b061c7839303222b0256ec30f00d92b6e1d0878a95b30fa41ac4ad78e5e13d256ac7690ed61202569c5a9074e1e2a568ca4712192b3e3dd841f159b0f841f1806c95970a1c0f98288959315f42fa4a758f861d2a46dca7511b52b1e1e98358958b09240364ac38f6e1d22560c2e700d92afe10c8284957b186c31f4abb8d96190240ec9111039077e301860d0326077a55cc3f106b12ade250849f0f0d2ad612582848ea7152c3a94ab38ece1e1a558c7730729280e5018656955f1ddc1ca4aad8eba1e02555c71d0f012136157884d0efd2aa647b89148487085c187824305052a9e122833106b52a963e1874c951715245454aa387be1eba1ebc3d700d92a8646a88f711412a7e12483db06b90d56122833106a92a76465891695370b8454cc19100d9207e3f3881e909b245447b884c952f0c4c0364a958e2218dc549c8f11523244446847df8fbe2312547c4c509cd205e4858816909724444254a8d8bea294e529889c941f283c4684a8b818204c2421c90b10852a26507881c8ea71f043a94a878f861d4a542c4d30151234e48388d2950725dc3e18982906b23b441a4a81945a0ffa53fc6870e9129f63cc8a7b948e230253cc9fd106d29de29e874c94eb24744774a73878e1e72538c851123a202a537c06508f21fcc485888e94db11fc2d84a6b86ae0d6c0cd80fe94d31cbc276864294cf167427a4a658b521e2a531c7670f1129862cd84f494bf1a1c3a54a5d9416101a52dc8731193232c4644a598a921d3a52bc5ef14ab243c529c91111852946267851e949f28244784a4d948e23ba516c79b123728b448d48df920e237a42dc7e710b5292e3468640949315fc0d985ee948f247448d4a4591be241c4904a438eda1cd2520c8db0ca928fe0ca80a101f928f60d684069477248442ac90710a928d651a84809473248451bc907115528d621b863e9467134439a4a318d461e22517c2370ca928b648e886a9457133c28d4a299222203247ec7270f0223f448e890c944f030426984f4944b162c3c04a2383b201b2510c8fd0e4d287e39f86550e460d1250ec56f0ef9286e02e82c8943321fc3fcc0650fb61fe250bc05d00d928562c285ee84b307e412c4a1383a201b2451c1b908011f8e3f188a283eb0b2416281f5054928465058400941f24444364a0d837210043c08a0b90da2826488890e940f0dac502c5490e99280e4678a01923a236a4ffc86b13fb247442849fb920e21ba4fcc15d02b6015409d813913ef000403287cd12161fca4fac0010fa31f443e749f391ee235243ac7e710e927c6488889c93df163c2cf848093db019c03483f293d7000423c87cf120a22424f4c59b0f0d279e1ce8385058927960e981c500d9278e1d181d50841278611b86550e460d024efc23b0dbe19524eec0e50b760eec4edc5050e4a0d0a2bac5750b6a17ba4ecc30507fd) (ReplayFast.packedGroup 6 0x10441b888118ce11d42178bc504660bd4133401d80820c9405a89fd10ba2bec5a18a1908e6222c441884113e2319c1bc8055085e082c00e4c6580821d2405a8119101e2314632897d0afe2e32633c22f040a0992632c0b5008204644088823101621744fe880f0ce20c943068607095a16cc2398475085e319c57f8b7d0f0e1274260806f18ca0f141e18a190e7e08dc1a24c6598ca04e43f84c6780820b7406e8c6507860cf41338265060208145e24c65864a2bec5a1882308e62864180805300fd286650c844a8b130c14388455b8d0e186c3218641094211021bcc0d9016a0c943ec8bc5051a0de41bd855b0e3a1d942728589112d318e033831c98af08341344c0b8e760d0257dc32504660a341a0871306f52ac63748666820706540508102950b0e7402e82be923b1cac27a491185fa1a9c537490b8dd2188435049098c1a1eac3024907865e085c122835b06ae03c41f2806d00920c5c13f4905887a00b436882c892070a64623848092031ddc2b648ff8c3a1cd247bc32f07d22ac2457c337115d23d60a78777181523b647484a7058a128c27c48e9894a128427c43e782920f9c1c548e7865e0fa4470c7730719232e022809086230e5c1888319116d22f619b8a84916f0f5c0368149071505462b2877702a222d619a839291671cac27b41518eee00240a88337072505460a88008915f0cd400441bd82f606f244cc39d15f522563a08c5690d30bbc63147d990d21f62417c869105d202643488088fdf21a43f74479917a11e2000c8bd00011f4e47687d290672414419482b920a20aa401c905100521f6482887c911f242c44747cd92161f32400c90b10011fb648587ec80cb24240324877921222da0c5c8770315026643b8098803b21dc00e484190ee2102427c877109d208648388208feb241c3fa4885920e22123ffc9110ffd1ff648887fc892f244424b485f9222217a444c8cb115d221e465888880ff23dc03f482991ee23d2413c8f711c1208e47b88868ff724743fd41f1923a07c23f2c91d0fc91c9e48187269043240439347ff91fe1c9a34bc8e90d2d1ff647386968abb22d42ae47fb9166157224bc899092d11e644a847883e3209c0f847f5905207c20c5c82303151fc6410818a81331ffc04c47e58ffa026203fc7fb00fd01963f880648faf1fd4032401d8fca0072000c7d700011f4e3e980008fb31f640004c638f521a6437a4c318a5a30c260fc367183d2fbe39e8bee94531a145144afb865e2bea4eec74113b92e5e2998b9698af14ac62b4b9f8b322e7a630c32f06b1277e39f89de98170f4c6054af1865e2bc257fc32515fd09661728258965b059c5964c5f8dba3176308865498b72f1c3c04c598b9a181a62bc4c501c214121c8c39100c9315636a87b48f9b1f340004c53808a09fa628c42d08e1313e11b8264989b1c1c38886d9061629ba432c87710c9217648e885c9537022c54d4c4b893a0242510c91d1441312614c838c988f1dd41c647d1828600043e88818908f0e1415f47db852a11e43ed8846988b16cc28d4c4381f60d62620c72d0f61158e2b1855f0f61129e25284a70589303e60787b104921cb41ab4c3f97821e0261ec0f50a4130e6197839d187130ee1978c398eea0a6c1c64c378eea1a643d74c358b8216fc53744df89be138a619c5b30bd520964128064986317ac2298500904b1fc44848824985f087c3234c2d8dd21eba615c6d50e1d30a611b86dd0cb11fde3ab8780872323b43fb438b87221cb41c54c27872e0f642104a41923a290226fc72109be18ca612c0ef0a39308e3518646984313142724c1f86b20d5c0788ac4983b09241ab4c1b8052034a60cc6d50f35305e2b0855f0a35305606b835c98270f741ed806c98230c6c54b4c0f8f661ec4396869d06ae092c3794c0d87de0fc40364c0b865e0e641c74c098f02301e38e84e2980b13142834c03896a1c42600c0d70a392ffe06b85b30a392ff6110864097f7085c14c82be97f30a641004bf7899616d42804bf58eae1e725f9c05d039a05da43cc90510f12fc6311873497df19e4224846b0a02229c44048ab8bde1f7e3ef88aa965f1cac3c587890ac22cba54fc361153d2fb628f852109aa17625f5c9c30e82265a5f4cbb314e2045a5f3ca0112192f96500883697c721d42004be18b0a1e0244bc89708f12f7e3e4874c9677184433b8b3b170a18c2468c91111a12a1e1b78a8697bb0c145e54bdb8b5213d2138c35904e20d7a5ecc4b708e52a661ad835905d62a625ebcbcd16021e025eac77504552f4e46285f497a31314294842d09ce2a843174bcf8c2e18644f54bcd8afa13925e5c3b1064a0ff45e4c9ff17652f1e38e84e48f9f01943fa87f1120a24243e78825000202b40df4bc581ba03644fb4b83885a2e0a5e1c4b508e92f0658084e4977f1f1c5dec5410e992eee116826697731dfc5dbca4f0e212ed61228a6a976703843a0834297631a343214baf8892195a5d6c319062201b25d5c77f175323543174b65835e17d2554c77d11ab2aa446a4a9d8a722e32428c53916c9204e54e8812902b1ac43bf480f920e203a3f3c7e710291fce3f980648fd303843a0834310a21fa44358400974f11245d2c6110ca52e8e1b88a0497430dcc5024b9f8e56183424c84f2907b21bc42a8b428fc3018416342dd8fc220f2151c2dd0545)) (q (ReplayFast.packedGroup 6 0x14046528472822306bc2bf8041096a17d446688c7103e1f9c414815b02ba0444388870f012e04e409f849501d61a4c570483192ea24b41848965193a25ec29584c5192221ac436886f10e2291c4f8883b105233544be844d00821a14134826703d220c44c28b7d0f0e1a8c38486d50f5a172c66d897f085a0834273895f016a33761d4894099b71b2466cc6c3090120c61168763076e32a439c89810f361e7436a82d90db216cc2df866d048218243438831095a25fc4478cd78d661c4266acc8f1921334e3b183b715bd324618483ff080e0ebc1db81b9035a26145be897d12821ebc3c387b107521b5434c86a30b96257c24086c912fe1a041068c910e1133461068630999f1a643794c9d86121e3c3c586a30eaa2df41db897b18ea1ce44af8c7f10d621c4523882915be1e744be85b30c1212b464e4ccd813603fa4b2c309199a21bc43888851052333c5be8787191e25f42a08964999f0c241db8ca91302010429b8685192625f42a0860d14fe12b44bf842d08e9333620383ff03720ebc1db897d130a2df45744945837206b44a24c93861206e46494cb9997225d2665c4c50a6a2de42828cc9914e202a646c4b50e1e23ec47988f90fce323265cccb91505331e5498708998b03ec2ec851a994332843874cc3919223e2660c535016a15fc2724cb9997224b265fc76315bd32f630d86870c8132ee3b18c8699730c243e0897d191e1edc65c83b7130932e63e08405037225f265bc5b3196b1e64659ca390a0132c62168a9586061ad425a8a94995f10b43194cad8ae215ec44b4cab8d461b543844ca98ec60edc653c3ff1236321a652c5b3194712b43044ca191f223242fa4c9195262dea645c6d9111d322630d882310521c4438786a30daa18fc3338427088e11aa56fc73915bd321e39b86dd0f35007600e8982990b11343354c79910a23ca5bbc68316ed007600e897498df16dc2de8a6e926300ec0db81188d77010435d401d926200744964301806a0992029c30100a60aba4b2cc850e911aee342826885531324272401d99360aa41e3837916fa1e2c4bb83a712f200744af43798f861edc4d642a999360aa44bb897912be1aec5be878b074e00764a0837900391aee4bc82a9064a1d8c63786bb12f9007629b801c8d771cec4af83030d762ecc5a1897b1302150453f860d0c0e1d2463584ad0b6619c44b246bb92be0c0c39d885710aa20a4490879d0b66181c3048379095a0e9c35d4c6f92f214d43b1873b12be0aa41928303190231bc5d98b4315fe0d0406c80dd045e01040d18685096a25041d3878f0d461c444798829110a322c5a381b7143131be39d897910ae216442a882316a22324490879d0f3616f42db86d9191206bc0db89410fe60e9c447878b09062b524b2c711149a1e7235dcc870f1d0aa619287c318de1edc4d089650a6a26b4181873b0ec6320435d8c7917662d0c57f834101b208bc0208685096a324464582dd105201fc13482a90e21322e25a8535118e204449185f516ce1e6c2b8857b016e1b644f54c7990ae21644118b5119151aee192876319021cec18181a7036e1fe435d8bb316862bfc63c8a190216082c3428b4704d2327e420888a8d770c0c42b8855105224843ce879b0b6e17a436c88970d7632763428710993725dc5418c769923010457f80dd0a6a31e450c80b7023226645a34c818e7608cc370834114761e6a63bc3a518e92e4618483fe926324c44c1499f8d6a2dea4cdc04106121a145c8499990462042498cc8118ee0ea46488999126231d43e087b71336267c0dc83bd0612324a648cc9112593266217847499230ea463a87c112fa06e41d88309080a32444bc4c97896629ba628c68318a1325600088450529321633886a30c1a12b43884c8192ea24b41d883251902257c4bc8c7f10d621bc43989fd101e22144648bb312f615044be81b9191132064968c810f821edc64a83b1190a25e44be8c8f90de21cc0dc8c8e992b258c4cc899b133e0bfc0dc83bd19271014648c86f10e6323e4078c8d910a322e4648c898a6a010434284b516ce11d427085f4990f1a143518710990b31fc4b581b919070c242024c8187f20ce46334c7f85fe0ffa63eca470f35068e0d7857f0a6a068c5cb4c7b968629e41304c79878e1cec1928aff10a20d0263bc92d12f225d44a083b1016a06b45c3886f101e2d9a63ac78b18e71e3c3b4876b18db1b3c2404c6786ea1d325e9c44713f3010429c8b4690a308cc636437992ea250429289f906f226ac3e389c90d0a21424fccbd31305214602080b50afe06bc428880b101a20444fe885d103a0b740ae8c6700a627e25e9c0b50a4a2f4c292897b0a8225f402081af0afe02d408c880b101a204440789fd10ba20744f882dd118a057427485f500a6119463389f993f22bee1e18afa98e306e45e54c6f8f861f044d2428d851a27da636c22f178931ae35a897e98d310bc2744c6590b22224283401d816a0de400e8bd381c22f4c405804102292f4e070832513fa229c5d98aff112a0ebc5be85b30f6226121bcc0b50f861f044d2857f035e21440d1c4b5101e2f4a00ec0b50e9219c40208c65035e068c0d5897d0c1a12b400e8115101620444fe882915fe2df43c386a300ab0c0c388401d895a01043388055003a0f1c19e8b7d0f0e1a8c18182670e220bd641d88f280ab) (ReplayFast.packedGroup 6 0x15fc54640cf819e000c06a4a9786de383c6ae8c1303862a5c20e4e0f83a20c6c2124e0d8dfa18c2705c4c509ca14044f888a89c131a1c6be4e078a8e1d22702c7c11bf1380e31b88d91c03210435d4dff835a139444ec89d022537f61848b169bf70c241de883d162d37e62a3874c9bef35343844df583720c2402084b50d0a0464408880f105221bc462870f080a1e5c2f94cc98a0a33240894df38f8235f26f8c4cf0e6937be0fe8ded85020a14043804a9bd71d9c39a4de9835e044a6cfc4491b3d27fe5a189ff0809379e44488e29bcb1edc3d74de38b361f043c54de18f6e1d324cdc5391335377e41188c69bbb0c2435d4ddb9a9a101a6c4cd890f5937664fd82669baf186c3354b999732101a6eac73309e9374e4c3875d132937461ca838d0732054a6e7c821122537361dd8dcb835210026e4c4031b8f1c446a6c82910e12f0605a858b178235326e2c53d1455370e17582ed0f5d3706216868316de2a8431b4c49866a31226dfc33702960e3a6dec40510e636ee4648db9896a17ca6b7cbb31ade22526dbc3650e9936d62a085cd0a36148439584d7177a2ba41b4819b01f92f4621686110a6e1cf42248bd1151e226c4508a011046194c37d846a9b6735d4407886f14792b1e1978ac68fdb192434741818b660684303405982b605740c080590fda1fca6d8c18f01f936be41388569b5b13cc27a8dab8056110a6d4c8b3093e24726d3c035016604626a9c71f0f350d8e1b18c1306ae0d641288b1a8d5b1ab46a94da586620ccc0044da381be036c4fb4da1864e0ca43e64d9f8e7e19f46cf87230e422d0c6b785009b3f1cfc11b865711ca238c42d888916861c942804d9d8efa1d643ad88969b3714d4455889494bb29743c24d998f621cac28d4d63896a14dc02086b11ac610b438d862f022211d26cbc7991b2b293438346ed8dda1eba6c9c73f046e195436a8d0d068136465868d8f949e1c226c6c80f1189362e41487109b131b543294d819b021afc6c3c9f3122a1dfa6c2c7390b721e626c1c77f149e1c1a59ac6b11669360635f8cd09aff19ac33382ed04a535f62a087489af7139c44e81149af310b43418d778c5e1c842714d75816a06b45b34d73898e15dc6aa878098b31ef42a08c589ae31ae41818bb89adf222442c4d6d949a1c3a53eca7d0bd535ae4a083a312bd2a3e2958a8e9ad3208c4504a3d861228f2610c52b1841359e29a84bb036e2b226b1c5350d621a04020842d1ac532fe1e38325197e28ec5d94d658f7e1d2a6b1c57d096a35863be8475110a244a18cc3190849357e1b283df0f7e107a6aec3651826107a6adc535179935662be8a0c9aaf0c941e38b43147632ea59ac75d06122cd26aac913113e138a50dc3191435354e3098cd09aa30cac30a87fe9a9f0cb426487fe9a9b1d74512462b8c5628826a5c6130c5d2d4e1928b52878b0c9406e83c49a931c8432b4d47912218544fa437f86560dfa6a2c2f9077e0ffa6a1ca9113e210cc1078b749a830c945a14d3f878e1e6a69ec3c7070134ee26384e29a730c1c69bc1b5080d34d60d380dd022d34ce1ef83589a63161c35b877c9a1318546844949860a2522697c4d50e6934b601e81189a57229c2834d29868221441a14d27836a1f5a692cc15022d348e01a820f04d1348613481e904cd347e6818668848309041334c15982a099a1e2c3c50685347635986a50c5a225c3ec84c91a3702bc2734d198e121b543504d178b661e7268ac3b71721344e25686049a231b3c687c6c7090134361d787ae8fe3342c5e287f30b7a069c3f84d0b879e0f343f94d09840e18c2683c03b036a0462682c1e90481340e116820304c1322e3888c8b09761fca680c1b3080133fe130801104cd1b6e3e689f50fe61b6c4484cfd876e31fa67dc5710bdd121e243848509d133e616c870e99ef12cc2bd85ea891b139424684e699eb12142fa4cf385f20ecc1ff4cf18d961e3265cc5b912f520963b18187197105ee0bd817d0f3906fe41281be99df1d8c2de8cb899171c4438484b3191533b63b183c90dc21e6a00ec01d129533ae36a866899d3248c4138652906b1d8c39d83b1064a100443589fd10ba291c57f8341160e0df4673879d0f36036406e82d903da155c0a1823f106a206a232c70d08ca1c22673c3b71975007600e8982991f0c240dc8c8f080d32860d7857f096a3282672c8330481338e36e87370f3133862f987010f3d337e35286130c613356263857109c9331636c86a50e1132e61e5879c996f232441f4cb180d6019c1904ca5949a1c2200ec01d12f132761db8b86993712ec2f94c918b661412446c2af0556015c148888d0fd531ae1b28425083e0f745d64c15845a035c1af4b8b86ca1d2a570c53716ed2596662851e90630ebc1168c148d27111c36a8666863b0efc1e087d682232a44441401d99720074496883112e625dc4ba8c9b06ca257c3a6874b06061494338831d074e250405a811112f613142a680410d2626043438c6b12ca25fa349c4c50e7a11243498ae10e121c3c35184ad0f0e18243aa8cb716f92b8636a86dd130a2df45514111816a149427e8541022225f218ec3650e9619c43a6895f0f1e1e2c212841f0ece1dac170831d07ba336c047897f15c21774304854c95c308342a08cb112f92596106842d17162dea349c4490e7a23bc47988a7110a))) (q (q (ReplayFast.packedGroup 6 0x92c3458e870cd21454398835a9e8f088410c800896eb27c45488b749e8b1a2c3a785410a8a14f42928e2504963d1428a835b06ba1cc4198832f075e19a400489750daa1ea45a48021008a0a0460982f312fa25044c287631e8e06cc201886b10da291c4f8879b0e2e24b466089789e8f269c49989a10cfe32827a2c24b0d163a1c33587310c460d6c1ab800903360bbc022806c9e871e3c3c687431701294e52985ea814f0cbc30d86870cd62d74333824f0eea1a6434f8735197a18fc1ca80a7005a00226aec7570e721ac433f8ca50db21b843bf8e85121a12c425c8a47186a1e7265ac4490e7214b42dc8d5d0e361c8465a4dad899e14ec2cd8dac831b06345924f41808214e408c4f3f89861c7468b856c9e7b0b9c17582009e771b2c5314d2f8ee234ba355c7590d561dfa79cc4e70e4218ba6a3c4b50bd5184e3098d469e6f0db418d8313182601b479ac0f106b93cce07a853f14a13cc638f877e9e5f1bbc1f087ae956b0d9c55a4f2d86ce03c40994f2b826a063c0984f298b9a146a793c2d3059e19520e1c1d1038601b2708c55f0ac638443d64f2580ee01cc2f94f239a921402790c53d0e9d3c7e267853d09e91abe3ac86af0efd36d62a087bd1b6a3c6c78ec68b089d3c6e3de87489e331f5478bc8bb0b8d3c564648b8c964f0c6c189836f0f7e2b3420f8b270f621ecc3b78e250de53c4e3398eda9e230a04143802100953c3e3e381d508493c3646a8b0c955728244f8857d1556356a371c6e314dd3c2e2278eee9e132fd448d88a292230c3435b89108f9f1f3c05981be9e0f06dc18581170e2220a44084f05846608bc4fb4f039b1a045a780c7c71c0d3bfe0ce80fc9b5f1cfc070853108923bfc28387250e420d146d786569dff1cfc45888ad10b6209c1a287230cad3bf62e6851b0a421cac26b80fd03361ec277dc1b91df314d42be85ee9dd308dc7748c869def06e456f81171deb1f9c4934ef38e4a141a778c79d14f617ba777c4cf0a7a37145288e5b033a13d4776c55f0bb13bae355820713d53ba651d83469dcf1cfc070844918093296652879a9dcb099c53c83469dc70454770c0af016e1f3276fc57714dd31e63888c7908e9319e3de854718cd3b766d083449db7321c36e8ca49db3031c27d4ed7941220e276aca47190d3b4e2a48ece822318bc088846a9d5f1d6c5fb8eaf0f013b463c2872117512b46568879a9d9f1a343a74ecd8d161d3a765c1cf018e04ba764c57d0bd53b1e1b98ea49d8b1adc3c24cab997a32ac3344ec38a662f326e6c711176e2ee447d85730b021d6443a8dcc9d8327c427142618612098275fc6b10c6d3af6237825f0c6d3aee0d0841a9d731d5c3be8a4f15ed37361ff84071b9a0ee40dd8a6e9d6f1d5c35883090efe282c58b4eb58d0e1d3a73ec6dd1cf937ee1de8dfb0dba0c245404eb38f7e2812758c77d1d5f28244544e719ce217aa756c5bb0b6a29ba755c827114136262d98d8895731cb40ce8ab89883063c0c98c409cc707440e18c131cc53aa64118e789d4f0da4752c68d0e952ede5db87849d471ae43c24ea186d2389274fc6d50f453a7626585bf0e721b742248cb49d370efc1e08a6e9d3319ec36f870e9d2f28243c04e938d4e3a4a74ac2fd122229bc749c7590efd3a4637086d914dd2f5e262857d17ad295e52b87809d1f291c5fa4e8d88022d3408b4e8b803e00a41424e89896a19e457b4a15835e2852743c68b0cd90fd63d482ef07e935a66b484748ef311ec23e86230ef21cd250dc68d062a087c1448a1b0c8e008c0254e858d6219fc5dc4a5594aa1e12741c56f09e52b463588ad116193a0601f84b91cf231e43874e7f8dba0efc11a8e7d990e291432c4be78d622e9c5f38b0c9cf719e422486df1c4539e633c844908e539de4648c3109c539d607a8b7f0a421ccc3d583589ce71df452a85ea9ce31f7c2804ba58ce61cdc36e8ba498bf19cc62f4ba78e721b745d34e6f8eae2052736cbf514721422735cb0d077a2842734c7bf0e99310662083589ccf0cc4127835e9ccb379c2844e63975a1072730c4410d92127c72fc78d0e52190272ec61f0c86190436484409cb7147c28d819d013603f272cc79f149a386a72bcc870e36194a72ac701192e1d7c3cd449390de23144798921080a1e7c56f81a903761b8436c876114de322c64b84930bd538be42c8855111224847174e5394b617ca5f6c5210a3e2fb4399819f1885394630d847d0d8638a665e8e290c7d019603287eb00ad393e46088cd148e21d43cf86ff080939362028d4d0e19392e28a866a9adb0efc37082fd1ada1e7a67bc57b085233dc529ca5309c538fe3af8e3e9c9313142804e4788d6194c722ca011101390e1df82fd0809390626784f29c7f1d845374e3d8b7231bc50c842b08d538ee493887507fd2d1e2258b469c73140471bc7210ca538d631087349c67032427b80230261325e25d8c969c6303842978bb30e4a1412717c5050e3a2b7a716c7250e2e34a2715c66b03e635fa714c02d0881389e0d985f09c4b1a2c3a54e239c261c3a710c7ad0f5e16cc1d785f314b6101270fc5b30f59387636a8e1b896a1a143874e198d6a1c224b1cc7512c5385e0dc84069c2b06e42024e01896a1c4470088fa9c27236c3294e1187c21bca6aec65311c6237c44489210a021c746c24a8d8a7212d406ac0b5035e) (ReplayFast.packedGroup 6 0x1b7466350158b462df43c55013885a2a52808c0610589403e1b880d0a01b15f4274484d8d7e0834426500b80be0b22804c79d05b61e626bbc6bf085a35da45ac7751169401e14b82bea00b1ddc0a7838e988f1a6c6234c2589ae3092075c391100e03aa801c9d1077a2642747ce8f10d540061848e169fff010408b4ffd8b1613142948c3e927719b433387290c462a8c797825283a307445f981d3135624ec4e483091c2a21bc41d8ddc9ff7083462b86b5170b2e145bd4ff9875e0ec43d8877312e93fde5828b4297f30cd4311821717f1315e3418c569feb133c5158e5b033a3e4400180fc99d708b46754901829e24027f6cb7d0b261e1a783c03b1e0d37fe05a8dfe94370e8c50d4e8186163a026f7c0051bdd2a561068a94920b10e44824fbd807a3ef27cec5331f3938463b88e109beb14e46fa4d638cfe358a773c68b1dcd29862678a60986315f43ab8781121a149c45384c50e7216e4489889f09c6245c4648c30892716e42494e95861a3a52783c4bb1e0d32363428c8c966f19f459b4a1b86de286a73fc7371cfd3a063428e809bdf07dc6f74ca18a6e328254ac6851529241601389049fd31cf47f64fbd8a723fa279fc7171e7d39962988e649f3b19fc7ce4fa58e723e92730ce610889384623f8e109cc70e8c73149db8e82276a718c7411c61278639f89e09cf71cf473d4cf78a6633da71bc73d1c6d3d263978fbc86370d8418d40d58a6e03525ebc52717ad39760028e5c9d3b1d8474e4bd18cf22f42483c367120d22de1cc88b692070cd44814ee786d23d2274cc2fb1d312e9e3398ba6988314a477343f187e231026b9c75b1ae5314e18b8c52970719d45c14ff386d23b327aec73b1eb914561b485149d670dc4759490b8ede242a558c62115613fc60fc825484c319ec13047279766216c3934dff8b1637fa59bcb37193e11ca7f7c611098a1124294842d0cae3aae75584e69fdb14a422484c50c2219d42168633119e235c45388870fc6141c23884e701ae00c405581309fd73b044414fe9896e06dc23989999332045a026c08500993f9e14d8392950f1a345434fe58d8e1e226f4c0e10a5e37a27f1c4b50cf211aa7efc2371fbd3f862cc84809f571ae47d54fdf8cfa36ba7eecfaf12f53f6e7d789bc9fb30ea4363878e9faf19e42248e3680f701ec03c870c9c6f229c5008e370a0d3f561258dd69fa710b42734fd187a60cbc1ab4fcf8ade17aa6cacd950f3d314e10e8c529f9b032c7e5c0c30011375e3448dd69f931da436187889c7b19fc25a85390eae1ac43be8e731226245448b85bd110a20a446487070bea1b6437081b71c793f1e3ab86b10b0215cc7488d969f8b1ae44e7422b87a61db411542a5854a0b0a714c61b0cce2d7423e86991c51310e6098c4300d93f0e197824907ca0d5a7e0c0cb00113efe6dd88d69f7b13cc27a802b013600226b4cd6909c53eee2dc8db89b171a8c6c5422b87360cbc1158bd506b13ee61d385ab0f1d3ede3e18a97874e2a5a7dacdc512ca11ec2af8fb39e3e36ac2794fb1883a107c18981c29f5f19e436e8cb496e702d45b94fad8c46091c3344bb5800e2ed27d5ca090f0932be33a8611195d3d267a4874e9f5312dc0dd85f48fbf1f7c2844baf8cea18445d74fa7885610c44f54fa58b722b7c38e85009f4727c45b94fa18ee60fa43d746978dae0a4434b4f9f884a10741f081c29f3b10b425a8d6916dd3e6e44488d69b9306e425a8dc89f33142470fc6d51c3d399639f844901c239943294f97866603fa7c7c539096a3e3a6bbc7831226227c4698d769f2b1c4c3bf4e139c261c1a52ac58503662952604c9f11412302245ec14b11793e0e58f843d1f0618747c9c5a70b2a120246ac8d50f093e4627b84f5093e110a7c7c1af0b0a295652a85f4863f2f5447b428585020a1418f4f8d84920fbc1ab4f8b8e7a1c6c38e86571f13379c2834f87806239e26c3c6b11b0e3d92010c28100420a1a7c2c24b0cda19ac3778f44976b0cc45da4b5786622d5a7c1cb1f01963e0639784f89a93352428348db91b61c227b5ca7513053d5e35c8b0c97ab02847ab43f5849619a41ab835b03360fd218dc32f07a60e641ac8357049209147b58315063601b445b819517aa0a827bfc7370dba1ac43398f130e120ebc4778357140208b47ad4a4f8d6215f43848a4f0ef93df636582a09ef708841444f138eae1ac47894f798eba25d27bbc6731eeb1ac46c84f73816a162c61f4f7193460c144b44f6f93420c144b34f6d934e0c144b64f0d8d623c347b24f6b8732070c20d4f6988360bc40e14f678f6e1d2a7b2c6b11ec7184433986309ebf1ac43ab8f5e9ec31cdc62f4f5f8efa1cdc36e890d14023d6a7aec325078e0d227adc6110ce619527acc1b91e813d5e0ca80fe94c314ec5304f558b961dc43d84f538662093c1ad4f51809a04ca300c6011e9f04bc00f81329e9b19842274f4b8b1630825c4c331001108a6001800704510a16140808705091456125868b0a2a2e241ab873119092e263458b8904960bbc6428f459c4a092c7a54b89849611347434b158b0a295a052c33306ae0bbc3d4835b014a3d2c58a86f48a2b092c28a8b0386662e2228ac68b0e9e3d24712824b1e8a0a141438b0304963d2c335851506b60d74198832f082200241fa821d00ce0c7a7a5c7310c420d5c3d486f49e93)) (q (ReplayFast.packedGroup 6 0x24b44bc897d085a266a4d5c36b1689268e672831c91a31a045c888d110d9090e0028ae7073a018412189029313091c5fc493397f60c5c56e492f858a0afc35182030c6117762ee898491271db453245dd8eae321c76d891f06122a447b289a68827255c4ad895d1e1a25620b3c95712ba3c4c4ac404b85320e7419a804b0a8e059c397872b071a0e4c12181970826085c5fd83171e7a01b2209c39d000a2b9c14c83350096151c0b3872b071a090c474872f0b3a333449788930bba104a474c21b0c7a0b1a449c59d0a8e1ef41f583e90e9a27940bb80c707b20dd22eec33505320e341c981970bba224c54d82e10c0a023c036489385320cd416282bf03e60af2209c5470d1e380c78d8f0112ee104c4a9895712b625745f3895888270ebc184841313a627544e68d5d137d104e184898512fe3c4c4c141d18eae321a025cccd125e0cd414c800515ce0e7402580c70a92059c397872b071a0e4c121819703a2021c16282bf0d4618f410181f31126040c4748aed07b22fcc0e685a7025a12040188413120e26944d18989129e26a429684b508922cda483c8ed12fe25cc4a58b3b130123a62a482bd0d1e1d243a783710f91224e50388e707a61f22043c19715360b840368087025a04d41a6810283a3090c14c839d17f6241c18b8aed0fc1012e1ce800515ce012c4818c490e52224c19a8ccd05320e2c5ea872b0292059c0e880610ee61d544978977126623a44d5489384361b3444949ab935626b44eb8a8513a126b64d69003077a2654542c4b51d0926b61ff886b10da291c5048adf138239bc4de49ab9396263c1de8a8491d30d64733835f06d207cc16386a30c7a23a4055897d1356275c58889c09357380c60188fb11e21f9c5048b0d1ffd24ce025839d18920a641c5872b02ce00145738903029207444bb806105e62fec476c309129507465d688ed02be10843a2841a809724bc14c839d0486012c1798a9b05c20c444d6819700da0c5c0e882c70406086c81a89a5126626ac4d3894f0d6219fc7005035873a090c14c81d1058e080c0258a9b135a065c170806d062e0bcc1d783ff10de20ec819c92d0d76252a818c8e909013ffe4ae8f59127939b63ab8ade950b272c4e489c51aba26ea0e8c00515ce18f4351804b04862a6c4d6819705c201b418b829906220bcc1d781d1150a25f20e8c1d113493336267853d02cd2a161ff8871105212d4542871083a30744542c6850cfe255a4d6c299000a2b9c1ce8173116a169c240463d8d8a40c20e8c4b50e2223ec43a83ff12ed012e12183af066a0a640028ae7073a012c33881d1009e0b1415f86a30c7a07cc0fb868f082612042d384a1135a12740348067012206840e18a8507261cd415e815f099e0fa427d844d0cde1b5473689bb12a6268c25a8ccc9cdb14940d0894b12fa12d438388fb0fce3334499898901c23ffa666c3091c992a1619a872b0ee6059c27c83f70a7a1d1c666835a935b0f5c57682bd070e05cc0c881e2857b1cd458582bc9273113433744138eea1a6439a82bd8cde133c226424385320014573839d066a018402e848107ae2bb431288b50eea065c44c83f71e7a0bbc15e86a083a30a640028ae7073a0cd410b8bfb150a01842408625116a3cf4209404b85320014573839d03a2085c5fd8a8500c2012c2408243116a104e0cb806c83a30ebc4978299000a0e74027841311ce0f9c1e983e500da017454282c5040607cc10d81f70f921d2429e844d0cd6407470181d1093a02440d089ad127227244eb8b119f5e274a4d6c9ad1381074614c8a850436080c02e800515ce0e7424084bf116a02440d0816302be074449c89ad937a26fc78689c2927324e44c089ad13962f9c4e249ad86121014435886d148e2a445888f6513a124e64d289ad1f5e26a2209c005009e24bc14c839d08260dd42068e6c925f0014573839d0eda16a4688878c88271d2c790844d000a013c1d78299073a104c3e48aed00ba2a14162820303e6086c0fb86a30cd6380c4a5892f131a26f44df9037134524be497898f2066271a497c92f127240d44d4503786122cea497d033131224bc81ac3091b9140ce7ef892c88270e742098e6d87ae017404882c5093a12fa494c95512a6256c4a68959125216e422480e11cd940c63668480a03b25544a9901d12b140be3ba8734a05b321c4c047e185c21f82701ce030d0219ec4e64e0392ae19cc4ac47e186220fda0b3c299000a2b9c1ce83351c06059c10d861f1e7a1f8421b84810d8a22d41638197142d1f8630f821b09e619142d386c50901059e7018299000a2b9c1ce8f910fc213cc2d38167116a12023f0c299073a0cd400284430942127c25187e1058a07dc54d8173070e1cd2701c299000a2b9c1ce8c4912060e2c3b68da90b4e01840a480c709e6109c25084370fc20b14101821705e62eb4701898312961a14496902d10723772816ca911d7e25fa701c9331356269c4a786830d62380a126c1f303f2093454288b6a057151422650298f6e1d9c813c789094a1e2a812c9ad0f7a2692811c9970f7a263a810c9851e3625f280fc03f17b140767d7895ca03705c40ba808300c5302e1e38c0a94db11f45364ae7873a053c3bb88af15cd350e05b8d42855302bc154501986160bec63746fb8df61b842fa85eb036e31ba470c3d911c1405e1ea838a998f) (ReplayFast.packedGroup 6 0xafc101841282cf0bcc0b341d18f520e740028ae70532090c47481d111a22604184897f12e60b844c283bd1e250b861ce800515ce0a6412188e903a2260419a87a911a225fc4b98237009625e40bc8203058e1274252825b057e32c43b9838d07260ebc54d8177068e25f42be843283a30e740028ae70532090c47487a912ee0c243f041798f520e740028ae70532090c4748481120618943ba8179058e0b14350820305e60b840e883870dee239c3f0c97f130225cc3588b3a870f05e414c839d000a2b9c24088b5029209343f041d185320e740028ae7090222d40a482431266252a0bcc39d04860a640028ae7090222d40a4893312060ebc3d488e9066a05e40e88957129e0c4447081f7057e25744ac8203070d07461ce8243053200145738481116a05244998179120e23440e84907873a00145738299048623a4701868103ee269a468c39d04060afc188897683a305e44bb800515ce1a8c1ce82430532240c1d787a9009623a419a88e103ee074238cc993132e0e1e7b287571daa233a0e8c97f03a23d8c31b842d136907464678a47130207444c24179800a2b9c240839d04860a6445a8149126605e44a5425793fa0c820bcc7a9000a2b9c240839d04860a6445a81491266240c1d7862511d20cd41848179070e080479e825711ce15464c0897f1e26261215dc3f90bba0aea1c3c39d04860a640028ae7090222d40a4893311d205e470187a907f21a8c48183af04060aec2ee88e7120d0aee46889cc82f30014573839d12060ebc039c179066a0a641ce8773071a2bb41218445000a2b9c3d48623057601cc15f820107260fb4025822d011e022c4bc8387086725e435883090d0210cc4be8533096a1c4447889f1152235e2219c7bd068e05dc25284810d321eb42fb85cd12f6021c3a0892d008203847724347800a001c5968346870f0014003856f0afa05dc4be834781a2152c484433f8d02083c2198ebe86430d1c38c833e857709344b94179888a07dc4c4862304860a641ce833502f201cc0bdc2bf04020b7c1904179800a0e7457382990486012c3d48445049a07dc19a806900ce0fdc62489030eaa120c1c3806f0c460aec100822d12e61ac4184868102f2214c42b89fd10aa2824414886b12421df43848405130a331439d86e10f3a05ec2a88a6e82f325e40bc873b130905e6358868106820d1c0bc8984830f210413341798612329437081791d221fcc3fc85771b42367476b8cfe82f305e40c38e8f080911161ce800515ce0a6412188e912fd0f561218299073a0b1c0f98444870f0afc039c1f303ee01ca126c39d05320cd4311824f040207dc4c4800515ce090c474897f00e6252a0fbc98912960cd414c8243073a001457388e90096262418881f7049a188c00387c71e1e278c1b883d701a205dc0b6856f070e1a1402780910e6a12b4261897f12f224b40208537085a35a20fbc39d05320cd447087a903ee1d5c4c241f7849a012c0028299073a090c1888ae70f521dec1ea8177015605cc19a82c50d46188c0fb83870e6a130c4bc897d0afa1df4489889f1d8524be25f80908b5b12d438344ab8afa25e21eac4a70b5909361ce800515ce0a641888989048623a4025824d066a23843d481d5039e070c1ea82f11892240c36a8755090625f44a582bf04060b1435184ab126e24f449a86810afa293c3be890d1226291c4698cdf125e406438a8798895725fc6b1897883ef00140038177201e106a039c24300961ea410181f7042e0e740028ae70532111415d84ab0d461dec19a800700e61dcc1c683af07d62bb45fc89a101a205dc4f289ad12ed26861d78203039a05dc0558aa918b223444d089a50afa3702554c00715512fe625385ad09021ef434c8bf880e71a044bb897911da25cc4c287570e760ef45bd8ca5119e236446986e10db2291c43a884112262fd420282690efa34c40be855100e629ba255c6a3066a3114340897712f223b45bd88d911a621044798ddd0e1224b436a89ab12711116025839d000a2b9c14c824311d2085c0fb82030f520b1417983110956239c358868112f226143ab8ccd05c20c84047844499cb1ce44bd444592f21ac4002844516f61204469877511e63462666c2f3042e080c19a835706d62e1481947e18532090c1ce82c5000a2b9c240890312161f82554c4d917e112ae34087a90d620a64121839d058a0bcc324804b000a2b9c4748203066a25cc66687910ee6242c1c68481075e2bb4241808f088a1c7c389871b0eb61d64318888f119e234c47589fd11e60d0438482330dcd11164bc86b1088a12ac5bd856f1551333614c8243073a0b14188821719620bcc025800515ce07dc10187a90fc2261462489030eae1dd417186690d62120c338897712f226144b983bd0e762dec65288cf11b2234c52388751082244c5fa840504d21df40be855100e63a42622c3651fa12fe63d6866f0b9a11323d4c00515ce1ea4688898297cf12940b94ba58e461c541a047a98f52260a59bca01148e2e94671844718892c463ba87730de92b765ff879c85c70b8c37a47a98532090c1ce82c5062225dc1ce876d0f1a0e7414c8243058a0c443b682c7042e0cd41c682e10726065c1d781f703e6012c0028ae711d2001c2d185ab09021a843c487a907ee1cd426c89ab15ba24dc4d989c51926255a56ec94b135b)))) (q (q (q (ReplayFast.packedGroup 6 0x15bc58049cb939640924eacb1113a92c6630d821f0c85272e3e387bf13952c4639e89c296172f541c7425387c207cc1294b018d462aca579c3051c2d2b9e1a5866a93c7010413349cd939a278a554c59b126d2a4e2b784fa85eb0bd41334a038372394c20049cd8e7e27324f1c9930e8226fa4e6c73d131927162678ff50a3d18ee31d8786935b043423649a99dfe146a4d3c3a90b521e3449e84f30d9e110a4d2c71317c126863b9833517e1265e0b681770aca05524c4c6cd12d110e6065843909f525a6111843b0c8d257661d848092af109c27d49338d1224ca449c3a11125253e0898bff1b7124f6279802b09e924de27984f5156e36aa49ac9f30c5d24be12583691dce1a2c1978fc31e8a24ba499c61b1e8e2d246f6490189aa2402497ce4b06b5242638a86b50d023342483c53d0f921d22481c6871c5123a63e48a7e91cf1e5464648e1880e234678a8872916f1db43c648b5876e1002416c32f06b51f86345837314b11d162dc8e2e8e330da43a746f797062a4c38346f18f822ef214fc29f08091bae3e0874c8bbb20cc18e456188923f8a2a8c1bb061a101a287c4b50cf215f475c450d8a8a3b3a000c001105a084a255c3050d723642253c4490a0111161d78b1888671f2475344139e0a0d121f3c6b90efd0f5e11b8c5e87ab0c941a0438787521e321a3c42d0d62138c15dcb010ef907e60fc8252853f3534387429d845a376214cc0ed06b50a160dd87f884fb08dc190427b843a402a13bc325181509c65488b82843318442248a03170507fe04a834483ef00c47678525022e035c13841d186d20a020bdcb1702d3282c5864129865203641a24081807a11d2031c98300c625dc1b787c302cd018e4c1812902d21e441fc876d07420cd4031878d0b560744312829f0d4202041c641518c3e0542031c76d0742018c0b2c7c10b461e2a040c2ef0ded018e1fc81ff03a201cc35186c300c605ec4bf406387f207fc0e886c3053e0e8445a8149066a1db41c686250e6a11fc0398791000a001c2d484cf14ca07dc031808102c2059403483f706d209145358549026907de351807303ed07fe039879107421db419a847b204e16ac3e0878d0d461b2425484a103ee1cd40ff838d07262c2410c84f30e8a1d0c2a48dee84330ebc1fc844f02f63db44e689c5043219e46e4851b0a8a24da0fbc1f70f220fe412184cf02f63db44e686dd0cf21c2447d887507fe0ebc5ab900282f70fe44c086730dba09dc1828f6f1706234c479817b12d509de339870911e22a445c1897884e719fc25a8af2849b3ebc4b441f78f220da41b9874503ee133c121c9811fba25f210cc9cd1fb627120fbc005000e034426c8175161228fc227852083a301cc1d0876d066a00140038481029e165c1c9878d203607e414e81ff0da60744519837301a105a64c1876d066a01cc0fb816913a2187c10c868d0c821b243618481146639720b4c76d07420cd400387b72052224c3c4878b0b46165c2408625053e311c34c88b50e6a2bb43d6816302d2136428687490e9a09ec13e892e83ef18a44c183a10eda0cd400389850f6e40a444987890f161b4c2cb8625188e1a6439a81f70f5a1364286874904e61d320fbc9830c521db419a87350742001c4c287b7205207dc44987890f162cbc369859704021a6426c82770f5a14343a441f78eda0cd439a83a10f6e40a4576878b165e1d2c2d18393040209e413a816302d224ba0e8c2190d1a0a120bdc4b515ed059e1cc8e0f07ae3ec20a8c219149504a631182470d1619a40b3817b06d2260c3118335000a1db41d0873502521edc81486e90f162cbc0a8848082530e843b68335025105ee0b38623048e1a2c3358669066a001c4c1876d07421d3c39a8e252056143c3db8a6b02532c2c09441798a8211320b3c36f0c46091c345866b0cd20cd46b2874f2056059c28787350eea2c4417180691e21059e3118247190904a631183350e561e342b085ab09020a7c45a86a10dd60e340a483f680e704744c4894b023a09340fb839d088a0f544b9897700e60ebc1de8c490ee6261208ec7a9073a0a640b388e704860f9c08e800515ce23a449982bb05320e740028ae7048623a40b388e707ce24cc0bc811d009611f4378812903a20ebc6248729066a001c10182c702f61294045817701a20dac630811f0d1e1d3a15dce0305e625fc4c089850d62331c7b1411d873a0a64121817902ce0f9c0e883af08fa239c378812912661ea43bd804b000a2b9c4748335057e129c10181f308260d5c1af82f1023a05dc0d089e512ee0a6416286a306122974255897c823b0014003811d01a107461ce82430532059c1f3893311ce05e423e87a9000a2b9c47486f102520aec0e882e18d6225fa15dc39d04060afc179855083a3380c3bd841305760742094c3d3025107462ee89a882cf05e423e87a9073a00145738299048623a419a81670622238416282bf0d46080c3788129075e074438c899083a325fc4c089850dba3d8c39f875718fa233a094c299073a090c18882bf03e605e4162849d094e012c00280071ed20bc445b81c3012205dc09480d082cf05e41ce8299048607440b382e115360d1c10b8933058e05245f3434783a2252a170cbfb1295059e0e887a90ef60e740028ae70532090c4748c4907161dcc0a48933129e25344ae83bd02ce) (ReplayFast.packedGroup 6 0x2f6e2a48bda99a7009c2214bdb92fa252c04289770a8a14944b98bdb12f625e41de8e77130507ce34381f297b725cc815854512f20ef45ed83a112ea25ec669892710ea31fc7fb4bdb8ef60ef44bd85b9098a14946cf8f4313012dbe19b80ef17b5201619b8bda817710b44f884df16de138c103820f09921f4c40280ba9af315bc6bc4997829e265a7fbc3a912bd39de2dc857d1cee39b249ac8a10e3624d20f9c61b1afe19ac00281f30ab501e603c90469fd3200c05d4f2586820d0c0718f049c071b54116866c9bdf27f45238ff6930f0ef41db898697b7135c7ff4af99f2200b427b4085810a261255acfe913a1021681280851fe625f4042902520ae0d9c701496f9e3a1d3a49cc6d5127122663448f4715691a860638bda849b09344b74085810a25f2222c527149102164bb8445140e1f244a59025088a22641b58a590ce2415c75a897b11da25fc2dc852d096a02141f28925124623244148db90e2206cc35186b512822a144af408586d6296425a889912f614b475a897f0ce21db40428941036636e446388291ca61c4436a86a30d6a257c1cf88b70b26169424086210d4102161d0836b065e1db406385a91daa2be427a8ad7116e021426884a1057a0d4c623848097e70e7c4af4a85818e412a44cc36b1bb24122416c30915091116812844506d62f7a222c94b204a0dac82a8eb50e9e19c42228e5d105a25d41db897911da25fc4bd83e5098a10b424984b50b72249c4928e77110a234c6b68cf71cb221d4464857108ea1a542028f2517e520b61b58e5d1d6a25e44bf897b098a10b480984b50b72294c4af857f073e22644a0444586d6409407a8def20a641447a68f4f06ba0d6c41683af0e6625d428e87630b661e7449388750889415682a90579fba260282ac44f20a70dac07a8beca0a303d47a98008a09f1b543cf43e592ea334c4bd4085865e04c409783e5010a01b2826c0f5026204bc0428a98a09716a41d4891d0f19412607a844f14a1411e03e85f299f716dc67d5045884e3f8a722ce4508e1410e18b806ca08323bc3844eab898a10b47558ba6a07f25ec4bc89410b7240fa787c0470011345e02481cd025507060e08f0e958b2b141ae479389861c7468b85228cab1c6c3c98654a07f11240d9857f11563922812c97d204a26144c085451fb93b6e3b68edaa07b3ebc4a1501b8a9226ba807d01b19cd3fc6197838d06ae201e1728ff08d430a6c35040e7900e039a1f2c3e506ba0b941c649978b2e05c20b6c997032e05b258ac1b31629326e1d48b2c836306c464d4cf1873e33c26e5c3c11b9539262dc8e4889d7164c2d284eb201d137e2168a9113e2137c5b7503b835217ba81cc76d0f1140967009024a06f19ac336862105c538061b3824b20561a2c70050258a4a15141b58549204a25f44bb898512f625e44a085b9036615fc2f788c1119a229c52388750f42334c06b8975065e0d641d7903591da100a7fec7571ff940962a4902b204a25f44c2894b12f625e461889830752257c481901312fd40964c2897d0a9240ac4bb897b12f216e42628c311e8725e44a58525130623b448184b50d0a25fc216901314a6257c2b78f430d461b3c363871115aa23c43c58a910e8618bc3078b5c9d8310b47604e77898a247c49289f1111239da80dc92710ea34525f9c1a914dd22663b6832f00e6226475c805d039a2fcc0b685970b56052c26c900fa006120275cc0bf1d71246e680891b19a5400e3b48e349d1f188c7474def81f237bc58148e78372252c47688e719252fe60038bf899cb33944c24fff829602a25a4c73104962d246d242c98d9e0b227fac0c5008607340964e2f86ce092c7178da506b53f6e1b3824b06b92c4e21e8b129edf02ac61f4f6d84963cda616c76f18590a1e1258f37050d3da63b885d30f693d9611186449ec700c4055812a9e8b075c0e3806c9e530dc43a64f1b8ee2174c3d64f15910611aa55dc21f15753c4e29f8ae497531ac45d44f1187720bf41ff450d86e61432787c1cd00d9323638b8713122a2284646877c9e030a6c4854eff8b2a2c8276dc39f0f113b6636a8e529bcb1d9c6f24ed58b523b62761c6cb0c893ae6062800898ab31543864e8f849e19aa73acc0d183d2afe1228abe9ccf088402d802e9cc715141b58e750e993976299852d135d323627186a31919363e6c7877e9ca70c2470d4e4b86e63b325d4c67f175138ce39b873b13252fae5f5873b0e722632717c04706ce092c1ae835b1b3a3a2c54d812a96931a245a44e29808e3d3c0988a9b005209fa707c5451fe5380e07a8bed1e3a1c62700c66b0cda1cc41ab82ef1e89376607a8dd91e4137be3308bec9bb3133c7998e330cc236944d549d593aa1cdc39c89be934f133c4d34dc98b5622da6e0c7670f721eb26d5c6e90c4219ba6cec24b004236926b2ce5b09ed358e5908d198ede23fa668c3e9065e0d7a666c3a1071d331e26b873498d71dbc6354cb18a762c847204c8d884e2af263ec59f18f932162d28c7d8d922aca635c6e915451eee3dd8ad298c3187c39a4437886e1b3432344398b4e10e256cc32f15b1302e3dc87670b9a133c29d859b14c2147449e878b0c0e026c0b580cc97f7026c0664bf9849e29aa5f8c773065e1cd25f3c2030c892f862a08f2896771c4c40a4b2f9cc631aa596cb7d14c92c462cb84809603)) (q (ReplayFast.packedGroup 6 0x1a94359895f0b0606c44ba80090ec60c9467381e7123e24945488d4f0ffe221c31984c708ea225c00887d88b070af43bd87a9001206c610e81b088ef0ef42a2902b12f611dc3aa8adf124a2224724844913021a2c5c0447792f613142dc9057096a1a2c481897f19ee10b433f8a531ada15bc2b8878d0d46365436a86d90cce225c30782851f7e18ba21cc86b13b10fde7308646872719fc31743078b7a40ea169c4050bea0b4c72a42eb9a022502164c3a1132d0b1e1b98ece84e71ad41828273133d0af61b984d701de1d3c78e851e839b091c33541b187520dcc7678047018a017c7958135005e0734036830f059210fa0cbc30f200d00b6016897c82c70ef40b18f42817724944918889104e01fa043cf1f089e371428f819d1dd900b60168976810b0cdc39a407f8a5a19f42248f2280a316e42968d46805b00b44a5404b921a1e02016c051005a02144b983bd130628444a0402d80a202144b983bd032e260c016886b148e39b44bd402d8362014404280bb12e60ef40cb89830eae055c63f802d12ea33cc1ff8dcb060e0c941de897b07ca16e43f989270376205c421885b10ca08bc57f837b06fa038c03f402d8eae25ec4af8e6d123e2824025839d018e021c27a84f70ade169c2ca8f930efa1dd414d86a31cee002402f802d058d021e025839d018e1ccc39584d109a60304004843900be120414d8393010e279c15f86a3005a2a4c3be4197810a06c405d805112e60ef406384cf1e3e169c2ca8481130637f443589fd148e2ffc072cbf5130216cc3108323149e1cd4192877512e90306025839d0e661cac26884d300120e3421c829b090101fe0a18477052901464a580c1017606c4042805112ea261c03f897b1236250203fc9750d4213441f2892710ea33f44af8d11150901464bd89730b720ef40cb8c8b128221ac4388873036627f452388c9160a2b7c3cf834106861d7c3b086e1061208bc07180e5192e17c42c18e91112227d4028807e832f25cc3b686a11daa16a41d08ae50e5e1ccc268878d19b612847a186d31302311c34d8393032e0fdc17582bc99af12843694ae58d422a142688d10818302ec0d88ae5099e02144b98941077a06cc645886b10e627f45238bff1192260425a8cd71e3e24f4060800917c625d456ec76315ba2bfa66bc4cf0ade164c2d285f1090216cc191900297ff27f46f78bff04f9322e4a081b320692f8e3118ac1866a290a527c9fd148e0d0c5ff8bf4942306cc2c28a10945b209c32c40bb817625da43dc67f085a3fac23546f59d2238fc3cd40bb8176252a32ac79f0f3a1d8474845e997c6233205dc0bb1b7a25e40d9857f077a23b42f3c405092721cc171c8c905c314cc5c641e5861214cc70d8cc31719058e32a81e50e3e2d0a05dc94112f202ec6de8163036216f42db83bd06121f244c187570afa079405f897f0d021ac4527877d0dc224544148c8a83cb1b7433d8c870caa29144f041638176058c6de41bb8ec609dc51d879c82c70ef40d88f430f92260c4c087570afa2fd448f8a0914fe0b843be40bf94fe260205dc9791b7a06c424980bf0b7225ec4ba8325077a1d8c64083090b7a16dc0b180bb10ae27f442a882910d62484202879b037617a436c897f14de1a0466b40bb877a041457f80d70b6614842238685061225fc29984b5085a11ac445888310ea02ec2f2840482c725d46ab83090b660ef40b1885713fa21ac20285e70bd237220b1c9750ec60ef456081630daa28b463f41639fee25d457f80d70a3a13542908ac1089e1974728848105c61bd466d895f00c20ba416240bf892616e42de85b31b7a0ef40d8810511da362c4bf8681017e214c4fe886b080a14cc2f280ba817f25fc340897b017e23b41de832303ca14cc809842d12be01cc004800b00be058c06b832106860ca46d08f0510f606ec01f844b080a2e3c2384163818a10b425a85330d020e8408285211fea111c0b1846b02ee220c2b780ba9b1716e44bd88ed0b660ef46c5885713fa21ac20285e70bd219546e4c9810d0e396232ac8551242215c41382370cf619546434d8b87421db41de832303ca260430d86870e6a394426a848119b637220f2c3bd0c922d0c0f2871f11be2ce6490902c95832bfc13b80d7045a148428e844f0e5e2ce20b1c76d07420684560840502c621c46c5878c9cb31a1464444939b7a0ef404288ed1e862604792897b0a4e13147d2897f0d02124c42a8a3713ba0ef45ed84b5085a396467b81bb14a615c47484fa5889a07ca792c4fd061214cc7924f43877a1b743cf89271246216c41381e49e4b0ef43428bdb096a39640d481bb1ada1b7436c8a190ff212d46568d471182231452388850f3a11ac2148e3e9cef0cdc0a58fe7090136f6042897298bb08dc62e4cb9846e09da600cd53068111162dc844480ff00cc03f432386461ccc600834296df0b641a0407780ee17d205fc0bf16dd06c62a481b0990708dc5d74bdb861236f20d8c97d036225da2f7cde70cad06c64a58bdb010a40ac2a28525128206c4229c3bd12e506c62f781b3197226bc2dc8d9f136a07cc4d98683190621ac436887313fa229c5238a911192277456f8fa5160a06c42f98f250e36114c1078632990706cc6414cb99a0221cc4648cb9149117be0d9898b131a15fc2dc85ef119a21d4641428583520a12508ca110fed) (ReplayFast.packedGroup 6 0xb4a0f1c79107f200b4008892d04be260c0508153010206544a0876d057207942b788b70d8e078c24041e584be1e441fc8983005a004449680a10372124c451892c832b14d40dc80b50afe0fdc3e588c30bd20c1a0a9c79107f2097c4c18011125a00b464980a1925a0ebc1db83bd12ea25cc19781e512960da41ac80d701420e841cf894102a6257a050c3bd12e6252c1b483b712ea0cbc1d783570496260436e835916ae3f0c3b683c1077e24b40dc838f071a0654036806f063a1fe425a867910560284153830505421c3c34888f9195a0b8a050c94b06d212d45ab832f06b21db41c780a10012002c4af82150ebe03544a041e5876e25d41e083bf077a14d40dc81e507420e7c4a0895f016a15fc40e820b05fe081426f89310226025c6d180ea83cb0ef44b983b712ea0cbc3b683af0a6a06e41c7813708ee0bfc106897f0ec225040a78cdb116e15bc0f24761837202d42bf84de88ef0ebc1db8975077a25cc4af875f128202d46fa40778a6a06e403b43078a6a06e44ae8ef10b6e284446088c3148e27c43cd876109d1097e3c883f90afa1d5c008892d037214d412f8ef10b6e16f43bd830684bf1e441fc83bd12e60f041df8477002224b4016836904be252a0f2c2e1096a079446386dd1b9111de3c883f90afa1d5c008892d037214d423b8ef10b6e16f43bd83f90f22004449681b912362e3223bc79107f20edc4ba83bd12e60cbc1d78357005a004449689e71296092c4c0822d0afa11dc7af897e88ef1dec3c883f908ed279e1de83c1077e097a4b1c7290c363fc212fc535037215f461887f71232244c43a87e7113e34e470b82a904be03ac08b402d8f220fe426d802d12c525be51c8b04806b02dc01a4963930615f40088963075e0ef41db897312ea0cbc3e4896f06d23a9c1ab897f045a092c7af898092df260c2be892d037225ba4b1c9830afa1d5c008892d037214d477885b70b7a0c1e183891b93061d5c46688c310ea28241ff89110ef90c1e4c1892d0afa2842169c30705a5121e2d5891a80ef01dc43988c90372121a03bc86f10e6203c46480770231257618684bb172a10123fec2930ff920d63b18ef10b6e12cc31147cb8b7a0c1c77888c30bd327c45e344878a6a17d467d886b10da291c4f88535178e121c31145899b4234a226fc4071512056a175c78b0eda258a139c68309bd00b64ae897d13ce252c0168081075e0ef41db897312ea0da419783a1073e0d644a0895f01ae054e05a830516f22d3470b4081837202044a085e907ed02064a581b902ae0e847fb89750ec60c145798835195221ac4b98981148e1e6c2c483e4805b279c4a5897d12ba004404083af077a0edc4b9897506d20cbc3b6838d06b23f0c5ab838f032a02845848bd5096a00b44a081530f96035423f88b71efa25fa016c75f005a257c139897e810325f44ae808112820fdc466887505d5240634686cb185d0fde2bf8a10810325f44ae89e7129606e41fb856f0af615c404088c1119a230c5238875152210147218305061a1bd44af86230b7a018c38d8e4f0f3e38344bf408192fa25744f3894b07ee15c42bd856f037214d425a8db90b6616f42dc897b10ca25fc33f842d04e6257c48089750ec62a14435886f148e22140408622950b1014721869b061a29bc48f8a9119bd24063b688b712020ae4687486592fa16e44bd85b302ae252c0dc868d005a25d4031895f060a20d4654897313020da41fa8ea080c7087c432402d8d1a1dec031890100590fde0dc8535142223344618875080a0bcc182895f150a0fdc365821f20152a164bf867f09bd28460dc8535171900b63b68cdb0f1a16ac240861d005a002419b8cc68d371014186869a9203165c48049e792ba265e647897c903b02d4406880f103a27c4437815d09d2101c2008d451a72005c24882ff00b125be4769033196e0b824aec01112590fd630d8b4907e9246e364878c90cb1a343658e5e90871db456d46238f36188c3ce4035806a04623d4c3b712e91d862148e908ebf1db415c832f199a053c4ae44b38af612cc2fa46a18d16092c0e846559d221bd432a82fd0bc6393234dce43080a1bd42de8ce08c4716f474845898daa3b9a2c1c5bd1b710b26435886d148e27c479f8fd2857316ac367878c83c7053c164817500ba0ae40f1819107150b4e169879a802300444c244778f923a92228c2031845073634586230399098611b8260802300444be42838dba28045238e56848f085c123828287ef1a34365821f07ed00b630e86c317f90046016801117421f24008802d0a920dcc3f09057057b25bc2678dc514a23b3c0ce85d908f6164c7d9401192f225dc0088dbd077a0af401683730a8a260c3ab857d0fee2434523874f0d1640b215ec983186225ea0d8c073001100464bc89770a6636f41de802d06e60af40d8802d06e6160c766801108a211da008c02d06e636f40d885831d9a250400889808b0715148158477928225ec7fb83a107ca24944918889105239242248981120625fc222c67f0d6a12d42c441b18a6636f41de802d06e606c415ec1b30afe0af47668ecf12fe2e3421688c11186291c4f88c0720590af62bf81570a8a40ac81f897b13021314222890311863b044bf41b19b7a00b41b984771d9a26044a0905700230dcc36e82bd0e9e3b3c338897f096a1bdc21686110d6a))) (q (q (ReplayFast.packedGroup 6 0x21964c18081047a020400089811d9a152c49648358a522dc211ec25b03d31b743588757161a3c340a9890d061a0bf45008a4718be1e6c0f483bd04790fde29b842d07ee043423a42718cf209c23c9c325076e1d8c5c3886b13fa291c5108aff01ae1e4a412cc87148a2e9a040c081129503466fd89808103034400080810f821e4426d883509ba23b44c087c1195236cc41289748d931b24240483581a2020440980009057167c5ac481392fe1a143e088ed008204143bd84db1b6625042d18843003a06845cc820d12be3fdc63a465592f62e9c2248e4489bb195453f40d1800202043e084db1026034440e84dc82c71f044b9854b02c602fa40ece091f49034640980810d0a23b44b980d112fd0dde4af83770eda3b6c17590270d8e2072412c941102f168c42140d1962e283c1de80010f8203444ba8817041a257c76d839f0d9e1b1c175881d8b1e120240bcb7b133e1a8c76d895e9027000404087618f821d823eec32515fe1c9c42a860f1242306433347db94762bfa030c39d00c11f2e43a87e7108234e469087f31b463b8a08ec1ad016a0474512476196c624b236dc36b0e991a4e0d28d268483348412046238d0214dc2168ddd16ea20e22c8c3ff10d6229c4fe852b01c22ecc602869315010206040898281a30c943b1830907fe21ac436887113fa21745238a911052331413b8b5315fe0dec1be879b0f3a08bc4128557012e034435986b50fb503465bd8711041e12e425886da8103252c06880810b21168665e820320650186039832f04a20d2c4f29005187212042d080610d9a25a42d68173013a002215bcb851bb9020604082b701a1160e48c884113c50ade00086490bba0edc4ba83af0eae124c4bf89410c461a8c35c8cbd12be088c10d839d0012160c0a5838b056e0a5c4f281728c4719242ee897f0c361a1c18486850c451a6e75a865582f2240a311c7570efe24644208d910daa01045dd86688bbb1ac418487570efe246443a8d391226234c42083bf077a1a0468480411346099a040c94b01a202042c845ad80e605dc0b8805f029600222c8c3090eae0ffc435886d10de291c504883b0f362c3436a86a30d621be44bf80a18d0e186c68f8cbc81030ef44b9808106d624b2040c3b712ea0cbc1d780d100020d641ab80d704a2093c496854b01e203d40768a2312f6002404081350156031405040d1930603444a544b38eae34c41de8b171e2210043c08e93061a069476f40d19302034426e836b061232a44ba892d061219ec36e8d910eae051c25983af0956257c61c839d0d6e1a9c2c8886d10e2282441487810e1e15dc25c8e9a8b231b7433d84ab061236443ab814712be12cc35b86a70002101c69c81a11d36153c2bb84c70902168403085371ede05da2c1c5910b42137e73b8775090103464a580d109bb26040b1897289771ae40bd40d181a2252a08ec813022503464c080d1061232a44ba8983096619ec36e84ab12be0e7408e8757065e0c246c881470d460ebc1ab8c391fe209543bb829705be404424044b38eae2504249ca3d03cb282c51240d19296260c4c08001061232a44ba80d1125a152c197904d0eae051c1d78357045a0d6406b81e481a30c24654897509260cbc36e867b06121d5c26d81471b220ebc35186b906b20d5c06b822d01a203d40f2c1e512f503461978359013624ac06780d1073a00ac01489630c89124e249894a847b177411e4493930626041848ca912ea0cbc7bf897e828f0c2465340f781ee051c054447786ae035c11681e487ef1ac4216877f1226227c4698f3887033d744ba427185c21ad413888f0860f012409a42e1860a3862169c7dd11050b262a58eb4854f152c767425f898a14a425342159d420296125868b1fe615040bc8e87206e02946ce8a6a841715dc3c041e58dba19e403b41e38cea3fba0cac09d0729054e36e8f76829f1ac45c140a19ffa2502040c22d008601b412889810cfa1b7403bc529089230146f38658800300044be4063836a1fca016c9fd148e09dc675879a80030fe43c88011125a14d40dc825f130600b410180a102a6252c0408001114621ac4378873148e203c4648cfb09660b842b7814f00ee046401e8062829f1a8c35a878d12fe1ca4525407787f21e44008892d016e02bc0dc853504be00b44c180a102a6020400088a310e62324170856f10e220a41828195128201dc25d870d0be61b644328cad12fe08243ec407787f21e44008892d037214d412f802d13060284451886b10e6232417084b319f6291c031c5830ca900063c883f90022097c4c1892d02a6252c01680a1010214d40dc895f000201dc4ba8763029e15bc2b8857b00c625fc0f1886b10de291c4078d2d0c45078e3b181b9080a390c1868623124a248c46488290b0629bc748867f0d4a16b20a7c53503721f2c183407780021e441fc895f005a0044496825f130602840a9894b010206544a085350eda0ae403b856f116e018c363897f0902053c16488a280ef01dc45140018f220fe44af802d002224b412f89830142054c4a58081032a14d40dc80ab015e02dc0f189750ec607942b785710af61374031897f0002354443688c3123e1a6a0f2c535037225740f2886b10e6291c464883483cb1d8c29a81b91de216dc2de895d015e390c3f988171dc2050c19581eb0702218c42f88c9123e) (ReplayFast.packedGroup 6 0x19fc14f82f3060a0744010895f042e0022030c001070e05fc4a580010e6e26043c88061070e136c3e084dd10251a6e3d486238f22000439b873b19ca25cc4c0862306d224bc7664623870e0004030876d0c4625041d0816502ff239c4be409782fe025c07546238c46055c00087370e7625cc330c515130116861cf85a08c47188c1c3886f101e35d44a54623870e06b447684068bbb1f041bb45a1835a28f44a4840689cf1cec4fe8a471aa62eca15bc20d056d090619c8d25048220cc3494493816a1a0429b842d1aea188c4068207041e27c454884e71e72131c68e4061870e04143c883f900021cdc39d8973130201844a58ea1042a1f22052c6b10a6e0d1c2c383f680c3000439b898113060e1c082825b061201844ba83b707fe21b44378a0910763e5459d86a30b4225fa030c001070e1c4c4c1849312820c2412d879119ca1cdc4c0873b12e6041426d86610bba02944af869b0d0e186c48184470a6e239c342804112fa150403086690daa1e5438486a3197a2af410184272066327c238479591de23ec4798829148e21d44428c8d0f3e1014239856f0b660684689469b8002260c2ee897f0d621a041c383090e721cdc38a8537008220122eec66100021cec4b9832f070e1c4c4c184931282096c3c88ce50e6e26041d787950bba25fc34388e70d0a25f4255895f00e60e7461c8061200a0d7c24080f9131200222eec001070e260c39b85dc8cc319841c3830904b6000439b898113061ce438a879109b614dc4738685008225f434d897f0d622016216862f18f2236446b88d3097221d444388f3080a11c438481a50dc22862330c001070e096c39b898113061e4426d88e712fa1a6c2ee897e8c0303e440243878f22000438a87170e6e1cec496860112e62604672895d06d603d42a286f11d6a1d3c5f6897d0d0a25fc22386610a6612d4809842d10f604444d5895f0ade15fc351872d070e2502300c92d00021cec39b87130f220fe44c18973130233944ae836b01ea15141848f53121e1ccc6d28bdf0e9a180428e490f96da41341d78eb91282243c51245e78afe06cc2f349639c023fca4aec973129626047078ce492631c7c1a1492b948e27f43708233180124a652389fd030605fc582834283771cec0dd42198e7a086234bc6a90d2d1d8639f87608b870dac2e147bb8ece1eea37dc6d90df51bfe39d86fe923738cc49441f786d207da44ec52f1ded219639b8ee8905715cc75746898e6e39f203fc73d00fd0fd634483f4850f0d8414346f78cf21bda3eec3cd190116b61ce85ac80ef1cf403b42838e6e0a0a0ddc3c7037502ee39e80ba857b14f415e47db8d1238ba10cc67504311d9639e8fd68d2f1d9434b47938cf639fa3afc3a10ebd1d8633b8c5c8ea71d04641472786622fe2382c0451ccd170e2a28dd887af1cdc1eb41e38e7a078a1d4c6871ca103de19980f685730ea415c425f8e7a097a2c8c73d175d137e1ce84de89771a2458c44b3874a3cea251c7b918f90b962518cd283f30b940fc44779b420d0a178c1ad016a044a0bcc1b5061a1012084c29705e10296182890f1ead020636e8f75061207a2000c109014a00043c884db01021f0426e89808103020400080a5021205e44c1898108ee25cc34685df0966164410f895f060a12ea2c8c61b077a32f432186a309422c340bd8e6b121a0c1418682fd034a291c4af87f917ea1b1445f84810a9e170a259c0810002029408481791306260430d879108ee25cc1de868d098a14ac0708591060a257c10f8cbd0d461b145868b5d121a111c6954477820a1e4410a898088731b2c4f78aba82130204052868d000204243e08df31d4e25ec23b852b12e60ef4070843912ea1f6c67344778d1a22dc3a9892c8213192404080a50d1a00040bc81090a821c64229898312e61d5c8168927123e21d450484b2854f18f4320410982f204244bd84530c92260c4b98757188228e4816410982f225ec08484490a6e19e474e8283121a21ac20083ff034a260c4888b0c82f3020445b80a500020a9c49640a5814a25fa084c08106d20ebc1db8975065e11dc1ac40a5814a04240bc46558a6e06b405a889d16e105e60008081047a04143e087910a6e260434582150e9237cc4b9817912f60ef407084c5087225d43b187dc8873205c1bb8941060a06b405a8b4e82130294382861100021f0404081090a8237cc5de8f1d06d22c744b986dd04e2257c1bb89750f2625042d18ff71fb220ac2404109800204244bd84c50c2219243e089730dba19cc1de86550e3e1d8c5d9897513fa10e41bb4655877a1f04816872712460c94414897505c20dde5f98376821302041b480010f821d34292874b0ce225ec22484c5085a19545d38eab02123e22382c001014a1f0404088b7177a02944bd80010ec214a42248973077a10b433a86110dba0a0c723886b119e2c5c3828b828dff27f452383210f3608b436a8e8687ef14dc216867f1e7218bc05780b70c2508f649689810a96392a052c97f014a260a10ac369042902964328081014a0da411e4063834a018a11ec6b10eae2c3448689191226291c43a888508a60fda052c865047a1ac43ab808100022c3448689191226291c43a8885014a0fde3cd83ff08021bfc38083f6814b04143c883bd130238940528972847b08f404048658102219445bc3731259)) (q (ReplayFast.packedGroup 6 0x2b7c4c08927124a0104224867d01761f9c443889d08e2407c11a82311e82006c6d141d1877e0f044be81b90f2227544bd8981008207420b1c0850d360204050853d02c6114e4ba83e5876e25f4451886b148e0f920b1c53d089a058c22c8525020a114c257891a88b31a1c30d86671c5635fc320864314d20cd422c44af82c6114c29e8757095e12dc2dc8adf124e249442d88891c6225ca25bc53d12f512be4dd898f1fbe271a22cc6990e6a0c763bb8b2083a316e4224867d03a2061c65a84af096e1b8a0bdc6170ca5058e29e844d0a4a058c343861b1d1e199c36a817b048f25f40dc894b12f616e45ed417b865e14f429284db0eae05ec4be81b91282252c4bd80410b72361449389250fce23247ac81170be602ac04a80d7096e0c7440180bd00162bd4004417b92fa25ec3ab85b91b0a29ec50a41638a7a090a068c4cf163a23fc65840858d36151c3ab808101421e44068868d0e3202144ba898712e6058c30d802d10d62c5c64e840105e60c144a081a112be167410f8437097632f43628b5d1642113426885c902f6181412380890981058e2a38757089e058c42a8b3882c70c9457f8bb301ae29444bd40858a8e1a3438c89730e760ef40b187570aae260430d8b1f08b221ac523879b0daa3eb400484d3010911661de84588aaf151c34687190aae25ca0bfc0e102fd155e1de8757190e249c43a8459962e100418281ad12be2504221c39d08b100b639d802c828f0c2430d868700821a140a38ddc81a303444ba83b701020284082894b11da0104807868507fe260443788710d0e186c41d88292066051e1338203045a32aa068c69b010202840a38547020a0fe44a5897306ea3ad4068417f93fa229c37f41478d3602040508547065e1e444a588ed0aae058c0a386870c361cd4267844d15ce029a0a3c757130205fc1d7814682c71dd43bb8fe102c505fe3428041065e151c3ab844f130205fc4af8443128206b451e886b10de291c407883b19c634942d985310b4f37144bd45578a8e1a14020832f0eae04146fc8eb5089e26040a386dd02fe0ebc2ab895f06b208b406b85a704ce25ec41b85310ec920b62d98dc482d305a427a40cb819605da402c4271c811f4e18684b91d09110e0608442810302044c147a9948e27f456e477982ee0b9427d42ff85fe2e62040c08112fd1bfe7798bb289bf1d1451c8e3088b301cc2a3859d02f6134c06080090196087402f85ad02ea2a6c423444380e605ea10ac30913f22e3c70a41d197ee15cc45541878be6377c239417b8b3a299c0b4c93d1f95020634d80a102d2020429e84cf0d6225cc586817b1cd619fc1de873b121a244c17e8a4f11a6018c3918da1086218ba040c1690102028422681d10eae252c4bd897313020ef407086ff121a20520b4c0810d3605a429e81d113023fcc4a54169810202843c881d102d226044bd8ce512fa252c2dc83690496155c7844169820a1e444c0821512950206040845882a70dd45ef4081814202043ab869b0f22054c29e8169128226040c3820d12be110c416897c8887133c2ce8a671c8224f40618009088636940398778830f137c0504153810202844bd83390082137c103868304b61d5c47686b11aba2ee458684b91232054c0c344df8d62137c6ee41698d6205a451e47958a7a27123c9c53d099e3ed237cc5390a6226ea040c7370101139e07089fd09ce380c19046398eda33c2285c43d019213ea164c6dd0cf2194a073c7d301cd054e1df89a281431e441fc892d0cee054c16381530d360284496423d89e618e439a41638e561dd43bb8b2109e502861fc87910cee08f44a5801102c626041648a7f06d61f04476897313061d5c1de8b1710d621bc523883b0f361b540bd86a30df202820b1c79107f208f4008894b0a16260c3e08a0702c5142e4a587570c921e441fc823d0cee1b741848dfb0cf625cc1b5844f1e6625ec224879308f21964329822d0e42185c6c886b70aae40b4141892510d623bc486888908061c3c3fb81a1097215bc61a8a270a16035c1ad8f4f1711155e1d783b706ae0cbc4ba44798dba1d5c50088df11de2484384870f19c61a9c35b84b91869054e34d815312590dde2cd89e9126e1a8c39784cf12721c220b7c2e502dd0a56055895682a70fe43c8897f047a00440a989830f822e843c883f9047a00440a989830f82166c50389730cee252c3408309077a1e441fc8011162e21ac438821713fa2174523892b10520ddc6628975064a1d8c13b837d06f61e7411785b30aae0a543038603108a076423c8483098108f63c887370e7633944c085c312e5054e0a9825b03a208f20a9c94b02a6116675b897282a71e441b58a5911da19c40a989810b8633944bd86b10eae3dd43bf8bb91aba1b643cb890d096212e41d783b7114e3a6c4ba84cb065e0d6406b850b08b2141234dc02112f119de2a2854b19ca0042311c28310d517ee2678a611be63c7472d40818cee02022d3c4cf14562c7407c85fb1e3e32c449e8c390199137e76b8b0c89bb169c255c59509bd0e1e0238f90842f1ad4106886d10de21c4548883b105218dc13484670e2107a642f837c83a31cdc0f4417f8cf61b7425540618d7a18ba010c69b0c460e1c082879107f2000439b873b19ca26044b98061042a3a841b4824b0d163b9c4be83f5160612d436a81b912fe) (ReplayFast.packedGroup 6 0x82e3ad820a83db02ac4a085ad12bd0746309863282b7034430986331dd618ba068c5771a7502ee0d08406812f025c0ad402181c214bc2dc8020814f34e453740a190d621b44fe8a0915fa2eca043ca09102902064a0839d12bd00863a28bb312de38c2000c081014204143c880a700021a6c05d853d099e034415e83691dde113c78e80870c362c7c0e8897512fa25cc01088a283a32f8c2b640878142041404080010d3602ec068853d0f220af41b48eef089e111c05381d112ea133c4bf83c112fa25cc33f84b50e761ea40438881128211ac2d4880483a309044a284cf17c61db41e0897d12e61cec25a84cf0802280c43588730b6627f4464851d06462e3439a856f1e91034629e87c1177a0da42fd40bb8d3600040538081014202ec06881d108a5077e25a8a0283a3074434686f9089a25ec4be8973048606e427388c106ed074637c868d089a3f5438c81d1049a077c4ec886b10e623240f681b91f7507b64e384490cf20a0a0efc3f9137626fc7b881b9096a19e436e829e83a32404277863881a3000405d868d0d3602043e08e0681771a6c00080a70102028405d84530df2113412180d10d1625ec4be81b90b7236e446084e712e503463b68369065e092c28a8ea11fe62e742758e87074221a43c640bb8d360004053808101421f042a386eb06d205ac05d80d112e905ae345874881a3166c2a3876301a21e4467287c102d60c940c0cbb312f505ae3b189fd10aa21ac490879d030222d2068c98d132220944c940bb8a8e1bac1b487c10eda137c26187490d1625cc3c88ce512f603844bf8531130211247c48ba6810f0c9433f84b50a721d8c5c3886b10de280c4fe885d148e22142db827715fe2c1c3cd846b01b207b436c8fa6800300044a540218e761ea443540018042000404080a1020a1e441fc869b0a7a05ac068808703a225d422780bb1a29034629e837501a105ae29e87c11be6166c7208b230c75054e75a844e8043252c0508001014e02040a980210a7a05ac57180ab1bea25f20b5c9450612101443988c912fa14e410a8db9088e20b2010c6850082008418489b3136238540dc8539096a266c4388b9317b60a7c215862d105216f42db8b0f1d21054e0008081014204141fc87c10a82054c12384cf14c236b42cd8937127a13cc23e8b9f09420b9424c878f02d603340ef83ab000e08a4034808b0549091e409897882a71f04082879107f2155c34d4001814e02040508153053a25d412389530e7200044a883b70f82151c2cd8a7f164625644f48ca90d9625221dbc9530a620efa123c3b70f8216842a3859b14fe2c8c12389e88b431e446728001089a240c80789b4853b0a744a985310b420efe4aa81b912a625542dc844d0f2240746dc86870c36199c1df88c08b431ce400089510eda1f0440b8de30a8e24fc53f8959089219e431185a0853b0a7434d43bf948e413a14ec29d076f1be41db429d8eda1f042a389e914fe091e351868506120ffc43888290e121b744c04153814e0204050815312ea091c4a5879119ca010414e897b0a62166c2a387c10ec60c241df81a10c0e16cc71d879c877f166c2a387c1080a21ac4378a47101e1e7408c85b30156181c3018b330932023426043bd8b2612020a9c29d02a6091e37c8246876f25ec4be85b903722f6a1bbc97b1f7625f20a9c7c10a8e1d24338868f0eda252c020830907fe21bc438883b1052099c1168376814f020405081050f220ebc1db83bd12ea054c053868d077e1a6c6f984cf010e3bbc227861b17c62c7c2b6ca43095f0cdc00440a7814202041db897502a604143c883f9014e1a6c29e808706ea1bc4068ceb51e15021e267853d0eda0cbc521861b089e021c2cd80d0814f028404083b712ea0ebc1de81530f223394257876d12e60cbc2b6897d089a1e4405390568adb1f042a3859b13d21d2466d84d10479054e3b683bd0f22054c2b6869b0a7a133c26f82bd06d225ca2b6c3af077a054c1dfc3bf05390936126896a877f25cc1b4832f173a415c702897c853b1e4467284ae82a70a741df83bd075e1a6c26781528483133c3b685a9134e09022abc76d0a7a133c26f8a770e920dd419787931486196c22744df8f822aa2120c3a102d21e347208ac10c4a335a0a9c76d12e6252c4bf8153065e0104341895f17e6290c624875f1876189c4a088ed0c9228f4437880f107609042ee83c0853b0ef41d781530eda04144b9894b12fe257c5f9832f00821a0c3af838f128223b45ea8a3d053a0d7a25bc3a102c9054e25b81b9129625fc341804102a512de4a5897f12fa1a0c02087c102a6205c0d68940895f00044bc44598a4628fc2b644338a6e2d9c01a80af0fb10f963ba88fe85ff1f9c4208c150229058e2bb84c7187d054e10682fe810302044c140bb90de21c441d8829028d0216405811481030204050879107f21a6c04280bb0d1a241c0a986f912fa1e445f5875712e625ec1de80e10b72137c56f41538f220fe421940bb810a1a6c04080a1020a1e441fc8163017625d40a980bb0f220fe41f281d111d2113a1e0c53912f907462678a511b8a259407c855f0ad224f40048da518c102ee082879107f2054c3c883f9017623a4043c4cf065e113c0438a511b8a259404d855f0eee24f439a861f001102ee3c883f911d2252c3ab897d03721be40e8897b0b72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50e34c8c6c821b1edc814810c80fb1ec403e835e802b1edc02b83691d4e26041ae801512fd04760008b7d0f6e1ec42e88f551bca04142d181650f0e3fdc3518cdb0d3225fc08e82b71295047602b80350de5029e00680eb075e0ec44ba811d12fa03843a0800116fa1edc3d885b3199602d44a083a11086165c053411d81c200045be852b0f721ec42d9889511621f9c17884b7128104363c486990901041e34f82e90de501f66e18255000e07f439a856709b1003600683af000201f429a898316fa043203ec07d12f5025e3dc901480fb0ebc00080eb16fa2bac03e897d03720ec44b983b30f6e37943d886d50b66041c4a080b50afe292446688750fce207c2a88096820f00045be81071d4e0da4712897f130212d413886f71fee28c207fc4c709c9025e04b82f081d700344c1407d801a0ebc03e80eb0a6a03fc086c97b15d625f207fc9c104862722075c00d00fa25ec4ba83af001a260c575897d0f6e1ec42d985d3014e0e845f9894115e6296c52440a78f6e40a43c48c37090101f63b3877313390036000800d1309005611681e2801b00343b9876f0ee21d5400a81ef067225f44ba8481037214d42be83b3076a120c52b8781121a2464489891710ba21d43f3889f11920aa42fa8407014e01f42628bd70b6a0e443f98ead17823b8440d8142814f14d40dc8001080e01f41c880eb1176045c2e384671ae5003600a897d037215f4053801512fa003429584fd03de0ebc4ba857d037203fc083cc8f129503fe197810506d20d6406b8bd5023a0e3c04083050d722972006c01512fa15f40dc800d014f1d74149400d92ea00544bd897d0afa14d40dc81ef075e000405385b303121ed4006840710da2824114820b1e2d029e2be81b91df6093446688c3015602d443a8a091282385c57987850c020bcc476895f01021a8c13d81b080af1ef4750403580d20da47c68f97158900560f783af0f7a3d5400a872d0e561d543b9876f12ea12041d983b5090600d44bd852b00ae23b44a580a70d0a05743538107015e02dc02087cb1a42246410589ea80af0da47538b9d06ae25fc4c0822d0d62086201ac7bd0b9a35f45f087b30cba113a00ac5df03de0ce41d7800109b60414121897b098a14ac01a81ad034a06d41fd810d0e261d643ad875d12ea2cac16580ff002a1ae410a8056821b00d41fd81b5034a06b41d787bd03de1ebc36a824312f6177c00084db020a043416583b312ea03fc00a83e681ff1ef43d885d112821ebc1218f5512be020461d8dbf0de6136407f8cd10cca2fc2086c1b5034a07bc19c8001165604341058e93042a29ba086c3fb0f7a177c0f78915105207b44a586850e121adc08641ed86d23a9c4bf86b11b1e19c43a54035875e090c4bd852b03de1ef43d885b30f5e3d5419c800103da1c7c389871b0eb21d6c3ae8975001a101c435886d10de229c504880f0f42085406b818501b61f546688ad910ce08b46e1836907a2252c16a803513d6079c3fa82550406081c1028c2d12fe257c24086cd197900361d782d1060a003412341ed875e090c4bd852b098a1ef40f787af0daa1ec40828f7312820a7412082cb05a20ecc4f2840712ea21b44378a09101e20543c0877f12fe15bc35c8ea703da2d9c4a5429d875e090c4bd84c50a563dcc4a081ef0f7a1ec42d987af076a06144ba8247080e21ac436886f114e282440787a10f021dfc089873d0ade1ae44c081ed0dde2792123c32f060a23b44af808106d22e745788c3b0de509062e885b312f61ef4120840710d621b443888a71412082c40a8e93042a25fc5378ea7129612e412f8dc8848325ec1798305061a23b44af83691d4e2d5c120897f121a280412383330e9a002407f85ff0bfa017c4658ac4848f2e741ab8981045a1cf47ad41ef83de0ec44b941ef848e25cc1dd83b9053a1d6c3ac897d037214d42be8c970bea23344618875141208540f7429d848e25f40dc857d05271e041718916848f25d43b9829312e61d6c3ac8713075e0ee41dd824683df1d6c3ac81ee848f090c3de897b0f6214ac07085b30f42084445882151d2a21d4447824680eb3b846d080750ffd0a4e4ba8973075e0ee41dd87bd0ee62ba43d885b304223a4c10a820b0efe25ec44a88b110ea223c488824780c6101a120c24712fd084648688a7112a25ea0dec5411df9050e0a1829306fd029e41c883b141221bc1058e93014d04361d9869310660fec29584c517820ec41da8919037a041c05b810d0f9506f648c88410d4e363c5dc85830dae34140de41ef94de3a5469b415d86121dfc48c852b00820bfc05b87ca820f09040b18a6e80af0b5416d88970faa1fbc45d81ef0b8a212442588a711e21404386845b0e11005616a82db0a56131435c890d1232244c48a88a7109e227c41482ad05561c3438480150916015c3f5887702ba35cc547845b0b8a041c28141ef855a0aac00a805682bb0b6c23240758e2a07bc1a24059842218d2006c58b016a0034203886d13e228245e38a24801b162c05a829d1232244c3f3881f113e04640ae84e900ea00342488058853b162c05a8a250f0a2f1c45287e7103e04640ae8075001a125402c411d823a1c746ff424d9556230c77c424784161aac53785870d7a1e12121c7bd15d109066838b4d1a7108a6504820b0f021e146048759091e1f5210ac5871d89) (ReplayFast.packedGroup 6 0x25ea02cc6a31c99015e4b9895f0416260c0dc8229080221ac43689fd141207b40a1805712fe25ec35f811c80af14f4267886d14121abc548897f0d7e1e147ca877f0ade16042b980570e3639040b4889701b2109c0f380590fb1050e0dc840110da28240a1853d099e08444ba875d0efe1e04351856f129605440b4414792f626042248146842306e4200886d1412041429e82110ade3a8a114c3b112ea07b4114897b0a5e03843a083b112ea1dcc1d78af3043221ac43688710d720c144538a0910521dfc38e85050b66178c62a4229820a14f4108856f04332bcc7d5886c8423133c27a81691cb62684227420b801a0fe4082820b042206843c8800d043225d4114898b132a408c6e98961131e16742a38e070d720c143068671095a2ee2114c95f1682260a10cc98312e6257c3b9897d034208640f6859d18b2050a10cc7bd001a0ebc1fd82430f5e1b544bc854702d625ec4c080e10d7214c433c87652081082e00683f9020a082c4ba8211030306044e4898f168225aa0c0c219020a1ef42a38e070d1a3c744e2897307620c94200886b13fa060210cc00d12ce262c5a089b6842b1ef46fc420b801a0fe4082820b042325446338954841725cc0fac77303da25f408287bd1c0e151c338868d1e3a27144af8305080e21c441481f50daa1ebc1d789830287050c4bd4205875e3fe43d781fd8b661b5473241f5860a0b847e2870883db00344bc41d1942e07d2022c045129506f62bd857109c207420afc175010605c2022c0731b7e0e34802838f00120a5c14d84810292017c036831704f6127425088cb02be01120b1c4d50ba61472022c045043a00ba006c00d01d700044c24097910211c203ecd4d07fd018e6908267046a368a02bc86b10da27f450483430e3e2052006c06300ae15fc29a81ad001a01f202bc97d0a6e018c26d80eb02c6015c04b84fd03fa11340de87bd0752186c52f8687094619ac1a58f550901025e3de816301d6025c4bd81ed0b9a082a04bc063016a06b400680971305058e0b180631b66252a0fec0b5035a00346d981fc82c7058c07587bd00c63a9c05a898117a225fa0dec0b5129635d440689f1106a25fa0c4c0b51e95058e075816300c6113c0f68db312a5058e07587bd06d22ef44bd40eb8f7a018c26d83f9020a03ac0b1844d12f6062440e82051322124c4a6418992e60034070820505e2375c405822d04ad03ae08280eb0f7a018c0d6844f037a08444b9800d031240d2108c97b12e606b40068189040a0ff43468439060a257a105cd7d0cba3702102c0e10caa25fa075c0eb130507f64ad80978b16100404b85e910d907be0368c0d0dde1eba0f2c9fd1402278204bc1e50801018e03187b7012e25f429a81b9128200040318b7d001a10044388873105223240f7856f171907be0dc878b15663fdc3518305096a1c3436a8e2082f313542e98458812f250403181ef0002025c7fb8305001a0ffc00080971fee0c142d18ab30d4621b44388a91105207f44a58685040a336c0bc897e840b168c2e58f551b820fbc36a89e519461c2a0fec0571d4e26045c1897e83df018c4a088170b462acc00080971fee2df4182897512e60c9400683f9020a04344bd8d6f179616cc0d087b10c1227b424e84c0828f1d040bf40a78b66077a031c98300c600344be81b90a6a15f403ec8d10801018e053800d00c6260402b894b172221b4437887113e22a44504883b1052082c10a814712fe1ac41fb40638f7a01f4436886f15222824407883b04160854749888f112e07bc4a588ed0d0a01046908267086608d403141ef9d4e053e0a7897e80fb003420083ff034a23b403e8ea7122625fc469814e83db1ef45de85410b9a2f84290872b069a090a0d8c5b304bd029e05380eb81d625ca0b1cbbd0a8205ac1ba40eb8bbe00341fc81050a6e04344bd80e101d606942008e8d10d621b401b89fd14122ecc74982150416058a075c001036206d4075886b10da229c50488951d26085410587d511761712075c00d00023c441ff87f900fa22fc10885c50eb603aa0d8c74101c214dc00684011d1a21ac4368871007a00dc4fe817f141220a423b832108c2117403e8cf90fe504363de8bbd1b6a0dd2053c97312fa0434053418990d6229c4c08c4112f505e635a82b682cb21ac1fe40a78a6a029a0b1c329064e27aa0aec99908e1050e18286b907fe21ac43689fd141204767988bb281d70434006891901d621d40bc410d801a06e46ac84010e3e2f22075c0e10a560034000890d123227f443a8bb3064210041ff8327034a0b3c03187f91dc222fc0b185c4814f003400081b90afa3564200871f0e261d6c435886d10e627f411488c9068622ec77d80dd0b8d01f610a820b1d290036000800d130900563678ab2801b0034075810509b613f40538973002a01f44cb894a80fb0da42a68de0802b003407580a712e60ebc0008b7d0f6e1ec42d9852b098a13f47aa811d128206b405a801505e23324406873d13e22a444c08c21185a015c2b7848112961e1c25186cf12fe24244af4015801a03ac1d780a712e613f43db811d128202d406b801512963d5403e8c2d0902128c249897e80fb003407583af014e25cc0008b7d0f6e1ec42d984fd023a250405a80d7002a37947aa810d0a56136c1fc898100fa1cf419783ab02862acc2b784491c15)) (q (ReplayFast.packedGroup 6 0x11245c686a30d6223144bf8885043e411432340a186d20fe41d78c0d08020c5c436886f1412221440a897f043e3a9c34683f505123e1c4c0403186d208544be84b503721d741fc80a1017a10040ef886d0b76282440a897f1d4e0fd4018898105fa1b7c33c829e817b1d740508fcd06d208544be84b503720ecc1da803112fe2054358867f0fa6245c6c188c90daa2e346dc856f0b0216cc75687b50f661b5c394891d0e86024e333898080633f340ab8369001a0fe4082821f1d4e1a341fa8ecf14d23e0c4c080091bda19e42248093066603dc124835900da035c03783170fe60a244008031017a006c0ae40a186d208544be84b503720fe4050897f102a1ac433f8919122e360c3f388c90daa044c6dc80d70b660d6439687b481433f341b48105043e3a9c34683f51d9e29a47c18981001237b419980f704920d6403680d7062e044c144881100623aa204ec6f906d204143b9832f07d22b640a6898312fa2f544a08945096a23dc1c7858514aa0ad4158810d171a1ac414488cd12fe1f9c0fb404586d2085429e84cf14ee3c847678f1d1b8a29442d987a70f5603e45ab898312fa0f044bf8009096a1ac449e8a550ade250473980451ef100960f680cd015600944ba809d028e260a04ec10502ca3c7c3de856f12e6260c4be83b10eba2832012c0cd015607b402b81050ee625cc4c1802512f603840808941035a02741d7811d12fa1614050411d8f7a381c346814312fd02764bd8973013a25f42c2811d01430284680411d92f60ee402b810d0b0a14bc0d68f8f171a1a8c35b86b10d4e23344bf8875043e190465e84070aa2183c4c086fd0e063ab4732410d8d1a07f2080c77300e60e7402283ed15da040418b805d021a0afc10e88bd001104361ce829b070a3e4c0af4025930604140868024819b07b44c180cd023a0ebc02b810507d60fb44b9806d00de04344bd80e102ea25f43de8e0708861a344a0897f035a050e358814282eb03843a081b90a5e2d3c089880b101a20444fe88a702fe28244148bb313b62774190871f064e16d416787d7122220cc3be823f0bc6192c3288706821b25cc1f683af07f214f42678165021a1eac4be851d01ae03f404d8f1f09ee15bc24f84ab12823404435886d13fa282457e89a5068503360f680cd023b25d408e8147828e05d20c6c585171905d64b9897d12f60ec419281b90fd1051e3ae87bd1c0e151c0b5868d12fe25cc4bd85310d620ec40a3890d0efd047608281650f7a133c29e897312fa0ec40dc840110de21cc40788c903cd03360f680570ee625cc012897b008a25040d6809d12fa14bc6f485851016203440789fd114e282443788c513ba1e142038575122102764b987bd1c0e151c0b586710d1a260408e897e808b01cc1ce8dbf03ea027402280090b5a087402f819702ea0e240c682be804b0fe429e8105021a25f42678773004a3c7c27b849f013a250453685b10ba63da42b28dc51e3a033439888af163e07f2066c735072a198c14b86f2813b01cc1ce8dbf1f26002414d821d00be0e2c15f81970292410a012c53d020a04344be84cf0ee6396c78e81f51282078404e80cd127a00ac536802500d617543da86f3097607f2012c0cd004a133c49e820b01fa01b40b183171196126c2d8409d8ee607d44a0853d066e026c04e819502c60e3c15a829b090210dc0fec1fd12fd082e2678773061e0a5c0ca80cd01fa087449e802502c616c425282c2832b0cdc0ca41f580e60e746df8fc082cb14f40b58749089e1a343ca414d8ee60cbc1f48ad9073a2c2a08ec61102990166218803702b9015e02b80590f7a1edc4a0895f12fa05944c14059929607b402c805706d208543a58671023a1d9c0fa895e814f1d9c05341f5928a0c140fa897c823b015c0f6805906d208547538515128204744b8896d12d607f63588f8e823b0da410a8ea712fa0c145798871105205944e786b5023907d65798871105205420b2c5850431016602c894a82a312d429c8c2b1c4101660a881f503da25cc0fe895f035a1edc3b3830512f60594292820515e621cc46484b5171a36e4710856f0b661b543c38ff900b108162a3897c82cb0c140d687b70ece2b0c0b586710d1a26044bf85310c2208140a3816483fb0034082818112f107d602b8940830314f4561868d1e3a1e520a8c05702a225040c0898283cf14e44a741818b0a08644af4151928225cc0d681f5030225d20a6c7af03fa1ec20a1c40110d621b44fe8a091f2a24c43bf405780ae050c4a58369029a257a053cde50f5a0ebc053414d9ece19c43db8767001a25e42d482150f0e1a8c182897d15e621c44148c028287257c4a58057029a050c35c86b5139d050e35183690d1a05440f68f8302861ca43b8876f1469050e1fc8142829b015c0f6836903ce082c226814d0d163e12105caf310e220a418283691e4219c460141e780ae07b41b4821512f9047608e89d2829b260425a830515e619e46e341439f9a0024269833301ee23fc7c6806d05423e4c26984f91642053447b83ad02bd047625a86790e21015e4af897300ae1edc0f6889312ea1d9c3db85a9023a0c941d8894b028625f40dc81e717ba25ea0f3c53d099e24da0a1c7b70ece04142a38c0b02d624dc4bd89cd1302130c0708bb30a621124632411d8f6e252c34683051586381c29e897d18e2) (ReplayFast.packedGroup 6 0x7744be41c5838a25f20e4c1c912f9072e0e5897c8b9317244be458f8b1e25f22c6c58d12f9076e0ed897c8bbb17fc4be453b8a7625f22a1c54312f912f625e897c8ba317e44be45cf8b9e25f22e6c5d112f9172e2e5897c8b8b17344be45998b3225f22cfc59f12f916762ce897c83a7074c4be45a38b4625f22e1c5f712f9166e2cd897c8a97152c4be45b18f8e25f22a0c54112f907560ea897c8b5b1f044be45a18f7a25f2249c7c512f90eae1d5835682e71b1c249410181260fd434c83ec81170404036808b02e500b61e3802c8b070dfc1cd8b8b096d15ee2988e788ae31efc1ef842282433d141248121153d05c6450871b13e60a920a5c14b02e1065619783e903290a66199829887831d742c58d76860f075c183415386d615140a98e62862319e42248f8a856734bc59042b187a240ac252414986222eb4159814905610ed626f88d517050136097804d02610aee2c582bb031107d61bf839b012612dc1da838907821e9432181fb03e9009612d80248adb08344cf43db809204ca0d5c7331e8a075c1ed8c1e8337046408a81ab1789063e07e819b031e10822b3cc13084515963618ab28abb0db42088f351821156e25c8a188aaf0dbc1f3455186de3a922a3c977177e25f229fca9d1bbe27e229ac4490e7a30147cd8b8284f71d8c1e486e504f514be01e8bd88a57229c5008d48883f107c16f818f164914561bf839b0c8514463a183f48a0714f427cc9a90a3d0d7e2be867f085a1ac4768835e89d70c941d889fe820f192408341958c920652053c0a71301139e3248cce83df07bc4c0409d813a26020b5c16b130100b6016898089c3258c4c044df9d9a260226ecfd51301134e3508980839b07344c044bb9132260225bce2b130112ae7d28980894b240c4c041f383e62602251cf6d13011256393898089273c044c044919b3a2602245c64913a9119e7ed898088cb30b44c0446198d6260222ecdab1301116e25d8980850f0a1c4c044598fb62602229c5c31301113e3f089808887192440344399342260221bcff3130110ce4998980880324ec4c043fd9e5e26021fdc55b13010fde3248e1087eb2d744c043ed957a26021f3ce2513010f76750898087a33ad44c043c19afe26021b1c36313010efe65e8980876f242c4c043b5956226021d9cc8913010eb65a5898084a309444c0424f849e26021d5c65f13010ea63778980873f1ba44c0424b849626021cec65d13010e6e3438980872b1a2c4c042598c9209621c9c6490de50e463378980871f19b44c0438d8cd226021c4c66b13010e16310898086ff186c4c043778c92113a1b4ca5f13010d7e21685330afa0d1c49a84e2863b0f6418e40ff8aee03fa1a6c041189d0cde0b68c34863b1dcc3d743178d1a1d42187c75d07cd0a5614a847485ff0e5c20d42f1874a3f92174ce911b090b8e0db81a71d2100d6035803485c315f4556418d8366063216dc21f1d850b567a28123153d0436748810d0e1105361cd814c85a30d9459742cf943227e2162c7c317450a5e3b6839b0f861e2a0b8c4dd02e105fe0238f7a82c3070c0bf829702c20b12161c4cf0a7e13d215fc75b0ae61df202ac6b900a90af61e6892a851f1d8c53941438286267a0f8c615045e0a3c0f842b78afe2d92065c425083e0f74608405f80be032a15ac7bf0f610ac61ce817f02e50ab61b98ed281ef2824548820d01ed0a963588392853b135c077851e84f709ec3d1872119650a363b1837d160e04e409d828c85373d3c7a842939042157203fc85710b2209c444807e84f733a43d14013802602544fa41858ece2bba074c34506820614074409b8236026c6d842738ede1bb2138c6c1055e124431b42578e561dac3b4903084ab1b7c11a8658849b00fc123c30b04cd090e1e387a884831d8c69f423f943a13ca114c58b0efa245c05a87e309d108760d785ec84330ebc23b4215807a06dc08b42118a221132105c325078a104a0dec6831a862a444f8827316ee02bc0de41fd816e31a20fbc67d13c501d62be873b0eae16e4262802101c2366c44a83cf079a06dc45888a90fe6216c4f88d5b016e01d20faca33164107b63ba831c83cf373c3c141e198123c520efc30b05f629ba0cbc9f11412316a0cac773071a041c3d74151837205420c1c5b90a1106061e5837d03061e720bdc39b207105960b2836914ed05b636b817a80b7000c1ec8acd00b605b20bfc39d03860a5c80b41758d1a30ba0afc5491bc105563aa8780829b1db43c541478a7a39020a1caa11069047650089fd0dba19ec11b8a1e821b1e643cf82d11c7d04063b6876b02a903e62a48f9081ef1afc59e40cd8762350205ec75d1b0d029e3b78e34802307647a2801080af12c425c86f4804b252c012805703da1e443db8c9b017a25d44a081ad019a0da47538515042a3d9c53b897f130225f437c867112f61cf43088449014e12d436a8e131c46194c35986a505fa0c344718ead1b7503363c887b719362504082818112e625ec19283b1176627f44358b86817b1edc3b3839f1db640a43c586c70779028645888e51c710096012894a813b0da4345824b173a1cc43354045873a017c017890505360afa018c4f71dfe13d2012c1ed00ae04140128369042a01145da844d0df202744ba898312f625f43ae81b9096a02840188515128226042c2810d1f1e))) (q (q (ReplayFast.packedGroup 6 0x4bc0628367026a00a406580f1182203b410182871d9e0d84135826d188a02f40638fb701a7034c4e18ab51371034e137897e817b032c0788c1106c225d41b38ecf018a00a406580ed04060a1c0698a070f8625fc13780bd13ad09be7d78f0d138109ae1b38acb14b23ae4069412f86ce16c43a640cb86ce2a7c7a281210266149409085490196152a090c0c506ce09ac0248c1306b9032e54f8f4506ce04ac0628a9f1e8a048414380cb135e04967d789b882431efc1b082751715032e1b38aa7130a0a1c75c80cb0afe122c055897b089216e470540cba07a251a062c28706ce04940628121019608b4122827f062a04cc09580ab025e0c1c75c901b1286152c753826f137a3e8c46e430786ce09fc090831505af1514099412f824209fc1b38315026604bc2a5427f81960924092827e8197049409080cb06ce1374608840b1e6909fe078835305ae01b2097c4fd018a04941438ba31d4e39747d789b913a212d41af834113ae15fc54b894682430c4c09040c5824a031473a83df05ad04963df812504fe08b41228249025e03147a2830706a20a1c1fc83670782272c1bc8eb91d9e275c4a389d10b0a1ac43c2890d140216421e0c5b1024a09fc1168245049204bc0628f45060e0d447d7828686a30a1c1b38eb90f7e1f0c2d88ecf1286270c4e089bd0b0a3d7a183c36701ea0f6c300412f9e8a0d9c1838b1b025d09fe1b3855d04fe0c560248c13018a307a092c367024a304c208804906a104961b3831501e2049460883518e860a2218ac0c516bd09be4e18f61137903161b38491018a09fc144812106a20d3c2118743026500ae0158da4818b30440e3849106ce03c40958f2d1e6e09bc3988da50192031401586430a4a3cdc1378315065e0a1c1b3897512fe257c4bc89410ce60f047b5449186660cc478742878946134c2518367050e012413c849106c50a1e1ca828689bb0d9c13f81210092159a247c53b099e1372244c48f091211aa0e4c1d9039201b2266c4cd01c61412189c3131e8918161d389408c071efc1b88f45038e0ea41fe83e10ee21ecc5b485d688ef0bf473d4341898a112443d42c18612376a140cda108ee0d0406c822f0f99096618a868d06de087c160828104b20efa1c6c09100d90c061078300848f0e6c1bf838c807700ec12346019826307462143b586be1ac42a583b4800f11244868913114e221444f8c051cf2001c06b8f628bff166c3c341798ee2305c0bc45fd8ae629ba25dc5c50a82146a141c1ef00da1cb4128835684d31b745008e37050620c432c4033861600cc134445988b203b425d45cf8dba338c383856b8b6612b42f441d383a601b2146c9fb03ed06060e585cf0bf501c657b8a4d19750196523885d0eae1ad410683030d0235c46c0884d12121ab468482710c6e3644391872100e233b400b81811d220194146813b0af21e5c3fd413b827604fc4f544eb864a0ec441e8b9089bb171428d449f836613aa21dc30917221ac43408df6875b072c0ee806c85a30e8c16842d3846e0c9415e8a7906810ace2a0844c84ef02242fd42638ad61762112cc9f13f104de43c8890815332142cd85650bd2172c2404037889212d444388891cf2141c2848037099a16ec4fb401d875a12aa003c4c50a521392001c77b16fa000406782b312f22df40008977000604dc5b087c316fa1ca456a894b1f72127c2cf89410c7e0e6c7ee8b6b034624b2001c76d12ea2df400081370152080c159876b0ed21cb4394877b00061204541897712be252c7dc8941003a18fc53a849f06e2001a00ec00112ee19c41cd8303003a24b41b88b6b0e9a3f742a5401d8dba1cdc0008977020a010413b897306ca00746508546803b25ec5358449045a19645f28262800f1e3c20a801c8007000c0038224851713741258b03089909de19283c7046e31ea09bc76b0ed21b22054cb7d00021dec05480cf950615444bb40a98eda25d45be800105661dac3b487550e561cb4394877b04ee2a0c4bc8cdb090225dc4a58fb90c8a19041df8941084e127c21d867116c2257c18180a906e22dac3a68fdd026d02a64b9894b046e0c9449680cf03ee02a441b427796fa0004159876b0ed21ca43bd8a8312f2336c240897712963ee4322864107360d946db8941084e127c3388b610dba257c18181371fba32842a2892c826f14942a58547125a25ec02080b5098a11241698470815321744fe8aff078e09dc06b837d06f608b409b828b040202a4004458380d6318a159cad50b4a0acc3b4876b16422df41cd8583028e3f72159c7690ed62c8415945838b36081459142b38ed61da439486c90c7d029e26780a706fe0aca2b8c4cf1f6502362f6808d0bd114be2cd878a84f71cf413d45118f7e14420c0c7630301085e33f8216869b1efc2c142bd8cfa0d32104c73b057907c610481f081431cf405040218e8200821b6c73b125104861b68120894f14e429743ef8e7a129a12ac67b04a90936342824c83071ce40c142158a72085201ac3ef00690b2639b82c886c30d942b8430786da0c1a120c73b04810a3e39d828e81970d84065401180d200422efc5df0f9116be2ef85ae8a9b177c2a644bf8bbe12fa2ecc5df0bb1175e2ef85d68bb7177c2ed45fb8c1625f22fcc60512f917de304897c8bdb181c4be45e98c0625f22f1c60d12f907660ec897c83bb) (ReplayFast.packedGroup 6 0x2b4c395878f0ed21dac24084a109e612a43968729033e0a5c3dd855707ea089c3a382690546160c10082df011509a6212841d1e7a070a0e0c1c10b5a2992131c4b90e2107062d480030b5a08140e042498f5a1ebc1f185d6848b0f8c3d8418b834e0f3c0c542218b0a2d920ffc59909e5079e2f187ab0bf1078e1dc8b6e83c328044fe89df04760ee45d2418b81ba0db42de818a83330664131411f8a76047a0ecc61f066a1cd20e0c52f0f1e1cac3b48cd709e5018639084c900c2056a007c00f003209920d5c32903fd067e001878a8323107c20e415f866231820abc4930a5d04fe29d8e4082730e1481741318cf630a2097c37f01260fd425b8699077d04ae53b853d099e0d946b241278582300a092c15111f6048e43a9000824315fc05a8f9c823f07542ce8e410ae212642f1411b84b613f47ef80bf040a12aa07ac59719b1038e11b86b10d021d5c1eb8f5f1402237c2b788ef1242173a025c4490a6615f40f0842f0852038c02540f187be0ad43d9872d0ede0e4c176835681c71d044538a010a562fdc32b80e3179d03b62c9876b09a224da073c6dd0eae112432c8689075e0f3421182f308f1034e2cd893681931a8c05ec785176e24341868a0105fa05b453740b99602044204ec4fd1f5e1252032ce6f121a2464489884f11a6019204bc09706fa15542ac81e6812f218442e8821121a154c3c14083863e2b62024c3df15461ecc023c7710bad00be23f83928053112436e87a3124a248c44488270a021c84164401b8cf211241348096802324f45fd84f4800b00044c280c5000a00a41b3844f0a920ab452c80010e7a25fc33889850c2214b422484b502be11dc4c186b10222295470984270856250436b80c709f613dc2b78733098639c473a806f1d59001600280d712f200044c2804712fe0044606806f005d00460238049000226141b3801b049619841ca8e8b0021006e4bf802912f2149c00d40478092011c4bc8001130a00a4293800501ae0d9c5948ea71d9e116411683530f6e048c08f873d1306004425a857d062225040038a24809300044c2800501da0d9c00483311cea0124041868d157d020e00280ed001225e40008985066239d403780d712fe00be25a80290a4e131421684e10a6a18445f786a50d6611dc7564011800a25e4076836716ae0024023801102460704124800116521d344c2897f0f6e0d7c4c1401192f20d9c02381350022011c0148527017a0d9c594902b0cee25fc04e801b885a19d41af84b50e7a184422489831c8e1b546f2401192f2001407880d7045a0924125806d00521cf42938449180a22b441188270b2225fc8228704800b0d9c002835506ba0924008894103823ae405c401180520014233873d06ce0d5400d8979098a149c2bf80c90092034c05c801101062b641ac897506660024092802f096a088409340c98192034e055801b02ae00a4002846706ce0d7411683590e620ccc0158c1b12f22ec40f1897e81930d9c0028ac5003625e42bf80290a4e1314233835d04920d5405c819301d62b6473a83f112ea1cc439683330f6a0024023813101d625e43db8743024a260c27383b50c7e25fa05cc36706aa04ac02380b8803700141b38355003602e6004833306b1004602480110255006e1b3804701910016002824b048a0ebc014836701d62b64606897500de034c0d980f512f21314293857f01ce1c8c38d86170036138c44d88a5113e217443a88c502420dec20185750bea04e41668c9680371c6c30c86170036260c308897f0c1e109c16d895f0852185c0d980b910e6218c201812105ee04fc09c8a6e817315fc29384c50fc623242728575017202c60588bce803715fc29384c503660b8408d8bd7162a245c00d80b10b6a232467a89ea81cf0d9c002824501d6303406980f512f215fc0148527098a2b644ba824b0e7a041419c8449025e260c3ae82e1023623f45eb8b15121a006c19588a7180a0cb42dd80e6825f149c3db8ec7096a049e1a0897e824b25e4213811b13061d9c3db8ab71d8e10fa08dcd5505c103d61b38005048a03ac606804902360024064c0c901e90486391871b06f9046e1b380eb181a012454540f58a9204c2002c00506ce03d414c800881eb0d9c553400586ce38a400283af01ea303462980d312be15244bc83050bcd03d61b38e29017a19da014c97b0a8a0d9c4bd80f5154e00a408d829d0011046e4bd8367025e2d141bb824a805325ec1b3812f024a4134093811b153600a414481211e3a30f2090c11b024a25ec0c88121033e2dfc26a8e630bb1067e08d812515360d9c4bd812f209a049c0148f1d051104be08d897b01ea0d9c1a78e291b49049608d897b01ea0d9c0998f4f009236945a28249025e092a090c11b12f603d41b38543024236945a2824904960494097c06d033e0ddc61e412580920764099412192f6150c08d80f506ce3d3c71481d9069e2a6208dc97b0a8a03d41b38b6d08ce1ccc1bb8b7e81a7250475c8d16819719cc30886b10eba2eaa062c54b0b421b6a05ec367017a03d454f81211e8a0b5a05ec0cb01da03147a380cb01e202f416a828718220d84245854b0a92149406b80c5040625ec1358125089230147cd8cae817b032c0628203050e0d9c09780bd03b606ac08d8ecf1b6e2be43df87c301a509ae7d789d0825f031413c8718817b)) (q (ReplayFast.packedGroup 6 0x38408a811700f62ecc65283210e460974318407b8a62010433f873b079a0f3c3e784b900760c2c03d84731b2e11d419d86bb11de13fc31540bd8eae244c47989210efa1c1c3cc856f0ad50116015800112ee010e1b7874c805701144bf82870d6219fc002892d06be25e400a89770f7e26143ab81e71c7a16042b9802b12e61cec021894b06de137a021c56f096a010402180bd05c6365a015c97f050e0014496801512ee1efc4c286b10eae0d7c4bc81e71c7a15cc2c289410b0215bc25a867f06ca10dc4a58041008602f40d381b71f8e3a446728d95099e3c7c72083af02d200ac1278356817b010429c84b51b72233446287e7110a0a547a040438ade14e42d985b912f617942678dc50a3a390422380d7084e057200ac2870d6219fc3bd83f90372177c012894b11da049a002c97f002a0dac36d874f050e19c435880bd06be12d44bc80430f7e25dc00287ed11da114c601897b11e214b45488a551282031c0608427054a1c6c74240c189f615bc5db40438db60a1c05e835f12f212d4358877b06d61d3c33889850bbe1d5c0f3845312f61134672852d0b7239cc6cb856f0b0a1b545138941039e031c56b8dd5026a0e441b18043049e002205ec5b1018a03aa04dc95f05a2250204bc529098a10b42718171068d005605e8015008b16c42d080ea802b25fc05e82870d6219fc00a8973096a026c3df897701e616cc081816f04b6137c308873f008a25d43ae80cb064a0ec46c18e850efe361c218842b012e1b5c182890d112e2174417837b03d6084a022c97f09be18441af8979096a1ac433f877b02e6230c4788c03088a0bcc4af81b31282031c06080f9070e2be402241b38b0a389a0b9c35f12f21ac45488a09054a109c3c2856f0b0a09fc27d416f82e625da081c4b50d6219fc082810281e702f404d87bf12ee12d44bf82870d6219fc08280f3020722dc13a40f3817a026c3df897712fe0a1c1af8979096a1ac433f801512e61d3c07984df1e3a184439f8dc512f611242968e1314aa044436a8941084e1ed406388b281e725dc25a897f0d6219fc13a409b92fe02f4143835f12f212d4358877b002a26142ef875703ce0dc426f894b0366026c4bd852d0b7239cc2b785851282073c76580c7020605bc27d409b86e21d5c4b9873b06be25e425a86b10cfe09e4267851d078e03cc4ba809b0ade1df448a8917105223243838c0300aa1e5c179895f0be20e5c75d409b899e13d4720809b084e2a544af8bad05fd06ce03385db0bb211ec2af857080cf019c0e3819d053503ae0758976817b02f40008f2912ed02f64bf867f002a25cc08289850e921d341b888b712ee252c3f688ed08ca02f44c186b1167e25d43b9826d0f5e1ec436a870911e228240d981c90b9a172c0368481097a178c2b787848367260c0b9c6b10cfe12d413a40bd930a1194082874d116e252c1b889771bca2df436a83a90f6216cc05e84b51ca623ec47c8875119201f42b785630bd61204299817280fb01f41d8840712ea06cc4218940817b07242e685cb00da120425e859f0bc50056082897f075e02f44c18287051226143a48b7d1bc219c41b888b712ee252c3f688ed002a085c1ff401592ee0ebc00a829900fb01f45594299896a15bc14c878900fb1a8c03e8c0285333fdc1ff894110e606cc46485f11c3e0a7a0b9c5a512f100564af817313da0a64151859f00290a8e26084810b96163c2f442998d8e0e7c1db87ad05ce17341f9417392be2fcc0b990290f16163c240428980022a944bb428793061edc0758a82817b0ebc4b9897f017a25dc1b88f290f7e16c44c2873b0eae19fc358835f096a25e40f384df129609e44bd8adf0a5a16e448f89251ce6365c54888890b0215cc36c8d09099a3e9c4f5820f0c6d09e61af89790d621d5c13c891f14121df42b78585058609fe063894084f312d4358867f0eae1e6c5fa86e10b6616dc2de8dc5088e09e43888c4d085616043be8913110a234c75e427997ea16f42db87570f361b8447888f3141222143be85810bc2407c37a41e79d123f7447784cf166d02f64bf8001130a25cc33f86b103ce1d343a785a10f560d7c25a897904ea137c78e86110e7e37144bd852d0892295441581111282109c21580c709ee13ec261856f1ce216ec05e427592e623b46e641e7800226141d78105116e252c4768b91167e21b44388975141220a41f5878518061c442b781c9095a079a043c977000226141d783e912ea1d7404383fe84df1eb43d886d5075e10ea043c08710d909b634083eb0f5e1b541d488db0ec109ae6d08d0a84d30e9417890290f160fdc240423f8e561d5411f4257930a1efc3a4400f8e7e08dc192890d13fa0d14070897b01ae245c46483770a4a003c39585230b66351a007c67b046e0c9439f890d1232244c4fe8a011082227c5a983451b2600ec07087210c3225ec5e2853d001e356c4bc422786be25e2100c36f0f7e2c9c7cf41d38d461ad43c483a512bd02e622486730c2210b405c8340838b08143a64137826e10d20e0c44907de142426580df14dd067e26583ee828f14ec51540f589ae3462061c1c503a5022e04589788007000c0cf848701ea1e22045c08b074e25da045c1c112ee16a43e1819f0f1e2b4c59682010ed2030c7e686d30942051c2268fdd011508062d4878f04ae2b4a045c5a90f86) (ReplayFast.packedGroup 6 0x6401585a10a7212d4040839b076621c48004081837214e4012894b008200344bc837700c625ec6e28a510b66035c7818db880c712d429c80411cf2048c445401992ee0094476894b001a25e408287490e9a0dd4043839b06ee02ec247897b00321cac3b7877109022c840ff401988921cf429880bb0d0a00344bc80ad0182260c031801912ea06b4197819507d23e844a080810f621b542ce86b90b6608f438484c31661030666d85fe80c7112439e853100821a140068979018a00640d081ad036a06944a0859d0bda178c2d984ad1cf2220444288a7140223cc1f7816d0e22132c35b8a6e8033112429880410d0a03045cc840710de203c41d88850232348473c80190972018a05dc685001a25e429c81b9024a1cac3b7877116423a0c470408792ee00944a5897f010e014e02987730ece25d459a8982810f25dc012800d0e921fb44bf81050e9a0dd44a5868511da25e400b86b1010e119406187550ee2120440a8bb90b32246425688750176178a061c977004a00343a487ed020a1d341ba897f11da005c04384650d62252c342897904de02b43d785cd09021b541d481ef0b3212f438485e311f6030c43a8a3d1281031617c8235051a33ca060c73d022e202c4538f991c6d018e06d89f501be1f5c17c8062817b14f42a28979001a24b2059c36512e624b41bb8fdf12f612ec2e2872b09ae1ec42908409031d02b62e5858d011a30343d8405392961a0c0dc88ed0582054200bc2870c52260c00b8977000226145be8045125a0034012897912960814076859b038a034c2ff902106ea133c3f6897b089a14c40298481156e127436784fb0bc6257c05581a1041a28a2029c46506961172022c54b0009005e143867f1306005c292854b0a820814496897b12f2131421680450ade168c2c7859f09c6250456a8481114202d40e982f113e62f4431b895f0aae08344a54045802e08144bc854112f613142a5892d0a4a0a1c4c180451fa62f44450855713e6252c2b68c7712bd011605580b512820e9c0ea81770f161e3c2548ad4802f0fe41438629130600146db892d12e601142cd829712ea014c00b80b31295014e2cd83a516c21b3c56a8156802f0104192859b09b619fc4af808b0d6a0c0c106894118ae20dc41c89fd10ba07c44258a9115f609c402982ab055e242431b8291002e109c09d8bc509e613ec10584c301561f92022c629000a24b4143898312f202b405e81850f161e3c4c28ad5008a1b3c4a580c112bd02f64c189790c52001449683a512be02f44a580c180820c0c7fd40bd930602ce1b780451bc22612056c629000a24b429b842d050e260c2b785a30b1e167c4a08ad5090202d40e982f109d2257c45089f3170615b40b5894a814b17b42f4808d082a2e6c260407b92be0e944ba82eb0eda163c2cf82f10901015e002892d008a252c020802b000225dc6db897f0cfe25cc39d80e30d6201ec37086d9014a02b405e8bf50b6602cc4bd85310b8216fc019805708ea31e4440830b13fa16243f940bd8d6219fc493891f1246216c5488829054a18dc3918ba5041e34a412e826281671d5c0008977125a02cc4bc8537045225040ea85ed0bf615bc2568d6081671d5c39d800112ee133c08f851d002215bc2c685990efa120448689fd04860c8c09c8974815b25fc35880e30eae1cec4968427085a25e4056897b099e04fc2b7858d0b321df4240890d13fa291c07240ad8856109c35880410cfe1cec07080ad0b8216fc61a81df09721c4477288fb10b608bc5d983291f4d02b63ab873b17ea3bd405940a580f61b844bf86b112e6038c3ab867f0e7600044bb892d078e0f3c3cb8975006602b4405880d1022229c5488a0905ba34243be80c50ade0294213842d12f204fc279897b098602f2052c97f125a25cc07186e1079e00cc3cb873b014a0a944bd8721017b14c42824033808219fc10784311d7e236446b8841110e348c019870108de11d42988a18815b1e5c1d786e112fe1ac43ab892d008219fc4b9873b12ee02b4213842d12f202cc4bd84cf023e04fc27b89410ade02ac3be89191226245442088d310523424062819b021e118c0d080cb0e2102ce29880e1022a02ac27b84fb098615bc7588504815b1e5c4b983cf075e1b64370897f0d621d5c49680410cfe1cec4bb80a512f614c40708117022a06840658c79095a12e425885e31a1629bc0df87cf0ade368426581590c2a0a4a052c3af0dc21b544bf86b10eae19fc4b9873b125a0294440888b110622144fe8841152228244798d09054a18dc3be80c50e4608342b7834512be08b412e8711095a06042f18bad02120eb2052c4fd12e60f3c36c86e112fe1ac40718757125a010433f80a512f2271408f8447128211bc25c84b10e02342c5378da10af21df448c89131082234c13382a510a23c1439080ad027a0262052c0410cfe14dc628855b08e901ee4bf86b10eae19fc4b9873b000225dc49680bd101e20ec42a8885113e234c03d897b01820f1c4ba80b312f210b429b80d1067e018405240b392fe24b44b9867f0e761ac405e883b11a6342406083cd018a0ebc442880f00822714267811f088e2504075810f015602b405984f70f9a109c68584b908dd03ae0d08d9101970bcc1818421072e257a062c33d00760c045e240c18e761d5c568407b8cfe3424020873b0a62)))) (q (q (q (ReplayFast.packedGroup 6 0x6244a08399061e25d2027c00d003e25cc1ef8365001e15044bd820512f214943df897f002e014c4548883009e252c0208c510892016c3d987b10e961cb41d5405b801a007c4b98365020a003c2a0897b0a4a08144bc897f002e014c44187bf07be22a4027894b00823144224849508c210b433f8475096212e435885dd0b9a0d8414182f3175a01a44af82a10ada08340a1808311b2235c05b80b512ea213c3f180d11119013e1ee81b1181d007e007854112f608144bc8525001a1efc027897f002e014c429801e80a710b426289f1152220d427180d1054a02dc05785870c25013e19c85510236252a00fc00f0a8225ec1028979001a1efc00f8fdf1882252c45485511522053a00fc00d001e15044bd8339040a25e415985250f7e007c4a581f3006b25fc017c42d0cfe1d0407084c5008235ec05b80af016a25040ea80251136229445088a70fce208c4f98505022e11d4152817d09721c8c2094025885a1314271856f0b0e056c46788d7114e221c28284750b6612b42fb401f8f7e155a00cc7bf074e061481485630901003e00687bf00320bcc012897f0aa2252c181830b05f6257c2598983006a25046b582d11f3e25cc3a3801f005e3f7c029897b0dfa14f418e897912ea15f43ae800f0ef900be00f800d0f7e00d44a0801905e600944bf855112960c0c6b58f9f0e8e257c168837f0802091c01782111e360a9c12987b2803f00343df803512820064179802512fe15444a583031ad63e7c3a3895f05a225cc259898305f60c2c08286d500a60ea41cf81c30842309c56683e303a2017436684bf0122013c00f805a80a7252c0208685096a14947ef873f046e25ec29e89790afa014c23a8d6911021c8452040538d0a109c2178047106e23bc15e84510e0d011e11b873f13fa28045178a1f0c322f1201ac02512fe003400c87bf0aa2252c181895f0966260c0208685096a14940d782210b0a2334462853f0fce22142238475084e00d4224897b0a7a2e5c4bc40358f7e1544031402580320bcc00684b50a4a1efc08286290cfe00942ab894b00820c0c4af80350daa0ea41cf803712f2011c4a0805313061d9c1d2878b20520ef2029c6b10442330c38340478f760e8c7c981c30842017c6138acd07c6013c0e8805d18961b4201bc95f06be04844c189411ad61d9c15c8b110f1500d600c800d0f7e00942ab894b0606257c020802f0a7a3c6c4bc835f0242260c4a0876705e20ae4240402f803200343df855712960c0c4af804105e614944bd844d08021d1c01a803712e6038401783af07c20f64509897512820c940d78be8805f1ecc02387ae804b19fc314801905e6003429287bf0c2200944bc853d12f6112439e802f10b2238c3298f270daa014c4a587ed0ea62e2c4b9405392f600343df836f006a25cc07080530342108c02cc3af07b20d0c192897480a719fc0708fbd00b201242d985bb0f6608643f940498fbe36e201bc3e30f66064c21140358f7e0d841f88048805f25ec224800d0f7e041444389f912960dbc01b8973006a03c41b083f1009200bc2eb40378892221c253873d1b5e038411c823b006d009600687bf06be014c4c188d70ece09a43f1895f16e60c0c4a0894b074e080200cc00d096a14943df81050032252c2a8855712fe19cc30880bb015a260c3b3808703a625e42a6870b085a2e0c36a8111119e00943d7831d0ca2193c4fe8973075e0f544ba40bb801a1efc2a8897f0aae184433984b5020a23bc47888f3114e2804548888500a625e40b2897b1cf2112439e8591007a3f8c0b6865305b210ac75681c080a70d7c5c189830ece074a00cc4b50a4a1a14020801912fe02ec4798053110a39e423a897b085a14f44bc40bb803225fc0208685001a12d429287bf015a260c3b381d3010e25e4090842d128211d41d388830f1627c45488d78810f14f404340ad8d62300a043c7bf0f221d9c0e9870b0daa092423d847f0b263fb436983a50309014e00c897f00821a1400684b50a4a1efc47d88f31082221423a842d12f214f40298087130602b42c985a504920e7c24040ad808206141d28c5712bd021e00687bf0a4a00644788a090d0a12d44bf805307fa23e446486b1044225040e188150f0a03dc3ae856f12be25d40a48c2680a725fc25a87550ece3a144c1401980821a1412d84b50a4a003400c88f3110a27e423a8447084e014c031c34d0a29014e00c88f3110a27e447c88c911e2282447789fd001a12d429287bf089225ec29e897900a6018c4c1857d0bd616cc04081550f6102061d783df07b225cc6a0897480c723cc44289f9089225ec3b3806319b6139c2e983e10f61018e47d87e714c60e9c5cb89408033006470e805380821a140298247002a08b4223822504cd014e00681050a9a1efc18e897512f212d4292802512e60c9411b81f7106e20fc4fe88c916860ebc6f287b3130616cc76440258f7e0d9455180f10e5a144c6994019801a1efc29e897b089a386c36a80151fbe25cc1b28aa300922ae4078401586fe0e6c049400d92ee00340128979129623b400c80bd040a25ec2268041002a014c4bf80630101014e029894a81031a141bf839b010100564bb8025129600344bc801900821a1410280bd089a25ec4768743002a25fc031837f0103024c1c486d5045a0bd4729401992ee0094476894b0d0a) (ReplayFast.packedGroup 6 0x2204477802f19fe3f8c60185810ae61a9c09b4033853a133c58981d90011007e1bb8679096a260c0038977001a24b4299857d06be25fc763894b11da007c4bd8e6312e613ac11b89750ee600bc4fe8a01004600cc36a8e5313c223e47fc88c9186500ce11b85330f5e1eb41d785b3168617ac39288cd14a6210422b8266805f12d446088ef0bd6387c72940238e7e27f450086590cae1b546868ba4803f260c2be85330cf212d426284490e7a39c42d9801f0f621eb417786d50726394c7408e230d2223bc478871b1402282412a8d311d59007e39e8533096a13144c1857d089239c42da85bb0cf21dcc3b7877112ea12041708bb70906243448986a71402221400cc88f04aa407c3f94007801a24b43df83711d6625e400f855106d2252c33c874d16d614942a5897b096a1314224873d000e1d543b389830afa39c42d980f112e608dc02540078f7e00344968371003e0da45b5897b0e7a11247598979098a1d342a584b50a4a00644c1857d1ce216cc3d88acd07b2075c4ba800705c100663df800d125a0dc400f836916d625ec39e84490e9a152c29285510cf2252c75989790966003c4af8023085210bc0178033006e0e4c03583e100321ec44a085b30bae382c2a780b0806f1c8c4bd873d08922a8c3d787ad049225cc1d785b30a9e08dc03f8e0b179e02541a4403386061cf42248027110223bc80f803315461eb44b985b3046e17bc12f40338e7a112425a86d507261c2c32982cb0d52238c756888904bd00be23e847f1f9215941d385ae804f1cf422488a71402362412f4023889213147f58fe2803f00344968eb312f20dc43df897f000a0114292854512f60d7c21684b5098a260c3b380b90c06155c4a5800f09c622844f9856d12be0e9418c8ace801f15bc2bf86050f1500363c88105001a1efc007801f12f600bc29c84b504ae1d34338836f12960104019804f12f2008c4bf835f085a260c23a876711062a4401b4023820a0034007801f12f600bc019804f12f21efc6db81790e9a0dbc4a5879104ae19c44b980bf0046120402c8837107e27f404080270b66366202cc23700820af4133820305e60c0c4af863d034625046b58b54804f0414006800f003e25ec0178033009e25e43df874d06de252c25a853916a223245cb894100323b244c1402392e61cfc11b8979020a05e402084b50a7211f43b7861d097e008c01384f90e66016429085b30baa016c3d782730daa041c273806d1ba21914037897504060af41698837107e0f0c4438c99008d016e20480811f9221644c188c91d91016628c824501f9009e26b80f50146147a011c76f08fa25e40208539084e110423a8023004e220444589fd0fce21040408b9704ce1ec4139894105e617540e1838c809f1efc6db8179099e294428187950256028c6b14033801e00343df802f0e9a0dbc4a580410f22095c3388db712e612d429c801f12f6111c1bb89f9017e0e744458883110a25fc78d87e7152228244798d3500661d9c3b7898309020d7c35880ad090625e415f870706160bec11f8a6f084e1a52019c5390082111c4fc888b0fce34d418e8975110a23cc4628883152225fc1bb84b50f5e1eb456684090b66145c037803712f2013c4c1875d0d6202b46848e7304421c1c17d856f128200cc5e2805a809f1eec49b89410ade087201bc04106be15b44c1895f05e200da017c00d003e25ec2e287bf005e1ec4566800f03ba17ec047808d09360f7c3d681050f22095c3a6836f129602cc1ce839f02f21202017c01f12f61714007800d0f7e1e44395876f0ee2095c3a684bb09020ddc1ce87b3159a103425e85fa803f003c00687bf0f2213f4298801f12f236dc12b874d12e619c41b780e10e82252c0208fdf017e25fc01786b100ba018c2ce81d50bc617b425685cb009e2824034805f08120164538805a80d31dbc11f84990901018e7ef80410e820384298894100c6045408b80ab02b201a4232805f0ee236a42404069875e0f6402c897510a60c943ae81e880bf0ff423287b100be17342e5806d097a1202031c6b11fbe01043a080e10a62202c406881113fa229c5488a09104601640318475084e08fc3d8805f0b66174428284c309e5018e4a086b1095a12e4258805f0eaa1dcc11f8975084e0f145a98d4b0f0615e4537405f88ca0ff43d883ad0b96178c2cc848080bb25fc02084b5008601744a081af1e06088202ec4b512fe1ac40278a0900ba016c2ca8f930ede0e7c124405d896a202c40889fd104620a423a8707084e1b5411f80590f5d016e08a8117015606843bc404f90a620344418059022a11d423280ab084e3e4c27d4043896a1ac47c78d6b00aa03dc478402f801e00343df801f1b6e25cc3a6836f12963f7c05f897f00821d0407089790a6213f44c180170ece03b43dd824912820e7c0d78481022e40a42d2880b081224dc45387b10986324200fc00f0a6200343df84c5003e25cc0708043017e25fc33f842d009e0dbc4a580411af602d44a0802f1306005c1d384b5030a15bc6b4402f8a620d7c029802e809f003c734800c805f214c0174043803e25cc007800d0f7e3f7c021894a803f003c00687bf1b6d003e00687bf001e08142a0897912f6007c4b98365009e0da407885b30bba170c2e685cb04be0d846af88a9175a27c4504895f00b6260c66d8ab280b7)) (q (ReplayFast.packedGroup 6 0xdfc00e897507622e444378871107620a47298c030daa1a8c1238d03077d00762678773087212bc6f84019801a24b400a8525000a004c2d0852d12f6054c4b982c7129614cc4bc800712ee0ddc2758dc512ea1e9c0194015800e25dc006892d002a25e42a48005003a0b1c017897b003223b400f4019803a00bc4bd873d001a24b4224801512f2152400282c7129619e400985a1096a1edc4c1800712ee15bc2c2850b1282031c27d801909ea109c4ba84c308d613ac4408973114e0dac28380d7009900662b7850b144e00242c289410ae6160439e84490cf212d43b980310b760064039805512bd007e39e800d125a11244bc8549000a0b1c4a586790c52004c2d084b50f6e260c00f8823104e20a42b08e7902da300c01c86b7004e04dc2658e70806312d42b78585144e142c4a08009018e076427d84c3084e2fba017c00d125a00544bc8549000a0b1c4a5801d06ee004c00389771e6637144b987a709d600cc4ba4027801a24b42a48005058e252c1bb80130b42001c4bb85b3004e169a00fc00d125a152400282c712960ddc00985a1096a001c4bb8915118e17ac2d98dc512f6009c00987b71d8a260a00ec00d125a00544bc8549000a004c2d084b50f6e260c00389770736113c1e8894b11da0dac34281f50766113446384cf031a2c4c4a080c71e3e13dc018856f014e0e7c2f582470b6607ec6128008802b003449680130b4212d43db8983000e25dc1af857d12fe007c00e895f060a1ae45db87850d0a19e448a894b10521434386844d0daa005200fc0130f6e260c2d0800d125a0d7c4bf857d096a001c4bb87910e4a1c5c38e84c50992131c4bd81530a1a25cc4a588ed0d0a00dc00f88291ca6300c35386b7112e223c40488b911d6171c2f588c113fa078c07482370dcd007e2be8915118e34c43be85eb0d4e3c6200ec0130f6e260c2d0800d125a0d7c4bf800712ee1e4400e8427003e25ec2a281530a1a25cc4a588ed005e0e6c28a83ed0436088c31e800901de058a017c4b5006e1a144bd842f0852109c2be892d06ee1cfc2758237053a25d4017845704ce20dc41c883f13fa07844f888c9179a06347d481ab1fd21f5a017c73f06ee1a144bd835f12fe15f425a802f0a9e18f401f818d0bd625042d980730a3600243978f64807f08dc39f88c1119a2804420865704c2183c5f34037877606a42028a5b159100be34284b50032394c74c86d7112e223c5378285117200fc2e38186803f0074214842700261edc4c185a106be25fc2be84b5000e25dc00f867908921cf473885bb0b6a009c4a580c902e9009e2da85bb0e7a112433c84b50032394c74c86d71d5a3ea46ef901e803319e447788f3140222140b68018803f004c3db89830b420d7c4bf857d096a001c4bb839b08b60fb44a588ed0d461a145db401d80261edc4c185a1001a24b41af897f0afa136c25a84e31142208c414801d12960dcc286868d043e25ec2268561002a0efc1fd86d50d4605fc179870c803b004c2d0800712ee003449687b7130615f4271889f118a2e340d48fa9114220a4411889b06be25fc25a83090d0a394c6018d6908d61b5435386b70072111c00a8e990c9a193c2248a6f0fe625ec3ad8e63144236844b94013801a24b400389770026007c29280bd0a92152c4bd8979098a00744bf835f085a260c011894b2026257c3b384b5004e138c52988a10b6620a476c87ac804f15bc2bf8cdd0f15008e1b983e6803b3b1c1b4836b0039007e05f800480270034496800712ee19e400980051d8e1b6c4a588ed12e608dc00f8027130613ac4ba8773005e16cc2e2897b0892008c41b886b11de099c126803708d21c3c36a87af075e2e4201bc4490e7e08dc33c8d9f075e0eec1dc87af0fe61b5432c870f0e12238c25886a71112067c447402f8f621eb47fc82ef0daa07242fd84ad0e1e07944774027803e004c006892d000a1b6c4b9873f1d8e252c11b800712ee23b433c8767004e25e401780370b6617144bd84491b3e097c1d788ad1bca209c36a8658806f1d9c36d83770f621eb47fc82ef0daa07241c985fb0bda11f423f861d1f9215bc26089ed01120e0c6f584c3006e035c290812d013e136201bc73f046e0c84772885310ae27c4413865908ae138a017c73f046e0ddc294897b0b8a14843d68ff901ae1b541908ee510ae117c51640278ece32142cd80a9018213042e5808c803f004c006892d000a1b6c4b9800712ee3b1c476894b06ee007c3b380270a6614b44bc897b1e2600cc4a0849f12e9009e006892d003e1d9c00980051d8e252c36d8973046e001c4bb88ed06ee19e401789fd00460334224897512f600cc4bc80270daa3c6c3d78cdb075e1e241d085e71281009e0038977001a24b433c801f0026001476388ed129600bc50089fd096a1b6c4b98e5313c223ec47c8ff910ea23242d98fcf00f9004e006892d0cf2001c4bb8525017a15242a5897b12f212d400f84c508921cf43b380371d8e252c476802f114e2804013825f17ee141c12a816d0c3216cc2dd87b10f5a0bbc36a83931ca63a042b288f111e629bc3eb856f13e222142448429092e004c246403792f202e44bf402f8ece23bc0178b011805007e4c1800712ee0034496867906ee007c4bc8549140e2e840028973129623b431484eb046e25d43b9803312f614b42248023106e) (ReplayFast.packedGroup 6 0x25ec2dc8fdd19ca113408284b512ee0d9404e801f0e8600d427884ef004225fc172867f1c7a1ac42c28d9712821b541c7824b04a2252c0e1804302ed0086276874306fe10f428880931b4a1a7447f401f87a200aa008c539020a001c4c284b5000225dc29e84cf004a007c4ba8763004200ac019897306ca0f441bb87370dba371452885b3033a29f42ec856f0ad200440af81688067001c4c2876309fa00044bb873b15fe0f1c1218855101622044908215190e33bc67683d114320dbc4fc894a8043001c4c28025003e25d43b184cf0a7a13f429c800112ee29dc6db836f12e6252c39d83250082355c01082430fba085469a8881059d0096267853d000e261429c84b5000225dc06b851d14a216cc0cc844706ee00946db87490aae02fc4b98671129625fc39d80dd008227e40c38881110a06bc0db8243118a25044ba8d4711263f1c4c14025800e26140008977150600ac3ab83d1082e103c1b78365129625cc4fc873b1102090c52389750f320e2c36a81f9048d007e29e8007130a00044bb801f006600ac4b9836507a62b1c7e8832f1e420f4476780fb1e9a110c6e28199155e176200fc53d000e261429c800112ee29dc6db836f12e6252c0208021022e04540d081af0156250478f8ae30ade260c012888113fa047400f8e3d12fd008629e81051016204408e8823017e27e422389c4803300cc0038985096a14e439d8339000225dc4bd844d1fba00842dc8557079e252c00c80410d0a25fc01b880b1022203c4538a471046231428284751b721c74265842b036e0ba201bc007130a00044bb855712961a1402084b50a72085408b81af1282224c4c18fc71c7900ce003898500022a0c3ab80251102222c4428a4703161f9c4628215006625ec0108d8500a20f3436c85810bf900ce29c8007130a000454184b5004a22144628221128223cc44587e7110214f4015803307a23b3c08e894a806714f401584cf000e2614000897707322a0c25a853908320dbc4a580410d0a045402a80ab12be13dc039814b087a0022012c007130a1d5c29c81050e760ce40008977006627e44a5836f004a137c29e897b004216e40c183cf0092229c51b81b7118224840288d850b0215cc7484025800e26147ee83771fc6109c0124033820a0ce40038985000225dc223803312960dbc01b8fdd0a7a3b3c3ca4037800e2614000897706de111c39d84df039a0e5429e897b004216e41e78039006a13b401b897f06fe2c7c0f688af0e6900de25a85390cfe38f423a803d1f8d00d6003803712fe19fc01a4039888e001c2138455006a25fc01bc37f020100d600389850eae12d43588e3d1b2e15bc2c286d51282024c7e68f808067001c4c284b50a72041439d833904b601043428475084e00944bd8fdd004216e400c83cf12fe1ac471e8f071f8d009629e84cf1ac900661cd812e801b25d419c8007130a00044bb84db0a6e003400c8a8306be12d44bf802512820e64017894b0026202c408811d10462f4c0f9402f896a15f43ab853709b61cec19c836f004e1df4739890d1232244c48a89170b7a16dc52387e7110a227c41488c9042a3a2454e84a50342111c017803188523a443cd8b5b0e1900be29b89ad2019009e35186b904b2257a012c1af016a0adc6c68112803300344ba8007130a00044bb80191296154400e897f151a250200cc00d0a6e001c4c28041002620444118019085a1a0c5e14019800e26140068013101e2314408882305ba202c500853709b625fc00c868504b60ce4253844703e609f411b8a1f03ee1e5c03c401992fe001c4c2800d002620344f8880b148e25d429b800112ee009c00c842f03fa40342b7814d13050066003898512ea006400680131016291c4bf80271022208c40689f1101e010429b873b005e0f341e780250ff204a443f8237168d00be39d8343064238b41408329064e08cc3f88cc119aa27d440c8144804f1cec05b80af004a0d0c190827d0e3e08b478282470b7a3a7a012c73b079e342c7828edc8027010429b873b042a045469a80b7015e3c14190826b068900364ba801912f614dc0038985000225dc2d885410a8e1d241b78671129601040068941016a0454405880d002625fc08e839a80272a444f88007130a00044bb85b10a6e10b46a18ae11fa60834030807b130500360038985000225dc00c897b0a8e0dbc4a580410a8216c40ea80251306007c4bf800d0025007e3a48671000e26140008977073609f411b83af023a032c41b8266802714dc00380131309006629b84db000e261419c800112ee13f4262844d002a16c400c8c410aae07cc4a5897f008210b46bd80b51282007c4c180258b460a5a00fc007130a00044bb84db09fa11342d88557067207cc4a58537006900660038985000225dc00a85b10a6e1cec19c88b111521f9c4f88019130606244a081d5003a252c020811b022a25fc05b80af0d06009200ec36f02cd00660038985000225dc2d8817b052e163c2d18cdb128225fc05a8834802b001c4c2800112ee16e403a88951306229c14b88c10ade0142009c42d0eae1ac41a3877d0e422ea2006c0410d0614dc216856f0b0e162c4a081d50bc612b423a888313e22a446a180611a36056a003c0130b420034496800712ee005429285330a5a00144bc897b058e054c267894b11da25cc58986850032))) (q (q (ReplayFast.packedGroup 6 0x6c563800b084e10a421789750d12196446e88df0011005600885b3000e261400789830eae00144968377000225dc00185b10a82148428d85511b6e035c26b894b12e6047443280fd046e355c41b83af039607dc06589748023003c4c18007130a1d5c002892d0a6e19e436e8737000225dc00185b119c6249c48f89251246216c42089f1141222244138d3104be25ec2a085511b6e252c4b98237145e278412686190c2e0f341e78d0b14de3b8407f400f800a24b429b8679000e261436e8737000600044bb800f0a8225ec22484c50022252c0208fdf12e60d9411589750ec600541f780a1005209ec45683cb1046209c2bd84710cb20b240b68485097210bc118800b0e4629bc3f987cd1dc2050404c4015800a24b4001800f0a8225ec008894b1fbe25cc0038985000225dc1b2822b12ea010422485370cf21b7439b85bf0b82004c005865911ba238c41388870af611c424284b9084e10bc46f8009124632ea004c005125a036c5e780d7000e26143b1800112ee0d9436e83af07920d6453780150e620ccc19886970d4600247b2895e802b29bc3fe8da28017035c1168231046a0d6c1ae83330662304c004806f0016368a009c041089214dc33c86dd0e6e38dc6028077110222b411a857b08e2209c24284b9066d00460018007130a00044bb85b10aa1003e0038985000225dc5438007130a00044bb80030b6236dc4b98005125a1b7439b894b1fbe25ec00785b30b92336c0bd89750ec60f1c65c8a3b0f45003e0018007130a0004002892d12ee16c46db897312963f7c4bd8547008214dc1bb80a50a42168c06b8941023a02d404240058cf2001c4c286dd0e6e00044bb80030b620dc4022854b03b62dac3a88db712f61a344b98449129608dc09880e711c6260c44482c512f201dc12f80d70b6604cc13b829a8007001c4c28003125a00447ee8545000a0b1c001892d000e26140088fdd0a8a00141bb829d001e1d5c000897706e2252c00989791b8a133c7998a510b66019c589897301ae338c2ec8009046e249c2b4885b03b20e02009c007130a004436e8737001e1d5c25a85330afa29f428786b70d4e406470d8e9711e100460078007130a00044bb8003125a0dc4008801f0a9225e4158835f12fd00460078007130a00044bb8003125a0dc41b48a05044e25fa007c007130a00044bb8003125a0dc425a898315062dac4bd8fdd0a5a16e40118369140a252c4bf8979085a404c262895f14a60e942b78c73001d000e0038985096a00044bb801912820054001894b06de00444c18a83074e155c7d88679075e01c435187891f722b52008c0031296001c4c280150ec600644a0801112f2041400089770afa0d7c4bf80130efa282400889790afa001c4c280150ec600044bb810500322504001894b06be25fc009877d121a1a341b788f11d120dfc01689730516092c21940138d461ae450d895e8007001c4c280150ec600444bc8539096a010434280030afa0d7c4bf8013088e129439b86dd14fa007423a8429085e008446188f11ace3a2474c8026804315f425a85390e6e1b7453e85b70b7a27c450482a90efa1a9c0ef89eb0462008200ec57d0ec622044418885148e28244628ced1a621df46b38026802715f429c89f90a7e220c44281a7141223144798d310efa351c35386fb0b6e077c70d4003803225040038985000225dc4c18a83074e004c001897e80271a140208007130a00543b18019128200444bc8539096a00044bb842d202611d44af88811116220c16889fd10ba291c3f381bd1a8625cc12080131a6a081c147832504121b6406c8c950b6e1f4469e4015803225040088979000e2614000897712ea00744a5801513062a0c0bd82970eda16ac2cb848119b60bc44bf901312bd00564ba801112f2001c4c2802512e600744a586850a7212d42be835f12fe0054010823707360ecc42b88c7114200346b381fd10a1005600889790afa25d40038985004a25cc00a801d12961a1429c830b05f600ac00680dd0fae21f43fb890d1226221444f89f903fa112c36e8046805715f43ab885310b228244648d310efa351c013c6a718dd009600e894b000e26140008977003225041cc801112f20d9456383d31fa223d4116819115060d7c4bf802105e60c0c20d895f0c7a0582010c57d0eae1a14020853904ce20e441f883b141223244798d310efa1bec70d401d800e26140008977003225041cc801d15060c6c008897906be25fc2be8007130a1d5c000897706de14e425a8973004e1cec017877d1ce603744868913122a245c2db8a47110a20a44648e891ace2b2425281a10216111c018846c803300444bc8007130a14e425a80010afe02d40d182b701aa252c461897f032e033a008c007130a14e425a800112ee136c008897b19ca3f742dc801912e60d9401083690e96155c4bf86711296010401289750ec600ac4c18033128206bc2f988c1119a291c3f3884120121e7408b8da7075e035c1ae822d007609941038da280670b44045402b804a25d40038985000225dc0088fdd003225cc010855712960d941b4897f1c7a01942c2809a804b001c4c2800112ee00447ee801912e600842ab894b06ca1d2c338836912fe04141e98ac71fa208ac0c8804313050066008897b000e26140708cbf003225d2010c007130a000454187570022) (ReplayFast.packedGroup 3 0x25ec6728979012e0aec21680530ade161c2bb89411152220c478891f03aa11d425684b90bee16cc3d080df021900160018007130a0014496800912fe005c02b85250a8208144bd8979174e014c46e4009800a24b41bb8007130a00044bb80030b6200244bc82051b6e25cc005894b1fbe08dc4bd81470256133c52885b30b92140c59080a307ca06ec4ba400b86de0c5a004c005125a001c4c286dd000225dc00185b1002a25ec004894b1d4e25cc62080e1116228dc42d892104820032004c007130a004400a897b0b8200144968537001e260c74e84490eae19e436e8737000225dc0208fdf00263a044b980d706ca)) (q (ReplayFast.packedGroup 1 0x16c4002855700120da405f8365056608140f94009800e26140008977000616c4002855712961a144bf8045002e24b43ab86b10082015c2928541040a) (ReplayFast.packedGroup 0 0xe261400089770006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1568646 : (runProg 6 (evenMask 217) (s1568646,get4 s1568646 0) p1568646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h56 h58 h64 h90 h100 h122 h123 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s1568646 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3413,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z859,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2471⟩,⟨⟨(R u71 Z361 71),Z3652,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1018,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u56 Z2660 56)⟩,⟨⟨(R Z544 u67 67),Z3837,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1194,Z2191,(R u56 Z2869 56)⟩,⟨⟨(R u7 Z719 7),(R (R Z4029 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1473,Z2343,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,(R u65 Z64 65),(R u65 Z64 65)⟩,Z906,Z1656,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z424 65),Z3712,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1072 u69 69),(R u101 Z1937 101),Z2748⟩,⟨⟨Z577,Z3883,Z577,Z577⟩,(R Z1233 u120 120),(R Z2221 u123 123),(R u57 Z2926 57)⟩,⟨⟨Z758,Z4070,Z758,Z758⟩,Z1536,Z2370,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3515,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z943 u3 3),(R (R Z1760 u97 97) u100 100),(R Z2589 u122 122)⟩,⟨⟨Z470,Z3758,Z470,Z470⟩,Z1124,(R (R (R Z2060 u100 100) u103 103) u120 120),Z2772⟩,⟨⟨Z618,(R (R Z3962 u26 26) u90 90),Z618,Z618⟩,(R Z1363 u28 28),(R u124 Z2255 124),(R u57 Z3015 57)⟩,⟨⟨Z785,Z4145,Z785,Z785⟩,Z1563,Z2401,(R u124 Z3302 124)⟩⟩,⟨⟨⟨Z293,Z3593,Z293,Z293⟩,(R Z992 u28 28),(R u36 Z1828 36),Z2630⟩,⟨⟨Z503,Z3789,Z503,Z503⟩,(R u71 Z1163 71),Z2135,(R u56 Z2815 56)⟩,⟨⟨Z680,Z4000,Z680,Z680⟩,Z1425,(R u101 Z2307 101),(R u57 Z3117 57)⟩,⟨Z807,Z1588,Z2436,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3430,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z871,Z1633,Z2485⟩,⟨⟨(R u71 Z367 71),Z3658,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1022,(R u37 Z1908 37),Z2677⟩,⟨⟨Z548,Z3866,Z548,Z548⟩,(R u56 Z1200 56),Z2195,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u7 Z725 7),Z4035,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1490,Z2347,(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3481,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z914 u90 90),(R u36 Z1723 36),Z2541⟩,⟨⟨Z436,Z3718,Z436,Z436⟩,Z1095,(R u101 Z1941 101),(R u56 Z2757 56)⟩,⟨⟨Z586,Z3940,Z586,Z586⟩,(R u57 Z1251 57),(R u36 Z2225 36),(R u121 Z2939 121)⟩,⟨⟨Z768,Z4074,Z768,Z768⟩,Z1546,Z2374,Z3246⟩⟩,⟨⟨⟨Z184,Z3527,Z184,Z184⟩,Z948,(R u36 Z1773 36),Z2594⟩,⟨⟨Z481,Z3762,Z481,Z481⟩,Z1128,(R u57 Z2074 57),Z2796⟩,⟨⟨Z628,Z3980,Z628,Z628⟩,Z1367,(R u124 Z2265 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z791,Z4151,Z791,Z791⟩,Z1568,Z2409,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3613,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z996 u28 28),(R u36 Z1836 36),(R Z2642 u123 123)⟩,⟨⟨(R Z515 u3 3),Z3805,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1171 71),(R Z2143 u58 58),Z2843⟩,⟨⟨Z687,Z4009,Z687,Z687⟩,(R u124 Z1429 124),(R u101 Z2316 101),(R u121 Z3136 121)⟩,⟨(R u1 Z814 1),Z1592,Z2444,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3436,(R u1 Z38 1),(R u1 Z38 1)⟩,Z883,Z1641,(R u57 Z2490 57)⟩,⟨⟨Z386,Z3665,Z386,Z386⟩,Z1032,(R u37 Z1912 37),Z2700⟩,⟨⟨Z568,Z3875,Z568,Z568⟩,Z1210,Z2201,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u71 Z739 71),Z4044,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1497,Z2359,Z3211⟩⟩,⟨⟨⟨Z141,Z3500,Z141,Z141⟩,Z921,(R u36 Z1728 36),(R Z2563 u58 58)⟩,⟨⟨Z447,Z3724,Z447,Z447⟩,Z1104,(R u56 (R u36 Z2023 36) 56),(R u56 Z2764 56)⟩,⟨⟨Z596,Z3944,Z596,Z596⟩,(R u121 Z1276 121),(R u36 Z2232 36),(R u121 Z2943 121)⟩,⟨⟨Z773,Z4133,Z773,Z773⟩,Z1554,Z2379,(R Z3260 u123 123)⟩⟩,⟨⟨⟨Z258,Z3572,Z258,Z258⟩,Z961,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2613⟩,⟨⟨(R Z490 u90 90),Z3776,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u7 Z1137 7),(R u121 Z2096 121),(R Z2800 u120 120)⟩,⟨⟨Z644,Z3990,Z644,Z644⟩,Z1381,(R u37 Z2278 37),(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨Z798,Z4157,Z798,Z798⟩,Z1579,Z2418,Z3322⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3617,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1004,(R u36 Z1842 36),Z2647⟩,⟨⟨Z525,Z3827,Z525,Z525⟩,Z1177,Z2158,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z701,Z4015,Z701,Z701⟩,(R u124 Z1439 124),Z2330,(R u121 Z3143 121)⟩,⟨Z833,Z1598,(R Z2459 u64 64),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3445,(R u1 Z43 1),(R u1 Z43 1)⟩,Z894,Z1651,(R u57 Z2503 57)⟩,⟨⟨Z410,Z3672,Z410,Z410⟩,Z1054,(R u101 Z1932 101),(R u101 Z2729 101)⟩,⟨⟨(R Z572 u28 28),Z3879,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1222,Z2209,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z746 71),Z4056,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1529,Z2366,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3509,(R u36 Z157 36),(R u36 Z157 36)⟩,Z932,Z1756,Z2570⟩,⟨⟨Z458,Z3752,Z458,Z458⟩,Z1112,(R u56 (R u36 Z2030 36) 56),(R u56 Z2768 56)⟩,⟨⟨Z602,Z3955,Z602,Z602⟩,Z1341,(R u36 Z2241 36),(R u57 Z3011 57)⟩,⟨⟨Z777,Z4139,Z777,Z777⟩,Z1558,Z2388,Z3293⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3578,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z969 u67 67),(R u36 Z1823 36),Z2619⟩,⟨⟨Z496,Z3783,Z496,Z496⟩,(R u7 Z1148 7),(R Z2112 u97 97),(R u56 Z2808 56)⟩,⟨⟨Z653,Z3994,Z653,Z653⟩,(R Z1390 u123 123),(R u37 Z2294 37),(R u57 Z3110 57)⟩,⟨Z802,Z1583,(R Z2432 u103 103),Z3327⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3635,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1012,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨Z535,Z3831,Z535,Z535⟩,Z1187,(R Z2168 u122 122),(R u56 Z2860 56)⟩,⟨⟨(R u7 Z710 7),(R (R Z4025 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1468 u30 30),Z2339,Z3155⟩,⟨(R u65 Z849 65),Z1606,Z2463,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3415,(R u65 Z21 65),(R u65 Z21 65)⟩,Z864,(R (R Z1630 u30 30) u64 64),Z2482⟩,⟨⟨(R u71 Z362 71),Z3653,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1019,Z1905,(R u36 Z2663 36)⟩,⟨⟨(R Z545 u67 67),Z3841,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u56 Z1195 56),Z2192,(R u56 Z2872 56)⟩,⟨⟨(R u7 Z720 7),(R (R Z4032 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1474,Z2344,(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3467,(R u65 Z65 65),(R u65 Z65 65)⟩,Z909,Z1657,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z427 65),Z3713,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1073 u69 69),(R u101 Z1938 101),Z2753⟩,⟨⟨Z579,Z3884,Z579,Z579⟩,Z1235,(R Z2222 u123 123),(R u57 Z2927 57)⟩,⟨⟨Z759,Z4071,Z759,Z759⟩,Z1540,Z2371,Z3237⟩⟩,⟨⟨⟨Z178,Z3519,Z178,Z178⟩,Z944,(R (R Z1761 u97 97) u100 100),(R Z2591 u122 122)⟩,⟨⟨Z473,Z3759,Z473,Z473⟩,Z1125,Z2064,Z2784⟩,⟨⟨(R Z621 u5 5),Z3972,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1364 u28 28),Z2256,(R u124 Z3095 124)⟩,⟨⟨Z787,Z4146,Z787,Z787⟩,Z1564,(R Z2404 u39 39),(R u124 Z3303 124)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3595,(R Z296 u69 69),(R Z296 u69 69)⟩,Z993,(R u36 Z1829 36),Z2632⟩,⟨⟨Z509,Z3791,Z509,Z509⟩,(R u71 Z1165 71),(R Z2138 u58 58),Z2817⟩,⟨⟨Z682,Z4001,Z682,Z682⟩,Z1426,(R u101 Z2310 101),(R u57 Z3118 57)⟩,⟨Z809,Z1589,Z2437,Z3337⟩⟩⟩,⟨⟨⟨⟨Z35,Z3432,Z35,Z35⟩,Z876,Z1634,Z2486⟩,⟨⟨(R u71 Z368 71),Z3660,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1023,(R u37 Z1909 37),(R u124 Z2682 124)⟩,⟨⟨Z551,Z3868,Z551,Z551⟩,(R u56 Z1201 56),Z2196,(R u56 Z2882 56)⟩,⟨⟨Z728,Z4041,Z728,Z728⟩,Z1494,Z2348,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z916 u90 90),(R u36 Z1724 36),Z2551⟩,⟨⟨Z440,Z3719,Z440,Z440⟩,(R Z1098 u30 30),Z1957,Z2758⟩,⟨⟨Z593,Z3941,Z593,Z593⟩,(R u57 Z1253 57),Z2227,(R u121 Z2940 121)⟩,⟨⟨Z769,Z4077,Z769,Z769⟩,(R Z1547 u90 90),Z2375,Z3247⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3528,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z952,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2604⟩,⟨⟨Z484,Z3763,Z484,Z484⟩,Z1129,(R u57 Z2076 57),Z2797⟩,⟨⟨Z631,(R (R Z3981 u26 26) u90 90),Z631,Z631⟩,Z1372,(R u124 Z2268 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨Z794,Z4152,Z794,Z794⟩,Z1569,Z2411,Z3318⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3614,(R u71 Z330 71),(R u71 Z330 71)⟩,Z999,(R u36 Z1839 36),(R Z2644 u123 123)⟩,⟨⟨(R Z519 u3 3),Z3820,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u71 Z1172 71),Z2144,Z2845⟩,⟨⟨Z690,Z4010,Z690,Z690⟩,(R u124 Z1430 124),(R u101 Z2317 101),(R u121 Z3137 121)⟩,⟨(R u1 Z817 1),Z1594,(R Z2456 u64 64),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3437,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z885 u26 26),Z1642,(R u57 Z2493 57)⟩,⟨⟨Z387,Z3666,Z387,Z387⟩,Z1041,(R u37 Z1913 37),(R u37 Z2703 37)⟩,⟨⟨(R Z569 u28 28),Z3876,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1213,Z2203,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z740 71),Z4045,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1498,Z2361,Z3225⟩⟩,⟨⟨⟨Z153,Z3501,Z153,Z153⟩,Z922,Z1732,(R Z2565 u58 58)⟩,⟨⟨Z451,Z3733,Z451,Z451⟩,Z1105,(R u56 Z2025 56),(R u56 Z2765 56)⟩,⟨⟨Z597,Z3945,Z597,Z597⟩,(R u121 Z1277 121),(R u36 Z2234 36),(R u121 Z2944 121)⟩,⟨⟨Z774,Z4134,Z774,Z774⟩,Z1555,Z2382,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z261,Z3574,Z261,Z261⟩,(R Z964 u67 67),(R u36 Z1819 36),Z2615⟩,⟨⟨(R Z491 u90 90),Z3778,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u7 Z1139 7),(R u121 Z2100 121),(R Z2802 u120 120)⟩,⟨⟨(R Z647 u69 69),Z3991,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1384,(R u37 Z2281 37),(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨Z799,Z4160,Z799,Z799⟩,Z1580,Z2420,Z3323⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3618,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1005,(R u36 Z1843 36),(R u56 Z2648 56)⟩,⟨⟨Z526,Z3828,Z526,Z526⟩,Z1182,(R Z2164 u122 122),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z702,(R (R Z4017 u26 26) u90 90),Z702,Z702⟩,(R u124 Z1440 124),Z2332,(R u121 Z3144 121)⟩,⟨(R u65 Z840 65),Z1600,(R Z2460 u64 64),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3446,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,Z1653,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z415 65),Z3707,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1058,(R u101 Z1933 101),(R u101 Z2736 101)⟩,⟨⟨Z573,Z3880,Z573,Z573⟩,Z1225,(R Z2217 u123 123),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z748 71),Z4058,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1530,Z2367,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z158,Z3510,Z158,Z158⟩,Z935,Z1757,Z2579⟩,⟨⟨(R Z461 u26 26),Z3754,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1115,(R u56 Z2031 56),(R u56 Z2769 56)⟩,⟨⟨Z605,Z3958,Z605,Z605⟩,Z1352,Z2250,(R u57 Z3012 57)⟩,⟨⟨Z778,Z4140,Z778,Z778⟩,Z1559,Z2389,Z3294⟩⟩,⟨⟨⟨Z284,Z3579,Z284,Z284⟩,Z970,(R u36 Z1824 36),Z2623⟩,⟨⟨Z497,Z3784,Z497,Z497⟩,(R u7 Z1149 7),Z2117,(R u56 Z2810 56)⟩,⟨⟨(R Z675 u30 30),Z3997,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1391 u123 123),(R u37 Z2296 37),(R u57 Z3111 57)⟩,⟨Z803,Z1584,(R Z2433 u103 103),Z3328⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3644,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1014,(R u101 Z1891 101),(R u56 Z2654 56)⟩,⟨⟨Z538,Z3832,Z538,Z538⟩,(R u56 Z1189 56),(R Z2169 u122 122),(R u56 Z2862 56)⟩,⟨⟨(R u7 Z713 7),(R (R Z4026 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1469 u30 30),Z2340,Z3158⟩,⟨(R u65 Z851 65),Z1614,Z2464,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R u65 Z22 65),(R u65 Z22 65)⟩,Z865,(R (R Z1631 u28 28) u64 64),Z2483⟩,⟨⟨(R u71 Z365 71),Z3654,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1020,(R u37 Z1906 37),(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨Z546,Z3854,Z546,Z546⟩,(R u56 Z1197 56),Z2193,(R u56 Z2875 56)⟩,⟨⟨(R u7 Z722 7),(R (R Z4033 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1487,Z2345,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3469,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z911 u90 90),Z1658,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z428 65),Z3715,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1075 u69 69),(R u101 Z1939 101),(R u56 Z2754 56)⟩,⟨⟨Z581,Z3885,Z581,Z581⟩,(R u57 Z1248 57),Z2223,(R u57 Z2928 57)⟩,⟨⟨Z764,Z4072,Z764,Z764⟩,Z1541,Z2372,Z3239⟩⟩,⟨⟨⟨Z179,Z3524,Z179,Z179⟩,Z945,(R (R Z1762 u97 97) u100 100),(R Z2592 u122 122)⟩,⟨⟨Z477,Z3760,Z477,Z477⟩,Z1126,(R u57 Z2067 57),Z2786⟩,⟨⟨(R Z624 u5 5),Z3973,(R Z624 u5 5),(R Z624 u5 5)⟩,(R Z1365 u28 28),(R u124 Z2259 124),(R u124 Z3097 124)⟩,⟨⟨Z788,Z4147,Z788,Z788⟩,Z1565,(R Z2406 u39 39),Z3306⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3596,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z994 u28 28),(R u36 Z1830 36),Z2633⟩,⟨⟨Z512,Z3792,Z512,Z512⟩,(R u71 Z1167 71),(R Z2140 u58 58),Z2824⟩,⟨⟨Z683,Z4002,Z683,Z683⟩,(R u124 Z1427 124),(R u101 Z2311 101),(R u57 Z3123 57)⟩,⟨Z810,Z1590,Z2439,Z3338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3433,(R u1 Z36 1),(R u1 Z36 1)⟩,Z877,Z1638,Z2487⟩,⟨⟨(R u71 Z369 71),Z3661,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1025,(R u37 Z1910 37),(R u124 Z2688 124)⟩,⟨⟨Z557,Z3873,Z557,Z557⟩,(R u56 Z1202 56),Z2197,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u71 Z733 71),Z4042,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1495,Z2356,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,(R u36 Z1726 36),Z2560⟩,⟨⟨Z441,Z3721,Z441,Z441⟩,(R Z1100 u30 30),Z2011,Z2760⟩,⟨⟨Z594,(R (R Z3942 u26 26) u90 90),Z594,Z594⟩,(R u57 Z1254 57),(R u36 Z2228 36),(R u121 Z2941 121)⟩,⟨⟨Z770,Z4078,Z770,Z770⟩,(R Z1548 u90 90),Z2376,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3531,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,Z956,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2606⟩,⟨⟨(R Z487 u90 90),Z3764,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u7 Z1132 7),(R u57 Z2080 57),Z2798⟩,⟨⟨Z632,Z3982,Z632,Z632⟩,Z1373,(R Z2271 u100 100),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z795,Z4153,Z795,Z795⟩,Z1571,Z2414,Z3319⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3615,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1000,(R u36 Z1840 36),(R Z2645 u123 123)⟩,⟨⟨Z522,Z3823,Z522,Z522⟩,(R u71 Z1174 71),Z2145,Z2847⟩,⟨⟨Z699,Z4011,Z699,Z699⟩,Z1437,Z2325,(R u121 Z3138 121)⟩,⟨(R u1 Z823 1),Z1595,Z2457,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3439,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z890 u26 26),Z1644,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z389 1),Z3668,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1046 u5 5),(R u37 Z1915 37),(R u37 Z2712 37)⟩,⟨⟨(R Z570 u28 28),Z3877,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1219,Z2205,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z742 71),Z4048,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1499,Z2362,Z3229⟩⟩,⟨⟨⟨Z155,Z3503,Z155,Z155⟩,Z924,(R Z1737 u33 33),(R Z2566 u58 58)⟩,⟨⟨Z453,Z3737,Z453,Z453⟩,Z1107,(R u56 (R u36 Z2028 36) 56),(R u56 Z2766 56)⟩,⟨⟨Z598,Z3951,Z598,Z598⟩,(R u121 Z1279 121),Z2236,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z775,Z4135,Z775,Z775⟩,Z1556,Z2383,(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z264,Z3575,Z264,Z264⟩,(R Z966 u67 67),(R u36 Z1821 36),Z2616⟩,⟨⟨(R Z492 u90 90),Z3780,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u7 Z1143 7),(R u121 Z2102 121),Z2806⟩,⟨⟨(R Z651 u69 69),Z3992,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1388,(R u37 Z2285 37),Z3105⟩,⟨⟨Z800,Z4161,Z800,Z800⟩,Z1581,Z2427,Z3324⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3619,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1009,(R u36 Z1844 36),(R u36 Z2650 36)⟩,⟨⟨Z529,Z3829,Z529,Z529⟩,Z1183,(R Z2166 u122 122),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z703,(R (R Z4018 u26 26) u90 90),Z703,Z703⟩,(R Z1441 u90 90),Z2333,(R u121 Z3149 121)⟩,⟨(R u65 Z843 65),Z1603,(R Z2461 u64 64),Z3385⟩⟩⟩,⟨⟨⟨⟨Z61,Z3452,Z61,Z61⟩,Z902,Z1654,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z418 65),Z3708,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1060,(R u101 Z1934 101),(R u101 Z2740 101)⟩,⟨⟨Z575,Z3881,Z575,Z575⟩,(R Z1231 u120 120),(R Z2219 u123 123),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z749 71),Z4063,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1534,Z2368,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3512,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z938 u3 3),Z1758,Z2580⟩,⟨⟨(R Z465 u26 26),Z3756,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1121,Z2052,Z2770⟩,⟨⟨Z606,Z3959,Z606,Z606⟩,Z1358,(R u124 Z2252 124),(R u57 Z3013 57)⟩,⟨⟨Z780,Z4141,Z780,Z780⟩,Z1560,Z2392,(R u124 Z3296 124)⟩⟩,⟨⟨⟨Z287,Z3589,Z287,Z287⟩,Z971,(R u36 Z1825 36),Z2626⟩,⟨⟨Z499,Z3786,Z499,Z499⟩,(R u71 Z1158 71),Z2124,(R u56 Z2811 56)⟩,⟨⟨(R Z678 u30 30),Z3998,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1392 u123 123),Z2299,(R u57 Z3112 57)⟩,⟨Z804,Z1585,(R Z2434 u103 103),Z3331⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3645,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1016,(R u101 Z1892 101),(R u36 Z2657 36)⟩,⟨⟨(R Z540 u67 67),Z3833,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u56 Z1191 56),Z2170,(R u56 Z2863 56)⟩,⟨⟨(R u7 Z714 7),(R (R Z4027 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1470 u30 30),Z2341,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u65 Z853 65),(R (R Z1627 u28 28) u30 30),Z2466,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3427,(R u65 Z31 65),(R u65 Z31 65)⟩,Z868,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2484⟩,⟨⟨(R u71 Z366 71),Z3656,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1021,(R u37 Z1907 37),(R u124 Z2675 124)⟩,⟨⟨Z547,Z3861,Z547,Z547⟩,Z1199,Z2194,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4034,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1489,Z2346,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3477,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z912 u90 90),Z1712,(R Z2537 u97 97)⟩,⟨⟨(R u65 Z431 65),Z3716,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1076,(R u101 Z1940 101),(R u56 Z2755 56)⟩,⟨⟨Z583,Z3886,Z583,Z583⟩,(R u57 Z1250 57),Z2224,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z765,Z4073,Z765,Z765⟩,Z1542,Z2373,Z3240⟩⟩,⟨⟨⟨Z181,Z3525,Z181,Z181⟩,Z947,Z1765,(R Z2593 u122 122)⟩,⟨⟨Z479,Z3761,Z479,Z479⟩,Z1127,(R u57 Z2070 57),Z2788⟩,⟨⟨Z626,Z3979,Z626,Z626⟩,(R Z1366 u28 28),(R u124 Z2261 124),(R u124 Z3098 124)⟩,⟨⟨Z790,Z4148,Z790,Z790⟩,Z1566,(R Z2408 u39 39),(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3610,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z995 u28 28),(R u36 Z1831 36),(R Z2641 u123 123)⟩,⟨⟨(R Z514 u3 3),Z3803,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1169 71),(R Z2141 u58 58),(R Z2832 u39 39)⟩,⟨⟨Z685,Z4008,Z685,Z685⟩,Z1428,(R u101 Z2313 101),(R u121 Z3132 121)⟩,⟨Z811,Z1591,Z2442,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3434,(R u1 Z37 1),(R u1 Z37 1)⟩,Z880,Z1639,Z2488⟩,⟨⟨(R u71 Z370 71),Z3663,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1028,(R u37 Z1911 37),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R Z567 u28 28),Z3874,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1209,Z2198,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u71 Z736 71),Z4043,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1496,Z2358,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z87,Z3496,Z87,Z87⟩,Z919,(R u36 Z1727 36),(R Z2562 u58 58)⟩,⟨⟨Z444,Z3722,Z444,Z444⟩,(R Z1102 u30 30),(R u36 Z2022 36),Z2762⟩,⟨⟨Z595,Z3943,Z595,Z595⟩,(R u121 Z1274 121),Z2230,(R u121 Z2942 121)⟩,⟨⟨Z771,Z4132,Z771,Z771⟩,Z1553,Z2377,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3534,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,Z958,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2611⟩,⟨⟨(R Z489 u90 90),Z3775,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u7 Z1135 7),(R u121 Z2093 121),Z2799⟩,⟨⟨Z635,Z3984,Z635,Z635⟩,Z1378,Z2276,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z796,Z4156,Z796,Z796⟩,Z1572,Z2415,Z3321⟩⟩,⟨⟨⟨Z334,Z3616,Z334,Z334⟩,Z1003,(R u36 Z1841 36),(R Z2646 u123 123)⟩,⟨⟨Z523,Z3826,Z523,Z523⟩,(R u71 Z1175 71),Z2154,Z2850⟩,⟨⟨Z700,Z4012,Z700,Z700⟩,(R u124 Z1438 124),Z2329,(R u121 Z3142 121)⟩,⟨(R u1 Z827 1),Z1597,(R Z2458 u64 64),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3443,(R u1 Z42 1),(R u1 Z42 1)⟩,Z891,Z1645,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z398 1),Z3670,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1051,Z1931,Z2722⟩,⟨⟨(R Z571 u28 28),Z3878,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1220,Z2207,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z745 71),Z4049,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1528,Z2365,Z3231⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3508,(R u36 Z156 36),(R u36 Z156 36)⟩,Z926,Z1755,(R Z2567 u58 58)⟩,⟨⟨Z455,Z3750,Z455,Z455⟩,Z1108,(R u36 Z2029 36),(R u56 Z2767 56)⟩,⟨⟨Z599,Z3954,Z599,Z599⟩,(R u121 Z1280 121),(R u36 Z2238 36),(R u57 Z3010 57)⟩,⟨⟨Z776,Z4138,Z776,Z776⟩,Z1557,Z2385,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3577,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z968 u67 67),(R u36 Z1822 36),Z2618⟩,⟨⟨Z493,Z3782,Z493,Z493⟩,(R u7 Z1146 7),(R u121 Z2106 121),(R u56 Z2807 56)⟩,⟨⟨Z652,Z3993,Z652,Z652⟩,(R Z1389 u123 123),(R u37 Z2291 37),(R u57 Z3106 57)⟩,⟨⟨Z801,Z4167,Z801,Z801⟩,Z1582,(R Z2430 u103 103),Z3325⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3620,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1011,(R u37 Z1885 37),Z2651⟩,⟨⟨Z531,Z3830,Z531,Z531⟩,Z1184,(R Z2167 u122 122),(R (R Z2857 u103 103) u120 120)⟩,⟨⟨Z704,(R (R Z4019 u26 26) u90 90),Z704,Z704⟩,Z1447,Z2335,(R u121 Z3150 121)⟩,⟨(R u65 Z847 65),Z1604,Z2462,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3458,(R u65 Z63 65),(R u65 Z63 65)⟩,Z903,Z1655,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z422 65),Z3710,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1067,(R u101 Z1936 101),(R u101 Z2742 101)⟩,⟨⟨Z576,Z3882,Z576,Z576⟩,(R Z1232 u120 120),(R Z2220 u123 123),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z751 71),Z4064,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1535,Z2369,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3514,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z940 u3 3),(R (R Z1759 u97 97) u100 100),(R Z2588 u122 122)⟩,⟨⟨Z467,Z3757,Z467,Z467⟩,Z1123,(R (R (R Z2058 u100 100) u103 103) u120 120),Z2771⟩,⟨⟨Z609,Z3960,Z609,Z609⟩,(R Z1362 u28 28),Z2253,(R u57 Z3014 57)⟩,⟨⟨Z782,Z4142,Z782,Z782⟩,Z1562,Z2394,(R u124 Z3297 124)⟩⟩,⟨⟨⟨Z290,Z3591,Z290,Z290⟩,Z982,(R u36 Z1827 36),Z2627⟩,⟨⟨Z500,Z3787,Z500,Z500⟩,(R u71 Z1161 71),Z2126,(R u56 Z2813 56)⟩,⟨⟨Z679,(R (R Z3999 u26 26) u90 90),Z679,Z679⟩,(R Z1393 u123 123),(R u101 Z2304 101),(R u57 Z3116 57)⟩,⟨Z805,Z1586,Z2435,Z3333⟩⟩,⟨⟨⟨Z360,Z3651,Z360,Z360⟩,Z1017,(R u101 Z1901 101),(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨(R Z541 u67 67),Z3835,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1193,Z2181,(R u56 Z2866 56)⟩,⟨⟨(R u7 Z716 7),(R (R Z4028 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1472 u30 30),Z2342,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u65 Z856 65),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2468,Z3410⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1568646 ok1568646)
