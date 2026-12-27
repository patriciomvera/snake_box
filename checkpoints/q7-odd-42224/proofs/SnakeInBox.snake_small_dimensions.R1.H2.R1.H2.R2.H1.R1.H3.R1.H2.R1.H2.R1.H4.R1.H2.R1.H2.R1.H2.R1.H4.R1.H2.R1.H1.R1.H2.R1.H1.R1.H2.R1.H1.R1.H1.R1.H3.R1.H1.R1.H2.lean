import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2292856 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 117657945423896) (lf 286725) (lf 286725)) (lf 11208532131) (lf 116561924366530) (lf 16040943787)) (node (node (lf 385031) (lf 12885450816) (lf 385031) (lf 385031)) (lf 59926403915789) (lf 15101206673) (lf 8523849851)) (node (node (lf 117108257235077) (lf 139652339056726) (lf 117108257235077) (lf 117108257235077)) (lf 12282388643) (lf 6376087579) (lf 3195139)) (node (lf 6241394709) (lf 69823216705567) (lf 1843297) (lf 3162463))) (node (node (node (lf 2483101701) (lf 117659287601196) (lf 2483101701) (lf 2483101701)) (lf 10773132750418740527108) (lf 876621) (lf 16980484301)) (node (node (lf 5435957257) (lf 1695939) (lf 5435957257) (lf 5435957257)) (lf 7449468967) (lf 46734814781461) (lf 16846250171)) (node (lf 84023517546408279781031942) (lf 1499191) (lf 6510321755) (lf 3211535)) (node (lf 6375596055) (lf 105015911309471) (lf 123709890961617) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 123157382692916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12282355879) (lf 7315529805) (lf 1144045712696787118)) (node (node (lf 3422740499) (lf 1695816) (lf 3422740499) (lf 3422740499)) (lf 1369121227842879504) (lf 990910679573102740) (lf 69827243663455)) (node (lf 13745371906056) (lf 1107989974220161190) (lf 139103053766869) (lf 3227943)) (node (lf 35736342749209) (lf 35738289045536) (lf 7181492323) (lf 1105987))) (node (node (node (lf 10268778629) (lf 12214648886) (lf 10268778629) (lf 10268778629)) (lf 102816082665643) (lf 647239) (lf 67076786634802)) (node (node (lf 5704425491) (lf 835663) (lf 5704425491) (lf 5704425491)) (lf 12953460881) (lf 9076798001593970114710) (lf 9445881521099197104318)) (node (lf 972865490711134344) (lf 1126002723126591642) (lf 52232909938719) (lf 3227973)) (node (lf 123705863905425) (lf 1630403) (lf 60480052314150) (lf 1106022)))) (node (node (node (node (lf 1106053) (lf 138548666662936) (lf 1106053) (lf 1106053)) (lf 11476983971) (lf 98530627489893313900199942) (lf 68726792478821)) (node (node (lf 1433745) (lf 13893107776) (lf 1433745) (lf 1433745)) (lf 1062946280693907620) (lf 6107603027) (lf 8523833451)) (node (node (lf 954846693886673028) (lf 139653010145376) (lf 954846693886673028) (lf 954846693886673028)) (lf 1482805) (lf 14832853203) (lf 3260675)) (node (lf 50579682574348) (lf 96114251527134608856825886) (lf 53332622934048) (lf 3318163))) (node (node (node (lf 4630683653) (lf 138550008840236) (lf 4630683653) (lf 4630683653)) (lf 99517413499043) (lf 1679555) (lf 1135037413930401964)) (node (node (lf 10805715085) (lf 14362894422) (lf 10805715085) (lf 10805715085)) (lf 12819243183) (lf 46734747664404) (lf 68727664902236)) (node (lf 100615985504407) (lf 34638307581975) (lf 53332555767885) (lf 3326223)) (node (lf 12819112095) (lf 140200551833775) (lf 141302345474209) (lf 11543085063))) (node (node (node (lf 319495) (lf 139650057355316) (lf 319495) (lf 319495)) (lf 1450151) (lf 7315628109) (lf 1958065)) (node (node (lf 10134659219) (lf 819272) (lf 10134659219) (lf 10134659219)) (lf 11879702701) (lf 47834326425623) (lf 69827176546398)) (node (lf 84122774184073) (lf 9076653868811560468630) (lf 139103053717709) (lf 3195179)) (node (lf 6509830169) (lf 106115624206496) (lf 128658095751330) (lf 1695751))) (node (node (node (lf 3020005381) (lf 12482797626) (lf 3020005381) (lf 3020005381)) (lf 129205167022243) (lf 1695943) (lf 2023603)) (node (node (lf 5704458261) (lf 17046683727) (lf 5704458261) (lf 5704458261)) (lf 3557187619) (lf 123709622493337) (lf 141304359002337)) (node (lf 3959644179) (lf 35738356244527) (lf 105785658223678075989245982) (lf 3162443)) (node (lf 1008894837821472912) (lf 46734412161093) (lf 7315742819) (lf 17046757502)))) (node (node (node (node (lf 1204359) (lf 102266124582956) (lf 1204359) (lf 1204359)) (lf 1351717) (lf 44535120453701) (lf 68726792429613)) (node (node (lf 1433759) (lf 12885721152) (lf 1433759) (lf 1433759)) (lf 1062946280693858444) (lf 102157552558725185994768402) (lf 8255135803)) (node (node (lf 47830433718291) (lf 16912449638) (lf 47830433718291) (lf 47830433718291)) (lf 29140413874196) (lf 16846151899) (lf 3350935)) (node (lf 2214846491) (lf 106115691405471) (lf 123710025212113) (lf 3309933))) (node (node (node (lf 11074084997) (lf 105565196386356) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 1925327) (lf 69826438324271)) (node (node (lf 14027071633) (lf 1597540) (lf 14027071633) (lf 14027071633)) (lf 16040452267) (lf 121510330785941) (lf 8389492828)) (node (lf 118209782210711) (lf 34088551759894) (lf 6510321741) (lf 3326231)) (node (lf 14966579355) (lf 9371810785588483047582) (lf 9445746397716005191840) (lf 12214255623))) (node (node (node (lf 1368199) (lf 13087719478) (lf 1368199) (lf 1368199)) (lf 96768164659336) (lf 14832738501) (lf 2105521)) (node (node (lf 12013756563) (lf 14227767375) (lf 12013756563) (lf 12013756563)) (lf 11879686289) (lf 47834259308566) (lf 141304358756543)) (node (lf 119307280507017) (lf 549473243359494170) (lf 1826911) (lf 3244337)) (node (lf 35736342700049) (lf 1153027620231053472) (lf 55531914428452) (lf 14228185172))) (node (node (node (lf 112709673787525) (lf 13893058618) (lf 112709673787525) (lf 112709673787525)) (lf 26941055131685) (lf 53331750395977) (lf 1859795)) (node (node (lf 3556941829) (lf 14227898452) (lf 3556941829) (lf 3556941829)) (lf 3691405331) (lf 123159866671256) (lf 141304358772929)) (node (lf 120409073901723) (lf 35738356211743) (lf 140202833862871) (lf 3293515)) (node (lf 2885984291) (lf 46734143692805) (lf 7449960491) (lf 102264782405656)))) (node (node (node (node (lf 1597603) (lf 11543314476) (lf 1597603) (lf 1597603)) (lf 29140078338053) (lf 43985364631620) (lf 13429788191944845393964)) (node (node (lf 1187857) (lf 589891) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 14698602707) (lf 16980598971)) (node (lf 47832446984211) (lf 12148162708) (lf 9224371956933029675162) (lf 3293449)) (node (lf 2080595991) (lf 140200686117047) (lf 123710025179297) (lf 3285391))) (node (node (node (lf 13221601413) (lf 12080242740) (lf 13221601413) (lf 13221601413)) (lf 10846928735012479320070) (lf 1053962173398220994) (lf 17114718443)) (node (node (lf 1812111379) (lf 16913031292) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 990910679573217476) (lf 140754468946140)) (node (lf 1253401) (lf 105015642742935) (lf 8389369941) (lf 3178789)) (node (lf 1318945) (lf 35738289045536) (lf 1859683) (lf 12885426183))) (node (node (node (lf 40133852274697) (lf 116560447045686) (lf 40133852274697) (lf 40133852274697)) (lf 32438613270563) (lf 14832738445) (lf 1007667)) (node (node (lf 1677893651) (lf 15033172047) (lf 1677893651) (lf 1677893651)) (lf 11879686289) (lf 8191327264458147414166) (lf 140203773386943)) (node (lf 720660063086346376) (lf 855786745484361882) (lf 69825498701911) (lf 3277119)) (node (lf 106113677910169) (lf 581699) (lf 61029808136231) (lf 15033491552))) (node (node (node (lf 112161729912964) (lf 12483067962) (lf 112161729912964) (lf 112161729912964)) (lf 59926403964965) (lf 12396644407632502292496) (lf 17114783927)) (node (node (lf 99516071190675) (lf 123159664394326) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 8255152219) (lf 17248821441)) (node (lf 119859250970779) (lf 34638576148527) (lf 140202699579551) (lf 3342673)) (node (lf 3422871587) (lf 55531042021381) (lf 15906726115) (lf 10201137176))))) (node (node (node (node (node (lf 548869) (lf 123155503644696) (lf 548869) (lf 548869)) (lf 11476967587) (lf 112163408068740) (lf 15772442795)) (node (node (lf 9961593105864873607174) (lf 13087801408) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 486415151055323172) (lf 1008921229322190992) (lf 8389615723)) (node (node (lf 117110136316053) (lf 15033204832) (lf 117110136316053) (lf 117110136316053)) (lf 12282388627) (lf 6107586587) (lf 3219847)) (node (lf 17593931038732) (lf 69823216672815) (lf 53332690051105) (lf 3211615))) (node (node (node (lf 4630585349) (lf 123156845821996) (lf 4630585349) (lf 4630585349)) (lf 10773348923200854310916) (lf 876635) (lf 16980484269)) (node (node (lf 3288604689) (lf 14227767363) (lf 3288604689) (lf 3288604689)) (lf 7449600047) (lf 51132995510293) (lf 16846119099)) (node (lf 87421443301523) (lf 34638307680295) (lf 68725718605909) (lf 3244303)) (node (lf 6375858207) (lf 140200551866551) (lf 141302345474265) (lf 3219847))) (node (node (node (lf 1105927) (lf 12080414772) (lf 1105927) (lf 1105927)) (lf 819750800901554310) (lf 5436448781) (lf 1958125)) (node (node (lf 5570224147) (lf 14227767368) (lf 5570224147) (lf 5570224147)) (lf 1369129474381430800) (lf 1761367) (lf 69827243663423)) (node (lf 17593863946248) (lf 1107989974220161174) (lf 123709890928845) (lf 3260711)) (node (lf 53330676293663) (lf 4362469408) (lf 6913024035) (lf 1597575))) (node (node (node (lf 10268844169) (lf 138550679928886) (lf 10268844169) (lf 10268844169)) (lf 102815948431523) (lf 778319) (lf 2056439)) (node (node (lf 46732801122323) (lf 1695846) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 123709622509781) (lf 9445881518900173848766)) (node (lf 972865490711117960) (lf 9224227823600260169882) (lf 69825364418591) (lf 3211591)) (node (lf 123708011454617) (lf 1728707) (lf 495452590436827174) (lf 16912449543)))) (node (node (node (node (lf 1204357) (lf 139648178307096) (lf 1204357) (lf 1204357)) (lf 12013887651) (lf 98531217785703672605851654) (lf 59930565189677)) (node (node (lf 1695889) (lf 116561118134336) (lf 1695889) (lf 1695889)) (lf 8707655931444491223180) (lf 5704933395) (lf 8523833435)) (node (node (lf 954862087049461892) (lf 835684) (lf 954862087049461892) (lf 954862087049461892)) (lf 29140480991253) (lf 16846135515) (lf 3285391)) (node (lf 50579279872012) (lf 96114251522628260181950494) (lf 53332622835744) (lf 3342687))) (node (node (node (lf 4630814725) (lf 139649520484396) (lf 4630814725) (lf 4630814725)) (lf 12148121765) (lf 1794253) (lf 1957999)) (node (node (lf 14026940557) (lf 15033172035) (lf 14026940557) (lf 14026940557)) (lf 16040468655) (lf 414377900465750036) (lf 8389607532)) (node (lf 118208171548823) (lf 34088551858214) (lf 68725987057749) (lf 3211543)) (node (lf 14966595743) (lf 140200551833759) (lf 123709622460577) (lf 11543830572))) (node (node (node (lf 581639) (lf 102266795671606) (lf 581639) (lf 581639)) (lf 1368201) (lf 3984911095072614285324) (lf 2105581)) (node (node (lf 10403094675) (lf 835656) (lf 10403094675) (lf 10403094675)) (lf 12953460911) (lf 52232641372183) (lf 69827176546366)) (node (lf 119307280507029) (lf 1531963) (lf 1008927827197329612) (lf 3309867)) (node (lf 4362346513) (lf 140750441922736) (lf 59930162520101) (lf 1105999))) (node (node (node (lf 5167751181) (lf 13087752250) (lf 5167751181) (lf 5167751181)) (lf 1053937981860438178) (lf 1827023) (lf 2056419)) (node (node (lf 29138736029701) (lf 17047347326) (lf 29138736029701) (lf 29138736029701)) (lf 3557187603) (lf 123159866687700) (lf 141304359002305)) (node (lf 6107389979) (lf 35738356244511) (lf 123710025195735) (lf 3195211)) (node (lf 1008911880453079184) (lf 55530505183301) (lf 7315742763) (lf 94568200896536)))) (node (node (node (node (lf 1335431) (lf 105564659515436) (lf 1335431) (lf 1335431)) (lf 29140078338083) (lf 40136939708425) (lf 59930162339885)) (node (node (lf 1695903) (lf 12885737536) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 14430150867) (lf 17114833147)) (node (node (lf 30238650343447) (lf 17046683750) (lf 30238650343447) (lf 30238650343447)) (lf 29140413874196) (lf 14967070875) (lf 3178761)) (node (lf 2214846487) (lf 140200686117051) (lf 141302345490653) (lf 3162479))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 1794243) (lf 69826438291503)) (node (node (lf 7674638256168252833928) (lf 835651) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 121510599237829) (lf 141304224768221)) (node (lf 6715326495144419672198) (lf 105015642841255) (lf 8389402717) (lf 3195163)) (node (lf 12819095703) (lf 9371806279240076607646) (lf 9445746397716005126304) (lf 12214919222))) (node (node (node (lf 1630343) (lf 12214403126) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 15906480325) (lf 1153052362329948336)) (node (node (lf 14161240211) (lf 14228774996) (lf 14161240211) (lf 14161240211)) (lf 1450157) (lf 51682885550102) (lf 140204578824415)) (node (lf 88520954912905) (lf 549473243359428634) (lf 53332690034775) (lf 3309873)) (node (lf 53328528744465) (lf 140750441808032) (lf 59380406452260) (lf 14362001415))) (node (node (node (lf 112711552868493) (lf 116560715481146) (lf 112711552868493) (lf 112711552868493)) (lf 26941055131661) (lf 53331750395921) (lf 1728691)) (node (node (lf 5704425477) (lf 14227914836) (lf 5704425477) (lf 5704425477)) (lf 3959840803) (lf 1794139) (lf 17249050849)) (node (lf 120409073868947) (lf 69823350956087) (lf 123710025162911) (lf 3342667)) (node (lf 3422855203) (lf 55530236715013) (lf 7181459499) (lf 105563317338136)))) (node (node (node (node (lf 873787397950718084) (lf 11543371820) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894341157) (lf 40136872591368) (lf 16980484331)) (node (node (lf 3288473613) (lf 1597512) (lf 3288473613) (lf 3288473613)) (lf 7449485359) (lf 14430134419) (lf 17114816747)) (node (lf 47832447049751) (lf 99517749035156) (lf 1810525) (lf 3326217)) (node (lf 4228112411) (lf 140200686117039) (lf 141302345490641) (lf 3309935))) (node (node (node (lf 11074183301) (lf 13893009460) (lf 11074183301) (lf 11074183301)) (lf 10847144907794593103878) (lf 1679437) (lf 16040943791)) (node (node (lf 3422724115) (lf 17046683715) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 990910679573217428) (lf 139105000063196)) (node (lf 18143619768341) (lf 135802505322663) (lf 8389369933) (lf 3227941)) (node (lf 2214846489) (lf 4362584112) (lf 6913040483) (lf 12886007872))) (node (node (node (lf 9739988966106397196292) (lf 117659958689846) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 58827831877675) (lf 15906480269) (lf 811091)) (node (node (lf 29138736029715) (lf 15034081376) (lf 29138736029715) (lf 29138736029715)) (lf 12953460881) (lf 9076798002144061571222) (lf 9445881521099734106334)) (node (lf 7969714099905612644488) (lf 1126004372998078634) (lf 53332690001951) (lf 3326271)) (node (lf 123705863954585) (lf 680003) (lf 60480052543558) (lf 819207))) (node (node (node (lf 139271) (lf 12483084346) (lf 139271) (lf 139271)) (lf 26941055082509) (lf 15101206733) (lf 16577650871)) (node (node (lf 117108257235091) (lf 14362116182) (lf 117108257235091) (lf 117108257235091)) (lf 12148170915) (lf 6241869851) (lf 1157564759124213952)) (node (lf 2214813717) (lf 34638576148511) (lf 8265145767599913156766) (lf 3227987)) (node (lf 6644097059) (lf 97926090784102505085681668) (lf 16846266603) (lf 10201194520))))) (node (node (node (node (node (lf 548899) (lf 10201366552) (lf 548899) (lf 548899)) (lf 12013838499) (lf 1630279) (lf 16846250155)) (node (node (lf 1187975) (lf 12885491776) (lf 1187975) (lf 1187975)) (lf 97318390292645) (lf 1728595) (lf 8389615707)) (node (node (lf 117110136283269) (lf 15033221216) (lf 117110136283269) (lf 117110136283269)) (lf 12550824099) (lf 4501428942933745877018) (lf 3227907)) (node (lf 414348759649124364) (lf 69823216672799) (lf 53332622934096) (lf 3244383))) (node (node (node (lf 4630618117) (lf 11543543852) (lf 4630618117) (lf 4630618117)) (lf 11611185315) (lf 12175328519692063703106) (lf 15906480301)) (node (node (lf 5436088337) (lf 14228676692) (lf 5436088337) (lf 5436088337)) (lf 11879702699) (lf 50583239802948) (lf 9372081034554964132026)) (node (lf 100615582834835) (lf 34638307680279) (lf 6241869909) (lf 3260687)) (node (lf 10805829787) (lf 140200551866543) (lf 123709890961569) (lf 10200743943))) (node (node (node (lf 73735) (lf 12080431156) (lf 73735) (lf 73735)) (lf 1368229) (lf 6241755205) (lf 2105583)) (node (node (lf 5570256915) (lf 14362001480) (lf 5570256915) (lf 5570256915)) (lf 11879702701) (lf 52232641470535) (lf 69827243532351)) (node (lf 17593863929864) (lf 1107986125593821334) (lf 139103322218709) (lf 3309863)) (node (lf 2214797329) (lf 141300197744817) (lf 106993846205060452603936802) (lf 589831))) (node (node (node (lf 684626317392527492) (lf 139650191573046) (lf 684626317392527492) (lf 684626317392527492)) (lf 129205167038635) (lf 909391) (lf 2023651)) (node (node (lf 1677893637) (lf 16912449615) (lf 1677893637) (lf 1677893637)) (lf 3691421747) (lf 119311441764505) (lf 9408965512754617893054)) (node (lf 1269787) (lf 1564735) (lf 105784551419033653416149022) (lf 3227975)) (node (lf 123708011454609) (lf 1859779) (lf 1925227) (lf 16912539772)))) (node (node (node (node (lf 1335429) (lf 98967589650476) (lf 1335429) (lf 1335429)) (lf 15235113123) (lf 98531217821735768159698950) (lf 68726792478765)) (node (node (lf 1302663) (lf 117660629778496) (lf 1302663) (lf 1302663)) (lf 1062946280693907596) (lf 6107619411) (lf 8523833403)) (node (node (lf 1237015) (lf 16912449636) (lf 1237015) (lf 1237015)) (lf 3557179428) (lf 14832853147) (lf 3293443)) (node (lf 50579682525196) (lf 106115691405495) (lf 53332488618016) (lf 3195235))) (node (node (node (lf 2508919334607006007301) (lf 100067638165556) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 11611185285) (lf 1925325) (lf 69826438324327)) (node (node (lf 10805715081) (lf 15033983072) (lf 10805715081) (lf 10805715081)) (lf 11745452199) (lf 50583239688212) (lf 8389607516)) (node (lf 118209782161559) (lf 34088551858198) (lf 6510321749) (lf 3227927)) (node (lf 10671579287) (lf 7084410014100092207262) (lf 9445746397716005191888) (lf 12080021511))) (node (node (node (lf 1122439) (lf 105565330604086) (lf 1122439) (lf 1122439)) (lf 1450149) (lf 14027432133) (lf 1941681)) (node (node (lf 14161191059) (lf 16912449608) (lf 14161191059) (lf 14161191059)) (lf 1450159) (lf 51682885648454) (lf 69827176415294)) (node (lf 88520954929289) (lf 279255615845777434) (lf 1135030266232520908) (lf 3326251)) (node (lf 6509830161) (lf 140750441922720) (lf 59380406698052) (lf 1695879))) (node (node (node (lf 9887797121270329483268) (lf 12482838586) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064422562) (lf 1958095) (lf 2056403)) (node (node (lf 46730922074117) (lf 117661971955796) (lf 46730922074117) (lf 46730922074117)) (lf 3959873587) (lf 119311374647448) (lf 17249067233)) (node (lf 10404369013426501148690) (lf 69823350956091) (lf 140202833862875) (lf 3244363)) (node (lf 1335331) (lf 42336097181701) (lf 7449960547) (lf 98966247473176)))) (node (node (node (node (lf 1335443) (lf 11543273516) (lf 1335443) (lf 1335443)) (lf 55528357404707) (lf 44535120453641) (lf 68726792233005)) (node (node (lf 1695919) (lf 138551351017536) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 14698586323) (lf 16980599019)) (node (node (lf 47830836387863) (lf 139654889193596) (lf 47830836387863) (lf 47830836387863)) (lf 3557064724) (lf 14698569883) (lf 3211529)) (node (lf 4228128799) (lf 106115691372719) (lf 123710025212065) (lf 3211631))) (node (node (node (lf 10000375941) (lf 13087703092) (lf 10000375941) (lf 10000375941)) (lf 56628540137507) (lf 1925315) (lf 13503516619794991923246)) (node (node (lf 1204243) (lf 1597542) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 121510599237781) (lf 1153060609606910172)) (node (lf 7895918115861830975622) (lf 105015642841239) (lf 68725718556749) (lf 3244315)) (node (lf 14966579351) (lf 1581121) (lf 9445746397715736690848) (lf 12482723847))) (node (node (node (lf 1122313) (lf 12214460470) (lf 1122313) (lf 1122313)) (lf 32438747504683) (lf 13758931085) (lf 1007715)) (node (node (lf 7748434236364146507923) (lf 14362001487) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 122610110881943) (lf 140204310388959)) (node (lf 119307280490633) (lf 549471593488007194) (lf 69825498701915) (lf 3326257)) (node (lf 53330676293657) (lf 1597507) (lf 61029808365639) (lf 14362402902))) (node (node (node (lf 112711552835717) (lf 117660227125306) (lf 112711552835717) (lf 112711552835717)) (lf 59926672416811) (lf 53331750363153) (lf 1126035161941164210)) (node (node (lf 5704687637) (lf 138552693194836) (lf 5704687637) (lf 5704687637)) (lf 3959840787) (lf 6376104027) (lf 17249050817)) (node (lf 102265185853586) (lf 69823350956079) (lf 140202833862815) (lf 3178833)) (node (lf 6644080675) (lf 55531042086981) (lf 4501501009324950700074) (lf 10201096216)))) (node (node (node (node (lf 1089541) (lf 13892943916) (lf 1089541) (lf 1089541)) (lf 55528357404677) (lf 43985364631560) (lf 15906726061)) (node (node (lf 2214731785) (lf 1695811) (lf 2214731785) (lf 2214731785)) (lf 7449468971) (lf 8043744303020015894674) (lf 17114816731)) (node (lf 84022336846697872777953286) (lf 99517749035156) (lf 53332555817045) (lf 3178765)) (node (lf 6375596059) (lf 140200686117023) (lf 123710025113761) (lf 3342703))) (node (node (node (lf 13221666949) (lf 116560312827956) (lf 13221666949) (lf 13221666949)) (lf 11745419427) (lf 5436448837) (lf 17114718383)) (node (node (lf 5570207763) (lf 17047249022) (lf 5570207763) (lf 5570207763)) (lf 35737416622125) (lf 972894631594852500) (lf 140754468831452)) (node (lf 144128933447761928) (lf 135802505322647) (lf 123709890978005) (lf 3309861)) (node (lf 4362346527) (lf 4362584096) (lf 7181475939) (lf 548871))) (node (node (node (lf 9740205138888510980100) (lf 123157516910646) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 10994736874783114616866) (lf 1695823) (lf 811059)) (node (node (lf 46730922074131) (lf 819279) (lf 46730922074131) (lf 46730922074131)) (lf 1581233) (lf 9076770979996205891734) (lf 9445881521099734106302)) (node (lf 972865490711134356) (lf 1126004372998078618) (lf 69825498701855) (lf 3350935)) (node (lf 123708011454623) (lf 811075) (lf 60480052543526) (lf 1106020))) (node (node (node (lf 253969) (lf 138550948364346) (lf 253969) (lf 253969)) (lf 59926672416805) (lf 123709085556881) (lf 139654554370230)) (node (node (lf 117110136283283) (lf 14362132566) (lf 117110136283283) (lf 117110136283283)) (lf 12148170899) (lf 6376087635) (lf 3162371)) (node (lf 6241394715) (lf 69823216705591) (lf 9371954918371161129118) (lf 3277139)) (node (lf 6644129827) (lf 97926681079912863791333380) (lf 15906726059) (lf 13892780056))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201382936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15235063971) (lf 56630687899719) (lf 1941613)) (node (node (lf 1302673) (lf 12885549120) (lf 1302673) (lf 1302673)) (lf 792728653582860428) (lf 5839167571) (lf 8389615675)) (node (node (lf 810731505810817156) (lf 138553498501216) (lf 810731505810817156) (lf 810731505810817156)) (lf 12550824083) (lf 14967087323) (lf 3252619)) (node (lf 50579682574356) (lf 96111964126363120197550110) (lf 436900847076114464) (lf 3277151))) (node (node (node (lf 2483200005) (lf 11543560236) (lf 2483200005) (lf 2483200005)) (lf 12148056227) (lf 1695949) (lf 139104127393965)) (node (node (lf 5436219409) (lf 14362001475) (lf 5436219409) (lf 5436219409)) (lf 11879702695) (lf 50583239802900) (lf 2072701)) (node (lf 118207768879251) (lf 30239992635415) (lf 8389369947) (lf 3293455)) (node (lf 10805829783) (lf 140200551866527) (lf 123709890896033) (lf 10201653272))) (node (node (node (lf 188423) (lf 138550545711156) (lf 188423) (lf 188423)) (lf 11879637129) (lf 7315497029) (lf 1958097)) (node (node (lf 3025491222364862709779) (lf 15033172040) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 106114751783085) (lf 52232641470487) (lf 69826438225983)) (node (lf 88520954929301) (lf 1107989974220062870) (lf 139103322218701) (lf 3326247)) (node (lf 4362346521) (lf 141300197744801) (lf 15772442787) (lf 1105992))) (node (node (node (lf 3020038157) (lf 105565599039546) (lf 3020038157) (lf 3020038157)) (lf 102816082649251) (lf 1712335) (lf 2023635)) (node (node (lf 3556974613) (lf 16913129596) (lf 3556974613) (lf 3556974613)) (lf 3959857203) (lf 123709622509721) (lf 17249067261)) (node (lf 3959676955) (lf 35738356244535) (lf 105785658228184424664121374) (lf 3342663)) (node (lf 864779649745617040) (lf 1613893) (lf 7449976939) (lf 17046683655)))) (node (node (node (node (lf 1597573) (lf 100067101294636) (lf 1597573) (lf 1597573)) (lf 8338730055520019054755) (lf 113263053914246) (lf 68726792429645)) (node (node (lf 1433735) (lf 123158187999296) (lf 1433735) (lf 1433735)) (lf 1062944631225090188) (lf 5839151123) (lf 8255266875)) (node (node (lf 30238247673875) (lf 17046683748) (lf 30238247673875) (lf 30238247673875)) (lf 3557179412) (lf 14967070931) (lf 3326211)) (node (lf 1302559) (lf 106115691405487) (lf 123710025212121) (lf 3244397))) (node (node (node (lf 10000343173) (lf 102266661453876) (lf 10000343173) (lf 10000343173)) (lf 12148056197) (lf 1794255) (lf 61030076833839)) (node (node (lf 11879587985) (lf 819267) (lf 11879587985) (lf 11879587985)) (lf 12819226795) (lf 121510599237843) (lf 68727664902236)) (node (lf 118209782145171) (lf 30239925518358) (lf 68725987057741) (lf 3277079)) (node (lf 12819095707) (lf 9371810785588751483038) (lf 8302034753247350751392) (lf 12080701492))) (node (node (node (lf 1237127) (lf 12214362166) (lf 1237127) (lf 1237127)) (lf 1351817) (lf 14832771277) (lf 2105553)) (node (node (lf 10403111059) (lf 17046683720) (lf 10403111059) (lf 10403111059)) (lf 12953460909) (lf 51682885648406) (lf 69826371108926)) (node (lf 119307817394327) (lf 549473243359494186) (lf 1135028616763703500) (lf 3178801)) (node (lf 6510092321) (lf 1153027620231053472) (lf 59380406698020) (lf 14227767303))) (node (node (node (lf 95117487743109) (lf 12482895930) (lf 95117487743109) (lf 95117487743109)) (lf 1417261) (lf 1712209) (lf 2056371)) (node (node (lf 46732801155093) (lf 123159530176596) (lf 46732801155093) (lf 46732801155093)) (lf 3691405347) (lf 123159866687640) (lf 17249067201)) (node (lf 102815008776339) (lf 35738356211759) (lf 123710025195679) (lf 3260747)) (node (lf 2617548835) (lf 55531042054213) (lf 8255299691) (lf 100065759117336)))) (node (node (node (node (lf 1597587) (lf 13087637548) (lf 1597587) (lf 1597587)) (lf 55528894275619) (lf 44535120437257) (lf 13429720636300764741676)) (node (node (lf 927837191354318982) (lf 139650862661696) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 14295916691) (lf 16980599003)) (node (lf 47832447000599) (lf 12148162724) (lf 16846119067) (lf 3227913)) (node (lf 6375612447) (lf 106115691372703) (lf 141302345490649) (lf 3244399))) (node (node (node (lf 11074117765) (lf 12080185396) (lf 11074117765) (lf 11074117765)) (lf 56628540203047) (lf 1925339) (lf 13503584176538449985582)) (node (node (lf 1543675923) (lf 16912449603) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 121510330671253) (lf 140754468946156)) (node (lf 7896026205551422750854) (lf 100617327796375) (lf 6241820749) (lf 3277083)) (node (lf 14966841503) (lf 35738356162593) (lf 9445746396616225063072) (lf 12483354682))) (node (node (node (lf 40133852209157) (lf 13893025846) (lf 40133852209157) (lf 40133852209157)) (lf 58827026571307) (lf 15906611405) (lf 1007699)) (node (node (lf 1220629) (lf 14362992726) (lf 1220629) (lf 1220629)) (lf 12953460909) (lf 9076798002144061571270) (lf 140204310388927)) (node (lf 119307817394313) (lf 105015911211163) (lf 53332690034719) (lf 3211583)) (node (lf 53330676293649) (lf 565315) (lf 61029808365607) (lf 15033171975))) (node (node (node (lf 112159850864772) (lf 123157785346106) (lf 112159850864772) (lf 112159850864772)) (lf 24741897609229) (lf 12396576851988690042896) (lf 17114783959)) (node (node (lf 46732801122309) (lf 139652204838996) (lf 46732801122309) (lf 46732801122309)) (lf 12282405043) (lf 6241869907) (lf 141304224555201)) (node (lf 119857371898002) (lf 69823350956063) (lf 140202699612375) (lf 3211601)) (node (lf 2886000675) (lf 55530505150469) (lf 16040960235) (lf 13087473688)))) (node (node (node (node (lf 1409359877) (lf 116559775957036) (lf 1409359877) (lf 1409359877)) (lf 55528894275589) (lf 43985364615176) (lf 139104127639725)) (node (node (lf 3288473609) (lf 1597519) (lf 3288473609) (lf 3288473609)) (lf 4228243495) (lf 1744981) (lf 17114816699)) (node (lf 84023517438318590189256710) (lf 12148048020) (lf 68725987057755) (lf 3162383)) (node (lf 4228112407) (lf 105015911309487) (lf 141302345490593) (lf 3252619))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 12282290339) (lf 6241787981) (lf 140203773485231)) (node (node (lf 1812127763) (lf 647240) (lf 1812127763) (lf 1812127763)) (lf 35737416605713) (lf 990909030104334484) (lf 2089087)) (node (lf 17593863946260) (lf 855784546461073558) (lf 139103322218715) (lf 3211559)) (node (lf 6509830175) (lf 35738289045536) (lf 6778806307) (lf 1597447))) (node (node (node (lf 9731907717) (lf 12214632502) (lf 9731907717) (lf 9731907717)) (lf 96218878664867) (lf 663631) (lf 679987)) (node (node (lf 3556941843) (lf 1695844) (lf 3556941843) (lf 3556941843)) (lf 1450129) (lf 9076798002144061472918) (lf 9445881521099733975230)) (node (lf 972861642219094152) (lf 1126004372998013082) (lf 69825364451415) (lf 3178821)) (node (lf 106113677861009) (lf 1614019) (lf 56631426072614) (lf 835591))) (node (node (node (lf 253959) (lf 139650460008506) (lf 253959) (lf 253959)) (lf 59926672416781) (lf 14027432081) (lf 2056315)) (node (node (lf 99516071190661) (lf 138552827412566) (lf 99516071190661) (lf 99516071190661)) (lf 12550856883) (lf 8255168603) (lf 3187075)) (node (lf 6241345557) (lf 69823216705583) (lf 9371950412022486253726) (lf 3342675)) (node (lf 3615787041520735256611) (lf 117111747289221) (lf 16040943843) (lf 116558433779736))))))
set_option maxRecDepth 524288 in
private def p2292856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5823a1c7990e8526560d881769327040c4c8c6690631263e1be86cc931b020c21287210f461daa4c5c341068a06cc09a49898d261ada4c3c5450975261624984dc93070bf407e8318930314b44bfc1cf0b1125f618b831901fa24a24b7c6990ce9257617e82fb0035254e0d680cf026524ce2ac85889233124c26b476381f6125c25d47038a721ab2262c1e1012d0fde2628953119a0fdc4ae88530c7218f431587630dbe19dc42988c50cd21f1c460889b0e06025c49989190ff1258e243895f8a72129a499c8cb022e25b4119895f110a0b741e88933037201540a1495f92be258c43682ed06ce0cb24b1c0d70f8e226c4b149678106017438f87a10e25258e1ae831d02de24a24afc1c7027d1c0e4658853118a0b7c1e5888512de258c3fc811712da231408b80991182226c45f88990f8a08dc11a897d0cbe0bc4267870312fe04fc0a081d50046231c254895f12ce230a381c0070dfa1c0437f87030e261c8402e8083032e050a4b1c2df00c6258a4bec099118a230444d88bf0f8a04e408b832d06e2020c38f87210dfe1c0c389870112fa25fc09f81d5118e257c24085b512ce13b24bfc8c11136007c076814311860754463896712bd25f63e3889b11321f1402e8007028202d406b897b92520c724b7c2df015a258a4b6c5dd0cba0cba4b1c8cb126608cc2ee85bb11911d8e3e388c10c7a0d943b18885073a0e4c04b886d05c20bb41958233126602b41e9493391960944115881904222324496c5bb12d91d8e31588cb06ca18f43e388c1119216ec2ed85dd046e1d8c32c82ed10da0e9c04b86ab0d5a184428d85391032258c461822b0ff2040c18f476386ca22fc44c87c5065a1d8c49683bd077610240c980a30ecf1d9c48dc0830e221ca23b1c365117e1f1419683bd032624ca262c953119a0fdc465895d0c7a18ac41b84c510a60b94186836510a60b943e388c1123621b41d3809701320c3c013876292370d9442982e50f8e23044b7830f073a009c04b80990ec722fc44c87c5065a0cac05b8237046a001c380870311921c843b185bb0106176c08d8408898b0fdc321864912ba214c41b82e512a6233446586390c7a18ac45f87c50dbe19dc48d886d0d0e0c34262888506ce1aac196834f077a064c13c8932898b0b94186830f004e23141e788c903721a1c17287c7118222fc44c87c50b76085c2ed85dd0cc208dc24784c9098a001c196870106f61c0c39080830132025c0ee88c712f314cc2c4491b90a620dc172891b12ef0844186491b919619a4429883705ca1f1c46088c90b76177411b8975103225dc44282e512ea1f1c46088bf11321f144bc80970132246c37e87010dfe1c0c3a787210582020c1b883ba92f30b944ba88190cd21f1c460889b06ba0d6c148816f02e2098c21c8075003525de1ae8291079e0694054809692eb086c18649738412090a4b8c1dd03ca025a4b7c3650d0e0d2c42982e5117e1f1444283ad031e24cc1a786ab04ea0eea4aec953119a0fdc465862b0cf2257436f496d8c22173a4b5c2e7061d25a6148828d040609b24b3c53d0a8610e24b2c1d5077925764ae88c892c70ef40dc81d5118e257e24085b292bb0e6444283a310da1a1c3e383650cf2226c2dd895d106e177435586ad0466184440c85391186257c3fc8961838e0ef24afc2f702060d1418d8125046208a400d495d8d0e0d941738351061e05fc356495b90da2566173895781ea0c3a4aac1cf0779254e1fb86430d6d081e10385c892a306340c3806902d2059c4a7c00701061c043d18720929b0b9c172886d0746214a383c0070e0b1c1c382494b85ce0c324a4c49909c1250e172830e927315042a48438926b043419643f7927223341fb88190db6232c33b86690cce24d44a186b6928f021c04483ac92872314460889b0c0e186c31088c9087216ec2e785cd0422086c1f388371286230c24386b90a36129c4a2c0d70639250e2a084b9097e040c277493592722334460889b126a186c3108439128314fc35c493f800e1094382879f0ed924d649c8934927b151435a493b83be0f4a2a7c4370a9d24e63e28899117e1b6c37083650cee231433c885311960fdc40c88c9125b18442dd85cf0b9a1aac358821d042a19643418685088a0cb421281190ee61c3e00387110e1d0fde37086db07ee188c466867910a6181c4658677118a24b44428393126e21b2496c60704de0d9445f87c50d56196449649378d0e1aaa1fbc6db0cf2214c13788cb0cee23143708365117e1f141fb83a5073621b444282ed125b24cc08d832c87ef1b6c465867910a609bc37083650cee1f1c460892d07ee025c0c7839d110a22fc3e28932926b1adc466493386560eec1de82371263028c497c08305821c7c3d0874e87ef214c4628365117e22643e2809905b2194c2378481118e1adc466892f0caa1a1c341868510da0e4c442832b065a248411b82350232020c39088c90e061c043b58007084a183c1fb85cc925f0cb446485bb0cc2131c2998584925b1f1c46082ed05ca21b441b83a7012e0b6432980ab04560a42495c22b062d24a6113822f0035249e436887910e60fbc2524925840609ac21ac4350035248e08b84d09243046c2ad8371123f133c32f832c923b14842a9858892370b94186830f043e085c06f8006923319a448bc317063203e407f82270035) (ReplayFast.packedGroup 6 0x115c3294b1580c60562589c17706b92c461c986e0961f158c2af898c961b12842524b0b8b0a10442664b098faa154426c4b078112021c1d944df825615cc26cc4d90cce137a582c51b15892c0e086815c8eb31d6404147258f321c92580c32909a10d7e130835986be19bc1ac4aff8a1614341ae4afd90ee21fc2ac887495f718943294af986ca281c3f489cd10fd2bde31c861d0ca52bd607a894295e7121c2524af186ca0d6a250c65b09421742577c12709b52bb628d8ad293eb0d0c1a0812913e92bae120834095d300ec0854ae78a12141c26b4ae5872e0e5404b4ae386720942570c3a90756025a56fc40709a11b8e03180b28dc31b8c33186e095bb03d453f4adb8c221ac256cc6ad0cae129256bc48709a12b5616d83d295a71a043564a9b8a362a6a568c7b7012d2b3e50d830e959b19ec33a4acb8c0209aa560c22504c60a1a55dc48d0aa61332503c6810d9926ae3d086fd000d1d863cf876092f70d941954939821a134238bc79f0e2d24a633189178c421ad23b9c4dd09be12642be4729859e0f2a0c7c0ad005e054c0324031919e06940d481a70356063c0dc87e7117623a455d89091582225c018815702a60184565891707860ef414c851b11d222ec3f38897159624543f488bd0b121634238847501061ca438f875d0f421e2c3b9874f058224e448e85011202062413d892910920c341718a06925325ec4d589290936136a49cc51b117623a445e88eb0ad210942f2893911ee121c25283ef121d2b2e29983c3077a1ab42c682990d0a1a0c23884751319245e44b87e9117a245c42483bd140e0b8c339830f09762b2607a88f6940f1fa445e8a0710ca0d0c4e3866701aa006a503c367140e21fa563c36707792b1607a8a9b95360c3a561c4bf0982124c2774ac183b200c255fc687157b14cc3564abb83b600c255cc773084925ee333866901aa25ea55bc2f906392ad6172832e9567199c25c49c3868a0d0c15989c2806306e402a880b0062035c0a240318fd202b402a806500622acc40581b9155d2ace18f884895630c6c33984bc955f039c0a24aad81de0512555c10d027d2aa63318340954f0fbc2544aa58b82170c49f4aa38a56129a550c657094d2a7e172830c953b044c087894e94f30fbc53c4a9b8cbe129a4c5c23f13152a6608b832c952f101c2ef42c785aa0b1c04b4a9583921632548c36712c125f634988bd0fd2298c47b866f12fa2a42549c117027d2a463498a9110912a361738a8c9523035c349869912d621fa390c721010527ee34988eb0d2a22f453188f7127227ea547c5bb0bb52a3606b830e9517040c18c4a8986ca0f42543c66d0b6e113425c4a8585da0d9c1954a83839e0f0a531c69314c6233a540c245068929fe24384a694c71a4c531890e94fb04bc1a24a6387de298a3b6c76d0849298e53e8a630cde0c6253ec0d714fa08445374a7d94c619bc18b4a7b84a60d3a53cc5bb0b9929de09684dc94eb075409f4a7381ea29c62968a6894df174432d84a894db15442c34a6b87de26ca534c3ef0959299e096834294cb03bc2544a638d26212434c895910fd29860a6825094bf0fbc467476f847e0d02385c4250e161dba52ec2ad041209b2147c265051d13160ed84c494b704b41a24a59808e01241974a578d02280a52ac5cf0caa1aaa529c35b06b21a8c0d68176947f150451f4a5181de0c52527c2ff071a0d72526c0cb149714340bb4a4983be291e16d83d0948b020c1c587598e4a1e643ac4a43835629060578096947f125425f4a3d8df2078c2db4a3b83720ef251cc37307750b361668096937f0b844df4769890216d2155c0af0556025a37fc6ff0ed2109251bc5bb0b9d28d63d1870094671a0435549fb8d7a1ae430d862113f528c62f385ed0b9906c60d885130af928be24384ce945b106c0508418945703bc514c30f0cbe12a2513c68d069d289632c86cc94471bcc4774a2186fa0cb24ecc1e313b1287e37989b8943b18b43644a1b8cb21ab24aec26112b9286633d8342942f1bac4c44a158ed610924aec39f06b5245e4ae891694270bdc18c4a118cf20d0a507c2f9062d28361d283a7012d282e3748a098ae219dc36f4a0786ca0dcc1ae86990d3e2452398c731084a1c463888772940b0b9c18949cd871e2732501c5590d9927c60d2835d06c206a44f84a0187460d0a4ffc241073e0cfa4fec671097527ee34b843893f30e6c1ce809693ef0e341a149f58482025a4f9c263051127c6157809693df08a418e49ed84520c5a4f5c6070a361ad24f4c45308a21ad24f3c6930d69279634f836293c71a0430886aa93c31a1c35649df8cae1ab24eec34313b7198c1ae49d98dee0f4a4ebc9a31121275611f83010689274e11e825093a30e6433c86dc939f0b94188445b850e0a2422d8076939b0e4404b49cb848227064e08395139319a41a349c7847e0c0419f49c58552270e0d4809693830e5419f49bf8596025a4dec227062d26ee17d83169373188c35b49b7892a12ea4dac1e302b526ce24384a88e671e8c39949b185fa26be07c8318935b0b3c11582509357257418d49a985a60b7440949a78a5a12b23a4c7a30e9115be2b78518934b19bc35d48a5914a006a4d1c5bb0ba126863e888d3012d267e24b80d4933b226c3e3892890d721ac3db801a93371ba444749999122078c481499783c6)) (q (ReplayFast.packedGroup 6 0x1140a14bd78dd61bdc484499b9336225a5eac6e70de624225e9c43f087a12b25e8c3e307ca19d25e7c45f08c6162a5e3c4a7088a12a2282c48902d614945e385048acb2f1c2b24bcd87b60f5c2544bcb83820dac1de4bc98dea1b9c44b4bc7891213d42534bc581de25aa5e1c55902412f0651a8120975f1a340d08bae977f06540cb86cc977b119423186c897770f6c1ee866097731a342ae8bae976f0fe43804bb586da1b325d9c397137d2ec6244851d094d2ebe1c086cc914b003c4524bad86da25825d5c16906a90b1e1e983cd072e0b1a5d4c905175223f25bfc88916fd2ea62438b9c974f011c0228140974b0dd41bb870c974711dc37f877497431a341b68a02970320ec5c04b9f90ae00640078017102d2e760748b9b8a5a129a5ccc68d14052e5e17b8316972b11d42388b8a97271c343b2840a972316ec2ef4b8f87de29ba5b7c00f16dd2e3631186bc971715542ae898c83ff09642e181fe818f122c08780c6971320743108b77801e2dda5c3c0170f312e1624584a6970720ec35e86b90c36188434b8b818032005c00787a296ff006400b800f0f7d2df6347834e96e321c45b84b798be2020c3cd863496e32de45b84b7b8be21d2e003874b04b92de635c86bd0d2a1a5c313800e96ef005c00c878c96eb084418b4b738032005c3fb4b718d721af434a86970c4e2dbe00c801710d5229600c88a496db15442c44b6b8aa21b7a12ac255129d1d9e1f884ac881b11843b3840c96d319b425d4b67915623643eb894e96cb1a0450383bd07761ab40cb84f50aca028c48d878a96c70f543bf894e96c316dc36885ae96bf12542b68b5696bb0bfc1318225047e083c3328345068204a41cf809700c60b441284b5b81f60494091815913fe018c04b4b59859e0f2258bc307162e005a5abc6a30a312d5620784d893cb0bfc1d189e496a70c1c182843296a30ba41758706969f115c22984be942b1a7c1ad49f180be02ca2b7c4950d4605c429e856e93b719a44ed49738aaa156455c870b0e461c3c2df866082470c1c24b812302de035245ec6b10d56149c29d86830ed922e633684bc916b19cc25f48b185ca0cb2456c2e5065522a60b98432914b005c3e848a187be12fa44fc26104c61e0404b489b807201da441c9ab0e0e1ce43b6860f0445214604689f080371f6400d48358fca20d23fbc7a70fed205e3d988168f7f1eec3df47a38f5e1e8a3e8c7d111491e863ea87a08f3f1f843cf47998fba1e623c9c7e90f251e363d5878c8f131f1c3c444398f9a10e23bfc7cb0efd1d76021875c87c3014c1f043d58f820f523e1c05112e5103e234840e8f031f343c0440d88c21032205c461081510262308408881b0f64206440b87b2102a204c3d9081110e63e184388033006421c400f801e10e200bc0170871006e456801a906b22e400d47f78fee006a40bc85100351efe441801a8f4720d400d47a19152006a3cfc8b500351e66458801a8f2722f400d478d902e006a3c4c89b00351e06450801a8eff227c00d475d8f7e006a219c43300350f861f0801a87ab0f5400d43e387c6006a214c42900350f7e1ef801a87cb0f9400d475b8eba1d6a3aac75d0ea91d1e3ae87468e371d7438d44258f121092041c7890105001e3c480068e331e2438c47098f321c22248c79f09211d063cf87408e771e7c39d472d8f3e1cb23b2c79f0ec917163d185c48efb1e8c50a47018f461c0238fc7a10e3d1dee3d087928ee31e843c045c58f1a1712248c77b09211c9e3bf84908e471df424844258ee21092041c72701051c7e38f80828e1b1c8c04140078e1a001a384c709000d2a760238a9c8e9b11943a64aa587ba2a924f8c09313e1259e0228966950f150c54349dd85fe2772147c61f051d257617f895c93ff0bfc4ff49ef85f627ba510c2ed144108e60248238823b011c08e423b809208ea248c3db092117161ee85c48c6f119431b447788be11da1fec3d707f918d623286348ad3118c2b4456588c615922b3c4630acd0fee1eb83fa80bb011402e405b808a016a206c04b0819102e025840a8813012c204447988be11e2090c0470241047e023811e8eb30e8c3ac42ab88da0aaa521c46b148527b617d89ec80cb0134032448388ce120a09ac04f026904de02781368267013c0994973855a25ca121c051048515f6235857c893b0f8c24e440187be1002201c3df0805081e1f282068b930f942e4457f88d615fa2bdc46b0af519062368640881f0f842074acb85622b2a0c7c04d031d06c623581b092a7013c4a94b4d87321bbc1e84b4b8b7617725a4caa10d592d1e29c8ad2968b121c08b84ce8e4b1c940414b43823e28d60038a350e551d6633c869f0dc90e1e3ac83869683045c43a47018e02001a59fc05f04a12cf606b89ce938b02bc4e24b3b81de0c3a59cc65d0b9d2cde34086a8966b04bc1a14b338a722b3a37ec00704461bf43d08738964b14e45924b318cba0c42164c2d90592025a597c26306b51dae350835a8e0b001c38287348e9b109431a876b0f461e52388c25d084a1c443a64b2d80c61b8c0b18459006a01e2595c67b02620d0a594c66f0dbd2c9e22b845905192c9607a8ace9647013c02887e90cf20d22590c01d0e0d2c7e09684d8963b2b4404b82ff009e014419f4ad190e22b4258dc51b13c12c6617f8b178d4209941ad444f889e) (ReplayFast.packedGroup 6 0x21dc29987b510d221bc35886ad14361a143048611061a34565678217043e037c4414cb78a66039c56749d987de14e456c48bd8f6a21a443789d910fa344c10b821f196e0c3c06f8707117a183c304876d199f149c6674cb78cb2286c5a88cb69a270c5418680df01e219641748a1b0e0e32de35585270a7632da67bc21b0c2232c618686590d5527664ec8cb10fe1276603e88670dee2764408821b061a0c5432e80d701ea173c439860709d215145b486b493b30b3c4ec4cb180fa219c37b80e7062a086c10b821f102231d44398cf710e21ed4434886f0a36151c29f84a7095a2dbc245848907ea32c267bc07d19ee219a2a9c5531615344631c89d0966312e425d83e701ae2cc42e84d0f93561d7c1fd4d058a5a2b12622c09f148913ee09481608137058c0d3815e80fb13ec03e886d1a0a1ed4434830d062a17442e782e905d6035c07a80e701e20f9c1f5870710e61fc430386590f6a21a4437809b10ee073c1de8aa70a3614cc29084c110fa1db427285e710ea12fc61b866d10fe1b9c35a4aa7853216342c480a703461c3227dc07d1a0a2a0c43b830d062a174406b80f501ce0f9c43987f1013713a4260851b0a8a286c43e407d90da34143db8217043e21ec2078d0d10e601f454188770f6a21a443783c3077606f40e381cb0fe213a404d884b188a21d420385db0bbe0a8c11c87410e19026e172809b061e037c383409b87860eec0de81cb06de1c3203ecd0d10e6087c10b8d050f6a21a403e80d701be039c00387f10ea6026c053809f083e10741f3840710ea2a9c27284bc813734146838cfa80fb341c10f830f05d62d4439a875119f601f40e5809b0306063427d816c9a1b03d4685c3ef145134262b8867709ad341e14d82970bb92a9e242849310e603d45534d058b7621ea681c217043e2d443808d0181be0c3a67fc30d0cba174267ec2170e0d33ee10d82c099f30a44143861d04d933de37b8b7099eb0e6433c83cd07962ca41554cc199821aaa679c0a1013a162a678cc17099928ae1f78a2a99df07bc1864ceb86de0dc448d871f0e9e33ac28f852f15720b04676c6830c1a1aaa675c71f0e9e1ab435886830d0a263430a82c099d31db40f7870699cf105c2e64b4183aa0f0a551cb410285277e29589df15453396316898c99c7101c2694ce18f06159a66fc51f0a5e1df266ec1b50265336e17d82fd10d5336632f84d099af045c0a14cd581b21c1a669c6670979334628f8ccf8d0a1ab2666c6ad0d56112428f876c99970eec1e18c6106de075c4c64cc983ae0f0a663c1b5026d33160dc81589987156c2a9898c9873154461c4cc18caa173265fc315061a03ac5a84cbd8e421c343808b5101b60c3a65dcb3906192ca60d381ab165132e665385cc996f18243b645e38466178a65ac37519670ddc4c64cb18bca24fa657c1c912f132b611985e0995702dc08e4ca98e5a0472653c6550d5132962ac855b1489328e0818ab096532ca41a14ca18d72192c35d4c9f89ba135c0da80c90265327626c84dd0ee619cc0db8b2a992b1a2464a4c9b890e133264cc3f316a1325e24984b8992b1a2c4c64c9380aa1072648c10d09b1323e02a8c8d85760942645c65b0bb5322608084bd0066057a643c5410975321608b8a991907197c2674c81880e176a63fc69718fb150435c4c7196e22042632c87118e2186c3108c6518e62dba63dc62b0db531e633686b6924f121c24f892698ef03f4082886a98eb31c45b8861f18c931ce34b86b898e31adc35e869518c931be17d898a98cb21c42a08c6498db072409f4c6b845e089c4354c3998721b6a634c10d0aa22d52633c673097531962a48b6e98c7212c343886298c30dc462fc1c30779316e06b81b902c50ab61568c5a98bb087c1884b2f860a2cba62dc20904d50b3616f82cc98b30b941b9832c98af08ac5074c55807604224fbc2ff13ed102620487650ed9314e25c8c518976313e01e8402917322e42288b68989b039c1874c4b8cb21b2a624c2f70689311e246848f127d311633d812d1309310e3b685610e19310608a8111129d2bee17782f10e010b6616c847f15f530fe0818ab6987b15c448c46718ce212f261dc3730d9930e631585da986f15643644c35895a2ec41f4898c98670b5c1e94c318b9a196c2524c2f8a461ab2616c5ed0cc130ae1be8b9886f70dec1bc870c985314ac3564c0991b23022613c48b095130962a88a06984718ec32942d5879a0f4c16a89f89843064c0d0858883230dac0c883bc983f1d243ca8634983b1a1c381419183220d4260dc29b0e9930662de85cc97df0bb40898bee982f196c2ef4c158c721a6c36d4c138eda16fc3834c1186fa1b2a607c617181b10943c84c0b89121292318c6310d9530263eb88ab1319301e0e883c2980b240c376890e83eb07d43304a1187322842601c45f08c61612600c2fd102d2ffe1ed83d709492ff652c87b097f7237445787db13192fe624c867497ef01640a24bb387a62ecc1e64bf583a21c325f9c1c107792fc6176835097df0dec1964bed91ce0064007801710692fae2a886cc914b234c4524b738d2e1a543fe800f16e52fa63108b7e970f237c3108019001e2e1a5f3c6950d2e2e025f2c10d06852f8e1c283830e412f860cf813e96e71ff434a869716e52f7e173835097bb2eec176884e97b714742c44bd9808e))) (q (q (ReplayFast.packedGroup 6 0x379c18b4df58c0e37c441d82f9062e089c6fa4df79be220ea6fac6990b762c4441d82f906c20c5c117878101960c62588c21b0b9d082e217809508622c443118b89170e09ac105820311c6181c6f88df3862e20ea6f6ca99022e37b26f8c21b146d37b632f8ade962310c4213862911ce237c6f688e30c0e192c6f98857162222242dd826f113a1174235846d118217341f586ab1466345c32c868511d62ae4370875506ca0cac1de83bb052e028c1604b118c0e192c6f8846b08da2c426f9c46b08da1d646f8ca3311d537be29988da9bdb37b44734ddd85da37726f6c8711baf1a1c6eb4deb93561c4a51aca35195537a614682870c0e379e10885ce9bcb0b9454c4de38c4e187c00c4de1838e0f0a6efc6b708ae1ae24d2c9a5063937761be832a9bb70be418c4b8581e22d4206ec0dd1709154e2a986ba942b0e4c50a4dd9890a129a204c4090bb5375e30386aa9bab19bc69d435585ce0d5418682790d55374e10c8b5098270fbc6094dd184360c526e7c2dd0791373616e83ce9b9722d418e4dc98dde371e31c86e098030bec6004dc58d9a0a8c3644dc381061e6a6e0c22f102d36fe1e983cd05c227e2335c66b0dbd36f630886ae9b771a545cf4db984c20a1a6dbc22f063d1dae2fe876a9b6b186c35b4aef89362bba6d9c7250e5e04826d8c90f06e6217a6d7cd670682083c15783ae8d4b2f4421a84330d49327e2498919193e06d46ac800b0265348645c8d209b5b189430e8bec9b571a842fe83629b5327ec6c4c5410d6925ce5dd897292bf03a44af4d858cc636125adc01116b510261ec840898df004c6374b5d80262d72594c6791651031e06e80c6930f124c4c34c358d3e1a6c34e8b6e92e7118c4b944ab895630d2553cbcf154d36163348d889ad70f5c6b54b9588c62e52652c4631949330e2318cc29883011c6204c4388c6310a587c463161d1416348850496c71d745b14b8b88c62e2a204c4630811343e1eb8d0e98df00546374c4787b6311a4e1cd57138500c605680309317004c4c54b2987562ca2617c685185d35fe1738c4c83ff0bcc0ff40c785e2031a168c2d11b0935d63348d7e9a771bbc69d4d558cf2355253bc67b14ed2d7e29e8b5e881b012c2064b898c462e22428c08710a129f633d8a7c97af19ec6ba499b97ae266a6d3c6f517192dde40e8b7696df21c45b7412381f6048a207c051081d34863508d2099b70be466d489b88aa226a6d2c053081d368e1dd83c306d2075c3864d8b91d6003c6c54da18cc217742f786369b3f181c53c4d9d8b760fbc2e84d9b81ae057a6ccc0ff1b2f08bc18d4c899912365604d8136806300c40f54d938c3e1ada6c8c11718d9363e20388ce9b1b0fcc10f85d09b1723ac00c80170f250e3e1c78361040609aa6c4c9db06c20e3c1354c8b9916134259fc2db167d361e1c682ff068136161168b3e9b0719ec69844098ab215542044d818cfe1aea6bfc673066e1382595cae51656025a6bec2ff04820e7c1a04d7b8ce6135a6bcc0e914e1262e00a898a9aef096c2fa4d75893604bc2704d7388ea075c2c64d7188ea162a6b7c5bb152d35b668b8ccc9ad70fac1f9893e9ad3156450186570999359e1a281b30681359634086c89ac71a7c1d186dc9ac30c0c09a4d5f8dba1b6c0db857a991b08446464d5d892e356c339831a9ab7089c11783e29ab312f425d84510805355e02780510689355612083a90681354e108831a93170c044c5476f86021dba6a8c497019212fa60bcc1709a1353e10987069a63033c6984d4d85c619826a5c3750c661b2a6a4c227045e1e4a4dec2fb1379272634c89c89a8f146c35c4d4586020c0c3df4d438eaa2ae26a0c3f912cd34fe25d84b901fa0f7a69ec38d079534ee1cd863d0db934e65f187211a6f15743664d3588da11ac36d44ab87b60f5c2554d3383ae0edc1a781f1052a253a698c1ad026934be07580570289261e27189869a5b15b434e86de805f057401781609a570c041f04d2981ea039c3ff4d278d022af253ec30314f9349648788cf11ee29cc42449c985f20d7219fc9c9067d348e20385590bb619543644c538926138c2a28c52948306945204d218d321a8c5f64d1f812602541d94bf98d3a19dc5fc494988661e841f0804f0cee252268dc439002e00641f183e10f4215c433b84e109ae139c0994d178d0618243554c75843632ea609c4a90cb617325b8c2e512e922f629085550b111ede3b687230d121982382c5bd1825154e33684be80fb345c43e85530a3601f443387b70e0a0c323dbc7b70fe2345c43e88bd10ee154c29688730a62148428d807d0f6a21a443786590cba2dc418a85cf0ba2035c078860707ce2d4426084bf0eda139433685e710ea1ad461b8bc896e3345c43e851b00fa1c1443347b79a2e21f42a9851b00fa219c07383150e0b086c40886f516e1154e45e88770f6a21a42a987f101ce07246268315027e061c2c482e905d6087c61085010e09154e2a9887a868f0b6c1658ae5012e04a41a3455380fa219c56288731a2e21f42a98c751021154e45e88771a36212c56288730f6e1ed4434886f043628dc4d1830d062a111c305865f05d20bac0788d0f0e0e1db4207855310ea3476096867b09ca261268dc07d10ce345c43e82e5061a0c3c10d80f5102221cc63ac6f518e9346606b83128e0b1c140b64d17917a) (ReplayFast.packedGroup 6 0x2cae0458b2a963b022c64e42d581160b52166c08b05992c5e0458bb2858f022c163400f8116003a00bc08b002d2c460458b1695f3022c5ad4ae581162d7200cc08b00312b860458ae4938b022c4e24a7581162b82506c08b141927e604589f894cf022c57c49f5811627d24f4c08b16390b2604582c89387022c4e1477381161dca4dfc08b137d131604584c492e3022c4b849cd8116273204bc08b012d253e1ff84c091d7085c441403d897200f425d48e7897212ec4f48c4e91c7144433a443f8b1210fc2c548df86da0ef246dc2ff0689235e1b383ba91a719ec17f8a66913f00fc201488981ea129a39ec22f085d001e003873d0441215e20384cc907707bc4a747fd8a761ac21c7c38f06b91f361a08d83067d1bee2ac8a2e88db2e1418a44698d321aea233c49707c510c62ac8980885f03fc18f4427821a134a105c2f7063508260928344812b19ec533408b91120824473808b08ce082c23686f30ca60aec2178431084e02543e688eb08d22dbc265c6990d6d11a61b683ba812b119c105846d0de6194c15d88570df60eea045c20911ce222404a808b10ae236c234895488d708ac55b446988d611b41b2837311d61b9c370445d86ce2552049c37312a9022e47388db041611a4217843108d6109c3e688eb099620ec22e8b6f0d32022c10880930cf6237c35d851b113a1ff468e812d11a613842428dfd0949227607383148f9303bc53a4093886210bc21388db0f9a23ac22e8b6f01261a64105851b0d75024e46d88d70ab225fa045c431085e109c46d87cd11d611745b782ff0d32082c04586510d6d022e34c820b085e024c0458427052201dc00587c890e3029c4c647c992aa0d94589445d913a1f2422e881d85ce2ee44a5896b06da1a341a8802707760ef405c8d328997239c3e684cb11d51f3633c8d3489970bdc47388db08d211ac26588711742235c5eb8b11062d132e46d820b0f9a11a4049808b08d61a6435b86bb0ca2146c0e785890ab2235c5eb8b11156e0a241488035113d025646d88890412239c40e84cb1076073c105842f012a10c4233842708da0f0c1de82bb06ca194c37388eb06da2dbc34c82f906b626f413544cb91b622743e4845d085e10c4235842708da132c42b88df04360c3418a894b0cb2197459c8b6f0ba2184c3058759005223ac5a8876d0aaa1b345d28781857e3322265ca9f0436237a104c2091076132c40e8cf711bd132e4448209107609bc265878111c637bc07883149bdf087c46f48e39bfe23ac5198449113a1f24471830f16a2333c44e845d1bdd238e6ff88eb146609bc6678449113a1f2422e88e3061a2d446f7ce070ed9238e224889d0f9211747038c0f01be230610b893e8f032224104883b04de37bc265c78111b611ac2368acf0d621ab45698a1b0cfe195c34286831bee23ac186885718c237ec1b2836f0dca19dc47188d709960ca42688407118137ee013889d0f92117445688b103de02dc44147819bfe2b4c47546fb88d611b41b2837311d61bb4370420991121bec46d820910ae22743e4845d199e37fc475868106e628e43658a3315a60ef42f3829b08922efc051898c84131bec46d820b0116109c46f88c11c1223ac6fd89e3103a08ac18f89d911a6040c08280fd00ca01dc3c0825104120a2a704c2f70416119c23686ed0ca6093418b4e078c12237a6ffc20b08ce11ac23686ed0ca61b846d0c2bb06ca0eea37dc8890df637fa265c7c908ba1ab450d86550cae0cbc2ef8da109961e742c48e0583ae246a6ffc8eb11be238c4608dff10ae16ec44e87c908ba345c6308e050a3e14bc6658ab90efa341c3c18795123618dc0eb80a70bb6162c20385689c0b318468b85bb113a1f2422e86b10d5a35cc3078685131a341c6654e038a5638061f78ad89bff11ac2368759157e21c237dc58111121a9c1da820b08ce11b435f86fb0ca637ee16988df13c62072444c20b08ce11b444482dd0ca61bbc37c86f511d6236c69388e69beb08ac18f44c98992177a62ac4e512312c4611482310f012bc65cb8c55142525ee1f785d284172c4421786231b5a082c6fa885711be238c2dd826f0c0e227422e842f0862109c51b86ab0cb219fc34386850d062dbc2e686b10056111437f876d0e722bc441d822105f208d44bd835a95e3146c01583e7113a1f2410b89430e0e035c25180b711a622c445a8af09beb181c3258df49bef10bc218846b084e11b4343868116de1d644754df58d5619fc3408dfb11d5379e33d89189623192c5884d1f857e2632588cb11103a082c3038431084e347c44482dd11be18a412288e31bea37dc18b866f1bcd347e588820b11be20743038431084e18a468f883b043628dc4714d1f876a181c12288e31bea347c5cb88569bf30b941b9832a962320745888431084e18a26f9c77d057a0afc3904b1191c6082c2178431170e37d45888df31bf2215a6fec3ef118137e6303864b1a3d37ce47186071be637e46fb4d358d261b9c69a4df985ee0c644de8317068a00ec6fc4df38cd228dc108821b1be537ee33c8d349a3f21c44448095012611ac236832105da0d9c1d686e111d61a341a783bb04e228da588c8e30c0e1bd416e85bb1bce19bc33186931a3e2c4441d4d1f937a0f2c18b83191a3e08bc1a28df981921e026f3c5bb1be220ec1e58de70cd20bdc69a8d1e9bcf)) (q (ReplayFast.packedGroup 6 0x12ae25586cd0d021a344888e5510f512ae36686cf0d1a11944448e5510da1ed443484aa91131b3c2328a07116e1f8c46684ab8a5a399a060c0c1106212ac2a88559111a19ec09684e5111636942708485111112ae060889309560434096888d19c62212255c0c11062224c2558afd911a221420389e9899a195c32d86cd193a177a255c4e51116224c3dc8887110a27a41b288d310ce1a345dc837f0d9218b429680f5039a12aa4f4cda50cf6396c444c52d11111cc610c8706818327a4060810d025a21c42ac8d2711fd03064f48b9b1cfe13ac678832102721cc443880c11a4e2442060c04713fe0c8409c8cb31cee39a47268d6901821cb457e80d7061e196432f8c37177a13343168407199a233257ece7906ca271c68d897f00c205640dc8bcf0b160f0c0538ba48e63348c7358e7b1cd2390c7268a3315a61a046b280c10892147c5de862d0e6127a6672810d025a0494094815115fa0d2c34c887108c6156447e883f0fa6073c6808a8305760ef41b286c716422e9404c82bf13d225744104b21914e1f4c236821104a208cc11f85dd0f42170c590487190e221143ef88b311c2232c47e81cf1a020f0c2678e4d077a073432f8375174a020c187830d0ea603c46a782c090e339a46b48e65099e134c32b848d08c21b343648d4b039e0ddc31683c30b1610fc4384d69918a073c0e68e4d077a0dd46b44afd9a462bf42318559107e1f4c453881c9a4739ac69186cd06da21b467188749a47195c34684cf10e928761ba80a7192a28744c64ce597363394678c5590aaa118c73f88fd107e1f4c45388c5039e34041de836506ea1b1c19f82330bba19742e0830f172a03c42c685311549339667288450fbe22cc47088cb039e07341e18e4d077a2e941ba846d01061d4c67d890a99cb2e6c73f84eb1cd233c44aa8e4d039e22f41b68375179e162c21f886d10ea1ed423a8ce51a4533c665989ff1cee386406b81011d020d944e3833f0f121e84119840719e13a06512830e9cef39a41908139002202d457c81230372025c5e780990b1610fc1de837706ea35a4732891b174a1de43968477023a338a6b4c43f179e1f4c64a891b117a1b243168ab899671eb44198839106e20fc20381cf1a4618b43198d691576073421f8cb29c331a6417f81391cd239e41b2837706ea271c68d83430cce25fc00e806102b206e45e785890b1610fc28d84bf07ce38647328e7710a207aa73bc0990e3e1c4c3ba805b1cee11da70cc7d3118a23ec23a8d011c32268a4bfc8a10a3625fa73cccc513fe01340308063012e0e844e387891cf21e8273fc4e5039e237c1de8e7d90e60d944694e7b905e2e8441f4e79880e35a273bc407083522861f188a09c7304345174dff860638e2601cd1b1bfe0cfa5cdc49f09d604b433d8c0301ae39dc17f8b9b06da34144174e77893e300c06b84eb025a19ec1a18365173736945cd8e5b890a195c5f584e09807127c275812d0cf6369472d867306060c0417f84e10aa214b46014cc5998a0ef273ac6cb1a9618b45c54e718caa1b042ee4e5b893e13ac096867b068a08fc1198da51c72396c03081590372270c04c8e731ce2341441b4e739a0a2112738c52d0b1216342a885550aba11c42708485094a10441f785df0bc217043198bfa9cdf16ec736c2750b9d300e7358c03176a21b2735c87b176b1a345da4c0397fe162460181b902b201843ae886b06da399a72ac2f706320c5c0a58c4904023952654cca9174939a61ec83db114e15642664e679ae616242c286cd0d9e070c238863319293996023804b09a5398e41f8d0511d9398615f83c29cbf18845c04e5d8e5a2e9272dc7a31a0a1f4272cc0f901fe1efa72bc2310035395617b8d570d32284c07c80ff17a1394e5d088789ca31a1c6144add8a5a2b726b8c07d10f107360e68d709c9f06f40e5870c9a030bac6804e4d86ee317a060ccab023a03041874e4b8ab2326a5c9c46117253926023804b15ae1f4a723c2eb023911b6236830c9c8b0db44aa4e4391fe2e8443e4e418c461aea71fc57d09c12c361f78b0d14d138f60e185889c7737143a686c89c73126c09780d503622f5a71bc31b045e356271ac0fd020a2f42719cda51a3938c620d8a2d00b538be2a48e1d801e006470e4e2d8af21b7a715c69d0aee1b92714c4e10d2e15f2713c06302c138960ef81d9012d388e0198d589c4304b44fb4e1f86ca0ef270ec0170fed386e0ae81630256018c04b48bf8f8a226445f88c91c3333f43864e17801e005c00c87989673003c59c4e159aae29d44fa4e1386ca18ac708c5510dc1383e030802f02be271401d82508497092c0b04c1b8bce306a706c6930dd21b6a67ac6eb0d2633d2705c6e70d7138262a48df69c0f0e8c17f83489bff090404b4dfd8a82362a695c3031a552a1e2718a869bf7003c00b80190f4137de00b800f0032006a6f7c0170032003c3cf4de3807a1e4a500c2ff1401360e34f8d829b7f00643c44d8385fe19d25f4c61b17d134d6027805309b934ce53a86df0dba15e431e809699eb33d44e84d1b809e014419f4cdd8bee10e2664c0d7027d327e14c8cbc993b08cc1b2833e989f15245bf4bb38926327c26e4b8599ba135a5aec9230ad125f6302820e8d67298c4be86b316d223da045c08b1bc52d6e0458dbe9483022c520434781160d1a59cc08b1a35) (q (ReplayFast.packedGroup 6 0x73c2968aa50062233c48985890aa221c44808487080e129c56b80d716052a9621880c1121214b473d8901090e2a9406b84a6954b10c44d78849018233a46a4831e935f10c44a2cd05121121c633d812d1cf2136c06b8dd88e9f0bdc2338ce9173510c62188871111d10c63a782f701822a94218846780c20134081831b044e119c6ac4431954a1d3c17b8431135e19ec0308055195a3a2c17b8945191a2c764de879e928b23b44628ce5128910c655280630e9e0bdc060843101f204944e1815c886303045528da5163a01543a78431195b241447788c711f2240c20383ef083510c66568559086223cc74288c2995b01843d089d5029233c2552c74f05ee03046748b9b1549316e06b8a709737040c0af831b1b32013c1138d5b07be12f2552c0c10e9e33a417b8aa51736327418b4b9b98b61564646890b11e62e6c4654c8d9d0e15646564c5b8cf6316c47d4aa59b4a03043a78ce9163a2a9448288ef118e23e42038ad7021a057c4ea8c8c954b03046d28b1d1d1a2a943a74c5b91fa16ec62d4ce981f204940af4aa5954a242c47e88f3119615645cdc3ef145e26cc0868d9a954b2a942dd8c5b0ab22e6c656c98111852e6e67480f9173604a46b782cd19592e6e5cd8c4899d3026c0af82cd024a35bc656c23304a208446ce8d2298b70bdc47688c507de17441088945928a29c2552ce8911f525fe07d810100351d3e3a78841120a223c3eb88ab11b2030473d88f9118e340419084071d0a25fc2af8c5b00aa106c20e843d00562a942ed85df0c5a33a262dce85080e32b408684d11916197c363830f18b60ef2656ccad1ad328ec0b04cb39a4e2252654cd27108d1d3e3a78871912621c4590888c966304043df4b218ab23a144424871818239ea3a7c8711ca619ec5908cb30ab239a47328e7311c2073c2c58e4d07860ef40538375174a1c7c236874f19f52c8665488711ca619ec33380c1107e23f40e783bd06ca0f0c2dd88a71ad2340436385dd04660cfc0928b2100c205246ac4b218b76177411982bb0fa609445908211154e146c5984ca99ca619ec73148719ca619ec4388cb3107d21c633d832102723a5c3ef88e111fa232c2ac81cd039e21c46808e4d19520ef274bc67b1cd23a6c2ac8e651d2d3a6e33d88fa9d2f073c5e78a1c9d2701340af4e91945e134c20388c29ce715644f48e651d21398e73185591ce627a47328e691d23118450e4e539ca63a340608da5163a3a5c7498e911d3325541b6807c9d2f211441b8e87107d3a561f7821b14dd394e74680c11b4a2c747498e911ca532ce2ac8cb310893a4617f8e909d2720fc47e88d50fa6229c54181cf1a020aec40e8875077a35a417f83650d8e27d41a1809900c604945908ba49d231564438810d06863a3e1b289549d1b013c028808d011e346c46d83ae9d1723ec4858e8991923a1e2ac8e85880e27a2741cba110d927a621389e8963b04b458e4c4f8a82313a740c0f901fe0f8224ec515093939ce73988f29cff121c5858af29cf719ec0968da5163939e633d812d02be057405689c29cef15642674e6b85d234ae2238d0e943b073c2ac83c31c9a0ef42c5843f123a28725edc0a70b1522262aa8bda82a319cc6958a768183030448988971112054442482f71202242447488bb119e13ac203810306360844115882b121e16ec55d8d6f0bb6174451b82a107d6182c3be89778f2a18da0a8c0c1112e242444489011226233c51a8913119e101c086812902a2134432f865b0bbe08cc4bb87e91ccf0b341284a35880e22ec3f383210272073c68083bd06ca0cfc11985df0cba196c2e1830f099a1344078855b1469396e24780b709a139560f785de9c87089416482509113242433d812d09ca275447b8da51c860bdc4c0855117ae1e4c6a488889c8724244eccd05109105561208250818303040aa82f713b204940a58e19993a0c6a4ecc0c113b2055264ec227045e006a4ecc2f71b4a327433d89d513b237fe07c8c8d81fe006a4eccdff1b6e006a1f8c9d912050556060888f120a0c844208155021a04b4094815111f2223c42087d90fae22ac463840709a2196c2ef8233059a0944108897e82ab24141f88e1902aa23e43eb88ab0642231c2758407020203ec4f4801b195a25fc11f8c8d0775386647c87d71156236419088c7080e34044f4855f0ac625fc65683bd077606e40e5815900aa107420d843d00562a942ef8d0703de2d9a656c3650d8e32b419f497f9a020c5418680f10cb219741748d4b0bbe12ae380873f04710fc63ec87d711b2241433d84e511de369446384ab01ae25ac43b89ff11a60e8404b83650132396c25384a9178e0fc46808525077a0eec1878aa5037a341c1748b66895719ec4ea8dff003601840ac81b911be21dc70f88d28183030417b84ab12fe04940a5831b15fb089c11787be92ff12ac44980c112fe22342ac8afc92ff0bdc33d84e50686222c6d2888506ca14b472d84a507de2242255c0c10956013c0968125029625fa691c227045e1f42678c31f19cb089c11787a092ff0bdc275831b044e08bc3d0855912fd338e50989bd01f203fc3d044ab818212ac17b8c9d951613aa5cdc2331add12ae17b867b09ca27546ab83431b4a12ac2a884e117ae356c1f1888981fe0c6a255c365095623cc46188a30f9e234473385330d9a23d43468e5510e5) (ReplayFast.packedGroup 6 0x23440ea896507860dd43c080e7061e051417487c9813e008465e478186e607541868315197e0ba417580eb174a1c0404f8bdb0e562f0c0a145ed96a20c3227ec68b0aaa1b32233c3db07ae228c53287f487db011c3e787c90f4900e66308df3199500c601c84670072225c018886507da2454484853311d222ec3f38acf18c22a7c4f086ad0d0a049c1b781cf1a0201b41e14127804e22c405b812687db00e41f68467909210be4de89b11a9210bc3c943ed806200e4432889705ca242447488bb0fce0fb447b81cf08ce0dc41b7836710fe1a643c085ed11d222ec3f3849306ce0dbc1b881cf05ca0c3c68083c301ae03c425d8a9f0a3616240368aa709fa13fc0fa87068f0300e444b803110ca0fb447b846706ce21fc34c836f06e224240e782e511d222ec3f384e50bdb0c3c68083c3120203c454f891d029a01b45a1882a88cf255448443ed807225120a6c2130e021e04390412787760ef445680a3052e20ea01cc0310072223c0938907029a17b44208b9b11f21a0442e8373140e1b2c2b1855f06e62b4c51c83bd1466028c14d84490bce3022139c68106e609cc45884c7140d09ce17283730cc237e42eb86ca824f00c401c885d0bda2104447814d02060dcc139812707da119c22143ed8fb2040c6ae82fd05f6006c0308c8884e72ebc08189ef104621dc27288f9118e2414176868d06e61f5c45588d91bba288451383510322352c36583bb077a08d408681190be209cc138816b02f60afc0dc815916ce263402a83ed005917b601c888f006221741728373153e22c46fc83bb077a0c3c05b81ef052e06f405180f116cd053601c88ef111e00c4643814d1081171664e831e829b21745d7887705da1a341b987d7115623640a68ddd144230ec36584870232157c15086610bae07ec2f6823b0e7e1df438085c5178e009c66f4c87806200e442e8c5185ca255c4774c2185fa03e418d4baf85f226f44d88d990035053642e83730fae236409c868d05da377451086cb175e0a841de83511c9e05a474f4039829a3aa40a68831007232ca5a1c51b1c811c9e24a8c8680730534442814d0062213401c888d0ab20b943dc8881110e0c3c1868727070a0e0c0e6871d11211c9e0138559115a22c436781ef0232046c1508701039a1c8201cc031029a21343938ea10926139425d814d0062146c42684c305ca1ee44408139061e3404078830d16860df443380391ab11c9e06b8942851f1c3c39340398422124c27284bb0a9215045bf84bd00722244147821b10252d0e45688b103de30845a14b9b8206139424984bd063e0c644c189bd045e19a469a83de829b00c40a680931d7128ee08184671736125c71b44439476058a0a6cebf1d42340c018844301263142093c103092612f425d8541024e3a6c7518ec10cd20bec6bd84db1a6a0f7c0a6822f1d7a103c1284ec188ce2e6a751c0111d453a6e0d5857c824f040c0b1815d009a018423381271d3531466288103092612ec2a484bd1cae212c34684310f661b342a88ea31b82100c0308ebd1d493afe0188443012620b2681c4431d4200c4272809318a12e865d0882e98a320b442d8e571742212a50ecc51192d110e049803110aa213c3d8844310b62874430444380623a8475f849308851c76390870d1a0611b2221c1cf10aa213c3d88d01077a0f0c40e837706ea10c434c88bd00da146c25d8e4101ae217c6e8880e80db163455380a708da1c9438f87370e3a05b40c3818901e2110c13d806c9d7f00c442a884f0f623a84272885b103a15644258699039e162428d86bb1c82181c42f8c75101d3af60b1809b015e07aa75dcc5b063d3ae669388629d6f035c18f4eb380c2057a750cea11d66024c4454eb39d6634147554eb58c5a17d2759c0931d4138f62ae8e3c9d63075c1e08eaf814e1632756c9bd13621f44691842e9d5720c4754c9bd13621cf43df4c2781c6309a753c46508c61b3a750c0311d422162752c0611b3209442078d7a9d47049c5aa4ea180623a844078d05105a24ac115842f180136e61628db89d4300c4426884f0f62341441681cf0a5a395c218884b0d1a1b34429885f07de1b2c1df8a310b1a0af45ca4e5785f226f418c8d9901f2205a6e0c2271b8127be4f7831f1306395a74fc72d023d2cc607d8b3098d331a43664e9d916e1a045dd4e8b86b63a2c1b04e9b85f60f7a239c6350e9a1e74239891a981b11046064e97890e122c08f4e8b835e05da744c12b09b139d630d88a49ce70a5c14d8c4b065527ce11489f2881316ec2aa89a307de0fd420486cb1cea18b473981d71cf70afc1e044098d121b042044e73946e268c1fa8c0d981a18626bdc6691af538262a08e089c0b070c7024e63808e01241984e538d3239026cdc039080533c611887d099bf0fd457984490ba532b610885d092df0be44b74c8d8c3e005c007878897b7028c5ed4b03972a1062552c82507de206251ac6610d861772218c37306da212a060cd59007e12f2018c431112e0304018890912261d3c42481cf119e369468e8901080e0ef41b28a3501ae03ec080830f0f26197c49c89c6946b1d3c42481cf077a101c6808a8311761f9c51a810d09a2121432f865b09760c3c18685df0a3603c40f78707154d26be67686ad19be1c82018c431006223da438cd9d121d00c62188897121203044d7884905ee))))) (q (q (q (ReplayFast.packedGroup 6 0x28cc569844909ea306a306c6150c1a2ae2784c4810b5d3c1e38f877508f13c1608280fd00353c0e2f385c10bb5336608b8cd89e032f6c4974d59892e356277fcb0f0d9131a63468c6914413bf64c181051069336666c8a989a7f00f469f4daf841e098c6d74efb89ea12342664ef99b36100c229828a9def00fc1ef4ef5842624fa2f1c365080e2b5c589810d0d8e178c19f4ef3880e2c4c397c6c70bb51b0620386c10e5d3bc618087a29ddf18845b94eed80c23562775c10501fa1fda774cce30fa53b9e01283b512d23b9c35f868119c623fc46684070d813b9e3818b97136239761178e5c9dcb012c02485de9d2f3a5c3304ee38d9618d42f88a269dc30bb46ee8a270d960a842f88e9b0c6a1d1c3ce4edf8c1e173276ec8ff025a20220ccc199017e22224f7c65917791cd61bb8ecd01d2071c4f78735174a019c0c1818d1db714940b64bdd90d21a345ee4ed9943219ec18b8319137a346c097803b17a13b5e301820d0b913b5634c82f906b6272476a8317063226f468d803b019610d276ac121055a0cfa625cc4b15311276069849c9da7003c00c8bd0934b181c10889a49d8f064c5df865906593a6e176868d1d36377272bce571059053610c814c975f0af45d7402d81ca00b21aac68706a9385633c8e149c4319ec71046b38d261aca036c29900d93ac61eb8ec6805b0fcc016447388ca11ca752c22f1d4936be1808dae9a3f355c68f4ea38de63ac2750c6f31d4530363798ea088bf117c606470587ba1c12707c0091c1d34ce33c8d329c87004c7214b5b8dde2d6a5c9c04b1725382e3498e0a9b0719e46c14b1583be2c5226fc4e709bd38262a28e089c5719dc71546b38d6627ea703c6791c0d280633c8a009b5b188c6d64d9b88aa366a600c2f718013b460318250830b06145074ecf82421fb2766c0e31d970bac1874ec9809e04c404b4ec788da3a041874e478cae391a762cafb0659391e5e38c9498b3071c074813e96cb31641de89431c8e2a7a498c6810d9600942c0893107760a6c5b2493195a6148c29a8681140e1b2c1dd83bd0ac60a6c5d789309d8706145cb4a5b8cf6296a75fc623099536fe1728b3a991b005c0078dbe811720640458c8c9d7b151c31386bc9d730d94218869905f227241ad86b90d6e377c28685fd173d3ac635b86b91bbe186c29f8e169d471a6435b86b91bbe186c29f8e1c9d43188c50f86bd0a8e2dca74fc231156d2fd60e08bf49d370d3c0fb823a9d1b0f5c1ee85cc9d0300ac5a84e478326049a016c069043a015c0164d4d8a8e1ad24f4c4871a9a3a023a1c06302c51cbe2dd8407090e0c843308e471722352c174872f0e8608e2360c6550d8227a2723c487064227a43308ad70ac6391a740c4871366129406b80f301c214dc292831b0e0a32b273dc607146d399e4d889bd0f113976113883499c70bdc273867b025a39e467189d51d01390644c87c51192231440c84870d96352c366862d1c7a2c3c29b83f5094938f60e58e7a9bf3029c6f9c09f0839338e17b84e70cf604b473c8a771d1a275407f80f907c5047617b83211c92338c7428407023a1954360c6c10bb504762b1855f080e121c2688ea70d96352c31684071b3204746fc831a823b08441138d9d115e1e6405a8df3023937e606b80f914d626f43cc4df38e561cbc3be872507d228b26d9c4e7163d32ce1ec83dd0bb52c4e24388568bc33a1420386c70bc1102621b86a116250fb6281848b02d906164d880dd8456089c117878c804b009435f83b50062200c4b080250d7e0ed424f83ed10820db443b8b47120e10241088a0e804b1afc1da849f07da00c406e87ed12ca037435f83b5093e0fb401887ed168e211c1b2836d06e620bc416869905fe0d740b281d501d214b40c289a7004a36ca06ec955196603726d9c1d50e3532ce1088a0f172e10c2593ceb70959037635f83b5093e0372444c0471b6503760188409111225a429680dc911325a40ea888892d32d1c40440dd83aa2f6406e444f8c121aa2158cb2708b2113c1588968991f2eb443b4409991e102465981c7175a21dc17c83bd06ca27246ed8317019632726c0c6570951347e6b38e669a0719ec5f2813e99bf0bf43c64c718d721a64638412185ee24aa06ec37706e6075406e8bcf0b1216342ac80e9027e051409080a11cb922265ec852d03aa22247538bff1c7a163475880e9134e2f4c0a2841708ee1ddc3ba877d0e3e1a243184cb387da2104647c40903aa03a4644c52d134e0514011871a9813188435e440980620fb43f68803181210241b2837306da1fbc3f882f713920c5c0658a6488131e943fa87fb1912146c4028409100d32264028b0d0ff1302601887ed18120db46ed87f0981300c44aa880294cb089c11787f688131a9c51b84090c0e360436643ed87da223c445803114ca1fcc296888f01de3022643c29f0bb929961f6888b00621fcc07783110cbe299444883ef11093026256802b03921c6e256858d028a02845e9841708ee017438d877897871a6435c4baf99da347a5cdccf3028522c635c8ddf11612d0e033818293df2cec6e98a50928b187c132828891632bfc2a5483b87ea12b23c0c6270d750fb601883ed1006236445587d711de03bc18783150cbe29940158b51038e0ef41e18145013e2e92233c145191e0f021f6c03107da119c7268d050ffe) (ReplayFast.packedGroup 6 0xf0c0a28bb1013e1c9438f898d125e1e1c3ba860b0ad2162c60984769c830d9445f8677093e390448686e70dbe382c723c5770a95390648686e71bbd374e33b89071b771b9c36f86dd1bbe15dc31c8df69b03350c3768a0911fe377c35b8e0b0c3614fc6fd4d438d261a7c43e4d4189863922671c1a319c52f860ca8be099c7067c2674a5191aa2942603cced175e301c4c64bc7825e28625dec8d903aa2f3a4cac51313292cee115831c83f71c9438687210f0e1c1c57d856703f61a143304a51914e1f4c4c649ef8a6a25a24f4cacb0db926ce30082ac92d3185435841fb83f60cba4afc8ab1176178445348bf8e06195c4af47378c1e1ac239ac3c3013e0512396c8bf028917863768a08833306644b0427f925e0b043de8d42833306644b4896106ee0dd413f8b47033217843f18847116e03bc5288b3b14520ba4015872d197a2fd41e1809f15591cb67408a5084ff0d2c17c827e8bc32ef434088e487db1c142e8427f8332071c0748b4718b20ef41e18bd9028a2394086836506e60ddc1ba809f10c62e9439287610e6e09fc4978a19067e244447f82331366178401189ef07f909fe29b8bc707da061a0ccc27f03322eb43968735105d09661798259144d09fe0cc81c701d22eb462c83bd07862f640a28bcd10de04341b2837706ea10c404f8e4705ee2864497887910f621d44f785bb13d10666671834b038e03a462c872d077a0f0c5ec814506e60ddc1ba809f04fe02fc39a88390e4206643998edb14fd27be04f8db11a811cd60748bcd038e2f641de8b3b13de1cd213fc0e9030609fc13d8a51108628dc422472d838e03a41de83c317b205141bb8375013e0b0449787510e5a20e2671c025038e31641de810d06ca0dcc76a86f31d7108f611e820e981b084451b4bd3844e0c72493c6a11e2522fe04f892e8f3708444d1472d81ea3ac451446c18e0e2d44109830c89bf04743ff84df0d8223443e783bb077a072c0de892f052e0a6c36586cf1ce223ca360c8f111461f3c4688ead107a086c1dd83bd08da0af472745d784e239ba0c0c9e311e104760c086c1023a20945a3890d0de62e3450f8ebd0a7e1a5470b411d83021b0426f811d10be2d1c48688dd0fb61e6c43c8bd305da1a341dd83bd057a06f4727872d1442377436585d71d2d1e6e34c8ea283031e6c26f8c0d0f36137c08e89270d8216040c088bf17a62edc57a883697a71a347704bb79cce21b407f8dda917f22fc1dd83bd1c7a0aec15e81bd1d4e398c137883711322edc3668e410aa2139c7528e6683030eec7318ea7077a06045e94c0d9d4e398c1dd83bd039606f4739892e976f195464a83f50c2617323cdc4df023a249c3608ef31cae212c34686cb168e218c7798e5710961a34606884f0f62215471e83bb077a0a6c0de80830e421e6c67186351dc628c417a82f3176d338e6d88852981b203c3798ebd171a14fc6dd8a1e9817148c6054927924e1fba498c6b91dde1af2493c6c1124e3a8460687f10fd61a341768ee1144e16ec1dd82711cd9249e40487a50fea1fec498411d9b02137c46e88af0fb6047442180f51bf20c3c1dd83bd0cb2072c0de86cb0536393c6e9892e823b0ed435f86c1124e360426f8ce3121604744644d81924e137c3608d81117f03d46fc830f07760ef47668d0b043e19640e581bd0d960a6c45f4df981ea0c526c0cdf9106e0eec1de83ef0f5a3a9c2c081b9039606f40c0883f17a6139c096892f02ba0a6c06b8d810d9537e61dd83bd1bf20bdc6cc8e669bf33a9c2c086bf076a06047748ec317a706f40e583ef1b620af4727840d0e2e10647188f0701e62f4a0c0c3ef14d606045794927924e137c3608805181a1fac1dd88070ff236c653c827d1b39249e678892701ea342c5a388cc924f249c5a38846924f3b9c5a389108bc7004400487f689bf178c1b284df06e621643ff836d10e63c8c41e88f106ea0ddc45187cf11a21ffc46188d30e3a23b40e588f30786101c6fc45e389be0dcc36086bf0bc636c43798927105a3bce07a8d0b10a5249e1b98eb88bc7137c1b683651e3e249c2f18879195b01f441745e386ca0db426f8f1f124e32b442188c906ca03d4187865d11a623ec2f1890a995b0d941b684df1e3e249c34c86c1195a03d468583150436287c40c4cad906e0d94469883f108a16ec77949279e463c8443c87b510de0bdc436892707de29ac29b852501ae03840798705195a0c6a791cd1b1bb627244d889bd01fe22a476a812902ed3c7e26f836d0d823a843f84cf1968e24324b4c36d168e21f226fc4df0d831afc1da8031004a1ffa26fc4df121a2d1c47844df86e63c7c1b6836509be1ffc43988c311a623b447985bb0e5d137e678837506ee0db41b289690d8221bc43487b510da21f441783ef0d022b4c6138c2f0d5614d4304898d1e4602645168875080a04b426f8c028d830d945a388cd108e234c47f86c112213c8e24383ef14d603dc382866106161742678c37319e23c7e42c8b4710c533c678f8f230ffe207c4d88b97045233c2791cec312d13c7e1b98f1f1e46278c4314f239dce278c4884f218fe23c7443a4f1f93c623d278ec2f701291cbe203872f1d093c6e195832d046e08d454e4f198ab2321278bc05908393c5625a86b89e2717f41b04f118d2a3822787c2ed15313c3610883149e1713844a985189837)) (q (ReplayFast.packedGroup 6 0x2f12468c6bf00be23443e788a3103e23d45048d4d10b21bb44778c3d18b220f261ec1d507860afc15e896519da30f43868a4517ca03ac4b54c3d83aa068c5f0843f0b1230f407580db0a3e3bd262cc1d500be23d46c082f70cf20e8c5008341021a23cc11988c311e231640a185bb1722104c2e64d4d80be207c45187cf11a2351c4f4c6ed11dd26be5e589ae93cb19e434f89e913c9282602f88f5103e282441e8cf711e12826504805f11ea207c6a68d8190e61a1c62c86aa9a9b0bdc33c869f07461b741a089b393660d6a504c05f11ea207c45187cf11a221646a3805f10b2282454888729413017c477885911ea207c5048ced038e017c47681170f9e234435f83c3077a04fc0a182bf057a0dc400f891b12ce1e7431b88f3080e322a6a3c1d507860afc675896494131a7c5048d4186ca2582698c98301b934b633786e4966b0c0c59a4d0381ce250a67ec10d0aa2134a671c24514f9316647a861111e131163b6868519992f965a88be4987b0c3465f86590eda147c3564be5861e036c3604bcd8c2237c2294ca9f042614a25e2c4e3187914a654f82191979147610f8cfc89470bfc1ae8ed91a623b521f6c5290a3a128c1f64b898c362e225dec6e713712ce6074896281172064313808a9417190c36d417597ae05d24a0ca0b0ae219dc70682b7182a2e744a083ad036636942708673093220ea4a0cb9d0cee15c460a8a0b09860e9c4a08b38973b18846a6405f838e017a5c6c94310b92ab624c85771e152a6e30d8df693d7186c5c348e983520eb246ac3ef182627ac25648bf8f0e159a02fc05f077922c602c80571e351de66cf88fa83830e8c1a04199849e02ca02fc1c100be0664074890f0bc329ac46741c180be06643bc88490382066402f88bf122a36fc2f08bd48ef307040cc88bf00be24544808a6306ca1de407481c700be066445f891506ca21941b3887f139205945e68bd48bc3066402f88e90fce07545ce41c180be06640e0884901de17840cc805f0382212407788bf122a298c54d86b48383017c0cc88bf122a0d9453181c10ef224022f0c19900be181c4878c13119d07060cc805f10ca127c1b288bf122a298c1b3887f0382178417c88b08383017c0cc886506ce21fc45f891506ca298c0e085e19b7e21220e0c2f90d72377c35b853f0ed6362a02fc1c70382017c6df8d41173a11842318c9a838306642f08a6300be03bc1b2813903821ba45058dbf061e216c17182e70cf221d469686dd06b60d743008d311bf60d2475e82ac8383066446a81d503a2070402f80ef0fae2364187865d05ca0b9c52282a3053e177448248d5955a23543e9805f1b7e2e72556cb8d155a017c5ec8bcf17392e365c6832106ca06642f08a63141623643eb805f173b03bc0cc8b9c971b0d940cc85e114c6282c42e8aad9b7e017a2f0c05f117e17845e28d428bc3017c5c683210bc203bc2438ce3038e22fc47287e303320c3c6f082e705322ab22f0c321117e23943f1805f01de06642f0890703aa2e7618783c305ce0a645f08aad988a2ab22f0c8bf11fe0d942f04b8d80be03bc45f894310c52c8e43b836710b901c637380709073172433a477985ee3b6223fc36710c5017e0cc805f10722c8c23f877910820754373882d0cf2298c1b280708ef3017c41c8b2308fe20b433c819914c60d943748d2d0dba1ba431c8779170111fe23f805e92cf027c4b34b23964619e40cc8a6306ca1b9c36f85511c720bdc1a145f79bbe1adc2fb883a96471b9c1b28b23171a19a45de83670332298c243849f11622e7443b4bbd890e2e7442e4b8d8332298c1b286df0aa22d144c0885c96472c8c0cc8a6306ca11fc0748b8d177a14fc2b686b50c861b825decb9f0c36279c28d8a7e971b151c4944b238332298c1b286df0dba34b42a88b450c721de45cf483b8872340a41cc05f117e211c41c867918b20bdc1b28be4907322fc431847f822e316202fc83b06ce0d9402f847f10b6066433c8a630dce1b7c36e85510c7220e44c088f890731b9c6968dfb0ef318842a389e688ff017c41d847f06ca06645318a0b108207541b3882d0f5a20e43d7867706d60da43738d330dbe1b7442280990aa215dc31c891b17021de421d83c30b16162423b851b171a20346d8884288ff0d940cc8a6308fe07545de447f86ca0d9c591847e9a07005c7694bbd941619dc6dd4b2385ee06645918a630cee28643b7810d025e2f441178cc9063511fe0cc8a63141619dc42e86e703aa01c636f8d4716d9017e41d88bf108e23fc5de88bf06ce218c34e869b17da0dac1b4836505ee19dc3f28a190ede35546818131025e20d476481b9059a01c402f847f01652ef645f884710760da41b58367177a075445f886311fe0d94681c2f711ca1f8c50c8d551d92244404c83c3119a24bc6d8890c977b22fc47f83650bc2241a41dc365117e36045de883a979b14b40c34bbd8cf222fc1b28bcd177a350c43e86e70dbe1b742bb86391bbe2dba5dec0e9117e350c1b28dd303aa0d9417f8d0290770d9445f8bcd1b0239045de80e91075391e11a89109c831f5c0ea8bd8979b350c47f883f10ea1b9c17c8e0b1bbe1adc57f861b1bf520ee1b288bf1b02350c45f8365093e39045e6883a9c8319dc43186e70dbe382c6ef8e4690770dc41b788bf06ca374c7208e670a5220ea733c1d50332) (ReplayFast.packedGroup 6 0x19fc356851b12161aac304843b0cda238445987df097e035c187831505d20bac10f8527127d3ac624f8ea780be137a752c6a30d4237ba751c91300621a042a289108f93071c0738961061e0f0c1bb837505d20c543e481449d430dd41bb88e111661f7c7504cbf8a3a32fa750c0e7038e1cd438e4b6586e62d92709c4071c25036e06d8eca9d2f329c2e74e9389ee198268ac6b10c221ab43418ccf1a293a0667689ef185e1db2738c2e70d1a198212ac3d30796077c4e641678d1a0d44513816702d20952737c6611b1a2dee247848d188e35ac76f411f865e0cac0cf811e83e30a740138a2706a21b2c2f881f101721d2a05bc29d004e0df45108ddd144e1b2c05b81ef16f539b617e80fd1c6d399e4ca83589cc335fc408499b93361ae2729c4390032003c00b83df07c612e241dc6671075391e0138cbc9c8719cc2428939068936be1808dae98d30df46344c118d1a3042720c6870cc138f602c81d302851d9e0738d9081db03b43b34e13822e33646458e1309a5113e341844e98371a0450386cb18360eea71cc55909a538be6e986b884e3073c6808d2712aa39341e188bd101201b428d8e530fd609c415f846d1749070633c81c09c331aac35684491e06303a1c0c38106a20674366427184e21fb410d880484e308443fd87f50f4a201410e8215039e283c3f8836d0d1a2ee471e83bf057a09c4386835302d21c1a706c95506e61fba6e9c5411c5d370e67686b10a5e1db26ddc2e712e9367e4e6876a9b2f03a46c8437f84d22b2a14ec37f069e0a743654d439a8620c406b8f0c9b2b138c64b4d47885610dc3144d4381fa2bf2659c4cf099a046c5c94c6399da33325aec0fd156d109e11f8e42869319e436e866f084e0d22220c1d50a662b4c5a0829917b22afc66786b10d5a32bc2c68bcf0882195c34181a3014e26343928a4507b21e1c5ae4beb89022fac2da4bc785ee2f1a62ccd31172d2dae3088a5496cf12ec3398a3a94a336540af4a09809e3a4a4d7c04d00c222822cfc6e50b3e1b724b6cd1719da2092491c2f71b2d2396356868710222b6c43c486f834e04d242ac611126d20e64d1887890371a7428c45118af6144421b883884eb1a1c1a7819107761aac14a8275125d180e08184e902c508061008205068117fe0f08e25006116e617b83408a53043466441fb83f6083440786ed10a908360fd820d0d7e1bb4491420d91a2124c33b81fb041a1ea440a881b0dda208c0ea83c312ca2944675810d17b615446d284e0880b11142e6420d91a207ec376820d0f6a32cc1b783710a522dac5ec8bcf1a8e20cc5b888ae841b25840e3836706ca33b45f98c3d0f6a1bb424986770d7e04e45ec886f0d3e0be433a8323080a36942dc895309aa0d8c372820d0c0618f413545b9987a124c33b84e10aa232bc33b836717b221bc34f849305f219d42dc8a0905f217741948235028604fc00f80d716ce02d470c44058cee1a7c24982f90cea04e4202810d12a604fc1b180d7041a180c25d867115961144715883a880b1afc3da8c3d17e633b45ec83230cee1a7c24982f90cea16e44c284050bb62822191c4651b8618da0fdc8d103f60c8c4148863120e07544b685ff11fe045c3f188b711ca1ed41e182bd1242050c09f8721003e2bec06c832f1c8e1c024b6c1d50fc622dc472884705ca0f0c18782bd01b62fcc0a68a9e8bff0ef4249867706ca0d9c43e8d4305f21b7436f867512ce19dc24986750bfe1722191c1fb0646203c42ac85d12ca2d0415e82bf03aa21543d8884f12da212c63189ae92db21543d886bf069629140d18978864707ec35f83231247248c3d4881b1042208c08b81d514a1248e5f98c3d0f6a248c4b64bf386e22fca491c1d5179e2f646a383d907b6248c453496d91561f5c47c811708c51ed60e88e60864707ec191867712da32cc1b38c590d3e1ed44374cb3987a259473183bd108222ac46c8be517e9316661e836506e21b743158c5903a214a60ea8841115623643eb852898b32f641e18a09057e2dac5e78cb319d52dae5ec8841115623646cf432383f6234433b832312db208c40d88150f5225945a0836506ce33ac4088bdb0d3e2daa191c1c7187a124c33b83c317b20ef415f836506ce0dc4437869f05f21b7436f86750c5618e42bb85b9107610ec5048c59028604fc00f896d1966176c191823508c21c845d787010d0a02f43304c598cee1a7c24982f90cea16e41b286dd0c560ca42ee4a09920a22cc4708d4692cf0054106899506c521be43b886910de351a0fdc1fb10c620a44688a09038e23fc08b87e3116e23941e18143027e0ef415f82bd003e0dc4386872112ce2bec1978911080e08d4268848f0e0d2f965f28219197d118e62c846108c6134a6cfc3c3057e0af41de83710a5107ee4688a0903f61ea440d880f1042045c0e38a509b030bb46a6c367153129460a183c3077a027c1b78371125d07ee0fd81c70d0e2b1c52841fb838e07ea62cc72512361e1c62c86ad0d56183424684f5099d316632b86850ace133a61ec36f17f70af41dd41fb8d7e07ec3d8885510b60f0c15f82bd077a29140cf81a3099e195c528c6ab0c22217a0fdce61077a0dbc1b88ced0b021afc0fd86110c2a333c5fd41fb8d561ac432c86570d0a2ff429d8a51022e134409f8143099e0f64230801f01b207ea504c6771b4a))) (q (q (ReplayFast.packedGroup 6 0x1d4e0658c4d10890b0e1be8ee0837f01c444980cb108a06fc40382c30dea32dc488443f81b632fc6b642c3837e201c038889305ba032c4228d7f1a7a21ea0dfc071112606fc1cc8913071a21ec34680cb108a0b9c3f08ae101320d9447087df069e0a741c08b790d9506fe03888930fc20a0c0df891285070b743778b4d0cf229247128dd51c2906fe48588cb00e2224c19082dd0196211447088b30fbe29cc4798e3311fa15640e6828310f606fc34089110dea34f20dfc559039a280c61b8dc5070e06fc0cf858b123a10fc71c8e3b082228c2141c0cb108a242c038889311c21f7c1738abf0d1a2ee414e8911186e246c04186f50e521e743a988270c6a0b0c10d85e704b60a0a381c49309ca12ea288cbe518c508a603888930dea1bbc4888d27122501c603880cb108a16041da86bf0062201c4b28ea1121501c6065884511c222cc3ef891300e2201c08ec0e702a501c608e88610cf2073c4aa8365045221ec55f89110d2601c2114c0cb108a2a0c4aa82991a0a23cc0e7811d0d3e218417f834b06ca19e42c087df1c2a38cc04c808711fa28043b78ca5021a25e42678911090a1b9c28886de841b0e8c4694153861e0ba418a81d5027e05141de83c3033e027c0108c9e823b0474065884511c222cc3ef8b64823b0474489414d9b76242a08ec11d0dce032c4228c6105ca238445987df12aa0dbc1b3887b1d7e209c680814d061904766308a8312aa1f7c45988e101962114488817d039e14cc6808ccf00d9032e0a98893023a0be406589110d321c0c479805f09be244c10689050dce382c6ef86b70c3637bc7478afe841b054c449870311e6017c26f8913100e047406589110d320be43748bc31bbe1adc29f8def0bfa26c474540cb819623cc29c8b490d62035c671831e8197054c4498229120a1a9c065811d05f221844a08807038e0ef41b2837312261a7c106822b16762d745978ec8928313a451d42298452209c2998adb121508a6114890b11e6380c46547718a561ac208ec87b023a1dc2493c4490b19235637389e68ee3054c449890501961174430411d90f628540a988930196218443d817d12222354303890b0de6201c3b8811d11e51dc649e84e9020622e4493411d8de6032c0a98893093e04744898a6313ce25043b8848711f923560a988930196218443d817d12220d9c17688e111661f7c4c78905130e23cc02f890b023a244c53186e912822e7447e84870ee2279c30d8def09e60cb41958119119623544bd83ef01e607bc2528c190a6e24fa3b8c51b0ee2129250ac1531126032c5488860930f054c44980cb10c205f4488854506ce0bb44c38103100e2a6447e84e3150d261e0a98893019621840be891106ce0bb44c388fd142a2a644034a158a8a13a45b3498f82a6224c065886108ba21ea4b8c6850a3e1aa2335c68d131d105e044809103d106ee17c8a14818f05a40634113822606ec09f43fd8cca19aa0a9c15312150e464b88b5a82a7105c0a9836518a624441c88827045223cc1fe89050dee3af449386b90d6e14fc30f8dee924f1a5c34a8dee87fb03a40e4852d019621840a284a700aa197c195823313590e4662989110dea0e446298ed112210e4662989110dea146c20b8ed918a62444065886102a60d9445987df072219fc34c89fb10f60bb40e4829d07f90e4662989110d6e186c62989111bbe105c6f7854111e603a446a88ca871f0be46ed8a0f07222934493838e9db3314c48289111d871bdc7618ed18d721af434b86950c4237ba761c5470a7e37bc75cc6951b69314e629870311e508a64c1822913da3b2418f4c53882e03a429c84ad0ee30fbc46546318d0e1a0443d83931225105e40389b1137a1cf43cf43fd8d1a1b342ae8555144e1b2c2c6825b08e5054e0a9890a850b14b40748145027e269c5d88aa10b120a1420b80a10226008c21e83fd0ebe1dc438f86ff0ad20e0c31849d385960f2a0a9c2dd02a6201c38188f31b9e06e43f089d312e22414074852d095a0fe438d49d38796054c6e7809101121be40f441539b9e1f8471282cb02a608bc11389b10f3d054e18f80ff01f2054c4e9879e975319dc36e4703930626f43cf822f08cf041418f42858a5a2a52100c285054a09aa065c2f708ce1c0c43d838d0196198c5078a130686080401d80c90f3d032e233870310f60e3417b87e1149e0d6c5d48241141e284c090822f019624925d4c4670e0621ec527838d05ee0cfc3e681251d722e5a381c2f7062e284c01d87031306314a58ec6f70a8a1ae2381cec3100e119c17b870312220c5c509803b0fc22c7447989bd0f3e03244e58ed117521bdc58b4ed18fc225c45d44ce38456242c3088826963b284c6718b968e071a1c58e870311e5338e4de803b19c61e7a764c1050f3d2c76509810501fa2c72660c6111981119e449846711e6017c761880688cf224c17b8ec90636035c082810301fa1e7c403823f038e201c09f810d067e0d942334ecb88822552764c227045e260c3cf4ec385ee0c5c4d88eb99b32314e113879e84630c0411f8ed11c2905f6343836705da0d441de817d0d5908a611882290f3d307e60f825c950f261c081880701ae124c37988e71b4a314c3318a8709ba06e455544558d322444449869f12263ac4479890b0cfe1aac3038611104e0b4c75c83e708aa33fc10882909d73) (ReplayFast.packedGroup 6 0x1340278161141206e406b852d00a6013c53f8b090b1106460b880710f5e0b9418780d7141105c60818a0880e31ecc0478171069601c433c808d03220ebc68d435f8c3610e20c8c7b300a201c433c87e9009a06443d789ad0f560d7c3f289e30fb90d7e0388669062e1f741088071007a198c37a8e7b0d6d07f633186f5137106460b887b3009e014419f836500e219e43f4868d05ce0d440b58169144e00f433d87d5009a1f043e5804305ba094410887dd0f8e0c4c4d18d6f146e03c41f581f70bd624fa038c7b300260024008819100e21e4c1cc8d1a80e305c4346819106be1ebc17380710f6607f437a804f00a20cfc1a2866f0f5e014c0268c4d0f4e34743ea843f02b23c540b0443f86ca004c004801103c6280c00d426d8dea1ae20fec35f0f5e05c41738013002200244ab87d08323004c008800903221efa038c1710fca06443dd835f0f5e01c43d98051009e0cfc1b283990fd21f54343804d00260024027801104da10fc0ac816101ae295c3ec84e90fa2121c61786ad0a6a0b9c34387c10f9639c41a7829d03fa17cc50286ab04f21c4221fc013001200440f1847c84db0b9c0098c4d0bc5064602887b3009e31243d78171009a252c10882511b420cfa038c1710fca1a1c3d980530026002400881910fa201c43df805f0f4e137c3c98c290fb215c46d940718f66014c028804f068a0cfc3398365073201c4270419182e20d7c3d782e70d0e0d2c3d9808f00a61f043e58043002600240278011130a347424984e30bc6138400d830d0aa2084428886ab0d5a10fc3c686070892147c0c887bb181e0b5c2f2826d0511064634387c10f96010c28882e7032225945a083691e010d7e3d980091802355a0b8c7b3011e02340428ad102e2013c02888da82e31ecc0278051011a02140478ad11c0e1fa40098009002219ec3ea817106ca0e343df84550fca0d7c23eca5700350d7e23e813906be137a23ec01312c2178a22ac6630fd2004c00880090f7e1154009801100121efc4aa801a88ab09942a286f30d710d7e026804f09d235a2132c01300120044114cea70fa105c668d87b2819732bc3f24071984a1fa201ec071120a00f44498ec3100e01c4482803d1126078c37c8229019628f424089110fc20b741e883650c622b844e689f910c205c443d422980e2241428d803d11261be4488880703c60b741e886310d5905c67708912829b091c19f40cb8196201c038890509d223cc01e889303c621143f0814d12221bdc0b8895910f505c612a8229079905360658845100e01c448284e9127900f648588cb131e0534488803d10f61a1c065884505ce201c47087df02fa21843558e330c1223f44a582170b9639ba071c30f01ee038c4a041239a2e333c4a18a9f01e2037c68a82170a7624fa068c69f0dba1b7c0688acb06b60d64183899481a30054182899506b900f601e8827029a2444065884519ee242a01ec14d1222201c038890511661f8401e80d106ca263c2748543143e28340f0847d16c103464c783b5100e01c448280cb108a1f84274854308aa2cbc068879f01f6048c183835b06ba098406784c5012e018c0ad40d18202253a01ec80700e224143f08ea501a200f41af856f09d21da4489826506e6218417f895d16320d742628def02e214f478480968ed301c437689048adf201c09c8071120a137c376891286bf0d9403889050dda09960a689111166287a01ec0d1029a2444459803d06ca1b4450f403d81a201c448285930b2e3a9440381390fc209942b685130a1e244c1ae84df007a2d4a068c80700e224144c784e901a215bc3b4826506be14f40f085b68ed3201c038890509d20ed43f08365036e0b2452481e10b6e14f46f78af712263a8c5f5456f81a2263c0388905029a244445987e1090228a41afc071120a1f84132856f0a260d7c04b42659bde2c441328e6681a33a944c7880700e22414274814d12220ed43f08769149a03442d8851b0a7a1ab46f78dc71d450346597880700e2241427487e1098a169c130835b06b219cc068803d0f3d293627485b50b5a13140ed853d04c22c4452583588ed301c4482880709d21da4524c14d122222cc3f08a2986ca283450fcc1b12251da60f08768931f053448880cb108a24f659288f2829b053449e88270d3201c450f8904927b01c448286f312791cc66808e4f0e6211b249ec98f029a01c44828699127a151440384e9173a186c6f78a15892a239a4c7c8f30196211407a890b1d2a232a0a6c0cb108a21ec0a6898f12261a4c03889050dd2209c06588450c4624f44ac88f2931f209c0658845100e04e4038890509be13a42a286f30c461ad45468b68900f242c0658845100e263c32c8c4c931f263c48880cb108a201c47088b30fbe285407386090c1e036c187831505d2087c49f8527159d28564c786ab1221263e4c78071120a1bcc03889050a8a28545e1887a942b032c4228d7f100d263e479890b100e032c4228a2b119512de33c869307321bac36f40b78d1a02da0f8c68d03e112ce25984b702c5027604e841c930f0e3417f835a829f38940a789ca92f703dc514802b062925063608e8091a714743b647538dd62742161c3cd07a608a617089cc837f15045c44071837e2184065884504520b94038889305ba1d4c40387e104aa0f2c1e9887b03be27e4489868d0585)) (q (ReplayFast.packedGroup 6 0x11545e180cb944221aa00fc0130022002400f87d100e2032c57a87ae819701c406580130022002400f87d1003606ec334866f0ce6336c55f87e508821f54615879308aa1bac50b84570a96141c50544418026004400487d100e2014c02784e10aa219ac3c98455142e15dc22b854a8377004c00480110036007c3e8831901ae1f1c53887dc8197004c0088009003e1f4400d852d01960234042804d009e1efc01881eb130215440dd84a701ae05620ddc053009e121424384c50fa906c60dd80e5935a1024135401f80e203943d782e5061a084400f8051009a144200fc0130012004400d807101ca1ebc00f80cb09ca1f543df892105ca1f1c3e087cb008606c43f2830f061a049c54180710f821f2c0218ceb08ea027c178c56f083906c606580310026004400487bf01ca1ebc00f84e50faa006c705807112421f043e580430a36073c4aa8a83123a0d9c680806c81cb032c0468085009a013c08180e503d60562072c0090022004c0658103003e13943ea801b00e2264c18c866f19b62afc3f28c2b0f2610fc2a0843f0dd6285c2a48cdd1abd032e00980090022032c3c984410faa19dc2f1801f0036014c02784f1092613842a881c912f216243f2851b1c15032e03880cb05e20bbc32c80130bc60024008801b0bd637143668385064a06c45b180e50282015c3e345eb8196004c2f180090022006c2ae87c7007a17ac0e4807105e20bbc32c80130012004409f8145064a015c02c86cb0c662d8a2f5c085011e02342f589a10f8e00f400980090022006c2ae855500e2032c17287af05c6178c06b80e50bee146c56183e70be60c722fbc07105e20bbc32c87c10f96010c009800900222bec0e4858d08ea11c45b18be3127e18bc36545eb803e127c278447d8faa014c0098009009e004423e40cb819613c400f447d8f26298c33b86eb1292138436d86730bed1156009800900221e4c531843e8197032c3d7845500e2002423e85eb0c46186c31087ab08721f74201821b167a28fa2f5c4410faa124c03880130bc60024008801b0642023c046808500a6013c2f5851b0a8215242c48177087215446bf869509c22b4435b867713b61bd41d845eb811a014c02788d50d76198c714447d819611f2262c67709c111f600480110026006c3d785e3196e1f92065c47d08821f5422a80130bc613142f580cb0cd20c5a065c49300260024008801b011a014c02780ca8bd7131400980090022006c2f184410faa124c0468053009e17ac065c4e10aa215f470580ca8be708444d187dc8bd708440088663007a03743ee8a370c0e184435d87e4898b004c0048011003611043ea801f0926014c027851b096a16242a8899109c111f622087d5003e124c00985e30012004400d808f011a0214029804f086e11f452584b50a82141c3f284e1157e3b2c3348ad10f762cec6c2447d885611043ea80130012004426287bf0bd6004c2f184550f8e11f403887c10f9622c43f0447d802600242f1814501ae11f22f5c42b00e20c840298013001200441b983670f2630d433b8aac898b023404281e9002601c42f1842b0f8e11543e087cb098a035c0a282dd07920d94458803c8a230b7412844c5801211f62018ac288ab00240088013003607242f14441803e130c27741d3935a1e320d8c1d31735064651b802b0b99007e00980090022006c0c885e30362110400f867f08aa1acc35687e488ab014c336804f0cc613743ea845500e2023c04680850ab230ac5a28ad113421a8c45c843888ab01c4009800900221a6c35087e9185621aa220c1b1002606442f180090022006c029804f0882035c23e401f8362004c0c885e30012004400d8053009e007c220c7d509b215440e48588803f06c403880130322178c00480110036023c04680850f821f2c021811708aa268426281d5124204fc0a1858d003e028422083311d8a0f0414b8720888301c4047808d010a0d941b38ad108821f943938510898b004c0c885e300e20024008801b0f7613143b387ae8b0703ac62e44c5802606442f181b10012004400d84c50fd2072449944c5810a023c0468455134206c400484c50fca0c644f08cda8adf101c01e451f82ee292c4db44c58e4e285c21f854906bd115600981910ade178a0d8c071002606442f180090022006c28d81b10faa11f406b851f0b06115433384bb0989160e00980090022006c3ea80d700e2146c047808d010a2a646428f191bca0bb42c187930f5e2b442f589a1136e14cc0bb87e5077a27241c987ba8bd71f54009856f8012004400d8d9700e1147e28d8071002600240088b690fa214ac5a287e50ab2298a22ac0130012004400d81910bc601c40d887d508fa035c28d8455136e13163e8805f0a562d143dd87e50ab21ae4375879288ab0d9400980090022006c0c885e300e206c43ea847d022e02342bd8455098a1446046801102ee039c4e487ae898b004c0048011003614cc3f2445586ca01c40098009002221ac1b38a210f761e4c37786de8363146c00980090022006c0d887d100be14ac3dd87e508aa34d4331826c8363014c02784d90aa201c4047808d010a261464b867707ce1fa40d8866b15a2131450386cd0fca195423486070b9a1f72262c36513b511f66c8807088ab0234029804f0cce19b43b9843f8dd61ae20c8c013002200240c887d10036) (q (ReplayFast.packedGroup 6 0x10cc21a86bf006201c4114401380a220d4009804e80a3004c3c9813900a2035c0e38ecb077a04fc00d8365021a0214046808f06ce0d0c40b40518012004c02f87d111422c6c0048435085210cc5b7804f106a1e4c02f87d107c60f943bf875d07aa22846c1851b102e01443d18acf153e036c35686b101d61a0c34287990c2223aa028c00907ca10d4214843316de0f8c6c1883508d607ea027c793009e035c028404f80120ed402f87d1009e1a4c2148433086a22840298b6f19b63a2c18e8b3b124a02441d281771391014e004843500be1f4470483b5009e1a4c02987a10cee2f4422e8c0080a7002421a805f0fa23824065867908ba205a028c0090efe10d402f87d100260ed402780511c12075428d85890f260ef40d1875d07860a642c680a70e4a1e1c3908733030e04fc05f85010ad205b402980ca80a3002402f87d10f2604e41f183e500a222841a5896f1b06035c0468677102e006c6c887a0802700241da801300be1f4402783e307ca10a4219843501da041c4508e0903aa25944998bad06e61e845b788170cf625ba083c009085210cc21a80d7038e2eb40c383bd16de05941b289c881db00241da805f0fa2013c2148433086a146c45080d7038e2eb41de813f16de0d941b9810d1daa205a009c009106a017c3e8877f0eba0f541ef80ed0f42004c3d18ad30a363654450801b01ae054a009c83501da1e8402f87d100263b2c00d40ed8012017c3e8877f0eba0f545698a330a36112445080d7038e3784667813f028a0ef414c8115013e301c49740cb80120ed41f183e5009e25bc4358d8118022f443498bad0f25023e02987f6811b00243fb805f0fa2021406b879307c60f942148433086a2dbc61a8107038e38d46c18677102e2a4c3d040858f26023404287bf07c219a43fb805f0fa22f143d082e3020e3534600408d801219bc33487931a760e42042ccdb020d01c62c084e91c12394a028c00910d61a4c2148433086a014421f87bf00a63b4c5488c0080a719e433b88171b021e82028c693087e013e3d180e7009e25ac435404f80121e8c3df80e707c60f943bf875d07aa1f243c98d831286205a026c67b14ee04b42738e3e808738441a4401f970a1372009c00907c20f8c2718d090f26160421a8d3f0a3638245698834802318f41cd86e0801303b4065807100a21ebc172801f011e0234042804d0f821f2c02180130012013c008830f16ca2bd406b80e70f2626843d384e902b606e41de836500a62d7c34f89db06ba167c33984bb0a860d64300843882e30b3c1e740ed8f7601c402887af05ca007c18780d7011e0234042804d009e03d407389a10f4e13a44da40cb80e201443d78013001200440658af50fa103960c983bc8197004c004801110d601c402887af05ca007c02680130012013c0088d7f0f4e0c3c27480d702b606e40f18ac70f7d0146042808f011a03b44d0801f00a21e9c274817080a70234008851e80a3007c042808f011a03b44d0805100e2014c3ea81171b022b440048cdb01961f942c087c10086071c1e1813f02860ef45f9829901ae027c1b98b3b08c61eaa065c3b500e20c84047808d002600442a2869917861ba41d8840906b609ac0e38cc91675014602987d5010a023c04680ed1342007c038804d0026002400887bb04ca178c08b80510fca1bdc2a28b1d1786032c4fd40518f76039402987d500e2004c026801f010a023c04680ed134209942f181170b0206ec02886590d0213fc54c832f03460a7c2b383890eb61e2a028c013009a014400480110d5606c40e941bb80e2007c009804d010a023c04680ed134209942f180530faa045c004801105da28840dd8792836318443ee40e580e203940d882ed037706ec3f0426583c6180a0ddc01f0de2014c3ea8085011e023407689a100e2013400981bb0c060f342f18365153106ee00f86f100a61f54038801303c6178c70987c6836300240088013011e02340428051009a2b4466d839303610396042808f011a007c0388051009a004c00480110fd219ac3408ad119b6299c364862b03760994072835a84cb0234008851702ed06ee047801306b20d7430286a3087209ac37c847b0c4a0b5c3294053810a023c04680ed1342007c0388053009e004424984e31a6a136433186770aa226543f481bb0f762c743f2866b15a2299c4ed41bb803e0214047808d01da268427184931a6a19dc3f4801100a6013c26c89950aa201c419083b518760ec4340868d0fca272456840ed803e014c027849f03761f54076805f0f4e139c26c857104ca1fa2076c7bb003e06ec3ea835f01da002466d849f0022042418c435f809a013c273899681db06ec3ea801f00e2014c0278c1d0fca0d7c335855101da139c26c40ed803e06ec60e87e506be1604028804d0026002400885e30f8e03b40e9435f8faa004c00480110f2615c423e40ed81d214140388bef05da1f043e5804306fa2884608866b144e096408785650be21e143c187070efa14dc07641bb893e004c004801103761efc75384410fca004c0088009003e1e4c53186e90d6e1ae46ef853f06bd11063e3853915b20fbc3ee41bb83761e9c00f81e3009a013c0ac80d7090e01c4190808f011a129c4b1851b0fca115437b86bf17860ecc1e641bb890e007c03880130012004408b80e91672129c3f2851b0dee) (ReplayFast.packedGroup 6 0x9bc1e183bd0532067c39646a38d46242420b8c57191d1a8e20b822b00be23bc35986a305ee19e43ad8d410edd1ace02f88ef082e08ac0e38ab70d3e3c1470f8b2e8d472c8c4b044178efe105c42080250d4e1acc44786a31006208c481861113c61aac484868703f621dc17b81c08eff208c012877f1212278c481477f807a105c42086a310061acc44780250d4e208c3bf81fb12060bdc3088d53146d1dfe01286b3111e105c42086a31006017c47786a71e0a08fc0fd46eb86e6306a359c6b301ae1bac47780251046240c3088c13118d034637780d08dd71bac01288230c22240a375c6eb121228cc01246eb92061bac0f6800d1046009420b8841093e1a8c40188ab0fae089c3b98a0f10ee1a1c01e85bb0efe08cc11f885d05da19841978a370d5e043c08b821d0a4e0a3a3bfc2dd0dde1a8c401882311b222ac12888c700ca063c0168099169a0f4442e836505da3c6a3b9c2fb17a51da66d284d68dd7105c4208f050dd51d6e782831a8d47240c012841710821acc08188ef0a72035c35146b39046009448186110d651d0e1768e408e67077c3a146b3882e210418f82110d651c9e2dd803c886710cc1e581df03a51c4616e82548dd7009435586871bb621da2f9c53b12d1171617c8a3a882f24144118025179a240a1d6c2a30c6d05360ec80ea804b05340128841137a26c41d685c48663045c1b98cd918960cc42ec803c829b009442089bd029a223c401805f11de009400d8840829b241c0128841137a006c477814d075a1bd416e83d30796105c0d48097120617cc17e8317042200f46ce88c68be7009442089bd029a0eb400d8af1021232741218b3e875b00946ff8840829b00944208319063e0bf464e401b9306006c64e8466804b241c01283ad111e17cc0a689031046086c2a086970dea1ad430386b3946e00f20a6c3ad120e0534359842990ba340c40142cb8d3234f41c68a4f079a0b2c21446b39006223c37a82dd0d6505362f983ad120e0094411814d07ce240c2b2c21b134600f2258c6950d6d0536411888f0e221bac0a6872710b9053625884b5001215941e480eb025205340ac4565896a12bc70487d7115623641b28399071a0b24484887701322c54173833d024a0cd433a85c7003600740b3c25902cd12c62578e09097a03ec080801b0b8e0c0433a84b1072a0b2419e84631c4d12c64e38129028e1592257c6730cce12bc258873302c6018c16481ba8e67199c339846303be0e540dd4711911e1bac38886f515361ad2393c2e512ea240a388c88f0dd61bda382c46302c11bde37a89168dd719b433186951c1237dc25c84bf0296035c07d810106be27545c645f3804a241c1d685f28c0705140a081c5153917ce44786f50c46369c78886b6890719e46b143ad804a241c1d688770c06382c37386931b6a38221d6c3ad10460ed424180311206086c2f98e0911aa1ba63038cba8be70ed401886e70d3236d2241c3ad1046200c0738dd112050eb61da862305a60eb475f84690dce38242a4854100622514401822d044a258400d836516210eb61698623076a21dc30186bf0dce1a4c46a8da91c12152457b86391b4a120c0448087075a1ba42f943ad9abe15ec33c83ad0dc11ba65d48d1d128d1a962dd820d0e3a0da468383ba8c070ed401885f39afe200a106c36b037a0ef2012c9070be6180c35280250c0e188c4118c751205009647786bd0a3629fc47c88ef111e0094484805f10060c3c17282e710ba083443b46a581ea23ba301c60311de17cc48382dd0d4a2174359cd3d1afe21da352c0ef139e240c10d88231b4e146c351c4ad07de231a318c2a50851180e2f9880318a22174300c2dd07c60f2c1ca84628bff0b241e8428387320a0a2f9c9070be61bd444743c5878a03ac2fbc129067d17ce4778907004a2f52093c129012d039607281268bd7309c07b8704854f040c3814267879a0a9c0d380af012d08f618282670479178e16d86e28b3f0b3c5604015802a098c745456581d60f222aec60716ea28da0a7c51b166d0026004814e85870024161428380120a0a2a5c0090bfd147e0048d9e8a2f0024634451180123bda12ac00904a914060048d3e898b00246ae447d801233d2231c0091c4911560048e1a888300246994439801238d221ac0090d4910ce0048b5a88530024520434780120d1a204c0091ab50f960048b2a85ab002416a42cd80120b321f1c009162d0b1e00482c687bf002445443cf80120f7a1d8c00908650e460048434871300241f1435f801210a21a4c00916a90b260048ae0855700244e24265801229d2114c0091419074e00489f8837700244fa41b180120b220b6c0090555041e0048a4281db00244e640978012025a075c009137d032e0dc8978817f14e4358408f8a661ac2046c7b505ce0c34109830f1796391c1b48bfa810b011c5e040718aba2efc2c4406d81ce31b2028c009086610a421a80130fee01c400d804f0f261a4c02887a30206014c22e8ddb16dd014e0048817180219e45e84051801210cc214843500261fdc038801b009e1e4c3bf875d07aa2a0c4aa829900a221ac4b5836b01ae228428d87891ae61c743cc4051801225545418d01039e004c3fb83e307ca1dfc3ae83d507be0d2c6c1881705ca0c3c63080d7097a2284272851b0f422474036404f8012004c3fb83b50852)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x315c4398911126e23d2488c91112271adc35e86950d2e229462b82d305612446488862311e9244662b88ea921706c4329490981f237d2483c1dd03ca025a482c36f0fb1240e47a86b911ea1a5c35e88fd8c4239d246cca230d6e1ae46ef861b11b123e6240801a8bff12042d185fe91e7189430e88a4855f0abc04b48ef880e35bc1198c9304a123ae49b887291c719dc2b886de91c314742e582eb0cc202f418746358f2e18d246ec4490bce1f5a46dc53f0a8e1e9a46cc53f1149234e08180c102c6388c55848cb8a2615f228fc2f90a3d231e0b480d9030d23060f28a4691730fec459c7610ed910fe349843e885310a46224271885209c21f8c42907e1039621480e4824710a409140e38852038a0b3c42902cd180e21486028d4b10a435245eb885217aa3e4c4290f911cc62148730850b10a4142408d885202320a9c42902a522c62148b7a915710a46e148a9885239ba450c4291c31226e2148ba284eb10a413a43ed88520fb2306c4290c19223e214893e84ff10a413f488988523c1a443c4291e35220e2148cb490f710a45fa471d88521c7243bc429175d21ae214892e807310a401c48618852325242ec4291c092076214881c908b10a472748418852368a3dbc4290f6d208e2148d6a900f10a46894803885234e23fdc42919991fa62148cbc8fcb10a466547e18852311a3efc42918810dee214837a8fbb10a45d247d9885226323ebc429181d109621484248dff10a437f470b88521c2a3bec4290ef91f562148ab88f9710a448d472588521c92390c4290e41020e21480828e3f10a438f476d88521db2386c4290e191f1e21488828f8310a454e47bb885229123dac42912a11ece23d85aa8d671bd435947af83ca0b223d5c6970d2a19b401d800f0a9212fa3d3cb7f002e0064007804e8f3f19741938a968a1f143c47147878fd6017c409472d85ba0f2a37cc1e302b91bce2498a1c8de311ec2a185ac816316c405885ac8ddb19dc2b88c148d67151c35e46a38ae22c7a30fc5710db5178e23286b8850b072414245b786fa3a6a14ec68d05390e063468380832b065476344ab809212aa251cf23094503461c980d08b6b0e8c4f241a78352069a2c0c1df0bc5004637780108a9702242a540318dea00c2275c58109d513c62c084f083d316040f441eb8b0207aa2a6c5810a9913be2c084ee8afb16042be457b8b0215ea00dc5b5003516be2d7801a8b6716cc00d45b18b62006a2d6c5ad003516ae2db801a83c3078400d41e583ca006a0edc1db003507760ee801a8ad715ac00d453f8a7e006a2d4c5a9003514f629e801a8b4b169400d41e383c6006a2ccc5990035138e271801a89cf139c00d45a78b4e006a2d0c5a10035168e2d5801a8903120400d459d8b3a006a2cac595003516462c8801a8ae715cc00d459b8b36006a2bac575003515b62b6801a8ae315c400d45938b26006a23dc47b0035150e2a1801a8a8f151c00d459f8dda006a2c7c58f0035165e2cb801a8a8b1be400d45158b46006a274c4e9003511962a2801a88c31bcc00d445b8de2006a018c6e70de600c2219c6f50e2110a601e84290b762372214c46108ca176a20bc58d0b12029c661438788e214bc2c6411d9bbe1ae430f8dfc8063047400d8031110e1fcc44b87b9110209c606d806d1afe039c0e4830f028a0c544a1865905d2008413880850ab2280c6798dc5070d09c65f08d36823b006c13881d517b22f3c20b88bb0239105e00d827103aa2f3c72689650786036c14c8373082e39a403680e70986051404f8888882f006c13881d517b22f3c3e442718062006c3fa87a50ff6202c40e82710fe10fc64698c0e840f081c5fc42d5820a3a7a167c6ef08650956231824114c2272a0bbc539004b3adc5a4401b82ee21dc20b86b3004a022400d83f1111e1bbc0bb8877082e0b3c12a88031afe210416a89bb015233e212ac6ef059e10ca012c01b082e0fc444786ef03a61ca200dc90300360954420401b804a23bc4de801a804b24245a3802484ab05dc43b802511b222ac3eb82e70d0e1aac187860f0c1203c406f894b199e23020bbc41707e2223c1678177001a167c11282630512116c054864b07a505de20b817718ae21020bbc3f1111e105c3518177071a0bfc12a81a703d2025c0dd866312b9069e0d381a513b909561f8888f082e0b3c1c683cb03be02a440180e704aa1bbc4844255804a105c1f8888f059e28cc3038f0d052105de42e86a307e2223c20b82cf085209540ec846303be0f1c1308359082e09841f8888f05ca0b3c57a8943061a23bc06b82111b72116c44d800b02ee292c28a84be8d4700941f8888f082e0b3c59288ef07920fc44478365071a03b442e842912fe0b941f8888f126a2c521f8c72d0d46200c20b80250f0e21041158c3f11de0fc446340e585ca2a7c18780e506591e1e48183b50d46200c018872d118e1e1c42e82ff0746070404a803d046635bc47c4787804a236445587d702451d6e0928a008e5b009443b86a310061cb460e88ef12061d6c17182e710821e16081831a8eff2974145475b90ee009460e88ef0d46200c66786870d5a1aac224872d11b222ac68b876d0eb62104081820b02fa21723adc8ab0fae0c3c18680df0a39082618182088e5b21dc20b86b3845608444a588408d47071c351884101ce1f5c46c813f082e) (ReplayFast.packedGroup 6 0x1d960f081db012d1d8e67b80bf817e201a3a6c49707111c4e29580e28cfb017c24f84df14c518d64a5891d04261c1c2648840899b19dc27388e30db602c426685b08bab078404b45858db61b7c266c26504520adc47444c9857e0af438640bf842e087c4d980be893b0a5c4354473814621aa210c7071089102e215847b0b6606dc2bf438585da0df454c43258a8a373211dc4e908ca1d8a000cd2701a6000401e84c9119a101c54b83291c71032e69380cb01a61d9c40440cb8c6a034c000837d0476032c299887d11ea0be418c80d70206364440440cb8c6a08ec069800106fa15642c481c90196359443e880911ea0be454540cb80020e142ac86351cca0e0c197871f0eea16142618e6901960c9471c84cd15760ca432d84770842177c23943258ab20c941c18385172613242ec849c8477156400083251cca130c7348383070a121c2968c9b0baa12941978585081610f4430866081971564065852d1cfd032e069800106e60d942ac823b111623d40658dce8477034c000837d1306349c11d463581a632a22eac32f090e12945858cb2865f18d42c440d3807a00042ac80d3022e0c9426784d3065e195c2ec8c36864b197c19284ce893b127419744c98ab2196c20584cc893b132451a40d381a6121c0008559145e392c1928329146a102e32a85d5186d034e000837d06e6034c1728d71081610cc3ff86f509962f0c30d8dd2881722440188ebf12ea204a069c00106e60df435f8321098619f41b2840b0d9e1a6417c89c906b63b5c33a80d3093a1114204831c881720bc43987f10206260c20546cf8fda10cc4184445820604144de87f68817376c635831e84773974507887c80033c642ac84c31cc639a448f8a030d9e289408d86570d161a2419584cd05421764239858508161c7c0418cb310c21c4c3a28445083e016c000823a88171564501868b1cc6130c73486cf0d12247c08d8a2506560a8432b84cd0bb211cc2c2840b19e6107c222874c8c6b02942c2440b8ab2280c36786570d12133420587650c6927362a281e307a127161b980e4937f03f4082835e9377146c6b98464937300c475f492f85ba24bc4dbc545079524be2a2892e885332c4304830d19fe3264214411d93f6047435b401f8ce60bf400f49b5885e21224d0c7e7134232c410b821f017f1aac32c86550d061a1418785cd0d6202fc06f84451046343a4d0ccf711761f9c304860f134222ec3f388069367183c30489a1999e34041f845e98bd2179c640499b8d5a1a0c20b43e58cf60b2457583e48bff15142ff442f885e23dc4c189bd1a92119c3c9442f921e297c217880b00be03a4256851b0a7214b448a8a631335265e2a28c329323101c2dd83ef16262b5c6b785db145a06841508a31064525a6309860b12d114de1f785cd1826174c60c865b0b7e009c07084a50e1e149429b87d4931f0a0410a892503112636150832292ff12942568489091603cc2508969842a223a4b1c77d12ed00ae01580290629257610c86c081c73b3461786ad15b21ac450d8683088e0c3407183f092b323dc4a8c4650d69244614a803c88830b34329436986ce039214ac87311d620f4106896b06d20eec1de80a302f623ac41e82e712220a541a6436991d620f44b58d2912960844106836d06ce0da447b8859122202640e583c30576029c70a866f1186110447888ef11d924463e788a30e3a23c20d3c3e31a7a069c075490381da0d6a475c19d0079236629f854711491a860d481e8833b230c756819d11161a8447588f511b21a5434b88fd0d662292475c8f1122223ac40f46a191e2244440f86a111d7184451b8211141e23aa350c20710b21ffc478819d11160b74488881f11460f4c1e583650d4206a4016887303d20bb43d7c099110d0676103819d11da369447885bb12223ab43ff87af11ea240c4a8851b12b2236435b81d50c0e339c2c649598ffe1adc46c88fd09e207542838c91028525461da869913f61a54218896511b51ebe40f86a713c607ec47b420785ee23c4488881f040e18444f186ab11ee19fc34388730746120c4d981c0840f067447682f711ea1ebc47b89fb062e1adc47e861b040d1ebe47a87af11160bdc0ce88ed1b4a23c426f890302720c5c1088a370c0e1adc34a895109e2236a4a8c67b15ce1afc336869509ba135c46d81310af91ebe0ce88ed0cf636945cb8a130c021ebc2788d230192033426e419d92a2256417b88f11222207c47b8679080e16ec3e78d6f046607041a2834110e604341b282650bb63a4426880990542197c32b8351069e067412d832292b3254420388f10b7625644ae888b0bb63a14363896092bb254474387af87c61ebc48d49598ffe137c300888a92a321644a888f7129e255e203811719b2322c3638e9092a32164709894f9d5a1ffa4a4c21d07e617424a2c4070b7618442e686ab1a2e195c3428823023304642684941981a094249fc5bb1162330c42b46a1922223d434c84cb071e1ae2100c2f907960f340758851034a1a841ac8a0f137a080249ec9fb0db924d61ce81d301d607941e9492f859207941f1492582d205ac447491b87960f340ee80ea92270e740754911923623d448886071225246e090891a923b0dac62f491b90b2315c439891b02fa222a48dc72905ae08ac48886071866245e148828901520abe0d482ae9223)) (q (ReplayFast.packedGroup 6 0x59446786791c2a0d0c031824d86ca33120b2c30301f604944cf81650012221435f824b10da2be42a5820284971a341b68bde840705bc4ff809682af002444281391186055c26f88ce82af1d6c4ad403b809a0c0c00488850272080c0318e15119e00ec41b84df1c661d3c462815709d22be4741403b80122214026812500762322101c04d0606002444281390406137c4678e15118623240928da5007620dc67480f902b206e40f084eb0a5a2db45eb4203809a23240928009110a00ec4c1883682ab0b140aa41cd86023852026c7c50012221409c88c9009a20dc0e682030f120a0c467824b04aa09344664283860208c416f8e1484ab086c26f8dd11346127c01482548497002444288990f8a33dc40c82d315ca08c4436824b119d080e0e68009110a013441b88c911321f1409c801d0406233c26f849f04aa093405f88cc84ab086c6e889750aca28dc05d8e6a849b22643e28819137221b4125c2e706da08164a581f112d5080e004888500c2080c40c82d304a2090412588c5046616ec2ee862b0cf21afc10288c302020934500815f02b221b427481b9157e0ef44668365006224f2126c101118a18ac40c8679003a16ec44c87c5021a04a419b8339012e01bc02083e707fe33fc2e68a31042e181c1458ed7049a1544267848f0a1e12343e3800f0af6233434d824f8b3e2542126c6790dca1d6434d8a5c840b19e435f8205021a0ce451785510dca1b8433f8a630b3e30a4466424b9c6604b446182059402256a101c679003a1f144ba82e305d20b9c175894d10da02541a1869f118a0434101821b1976184c68785648407086c65d8611119a00c4517855107ed073602688371192084412282030f12144410288cf039a0b8c1864205801222141168819042204e426f89e3007628dc71988cd021a181c46280310f56254418685591905080e1088009110a1f1409c81ed0602089440c81cd119e137c6e88a371346127c01484471a1e0bac18641cd8cf20d044a6830c809b267402682f70012221409c831f020603fc26f8789085e08fc33c8d1e809b0bdc00488850272018c1278e15119e1e1426f403b8f8a086c6e88dbb0aca0c3451b886d00560ba405d84471402343c75888ce8013092c026824d039a0024096867b14b629f46d28255059e0cfc4ea867309c200ec2738399076215f2004c3350406002419d82cf024a043401e804d04220a0c430822f079220fc48088fb118a03d410283ef08660332101c04d0406002419d8335059e043412681cd01d600f410882830c02191415c816301ae0f1c56b86fb1b1d0f1e47d8b8f11890ae623183c705710f261e48e8710e10f2637d88ce86770cd419d8009009a078c0b182cf024a127c1138ae88677013419a81e302c600ec1678125007a002410887991b3a1e2219ac009093e13ac497424d848a0132102c52d15a62b7447f41cd872e17da066c9a3107228144214009809a0914126803d066a00240e680cd007600dc12a8283025a23dc4768e8703c627340b182c90bfe1b8a066c04d048a093401e87d1040a089452d88ed050623dc74381e3139a15141648481019a16020e6c03d0606049453e8a1111da23dc743892e80130cec00481cd07920a0c3c943c9807a01341128227050620ac48783c910910736004833b007a369468e8335009a084422c87d3114e1e84672883f03da089441088fb13c616ec47f843310ea0b9c3468435053a2ee418989a3146e363406f83eb0c1625cc38381cd0e1910d6274843488b31afc19d8da51a3a0134126833d03c613a427d8435076215fc0f189cd0a8a23e4164443583c601341268225139a1514164848108172cb42d5433d9d0e00f2004c03d1b4a347419a804d045e00ec12a8283067a002441f8e871091002601e804d050608b4004890f10560f2630086f5179a245201fcc17131a322a004c03d009a08b401d803f003a369468e824d042204e474387d311f620842dd89e31dba268c51b84330dea1eac1f586070c1621d435a82e70d1a39c42578313017a03044b9800915121b3219ec1e309d2058a19ac04d11860cec19e8789045e0cd219ec04d044e0cd619a88368677049407d8254866b013412688c90506233c19a866706760954060833d00120f2219dc21101ae00ec07d8789044a20644f188cd0866281443643358506233c6d28d1d118a013412282111b0e21b4173820906760cd43c4876f06ca0b241e28d190e650f165cc84e8866b01341228d8710da0b9c14188cf119222643e2824d003a00ec116881913c6233437a833506820d94164809902cd0cd60268673066a030400483d0867701344ea825500761e22167c9cb0e0909564e5846302b1092e127804c848f03ec08087a0819b01e422c840a809b01341f1814d04a901360668241009a04a4075846306720f22026c04d019a0904231824a819b0f1412a825100c60b241e4404d8a8a00f4004824705ba373c16786f505920e5c1c6806304a208fc19c833b0c9e05643718035009a369468e891c809b36942758435019a2f5c02684370b92143a48ec0fb10c31e843c48e870f250d1e283857a8493101c54b865b09a1091e123824904a2095419983c8849319a41248346848f19a44308247068d218603182c904aa0f22422cbe10f7510a6356852f0d56182421488e10ff521066768219111d) (ReplayFast.packedGroup 6 0x554128880d055605b406a84bb08ca1654423809513c6212206ac6730cce06ea020c77d19c100fe00e803f1092035401e403f803a1afc4218041025204343d68837007a0b346b784070466322c269862b0aa2156c04a809900c600fc12885e71819025633c82651a5a3852020c01d008200f419f8233106e35bc4214041807a01042dd88428083010401e8233003a2a5c01d4053869a19641a94041803a01041cf83a9012901060298009020e1e8c18182090cf2010407d899f035e025c1d7854b15f1041e00e89d5007a19e442480d59d0e20da04acba11091014e00e80530cf2280413283ab068a19bc3398e0f098613ac00682d100c2002c2618101106e056415582510a22210c25f851b068e239401e8847080e16ec2ed86e718f5014e707806106ca00740208849020205640d4854b012e0e7c1e2882e808320f47538848803b00bc020836512aa0072017c04100a604b4273802f02a2296c120804d012e06dc6d28b1e809b018c0f08160805f014c27380410cf604b40178e0f03c20ccc4e1404180a619ec09680950ce60104273815109b600bc2b981e11805010600e8053025a00f478e8e33067e02546d28d750aa2260441e804d03990076020800900a6041c273801d0cf604b44ea80d50f7e04044458203106229cc44241078012014c33d812d13aa03543df801d0202222c03080d702c2041c70781a90482025c6d281e114ee14b46ec4107812a19cc6d28a7681ab002402982031062007407d888b093622146d28a7709ce29cc020c0091121007633d812d13aa002400e87bf06062cd46d280d4803b002410188310f7219ec096801d00c205640af84e709ca221444580410112024412089c318060b8c1548251042222441f78b0d0626309c1f64041801204b40ab82ff0ce601840af84e51116080c41880f509ce056433d8da509c2277c0d58107112a025c2a580a90aee0914020833e848b00242a5866f0da21adc6ef861b16fd055e004812d00c2057c272888b040620c407a81590cf6296c04a89c30556152c0548a010083219c17388910626084410d80411026055c20042038cf604b44ea800905ee286472c8da501aa36643df40d59cf2139c096849b01aa2f5c0d78513119628040bc41c184a219e416f8d1f0c921944132866f0db905ee07d899e82af10b422980730efd014e01e80531042092c090883e80a7231401e88fb040605ec0ab88ed1b3a0844029415782ae19e447d803d040608240bd87a1048e09120bdc1570cf20824180828303820844672817b10e9091601e8923049620fa101c8c502ae0024446823f048a014c47682470416013441f405382ae0c8453c8d9d0c22086c47f883f0d263084105820300a5092e0ab8009009a2232101c0d701fe374441f417b929620fa0abc009111a240409c8157107e0bdc54584de82af23ec004888d1202095445387d302ae13a469381cf02f623fc1e188750062255472683750e3a0afc75f882082af00f4004888d120205ec43a825502ae049407d8af902be02b41014157920205ec43a825502ae04a412587a1048e01840b181b90a960f0c04b82bb048235f4128851119a5092e0bd887504aa229c3e98ae51042092c1e183bd057e0af41bb871d11f5092e0f681b90496035c18783150cb20bac10c8d4b0841092e0b182b900c6025a0bdc8df049605ec4b542b99afa199c77641578572271c1b283bd037205840ae806301ae25ac0ab887485731e841238eb284ab3a9c47641cd9a0a228c3e788f7103a39f44aa404d9b4a0134719812d14020734682891110e62afc01888f4839b139c351404d8d7e013416786bf009a073433c830f01ae03d4476830d0422095454181cf12aa0b1415d83650cfe195412882330bba18ac37286dd0aa225e415c4255839a13a404d8254858b1afc02683351c2a0c3c06b80f511da0c3410882c510ea037c07881cd114e1f4c5418abd0c6a0aec47f882104a2055419b809702b200c45944335861e035c07a88ed061a0844162887501be03c445387d30132021c12a820d0c6a2a0c4aa829910d50b163e986790d7e0c841a582ff14020e8c34f8e150252026412a8a83039e255455e829911fe1eec0d18589058a146c36e864311a90b3e0e6867905c6196432e82e71c2a21d41d181c10ede08cc3d085dd0d3e0e8c33c862b0dca120c16781cf0b3d0b3e1e182bb058a07842cb859b02c600d44f842c5957a0ae601888fe84ab13a412a41cd80c2018c0e687a084ab0b3414187a100c209440b182410ba9059615084aa82af27fc1d08096809b00ec1818125009a38540ab8165040621fc4b5894b11761f9c0928303016a002419080f501e223dc719899f1202093411981ef067e12ac0d78293075d093654b8d6f0b861bf2101c3030405059645d87e7016a05920abc303009a38541268303009a3854092815710fe080e4ff8203012e03541d086670685055e181804d1c2a36ec487404d824a0c0c01d8063009a095433c875b0686055c1b280d7061e197417482e71dca21a440883bd07760af439842559056152c0ac824d81ae3744487404d80c6049405a826f009a1f9c45d854b02b2059606b80fb11ee37e4187897b1a160ba437e404d80c61d6c0268157824a0c0c33c824d0685013606b896b1ae100ee026803b103200244428909106e0494181815701f6))) (q (q (ReplayFast.packedGroup 6 0x1a6435d8607102a1ea406b810501fa1e3401e81c903da16ec51b813f0322043c003433b819e203c06987eb104a127c40a87a905da2fbc19d8821068e20ac3468ddd144230443358517021e138c1a683f307d625cc3168826869b0a845188b95083e106402c85d908190d1e067880f087e2a44409433b819e203c08b8d81144220ac21f881286271254271856b0692254c5ab41bf85f6337a069c3131042033c407833b037e20ac06984e908c206b45c486bc8677033c40788150f5220a4412833b05ca250c1868217068e10a468b8685004e023c06f87c6868f1ea4067880f06262084412833b05ca0c3410b8943004e035c09c881509d213041f3803d080e037c6f58e3086772034081882510520c4c41080cf101e20543d4833b007a16ec6b78407046e08d42ed84c5097e0f9c2e885cd083628b4518860f004224fa19dc10309d22d9a189c0cf101e1c0c06b810312862032181c543055b14f45bb426d842e2092122ce1310410816067880f09c613a44108e130fd5080e34186850ed9076e29c8aa515b105860758a88819f033c40c821102c200f46ce882481df151448d40cf8406033c1cc882b071a20441b28205172e2032067c161093e09141818b97101a076c136866306820d0c1568125019e1fac1ac80ef067509b6101880d02c203d4599826d105109165cb880d02c20914337866306820d0c1568a5301ea0cea156c6050559099e13383ca848b080c406816101ea09141e583cd06260cee4b588108627293c3188986848b058407a820316661bd44144161848a0c4c0b0882b04060e344088365040b0b9c40a87a9040905860b088290062080c00482cb1cc21faa0b0c203076a26a410189b702c2080a19bc6f50bc50c4e40f833706250ce63778011120e16ca189c203066a2ddc412831300790cd6377869b1a210c4e2dd8313105210ec19a869f06710cd610185bb062620a4377839913a218ac19a8161996e058219ac6ef007a238c19a433990221a1c17388150f520c3c35586090cc202f44a589e109ee0fc219bc81f0cf2080c1cc86ef0d3a1b7c2b683131052144c24a8337157e204219bc67907321bbc36f82ff1b06259c2da431384061bbc34984b7007a27443158639104a16ec1898577066b2084640881886272e245bb85490d690b461198b4b00790ae6168863684070ae43f58203104a204c19083128667138c64b43138626205407381c71a0225841878315027e05145f083c305d2087c042809f0fbd0c4e6f0829912c10b46151829b07750b3e2ed85df054208e2166c0db09560ba467742b985722092015c30d19fe32ec17482eb005634aa15cc8190406007419088150572197417482eb1b1a209c162cd6f02ca320215cc203003a0c8440a830f061a009c10b803d0b7635bc2038c811cb60592154c9b3100d0a0e0df882a848b207c122880c84bf040c50942559a4e13a2125c66d0926125c33382f708120c6c081898b0871080e4068203048a207a123c54916ed06fe34986e71c1606fc35b4245937a073450942098b3e238a101c81910263ac43c3801d0f5220944c8882683b72034582881e839b260c082878c836f2c1c35041ad8a821a5c50a416d88ca239a0b0c0090fd5057e27486f882af030c08b849082a3151448383d0829714542d283d081f70bfc6c387cd13b503362e3897d0ce902ce0d68518813715b429f85b2812b13a423284c1009b0f9c4d1403f807e033404d809501f6013204ac0cd010e026c0d8803f03c2018c09c809509be212433c8843106e03ec0ac803d0902052c05940fb80c6021c21381b103c204943d1806f090202ca04dc03f019a07840318087013604e404a84df109219e400e883d090e210c01e82cd090202cc41b840701f6052c49c8158829700740a580351ade27543d18233041103ee0f0840a819b026c09c809509be212433c803f1c2a099433786dd0dbe15d431e8096813704e404a84df109200fc2cf4095908600fc00e84c309d2025408080fb0f46026c0a88129028e109c40680cd0902055c3b786791092278c423846508c216aa0abc48109d20b7c0598b2d081601e42d7842b0da215fa066c03d007e210c04d8095020203ec3d181510252109c40683011c2a212404b89e3108e119411f80d709d2055c6be81bb0552094410880cd07ce12e43368ca082af00fc421809b012a040407d87a302a204a4213880d06023854424809713c6211c232823f09d2199455983e70f360944152820e82a3026c04a810101f61e8c180803f09d2210c0268161138638540ed86631092109c40689e3108e041e23085e28137025408080fb0f460c040f6884310660074190805500c620dc70a803d109216ec2038e850abe2e442ed841b0c6618b41f582390e8e1f5204ac03f09d20254031809b012e04a40ed815c81370254030803f09d2026c08387a3092e3bb2083c09103620904180822504be083c77c86708137203404a8061020e2124421803f013604b64f18846820f090433c8d5504123bc204dc06109d211945b484c10806114c35d4095807e13a4421815f0136058c09281e1012a1e8c18084271c2a203442489e3108e11945b48ca0812b00fc274809b02c6078404b815f024a210c00680950a2208b466984c1101a35f428d8465105e211c3438dbc812b00fc274809b02c6078404b82411086) (ReplayFast.packedGroup 6 0x249206ec4890a4a1292068c8ab0d561b0432c82190619033e395811e8127040c698831e800f024c40680cf101e001c57a881e8127001c40f809303b620a2049c007103e034404980e9154a269a069cb890d6d024e40f88150f52209404986070a6e2062049c09310261bd435986bd0d6e14fc34a8b7681a31fac4d880dd063e0c5c07f81be800f056c4068819000e20a406884370a820502068c09310261bd45c486b70d7a1a54123400781a220443438abd000d0346003881902b6203417c8a8b0fd62af40498813019e203c340882b0dde034401e8677048900462998a94800f20640ad880d040a0044240847b02b6203440c8093102615140038829093e033c40788150bca04dc06987eb02be20ac3408ad30d5611240e9836501da281c365881109ea23741768a211bba07dc3b685bb02ae19820e9c81901a61fac0e9882109c61bca0e9c0cf101e024c40985451056045c51082011021057e04988130a8a2064067880f069e088a09bc0110902206404988130a8a001c414851b0b222b4c41581d31b9100460ad880d1032024c4098545000e20a40af8205026e006c2d689070a360044569882a840b0c0c0a041379032056c40681370fd6138c4108093102615140038829019e203c08b815f04da146c569882b040a00f2136c09310261514067880f067216cc41581e503ba241c51080eb0c76204428f8652800f119435c8695000d057e067880f02b6203409b87eb1032057c2718821022e2084126c5510ade134a0afc0cf101e056c40681370fd6024c40985451032057c2d5851b08ca20a4569882b055a088e1a3882082bf04dc3f588190126204c2a281dd0b2a0504067880f103210b421b86f310420d1c2bf41378126204c2a280cf020613a40f1815f003606d44698497092604da0adc827019e203c40c894302b6034c07387ea82b7024c409831310561bbc067880f05ca20641868943004e035c1418829049a08142a1853d16ee039c06f85e50dda18e43f5882103c6101c0ad869b07ce334c111415b8832106c2378055003633f40ad42238126204c37788150f5209b436d89ab0aa21ce442b82230cb622c2126c51b062620ac067880f05ca20641868943004e0a0c41488150f521ab435886830d0a039c06f87eb07e2093421d88210a9a19dc24984e50aee1da2141c313050509361088093102a1ea4126840703de2aec4d486fd111e11c44774313819e203c172830d12860c4c41480cf101e0b940498813102a1ea405b80e7102210cc3f5433b886e2e22189c825019e203c17288150f5207363408a330c12183c1868ad311c2172c749876c8127024c41480cf101e20543d48ccf12da073441583730d0228e45698c1b077a352c29d80a3037a1f620e6c0cf101e024c414835906761ea40e688110d3e19dc40c831312aa138c2b88da512310c4e1b2837106de0824299831315050f1e053889a855b167c2b8834f0de20ab42d6435981260d64414433b812620a419d835983b6207a19dc8211032024c41480cf101e20543d4833b0a66073c5418955070e0dbc4cd433b812620a441287a9102a02fc406833b1056073440882f906b10cee049882906762b4c3f5851b01a50d66067880f0b3e00f41028e1314761faa1a9c49309c612ea1a7c59f0dd90cc62f78c2c830b0dc419640938126033c4078af501260ed43c381cd102206144064093903e0cc423080cf101e1b9c049882a869b0fec014802302890cc60e688110d320cc463e8b88866307342658810862735cc43541f785da304414e8a270be207dc60f41cd839a20a4067817d101d0736067880f08ba0734189851b0a7e151c2328b77103e1794067880f06ce033c40782ed102a1ea44128aa50656129425682970cae122c07984a1069e07bc3a54313862619f434a833086270c4c41581071d4e207a189c6e70d26209446a8b890c3615b41898331903e001c40c4313807a1afc1da87a90f0e133441089911031073606788d7101d071622786a90c1e1f520a0c141038a204417c89bd039a0c620e2c007157e20a20a0c0cf101e034c3f583591042045c1988143038a001c414882506a6034c3f5834d0c120d64067880f1042045c19881430282035c0e3860f06260f22198c3591042001c414882506a6183c304834d0626033c40780d30fd601641e383c9066207ec41543c9902a1ea440989a90a8a1dcc262850107a6241c2cc85a305260044329882b0c561a0477f43c780ae033c40781170f52041407e878d03da1f8456f803c86b3001c414882506a6183c304834d019e203c06987eb102a1ea424984e30666140425d86f3089a07b406b811306b2204c4b0836f038e333c5fb87d886b315142d581b9120e04fc0a2829300ae01643e04353800e20a4067880f01a61fac412881512da28cc35586590caa195c34285cd07ce0fac199877d10421e0c08b8a99099e068c2b3434d901a034c3f580cf1a06203a189c0d30fd6001c30383130c52114c4148333019e203c4108a3310560d1e709803c8677033c065880e8627033c407859f0a8a20ac40980cb86e62582003c33b18e2001c018880c800f0cec0698c71000e20840658e0b1055032e067880f01961182003c33b10220be406780d3104a1a6435d8493068e001c189833308a62dda1a3c4bf169e227c18e40078612033c40780d30fd6)) (q (ReplayFast.packedGroup 6 0x1bcc1a9847b028e16ba0cbc019001e005c1f0419380be2012052c80100be23b201cc8330f5a20c401c8c3d014a0ef416581970326247a165c3bb057e33b43e58ccf0c1a1ff43ea40a58f5a20cc4188039106e33b461e8371007a101c16786ad0d563bec30a87d905960276052809c859f101c32a865716022a5a165c3bd07860dc443b4039906e210c4188ced107e20cc3d686110d561ac432a86850a3617341f383eb07de00e4199883c858f320432d8856858b0bb41be8a2685731a7c11486e4855b3714197872085470b1c003429f880e30e4589429585ae001a123c5750da6242a122c61b1cbd088e2a486f684330864231839b13a508661e6891307a5076e6bf8d70833b045423e8009085e202c43f8d7f109104be30383e70aa5045637a82ca8223039c6e840c5908e1b3c4174083891a198427f885680b716ec4a485bb0ba2101c5168d6f080e16ec2ed82a1042a02ec20385bb1dca176c2e684191462184c3f081db1111011605d85bb057a031410e821504fa17342dd8ee51ade101c1eb83eb0106011420e8889022211e40d181a11d8a1dda022c5bb07ae35bc04184070bb6011402d8111022a0cc43cf84d0822b197c24784c70e0e0cb41b8870c8223101c42b84d3091e1c1c08d870c80b701141f583d7080e1f8402d8c4310ad016e02287170e0e016c08884d0818b268c06283f307d60f5c15e84070b763b942ed8a37083a182c097805b022a2c3c15c83230f2a15840df4115880e215c269848d022a1f62097c60b07d60f5c38a8717037e310c2468856818b02ec1f584790eea1dec3bb83d7057a101c2dd8ee50bb628dc444860b037e18dc2b0868b06ee1b32021c5bb025e25246b783c3057e010c10a827d1d1a020a021c3c305760ef410c8207018a04bc0fd819d1ade08cc2dd84070bb602ec1da8a37125a181c021859f08c22454122886280870d9431584070ca611ec1118863008610bc122c6c71d09088e4a886950d2e1e9c4fd42198b7604bc4a48d6f04362a7c18689a307860ba41eb82bf0105081e062812f03f6067420385bb0bb618ac4a48d6f017620cc10c83c305760afc0418215146e24b4303820708ca118435a865308f62f9a10cc0bb077a091c2cf80c5025e07ec0ce84070b76176c31589491ade02ec10c820708ca1a4c4f386071be228dc2e68e8d042a0f9c1118e13077a1fb41b284e915661b72111c4070bb618ac119882d0106010c04c82648433101c2dd85db0c563b945e6861114aa24dc41782150906251441642078b7622dc423821b153e0c3417582e90589067620385bb0bb618ac4a480bb040e23dc4f4819d052a20f4241821b153e2162103c8a31ade02ec4f184df11ea255c23082cd033a20f20fdc5bb1dca127c7538990825f04bc6d883c283ef0a0c416412f817616ec772894907860ef415f81f7025e23b40fd890113c60db447f887508c21a642f141fb86ca02ec137859f040e086433c85e303f623fa10cc59f0b761b7c36e856d0c5618e46fd85dd046608643108950843309bc47f8bcd03f616e441f42078d3e1a4c43a885511fd04be1b280bb1b4a09bc09786770ae205b4468859f0d26238a0b6c4e3123104be1b282bf057602ec123816d085e23dc4248cf71b7604ba0b6c3650b76252405d87dd13c60db40978859114623d42308207044620f2097cda509c604bc425887d0cf611944c2852906a504be6d284e302da124c097846110c619ec48c89850b26043466484ba82db198c6908529130904be24984e304de05b4431867b05fe24644c2856b021a04bc09f80d70976150c2c88bed132a36ac1b1837f0ca507de6d28219048a0d940fb826d11da216c2748b7106ce20fc2e2887484db139c33b857109ae19b410441f7848e07dc43287dd06da088c136424796e20dcc4da42458fde1ffc40081f906e6124c40586770ae21da210cc365064207dc01787ff100207e433d8493123215c410c880b0fda1f74111c21b0bd9086617b876f1dd638da0fcc7ff09c62002062c5bb057a03120fbc84f005e1fd20dfc60b0c261df2062c1d3077d02ee4aa8a83057a073c0df83f307d60f5c2dd81f7018a393463081a30336162c2088b910bb602ec51b860b0efa1e541d640bb842a09ec11c84ab03061cfc05d80bd06621df20fbc5bb0446086412340c58b763b940df83d707e62a0c15e82bf0e1a1d0439081cf048a07e43e5878b07d61f643058a37042a09ec11c870703ee0dcc2b4858b0822176c19880bd018a060a122c5bb1dca2a0c15f82bd0f961e2c0e781bf172235bc2ee8411048a162c3638568850700fc3f6426d8fde395c42542478822176a111c2230b1907e60fc8afb047109160df83bd0433091421185bb1dca091c3a0821906461b1c36183730b12162c27b84110cc22e440fc82ce843316ec2ab82190b12162c27c84f7082219840fc8b90848f1e5c3ee8636848b35cc23a822389ea162a10cc1a306e2162c20882ce840b070c0eb872083ef101c2ed82a115763b94041892100721c843808afb091e0cc2041c4070bb60a8477282cf09561d14247808303b713440d08856837f073c0df41d38546321a0dfc5bb0b9a174413e83c282bf0a7c11c415b859e38c438c8744828316ec7728b910bb60a845c5863706461e542ab877c826f184c30583ef17fe25fa08fc4e30a2d03fe346835104b2) (q (ReplayFast.packedGroup 6 0x25409d880b005e21fc4b5894b01ae0844564800908ca13a411d8127097627f412081550cce11644d7402f812a00bc47b841b0d32119423e84690676362c24a8865081a13a411d8de2805f106c4328115112e017c405802f0bc210bc07a8848812b10bc424813b1016374406b842f1092086c564841b012a00f220dc42f109224540aec9a1121d049e3b2816302ba018c09343c990ca002409d880a86bb202447f8f0f10f906162a2818501dd0cb66378012864b125425b4307820608ac105417390f61cd20b7c6770ce901ce183835b06ba09840b9816f012e106c0d880730521010602084d08027040c07e810500263baa0d0c47b091901060d0804085871864212879082a70fb435b866f083d04ee0a981c902a604ec0e388968277054c0dc8325085e2124497886505ca054c1b2832d0276131a0a9c9b50586054c65b891482a70b0c45d87e701ce0f240a988968793039c6bf894310fe045443240d181a233b436083c90ff50b0e161890e899b0a640a28be100b221aa161c89d0586225c07384c7928624bc43242c391761f9c06d851d0ea2086c1e183bd05320b0404f8aae830b03b40f282c28237046c0c243038d7e36a418184a6895f202402f88f4875b1fe402f88c2817b02f4391415f842e087c2dd8ee505d62d4438087510f2e1cfc0af83bb077a341c0518cfa82bf0eb40af85dc894f006425740e18916038425344b9909a216402f87ee8327064c47844b78cda0b5400a874c895f005c00784ab80261fda24dc1031dd50a7e2dd829e8327064c448445388a6115c25c40079212001a0f8c1f1000d0b6616c800682ab055400342b18562001a235c46b000d12364858006890723cc003447d8f02001a08ec11d000d11e64dc800688e7245c00342d585aa001a00ac015000d06c60d88006871f27b4003426f84de0e3a0fec1fd000d05c60b8800688df09bc6a3446384de2392213c427000d11666d78006889336e40034445977a001a21fcebf000d04860908006887737d400344399b5a001a21acde9000d10a6597800688471ca4003441f9256001a20ecc33000d106e588800688332d6400344119b4e001a206cae5000d102e5608006881326b4003406f80de001a03cc26f00f11006137862884c7098c003426b84de09aa145c28b000d0a36146800680eb01d4003407380e6001a144c289000d0a46148800687ff187400343f38c4a001a1f6c623000d08b61168006844b089400342d385a6001a115c22b000d0f8e33b861e87c3315c00343c98c2a1b0410143bf93e6001a1bfc3650f5e03b20ecc09103b21152130c261000d0a1e143800686eb0f3c25e4363803a21320b0c5450aa215cc0b086cc86b31a1c66786ab0d5a179c29d8962869f265c003434791d620f20dbc3470dea06da1a3c6f502d6377c6da8e1c836f05ac35b86b90a0e142428683470fe206dc505880a868f0be44b78ed706c10ce622d8338836f0d2c35f81670dea07e416e83d3036e0f2a16bc9bd13063bac532831e82d71a5437a816b0ffe374c498416b85ae001c34c87f102ce1fbc176869310160df45b9843b100a19fc0fc87a50fea14b41a882c504b205ac0b4825b111e0fe407984ac85af1a645b986950c4e1bd416b82b11b4d07c66c98e2e820f041c3f94167900a0d1c3f986f502ce1ffc0fc811505ba1fc429683e308fa0f2c405836505921a3405686cd0ff213c42a88559161a3694400821115c613620b3c1f102ce1fb20f8ca13130611120b3c3470fe611f440581150fe21e943fa82e705ba00c41e583650592026418780f102ce07c41864347820e070640586e703821fe219cc93512350cd6176866083f3118449884610a8e07e45b98db48663382c23081f90c36262213ac2ed06ce0ef446b80a304e90b6634f8bbc848f02ec10d802a83f314fc16c41c1900a07041d182470fe107060fc8809038200f419887f30176001c31186930cf21b7c36e85510c5618e45478407100215dc70e830313021ffa123c1f91012070401e83310fe602ec00387a50fea099404c86a51d9d07e60e081f90746091a0fcc1c103f2091e55f87f083f319e401e85bb05fe358c31585dd04660d020e0c679007a0cd440481c1068e1a7c3f88dd70cf200f40e083470d361a7470e847b0cfe0cd440486ad0d56184400382470a3616b4370862b151e101c29c81f883830cd440483a30fe21a1c355860706721fb4132848107561ab4355851b0c22001c485862b0db208ac16885b3015a07021a3c6dd11c618ac199880086730cd440487a50fea1d8a19ac9890d26186c3108e1d0a7e1ae2199c407151d0cc6349803d096e0cd43a9862b066238742bb8801080e2a3c40243318d26377a16cc5471c3909a616c8006820f09a43f8836d12aa041a134c3311012041c26f82690fda00c44aa836506e61fbc17f869917861adc3b58dd284d30cc440482f9020e137c134864b1786374c747876a84d30cc44048699020e137c23485411ba609a45098e0c84d30be407e8eeb04d23a2a198c681157a041a154c6811a960dd460d41078fea1e94083880906620ccc3f78a33100a0aa4767800686671a041b986eb14720ef46a581bd08e50cc6083880913c62012083c10716e6188426f8465065f118435e4107820e137a189c3171a860c6201fc03f10590c0e2a488d484af18bc12b85f4828f) (ReplayFast.packedGroup 6 0xbc1da8873082e11742cf409185a608940068859030200bc048810b11d6167c325845d077e21ca048c181005e19dc42c82d3049e1174439869f00ea024474786e4812305642bb80a909060a2a03ac677012e15e415c403585a61f44030822d04a2103c11987c30486230c0448091056a0acc6b788ed0cee09b47158483051600d403a81eb114a056434d86e480e70b4c2dd801d00e61f44030822d04a208cc54b88c280e719e41128301047e08c46b381b0800f060401783b5000e21643ad8873082e1b9c2cf8abf11e9001e0398007107901ce0398211153d01ce0c0802f11461f3c1b488730d3e02fc47a80e507da0d94039415f830200bc0af88f50dce10fc488415f91e2057c1a38181005e3b2c2cf4181867223c426f815f0616060419cc8f500a2137c45187cf0f9220f44aa88f5067221cc34c836506e6128c42c433986da0ce44b284de86730ed41a58417144623d2185c4df107a071c3e789610786230c26680d7087507d62cf802e82e71f5c30b86850f1e1ab438384f703e9057e67b815f0f7a31340b981c7055325841e1814517c20a6404fc09f10d505ce1eb830b19fd057e626889d0cb21aac50d82e91a2e33dc06d821f06162e9c65f87c709ea057c01782a9140e05cc3ee415f85ca345c35f815f00790cde2b8802e86631a1c43c432f8432349c0844219805e1bbc10c43278cde2aa2165c9eb0d6d0586340854509020794460816106ca16cc365851b0c562cdc30382ca82130b742a28108850f0a5414342f58e1a1f64383825b05ea2eaa181c60b1aed0bce092879885c3014446642df88120a5452e828682e30984483817085b3170c72a42cb89020b84329429f81d2039c41e426b929601f2103c2f505e600b438341e7906e081c42140b18b6202c40f3405188c2014429f8c7284cb1ee444085bb13ae173404dc21d12d10146028802f0136118413287a711b63022132c4611d71093e3b284e708a908264488ea711e1026e04d82dd08c2186c35e83d3120e169c61141e38b7a182c2e7417581d2141204dc09b0d6605d20d2c37d05da0b1412d80fe82eb118416e809b021207e42308c8d0d7a146c23288d91c2e03a4534410983c60f4a04dc03d0c42003c00b809b170e0fb43038a370422086c5c08317063e19bc19b81088137078c230864d07a5014619c80510a8e0822028c05111aa00f416581a501361184349805102ea323412788a50ae20a7c6fd417581361644028857508c21b54220409b859606943498051049e2dfc01e8209013619e433b8b9f0792323423088a515ea2e040ba815281371a4c23082cb034a2dfc253809b0db618f43b286470035082602888d4834b014429f88d480a30b2c028842f1c15014601e81a507da1884303809b0596082410d82650032003c00b8c8d00a229e43e842658d2611842b681ad068e29e41fb4209807a181c51b81a58c420b2c70b853f1c15026e165809b0ae215b40d2862107da2fa46fd84a709d2323447e81750079069604d858f065d026e04d85a11c1505d62128e1681370b2c349846102ea082436f86e10cce18ac31e826b04ca025c04d85a50eca06944948519094d026e3498461007a0b2c2d9809b0a8e0f241fb8c810b76385a132c69302ea118436f86e104d619e416582650b66026c2a38465001e22945cf84a715ea0b7c3718b8100f2054a132c17508c21b842d2826484d71184165842f04cb190c4f341758d261184165826504d610bc2d981b903c205d42f1888a82eb0cc401e88910b76220404c8365093e03a40ba83a3097204fc0a2811707c618ac2ee8885064e015e02b888682eb127c23082cb085e021c4a389e717d213b424c8da502ea206a135c26501121a4c230803d05960c0c02f81f909ce07841fb85b30136151c1e4826b128e19e414fc29f1c2d09ae00b80190d260e8c5cf8af517020be416c826b1d150c0e13282cb08c20c0c27481e111b216ca181c2cb08c2116418188d90d791166349846107da11641d185e311d620f442c8b7103251166349845884cb1a4c230822904ca11662f1841684cb1a4c230803d0596116402f81f909ce0fdc132853f0a8e0f240fd8e1684cb1a4c230803d08b20fdc132822906ca0b2c35f85b30372161415588e90dae24a4329829307c60fb4243842510be1f6c43c82ed10ae046c1dc82bf1c2e1c9427988be88b31a4c230803d0596224421785b30b0a0aac36b86530c0e29e4442442f8a7e151c5bf442587de016a20bc91111150f8e230869307c6105c462441b8b22110220bc4610d260f8c01e841705960f2220bc77911a90f2629f85471bf50b2e34984611b6905660b1815909aa331a152c1b1045a0a1a01cc82d0072211a11dcccf19da184456d8b6b0d5614ec10e8655117217320aec11d06e20f0c66785f310ed04de09b85368277035c2968a7e823b30f41de81bd059502561528096805f106c04a8bd5121e27ec017842f10922dc457a83ed12b10256487811d012a23da08ec13b122a00bc217884905ca25d4018811c827710bc0ae8848805f08ec48a802f0792225c43288bb0fce04ec405801d119e2af40e78a8312aa14cc34183870532105a11dc03d005e10bc424823b112e00c4487842f109227ec46780bb11761f9c1f6843f0d6a21fc69289bb0d4908ee0ce8864812b10bc4ec402f885e2124487841b10ca))))) (q (q (q (ReplayFast.packedGroup 6 0x7c42341338b7601143f0885719021b1c1dd401f89c6124c25e818b0206004c00f820e8233003c303814e8053003c303851b166e14f4303851b00a2010200bc017032e0cdc13884d709c2139c1c581b307ee0ac4099400f8c86115c08c83df001e23c446480510a36181c02088af0fb607d4303851b003223ec53f848715e600a41f4803d1626101c2a884d11cb60e2c180836510be1e7c19582350e0e080c354411980a2003c22b854f00a2003c08c81f508ae08e43218019118a230c28d8a7f01ae121c3038041191a141c01e8301164a16ec51b8853106e08443a18ab710d908e6143828319190466028851b0c0e003c02081f50c0e146c746811907de0fac1a387cf02be08e42e7821b042e120c27985070a16091442c86af12861a0c05f42398c0e146c65341198c0e146c65c4041919a243447a83ef1861006619b82710735003e29e84570c0e146c08c83ff0872385c0cb800f0032005c64683b307aa1e8435786550cae1a0c34285cd008200f208cc0510c0e146c08c86b1121904660288457080217941fe81188083101c1f5804110ad046630380510fc622dc466803d1b4a16ec1d988ff1ade101c6408a3703de0a8431b821d0f2e1d043838239091e04621d9c33704e205b213bc26d076506d6321839a83170bdc566414b8212181c28d8b3700a2146c01e85450612102c1a3853d08ae181c40487e3116e24344668bed087216ec51b802d0bca08540c2887d0b9a1a341f58925029606d41be8bf08297084428d820b0296035c1b2818b04ee014a205c03d0c0e146c0288b37081624321c4c809121a23340748c1286eb14f42748103001e006400b838906e9103670f8398881729e446640c1820613140608ca288130c2c1828096860307d418043fd8c0e146c358414b85ba15140a583d102a207940ee8595048227041288da500ca002c09a8d7b07c90fde2538b7e87bf0a1c1418e16860309b41cd424584da0ac41cc41b5966e218a059c1b5016505265c185490a822f9c12286b680d7184c298806b07d6112a094c6f51976181c2658c64801b0c0411f800d07c209441a08d6700ca02241d441018642040c1b18101166220c46a2823f029204a44428345007a09b474383df07c7014444a4149910a05241f1803c82932cc411f81011a8a350c13689d50292347a1f1c32106c63a1c028889513c622421efcb31047e04046a28d43081a219c34382e702520cfc1a283650cca29ec10741298252052421343c9911a22141b0c56f19b10a962718337069102ae1b085130b6602ac20582a507bd0ece14b8392875f124c22986f2874b13740da83a481ef0c5418680f705d2223a1d5c3ff09190cce315833300790ea635f83ae874f1afc1d943a58d7e15f21d1c6bf0c810e7635f857e805f1b94017439b8db600ba1ccc6df005d0e4e36e802e87171b8401743838aea00ba1b4c45b005d0d2e31f802e86730e940174325874e00ba185c39d005d0c161cd802e86070ea401742b9875600ba15ac577005d0ace1c9802e85630e6401742ad8c7a00ba155c639005d0aa636c802e852f0e8c01742918dde00ba143c69d005d0a0e34d802e84e319dc017426d8cf200ba133c69f005d095e349802e80e301c4156414789d2051a0c8c5bb0321093e1c18e72847b10b4158423b811a09c2118c6671c85011615f804480ff14b403f422d8d1e0c0a114c3d7117108962e0825681f70e3407d401f8cd2007a109c6810d95081624b8e6c83ef08ac1434015860a00520f5c2ab08e5020629f808083630be41924187820a248a0c0c67b166905be753800682bf001c44541598e0e1322098c56d005d027e33d81310ae6136a046c09f011a1f6c0e380e70551023604f88af0fb605640e380e707862584187808d057e0af4172884482b3027c45787db0f91027e0e383c3038e039c4b082991ba205145f08ba7013d042e2a4847c817f03c406f888e8123061c0c680691249021e17b85b904ce0d0a040c6f518e501fe07481c9031901260238049156a1ec2025c04b1a0a001a025c0070096211c33e87ad1066017c29681cf130216342a884df108600bc0408a8312aa04dc15f82bd06ca068c38f86e70eea1b7c1fe84770cd20fd403f4081800e017c26f802f0096211c33e844480df021c0d8806f045a0a4203fcaf3094a20fc242816e8097001c2958bff1ca23a9c3568cd10ee22b6450d8683088e012c3be8757012202fc03f808114b20e2a05fc52b17fe1c4a048c0070a561ab43418bff19a21dc456c84470faa012c3d68091105a31841b787e510ba3abc3e54091800e017c141404b8a56017c3568cd10ee22b6432c868316920f5c22383bd07761df40e1872b012232ac05f804b0f4a2ff456b801c817f017c38981f6812329641958297040901d6373802e80e7353c2644035804e084c1b780df0841001e01e88f1000e060401788a30f9e00d405d823b11ea1b9c1238346806b001c4788181005e01442cf88f519ee0d1a003c8f102be1ffc01e83b5030200bc003807310b20b4c2dd8035044a230c05f869f04c60c1408588ed0cee01d4044823d074a18f4048410b860a1a7c2dd8d6f190208cc3158251041e018c33282290123259c15c4075830200bc34f822505a619dc03a862b0bba08cc12880630c8a025c1148e2c80eb098c0c0802f0122018c03a40bf8302) (ReplayFast.packedGroup 6 0x224437a88af0fb619bc17b82fd05f61adc35c885f0f3227ac2a088f101460004142873d1009028e031890d000e224437a866f0d721adc4f585070cd206d200dc01b0b55025617c80a280c7025403180071122349c1484095800e22442a2806380c6349c0318007112204941e583cd015e2afc43c82f904ce214404a8902824b001c44882b3157e21e2043c2b104da021a031c0071122246c3538007112201542048cf111e2260c4de813d08ce1e6202ac1e515a9001e02a8125000e018c486853908c6018c4868125000e015445787db0266217c09dc5390d5a057461e86850d06072c0de89ef0fb104ce1da812503260be4104826d052e05e400e803d0682043411982491191018e1da81250326018c43c8a0f136204f2031c06310be0d9c0994063876a0494104819305ee09b46cc814b00a2049400383b503260bdc10483030572025c031801d098613ac674813d02760c6a0a5c3430ede0bca092c14b11f6049440281c7035e05dc02a88af0fb605ec42f8d8110f2089c0ae890c844f01d45e1417b829604940d7818704da31bc4c187988297049440281af02ee052c19b82b51d96243412b89eb00ea1ad20a5c1af04e2049440281c702ee052c1a98ecb121a095c03a840c829706bc1388493024a20140e380d71b4a2aac270412582ee040c0d784c5097e12ec274812510be376c22e8878824b040c17b818704da082c201813d085604940bd817902960d0a0d7c00b02ee06bc4028103098a095425d41af8016015445787db1bc22b4c29d852712c20ddc43b41778a3605dc232890d15a605dc2a183df035e13a429e8e17003e301415582270cd228ea113c39b0706106a0d7c1770a7a150c70b8465121a146c02a88af0fb620140e381af07be1ab40ae8687180a217c43c82ab04ed06be0bb846515da24320bbc177100a3b2c486800b04ae15042a48e1700ea36d20bcc26d052e0d0a0bbc1031bb621e412f845d10bd052e0d78178827b08bc113879880ab08ac0bb825d0d4e0f8443c814b05ee082c06b81030026201411f81c7051a094402a82a1068a043409e42a191be09b2146c2bb078509861b28373023106c60d886ad0d56146c30383bf0a0105de12e8007045605da051c2670672028a12ec90d0016093e03a8152847322b424e83ba845320dc2038a8f108500de1468289006e01da04ec229108e1eb44198837080e295c10986cd0c5a18cc42185bb038a02741de8109106108a65018050838b158c2af8b0f0f96183c20281c4841f0ac4136839283b3139c1c18e8883a7040c47a80d7116e1f8c466890d026e0fbc2928a6f0952122c04d8c12806728dc01989a2805f002c1b280bb005e2024257808d108e08ac08c817d04da082c3b780128233099c08c402f8b76074c6d280bb00160d9445b87e3041e35bc2038233151e18ac017886302fa0dc4194826703b21344423848f153e14743868a8308ea37ca017c26d064e0cfc67e802e841f24341b2800b11fe09c43f1801d10c605f41b8826703b2012c62a8551039e0f0c5ed886a83b308ac08c831f18b623d2035c47100d506ce44789250d220d420c5c37906f633543da417d88fe21f20a5c90d02fa217a085c88d011a20fa06dc35d10fa0d9c44a40a384c20d6a042c9bd1df901b6466890d1a1a00f447a890d0016225445b87e300da218c172894312ea0c3406b8211016e21f46818809010a23fc24984e50e66076404b84491b3612f2042c001021101b648685bb1b1a002c44a88b70fc60c84004880901b6028c47f806d10fa0b9c14e8381061a085c04287e91c7a24ba036c67b001220241c682ff07ca27dc6be82db021a01b40a840a38b7635bc64086330599002e005810b0fc622dc4868847011a20244e28863003a028c01e85bb0e5e2332051c847011a20243f188b7138a218c00e83bd0776028c01e85bb1a0e23340228e850ac621aa085c00b02de052c421883700a21eb441981cf117a06cc0c58051076a1a64027810b0a3615044dd85890b1a1e9c23885e5007a2e2c44185bb1a0e0f020d9c83700a2065e05d803c832b138c1d7414b80a2052c46483b5011a041c4aa837310be0cf400e414b832e0ed40b780310296086c3748194832f3a6402841958d6e1af463f86950a921e9a0c5ce45105d053e21e8228809f0fb4234400b82de013c005414b8d32042c2658c7f06761e9a099c95500a1046608c846a809f26f44c180131b6e013a08cc4290025002e48688cd02660f0c1dd836d007a21f41f080bb00160462099c8cd121a04cc1b9803d076e010c0908862826724343f1816f077a06e405181330206052c431824f032a1c3439087410e92053c6ed887c829f37741628c110b6e08d42f885d704b9052e081820b0e9e007472e83c515f221f2099c3bd0233071c4044041937a004a019c6130699002e028816f09d2040c005816f020613a4760867305ee0be417d84bd086220d401984428017002c6ac401b803e006c3298507073a0aa2014ca6b11fd007e0288457005204645f685fd0bf217ec4868439001e181c28d8041003e052c63a8846803f01444668895003e08cc01e8df1146e06444238215116e16ec6b78b910bba173447f84130c660f9c2718493097a062c06b810310c6180c083401f80a223342f287e3007a36942dd8a3703221734108821507ce0fac0998df111fe)) (q (ReplayFast.packedGroup 6 0x126002880900731e943fa800f8ec6001a002c0350072003c01f8007000a22dc431801d03ea04f446680630e4e01f40988217043e00f44b58a971902037c0b24005800e00f4001c5bb1dca1d8c1ec8003000a0f5c0ad88988073005c2748103098a3bb425d816301661d942d4859505060d2c4c9839a801f0c840038039002e13a401a80070092211c02d88cd0fc622dc172832111fe0ccc54f8217043e0c3c06b80df0e1e1e74007887d02fa2a1401e85bb046e320431b814b16f9003e0fa826700de0ce419280970902003a037c1f507260e2c3338383097616440074049800e005c0248833106e00f409585bb1b4a0ecc41f8a971a2e333c640823712c5012601a8017000e012402dcda50765012602d803d05ca0c84024811b0ec60f641eb889917760b3c516823880b7229c3e98122804b00f41308dec802f014400b401980de1e8a00bc0350032001c0af801700be01cc01283ac8033005c0af800700b60064261801d04e2139c19b8aef01aa39740e9831e8033016c261801d09ce0cdc01a8007004a07d4052801901c5016e0038035019e233447f83ef00b600f206ac86300732dc401c40cf806a001c06780250075033e01288530f8a226409d402587de330200bc03502be017c003801700e6035411583ad0a72033a00bc007006a009407b81f509ce0cdc00b80a5055a025c6d281d881ef00940fa84c3003a139c19b815f014a006429c8e0101c7214c3e2827510d902960f088f8804b057c02f80250f4a029401e89910759035602f87a50fea1fb407185230a6a3b344bd8d1701ee085c447402582be0354012403b807600f206ace49003a00f44c8803a804b009447f88cd03f600f2012c53901aa08ac01240d58a72380441b80491d9a345c61780d50c1e00f40bf899110a622640bd417f90b6229c0bdc3f1153d03567668e8d19761ac4355851d0a6a080a01ac05102fe00d406a883102670bdc18940d582f6225467b8006806b07d40bf8035109a1fcc00380b1111a045c4428333049a0e2c1b28360806b05fc274803504da0404093808904820c0c19381bb01aa3bb463381630b2a16a41cc4035909a05fc274817b000e2dc4418820502fe2bf40994019866e09c41338019006a0e620bfc15f07c605ec44087b9000e14e409b888482f70f8c0bc822b004e001c09987f303ea02c40bf884d02f622120bfc187041609b463780fd0f7d05ee4468333022e05ec17680f3153105ee115886704ce0b545ae87bf08520d941e4413389d2040c3a78ca318420c6c2628c671dda02cc2598a510b5204ca0bcc00702ef1ee44408763106103ce1b2824d0715037644280cf87de2c9a013c15f000e221429c83ef004e1fcc07484ac804f14e41f78af311021ee409c8363004e129425680dd01c21824307865f01e612843e3877d03de033a013c3ef1862302c29a802682e71a1c09583bd0d560dac3048ccf0fb1052e2f88636827b014419988cc826307d4031826a825714ec39b40b38a860dd200bc13309ce0cdc13880190cda0a1c26d8439002e04ac0d0400f891a003c21c81310b5902c619b82a50926138c378813307ee0a1c29e80b3016104ce14182ab003103e61d5826907ed03461f983f680e707e4404402787de304c2e985cd1832009c2df85eb0dfe1ce4110406384ce09da01ac2b7064a025a003c073006a018c4868007108632dc07c4073800e210c44880350fb622bc031890d1192073c2998cd11a021ab4567858d0cb21a0c0788471061a03440b986b0806b01cc01a8063121a001c42188af0fb623240998891001220140738ad31a020c3c29d852705ce0ba443c831510820e3437e8419037234ba099c8c900e600d4031890d000e210c45787db011a201400e8ad31a0214ec2938a33026633b43b6895d08d904ce3eb85e9007901ce42f8007108601cc681880480e7217c031890d006a0cbc09e4035806a01cc448836905621cb2039c8c9006a018c486800710860234402801d00e600f40a5887908c625ac0bf835480e700d40038063121a210c0468805003a232466788af007a101c0a58331114100d642f80351122001c42182dd128622441b480071086035c07380f5100a23c44cc84e907a21ccc2044035980a001c42188af0fb604cc0398034826722bc3ed8063121a09d443c8267000e210c464813302ee09c401e88fb080e2a7c4a18d01004e0b6437e417787320e4c2a883370c5600f416388fa829709b417f829702f20d040868233049104f60038843115e1f6c4e288908267001c42188af0fb60d9407240f9865e2012031c007108600c40318891000e014402586a70016095c63f82ca80e703944a18a9f06e2037c0788072806b0f0c0728943006a2a7a031c6f5000e210c45787db00c6014407c823b100a002442f800115ea23ec47884e5035a27aa092c11503b503e607c88f100c631fc4f540f981f2067442f40f9843220140038dbf108503ae11a81fe80c712c407588f100c6385c2a486bc81d701442968007158a210a064c6971b11018e031885f000e210c63f8af511e1018e34b8063048a141c35e406380a2001c42188af0fb608ec0048804800f018c486800700a102be34c8bc304de132a051c0eb1275001e00388af0fb60c6418b80d7027a03e407e80c9100a23c42968a7f11f60a1442f867b1501001e031890d000e) (q (ReplayFast.packedGroup 6 0x124c25f80d7027e0514087805900dd01762608c9701ae364447f404b8392231c02e87070c56017c04c847508120182020cbef0a5a03a403f8041095a01a451b8215009501d6024880880df1c1c02f406785660802030ca6d0715017e176837b110d017617685bb045a17742ed81b308260ca40a140458022009400386f504ae1adc0438607137a0b741e983cb08120c140568243128100960138005000e009402e8bcd02222022012c011000e0014013804505ba1fb40e482570dea017c13682b1041e09141e8862b055606ac1688025067e0ad40868b81027e088c14f405f800a009c0038011008a1fb437a882d00c2181c02f84cb105d017e3098607039220cc12b86f517de010441e8223106e00b402f821501d501060e4852d1af2365c07489a702ea05141fc81bf0081018600380050022009c022882d0fda072441987ad0dea28dc10a821d02920d1c14f852d1af2365c0708bb1028a044c380804080bf0bb441987ad01921ad45c0851b0bca231c49281b30312019c0c5404b839214b403f80e907ea05d40488aa100ce089417a4045822207045b887ee804f00440048007008a009c6d2800505221c4416e804b00921f8c45b886310fa010c17688eb02061dcc03088ff00be018e30584070b76020c54b8a8f037e08dc4bb405f800e012402f4061800a09c427282a718aa0ad406084510a99017e00385bb146e084461085cd106a0f9c03080c104a213941198d6f11fd011600886f5005f00bc1e5814d0799009e0088005000e009c022805d8092211a022c00916e20124431402780221bd40038005004e01143d688330086016e0a4883c808b004412b86f5008a181c35b40459be2001a013c83716e2009a017c30b01461022008c005005e001c0088049112a00bc12b807500b601140af405b805e221444087b90022001400380438a5a04da020c7150f0601742b480a10b0d00ae682802a805f00140088007008200bc0cb88cd1d961fe2017c041000a001c00881cf04ae01d401e80bb005e1f141d687f907860ef4303849f04fa1ad4019851b0ec22a9a017c0bb075a127c0174041800a001c0208011039e010a025c8cd009318440474043807a02ec5db8ac7004d00be0e785bb146e0f0c1de821d04f60af415f80430a3614c477285cd0d6a0fec1f386210c361d7c017871f01ae066c0c140438b76073c1de8a37042a087413d8189031a3b94746819b01720562020c0050096127c0038011008200f40028011039e079a020c9750cba00f47728246807716ec51b85cd04220f9c6e540358fde023441640278076214a008c005000e004412b8027049e0fb403a803d0b76073c21f86b5195a146c1de83c31dca083414c8eaf10d500be51f88b5107612fa013c01117920fb412b86b6804301643ec4011800a0044010808d00be057c01388470082023442381d500b60ef2013c01100423b2c00240218022001400380211012009c01a8863003a00f446685bb0fc600bc64083bd07760a6c0eb81c310d500d6404803d08ba21f40218035108d010e45b87e301ca00bc4664035845630fa013c02100220014003815f009608ac75d88cc8043004400280070042009c3fc8027011e183c3048035008600fc11581030416214a021c1cf0786255414c853318c23344757827e806b073c1e189550532334444c87d50ec61d5403d82c0804f023c304860f0a66073c541895512f235cc6688299034609fa010c15f004218243078e030a562ffc0e78a830b1a33441e340218ee2057a008c005000e2254024802700c608ac4d4849f110214cc0e48abf195e0044227886705aa2d7455b87bf01ae00f41df81450c0e01bc01a8021008501be1c38475082a0502031c049112a32dc41840498fe601240af809302ee2252024c8950a56012411580dc8093225441880f513bd011635b8c7f17d1010e4b8858d089e053c65c403592e23a5c2e985cf0a5e16f4459834c804b0d046b0833e802f202447a80e9116e1f8c00388cd0712026c5c74005802e03bc0024017800a10241b48054802b150c3d9400580a2005c01a8005011a00540128847008301044314025800a04e400b8007006a005401281f5016218440e383c3126e0af415f896117b21aac3dd86570346067c01e84cf00862312012c139004a07d40588139045601240e380451c3e0462024c26d065a082a022c1c70786258414c8bd9109e216c429884b02e6016405382f0804b071c0468139105a25841e1829903ea02c441f8833106e0ccc3938063105e0d640244015806a001409c8007002e005401281c703ea02c447f811703ea2334199804501e60ee2022c0450079009601a8005002a009400b405b864209840be40258272023442388cd03ea02c447f802501b5005601a8005000e005c00a8611038e0f0c15e82bf12c22fcc5ec8ced0d560d940ae83230cfe195444c895f0093320401e40158272071c4b08bf307862f641b78367002a0984436886b03ea02c402c8aa2802b071c5ec808d027220dc43581f50162016466b883e800b005c01a8005002a1fbc02487ed008301045094015800a20240038035002a18443d287f50d6204ac355815d023a149c34181cb037a241200ac035000a20243d2801700921fb413a82d303ea1fc408c826104ce0be42358095064a0ef400980970372098c00a853d0155) (ReplayFast.packedGroup 6 0xb9445b85bb007623fc08b840719022a6436384d280770b9400385830a8a004414a80e703b6273c1bf821102e20a2400f8194806f021421d402f8c0e0efa016c04b00530014008802911ea057c1f6841103fa1bd428d80271b4a13c463c802d11da0004499885903720a8a016cae7074a135a013c295004d00a6002816f0052004400389a9005a00dc017803b1af2202201dc00707de004420886f50a36054c25680e90fd900de00880071d56009c4238c5b087500b600889a9005a00bc466803380221bd40a98836805f001402e8106805b3aac466802787da009a014c00714e62bd4002816f005201743fc4029910a0024429402788221bd4219823d084610740ef82af006d00961c2811f1119006e4de8859130637042338816802f325c22686f28023001c008861114660012008c03d00220144002800b07c6009400b8023119a009c0c282dd10fa04e445b87e3000e16ec6d2802d0052218c0c3802f0036077448381e50482272c032813504a2081410885a5009a354200dc025030e00442a282dd00a200141e882c9072e0e54240801b00660e742d98543096a01e40cc820a8067001421b846f07461102017c24b030e0bdc2a2805109c619ec0b683e5040a15ac0f28e5d106a005411f80cd17d900a634682ed06fa2a640248a2104b20d44281810f051d005e01e8011000a002c1f1802505ba009c0748051030a21f445b87e3000e005c43182f7119a00b401783e5005100be00383ef011205441b280070b7617344d186130c16085413c892500a5005e00385bb093e0014346813900a20bb406386610912005a015c103098a3bb2013c0050022002c1f1810900e500460258010804723ac37a88f4802300440128043004600f401981c9000a001c2dd8ee5117a009c45b88f510c600ec43e8bb9005e2332013c0050392001c45e85bb1dca0b7409c83090dea26f40138a13172e0d1c0d383cb030e03f463b821106ca1e241ea8bb903c62e64035802a8067072409c8005000e0c840008bd9117a009c45b88f5007621f434682c504b6233401e806b006500ee0428dda804f0b7437a80268047009402180050016057c01181331099008e002800b112a010c0088025007a00140e48007117a00043dc888102be16ec0118885129201ac0d2886705f20c741088afd13ae078c01d80b510461db428d82ef046a12442c486610d8a0caa011c0050392001c45e87b91102057c06b80fd020a04fc0a287bf021e07b413280230e02221441180590c161a24112880280931a3419a4011804a010c002894f009226f416b873d1306126c3a68011079e0c7c00084bd09ca3392024c00500160094754810680870174003804900b600940038043101205ac0db86f5007a1adc334855c80870094003873d137a26c43ae83d507220ec41af80431919017607481c91911016e002849f02de001c44087b90086221201dc007146e04bc003803b134a275a013c3d3079602bc0d483a7011207a2012c005000e009401380510259009e003800513c6009c01280730222001a013c027004a0014005810907c50096012804b9a4e0012017ce8700d6012c015c0050d1a001c3b6870b040e198414e8491017a1f640b48b42804b009401587ed005e20b40038005001620c4423803d039222f42dd88330f5a0454656868d106e010c0358e870066012e316822c806716ec3b6870b040e198439180bd018604fa017c007004a00140058831108e00f401587ed039222f42dd86f510661eb40198a3703c600bc30386131292132c656837d05da03fa019c005000e00940058831108e00ac3f686f5043a016c0e4852d01d21c6a017c007007a20cc51b81e3005e00cc30988b280570094002800b106200ac004882c805700940028139000e002c01e88330f5a0314346837d05da0b1414e8ddd0cd6304427e835104b217c42ec8169106e208c5814025804e00140058007043634140158041008e04444a58024808f1f8c45b823b1011010644087b90476041a015c02b000a3414003821b12ea0c544a58cff03c632ec32c865f05ca0ba41758cad07ae184c0258e210082011c73b87d2808303c402080be8097218c0948858805700140058007043622043dc802b00d63404186831508da078c32c82e901e21db4020c7010aaa1484038402f800e00f46ce8836804f00144f18006804b04a43ff4005804a01040024011804e30045454005805e00940088005000e0a541488abd0d0e32b415983ca808b1e943b1402f804a00bc020c011052208ac14a842307a60acc20481eb015202b40fb85fd05bd00be0208045108e0094008802f03b60acc1488422805f00440208045052200bc4044045804a004437a825718fe034a020c005000e010447a884701ea269c1f788cc8083009400882570dea0fb435b402780122162012c03d000e011401280270022001414880750092012c431804100ce21f2025c049052209b4158876f119a35e44758187106a08145e384ee80830a4403a8049116e1f8c0e482ed008223ac02e86130c162334031802d11fe124c025851b0a42017c4d182150502026c49280d90305017e3f183e7097e035c07e8105027e20d408781ed1045012e016860b0c2607244c7802d134603ac025405d809222dc3f181c9052216ec51b85cd042a08741f388cd00d6012c28d805d09de)))) (q (q (ReplayFast.packedGroup 5 0x366c128801f0f860a2a00ac015007a001434080070b763b9400b804304e6229c4e24017807e20fc1b9809c802b00f400280070b763b9457680150aa2281c1b9884f0ec620b200ac4e9028e0d22009c03d000e001401c8885000621343dc800d09d200ec34085bb1b4a004c44684071ade176c11a862d002a20c410281030056294200ac2e51151004e01c800d09d200ec0bc8a3b054e03040158d7b0b2a12ca001c00d00220c1c19080390076004c01f803d064204e400180068027001c00e872709d2221408081270526090401e8005000e1ee444084e90d02101c74285db046218b40e28a2d07ce12f2006c03900760044169800d002e00f40028107000e00442dd8015011a0124115801305aa2d74519802f0955005e00882d3007a138c00281070d02004400b81b10025005e0038005020e16ec7728017019600d200bc005000e2204418884d05ca073200ac885111a21342038c81022e0132009c01308622582009c84d004a219a006c039007600441698013007a00140838007002216ec7728017000e00142dd81071dca369434084e3092619ec4c28de7021a15442c986c9140e3714316800d00c200140838007106220cc41b83770b763b940e3812b0286333c010400d80220014115800d0a01004e01d8039007a001408380110d02001c2dd8da51dca004c00a8017802e0f840308049800e00142dd810b106220cc41b8407190218b40e3805c802f001c00285bb020e3b94008805518b2001c2dd80050d02042c4178053106220cc0e88d4b176a345c0e24015800a004427184930cf6005404f84d70aa215ac36483f70c560eac2c88016802700140038da50b76004416986810092016c009836507420e7c10986cd012e18ac2a884810152123407c801f092a2d5c1ab84348027001c00285bb020e3b9400880130216017c030c08d11021d8a02fc1b9000a001c2dd8831106620dc2038c810c5a017600280070b763b941de812b199e0f0c44180a71e2d016e0dc800500220154029822b0026082c0d4818f02aa0ea202ac00503b6041a029c83111be20ba009c22b030e082c07e886f138e004c3df40498022001427184930cf6027c26b85510b3a15ac364862b0ca60eac0684039821200ec008803900a61fb4497801100a6012441640538a8a10ec1158185083a01541c7810501fa26fc0c7839100ee0b7a024c005106e00f46d28049107e045c2038229009b134c3638cd8809300142a2801109c6047c417816101da05c45d986690cc60d6a01cc03b0072340c4978043800e213c3d887628077001400583e3021201440088037125e00f40038051108e20244318005119a) (ReplayFast.packedGroup 4 0x7240088c59108e14cc55f8b37126632b407d8607107e0bfc1c6823f07ca060400c4001803e1a9c00a800102be008c41e4001800a006c083801f1126001c2dd8831002208ac002884d135200b41f68a37032217341448253110a0fac00086891d69000600385bb0006072400288bd00020054008876d0e161cec00b822103e607bc33085dd0d860caa016c0050d4e004401585e50bce313c608804f10cd00ae00181c9000a22f400882c308be249a00dc01b05ae1fb200dc01f002a009400d803d0066000c0e48011000a10ec4de841f07c2035c1718c77028a0df402c8056804b007c010c6f50291007e00a8011003e23d401b8846803f012c001401d96420d8a00bc157017a04fa00ac49f002700b4001c0150006014447a88a30f9e001c00987631079004e00a8003002615144754015802a14e400b8013000a004459b86070a8a007a00ac0110026005c003801500e603a400e8a69119a1bd4040808b003f08ac14a842303d60f4a00ec51b002a01cc07480130022001c00e8b8f00a208442a283890846181c0f5834e803b10444664017802e2d1c0024017802a01cc003801714560b8200bc051108d00560848013800a000c0b7815f168e0f8a006ca13071e126a001c003001a13a400882d30076004c00a81030456030401584c50976)) (q (ReplayFast.packedGroup 3 0x2dc4a1400d80060014693806c800f000400388310022024a003c0010022024c0124001802a000400387ff000632dc01440078002000c0028007008200340928166801b00140018d27008d001e0008003000a01040008011000e00340b5803103e100360008007002211e40ed4007800e00340228808801b000c65b886301ce000c0e48005027e043c00382e50b0632dc3f18311042e1c2400a88bd0ece0a3c383803d0b7619843db8689002d000600a801100020034090883c801b000400688310022048200bc02b0a62173421e858c801b0044000800d18b20082006c0110002005c00687ec802f000400380050006) (q (ReplayFast.packedGroup 2 0x365098983020a0e3c1ea400b800e0004002884f00222f74005883305ca11e474e400b80220f82003c003000a349c0054001802600040018005000e0c84006801d001a224a003c007001a1ee4426800f112a006400b88668033004423c400f8f72003a006c00700020044013800c802f001417280111296) (ReplayFast.packedGroup 1 0x700022204005800300121fd2001c0070002004444080151146002c006883307ba0f6c0018005196e22dc738811510d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292856 : (runProg 6 (evenMask 217) (s2292856,get4 s2292856 0) p2292856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h14 h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h94 h116 h120 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u84 Z2680 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2686 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2691 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2692 84) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292856 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3952,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z840 65),(R (R Z1759 u100 100) u114 114),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z312 7),Z4065,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1095,(R u120 Z2057 120),(R u57 Z3106 57)⟩,⟨⟨Z481,Z4146,Z481,Z481⟩,(R u121 Z1276 121),(R u37 Z2291 37),Z3319⟩,⟨(R u14 Z665 14),Z1569,Z2435,Z3750⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4009,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z885 u20 20),(R u37 Z1876 37),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z341 7),Z4084,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1148 7),Z2126,(R u121 Z3149 121)⟩,⟨Z519,Z1341,(R u14 Z2333 14),Z3384⟩,⟨(R u7 Z723 7),Z1591,Z2472,Z3866⟩⟩,⟨⟨⟨Z87,Z4027,Z87,Z87⟩,(R u84 Z948 84),(R u37 Z1908 37),(R Z2858 u115 115)⟩,⟨⟨(R u1 Z401 1),(R Z4104 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1205 u20 20) u56 56),(R Z2169 u122 122),Z3225⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1389 u92 92),Z2361,Z3501⟩,⟨Z764,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2499 57),Z3913⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4045 u115 115),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1051,(R u37 (R u7 Z1971 7) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u14 Z447 14),(R Z4122 u115 115),(R u14 Z447 14),(R u14 Z447 14)⟩,(R u120 Z1228 120),Z2222,Z3261⟩,⟨(R Z597 u92 92),(R Z1498 u94 94),Z2395,Z3635⟩,⟨Z802,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3930 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3958,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z849 65),Z1787,Z2758⟩,⟨⟨(R u71 Z321 71),Z4069,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1124 u94 94),(R u57 Z2070 57),(R u57 Z3116 57)⟩,⟨⟨(R Z488 u78 78),Z4152,(R Z488 u78 78),(R Z488 u78 78)⟩,Z1288,(R u101 Z2307 101),Z3323⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1577,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,Z895,(R u101 Z1890 101),(R Z2804 u114 114)⟩,⟨⟨(R u71 Z362 71),Z4088,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1163 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z525,Z1358,Z2340,Z3390⟩,⟨(R u71 Z739 71),Z1597,Z2477,Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4033,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u116 (R u84 Z1003 84) 116),(R u37 Z1913 37),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨(R u65 Z415 65),(R (R Z4108 u100 100) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u120 Z1212 120),Z2185,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z574,Z1393,Z2372,Z3519⟩,⟨(R u14 Z771 14),(R (R Z1653 u92 92) u94 94),(R (R Z2537 u114 114) u115 115),Z3918⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4051,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1067,(R u101 (R u71 Z1997 71) 101),(R u121 Z2938 121)⟩,⟨⟨(R u14 Z453 14),Z4130,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u57 Z1244 57),Z2262,Z3293⟩,⟨(R u14 Z605 14),Z1555,Z2408,Z3661⟩,⟨(R Z806 u78 78),Z1723,(R u37 Z2706 37),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4001,(R u65 Z25 65),(R u65 Z25 65)⟩,Z864,Z1819,Z2771⟩,⟨⟨(R u71 Z330 71),(R Z4073 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1128 u94 94),Z2086,(R u57 Z3124 57)⟩,⟨⟨Z497,(R Z4160 u115 115),Z497,Z497⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3328⟩,⟨(R u7 Z707 7),Z1582,Z2463,Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4019,(R u65 Z64 65),(R u65 Z64 65)⟩,Z907,(R u101 Z1896 101),Z2821⟩,⟨⟨(R u71 Z369 71),(R Z4092 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1171 71),Z2150,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z538,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u14 Z2344 14),Z3430⟩,⟨(R u71 Z746 71),Z1604,Z2484,Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4037,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1936 101),(R u120 (R u116 Z2903 116) 120)⟩,⟨⟨(R u65 Z430 65),Z4114,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u84 Z1220 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3247⟩,⟨Z581,(R (R Z1470 u30 30) u157 157),Z2382,Z3547⟩,⟨Z775,(R Z1657 u92 92),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3922⟩⟩,⟨⟨⟨Z286,Z4055,Z286,Z286⟩,Z1077,Z2022,(R u121 Z2942 121)⟩,⟨⟨(R u14 Z457 14),(R Z4134 u114 114),(R u14 Z457 14),(R u14 Z457 14)⟩,(R u57 Z1251 57),(R (R Z2275 u100 100) u124 124),Z3300⟩,⟨Z641,Z1559,Z2414,Z3668⟩,⟨(R u1 Z817 1),Z1727,(R u37 Z2716 37),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4005 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,Z881,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2777 u56 56)⟩,⟨⟨Z334,(R Z4079 u100 100),Z334,Z334⟩,(R u7 Z1137 7),(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨Z509,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2325,Z3357⟩,⟨(R u7 Z716 7),Z1586,Z2468,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4023,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z938 u20 20),(R u101 (R Z1904 u69 69) 101),(R u120 Z2834 120)⟩,⟨⟨(R u1 Z392 1),Z4100,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1177,(R Z2164 u122 122),(R (R Z3207 u94 94) u122 122)⟩,⟨Z546,Z1384,(R u14 Z2348 14),Z3488⟩,⟨Z758,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2488,Z3909⟩⟩,⟨⟨⟨Z159,Z4041,Z159,Z159⟩,Z1028,(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨⟨(R u14 Z441 14),Z4118,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u120 Z1224 120),Z2218,Z3257⟩,⟨(R Z593 u92 92),(R Z1494 u94 94),Z2388,Z3610⟩,⟨Z790,(R u37 (R u1 Z1672 1) 37),Z2613,Z3926⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R Z4059 u114 114),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1083,(R Z2035 u56 56),(R u121 Z3038 121)⟩,⟨⟨Z469,Z4140,Z469,Z469⟩,(R u121 Z1268 121),(R u37 Z2284 37),(R u120 Z3310 120)⟩,⟨(R (R Z649 u69 69) u78 78),Z1564,Z2427,Z3696⟩,⟨(R u1 Z825 1),Z1732,(R u101 Z2732 101),(R Z3948 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3953,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u65 Z843 65),(R (R Z1761 u100 100) u114 114),(R u101 Z2745 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4066,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1098 u30 30) u150 150),(R Z2059 u100 100),(R u57 Z3110 57)⟩,⟨⟨Z482,(R Z4147 u114 114),Z482,Z482⟩,(R u121 Z1277 121),(R u37 Z2294 37),Z3320⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1571,Z2439,Z3752⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4010,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z887 u20 20),(R u37 Z1885 37),(R u120 Z2794 120)⟩,⟨⟨(R u7 Z342 7),Z4085,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1149 7),Z2135,(R u121 Z3150 121)⟩,⟨Z520,Z1352,Z2335,Z3385⟩,⟨(R u7 Z725 7),Z1592,Z2473,Z3868⟩⟩,⟨⟨⟨Z88,(R Z4028 u114 114),Z88,Z88⟩,(R Z969 u115 115),(R u37 Z1909 37),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨(R u1 Z402 1),(R Z4105 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1207 u20 20) u56 56),Z2170,Z3226⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1390 u92 92),Z2366,Z3503⟩,⟨Z768,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2503 57),Z3914⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4048,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1054,(R u37 (R u7 Z1973 7) 37),(R u121 Z2935 121)⟩,⟨⟨Z450,(R Z4123 u115 115),Z450,Z450⟩,Z1235,Z2250,Z3262⟩,⟨(R Z598 u92 92),Z1499,Z2401,Z3644⟩,⟨Z803,(R u101 (R u65 Z1703 65) 101),(R (R Z2620 u59 59) u179 179),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3959,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z854 65),Z1788,Z2760⟩,⟨⟨(R u71 Z322 71),Z4070,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1125,(R u57 Z2074 57),(R u57 Z3117 57)⟩,⟨⟨(R Z491 u78 78),(R (R Z4153 u114 114) u115 115),(R Z491 u78 78),(R Z491 u78 78)⟩,Z1296,(R u101 Z2310 101),Z3324⟩,⟨(R (R (R u14 Z677 14) u30 30) u142 142),Z1579,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z901 84),(R u101 Z1891 101),Z2806⟩,⟨⟨(R u71 Z364 71),Z4089,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1165 71),(R (R Z2142 u58 58) u170 170),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z526,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2341,Z3424⟩,⟨(R u71 Z740 71),Z1598,Z2479,Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4034,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u116 (R u84 Z1006 84) 116),(R Z1931 u166 166),(R u120 (R u116 Z2896 116) 120)⟩,⟨⟨(R u65 Z418 65),(R (R Z4109 u100 100) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1213 84),Z2188,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z576,Z1447,(R Z2377 u78 78),Z3524⟩,⟨(R u14 Z772 14),(R (R Z1654 u92 92) u94 94),Z2548,Z3919⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4052,(R u14 Z267 14),(R u14 Z267 14)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1999 71) 101),(R u121 Z2939 121)⟩,⟨⟨Z454,Z4131,Z454,Z454⟩,(R u57 Z1245 57),(R (R Z2270 u100 100) u124 124),Z3294⟩,⟨(R u14 Z609 14),Z1556,Z2409,Z3663⟩,⟨(R Z808 u78 78),Z1724,(R u37 Z2710 37),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,Z869,Z1822,Z2772⟩,⟨⟨(R u71 Z331 71),(R Z4074 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1129,(R u121 Z2093 121),(R u121 Z3132 121)⟩,⟨⟨Z499,(R Z4161 u115 115),Z499,Z499⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u101 Z2317 101),Z3351⟩,⟨(R u7 Z710 7),Z1583,Z2464,Z3818⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,(R u101 Z1898 101),Z2824⟩,⟨⟨Z386,(R Z4093 u115 115),Z386,Z386⟩,(R u71 Z1172 71),Z2154,Z3187⟩,⟨Z540,Z1378,(R u14 Z2345 14),Z3443⟩,⟨(R u71 Z748 71),Z1605,Z2485,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4038 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,(R u101 Z1937 101),(R u120 Z2909 120)⟩,⟨⟨(R u65 Z431 65),Z4115,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u120 (R u84 Z1221 84) 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3251⟩,⟨Z583,(R (R Z1471 u30 30) u157 157),Z2383,Z3550⟩,⟨Z776,(R (R Z1658 u92 92) u94 94),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3923⟩⟩,⟨⟨⟨Z289,Z4056,Z289,Z289⟩,Z1079,Z2026,(R u121 Z2944 121)⟩,⟨⟨(R u14 Z458 14),(R Z4135 u115 115),(R u14 Z458 14),(R u14 Z458 14)⟩,(R u57 Z1253 57),Z2276,(R u120 Z3304 120)⟩,⟨Z644,Z1560,Z2415,Z3670⟩,⟨(R u1 Z819 1),Z1728,(R u37 Z2719 37),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z882,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u120 Z2781 120)⟩,⟨⟨(R u7 Z337 7),(R Z4080 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1139 7),(R u121 Z2106 121),(R u121 Z3142 121)⟩,⟨Z512,(R (R Z1338 u92 92) u122 122),Z2329,Z3359⟩,⟨(R u7 Z719 7),Z1588,Z2469,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4024,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z940 u20 20),Z1905,(R u120 Z2836 120)⟩,⟨⟨(R u1 Z395 1),Z4101,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1182,(R Z2166 u122 122),(R (R Z3209 u94 94) u122 122)⟩,⟨Z547,Z1385,(R u14 Z2349 14),Z3491⟩,⟨(R u14 Z759 14),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2490 57),Z3910⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4042,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1032,(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨⟨Z443,Z4119,Z443,Z443⟩,(R u84 Z1225 84),Z2219,Z3258⟩,⟨Z594,(R Z1495 u94 94),Z2389,Z3612⟩,⟨Z791,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3927 u114 114)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4060 u115 115),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1088,(R u120 Z2051 120),(R u121 Z3041 121)⟩,⟨⟨Z470,(R Z4141 u114 114),Z470,Z470⟩,(R u121 Z1270 121),(R u37 Z2285 37),(R Z3313 u124 124)⟩,⟨(R u14 Z653 14),Z1565,Z2430,Z3701⟩,⟨(R u1 Z827 1),Z1734,(R u101 Z2734 101),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3954 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u65 Z845 65),Z1765,(R u101 Z2746 101)⟩,⟨⟨(R u71 Z319 71),(R Z4067 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1103,Z2064,(R u57 Z3111 57)⟩,⟨⟨Z486,(R Z4148 u115 115),Z486,Z486⟩,(R u121 Z1279 121),(R Z2299 u173 173),Z3321⟩,⟨(R (R u14 Z674 14) u142 142),Z1572,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3753⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4011 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z891 84),(R u37 (R Z1888 u5 5) 37),(R u120 Z2795 120)⟩,⟨⟨(R u7 Z343 7),Z4086,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1158 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3155⟩,⟨Z522,Z1353,(R u14 Z2336 14),Z3386⟩,⟨(R u71 Z733 71),Z1594,Z2474,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4029 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u116 (R u84 Z1000 84) 116),(R u37 Z1910 37),(R u120 (R u116 Z2890 116) 120)⟩,⟨⟨(R u1 Z405 1),(R Z4106 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u84 Z1209 84),Z2181,Z3227⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1391 u92 92),Z2367,Z3505⟩,⟨(R u14 Z769 14),Z1641,Z2511,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4049,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1058,(R u37 (R u7 Z1974 7) 37),(R u121 Z2936 121)⟩,⟨⟨(R u14 Z451 14),Z4128,(R u14 Z451 14),(R u14 Z451 14)⟩,(R u57 Z1239 57),Z2253,Z3263⟩,⟨Z599,Z1553,Z2404,Z3645⟩,⟨Z804,(R u101 (R u65 Z1704 65) 101),Z2700,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3999,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z856 65),Z1791,Z2762⟩,⟨⟨(R u71 Z327 71),Z4071,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1126 u94 94),(R u57 Z2076 57),(R u57 Z3118 57)⟩,⟨⟨Z493,(R Z4156 u114 114),Z493,Z493⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u101 Z2311 101),Z3325⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1580,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3767⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4017,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u84 Z902 84),(R u101 Z1892 101),Z2817⟩,⟨⟨(R u71 Z365 71),Z4090,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1167 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z529,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u14 Z2342 14),Z3425⟩,⟨(R u71 Z742 71),Z1600,Z2482,Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4035,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u116 (R u84 Z1009 84) 116),(R u101 Z1932 101),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨(R u65 Z422 65),(R Z4112 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u120 (R u84 Z1215 84) 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z577,(R (R Z1468 u30 30) u157 157),(R Z2379 u78 78),Z3525⟩,⟨(R u14 Z773 14),(R (R Z1655 u92 92) u94 94),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3920⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4053 u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1075 u69 69),(R u101 (R u71 Z2000 71) 101),(R u121 Z2940 121)⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,(R u57 Z1248 57),(R (R Z2273 u100 100) u124 124),(R u120 Z3298 120)⟩,⟨(R Z625 u5 5),Z1557,Z2411,Z3665⟩,⟨Z811,Z1725,(R u37 Z2712 37),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,Z871,Z1825,Z2773⟩,⟨⟨(R u71 Z332 71),Z4077,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1132 7),(R u121 Z2096 121),(R u121 Z3136 121)⟩,⟨⟨Z500,Z4167,Z500,Z500⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u101 Z2320 101),Z3352⟩,⟨(R u7 Z713 7),Z1584,Z2465,Z3820⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4021,(R u65 Z66 65),(R u65 Z66 65)⟩,Z932,(R u101 Z1899 101),(R Z2829 u56 56)⟩,⟨⟨Z387,(R Z4094 u115 115),Z387,Z387⟩,(R u71 Z1174 71),Z2156,(R Z3205 u122 122)⟩,⟨Z541,Z1379,Z2346,Z3445⟩,⟨(R u71 Z749 71),Z1606,Z2486,Z3907⟩⟩,⟨⟨⟨Z141,Z4039,Z141,Z141⟩,Z1025,(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨⟨Z436,Z4116,Z436,Z436⟩,Z1222,Z2203,Z3254⟩,⟨Z587,(R (R Z1472 u30 30) u157 157),Z2385,Z3551⟩,⟨Z777,Z1659,Z2606,Z3924⟩⟩,⟨⟨⟨Z292,Z4057,Z292,Z292⟩,Z1080,Z2029,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u14 Z459 14),Z4138,(R u14 Z459 14),(R u14 Z459 14)⟩,(R u57 Z1254 57),(R u37 Z2278 37),(R u120 Z3305 120)⟩,⟨(R (R Z646 u69 69) u78 78),Z1562,Z2418,Z3689⟩,⟨(R u1 Z821 1),Z1729,(R Z2722 u181 181),Z3946⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,Z883,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u120 Z2783 120)⟩,⟨⟨(R u7 Z339 7),Z4082,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1145 7),Z2112,(R u121 Z3143 121)⟩,⟨Z514,(R (R Z1339 u94 94) u122 122),Z2330,Z3372⟩,⟨(R u7 Z720 7),Z1589,Z2470,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4025,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z944 84),(R u37 Z1906 37),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z396 1),Z4102,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1184,(R Z2167 u122 122),(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R Z567 u28 28) u140 140),Z1386,Z2356,Z3495⟩,⟨(R u14 Z761 14),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2493 57),Z3911⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4043,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1046 u5 5),Z1958,(R u57 Z2927 57)⟩,⟨⟨Z444,(R Z4120 u114 114),Z444,Z444⟩,(R u120 (R u84 Z1226 84) 120),Z2220,Z3259⟩,⟨(R Z595 u92 92),(R Z1496 u94 94),Z2392,Z3613⟩,⟨Z794,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4063,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1089,Z2052,(R (R Z3050 u115 115) u124 124)⟩,⟨⟨Z476,(R Z4142 u115 115),Z476,Z476⟩,(R u121 Z1271 121),(R u37 Z2287 37),Z3317⟩,⟨(R u14 Z656 14),Z1566,Z2432,Z3703⟩,⟨(R u1 Z830 1),Z1735,(R u101 Z2736 101),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3955 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z847 65),Z1773,Z2753⟩,⟨⟨(R u71 Z320 71),Z4068,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1123 u94 94),(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨⟨(R Z487 u78 78),Z4151,(R Z487 u78 78),(R Z487 u78 78)⟩,(R u121 Z1280 121),(R u101 Z2304 101),Z3322⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1574,(R (R Z2457 u44 44) u176 176),Z3754⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4012 u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z892 84),(R u101 Z1889 101),Z2799⟩,⟨⟨(R u7 Z344 7),Z4087,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1161 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3158⟩,⟨Z523,Z1355,(R u14 Z2339 14),Z3388⟩,⟨(R u71 Z736 71),Z1595,Z2476,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4032,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1002 84),(R u37 Z1911 37),(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨(R Z410 u137 137),(R Z4107 u100 100),(R Z410 u137 137),(R Z410 u137 137)⟩,Z1210,Z2183,Z3231⟩,⟨Z573,(R Z1392 u92 92),Z2369,Z3506⟩,⟨(R u14 Z770 14),Z1642,(R u121 Z2532 121),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4050,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1060,(R u101 (R u71 Z1988 71) 101),(R u121 Z2937 121)⟩,⟨⟨(R u14 Z452 14),Z4129,(R u14 Z452 14),(R u14 Z452 14)⟩,(R u57 Z1242 57),Z2256,(R u120 Z3292 120)⟩,⟨(R u14 Z602 14),Z1554,Z2406,Z3651⟩,⟨(R Z805 u78 78),Z1712,(R u37 Z2703 37),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,Z859,(R (R Z1814 u100 100) u115 115),Z2770⟩,⟨⟨(R u71 Z328 71),Z4072,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1127 u94 94),(R u57 Z2080 57),(R u57 Z3123 57)⟩,⟨⟨Z496,(R Z4157 u114 114),Z496,Z496⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u101 Z2313 101),Z3327⟩,⟨Z705,Z1581,Z2462,Z3813⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4018,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z904 84),(R u101 Z1895 101),Z2819⟩,⟨⟨(R u71 Z368 71),(R Z4091 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1169 71),Z2144,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z535,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2343,Z3427⟩,⟨(R u71 Z745 71),Z1603,Z2483,Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4036,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u116 (R u84 Z1012 84) 116),(R u101 Z1933 101),(R u120 (R u116 Z2902 116) 120)⟩,⟨⟨(R u65 Z424 65),(R Z4113 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1219 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z579,(R (R Z1469 u30 30) u157 157),(R Z2380 u78 78),Z3545⟩,⟨(R u14 Z774 14),(R Z1656 u94 94),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3921⟩⟩,⟨⟨⟨Z285,Z4054,Z285,Z285⟩,Z1076,Z2011,(R u121 Z2941 121)⟩,⟨⟨Z456,Z4133,Z456,Z456⟩,(R u57 Z1250 57),(R (R Z2274 u100 100) u124 124),(R u120 Z3299 120)⟩,⟨Z637,Z1558,Z2412,Z3666⟩,⟨(R u1 Z814 1),Z1726,(R u37 Z2714 37),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,Z873,Z1831,(R Z2776 u56 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4078,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1135 7),(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨Z503,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u101 Z2322 101),Z3353⟩,⟨(R u7 Z714 7),Z1585,Z2467,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4022 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,Z935,(R u101 Z1901 101),(R Z2830 u56 56)⟩,⟨⟨(R u1 Z389 1),Z4099,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1175 71),Z2161,(R (R Z3206 u94 94) u122 122)⟩,⟨Z545,Z1381,(R u14 Z2347 14),Z3446⟩,⟨(R u71 Z751 71),Z1614,Z2487,Z3908⟩⟩,⟨⟨⟨Z156,Z4040,Z156,Z156⟩,Z1027,(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨⟨Z440,Z4117,Z440,Z440⟩,(R u120 Z1223 120),Z2217,Z3255⟩,⟨Z590,Z1487,Z2386,Z3608⟩,⟨Z778,(R u37 (R u1 Z1666 1) 37),Z2607,Z3925⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4058,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1082,(R Z2034 u56 56),(R u121 Z3037 121)⟩,⟨⟨Z460,Z4139,Z460,Z460⟩,(R u121 Z1265 121),(R u37 Z2281 37),Z3306⟩,⟨(R (R Z647 u69 69) u78 78),Z1563,Z2420,Z3690⟩,⟨(R u1 Z823 1),Z1731,(R u101 Z2729 101),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,Z884,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2788⟩,⟨⟨(R u7 Z340 7),Z4083,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1146 7),Z2117,(R u121 Z3144 121)⟩,⟨Z515,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2332,Z3382⟩,⟨(R u7 Z722 7),Z1590,Z2471,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z945 84),(R u37 Z1907 37),Z2847⟩,⟨⟨(R u1 Z398 1),(R Z4103 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1196,(R Z2168 u122 122),Z3211⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1388 u92 92),Z2358,Z3500⟩,⟨(R u14 Z762 14),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u57 Z2497 57),Z3912⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4044 u114 114),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1050,(R u37 (R u7 Z1962 7) 37),(R u57 Z2928 57)⟩,⟨⟨(R u14 Z446 14),(R Z4121 u114 114),(R u14 Z446 14),(R u14 Z446 14)⟩,(R u120 (R u84 Z1227 84) 120),Z2221,Z3260⟩,⟨(R Z596 u92 92),(R Z1497 u94 94),Z2394,Z3632⟩,⟨Z801,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3929 u115 115)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4064,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1092,(R u120 Z2053 120),Z3105⟩,⟨⟨Z480,Z4145,Z480,Z480⟩,(R u121 Z1274 121),(R u37 Z2290 37),Z3318⟩,⟨(R u14 Z659 14),Z1568,Z2434,Z3706⟩,⟨(R Z833 u145 145),Z1756,(R u101 Z2738 101),Z3951⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292856 ok2292856)
