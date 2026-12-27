import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (lf 286725) (lf 401455) (lf 6510338079) (lf 3227975)) (node (lf 3288473609) (lf 105015911309487) (lf 136904835915977) (lf 3408249)) (node (lf 981886983952621714) (lf 1794243) (lf 1859795) (lf 126454038577176)) (node (lf 1417349) (lf 188022797254726) (lf 3326221) (lf 125356808634426))) (node (node (lf 1409392645) (lf 1396149973036711974) (lf 141302345474265) (lf 3375445)) (node (lf 115459056910483) (lf 1630403) (lf 7315742821) (lf 3383707)) (node (lf 2080595991) (lf 15906611405) (lf 1153058410315186392) (lf 136349911810076)) (node (lf 6715398561535624495238) (lf 1117015867454455960) (lf 3473689) (lf 16912449603))) (node (node (lf 22541666164741) (lf 1531963) (lf 7181459491) (lf 3375457)) (node (lf 3691192343) (lf 125908377215173) (lf 139104127590573) (lf 12482723847)) (node (lf 2214830105) (lf 5436448785) (lf 17181941980) (lf 100067101294636)) (node (lf 129204361732267) (lf 53332555767885) (lf 3522857) (lf 16643981391))) (node (node (lf 918828891648401540) (lf 1564735) (lf 1062977070778040516) (lf 3506535)) (node (lf 1261025489527668744) (lf 1477224663142137864) (lf 7449747505) (lf 16644104312)) (node (lf 2886000675) (lf 1744981) (lf 3227907) (lf 109963377180726)) (node (lf 3288719399) (lf 123709890928845) (lf 3195197) (lf 136354877866086)))) (node (node (node (lf 1106053) (lf 401453) (lf 778271) (lf 3457353)) (node (lf 82209907429036952849055752) (lf 105015844126878) (lf 1117020815994978472) (lf 3506553)) (node (lf 6241394717) (lf 1679437) (lf 16577781943) (lf 94568469331996)) (node (lf 1368103) (lf 1540282755110715414) (lf 3260687) (lf 1695811))) (node (node (lf 13221601413) (lf 12819292327) (lf 9445746397716005191888) (lf 3539285)) (node (lf 15944596496389) (lf 46734412161093) (lf 59930565189677) (lf 3506559)) (node (lf 86441664369572614550798358) (lf 663631) (lf 8389615675) (lf 102265856147496)) (node (lf 162730942472230) (lf 6376087579) (lf 3391773) (lf 123158724870216))) (node (node (lf 40134926016521) (lf 104466155389082) (lf 15504007331) (lf 3490145)) (node (lf 87421443301523) (lf 8412634141899923931268) (lf 7449960551) (lf 13422878792)) (node (lf 2214797329) (lf 6510223377) (lf 7449862207) (lf 109962706092076)) (node (lf 102816082649251) (lf 68725987057693) (lf 3522861) (lf 123159530176596))) (node (node (lf 1433745) (lf 516155) (lf 1612349146651181094) (lf 3285391)) (node (lf 972865490711134344) (lf 8560226109437932765320) (lf 1657385143260282928) (lf 92369177608216)) (node (lf 1859747) (lf 51132995510293) (lf 3293443) (lf 123157516910646)) (node (lf 4228243495) (lf 123709890863261) (lf 3375425) (lf 4228243495)))) (node (node (node (lf 1335431) (lf 401425) (lf 53332689952801) (lf 3195211)) (node (lf 14026940553) (lf 401441) (lf 7449960547) (lf 3375485)) (node (lf 87971467575436) (lf 6241755205) (lf 3080313) (lf 13087506460)) (node (lf 56628003282983) (lf 136903762026697) (lf 3490067) (lf 15033172035))) (node (node (lf 188423) (lf 1107989974220062870) (lf 9445746397715736690848) (lf 3473751)) (node (lf 10182728842672787832836) (lf 46734143692805) (lf 8389501005) (lf 10469212167)) (node (lf 10671579287) (lf 1712335) (lf 8255266875) (lf 11274936360)) (node (lf 1908905) (lf 14698569883) (lf 3227943) (lf 138551887888456))) (node (node (lf 6198790635083801870468) (lf 104466155389082) (lf 1603340847750594628) (lf 3391845)) (node (lf 18143619768341) (lf 98531217785703672605851654) (lf 909359) (lf 14228185172)) (node (lf 88521357631641) (lf 696403) (lf 210014103650366) (lf 123156845821996)) (node (lf 1417261) (lf 105181121531399715726917660) (lf 3359031) (lf 138552693194836))) (node (node (lf 1433759) (lf 516143) (lf 9076870068535266394278) (lf 3457393)) (node (lf 102815008792731) (lf 745549) (lf 1007699) (lf 10201096216)) (node (lf 15369314467) (lf 12544200348022960848916) (lf 3449251) (lf 138550679928886)) (node (lf 11745452199) (lf 139103053717661) (lf 3506497) (lf 11745452199)))) (node (node (node (lf 873787397950718084) (lf 3959840803) (lf 1585320401457250336) (lf 3178833)) (node (lf 3422740499) (lf 581699) (lf 16040943787) (lf 3473789)) (node (lf 120957017759884) (lf 14832771277) (lf 17249018103) (lf 116558702215196)) (node (lf 88859811084653856798556166) (lf 123709622395033) (lf 3227927) (lf 15435874371))) (node (node (lf 1237127) (lf 1384601) (lf 7181475939) (lf 3490139)) (node (lf 30238247673875) (lf 97926090784102505085681668) (lf 59930162339885) (lf 11543085063)) (node (lf 1318945) (lf 1712209) (lf 8389501021) (lf 125355600674856)) (node (lf 10994520702001000833058) (lf 68725987057755) (lf 3408169) (lf 15034081376))) (node (node (lf 112710479126669) (lf 368669) (lf 195720318328900) (lf 3539301)) (node (lf 10330320810210796666888) (lf 44535120453701) (lf 131407411994799) (lf 15301927012)) (node (lf 123705863938193) (lf 14698586323) (lf 17249009888) (lf 138550008840236)) (node (lf 130303739125901) (lf 123709890977949) (lf 3506487) (lf 138553498501216))) (node (node (lf 1187857) (lf 4228341807) (lf 9076870067985174806694) (lf 3391859)) (node (lf 102815008776339) (lf 1794253) (lf 679987) (lf 13892780056)) (node (lf 11611218053) (lf 118761551708356) (lf 3178761) (lf 12482895930)) (node (lf 16040583343) (lf 1826911) (lf 3195205) (lf 16040583343))))) (node (node (node (node (lf 548883) (lf 3288703017) (lf 6510338079) (lf 3260743)) (node (lf 5435957257) (lf 105015911309471) (lf 136904835899593) (lf 3424633)) (node (lf 1286173) (lf 1925315) (lf 16510632146) (lf 136349643374616)) (node (lf 1876141) (lf 188022797254678) (lf 3162383) (lf 126456320278586))) (node (node (lf 4630683653) (lf 1396149973036711958) (lf 141302345474209) (lf 3391829)) (node (lf 15944596496403) (lf 1728707) (lf 8389501035) (lf 3408255)) (node (lf 6375596059) (lf 14832738445) (lf 1024123) (lf 138548935098396)) (node (lf 1384489) (lf 1794139) (lf 3490073) (lf 16913031292))) (node (node (lf 40133852209157) (lf 4228341811) (lf 15504023779) (lf 3408225)) (node (lf 3691175955) (lf 117111478853765) (lf 139104127393965) (lf 12483354682)) (node (lf 2214830097) (lf 6510223433) (lf 16980476124) (lf 102266124582956)) (node (lf 102815948431523) (lf 68725987057749) (lf 3195179) (lf 16644694136))) (node (node (lf 9961593105864873607174) (lf 4228341815) (lf 1892455) (lf 3539303)) (node (lf 10805780631) (lf 114912455614661) (lf 7315529777) (lf 16912449543)) (node (lf 3422871587) (lf 51132995625029) (lf 3252619) (lf 12214460470)) (node (lf 4228259887) (lf 139103322218709) (lf 3277117) (lf 138553901154406)))) (node (node (node (lf 1204357) (lf 3288670225) (lf 122610177917086) (lf 3490121)) (node (lf 9731940489) (lf 105015575691422) (lf 1925227) (lf 3539321)) (node (lf 6241361941) (lf 5436448837) (lf 136356019617974) (lf 100066027552796)) (node (lf 30239321546787) (lf 123709622493385) (lf 3293455) (lf 1695939))) (node (node (lf 1613957) (lf 12819292311) (lf 8302034753247350751392) (lf 3359063)) (node (lf 46731190542357) (lf 55530505183301) (lf 8389501029) (lf 3539327)) (node (lf 10805829787) (lf 647239) (lf 1007723) (lf 11274838056)) (node (lf 162730472685576) (lf 104576584825608357357961242) (lf 3359007) (lf 125357748158536))) (node (node (lf 40134926082057) (lf 12752216234) (lf 8634112179769926238370) (lf 3514795)) (node (lf 711652314142883974) (lf 8412670172895966150788) (lf 909419) (lf 1695751)) (node (lf 6509830169) (lf 101553310987325458780586000) (lf 210014909087838) (lf 11543371820)) (node (lf 129205167055019) (lf 68725718556749) (lf 3457327) (lf 125358553464916))) (node (node (lf 1695889) (lf 4228309039) (lf 1612345298024710182) (lf 3375473)) (node (lf 1269787) (lf 8560262138234951729288) (lf 202317522141232) (lf 94568200896536)) (node (lf 11476983971) (lf 1531274456545771588) (lf 3326211) (lf 125356540198966)) (node (lf 7449468967) (lf 139103322218653) (lf 3408193) (lf 7449468967)))) (node (node (node (lf 1335443) (lf 3959873587) (lf 1585320401457348688) (lf 3244363)) (node (lf 14027071633) (lf 175926021586976) (lf 109412288176133265261609002) (lf 3391869)) (node (lf 120957017759898) (lf 7315497029) (lf 3080313) (lf 109961632350236)) (node (lf 56628540153895) (lf 119311307448473) (lf 3178773) (lf 15033983072))) (node (node (lf 319495) (lf 1499305) (lf 9445746396616225063072) (lf 3490135)) (node (lf 10182981046450943836164) (lf 55530236715013) (lf 8389500973) (lf 10470088732)) (node (lf 12819095707) (lf 1695943) (lf 8255135803) (lf 13892911144)) (node (lf 1400875) (lf 999920078253867162) (lf 3309863) (lf 14227767375))) (node (node (lf 1155085) (lf 483373) (lf 195720318328930) (lf 3424613)) (node (lf 13745439023113) (lf 927851487757353094) (lf 7449960551) (lf 15033171975)) (node (lf 123705863954589) (lf 6107603027) (lf 141304224751841) (lf 125355869110316)) (node (lf 11068532859376786292748) (lf 105181121531399715324264476) (lf 3408183) (lf 125359358771296))) (node (node (lf 1695903) (lf 516127) (lf 8781695141208057757862) (lf 3482023)) (node (lf 102814874558611) (lf 12175328519692063703106) (lf 1007667) (lf 13087473688)) (node (lf 1417379) (lf 1531274456545656852) (lf 3482023) (lf 12482797626)) (node (lf 12819226795) (lf 139103053652125) (lf 3522881) (lf 12819226795)))) (node (node (node (lf 1089541) (lf 11289668611578869858322) (lf 1585320401323032608) (lf 3211601)) (node (lf 82814444134824463330082835) (lf 680003) (lf 15772442795) (lf 3506557)) (node (lf 2214846487) (lf 14832738501) (lf 17249018089) (lf 123155772080156)) (node (lf 88859811120685952352403462) (lf 136903761928345) (lf 3326231) (lf 15436636262))) (node (node (lf 1368199) (lf 2039977) (lf 6778806307) (lf 3178845)) (node (lf 1677910035) (lf 97926681079912863791333380) (lf 139104127639781) (lf 11543830572)) (node (lf 2214846493) (lf 53331750395977) (lf 1711436586065690716) (lf 126455112319016)) (node (lf 10994736874783114616866) (lf 53332555816989) (lf 3424553) (lf 15302516836))) (node (node (lf 95118293049477) (lf 1024045) (lf 15906709733) (lf 3359079)) (node (lf 1261025489527685140) (lf 44535120437257) (lf 131407344681134) (lf 15435874311)) (node (lf 725166411895472272) (lf 14295916691) (lf 3162371) (lf 102266795671606)) (node (lf 11879686285) (lf 139103053766869) (lf 3522871) (lf 126459138850916))) (node (node (lf 1140957193) (lf 4228341791) (lf 136904835916005) (lf 3424627)) (node (lf 120409073901723) (lf 1925325) (lf 1666398938913718322) (lf 116558433779736)) (node (lf 15369347241) (lf 120960574963908) (lf 3227913) (lf 13893058618)) (node (lf 8781505959783715651750) (lf 6510338139) (lf 3227973) (lf 8781505959783715651750))))) (node (node (node (node (lf 548899) (lf 26941055115281) (lf 778331) (lf 3342663)) (node (lf 5436088337) (lf 105015844192430) (lf 128108474212521) (lf 3449251)) (node (lf 2214830107) (lf 1925339) (lf 16712130791) (lf 138548666662936)) (node (lf 1876101) (lf 188021991850006) (lf 3211535) (lf 136351925076026))) (node (node (lf 1122437) (lf 1396146124410372118) (lf 141302345441441) (lf 3424597)) (node (lf 46730922074131) (lf 1859779) (lf 7315742765) (lf 3441023)) (node (lf 4228112407) (lf 15906480269) (lf 8389615723) (lf 94569274638376)) (node (lf 26940786663433) (lf 6376104027) (lf 3522841) (lf 13893173320))) (node (node (lf 40134925950981) (lf 8254906427) (lf 15772459235) (lf 3440993)) (node (lf 3691241495) (lf 125908377247941) (lf 1067481769849749676) (lf 1105987)) (node (lf 53328528777233) (lf 53331750363153) (lf 140754468831452) (lf 11543273516)) (node (lf 129204227498147) (lf 53332555767837) (lf 3309867) (lf 16912449615))) (node (node (lf 1187975) (lf 4228341807) (lf 61029808136231) (lf 3359083)) (node (lf 14563877015) (lf 128106595147973) (lf 202317522370640) (lf 16912539772)) (node (lf 1368227) (lf 51132995624981) (lf 3260675) (lf 13893025846)) (node (lf 7449485359) (lf 123709890928797) (lf 3326269) (lf 138555109113976)))) (node (node (node (lf 1597573) (lf 401449) (lf 1843297) (lf 3539273)) (node (lf 10805715085) (lf 516145) (lf 7449976939) (lf 3187075)) (node (lf 85837127537679366701088780) (lf 6241787981) (lf 2039929) (lf 102265050841116)) (node (lf 56627600613411) (lf 136904298930389) (lf 3326223) (lf 14227767363))) (node (node (lf 1105927) (lf 16577454263) (lf 9445746397716005191840) (lf 3408215)) (node (lf 46730922074117) (lf 42336097181701) (lf 7315693645) (lf 10200743943)) (node (lf 10805829783) (lf 778319) (lf 1007707) (lf 13087604776)) (node (lf 1333091880732508168) (lf 14832853203) (lf 3178785) (lf 126457259802696))) (node (node (lf 79790579942186610048679940) (lf 12752216218) (lf 1876069) (lf 3539297)) (node (lf 819742003801809030) (lf 1630279) (lf 7449960495) (lf 1695879)) (node (lf 6509830161) (lf 941365585509941392) (lf 210014909087806) (lf 13892943916)) (node (lf 129205167022243) (lf 51132995575837) (lf 3227955) (lf 126458065109076))) (node (node (lf 1302663) (lf 4228309023) (lf 1612349146650951718) (lf 3408241)) (node (lf 10404368998033204142098) (lf 8560262142083443769480) (lf 202317387923504) (lf 100065759117336)) (node (lf 15235113123) (lf 1531274456545771540) (lf 3350935) (lf 126456051843126)) (node (lf 7449600047) (lf 139103053717709) (lf 3440961) (lf 7449600047)))) (node (node (node (lf 1597587) (lf 3691405347) (lf 1585320401457348640) (lf 3260747)) (node (lf 1204243) (lf 1597507) (lf 16040960235) (lf 3416479)) (node (lf 990879889489084556) (lf 7315628109) (lf 3080313) (lf 10469629980)) (node (lf 56628540137507) (lf 136903762026649) (lf 3227925) (lf 15301640259))) (node (node (lf 581639) (lf 1499289) (lf 1859683) (lf 3539287)) (node (lf 1237015) (lf 55531042086981) (lf 7315497005) (lf 11274616839)) (node (lf 14966579355) (lf 1827023) (lf 2072701) (lf 116559507521576)) (node (lf 25841543503907) (lf 1810525) (lf 3326247) (lf 14228774996))) (node (node (lf 9887797112474236461060) (lf 483357) (lf 195719848542276) (lf 3457381)) (node (lf 18143619768329) (lf 1035941177349128326) (lf 7449960495) (lf 15033491552)) (node (lf 88521223381137) (lf 5704933395) (lf 17249042680) (lf 126455380754476)) (node (lf 11611234445) (lf 123709890978005) (lf 3424567) (lf 126458870415456))) (node (node (lf 1695919) (lf 34638576148527) (lf 9076843046387410583718) (lf 3539313)) (node (lf 120407060603027) (lf 1695949) (lf 811091) (lf 109961363914776)) (node (lf 1876131) (lf 990910679573217476) (lf 3514795) (lf 13087752250)) (node (lf 16040452267) (lf 9298167940976811344076) (lf 3547567) (lf 16040452267)))) (node (node (node (lf 872488965) (lf 1499191) (lf 141302345490653) (lf 3244369)) (node (lf 10403111059) (lf 811075) (lf 1071986469458690218) (lf 3539325)) (node (lf 4228128799) (lf 15906480325) (lf 17249018073) (lf 125354795368476)) (node (lf 127005875298467) (lf 1117015867454554312) (lf 3375385) (lf 16643981379))) (node (node (lf 1630343) (lf 2039961) (lf 7181492323) (lf 3277149)) (node (lf 30238650343447) (lf 117111747322053) (lf 139104127639725) (lf 12214255623)) (node (lf 2214846489) (lf 5436448841) (lf 141304224653533) (lf 136350717116456)) (node (lf 10994736881380318601250) (lf 68725718605909) (lf 3457321) (lf 15435874383))) (node (node (lf 112710479093893) (lf 1024029) (lf 15638241477) (lf 3424615)) (node (lf 1261021641035644936) (lf 1477220814650114056) (lf 7449976913) (lf 15436144742)) (node (lf 1008894837821472912) (lf 14698569875) (lf 3187075) (lf 12214362166)) (node (lf 15906218125) (lf 121510733455517) (lf 3359035) (lf 136354743648356))) (node (node (lf 5435957261) (lf 4228309039) (lf 128108608659657) (lf 3252619)) (node (lf 120409073868947) (lf 1794255) (lf 2023651) (lf 123155503644696)) (node (lf 1384581) (lf 120960776315076) (lf 3326217) (lf 116560715481146)) (node (lf 3288719401) (lf 6510338139) (lf 3293509) (lf 3288719401))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288703017) (lf 6376087583) (lf 3424585)) (node (lf 5436219409) (lf 105015844192414) (lf 1117020816129425576) (lf 3473785)) (node (lf 2214830101) (lf 1053962173398220994) (lf 16712130743) (lf 92369446043676)) (node (lf 1026915284316078212) (lf 188022797156374) (lf 3244303) (lf 138550948364346))) (node (node (lf 1155205) (lf 1396149973036613654) (lf 141302345375905) (lf 3473749)) (node (lf 46731190509587) (lf 1613893) (lf 68726792478821) (lf 3473791)) (node (lf 6375596055) (lf 1695823) (lf 8389615707) (lf 100066832859176)) (node (lf 1333091880732508168) (lf 6241869851) (lf 3277083) (lf 116561655005256))) (node (node (lf 22541666230281) (lf 94905178124557991190806554) (lf 15772475619) (lf 3473761)) (node (lf 84022336846697872777953286) (lf 125908377182341) (lf 1957999) (lf 1597575)) (node (lf 6509830173) (lf 5436416017) (lf 8255299679) (lf 13087637548)) (node (lf 129205167038635) (lf 53332555702301) (lf 3391789) (lf 16913129596))) (node (node (lf 1302673) (lf 4228341791) (lf 1612349146651181126) (lf 3391851)) (node (lf 14563942553) (lf 8560262142083443769540) (lf 202317522370608) (lf 85772107743256)) (node (lf 1400995) (lf 46734814781461) (lf 3285391) (lf 116560447045686)) (node (lf 3154468903) (lf 139103322218701) (lf 3350935) (lf 3154468903)))) (node (node (node (lf 1204359) (lf 3288670225) (lf 53332690051153) (lf 3162443)) (node (lf 14026940557) (lf 516129) (lf 7315742819) (lf 3219847)) (node (lf 121506840682651) (lf 7315529805) (lf 3080313) (lf 10469531676)) (node (lf 30239724216359) (lf 123709622493337) (lf 3375377) (lf 14228676692))) (node (node (lf 73735) (lf 16577388695) (lf 9445746397716005126304) (lf 3424599)) (node (lf 46731190509573) (lf 55531042054213) (lf 7315693613) (lf 10201653272)) (node (lf 12819112095) (lf 909391) (lf 1007675) (lf 109962437656616)) (node (lf 162730942472200) (lf 14832853147) (lf 3211559) (lf 136352864600136))) (node (node (lf 79791760605864921497911300) (lf 12550750362) (lf 59930162520133) (lf 3375461)) (node (lf 1253401) (lf 6912811079) (lf 909415) (lf 14227767303)) (node (lf 87046200935750735069642768) (lf 1728595) (lf 210014908956734) (lf 116559775957036)) (node (lf 1053937981860438178) (lf 105180088500219139439820828) (lf 3309875) (lf 136353669906516))) (node (node (lf 1433735) (lf 516151) (lf 9076870068535266394310) (lf 3441009)) (node (lf 87421711769747) (lf 8560262142083443753096) (lf 1007715) (lf 102264782405656)) (node (lf 1384611) (lf 1531270608053633044) (lf 3416479) (lf 136351656640566)) (node (lf 91277957943850287122169894) (lf 121510330736797) (lf 3473729) (lf 91277957943850287122169894)))) (node (node (node (lf 1597603) (lf 3691405331) (lf 12986944728738600452128) (lf 3342667)) (node (lf 1543675923) (lf 565315) (lf 15906726059) (lf 3441021)) (node (lf 120956816408716) (lf 14027432133) (lf 3080313) (lf 13892812828)) (node (lf 56628540203047) (lf 136904298930377) (lf 3277077) (lf 15302418532))) (node (node (lf 1122439) (lf 2039991) (lf 6913040483) (lf 3359067)) (node (lf 17044108140563) (lf 55531042021381) (lf 68726792429645) (lf 11275395112)) (node (lf 12819095703) (lf 1958095) (lf 8389615709) (lf 123156577386536)) (node (lf 58827831861283) (lf 53332555817045) (lf 3375401) (lf 15033172047))) (node (node (lf 95118293082253) (lf 1024059) (lf 1603340847750594628) (lf 3506533)) (node (lf 18143619751945) (lf 1646665) (lf 7449927727) (lf 15301640199)) (node (lf 123705863938201) (lf 745555) (lf 17249042656) (lf 136350985551916)) (node (lf 15906218155) (lf 139103322218715) (lf 3473719) (lf 136354475212896))) (node (node (lf 927837191354318982) (lf 4228341815) (lf 9076870068535266164902) (lf 3359091)) (node (lf 120409073885339) (lf 1679555) (lf 811059) (lf 10201194520)) (node (lf 1417385) (lf 120960776315090) (lf 3547567) (lf 109963645616186)) (node (lf 16040452263) (lf 8265136760400524181660) (lf 3178821) (lf 16040452263)))) (node (node (node (lf 4630585349) (lf 30239992635415) (lf 141302345490593) (lf 3342673)) (node (lf 14161240211) (lf 1614019) (lf 1941613) (lf 3359103)) (node (lf 6375612447) (lf 13758931085) (lf 16712016089) (lf 126454307012636)) (node (lf 127005875364007) (lf 1117012018828214424) (lf 3424537) (lf 16644595832))) (node (node (lf 1122313) (lf 136351657033880) (lf 6913024035) (lf 3318163)) (node (lf 2080579607) (lf 125907840344261) (lf 139104127590605) (lf 12214919222)) (node (lf 6509830175) (lf 6510223437) (lf 17181941996) (lf 138549740404776)) (node (lf 102816082665643) (lf 51133398294557) (lf 3506473) (lf 15436734566))) (node (node (lf 112711552966797) (lf 1423205655862673436) (lf 15906676933) (lf 3457383)) (node (lf 1261025489527685128) (lf 1477224663142154248) (lf 7449976881) (lf 16643981319)) (node (lf 1335331) (lf 981901281160872082) (lf 3195139) (lf 13087719478)) (node (lf 1433647) (lf 139103053766813) (lf 3391803) (lf 138553766936676))) (node (node (lf 2214731785) (lf 4228309023) (lf 128108608659625) (lf 3375481)) (node (lf 981871590655615122) (lf 1925327) (lf 2023635) (lf 125354526933016)) (node (lf 1876137) (lf 6375923735) (lf 3178765) (lf 123157785346106)) (node (lf 3288719401) (lf 794719) (lf 3211591) (lf 3288719401))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x161e33e85868b6319f42d845998cfa16622cac67d0b29180633e86008bf31a3c308455f8d1e157a2fac68f0bf1178634785e08b071a342c145c18bea17022e4c5f50b9113ee34284fa8c0f1a1430345918d2a16422c7c6950b1d177e34a85de8b17192c2c5409b8c96026a304c64b0c65173e325860a83df19cc0f745cd8ce619c22e5c6730cbd16ae339860889271a8424943ab8d420eaa094c6a1025113ee33d84fa8b2319e427d44938cca124a2c7c66709250eae31b83aa8b1718e41d5421b8b9e086a2c3c5cd043507be2e581ee825316ac094409b8b22026a044c58f0111018e2c580628b07160c03145698b0e018a003c569000d15962b280068ad715ac003489988862402445c031118910f614e843c90b70cdc44c484f90b6213a407c02f101d217e109888a833700cc0cd40c78062031a0ccc03303310aee14b82ba85730a5c15c404f805e013a026c02f00990b4601a82d086970ca41a542a18542217a028c03700a10d36198834c819700e406540cd807203320d0c03b03410d7e151835e85930a7c16444db866e136a225c2a50895102e19a840a85ab0a8416a42d385420b4a482c4cf111d240e1a880c1070516262c480628abf157c00349018a12140a3fdc3c30ff523fe343880308b1177635085dc8cef1a8433b42878386092a142c28700e20a1247ec82b0cfd236e3bd88da91f7140424e48f9838e092a47bc5230ff7144c3fd853a91eb03fc12648f38812101441b48f186ce0daa2d6c5ad00c50b6620982d9070116b62c1868d0b591fde35087f691df0cd419884308b1319a42c448ed86fe11aa475c3af049923a61ff877e85970a7c165484386a2210c289436789ea0d9c22a48e786a20db2472c4c70a990c6618d831905cd238e28783850c5619fa470c3510709237e1a184ec91bb110c23748db8d8601da1fdc0f302250d5e1ab83fb0701236634b853a91af148c2a748d580ae055408c455b8d1a156c00345fb8cfa17ea341c6830d0a19ba469c47d08dd15ee33e857a9087210c1b5462f882a15c62b8862e875b044c08883ad06460fd230bc8090b6d0bce30b82f284a3073c12848d1886e229c4608452919f127c2a148cd87ca232e1c5837c909b0d0c28b884d0d0510fe322841a887b10f421f87fc91930f0c1b648c789e20db2462c0bd0172158a2d2c0c10445167e342859e8aef15dc2d245858b0a018a461c2cf086e119a433c4810a4116f643385bc8ae715cc2de480580c6186434685828ca30d4428a884306d916ee34285ba8b4720c420d45758b4606b42ba85be8c4706bc14988050b7515be2b786228c27184c17946238c46194445d45a18b7a19cc2d048c190a616e245fc2af08b122f60a580da9177115427a836e91730abc42448b7855e0dca45ac04b01c1185631e856785e6159c30a4275831e09d411048b38096145c45780dc9163145c06d88af8d1222b632585a2915720142cf48a983260882453c193035122861ed88a0914b0f8c1c6837c8c571a8431548a3875e03fa450c35906f5183e22284608abb157430782f2913f133c1ff8550913b10dc229489b84220d242764899892a136c0fc81f50495225e13784cf0fe92256040807f0525224e246849108a122461a88382911f10dc234488d89e6153a312c6850c49222e13b8222910321d403b81bf110122261608460910f133c272488584b6220e0bb86ea90ab215427646118c220bca440c281049521fe129878690fb1f6443dc25b0ea121e62ac854090ef0a2c126487581e20a0c126487387fe153a435c24d049e04bc435487187fe1062437c25b0e7d21b62808376907320ac348465b9072196a435c1f300ed21a622184608b531a542d4456f8ade1a0428946038cd2180a433c5730d0d219612c875090c72174430c7f90a21217e28282d490bb10dc22a485b853e0a8417546558caa19cc31348598cda13b23fcc7f90ca1215e276845910ab19b4429c6950ca121461ac8376909f0bb417583170595213620d85718ae21912425c50106f121261a8836e908f15c43418510901b0a4c2f9c80d0be5171e34a85c6908b130429f45c38d1e170a421c7ff0d011e3e3c7801887370e6c1c987ce90831b443da8076907f0d6c05046538d0a194a3bac7750d86006241ec82b0c8120ee40385b690731a8433545d18ba21a842ce44c9899220de03182f30b0a1a3c308483587ca0dda419c3f10a8120c62f886498c961922417c6930cd9204e415866a8d3f204c34f465d8d0a19722edc5770bb520b61e28147082920ae350869e9053083414948278cba1a1435248258d0a1a0a411c49f041a208626784e6903f0ffc20a481d87e2150a40dc6a50bab1a142ea48198d4a205e342862e902b052c14948138d4217a2408c35b06ed19de33b84fa901f018c02785830d1a15e22c6c3b50a7515b6031856d0b190f261e48414901b14542bb868a8d271a54349480b900e19fa404c6a10cb5201e35085d0900b1a142f64563800e018c2af868f0b09158600385630ac1200e3398654900315dc2f947ff8d2a188a3fec00705e6158433e86128ff71a4c3fcc6950d011fde2e8822282a705640a9807686070c0c00c47f583261fce23487f189ee08823f7c0c1070909b6062840104da1fb61c184f904450f1e19f83c708350eee1dd83fb08291fae16083748fd31e143f3c2530ead) (ReplayFast.packedGroup 6 0x15742b585f7043219f415d426584ca0a4a4c6c329065a10624c5c33f078213b41898372931301040d7497b8a5e144c33f868b0d0220ac40085770ffe251c13d898504d2153c2a6897f12f225ea2b3c36d06220dba1e8c5670c7a0f4231dc9790b0618ec1a8884906da0c441e8497b8a5e25ea4c3c10906d9261614d829706dd25ce28986810ffe19fc4b6868b0aee251c2c289730abe02ec4594983808e26060a480e084f714bc4b8827b01b525fe1058149052525f609e812701b525ee4b78279099616142fc8651062221224bcc353074a0db24bbc40d0ab125d61a983b707fa0eaa13dc52f024e09ea4b9c5830b0a17dc2af835506da0dbc18882ba92e3047408f854e92df0cbc196854a92db0a6c14e867692d308644b4496b8a5e100c13d496988760d9c33b492789da139c19f892684f314bc13c896789a215324b1c95912c622ea4b2c95908b2258e15a85f887530ea439489630e7d04d609a840a92bf1ccc4af496384aa258638382530e4a04640ee8542917b217c2e888bc89f713ec352495f801a005c00a86108cc709a449943a98752198c3f2878f846e1dc2331c6630f1d2576267854a92b71064270855092b312844abc43908a525561a983b706d9254e27584110aa11f9e26584a109cd09ee13d854e857f0afc23e84608f1f1e143f3878512321e3a4a8c453035210d40c48470929f204c27349199232150a4a6c4bb0a8519c60068670929720ac49e4949831202d4118475f801a1d7a4a3c031005e03724a2c4c708dd250e2f4882b0aa1250613882730ad124fe2608542926315ac30f466392621502158c4cf059e0d4430686350cc60b7c16e8381070a119c19e82b1080a02ec21e493d8a5e09a4439493b8296050438d49398eca005c00680150c7d24c61d48931126f08dc3ad49358c561672498c3a9125208dc49849338a5e2492498c20d0aa61da40a5852f04d20a4c2f4882b10e524be1538454925b152c495c8190701215e10384af0686215a217c339085d24a611b86ec924f132c2fc4925899e1532491c5690c020b42303c6070cdd248615788ba8f1700343c5491f867213b2396c48108e11716006872c8377018c2c485c50b4e06ec0768246923b0ff420188369237012c0d74919898612f43e181730232044c02d872d01ea192a48ac0e101b6011c445490d801a2432483c35506d90ea61d4821d047d0ea648387870752240612987588bbf12bc45f43a98bbe1f441d4826304261c1448a85a50e0a1f442ec860912021f641cb890307f210bc08c805700be0d32480c8070bd2098c4808704922b0ea413182130e0a16942ea86a504c614bc48a854f0fb20fe421645df84aa1c8a1d4c51d03a21c1446285d50d4a201c2f485d90c12175c2d585730ba6177c13187050f8a1e84371852f0a9a153c1fc89150fb210ac19c820d09a2133c2658293027a0524031856d0b8a18141d482f306a203041c282d100960aa417049158baa1a94131890b8a5e21ca483c907122a1bbc2a085530efe052c137820d1215245648a86fb0a8214bc2a986fd04c624642ea86a510e52466106852f0aa61bf437b86ad0de2098c10988a910be08840c7818b12321aac35488010b9e1824149814d027e15b42b4860506a2030c1ff856107020b441a1804505620b8248cc55310e61bf248ac5410aa6098c10981d10b4a098c2e985d70bb2201c2ea85df0ae616ac30485e90d4a2454131852f0a9a153c480832f0a5e098c3698791041a134426784cb052604f40a480630ada171430283a905e60d44060838505a2012c154833d05c10ea610983a9048e06ec48bc18b0351245648087c892270cfc41b49118a0a219a487c2530dd5243600a80170c15241e48386eb04a61bba483c5410aa6241c3a1877f0406052c137890b852617a4403882b0b4a23a4446490784c6241c2f48909900e2312483c2530ea224060a58828918b098c460c2130b491e8e025820d117e1e7e46081ae8f370c94262479784a61d3a3c9c2770426217c38882208f1f0954390478b802e00543ba475f802e005431b4671802e19c23a3c2550e0d1c460c787108e5b005c00a864a8e23062c445443f8b3e10fa379c20709d91b4610484ec8d9b1b3438482530e191b3612a82590e851b1e398872b0ac51aee3c887b70da6158a359c8f900291a86079824c8d2b1114281468f863e0dea346c321063a0dea342c673049919f621d86768cf712ac39c40c986b6032407c80a08cf30ebc127447388e613f423b467381fa0c020e1c7b50386071c0068671802a199a334c29f06f5006636a80188ccb1b94332465f8d5e197a325c6e10c9518fe35f863e8ccf1b443c746398dba18e231bc6b30c6d18ce36c86328c231adc308460b8d76182a183c6cd060d0a56362829485430ccc15042d586660b52169c33305a5179e36685e685a30cac14c82d0860f1b1c1834017802e0c1a006c00d060d005600a830680331e4c00c46658f46006232fc6f30031192e3cf80188c7f1d7c00c46398f36006231bc711003118ce3cb80188c231cb400c460b8e8e00622f3c78b00310c061808018852b0a5400c42a38546006217bc2f700310a7e14f8018854b0a9400c456b8bce15aa2f2c5e70bc916d62f385b48b37179c2cd45818bce16022bec5e70af9018e31f8062800f18fc00345fd8c7e17f22b2c6690ac9)) (q (ReplayFast.packedGroup 6 0x132c41b49dd93ba190a063c097018d2516492854d128a1e0a461c4cf1185285646b8819070d0676284819d0461284e1a184188c8f191c49bc9370efe23a411d8729041a1b043b9877904de28342ea881713e62782508c92509de119a507c4e1122614ac2a64a0d8bda191433786a505261544439813f029a1344265852d106e249c4898315082527b62ec85d50c121a944f64a0b8b0615fc02a4a099002082414944e98526271427449fd8a5627f2503c3510701281629689b2940709c410082929403026406341b98e2206e24ffc4cf124a1544295891c93fb14b441b49fb8a5a21ca4fcc5850bc2097a4fbc4470a0527d61ed837692270d2448949f3818227c62d284f907051e7e3cf845293df13d422b49ed870613c4439469f8d3e20524f5c23b0e5120c6418829293d30a4c34f889e93cf0d0c27549e5895e139a4f1c3db0a81278611e86ee90cf14141c8886686430c842a049df876a15024eec7ff06d9276e21b88210cda214c22949d989da19d44ebc5c11395198623386610cba1824352838109e226ca4eac35106da0e043ff862c93a30fac2a0464793a2191a4e9c26f126d27464e8877b07ce0fac1eb878b097a1b324e8c5530a7d273e1c1893501b527361f186478aa615022d0c1af0b42037a2d5c5ab0c8d272e106891a93930dec4e3c45f0a8527162e685ee9387201c11049c183e227024d5c5a51356240a4e0c16b039d195e4e08657138618a42bb89ac938702ac49049c1915a26b24dfc8071012225a300c6010c2526f62e585d68153010405480e092af13cc2a644a98952255a4ddc0bf0176158a4dcc215042e157a4dbc3f91056148c137854e936b173427649b387fe152a4d8c50508ea11bc0fbc1f7034126be22884f506d526b60558141116926ae30485d8926719244994981830a182a303c3290656264c30382de92670f0c1a883ff11920e0c0688414912709dc109890b10361692293c21304ee22a440d89328a4b015c08c40b7930209ec12d87430dde1df428b86870b9a1a0442987ff0ef21dcc360820d112613b405b84f10a6e1494293836d06d60294056830b03060bcc3c087110ad502de4c086ef0efa145c34086930ef21dcc360827b12c214ec1e183bd016e060c3c049a991fa153a10cc219087616424d2c1eb03ca06a24c5c43908a109d6109827483ff07fc4d2498184ae09ea4b9c613087615824b4c6b10e1e20da4b1c0bd01b5224e44984ab0f01224e12d81830e8513362848449033a11c205bc5170d0e173410684e70d02214c34585c113121c4405b80a506d215ac44982f2816f145c34088530e221a2c2e0820d13121a1c2e684e709da1ffc2bb8983117202dc1a588b10c36187c09e85f9099a15b230ac8530ffe0adc45d43cf8c2a0f3a4b0c3cb096214ea4aac329065a104a4a4c29b052e0daa48bc9890575240630c834a8e970ca419784e48e2310ec22940b789da139c1a5861d0c3618642b085f9016e13342c14533928e261441b43a98e961ae43a2883684f703d439483a904f6150439f427b8e6a1ba439f827b0156258213dc5170d021ffc3458577100219fc41586b50e621434297827904d209ec12a85590a9e103431d8895130114c648b89890ac1099e11087110445090e0c7822081eb0ea407a82430fa109960a48568848b252406f42438e0a1e1c13385170d161a0442988010cfe20ac3e287a10dc6090c05280ad048a1f7c13c826912fe14c2122c1831201090e382878704aa099c28b86810ffe1a2c2bb867f10561f143d086e3130614bc13c82690a66145c34585771306083413386870b9a1a0442987ff100219fc4c5814b04ca25544c780e106a2090c2b68585048a010433b82f312c611044b9427b8d1615dc33f882b04f514ce31d854e84cb052c13245318ada15a42b0843b12d211542988533056a0bca4d3c047033606b24d2c4cd09cd25264a481ac92cb25644b284ad0bf1268605280b71161201627384ed03d61e5e402834a81eb0ea407a86fb0a821df42a189a10f9613043cb49a1893e1ecc36789a08ce31ed433849a18a2219fc41582790d0e173434088530d161704400850d04d208342ac880d12fe13b4206813d0b06186448d845906160d2a07ac0f50a8125ee10281ae921f011c0d740f58752243c07a427f84fe09f42c240f58dde144c34585c10b9220044bd80ab014a02b438681190226014c01380f483d315844a040f58e1a1de43b986c10ef6083448d81a9134206bc3bb81e904e6011c2c285e10abe097c0af8161031a07440c3877503a603d43c1497b8a261a2c2bb89830d0e173434087ff0cfe20ac3bc87730d8214341068559081a25ec4c7813d0282233c27684e71322132c26885850c7617e4296854e92f7144c345857713061a1c2e686810ffe17043bc86c1119e09c410684ed132209cc106856d0c3e246c1a5490f92f6243a493c4ed124e0d242c2490f84aa243c373499f92f20db41e8c56707a1243e2a1811903ba243a4bdc3a912f6144c34585c1133d268e3a881830fa526860d780d7052503d607a894d093e110c15f8014933f09a4106898f133b035c0d7499b809606aa4b6c96d04261d724ccc3b70829265e206850d0ab12656018802f01bd25ee4bd83a893270ca419784ea84cf099c09e898e93230c341858372931f083440642a585460a94281467d85e6) (q (ReplayFast.packedGroup 6 0xda448a480b90161442543c3f307be005a542c55313a121561a18854950712bc10488209503049406d4a7f8e761cf4267851314fb1a0c2734a7b8a261f8253cc139023129de25589da94eb04e41494a73856e2872538c4d10b110bbe1cb848105dd1cb6282872c8fdf0d443f74a6f85ca11e24a9c35f0a0524062f6866f12a60a4a2aec55d120117de00f82db0bed29b63ee84ab0fc92186430889c94d7083439b4a698a4621ca4f4c20d13d1227e415889e942b1cdc397873f0e4e1cec37483ff059e030450a4a678e6e1cbc518873a86430c8429f4a658226045c046806084ef09dc1104a6387b60fb449c4615815a1852483c0a5120d137629683fd09b929864a68543097e24e22dec5170b7a246a42bc2af10ad297e15787f8822b03dc08a41ed8a9e07b42a54a5d81ee093252dc497049529660ab83fa94af105420c84cb0772244a52ac26f0ed516b61ff883c829f16b40a74a53841a012c14985ed0b3e294606080de949f09bc3b84a4d90fe1d62525c17303021992524c88d1151174606f85d1044d196632c8454948f03dc08b43b381ee0eca507c329141d20160198804933f26144cf4685801e1a12520c333066e11ca506c3ff141919f614b867c900b264c402463b865a18ea4cfc32d133d285e0178a4085670a5c15949bb865e285a489c32912250e26019838892eb00c44dd48f3865a23ca48ec32d123917de14b85f692d31c544b440f5834603d2363c6b50d8d24362968974857f110c15f478b8e9a24323c2c77b0f1517163e185c485ab00f416a44fd85421e120fcc4fd03e607e424e4a45841a06a2520c0471481290e06e8983148301044a24a3f838e093a51ec4bd0a7d22ae45580da844b064c1124a3b8bda0a4a51cc317069928de0b381ce936f0ffc4d5468581fa004c00583050d0a26dc127460f919e139a242c2c1090a183a51ac4bb0a7d0b4e01e82d294671924509458d8d261632518c4cf09e928be164837a945b0d1420c47fd81e6045a159c2ab05661ff2515c3ff10e628a62788380944f05bc0be82a286370de41bb831b0591196e32d84e682630274098482f89560f0c273882f0a75288613884d70a9924b60a383c51259287e29184ab143d137620984dd136527ae153884893c3098441e44fb8a5e24f410984fa93bb08243a749bd84121d4a4dbc1f3039d26a624b81ce84ff09fc2c284030a9d24b64ee8414826304c4065475f87260df2330c7170ebd13d616783ff0cc213bc27a892c92e7144c13789a891d31f0c25d84bf0b890a9600b8015001a0c1c15247f993de0dba361c4f70c5b18b428a4647887225ca318c1a90b7a14522fbc55b0bee0ae2316c7f908a518360898111064601822b1c0810a43020c2764477810601fc20c446b87320e2c05b441d89e61692150c2a113d50e260c7818b0ac5089606082cf07120e1427c84f5044a26f423543898c6a18c42ed85cb044a13dc23542a1846e1d6c13782a10efa11dc16689e1046e1d6c32387870d821dcc3bc83890a46030447082270c6a18b440b818f10021a4c352897f12c2153446b84cb11e50e2632387870a460a843be89e10d821dcc3bc85d3100e175434985e90d4a25844bf854d11ae132c26888f28543107411b89e10d8611dc150860d0eee0e444db875b0c8e1e1c291838905aa23a4060820d0a42089c0c48a210bd220ac2a684c704ba11c438685011069288611b875b13c2030432387870c1a1ddc23b8391083a0e24474820d0a42089c0c785a508121b043b9877912fe096c2c2825d0e8626e4386801b02e61dd41ad88348a43201c2f4829304ba04e438683e508560b8c1be4389846e1d6c32387870a4611dc16689e10a9e1aac35485db0c1203042d284f90711107611b847713c20b343ad86470f0e0fe420e834f01820e2440b85230d4a153a20ec6c308ee0a843068777072226dc290841d1441289635586a70bb6172c44b441d883a0dda511c14b078610524a2c9b90b0911de11b875b13c203044db86470f0e148c106881b0f0614144a28227031211d423b8443098e1e04255894e928b08dc4f086470f0e148c4db860d0eee1d6c51080c110361e0c28283970d821dcc3bc85d3100e175434985e90d4a25fc2a688d7128a097426584d10a021c34479883512c21df240dc19310362492510c6470f0e148c11b875b13c203043bf88e913e321cc35586a90bb618244f8460d841a18324e9c14b10e6037c2bb86aa926f13e41c2483d8a9e20f420a481b9036089a306c2370eb609bc4e9877d0c1a0e3449b460d936e278402589d30efa08dc3ad8a2103261e0c28281890c8e1e1c29189d70c1a1aac2a684c708ee11c416682dd10970a9c4254a2193c208dc3ad80c11075274e4db89d31441253e4a7854c944308dc3ad86470f0e148c4f0804b05ae1b0c06082d3107606240c987830a0a11d423b84350886131c3c0854d09560abc351885308a120ee0d6883b044d26fe05280ad0abd26de11b875b04de27844df878309021ddc4e589bf0f060834323878708f61e0425589e1046e1d6c2db85bb0bda19bc149881509da04e43bf83390a36147c4db8430937f08dc3ad819313c208345108777009606b44df85b69443083411b875b0c8e1e1c24187810956234250fc925099e253a50ec4ab08b1286e1da8376887f10fc0704a1984e209cc41b4a1789a2) (ReplayFast.packedGroup 6 0x114432a8370912f0fc41be46958d2a1ed2447c20d13cd1f1e3e385429103130c1f9854290d7003c0048638901f130c0e747c787be0fcc49c47c387be0fcc2e247bf87da1ee23ddc113022e04b4046815c8f730054006801700311ed616382c5060e1e9600a8017053d1e26161837c8ef71f241f587188ecb150425e874d87be19c2399c12501bd1be615386f88e2f05940d046f9876a0df2003c007150d0a9600382a4801b001c0064015800e0052359c0070d65005e00380168d97001c43545e7800e220203bc00700ed054e00381528a6f15644ef44db87b60fb42e2447f897e150a0fac1f509b511ae2a083e707ae28f42e2439f950a1c62198c7710ece0fc438543278f9e1c841f887e485ff1054186841880e70fc41ed83ed0cc1001e00387c300e6144a17ec3ff13d907fe0ff841485eb271414940078476001a0ffc3b50a8501ce17e83270eca01cc3bd867f100e098c10980070b4a0e7a039c32706621f1c003854302ee01ca03ac01f101d01ce24f82f50d0e173417f84c50e9a082403a807305fe0a2c12589c103fe20843df41ff83fe001a193c233000d0bf6193877b05fa094c3a643278d162004193820906621f1c00381d1152a098414982590e2e0fac3dc814b073f08e437c43638ab214fa1a0c55910650cd601582c88663096c193c74d05fb05dc003c0070e6507fe23f8a4080d70d042764007866a001c198806b0f861444340869310a607fc3dd84ab0a76086e277845283ff0cc40c1839e800f0cc403587c30a221a1c2e6868110a61a2c2bb8095001611ac3c486cb064e0bf417f82f5076a14dc29c85e70cc22994089818302721eec38887850f6a0f0c1de83cb14e61ee4003856102ae184c37c81ff131610e412b8a8906c6086c2c8478586b60dec32ec2a708b1179e12e833088d70cc423582ff05fa0bd42f3878501e60cd6198825b0669179e12b833088d70bd417e82ff04ba19821cfc25b0e990cd62f3874c8667127c0e943318f8e0bf403a82ff05ea223c3b2833104c209a43c2824b146e01ac3e1820d112e098417f82fd05ea09a43c28333019e145c34385cd066a1ed403587c30a2e1a043ff82fd05fe0bd41cf83b507d6239c0558660873f0bfc17e82f504d21e14130824b066f075c2a143358496093403a82ff07c6150c098849f09ce133c3df819d03ae073a199c2350df10cc63e3888f0eca225c03587c3041a0bf417f8331066a0bd4235865d0df2263c09c81410cc20fac215833706661ed219bc06b0f86145c34585c10716246c3d24333866a0cc403587c3111e1d943e3846b0cba1be44c78139112e0bd417e82ff028219841f5842b0a2e1a1c2e68337041a0ccc1b0839f11a21eec2a1849f09ce133c3df85090886234a468c06b0f861f1c4478765112e0bd417e82ff08d6197437c898f028219841f58149027a233c03587c30a2e1a0430a86870b9a214c3ff867f0c561f1c44b840d041a1e24365832709ce1c4426889750b0a22444df863a8cbb01ac3e18337112e068c1998517131e19fc340880910a62a5c468838f07321ed43d288ef127e1eec24488c3055e1efc284846f086a19742284987820e261a468c13900d61f0c17e82ff06620cd417a842b076a0fac1f1866111a21ed2235c77b0f8e223c3b2889700d61f0c0d182fd05fe0cc419a82f50a2e263c34581390b82095433083eb085611ac3d2823513961be244bc06b0f86083428b8897104a1ee43c486cb064e283244bc06b05fa0bfc17a82610ab209a43c2824b0a7e075c54a488f8f8e225c44787b891bb051c4c7489784de0874035820d03460cc419a88dd0d1620041498139112e1ed41f1842b071e08fa44bc26f11ba19fc403820d0d16200414981391012225c3df85c1043a0cc419a88ef08562a2c1cc806b041a068c0d481891482150c22d8488951701ac529c1a3047d23be03587c305fa0bfc17a83b507d6234433048dd80d6144c3e148d1820e1942447c06b0f861444412820d0f121b2c193826f1419197624f84ab0a861f1a293c7110335056e0ba818506b60a8a035c15b0e9a01ac12d87c680d708dc03588dd0f7e056c286807500e61d941458527152a13f2035c06b0aa61ee40ad874d041a14340d187bb095e08dc3b2826f11a21efc54584810f4a0d0c276866b0cea20ac400893d102a13f454b86f882b708dc0ad443186a20ffc496415b80d6056c3e385530f7208343b2826f08621efc0c984cf03061eec447865d0d4a2402218c06b0346146c545415b830601ac11b8765041a068c3dd84ab0a362a2c46887be80d708dc3b2826f041a01ac3dc83ff153501ae11b876504de0bd417e82ff08621984039806b047a1be40ad814111de0e5c52987a4886308dc21887b9041a1d941ff826f1537147c11e86f88a3f20542f488070c5627ca218c23d0df208dc3b281a308620e5c28f87a5151608943df4431818209bc1068789064e0cc419a8431085204e41f282930f6a17a42f688070c56167c11385a51206037c0c78409142d05ae0b581a0938b27142754a99921a19bc49348dd88f6237254ac07505fe2a5254bc07500e60bfc11a828b152b28dc1254a93829a15b2548c1d5049d2a3e0c9822684ef084c13b45e782e606042f34a8d855e23fe47f851495170ccc03a83370a0a11bc52084490341237619983370a0a2372544c789064e)))) (q (q (ReplayFast.packedGroup 6 0xf140a383ff06a220b441e86410c9a13cc403862b100224b41368293015e082c5754765818e2b94137839d05ae1d9438c8af7828e2bd6137898e95e700c4019822687ef0fdc2ac832095cb08d43b787670e16144c344864907fe20b2301c1830e81031e0638ae50fb2096c3a880e70c05252e10284a9106d031e0638395046a2b944a58a318e4e1cf439f83ff1461252e1ca894b070e1f9412d875704ae13f41ca818101ce2a42573c25709f90e1e1ff826f0a2619fc412862b10562a6c1c38a6915cd252e1ca876f0ee2144c33f894b10561d6c534826115e31a8412d874102e6060431f4ad382ea2b4a573c7c50b312b960638395068100a601482c88923141423d849095c71c9c137873d0e6a0b5c56d8a94955f02d43f64a4990ae1d5a518c52312e5280612b877c93db1b3c3c687b315ca1f3a4eac9ed10f1165e291896113751596097828a816315942cb80b0913f0c2c1b54765913e2a52063c23d018e1f24073839d0eca1f6412d87510c07095c3bf818102e6180c00c4765819e08d43b487370fae0d8c3e9820d0ab21d924d8c2b510860c5618a845883fb144c33f882b100e09bc11081fd11190d8e43c83f307be0d8a246c0f7155d07f6289868110a61a2c2e0867f1056201c13782210fe206a427986c308aa082c0fe854d091a0ad447941f788ea11bc0b281f686c70d8c3dc48ed810a053a3b2c5130d0e17343f3826f0cfe181416b81030d16200434087ff0b82201c36987910a8214fc1da849f035206bc42186c3031e225415a88f313a9181640488070326292454787f111d9031e11e80c68b3714fc26187648923110c4d8816508e90e6e3b68a310ec1031e0638463046a0e6c39387350e7a09bc54a82d707390e6e0638463046a033c1ff839d05ae0e6c137827304e21dbc35e875d0ec61d9c1a885130cfe1a24315864911222a8416889230bfe18140a6859b09210e6e1ce80c701ce2b9c1cd823515ce1dbc36f879d0f820b5c2318103019e2b8c3ee821f03022a4427e821314012a460b986030c9528061a883ff127a13ec35586a30d5210e43ff860915420b442ed89d50bfe0f04500460381e62a44088421f8fba1dbc36f879d08c61d5c301818702ce087c577c25309f9087e3ab820304b61f943b786df0f3a1f041ff8103049e092c078828b00d22bb41da8a0d0b76175431288170352275410f889095db04642a1832500c127561a889d5056e0daa301c35107fe040c00d802702320ed430189d5042a085c44685650d46165c3ff80b106d9275611082230316030c2af85650bfe165c16880b113a9180e1a885d30bb20bf43ff860901860db455080b105a2180c2cb4aeb8442088c061838895d3131c0c4847295cf118c16b8a950f661e343678ae583fe143a54ac5130cfe18ac4158a9b154221cc19582d10a5614b454a85ff078217e2571c183030a05d456c4ae1856e115256fc2570f012b3e34087ff129219fc403855f13720d54111809706d92936526825704b61d0a063c235018e1f8436d87990f7a1cec3b68ab58a2609bc0ffc8250b31031e11a8adb159e0e7411a80cf03fe09bc3b786bd0ece14540638ab515bb14dc3b841ff87fe227c1cd87dd0ede29242db86410c9e07fc3f283c3082a0a4445341ff886e229c2298291093e07fa567c23501ce2b3a56dc3ff0e4e1cd439e826f15b52926403882b14912b3e5678183030a05d444f8ad895b7144c4b9867f09e6201c315882b04422a84232855095b3192c3ab825309fa2b5e07983238222044c126824f064607cc0308ad580ce0a2a569c1850c7d2b4613782690eb52b3e130826f04d21d6c0c28175159b1a8431f4acb863600ac1bc4ac9901220ac23484ef12b92b1e25587d28c2f15642a0853f14b61f0a236c61708d92ae612e871a824b04941c14aa387620d7a16cc6490a6e0d4416c88428923124455145e787fe2ae223bc0790bcd08161028476958b051c55c4ac384ba1c82560c4fd04ae1f92039c0730e3126661fe899895670ffc5594abf82de05f400c4abd84ba1f8a477c5230a2619fc415895c85bb0b3c16e4669854619a20a8c15111dd2aee1ff8aa7157314dc20a489f913e144a2a3c4ef0a8e11a2519ca330d512ace1e18ab2956f1c841ca8718956b0f0c0634ab391ae2ac6147841488ef11dc0d7429b85320a6c1ff838092ab27f433b407f80fe053a1c3c031006a0e1a47ec8fd0a25001e12581cd000e21e22ccc20d1419031e344864912aa09cc33f862b07fe19444488415018e05342cc8940913f227c33f4aaf87be044a556c18100312aae12e87d88eeb09543ba4aa984ae1dfa553c8470c8928b633f8512828b05145164aa594d60a4a551c41505fe28061db85f8892320ac29589b310e612441398a010ced2a861ff8a0692470cac4914a9f84c2263a54ec4c30a852a6e415862b053228aa54bc031006a238254ac6890c9219fc415862b07fe21cc5158843082614ac29682d106161802545c569128207f4149494b8a2e252c33f48f18ab2151202ec05d023122de15788530ffe23c445b436389760d8a544c13f08292a1e03c8076948313442c24875833e21d403b419f8a12067c1408230946f001c08949ed8f86279e25e8362938b05bc0be864a85d3009401582e89317003400b80150cbd23be0aa807691a7003400a80170c6523461ee87b48cab) (q (ReplayFast.packedGroup 6 0x444089805f03aa19e41fa41558fb2097438d825b0ea21b540c081730032027c12b83ad0efe055436540c780421f241b187d30042031c11a87690e6e1f5c41483510f221b4c0fe818f0316210c16b844515c610242ff444580421d4439b82350ed2144434585c1100219fc2ee88070d0209bc36987b70e3611143bf852f0426217c4b98591018a030c20284390376082c44ac895035d11160b984451559210e3eb87a9055e14dc42148298a221a04429868b0b82200433f862b100e09bc3698791040612a414981fd136206bc09c818f007e225407488f3155d16663a8817315590d8e0c1875104b20d8c38d438784de1454302867e804308f40104133849604cc127426d8f1625343a940218042031c11a826d14620e1c3f284179586096c3ab8ae702e606042cc864a870f0e1c20b459986b60ddc1f7c3ef07ba0eea20bc7710a26097433f870b105629a41308af115a10cc60b98181159909b60108331082e1cac35a873d06821c1c0a383ff04de144c4b9867f0d1213cc295852d100e18ac4158649044209b42a8841903d6244a20bc331004216641a08721028e0ffc36f879d04de20a42f485f1100e192443c882b076a136c439888d082e122c2968223044203140c789128b330cc413780210a2219fc3458825100e2004579834115ca1c5438785988663008406382350e4e08d41ff876f0a2619fc344882b0c9224f43ad8aab04c22b1412581670d7e14d41b0870b0662225c350802b0cd1289612b872893db096c4eac1830e4921fe12d887e928b1d6412b874292870604181492d84aa13f2495c069051524862778454921b133c56448a9890214143968475098e0b344958550914f26ec4fe854c905b15442a7852d137504ce09980fe8f8f083426789430525172e2e587c709e622a23fac25705411f1e26789250b96209c3fa45cb8baa1a942eb85cb0326151c492456585a61242247c26f099e28942a8444581e61a8412781c7037e1594088811300be0f7c00a43bb81e628fc00a4021847a00820ffc1c703ae1f1a0f0c3690c8e1152010c2350042051c0ff872b0d6a1c9c39a873d04de0f14289867f0d161a24403882b10021924149882d0776106c2018a0f03c2079416cc957044107fe010814703fe09bc16c8a930f9d0b660108af703ff08d4081876f04ba1dc446e826115a221e447583f68043243413780210e42144c33f882b03fe29a439141ff80421c6439085130d12192434087ff0cfe20ac403870f16022432010c90d04de08d401087350e7a144c1ff8adb146219fc3448a950c560b62010c90d04de00840ff87cf0fa20a4647e8a6883ff09bc0ff87c10f3a1f941ff83510a460f0c534883d0d561a8c354813f029a0a442ed85c10ffe1824464836b0fda025c01183890351087e0d08470821f096c044c1830ead0086486826f13da24340ff826f046a0ffc08786ab0bb61aa430487ed018609b435385cb0d46214c2e08801105611143ee86df0f3a1f0406788a70fc200844ea8757043e080c53a402190a61ffc15788b71242115422c83c1076e123c3f885f905e6191c0c78585125a0114010820b068a0222453c26f086e22a43fa84d7114e2b841058944821f09bc063893d09fa043c52485d705fa15cc05a80e9007e009454887571537080c0d74a49927a13f4137810f07fe223411a84450fba033c45487e11492275410f410f8dc2055408786ca888b09bc22286ab100205d40c181850eae080c149813915b111161ff893d0aa213f4263818310f20fcc3e18175030a111425d849d0c96072c07986a1051615940338061022107fe1ff826f0a2619fc4038af31536144c33f882b0aa20cbc0ff4b0187fe2c02581c06700c12c061378af30aa20cbc137854f111a1544278852b0a5a088443c81eb076a104c20a836b061624b41794aff84b62bec3ab4afd8d2629b429d4afb82e606043254a4993aa292257cc175030a192a57ac25b03061d3a56ec25b0c152ad60b981810c71252e0ba81850c71243611a876f0d7a1d743b187270ece1c2c289867f0d161a04344882b0b82214c32483ff127a1d6c555826104e609c4350824d04962b4c07581670ed6243431f89b10302252c3a04aab8a2620943b1875d0d7a16621cec07b1415043e0878878872b080c14941458272263a063c0c7073a0e540a2871b155609643dfc75113ce1d9643c83c987b61efa0a2c39d072a0e4c1b080c7046a1d941e487310e561ad4393873d0e5e0ffc137814712e6144c279867f0d161a24403862b10021924110826d0526051417f81e113f90f2611a839d072a0e4c06383610eca0f240a38ab5028e09bc55bc3ff106308344188a12956b2bd43d743c9828e1dbc1ff85170d12192420a83c915b91d963858ab70e0e1ac438a870f15690e7611e87650e6e08d43b480c70e361f2436987d704b21d4412e87d9073a0b5c2ff840903061f4c571c7d70f6e1e44369825d0fb22b8c29b865095c709bc289868b10022b3c05780a7071207f2567c20b02860a4a2ffc5130cfe09bc3028351105618ac403888d070208841688879031617fc1da8acf015e19423b2c0c7046a1d94383823d0e6a0f1439e851315c61a0439782590e4a060c45b87388ecb08f43b24ae5828e20a2549c3c507fe10543268801105124b609f8a928ecb031c572826f0eca1f043ce87cf0e42) (ReplayFast.packedGroup 6 0x190c3ff88c6857710c429b8237029608ec1fb82bb0c8219343218807105615dc3ff832f01c225241b988c7003e20f42a683fd03ca0d942b48585055215ec02a804e857708ec0a5898d13320aec10687250e56060c39c84e9102d0aee20d89990bd217ac2f6882b0ffe167c15d4537829608dc11d83f70ad615fc10885368aff00c401780330ba115ae0a58403091e02f441e864109e61fda29bc0ab048214d450786410c9a20ac400832f0f3d0fde106872686cb0cbc45342bb932a0dcc4638991052e09220ffc74103fe1c2a02ac9b904cd00762b5826904c204bc0a5884f07ee171c1e2801d0a6e13f200ec28d0a260ed400e868b0b8209a4130814b00aa2b44119890f0e51015634486490d161724199807d10e100760a585130d1219244c6868110a61ffc34585c90aee19fc1db83c1078a0ed4138827304d209844a085fb00aa0384299801d06662b4415d82330e510aee07084a9116a010415d401d803a282a02ac27304e2160c2bf85850ada0ed41348261015a0d9402a833315a21dcc17989fd137e110411986770e52058c31843338496150c0d983328b8f0fdc097856b04d2098417484fd04b214de30b872087ef14dc097856b04d2098417484fd0eae23e41268879075e1f0c1fb456b8b8e15ac09782f50e41215e4e186208b8f15ac097814b0a26213c33f868b0d1220ac40086490b02266419783c507821c3c26e45818296144c3448649133219fc415832f0d021ffc34588011292106c19f84dc8ad704bc2ac88570f821e7436f88590eae06d6104810302960a4c4ef814b0be2192427489990bd61ffc2e385e910560824247841b0692229c12484f10a56241c29f836d05e6127c05685810ad601540da81d290b3150451e87c290af15640a58513109e19fc34586810d1220ac40088530c920a4c4cc8857076a0f042a28209093e0cbc26e829d0e8a23c422b48578296144c34588010526040c29a82090a261a24324814b08361a043ff868b10020a4c33f882b065e215c270854c90af2524278889f0bc9115e14b84570f29111624784450a9a1796297852b0a5a097c2f282f28b970c2c18785ca909f1b7c4ca88af0a25205e1498a0309ba084441b86a310a625623cfc14b0526280c10489f889bb0a4c108895a86bf0d7c09889f7033a067c0e74431829620542f88649103d0bd6055843085d3144c3448649141d07f60b7817d0cbd0686277854e825f20a426e823b0dd220a437e84dd0cf20ba41e286e7076e0f041da81a10dfe04bc37a8679041a1bfc11b86ed01c61c0440b85410a86127c0fe81810f3d04be10681a30dfa1ab437885350686215c375812f04f604e4418829305ea100c2f689bb0b7601240d7467984de24a227dc0e30e010c6612c86e685d3137441486fd1152240411b86ed01c61c0437f820d03461ab437882e9093e12bc25686eb030213ec37a8817090214fc2a1851d0632213c165805101220b9a27dc8b70bd6190c33686a307ea123c4fa89bb111d0ba611b86ed01c61c0428286ff041a068c0fe81730302197c33c86f5102e1e7c24081f705d210d4150835109f51e7e28281a30a36147442781f7007e10d43cf4679868622dc42c42e98a7e150419081d7097a19e400a41fd8dfe1bac0fe86f5041a068c37680e30e021414240881703ee10d42248453030e194c174866f123d205e35686f10dee0b345508817141922a626e88291152240611d86e89153137441486fd0343068c0c1818502ea1bac32f82370dda038c38084430a0a094c12c82a10dce140c07986a1069e093c0f9856503420ffc45444dd90521bf42ac890113be1372480c26104d21bbc126853f0a820c841d78a5b1315137638185130d021ffc47387030a261a24324868b10020fd4247868110a61ffc33f882b104a1ab437884dd0dfe0d9c4ac836b056a20b41fe891d1376292226ec7030a261a24324868b10020fd424786870b9a170433f882b104a1ab43788a91041a2a2448084dd030626ec25a86ea952305fc3744a89891e08340d4890109da07ac26589f5122529d625889ba84931534124854e85770ffc42482ff057529261008900822b0f7c08a4a33856a0dca0f7c4d103dd13a61e0833f0835103e4dd88a7105a080420784e892b7280c14988a70806256a4bac4d112e9092620189ba83b3220407b898a82bb27f441b89bb0872163a097c543098612f44c580f7091a045c02b81d902ba04bc1244363891e0d8a518c4450a992846278852b133d23c626088f0862b0c4418a4a0f8296207a4fac52d07fa2ac42a7415b8582056c1bc49af80920e224b9c4cf101220ac508489584aa1c6a42ac35913e9210e0f589fc905308e401047bf946624f2368c32710f117fe52d89388b97194c31289ae8b2312bc1a186d0816313e410a836d06d60adc058448f88062a22222c2930836079450743f5829a0a4c043841a865f0cbc1968550875b0a5c14e84550f290d8e507841a83fb12bc10488550bbd031e0b7817d0c7d008611a80210ed2031c3ec81fd047a1f5a0fec7370a4609bc36987b7019e0834288867f0d1620ac40085c111ae1534149811f09a2097444a814e818f08f406380210f7e008406381558ab20964419871a818f08f406340e384de172c24740c78042031c0aa87d904ba1c6c12d875104ae1dfc0b98181003203cc05080e303ab))) (q (ReplayFast.packedGroup 6 0x1f7414683f6880712dc2e588d887ef0f0c29184ab0a7620bc34d85490c92288a1fac3c30a46052c13882730a261fec34086890ffe19244a489990836128c48943f38296213c138827304d209bc3e286e50eb21c8c3b8878704be178c23b858887a31c1438185230ff6096c1d5c6eb030612ac37f421f9052000c0ff814b109e087c39f873d0e561cc429183c30a261fec41e867f0d161a2425883fd048720ac400864909b9087e0a5884f131e08343ce87e5102a148c1e185e90bd620f4076882b0d260ff44b0824883ff1bc435687050e06148c1e185130ff619fc34586891056200432489f50a9a0fd42478a74834f144c33f86810d1218ac3ff8932825f123c5184003825e000c00281a7038208ec11b876910ca1cdc0a08a6b03fd069e0028003038208ec0d341c184de08dc3b441a7800600140978829038208dc3db87910e6e080c3b4821f029204f4154853501c61f54121818f09a20eac35585db0b82089c06a81a6875715342a884f310ae2842121c7690e6e1b4c3c887b70ad2161412187d3095e0dcc48d8989035214c402a83550ba6175c3ff85cd0ace20121b9c5b70b72201c30a805484871da439b86d30f221edc24882cd0182090c47080410c6a176c02a431387e611fa121c0c111c224d406e421f8f221edc14985e90bda201c415859f14a2011c0208267043e13cc4b3421f8bd220ac40386d30f221edc1338055111a10242c241c591560a4a0e0c7370ea208dc3b480e30faa29ac3c887b703fe04e40a4813d05520c4c28287690e361d4439b86d30f221edc29a82430a9a131c26885890bc6097c120827b07be0fcc3dc84bd088e14fc24e851b038a070410f43138f221edc35586a30bb617040c187d30c2a0bd60d481af04ce063c50b424389e613c429785e504be159c2f186210b12201c12142a9815a029406b80d1071220ea0ffc6d30f221edc14985e90bd617b4403882b10a6167c2dd81830fa618540d481af12b2063c0c58047122a26fc13380a50b0a13dc4468561080e114c22a83130c250016001812f000a1f5c28980ab0d021ffc43c8007876a239a002c0030fae04bc28986810ffe19fc41588070da61e443db8535000a001c3b4826f03fe052409e82a905770aec2a6854f0c7607ac26a822109f2267a15dc4f309e22844110856710861542154c0ad014a0344111822709e608542a681eb0d7507fe3b4826f03cb144c504868a800f1c6c3eb85130d02214c3ff868b0b8217242bb867f04661cdc0f2820304a6098413982710efe0934079824b03fe260c14786d30fae14d431d871b049a03cc07582330e6e1e443db80e10082001c00c81850fa612a42b782b513fa14cc505835307560ed419941ff8e6e1b4c3c887b7015a02940b38019030a1f4c31881af06ce011c35d87110876058c25c895483cb1f5c28986810ffe1a2c2e088010cfe20ac36987910f6e14d439b82030526052409e81bb03ca035c50881b50a9907960d787368377153c278852b0a5a06bc06b81b787a2231a002c00310521d44002801d82ee08fa002c0030ea200143bf826900061d4400282330e6e1c6c3eb88290a261a2c4008535003a0a4c09c80f507be0fcc4f387b8836b06bc4d280d70c7500761198a6a800b1c6c36a817310f222041ef87b90776250a001c01d025e000c002826104de09a4139827105420964104824d01d608dc35e87630eba1c2c35080f715a61dac25789db036a1db42298505086a254a0dac64f0ca62a62002c259000a094c150400584120014040c14b052617a441588070b4a13cc43940058296082414985f10c9217b42cf89950bd220ac19785bb0bd6214c11d823703a21d74385872713d206d43b685190a3600142a1849f10b602044a8876a81032b4c3428a60800b0ed440f4003803a04bc001826104de09a415082f5049608dc0ff4003803a04bc0408005000505862cf8a3a800b0ed42a1849f029608441a48293136a17ba001c12f003a02041db83c1078a0584297814b046e08ec0db85e90bda1774415859f065e25ac2a68279132a229c2658003000a1d7410981ba836f052c149820d11261c9a0b0c14b02c20a4c2f6859f132a17ac42985e91056201c1978237076e0f041e283b502960a842a1849f036e0aa411180bd081e0a740f242a989e613dc12481e58e8a060c22b41b78e821c2c0b981dd03021ff431f416184760f141da82a10a860834383872502e607740c087fd0c210206040814b01db08441a485a3052502060a580810afe08dc35e408181020a840a582bb052614bc41e840307fa0cb407681610c821934321882b0aee1ffc2a680e106e607942b4857b052e007c10689bb0552013a0b0c23b0296020407682a1057614d411b825502960a4c297883d07fa0cb410684e90e4e1cac22288bd0d561a8c05c85770ffe06dc070801f06e503b6150814b05760954149852f107a100c1fe832d015a029411b823b07ee190440385dd105615340f28589041a169c39386c701da084c13b8161048d0fde0a580a5015a0a8415d82550a6a06de20d82930a5e20f420183fd065a080410684e909c2138c2b686c70e56111417984410d4606dc2c742bb8bd217ac2f685f110561ffc2cf8649132a14bc41e83fd09d225241244081829610c429b83f70ad60aec0438081087d15ae11d820d0d690fde201848f107a) (q (ReplayFast.packedGroup 6 0xd1c22884f704cd0ff6137878e879700c411e8704806300c4001825d0e0e096c12b872505420ff40024323800a114c22c809508760adc36340318a46083421f847f04ba08341fb84630796096c12b82a1046e00c423d84430952127c2308175030600ac305870901e613541498139064512a623d850509511356221847b0a4614142f488071056153426384710312060c3a080c1044d12a62218523041a000c206894f098e132c2688471031212a4149813d029213544b0853b077a060c1d444d58d3a1a5c34c85c10c4a17340d6848f09d912a6291894f09a2132c2f485eb0bda17bc403882b0d2616ec2e688d712c214ec0d684ed077a00bc023804b08820d2c093861b044e1d742fc44a5929e0a4c268813d029212a42cb83bd0a7500c612e8003052a12ac01842958e3a1d4c0b9818107fa18ca018c52304ba08344a784cb09a2129425489610a760ed41de84d5052604e409e814912d20a542cb8031005e00cc41d86bc852b05cc089818101e60a5226ac5e90bd6201c4298297017212e657986bc817308342f785cd09da17ac42987110bda16ec291894f09a212a429d83bd12c2132c001840d0f460bcc2fc86130b6a186c05c89a7069512a61068003081a1a7434b86991002170431286530b9a0a4c38884ed027a052424781ad0066018c2d9819b094f015414bc297053a1142252c20d0e821d1435c805512c214ec1de861305e602e4149813d029215b205cc5e90bd6201c4298a730e22158405c821704450156348869d100e20042e08293131204f40a480550b09124e04a856087970974001826104d209bc150825b046e1c2c3a08a5d02e6060431f83e90d66017c3fe40d98d3a1a5c1e585770ca606243888231033602d42d785b3137e018c02380d887971a7434b86990b82189432985cd131206b438884ed008e11042c283cb056a26fc2af835506e1123e01780d71322110223fc003089f08f4227447781e60fa4089446d8a4614ec106894f09a21a4434e8699105620042e085cd052613b44b88085029e115e01780330359113e12d825704ba1bac37382a102e606041fe865e837309c413985850b8609a41068a1913761f9c21c866b0cda124c42981b887ef0fdc39f87e301c61e3a1fbc3f70e76148c11b872704de2494351885304b61c940c1867b113a1ce21fec00f07f911161068a45035e0644220c04700961e5a21fc96f1026264a207c035005e00cc23681ac87ef000c11b83f704ba1c7c12d82570eaa0a84201c17310d6060431c83fd81e60fa43fe811300ae1b2a1f4c3d907d20eea1fbc20d01c6096c3a0818314ee1daa1fac0e30ee10fce12d875487a30fa408c43c593de0dc21e1c20913c90f0623c82cd11c50ec628181330762093a1dbc8fd12490eae0b7866485330a6414e846686630c1447a42e98c22059c1254249895e276a002c00502ee05bc0be860a800b1c940c081730c21000e0118361000a000c3ec421f84b21c6a002c25b0046001439b81d582ee1d420b1c1490b090016011836103aa058c12d800482c7008c0ea83610ea2058c002c0050fb1058e414802303aa1f5c289868b1002058c55c8aa90fae068c12483b5043e23da124c17303c2006402d811902722a9210fc183158d07561b0802300061f643fa802306c2000c3ec825b06c2008c41480030fb22ae43a88173030200640f083b503a9078607987bb0ffa028402f835d077507561b0802300061f6455c875102e6060400c80f303aa04e401187510046058c1b080030fb2060c3e9852303c20a4c2f58693095614ea0f0c1a314d5058e011826f0ed2058c11b87d682c7008c1b0800302c6060c43e41639052008c1b080030fb21bf4289868110a61ffc345857704e609c43c886d30f6e1f4c0b1898311760ad447383bd106e10e4253845282c720a4011836100061f6437e85130d021f4c30a88530f221b4c3db80a502c60f2c1de81e082c720a4011836100061f6437e85130d02214c3e98367014a1ffc34585c10cfe148c13782690da61edc47b836b051a113c31881af0cee011c0b18587128107962fd8916834f1dc4119873e81db19244c640b1808e15d2011c361000603b4011823b046e293c058402386c203b4011850d04d213f41378261046e096c12e874106621c2a011c36101da069c11d8022834f148c0d340b181da000c11b80230ee20ffc4db8903012f2064446402381da20a437486791052000c38283c30a4603b401186430d26096c1d5853a804720a438282370dda09741e186ad0de21bdc24783ff06a22acc20a825b0d561a8c354814d0dd6176c3ff860906d623243f68023012e060c57580b10dfd069e1e1814b0b5903b64148003043e03b413781e50486069c119876e848709bc0ffc2330ee1079611986ec81db03b4097814b04b607943f2412f84b61c12076c1ff0296213c1218523078604bc289875703061f740768afd0c8503b63ce83c30a46106c2018523107a0ff407684ab049220e429d412f907a0ff433f868b0d021a2441588010ffe19244a4812e8487052c42787a10f8a1f942c0851307820edc33f868b04861a2210fc8290006087c1e882e910de096c101814b109e09c413987a10f8a1f94289868b0d121a1c2e086490b9a266449384e9035e1294023883685d30fcc1e2825d05d21f921f9c14b109e0fcc1fa87570306) (ReplayFast.packedGroup 6 0x13c3f2873f0a221a043ff868b0b82200433f8807041a1f14001840d0e0a02e414981b909e613c44c382350ee2088411181af031e046c03f421b843612b425785e485e71444106868b1002036606c8292837300c43f285110d16200410682930b8219fc41587c5000610342a6897109a2138c06cc1070212194205cc26f09d1013e23480b904b61c940c1852300621cf428986810d26258412d88530ffe1a2c2bb88010cfe20ac12e87310e561ad400187390cf623dc12b83bd0e52118406c854d0a9e132c26882f30bf215f40b18293042215b44be8127015a013c06f40d98e0e098452e8266817311a4291838700621554001840d041a02e423685110cfe1a2c3408687087e20ac40085770b821ffc34985cd01b2263c2a6854f02720fe421785391292115c0a4813d041a165c4ce897881b31134106827104e60a3c4ca81af0a46258410680470096110454584ed09d617ec29c891712920dac1a985968173083429180310aaa000c05c85110d161a04343843f0b82214c34985cd01b2148c28886810d26258434385cd0cfe20ac1068003131e15342a781390292132c26883f9085e12ac36b879511e50366291896104b6097413484a9041a06e205cc20d0a4600c4001840d0f3a1b7c3e087dd14da036405c84a481b3148c12e87210fc21f0436f879d041a0984134826f04e209cc27e876f04b60a3c2848a5d0eae036447c853b0b8a0ed402f87fd15fd11a62918031000611a439e86e909aa0974289867f1056153c12d83f9059a289226ac26f046a1c9a234c52300061034106846908da144433f868b087e20ac40085c104ba13542a6829309a213964b884e380fe06ba270c0d50f05135612d825d04d209bc27084e480ff00bc03f446d8062043a234c38708d2095c29185110d021a4c4b0825b04ba1a1c2e688530d161704400867f1056083421f80310aaa000c236854f05260fe409c842f095612a2217c8f709da0ed4217446d841a11b40dcc7e7037111b637f823514a906e6138826f041a148c25588f7052e1c4427683bd05e616d40cd81ad005e020c0dc44698062000c20687c114da1c0c12d825704ba1d5c27e8721046a055c0b9876f04de11b41da8a590232016c32543878062000c206838709c613ec39f86e30f421f143f2820d0a2a133c33f868b0d0e202440085c10b9a13ac273830f09ba13bc295852d08d217e40c8816309aa0a4a26ec4cf041a145434385cd09ce13ac187868b0b82137227dc9ed099e148c0188003081a0834207825b087e022428883b70d161a0434382730b821a4c2e68961088a13aa271c4e30e7e1c1427cc0e309d308d43b844e3870e148c01884e309d21cf4393826f076d13a6018800301c61dbc12d85110cfe20ac331825d09cb1d6c13ac2750e15138e12d84e1846a11fe0c186ea870f0e1c23f80310006103439f86e30f421f143f287df041a1444267867f0d161a0434388090b8218542e689050fce13ac2738191031a0c3c270852d0c2617e42b0816313421112270c30f09bb0edc26ac273088911fe001825b04ae0974254852308c600c4255847f0e7a29fc14683b689530a543c0447f895608344ed438788fe0e1c1fa873e870f00c41c38523099e12a4146820d0a9a23f439e44a98956133c50f84e704de19bc423876e870f1f7439c83870ed511fe23f82350e0911fe01884cf046a1ba410687030dfe14442558a7c88f7050405581c488c30abc3fc8451014a02b4323440388a2139c27282b5042215721fec5f90b5e0662154c4cb137617e405e85af0552088a0b1c13d02c500c611d803086ab09743ac42a1924a209c4614031800600c42a982a103060d52150c0310006154c20183fd0541100e2a989d10a8214fc19083d707ee12f400a81d702650ff612a8a85074d0fde26284970266002c009818687d312fc3c5435593a20d521ecc255150a1c4a1d3c6cd07b215041d3853e87b30f9c2618544875f0984568824d0496150429f8321075e125c49c43cb887624c21d9c3d713150e9e25e83d70cc10dce2a98a85108a0d5629f8541064212ec1eb866104b21e2a17ac4fb0dd90b363838267000a0f641ae83b2856f15a440385b10b4a0aa611382150331099e383872504ce001213ac6bf04ea03dc1ec811302b21b2a13ac70b0e8205cc0c0863f04cf0fa4132c7fd00be0eea06ac71f08061d5204dc13d04c900c61e5803107ee14141fe823701361f7c23d80d50bd218ac221877103ee0b343f740d58fbe1cfc10682930272050406a887f0317060c3ac40d58e461f7c0c1818502ea2b5c332409b80620fdc39f83cb07fa08dc3b8820d0136062c149409b80621cfc1e583fd046e1dc410687c50f421b8c0a0813d0292099c2e985d70bb21ffc4298573041a26244568149027a0aa40d781a901aa063c1c48a430b0a0d54483809b074e2592133c7c50f421b8c13382a104ea1e4c2c283731311099e3e287a10dc6090417a85b70b7220ac4298267095a12bc2f2825f0a9a29c42f1426788a6116427b82b704cd0bd64c482f4831717bc2e6820d0fce17b42dd89890bd220ac40387c50f421b8c23084ad095e1d640b98181035206bc332818b008e025413383890ac22234203861288c317b42dd820d131217bc2e685eb10a61f143d0850509ce13b426384610f6212044a844618bd6214c2f48807055e))))) (q (q (q (ReplayFast.packedGroup 6 0xfac086411b83b607ec03b410d92321fa2053c09d041a00fc05c8003081a06d4018876f0ec6144c3ad867f0d1614bc41588010b82153c13c8293023e138a04ec20d007e02e4001840d036a013c018809d014e0366289867f0d16201c41582d910021704197829309c602be08d897109e6088a053c7030e4201761f5815714b201ec1258543091a06ec02e816713510276027803f0172000c38586ed02ae0fac0ec807b8a860464089802703ba03c44958aec807f00fc03d825501071bbc11c872880f701ec0da82f280f724b401fc0d90bda209428980310e0602e43b780d90bde17342f685bb0bd616a42f4882b036a06dc12c875705b200fc09d8121024500fe0188003009e11ac106879d065e01ec05380af15f606a40d78389007e012404180790f5e13b40df8399093e02742a1842301d101ee0188003009e060c3ee820d037201e40a181bf01d601ec08683b50a86130c25e85c501fa2bea03dc07b035d06fe23586e1049a093c36581bf00ee04dc0eb81af0a8600fc21080e885b320ac40384d1031e0b620dcc79d0dbe04141b8412388120d4a090c82b100e048c090888d0445049e434810791d21a1457c4105877e0f341b240d9820a23f408280b9036a041c06c82590402083419485130cfe1a04403885303720cda084c1270212088c25682b509ee11420dcc1b9095a0ad422c4353818a04a219bc239066d06e611c87270e5604242a7855109de137c2294109865e101c0938223044e13cc10a854d124a132c1fe40d9820a06d406c410784b206e405c803114a5041612c80b9036a00c43b786df0f3a1f043ab81b7041a2b3c1498105020e04240c187dd07661aac35186a90d4e17043ff88530b9a1f9c1e28353031e06a21a9c13b077a27f441b83530b150f1615a84ad07890ef64bc8a33106d0ece018820d01721dbc0da83b3031e13442a684f30442175c2b981a8876700c40c187dd027606d41b8c79d0dbe0dc42a7882d09de13c415a84ad0ca90dc63e0879d0dbe10142c28365056a0d441b886271006259219bc72503061ce2194c239065e0824106820104221ad439587250b0a060c39c85130d02214c191896509be14b42a641b991061ba20dbc1b70e7902e611a804f037206d411980b8863f0ca4222402f865200ba10dc523043500be017844085530ca4476429d853a191a05bc1a3016d00d601a892283e30f8c1e44029863e00a20b5c1f102d502e60188003081a1c0c37386e907d60834288867f0d161a1c31588010b9a0a4c37b86ad0a86127c27384ed09a202e447641b9836a08d40dc42438a121f820dcc1b904661ba20dcc03105e61c0a0dac04f00060984134826f037206d43ad81d98e161bb452e815707d6090c2a18a610232296c3cd41b5846606d20e4c3eb0a8506d613481c9037206d402780030a221a2c34086870b82214c2e6828d04c209cc11a824d081a1b9c37483eb14ba150c24f8a5b09da07644c586eb061212fc37f81a9035e177c04188048373013c0dc826f04d21d6c1308003048609643a042438496093414381c70d7e06040eb863f0ce6150c1f38014806700bc01986b5041a06b20e5c4e709d60c3c1a541b984d206e40e4c2350ddd06e6027823504c2000c12582590dd623e419b83e7076506d6018870304de08d43b7405d8392072c325805d0b89065e278842e80ff01fc2a7897d0369013e01881b90fca0aa4289868b0aee200433f882b0c56201c3e287a10dc6013c1218457077a1dc415d8197015a03042d287ed09e626e42048a410a990ede4dc8222857703041c341978a261a2c40084570aee000c2068197027a258a0cbc5130d021ffc33f882b100e0aea0cac5130d021ffc33f8809100e133c1db87f309e613c40cb81950446222c05e80ad085f159c4fe43bd8466013a1c3c1410156036a1b4c3510a261a043ff868b0aee19fc40481410156212445880e10ace02ec1bf801f087a119a154c04f03720a5e11c8704837306e42178387009e068c119817f0a261a2c2bb86810ffe148c33f882b12de235c34989610a9a132c268880108ae118405680a510a6201c1db836915e60a5c3ca82a9077a101c29d858509be26e414980d104450a5e57984d109560a5c47b83bd05510da63ae86bd0ed612ac47b83bd06d2191c228446192fa25e4299445782920844149442f84b600c43ab8177009d06ee0b986e114ba092c35081bf038e192c0a981bb0b890f461198ad0870f013c12d826f06d708cc122c1770e8106ee02d83d08373013c11c8885009d06de11c870280ff14ac296807e836b15342a784d10c7502e608f811b112101fe27881b6809f00c4001840d070e013c39f87e5041a144433f868b0d0220ac40085c10ffe01fc05c8293028206d4268854d0aa2267450841b58e7e1b8c3d087c500621f9405c85110d1620041068293029204f40a08003081a035e28886810ffe1a2c2e0867f105606bc06b863b0375062e288868b100208341498149027a050434088530ffe170433f882b0006103410d854d036a153a05cc0310fca1f8c3e286e304c209a413787870ee2142405c87df03161c8c0ba81850d4219920c5c7df04b2062a05cc27304e20834288868b0aee1704130828f048a011c2c285e1128216c413782690d02214c05c825f095e149c31840b984c202ac45880b5046206240d4407f8062) (ReplayFast.packedGroup 6 0x1ffc05589850d1615dc0a089951002280c027867f1056143401987310e76239c26783b5077e150c1b4849f12ba29fc1088196814f0fec4e2409d82ee1fa2041c1770ead01ee03d80310ede000c137803f00661cf43e0879d0dbe013c060808308c6027439083eb014e13f4109885f1356174c2ec88070baa101420488530c1217a435288e108ae1fa413c817b06ca00d43ee84ad117d029e390854302ee27140b780f30d42093c0f989a8813b00fc060835104de0504055847b070e273c10882010b3a102415b4083809e01ec018876f000600fc060826f0fc2133c03e859d070e1c841f5864f00661cf42a1849f02fe22743ee407d900e20ac4ab85a480f708dc01982330e7901e6286823e806700c401f803300b3033c5294033807e01640d185130d161704019807b0cfe20ac19786810ffe263c0a081390006013c29a80cf06c201e405b83b507d62524366818b03061c7203cc003081a016403d898f0a261a2c2e086810ffe1a1c2e6867f10560cbc03e849f009e072403c407d807e04f410684ed09ce134424781ae80f3013c03d805900f21424106803f0a261a2c0d185c1006619fc415832f0d0e17344c781490282000c29a83610e1e062c1a8871d0886140c04f824d049e0a0403e83b507ce0f5c328866101a2126411483c080fb1c74221870f0a86253449f88cf1312216c4e081cf09ce0f040af897480f300fc0d185130d161704019867f10560cbc34385cd1012263c0a4813d0282000c206820d009e01e41f583e707ae1c7c33084cf09ba122c27384eb0aa214b42a3830f032225a203cc20d007e144c34581a30b8200cc33f882b065e1a1c2e6898f029204f40a08003081a013c29a8543093e139c26784d10f32035a02cc07b046e01f402c84fd0a5e118c3708003081a00fc106804f0a6a033c1b0835104aa1c841f580f50272054c14981df0bd217ac2f6862b1056167c2dd854f0a9a102426580790ffe267c06981ae80f3238406f804b008e00d202cc04f00fa08dc370807b0006020c141828100ee01e404e872107d6054c2a180a7017207442a1850906c204640898059013e27dc262409d807e013c106814101560a4c2f585ed0ffe167c4d687af013a060c23e89eb024d027601f8141041a0a4c2f6859f015226b42f785cd0bd6214c3ff85e9105602ac0e280bf01760d443e0879d0dbe000c206804f0fba239c2b387e7076a04141df854309a20a7424f8402810700fc11b807d0a12118c3e0879d0dbe01ec001820d019e0d84126824b016204c404f81b30e4208c42818141015606242218293038a1f742f780bf0cae07bc04e407d80f6000c11b803f041a013c29a80cf06c21f8403e84fd0cc61aac12a88010e420a4c1f5813901e901f602782370fc21b8403d8003041a01f4141828100ee020c39083eb02a6150c05382490fba02e624688e8814f1c842928756810700fc106814101560a4c0e287c70bd20dfc4b9407d809e08dc3f08003041a029c041407b8006103401f820d04e609c4134807b08c601f427e86c10ef2144433f868b0d0e18ac2e085cd035e012c02380350b0618640e58549140d01f6130824d00f6142401f820d019e04c411881890c6201ec284836104c2093404f8503088600fc0678131046206240018237016201f4390409f813e2a8a03ec2370f821e7436f807b08c609c413987dd00fa0272058c24d049614243508a5d03760d7a04ec20d013a00fc0558351041a18a431a86750ace0db43f383bf017202c441b409d8b8206a203ec03f041a012c15781ad0b7216fc2e087ff0c2a173c32c88b905c210ec052834703d101ee134807b09fa1b0404e878280f709841258003046e00fc106807b00fa113405385130cfe1a2c34086870c5615dc2e087ff0b9a2a5c4c9809d06a203ac055871f02ce0614350863881d7260c1b7856703ca250204ec20d007e144c34385cd0d1617041398003081a133c04e40a7809e029c39080eb0a860f9c1eb82590b8a23e43ab40eb898209643ab40a787d62974189894d0b8901f603d8261049600fc0d9826904e209cc001840d046e083405387e10f7a1f6c289867f0d161a04343862b0aee17243ff88530b9a1f9c05c80ab09c212bc31881d3136213b403e880481730d444c1856708c200d41c040a7809e09cc1308003081a08dc01f820d099e103c04185130d161a1c2e085cd013b139c275830f063d020e125824d0fba09243ab88f915f6075c07e854307ce171203dc03f046e08342de86df0fc200fc106804b0c0e0ac42e081ae807f027401f85ed104a144c01881b6807f029c11c803e80b7133c4b9837f0aa100fe018804f036a000c05c803f013a01ec0db811f014e055c1f582850e4e28b4394852f0426020c39286b7100e177441582770a9a06242638119022605cc46a805b01d6184412380ef0366046a041c2530105047e37382390e0d01ee02781230006047c05c809d047201ea0a1c4d109cd01ee1f5815700f6296408c802705d1048e01f809d0e0e08e408fc031013a06dc2f980a7813a1ba4441804f007e1b9c00183eb013a1ab40538031036a06dc20682090526150c24f85130cfe1a1c2e684e710561344289867f0d0e201c2e680af01b30aa427640a78172027437682390e4d027601f8003081a06d410680a701b2027401f804f0062000c381872102ae)) (q (ReplayFast.packedGroup 6 0x464084c02906f903760b080de819b033406e823b0e7103d649b85a481bb1eac291805d0096095c12d825d09fa0a5411b87d301c21daa066c0c700ba095c27e80dd019e097412d823704761c1c00280f3107e033409b86a081bb095c27e80c700ba08dc12e8523019e037407a80fd07fe035c3b0826f0182041607082fd0a3e069411340fd90fa03ee0b981810176006207ac70b0e261c6c02580e081bb0b4c12e825b071a09d406080dd0096089406a850501ea0f941be820d005229e42d040f584de148c358870f0e2a12ac106894f1076131c268818900aa11e429d85011435037636487490e2605cc06e883481df0d5c1dc862e81d710642d582de81bb0d6c0c082a2818f08ec06380dd00b9038613780c113a5037600387a70fa21f2c39a87c901af0d0c255820d13b1031e11d80c681a7001c3e640c7818e0172068c0c1100e01f45748226818f103401887b30f1a1e9c3e887cb0e6a148c25589cb0b6e16e441588530d26256450e853b055609741e783a5046e235c1378766817f130c25e88510b8902de163837c816300ac14f40ab800e1f3a022c045135d01fe27f837680bb001c05587cf0e0608d411c807f1052105c3f283e310222bec3ab82590e42055c02e810c815708f437d80ab047a02dc37e80b10e0a08ec3748237017e0bd4248803d02b60b4a055c23d0dfe02dc37e80b10e0a08ec374823705ea02fc42a80ab0dce0fc41bb837d10da0d6c2a1831d0056262c32f82c9015b12540b2872c815708f40588705016e1bf405f8855046e08ec37482f50a0a0834376826f028e0a4c05586eb02e602b41bb83ed13ee262a056c35b015902ae2f58853095e02ac4258458817f08f411b823b0dd21bb4137851d07221bd41ff8831028e20cc37340ab8bde17342f685bb041a02ac1e181a90dea131c05ec1890e5902de11e80b1139a1c12058c237047a08ec374844f016e02c437f40b784b6097437580b70dcd02ee1f781e0816f05cc37e85230a6a083425582f50aae095c43386ef0dea0d0c0c084ed0cbe19b42c681e08163096c23f40ad8302197a055c4af0bd617b42f788530b76173422c81af05b613b2052c0e30ecd01fe1c7802080eb141c121405b82fa0eaa019c47715f5001e03d85130cfe201c003803307a208cc25c807b007e144c33f80070066016c1e880750d16200411980b1015a115c415880700fe080410480ab014902c63b9852f12d902ae289867f10560cbc4038681015a214c0bb817f0e861d4c297885f06ce086444540a584120daa03fc3d104660a4c068807f04a6217c122407f865e1dcc058875a8067016c003807b007e144c34088530d16200433f882b000600cc0278535019e0d8439886b50e0e1ca41f582690a5e09e413d845700ea15342a78139014a02b426582930412137c39281830e721164546832306ce0ad4203867c80b7001c03d803f0a261a2c2bb803304aa1ca411982bb0eb5001e03d85130d02214c33f8807000e01fc119817f075a12e403f804f00f6016c003807502fe05dc119803f015a144c345880108ae19fc415832f04821a044298807000600cc29a80ab14060a4c10489bd04be09d42f185890242042405e812881570cbc09c80d1015602c611189b909e6259c0b140ab8466031c38580f307d6044a03ac03f0a261a043ff868b0aee251c4c2807480ff00fc03d85130d162004003845700b6013c34385cd000600cc35a872b0e0e0fac2a1849f00ea029405680ab04120a4c0a1807e81571c1c4e882cd04ce107c246407f827204f408c81130d8e009c079815f0c2101d601f85130d16200422b867f10560cbc34087ff0aee000c206804f0a6a01fa003c05b000e013c03d803f0a261a0442987ff0d1617242bb800300660984137827304e201d4119809f8e161a84063407584961cc435a87070e4e0fac52e85090a86099c24f8a5b03a208244af89c106120c4c19282310e7202d403a80ad023204e4199839d01bd01d645880dd0ff2297c0a4807480b701ec01f85130d021ffc3458577100219fc415814101560e1c5018995130a016c22b80ab017e0414473405b84de013c01f807b0a261a2c2bb826100b608cc12581b304e61a043ff80ab130a050407089951002280c34385cd06a2239c2b383b5077e150c24f828d0ec609643a0817b0ed614840ae405b809e0984126824b04e609bc01f807b0a261a2c2bb8387016a05044ca88011406001c34080330e4e067c0ce85090d6e1cc40d987ff015626141b0809f06a2239c4fb85030ace0ed41df81cf0886150c2618739093e257c0ae80fb150d001e027824100f600fc28986870b9a1a2c400867f1056000c01980070162115c02d8233016e02ec38f84e107d60824149813902fa05bc08980f30c7102ee289867f100e2bcc415832f1012133c14c8194816f09d43b6870b0412133c1f5860e80b7143439d8707099e0fac2a8854307f2127c02d82cc8163098413780b104661c2c13a83eb041202dc2a140b9893605b422540b18a1a1c1c1f58a5d0a86099c24f805b841229fa003c07b007e144c3458577057600fc03d85130d1615dc1c3867f000e02c4119882b00b61db2058c03f00f6144c3458577070e02fc0584007851a09cc058804f007e01ec28980ab0d0e173434087ff016e001c2a140b7893e08cc410876c816301ec01f85130d02) (q (ReplayFast.packedGroup 6 0x110c05e405f806200bc011826104de2b44125816b00be298c22384990e59017e1c8886d0a86216c39640558e6e1c9c1ff80a6804b0174067802300620b540128391046e0144017805507e221541be82bd0a86017c0a580830125015602e80cf004600c416a8025046e014449d809100aa024e049820d01c620543de87990db601ac3ed409393d21db202ac02300620e44017826104de2b4402a86bf0e16092c1ad82590e820a1c0e382a314c61e22048c6d30f221edc0e08a6b0fa61da403582928107098413785ff15a100961c884830049017e3ea80e30ed10156017826104de2b441d7824b0a3202e4281403180ba03b40288123046e00c43b383ff04de083428f4051805e008c1cb85531222273407682370149009616082eb05ce02440128050805f008c02a802f00be155c433405f80aa00bc11b805d00be1f6439f87e30ee2064c13780c105fa089a02fc05d019e148c12b825b04ba13f402f826f0182047c07e871a80bf033c3b487410e16052c1ff8173030218fc0f083b513c21a82017c02300aa0e4411b80830a0a1204017844303ee00f40ad402f804601541c8802f0e7e095c12d825d00be13f2017c02301061204282805d046e01541c8802f0f8a1e8437187df0ee20834137806b052604e40a0872307ca20d4089886d119a0d640fb82e3026a10aa017c05d00461034291825704b6097427e8275052a083413784ab087e03044a784c709a200bc29d86910d2e201c3298af3094d00be1068391076a21b43968189044e20ec2eb88070b9a17a42768293061a04f4017406b8bd217b42f78807105601f416c85bb0b9a16942658989042a223410b8561080a10242b48613095a01aa041c023046e01541c880830a46017412b825b04ba13f413a84e104de030440d805f8e0e099c1f2885080ab01740498523046e00c439a876704de030402a812307fe041202ac0310ece046c011839700621cd407187cd12220834137878d0d9e1ecc291805d019e1f2c12d84ab0e9e095c4a7825d09fa134438c805502e614ec1da81810cce11dc3fe842702b2017c02882cb05dd029600380a4813b0974384409380621f42041c73f07ea1f8a03dc0070e9d01d61b085350da1008e03a809301122bbc03a8093010614d403d87d7004621e41938259011101ee049808300ea01ec3e783e3127e041c2a1407580ea024c04e87d707fe0174119876f014f09bc060809785fa169404b89f2813b029c03a80930139029e04180750126017403d87cf07c605dc3ab820901ae04e40a080a70e41035e049805d04661dbc13787af05a60a4c2f481b101ad01d604980750fae0ffc02e814b01261cf43d78a1313ae193203ac07509fa14bc134809301d61f743d7873d00ba012c1698489041a0a843f080ef04a60a4c070875681df17a42f6882b0b76153457481ac80eb020c04980eb07c61f743d7873d00ba012c169854310b6122424f820d01de1f842398189035a01d42db876f04de035a03ac7e100ea11bc280810986f61a3419a40ef9186133c32d40eb8156024e11d809281bb096438c40c7892e093a052c0a50f99024e063808300ba024c06e80310e6a0b4c4e682370922299a06ec37301ba1ea41ff8237041a147c3b040dd86e60b4c11b849101d5024e063808300ba037427e80930e5e08341ec87a90d3e24f2049c09301de024c0258237041a188c0d7814b0b6e1da440388c08127042454280dd0e8e14bc2a9820d012605041d3409387c60e342a982930bd220ac2a783f9085a10a4452831701260d32084c10f02120482091c0310f91048601881230e69043e01887a6821300c412a839e81bb043c4e68237024e037439787a90103083404040dd821e273411b812701ba20cc190853f0a820f6c1fb84bd024207c206ec10f139a08dc09381210e6e29ac02580c101ba04e449d83f1023214740844121829603041ff82fd13e615c450940eb94ce048407541278e4e1d840908768821f08dc01887350ece1e9c060804b021e048e3e4812182962ada087c735150a1c640a0820d01b9031e041826909fa08ec169826f04c208dc1d7824b0aa6146428d816b03820e6c23a8473093607d2041c0c70fca043c04140d781ea034416787e08107031c3f28083018e1cf4063805d0fca1f7409087d701ae1eba090c0c702422b02070c13902821c841f28afb02320d6c0704121818e04843f2808384b6020a090c0c700ba0484067823e8243031c019c7e504b61d5c370825d02421c8414081530065048612d825d0eae06ec39040e180520dea063c23b01c2031c02e82370ee21cfc3d882d3044a12443f140e18476038208fc3ff13e1038608f80c701c20172077c73702960ffc3df40e185a608dc24880cf01c2285411b80e10a4603ac1ff88730d561aa412d85db0c1227cc30140eb8f521da411287d481c30384169826f04e609c439387610eba1af43b4804b029603ac248876c81d70ffc16780ef01d613d419d83450991047e11d811e81eb030407a411f95ce031c11b825b04ba09d42b280d501c6275207ac8070c5603d208dc00715e9043612d874e81db001c39a40e18a4625bc3db86a9029603b2066ca4b0eb1031e06680c704761cfa063c0cd0f620174063804b046e1dc413780c1021a1f6407082fd083904363d880c104de012c1c6820d01ba04e40a0872307ca) (ReplayFast.packedGroup 6 0x8c130806b00ca01bc03680110012001c42083f10346263c09c8093030e123402f403d846a00e401d8011001e002411880230a460984037806d00ca00f402880070a26210433f86811056214c439854d0daa131c12e863707ca049c36e8479086a1404221837b125e1b62093c039007608c413085230046144c33f882b0a9a134c510854f0d16200401c803b046214d401182610d8a00b403a806b030625fc36c88f3096e218206bc6bf045a1afc036806500de236c09385070dc204a428480bf09fe01bc0368065000e210411986b70a2e1a242e7812d07ca20d41c5837b0d920a9c06b412d8a2e1a1c2e6806d002200240078637049a228c12e86e51046150a095c06f002220741258a5d14b6203c1834129846a1aba093c12710521aba093c6bf0a0e1b840088009001e006428480bf02962aec1ff88ef0dc903b60088009001e0386003866681ab10341a0405f80be12f440e40d39376038427340bf81aa1f8c05f802501da034c09483f10e3e0964093875481cf0c9418e868d02320df41ad8a2701ce08fa04bc2f9012e03dc0138a64825303543f180ed004a21e2076c0ed0e3e09643aa80d3025203543f183e3071e204455a4129804a02fc00e40ed81aa1f8c05f80250fc21db41f58543093e09bc00387cd0a16024c3ed8513025219fc38088070d86169206ac12b0faa03b412e825b01a904ae12d8755081a02fc012812790520072076c0230f06049c095849f00061f3412b87e30a1a095438f855901d904ae093849f0f06034c12b87e307c6150a093c783024e1f5406982570fc604ac3ed81350e0204b428b413587c60e3c40880b702ea18e2096c67f100e02fc462876c825702fc3b682570fc6098c10981290e02202c2d2412987c60e3c1be82a711fd049e3c18255081a1e0c09380030f99049e38f82570fc60fc4091c40d0a1a21e2090c27d05b1047e2a48a56817f049c08f8183017d047e09180070f9a047c09382330e760d6c01287e102421f541f1818306ee1d541c582030b7a1eb2093c11f000e1f341ad800b02421f5400387cd024e0e2c094871f07ca0dec1648029063a04ac3f1825b04ae1382095c545084a0462094c0070f9a049c1c5825d0fc60f8c2a1837b0d1a0b22093c377106a1c7c1f18abc823f034c08f8123846a1c0208fc1210faa049c3f183e302461a2c34085c110a6047c38f8ab504661d544a5873b04061f6c48d87ad0a86233424f865c8247009453d4121881a000c41487cd02421f8c12e82570e3e1e0c0918127956a0fca091c40d01760fca090c40d004a20a4380814b0bce009455387e0823f096455a87548237127c22c410f929a0b1c450800c814b03cc052410785860af43d24105860e005c0068015053e0a8c1ba410183360ae42fe85b281fb17ec30e40f9800e1bea012c50d004903be212855881db0fc42a240eb87060e04062803481c3152c2a881e313f902f60c280bc8157044c08c80ab004e2c0a049c313129a024c4e440d780960b7205fc3f30fc502f60ba82a2817304ac08040ad825a032a055c35b06b20402053c11d0e65010e02182ad05c1029604086ca812f0f74523409386b20a92048c37911a20dda044c4ab0f95020e1bd838b0591020608b808d022501d6007800900222b74372406b84661ada02fc8810549016608e8a8080ab012c3894033847227b439f4031800e1bec02c800700aa00c401187cb0a221a04429868b0b82200433f882b0df61e343d98033081a08d43b382d9041a086c272829280bb06043334055800e1bec02a805984721cd202ac1030046001c3e586cf0f661bec0198031081a144433f868b0d021a1c415880110a6173412c8acf0e9e09743e8820d0526095409c813b0efa08d43b380e305b21f342b6861f00b2127c26184bd00aa13b433887a706720d2c1eb8399061610ac22883f9034101662a183e707ae070c33881330496093c223849d01f2136414540558f1a1b3c24f84c3097a139c2768671067a0e8c4dd4051801e002432f403384de001c37d82350ecd00c641480030df5008e01280330062008c26d83e300a2279c3ab405180620094019802306c214d412c8326804700cc01288790062008c012838b00a2017406780590e42096402a875680b320d411f835b1389014601280510112009401180330062014402c825900e9016616083e31195014601280510e4201640198341006101660118025006600c41c5853506c2014419387210fba20d42a188cd10da13fc1ad849f054e0af41618afb0c961164262875702ca194c24a866f15061f8453784cc80a301440198031004a156412c87570a8228f426d4051804a008c019803107160f8c12c8757017e150a019c031004a00cc3f2825d0e42017406780510eae2bec12b80bb09f900ce01280510eae00cc02c81770e790166012805900b900ce01287e515ce0094019405586ee0d6c57d4051804a096c3f24031804a02aa017c0c107fe025a012c23b00a2017411b8055004a118c02f802f010201740a5802305ae1d8c3ae83ff041a20542f485f10c5620ac3248a2b0aa221cc17f82d1099614b4300402f80ba008c0188391046e014402a802500be00bc535876900d60a4c09c893b07e221b41bb811910aa0df41ad8027057a150c00c80ad0f7101ae06087b70f221b4c2f4806b100e01f43e98227098e)))) (q (q (ReplayFast.packedGroup 6 0xb2202ec0690e9e037402e80690e9e0c84069405d80ba03dc51a87d081ef01a408640dd84b61f42069c67101ba0f7c2a0405d804601a43a7805d0ece2774137803104b620343e882590296075200fc207095e022428988470cfe1a2c340866f0d4a04842e0885309da06bc229845906860cfc1a4801f09de0ae42fa81ba80bb1f2c034874f095e1b3c3c689dd04661cd442385ed0c8a19bc35284ed09ce00c4044825b102a096444d814b067e1524139871901a6017420a40898a26211c34586810cde170442984af040e06bc22c84ed0ac6007c16d80fc80d302243e8859b0e3201a412a877c81d3114c44e815281132804034c6cf0f1a008c04487d100d215042cd83a311d60ed40b5871904c2143c0a3880d0cfe1a24100882b0c920d8a044c1830046022447b83b504ba076438c40a18a22008a046c4ab108e1a5c29d84ef0c5901a63e8853f064212f4338405d874a14b417883a30fa20ed401181030d9e080c03487cb0062017431e851107a619fc34586810d1220ac2e088530c9208142a78989123606dc2fd85430572046a02ec20300461b3c288867f0d1620ac2e0854f03da06bc13981b1008e00c202bc0f714ba017402b80e9022901a64a683130ce1015e02e805702221d3c034813900ce0984145851304661a2c39a88010729017602b874f04a61df402e808d01d1017602b874f04a61df412d87d1049e07cc02e82fb060a07340638543026a009c306818700ce08cc145405d80ae1d3c129877d04b61f4412781f3146e073a02bc05703060174067803080bb143400e405780ba0984141828100ee015c1198111028a1cd202ec77d04ae1f440b9805d0efa09840818285045602841ae88810ce212f428885430cfe062c415890a83b305cc040826500b906ce25a81b283ab062c2a0408181ee02020adc16b02b6066a0e5c167016107261ac81610fd5045e532868f022d07164a68313002902ee16080bb114200520e1c9770a7d04d60c2818302ea199c07986a1049e07cc0e18235026a2b5430641c3830a05d4333817f03061d3c37d86a104c21cd41da820303861f442188150838704340b983bb03020062043c08714310116043804482c7021c0b1409b810e026a0e0c08713f9053e043814e837f021c15941bb810e09fa0dcc08713fd06de0438940836b021c41b41b3810e17e20d8c0870b1106b6043858480c7021c03141a1810e160a0cfc0870ad1067610385bc8337005400b800d01c1065e02f802d1111065610685bc823b04dc2a040d38e96034a057c11d015d025e1ee809683270e4c3c4418b826e1dea0bec40d0741000e215800282f710b4001416d8866000a0b5c3d7000505861ea800282bb0f84001415b87ce000a0acc3e50005055e0ab800282ab0564001415187d6000a0a4c38f000504de1f1800281f70e2c00140bb89762222037c4bf00dd021e01287c10a2a19fc415862b065a0cac514896e8043106c20a80871239000e0018aa90006052409b80bb0042097407d871a810302040748112829305dc05d40fd86160ae407e834a817721ec0014009872604b2001c023105202ec3bf8009026e144c3408853000614340a4823f13460d6c0a8837b054e217422a815380ca10d428141518fb20fc444a40bb817605260018598817720a437e87d9001204dc00187510e6e143405d893b0eca2a7c47c40038a1a1f6400181550f9100260ea821f03a2001c3e4850d0fb20fc411982530efe150c0be8abf001203cc5324143840209ac149413d80ca140a09dc18900a104de00187c881cf019411840098012039a052c009014902f600480bc820f0024083413580120542058c009016104b6004815a81af002406b412b801219a2094c009144d049e004867281ff002414f40ed80120a8a074c0090d9501de004807681c3002400c865f05ee0c04181882901d2038200cc0230a26006407f83b501d903fe00480070cd2199a076c009000e199c34486490606283c0f840198cca00243448649000e199c12e86370cd20ed41f2801881d310341c781f102090346206887880870cf402140bf81a202fa06bc875017d024e0cf80be810727dc05f4075913202fa037c2bf017d01b626680be80d7112405f40658a1202fa02fc47d017d014623c80be807b11cc05f403b88e202fa01cc46f017d00de22380be805b110c05f401188c60b52007c463090d0026011803b00de01b403280370022002401c800f00a2210402f86af071e03a40ab86370eea0194037806d00a2210402f86af00760e3c0168037007203a40ab803d043a21da01ec06d001e00f202fc50d00ca01bc0368051108200b4289867f100e231446d805f019e00b410e801d00e9017e067802d043a01bc0368011001e0a2c0958331049600740e7405186c203b200cca0f003100f607f88a310a100ee008882900a200ec0088009001e0064017802c807709bc016c6bf0076141c37085130d7e01bc01e803b00da0044007800904d214bc28480bf09fe0194362802d0cfe1a2c4158801127a28842a6854f0daa134c11a823300a21adc003825504a625fc42086370c1623cc1f2883503060c24041403b807a090435f806f00da00ec01c8289046100f635f806f00da019446d80d7007200ec008800f001208c40118261046a014401e86370282263c035403d807a1b9401c803b0462) (q (ReplayFast.packedGroup 6 0x13bc21c80cb09ce13b426880c6819703e41ac844d041a1ba40bc80ac818f0cf41a388f3010e153a060c0f90046143c340885308a20a9c45040b9927e0082056c0fb026e28ba055c1370a8501f62678349067e18ac41583ff121a15442a5819109e201f40e0409782ba0052048c4b309cd01f6200812480f704fc0a681ac80c70cfc08040398a820c4c51a874c80572074189845f07e2043c4a688a106f6071400b80ec804300e43a0826f000e1d3c010807b00561d0a010c70900420d5201ec0fb03910086003874f00f61d0c03e80210a8603ac342803c8043018c37580210072008c28683b507b604dc1f6853d02961e2c4268749090a08fa031c02300c61c240ba803d018a0d6c0a389c9076a2134004874880fb1d3c01080910a7a02ac03e8749098a0c74011850d00721d7c1bd8097047d02ae048807b0e860bec18280ab07ee024424b807b0e86092c130802a8157008c28680210122068c17d853d012e25dc0348004812f0d6c09440918046008428680d30a85008629f807b0e8620cc38480390e82008c3a286b913c6144c3458689100219242a0811d06420ed40a3878b0286122c52d826105260f1c010407b8482293412a870900f6008c03186eb0a2619fc40380ac80c70fc41b080630e920e4c3a78091012e1d641f888550a860df41bb831d05860d6c53280b90155025e3a7812d0ea602443a180230a5212ac287868110a61a4c06e8a1c8123008c015812d04c21d4c07a83b507e202343ac407d8046024404b85150d16200433f854300721d0437580c1105618ac40387450d721314137845706121fb403e8227080a10240f58364815b00e44628740812f025c1bd809d86b602f204bc0910dd61ed44e38759058e0a9c01c87410046144c34485cf0d1615dc33f88070746030442f8743012e128c258809d0e4a05c4342860a813b20ac40380390e82012c09080df05c202bc1a383a8812f00e43a080230a2619fc40380c110be1d0c47b86850c1605c439288b3021602043844091804600e43a08091012e204405e8376812f008c03187590a1e1a044298753012e05241be8099854e287204bc0390e82024e0008022812300040a4406381221d4c0318543114203aa031c0910ea6008c01c8741058a09b400080628123008c16b82d300721d040008515029219fc34088071012214c461826f00721d04436837d10aa0ddc2a182a7063a13fc24f84510f161fc424a813a80e3032c098807104a100e601c87490466008c3928235032a1baa01cc0070e9e08d401c82330e4a008c375809100ca08b428b867f1056198c3a1824b02ce025a048c023000e1d3c11a803904661c9404c81750ea6059c0b480130dd61454340885301220fc440e849f08b2024c15380fb06f9024638483b101210266003874f046a00e411987250dd6025e02680938046145c34588010125013609b80fb06ee01341be4093841a008c2868977102a1504419853f064209841ed86cd14b61e2a048c2550e8501de26b819104e228842a38550807b05d44c040398eb202740118759000e1d3c3a286b90a26148c33f8689105619244a2802b04c209c4139828f0072047c4d9403982b203ec07a402b80461434086803d005605d40c2860b06b603cc41f811701ca05f40ac402b821a00f401c80230ea6145434088530cfe201c07b837b054e00ac014810310ba115408b8119029213dc078813102aa1bac03b85a501261d0201cc10d05a61d4c01e874900461434280834f09fe0d6c094800501221d6440e849f10c2122442d80388123008c28a868b0b8219fc415862b0d7229a429188d70292153420286eb098e012c0d5818900a210dc43182cf09a6063433b8385013206fa01ec0ad021a025c011817f02ea0614392860b06b603cc1bc8091107e031c350845d0d2a02d411781f9049e1d0428b84990cfe201c54782d3007902b60868acb06b604a401187530a1a044407b837d054e00a4081811902ae055405680d7047d04463a9802301ee0df41538862821b008c07b810d01f60e4c00086eb0e8208cc392814b131d04360118097025a1d4c1bb837d06b60a9c058810702ce144433f86811056214c22c8455093e13bc47288fa8207144c33f86811056214c490887281ef008c1f8815905221d6207ac37706fa0d6c0e5824a81d712ec1f440dd8df214ea01bc037093903160a48045026e02c41be40c38816000a027c35b01d901361ad82c301d9010e1f7803f81020992017c02f0dce0304289867f100e1a242e7868b100218ac358870f04de03d403e82270fda11940f58409080a115c0d689bb006a010c1db402f807e033c000804d0e12094c386804f005e004c0b38175026600c4031c14910a9013e0678185005600c40a4813706f900be06780e1008a00ba026c0cf02e6060c0c0803101c201160a48137102100fe391800104b61c2401f8149030205cc0c186370e3a20441da808c807f013c38c403d8e2e00f2017c03f0e3100061378a2d005e0ffc403862b10562bcc14d87ed10e6154444680c5018613c4296852b0442144c1c081eb0d1211942e786491226104c06e81a100c603ac0e085790b660c441708045009a00040cc40dd87fe20ac43985130d121924296880715e618ac14d85510a561fb4062888d044207ac489814d0831034e4bb813680d3002c1bb837b01f6) (ReplayFast.packedGroup 6 0x1b8c0a580a707fe106417f827304e218ac03e820d06921f9c01a8357010d029e0a5898f0045012601180170e7e01240ca870480930b5c01180170a221a2c2e088010cfe20ac403873f0dc600dc067805b029208d43b8811704de080c12c8a9b03520a4c024818f015e053a02dc023046a00043b84017804600dc288868b1002005c05381ff04de0a4c09c82390e0a052c0a0805b00260dec0148072814f082408e4017804614443458801034600dc11c81a704de005c14982090161005e38280170296016c07d80a6816308cc00e405b86b6016a00bc141052d00360b08149001a005c00a80ed01a5029e009837680c7018c42840a580260df204dc0990219000e1f88002813303cc001401d804a0072034c35b00d10176027837680b305241be405791be036201cc3ed023500de003802f8046143401785350aaa0172018c5ed104a0282017c02f00721f2a017c02f0e6a08e40158031006e045401186cf095e2034288867f0d021a1c40388530b9a139c541823309a21d9c04d85b100ae1c440cc40578fe2114a01bc02f023a1cd2018c02f0e6a09bc1198766805f1f44017877d004600e43e585110d0e17341068059011200c427684eb093e131c267854302b603e401b40318fa2008c01c87cb00621444345868110a61a1c2e6820d00b2022402b85c113121e3436780dd01d2246c0d780e1008e025407e834b0796115202bc4ad00ae13b202cc05d132e008a02bc30b061e116201cc7d1004600bc3be850d00ba25dc01c80990a86253425f867100ae0164021409982b605ac0a88133039a0614333403980861f44017877d00ba008c286897700b2002c021831301e60544088402f8fa2008c286825504a6000c01c8031005e02e201cc023048200e439a82330ece144c484867e8073068c067877d04d2143402e8255000608344bb803904f604e4406405381320964001800700a5026612d87de80a71f2c1f882530f0220742a080d7093e008c28680990232044c1fd8053004e0c94078863311a601840af816f0916296c047873904c202944bb80c2814b082436b898f0a2e1a2c2e485c103a606a40f381bd0b86058c03d81490dfd02661f880230a1a1504052809901de225a04cc139004602c40b781670e722a7c125408d817e19fa042c0cb06ed02061ac814902c20dda039c119000501ae1ac813c80c70f74001405984b2000a01cc15102b204aa017c15107e225dc01c803080430264090401f8e7e289412d8005003e001c39a810f0101007e12e80028037055c001401382b2000e00d871d0006007c00986870b9a2a0a00fc0250a261c8200dc04300361c2c009817f01c61c1a00dc2330e0e080c00980250e42144c34585c10aee200400d80070e1e1ac40ba8185035218dc0c8818d012a08d437380d5102a26242b0855b033e164c05980588037006c12d87228037004c00380250e42062c10484cf0a261a1c2e6860e8027000c009801b0466007a00dc0070e321c1c00d80eb009e00b409e801f805e1c2a00dc209004a1c84289868b0b8206a434385cd0d02214c00386b10036061438e83c3095e0304044801f0b222694388806308b1004e00182530e1a009439080070d62004c035816f02ea059c383871d0762007c032870a8007000c08e87068007009439085130d0e173434088530d16170400386b1041a03740748637035e025400180430e3a12ac2768711143a023418a85f68007000c120820d004a001c391825f0bc200840c5807300ab03dc0e140218e46037401287210a261a1c2e6868b1002150c08d849f01ee198427384d100420a4c130824d0216049a010c0070e321ac403d816300421b9a001c70d04ae1c8c10680250e42144c34385cd0d161704400867f1056001c38c86b104d20a4c09c812f014e13b419c80850a5e153c4b883f90822053c0c58003035e03ec02a412f8e1a009439085130cfe20ac13c40a7893e009439085130e1a095c391867f105614bc003871910e602aa017c025005e1c8203ec82b1012133c482807d140a06442758887041e069425084ad0372029c0da412d81960de2095c0070fa1049600387ca82430dec065c0e90195047e00c865e822f0374074804f1595032e06e804e8103020408b402181960082038c1d100e104760bb802082372a74010411784ca008208ac1d113b904460e88a64803b0074010410f87de0082086ca3f0041042e1438020820707444e041018d66008207fc8f9004103e60e3802081ef12f401040f583ae0082075c1d1030d01860e8806081d305cc01040dd8302008206bc3df01010356023897a81a703fc1bc40cb82e60312063c541064214fc4758a5b11a5030625786f28087060c010403f8a2e1a0c447402b807e1c1401580f900461434021825901aa1b9a021c02102e600840c0865f007e1c14010802b0046143407c835b0306007437f850f0d02214c074849f038500fe07c825b04ae097401086ef0dce05cc0c080430cbd00ae060802100561c1407c825704ba1bbc373817302b2060401f812a818304bc015c0f901821bfc06384c1004200ac18c40c7815603e2060c0c1095e008c287868110a603e409b836101121ba43c281fc818303e401080ab097a04dc54e819b093e030437a80fb10a9030607c8359026e0ddc1d180210046143c34385cd0cfe20ac35686f10182))) (q (ReplayFast.packedGroup 5 0xed44298020801f096c002400d8d060242005c053023a001412e80e900160374319400b824a032c0068005003a2b7c0058099107e026c072806306f2041c18d400d824a001401287dd046a1bfc00680e901ba047c007814b012a1ce41b086d7041a263c28b82570d161e042bb85c1013220fc0d780b50082011c06d81b70b2a02ca007c235024a003437f8739004a1f7404380fb032a1eaa006c25d000b00340078011000a00dc00180230a1a15042a18109093e0d6c1ac80cb0252082424489770a2e1a2c40085c1052604e40398029064a009c02c819b009e00ac11f849500da21843d5891b0e71005600181230045001600680370046143400a82590072005c4bb813700d2001200bc0390a7e278c07b819a802b0964006803701ba00e400780cb0046004418d88dd01590046007800d006e09840088017006200545684031802e09840188037002b09641258167049a037407f803901c2049c00a4031802e09a401187770e521b043b9850f0d1615dc2e08261046a00ac0a0804b0152266c48d88b501be062410580a3016a039c0db818d0ac1005e1348261006e008c00b8235005600c43bb81950e5100c611a8003049a092c2a1809901ea059c52d8109020613fc0388230802f000c13080230a1a2b441258541047e059c4bb80c4802309bc13080110466027c568401184b20472007c00d001e004400b82390055005e00b8022802300dc0b7804c801f0034011800f0a1e00dc055849f026e03ec008868110a619741be400f80460034007802b002f1434289814b0d12192440f83b501a1004639c800f005600440a580230a1a263c4bb826104d2031c3c0401181421a1c2e68739001e00dc07d81370156127c10684e7099e21b400b806500d604dc07d886d06fa0044083401780f2008a007c00f002e00dc011850d04b2000c068400f801e00dc1c98855004604dc02c807f10da0a9c08382350022218c3b5400f802e00dc1c98855012604dc02c807f032621b415e8107001e004602680ab092a059402882e50075003e104826f00461434007801100620a4c09c825900e60184045808f05d9005e01b839310aa008c28680e901ba021402680e107da015400a400d804600dc3ef80170e7e144433f868110a601243d8803500b60d84011808901020e4c04382550f0e032c11a8085019a04b43b8815d001a032408082a704de181414584590106127c0fc403580921ec401180170a221a1c2e6868b0aee2004344867f0e7e1f7c01b8705006a03ec1b0802301120834043814104aa0a4c3c3826100f9021e009808480fb03ec06e824d021603fc332805d024e025a01ac6490f42) (q (ReplayFast.packedGroup 4 0x144a004c001004600ac37187a10e7e080c28b867f0d16202441588010b82006c03b88151312008413981a901aa00640cf818d0925001600980fb0149000601b8025000a00040048137029200e400d805c801300144bb89e30a7e005c014819a800b009c0044001804a0014000402780221e82000c02d0de21e743ae80110f42000401a82d304de145c055802701190006016879d00021d72016c023001200b409b8031803600840278030806b04dc024803d01f601040148104805b0024007802b005a002c0008727033a1d82016c02d007e010400080430069002601280050011012e10685bd0f61001600d8021009e01d40024049832e0012023c09d000900f601e8004808702ec002404180de0012016c02d000900fe02f8004807702f400240338066001201cc0b7000900d6569800480632724002402989760012013c45b000900860c28004803705d40024017897e0012009c2c10009002600b80110ee21f9438282390e7e00243d8855504de006c009801d84b2002a00dc20d0dc6145c01f867f0d0e263c26884cb105617340a3813f00ae01ec4fd81b3001500260048004802702040a48013003602940b6817b1472019c2054017819e003c11f401184b6002a007c17f0009002e0218005806e003c0058005004612ac28988f70d02) (ReplayFast.packedGroup 2 0x3802f000600140a48001008a04dc01d837680030004001801109f2000c00780050292011c1bb8137003d00160058259002a00140198002800b004400480050ee1002611a8002800b038c0004003803a00ac011800b001e00dc1048003001a002439f80050095000e0018030801b000401184cf001a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h32 h43 h44 h52 h56 h58 h63 h74 h89 h90 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u56 (R u32 Z1191 32) 56),(R u43 Z2389 43),Z3645⟩,⟨(R u7 Z340 7),Z1590,Z2681,Z3859⟩,⟨(R Z651 u69 69),(R u101 Z1898 101),(R u121 Z2942 121),Z3955⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3380,Z4059⟩⟩,⟨⟨(R u1 Z40 1),(R (R Z1363 u28 28) u59 59),Z2473,Z3707⟩,⟨(R (R Z436 u74 74) u89 89),(R u101 (R u65 Z1698 65) 101),(R u56 Z2754 56),Z3881⟩,⟨(R u7 Z716 7),(R u101 Z1939 101),(R Z3099 u122 122),Z3977⟩,⟨Z964,(R Z2274 u107 107),Z3436,Z4099⟩⟩,⟨⟨Z155,Z1447,(R u57 Z2506 57),Z3758⟩,⟨(R u43 Z503 43),Z1752,Z2797,Z3907⟩,⟨(R u32 Z770 32),(R u56 Z2027 56),(R (R (R Z3207 u94 94) u122 122) u125 125),Z4000⟩,⟨Z1053,Z2340,Z3515,Z4126⟩⟩,⟨⟨(R Z296 u69 69),Z1553,(R Z2588 u122 122),Z3791⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z1844 u44 44) u52 52),(R u56 Z2869 56),Z3934⟩,⟨(R u1 Z823 1),Z2117,Z3321,Z4038⟩,⟨(R u7 Z1135 7),Z2366,Z3599,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u56 (R u32 Z1197 32) 56),(R u63 (R u43 Z2401 43) 63),Z3656⟩,⟨Z360,(R (R Z1603 u96 96) u127 127),(R Z2699 u120 120),Z3863⟩,⟨(R u30 Z668 30),Z1905,(R u121 Z3040 121),Z3961⟩,⟨Z917,(R (R u43 Z2196 43) u59 59),Z3386,Z4082⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1372 92),Z2482,Z3715⟩,⟨Z451,Z1723,Z2760,Z3885⟩,⟨Z728,(R u37 (R u7 Z1962 7) 37),(R u57 Z3112 57),Z3983⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R u37 Z2291 37),Z3452,Z4107⟩⟩,⟨⟨Z160,(R (R Z1494 u89 89) u94 94),(R u121 Z2529 121),Z3762⟩,⟨Z520,Z1761,(R u56 Z2807 56),Z3916⟩,⟨(R u32 Z775 32),(R u56 Z2031 56),(R u63 Z3231 63),Z4005⟩,⟨Z1060,Z2345,Z3534,Z4133⟩⟩,⟨⟨(R u71 Z321 71),(R u63 (R u32 Z1557 32) 63),(R (R Z2616 u52 52) u59 59),Z3823⟩,⟨(R Z594 u74 74),Z1867,(R (R u56 Z2883 56) u64 64),Z3940⟩,⟨(R u82 (R u65 Z847 65) 82),Z2135,Z3325,Z4043⟩,⟨(R u7 Z1146 7),Z2370,Z3614,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 (R u32 Z1202 32) 56),Z2444,Z3663⟩,⟨(R u71 Z367 71),(R u32 (R u30 Z1620 30) 32),(R u37 Z2712 37),Z3873⟩,⟨(R (R Z699 u74 74) u94 94),(R u37 Z1910 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3967⟩,⟨Z924,Z2263,Z3408,Z4089⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1393 u89 89),Z2486,Z3721⟩,⟨(R Z461 u26 26),Z1727,(R u56 Z2767 56),Z3897⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z1988 71) 101),(R u57 Z3123 57),Z3988⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u101 Z2320 101),Z3501,Z4112⟩⟩,⟨⟨Z188,(R (R Z1499 u89 89) u125 125),(R (R Z2562 u52 52) u58 58),Z3776⟩,⟨Z547,Z1788,(R u63 (R u56 Z2815 56) 63),Z3922⟩,⟨Z785,(R u57 (R u43 Z2067 43) 57),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4010⟩,⟨Z1076,Z2353,Z3572,Z4138⟩⟩,⟨⟨(R u71 Z330 71),(R u63 (R u32 Z1562 32) 63),Z2642,Z3829⟩,⟨Z628,(R u37 Z1875 37),(R u57 Z2924 57),Z3946⟩,⟨(R u82 Z894 82),(R Z2142 u58 58),Z3333,Z4048⟩,⟨(R u71 Z1167 71),Z2374,Z3618,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1253 57),(R (R Z2460 u44 44) u64 64),Z3689⟩,⟨(R u1 Z401 1),(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),Z3877⟩,⟨(R (R Z704 u74 74) u94 94),(R u101 Z1933 101),(R u92 Z3085 92),Z3971⟩,⟨Z940,Z2267,Z3425,Z4093⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u92 (R u90 Z1434 90) 92),(R u57 Z2493 57),Z3739⟩,⟨Z496,Z1734,Z2772,Z3901⟩,⟨Z758,Z2011,(R u30 Z3178 30),Z3993⟩,⟨(R Z1044 u5 5),Z2332,Z3509,Z4119⟩⟩,⟨⟨Z288,(R u32 (R u30 Z1514 30) 32),(R (R (R Z2567 u18 18) u52 52) u58 58),Z3783⟩,⟨(R Z567 u28 28),Z1819,Z2845,Z3928⟩,⟨Z799,(R u121 Z2096 121),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4015⟩,⟨Z1112,Z2359,Z3578,Z4151⟩⟩,⟨⟨Z334,(R u63 Z1568 63),Z2646,Z3835⟩,⟨Z637,(R u101 Z1891 101),(R u57 Z2928 57),Z3950⟩,⟨(R u82 Z902 82),(R (R Z2167 u74 74) u122 122),Z3351,Z4054⟩,⟨(R u71 Z1175 71),Z2382,Z3633,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u32 Z1193 32),(R u63 Z2392 63),Z3647⟩,⟨(R u7 Z341 7),Z1591,Z2687,Z3860⟩,⟨Z652,(R u101 Z1899 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z3957⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3382,Z4060⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1364 u28 28) u59 59),Z2477,Z3708⟩,⟨Z441,(R u101 (R u65 Z1703 65) 101),(R u56 Z2755 56),Z3882⟩,⟨(R u7 Z720 7),(R u101 Z1940 101),(R u63 (R u57 Z3106 57) 63),Z3978⟩,⟨Z970,Z2276,Z3437,Z4100⟩⟩,⟨⟨Z156,(R u30 Z1448 30),(R u121 Z2516 121),Z3759⟩,⟨(R u43 Z509 43),Z1753,Z2799,Z3908⟩,⟨(R u32 Z772 32),(R u56 Z2028 56),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4001⟩,⟨Z1054,Z2341,Z3519,Z4127⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u32 Z1554 32),Z2594,Z3792⟩,⟨(R u92 Z578 92),Z1845,(R u56 Z2875 56),Z3935⟩,⟨(R u1 Z825 1),Z2122,Z3322,Z4039⟩,⟨(R u7 Z1137 7),Z2367,Z3602,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1199 32),(R (R Z2434 u107 107) u127 127),Z3658⟩,⟨(R u71 Z361 71),(R (R Z1604 u96 96) u127 127),Z2700,Z3864⟩,⟨(R u30 Z671 30),(R u37 Z1906 37),(R (R Z3050 u107 107) u127 127),Z3963⟩,⟨Z919,Z2260,Z3388,Z4084⟩⟩,⟨⟨(R u82 (R u65 Z71 65) 82),(R u92 Z1373 92),Z2483,Z3716⟩,⟨Z453,Z1724,(R u56 Z2764 56),Z3886⟩,⟨(R u71 Z733 71),(R u37 (R u7 Z1971 7) 37),(R u63 (R u57 Z3116 57) 63),Z3985⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z2299,Z3460,Z4108⟩⟩,⟨⟨Z161,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2537,Z3763⟩,⟨(R Z541 u107 107),Z1763,(R u63 (R u56 Z2808 56) 63),Z3918⟩,⟨(R u32 Z777 32),Z2033,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4006⟩,⟨Z1064,Z2346,Z3540,Z4134⟩⟩,⟨⟨(R u71 Z322 71),(R u32 Z1558 32),(R (R Z2618 u52 52) u59 59),Z3826⟩,⟨Z599,Z1868,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3941⟩,⟨(R u65 Z849 65),(R (R Z2138 u44 44) u58 58),Z3327,Z4044⟩,⟨(R u7 Z1148 7),Z2371,Z3615,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1248 57),(R (R Z2456 u44 44) u64 64),Z3665⟩,⟨(R u71 Z369 71),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2722,Z3874⟩,⟨(R (R Z701 u74 74) u94 94),(R u37 Z1911 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3968⟩,⟨Z926,Z2264,Z3412,Z4090⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u92 (R u90 Z1422 90) 92),Z2487,Z3722⟩,⟨(R Z465 u26 26),Z1728,(R u56 Z2768 56),Z3898⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z3124 57),Z3989⟩,⟨Z1023,(R Z2325 u125 125),Z3505,Z4114⟩⟩,⟨⟨Z247,(R u32 (R u30 Z1502 30) 32),(R (R (R Z2563 u18 18) u52 52) u58 58),Z3778⟩,⟨Z548,(R Z1813 u107 107),(R u63 Z2817 63),Z3925⟩,⟨Z788,(R u57 Z2070 57),Z3302,Z4011⟩,⟨(R Z1099 u18 18),Z2355,Z3574,Z4147⟩⟩,⟨⟨(R u71 Z331 71),(R u63 (R u32 Z1563 32) 63),Z2643,Z3830⟩,⟨Z631,(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),Z3947⟩,⟨(R u90 (R u82 Z895 82) 90),(R (R Z2143 u44 44) u58 58),Z3335,Z4051⟩,⟨(R u71 Z1169 71),Z2375,Z3619,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨Z35,(R Z1256 u26 26),(R (R Z2461 u44 44) u64 64),Z3690⟩,⟨Z410,(R u37 (R u1 Z1677 1) 37),(R u101 Z2745 101),Z3878⟩,⟨(R u7 Z710 7),(R u101 Z1936 101),(R u92 Z3096 92),Z3973⟩,⟨Z943,Z2269,Z3430,Z4094⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u92 (R u90 Z1435 90) 92),(R u57 Z2497 57),Z3742⟩,⟨(R u43 Z497 43),Z1735,Z2784,Z3902⟩,⟨(R u32 Z761 32),Z2022,(R (R Z3179 u58 58) u64 64),Z3994⟩,⟨(R Z1046 u5 5),Z2333,Z3510,Z4121⟩⟩,⟨⟨Z290,(R u32 (R u30 Z1515 30) 32),(R u82 Z2580 82),Z3784⟩,⟨(R (R Z569 u28 28) u44 44),Z1831,(R (R Z2856 u120 120) u127 127),Z3929⟩,⟨(R Z805 u96 96),(R u121 Z2100 121),Z3317,Z4034⟩,⟨(R u82 Z1114 82),Z2361,Z3579,Z4153⟩⟩,⟨⟨(R u7 Z335 7),(R u63 Z1569 63),Z2675,Z3837⟩,⟨Z641,(R u101 Z1892 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3951⟩,⟨(R u82 Z903 82),(R (R Z2168 u74 74) u122 122),Z3353,Z4055⟩,⟨Z1177,(R u43 Z2383 43),Z3635,Z1177⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1194,(R u63 (R u43 Z2394 43) 63),Z3651⟩,⟨(R u7 Z343 7),(R (R Z1601 u96 96) u127 127),Z2689,Z3861⟩,⟨(R u30 Z655 30),(R u101 Z1901 101),(R u121 Z3027 121),Z3958⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3384,Z4062⟩⟩,⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z1365 u28 28) u59 59),Z2480,Z3710⟩,⟨Z444,(R u101 (R u65 Z1704 65) 101),(R u56 Z2757 56),Z3883⟩,⟨(R u7 Z722 7),(R u101 Z1941 101),(R u57 Z3110 57),Z3980⟩,⟨Z976,(R u37 Z2278 37),Z3439,Z4104⟩⟩,⟨⟨Z157,(R u30 Z1451 30),(R u121 Z2519 121),Z3760⟩,⟨(R u43 Z512 43),Z1755,(R Z2802 u120 120),Z3913⟩,⟨Z773,Z2029,(R (R Z3210 u94 94) u122 122),Z4003⟩,⟨Z1056,Z2342,Z3524,Z4128⟩⟩,⟨⟨(R u71 Z319 71),(R u32 Z1555 32),Z2613,Z3801⟩,⟨(R u92 Z582 92),Z1847,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3936⟩,⟨(R u82 (R u65 Z840 65) 82),Z2124,Z3323,Z4040⟩,⟨(R u7 Z1139 7),Z2368,Z3604,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 (R u32 Z1200 32) 56),Z2435,Z3660⟩,⟨(R u71 Z362 71),(R u32 (R u30 Z1608 30) 32),(R u37 Z2703 37),Z3866⟩,⟨Z674,(R u37 Z1907 37),Z3052,Z3964⟩,⟨Z921,Z2261,Z3390,Z4085⟩⟩,⟨⟨Z88,(R u92 Z1374 92),Z2484,Z3718⟩,⟨Z455,Z1725,(R u56 Z2765 56),Z3895⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1973 7) 37),(R u63 (R u57 Z3117 57) 63),Z3986⟩,⟨(R (R Z995 u28 28) u52 52),(R u101 Z2307 101),Z3469,Z4109⟩⟩,⟨⟨Z162,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2541,Z3764⟩,⟨(R Z544 u107 107),Z1765,(R u56 Z2810 56),Z3920⟩,⟨(R u32 Z778 32),(R Z2060 u120 120),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4007⟩,⟨Z1067,Z2347,Z3557,Z4135⟩⟩,⟨⟨(R u71 Z327 71),(R u32 Z1559 32),(R (R Z2619 u52 52) u59 59),Z3827⟩,⟨(R Z621 u5 5),Z1869,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3943⟩,⟨(R u65 Z856 65),(R (R Z2140 u44 44) u58 58),Z3328,Z4045⟩,⟨(R u7 Z1149 7),Z2372,Z3616,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1250 57),(R (R Z2458 u44 44) u64 64),Z3666⟩,⟨Z387,Z1659,(R u101 Z2729 101),Z3875⟩,⟨(R Z702 u94 94),(R u37 Z1913 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3969⟩,⟨Z932,Z2265,Z3415,Z4091⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u92 (R u90 Z1423 90) 92),Z2488,Z3724⟩,⟨Z493,Z1729,(R u56 Z2769 56),Z3899⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1999 71) 101),Z3158,Z3990⟩,⟨Z1024,Z2329,Z3506,Z4115⟩⟩,⟨⟨(R Z269 u5 5),(R u32 (R u30 Z1503 30) 32),(R (R (R Z2565 u18 18) u52 52) u58 58),Z3780⟩,⟨Z551,(R Z1817 u107 107),(R u63 Z2821 63),Z3926⟩,⟨Z795,(R u57 Z2074 57),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4012⟩,⟨(R u82 Z1108 82),Z2356,Z3575,Z4148⟩⟩,⟨⟨(R u71 Z332 71),Z1564,Z2644,Z3832⟩,⟨Z632,(R u101 Z1889 101),(R u57 Z2926 57),Z3948⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z2164 u122 122),Z3337,Z4052⟩,⟨(R u71 Z1171 71),Z2376,Z3620,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1341,Z2464,Z3691⟩,⟨(R u65 Z424 65),(R u37 (R u1 Z1678 1) 37),(R Z2748 u125 125),Z3879⟩,⟨(R u7 Z713 7),(R u101 Z1937 101),(R u92 Z3097 92),Z3974⟩,⟨Z958,(R Z2270 u107 107),Z3432,Z4097⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u92 (R u90 Z1436 90) 92),(R u57 Z2499 57),Z3746⟩,⟨Z499,Z1749,Z2788,Z3905⟩,⟨(R u32 Z764 32),(R u56 Z2023 56),Z3198,Z3996⟩,⟨(R Z1049 u5 5),Z2335,Z3512,Z4122⟩⟩,⟨⟨Z291,(R u32 (R u30 Z1516 30) 32),(R u82 Z2583 82),Z3787⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z1842 u44 44) u52 52),(R u56 Z2862 56),Z3930⟩,⟨(R Z809 u96 96),(R u121 Z2109 121),Z3318,Z4036⟩,⟨(R u82 Z1121 82),Z2362,Z3589,Z4155⟩⟩,⟨⟨(R u7 Z338 7),(R u63 Z1571 63),Z2676,Z3854⟩,⟨Z644,(R u101 Z1895 101),(R u121 Z2936 121),Z3953⟩,⟨(R u90 (R u82 Z904 82) 90),(R (R Z2169 u74 74) u122 122),Z3359,Z4056⟩,⟨(R u32 Z1187 32),(R u63 Z2385 63),Z3639,(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 Z1195 56),(R u63 Z2398 63),Z3654⟩,⟨(R u7 Z344 7),(R (R Z1602 u96 96) u127 127),(R Z2695 u120 120),Z3862⟩,⟨(R u30 Z664 30),(R u101 (R Z1904 u69 69) 101),(R u121 Z3029 121),Z3960⟩,⟨(R u82 Z913 82),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3385,Z4063⟩⟩,⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z1366 u28 28) u59 59),Z2481,Z3712⟩,⟨Z447,Z1712,Z2758,Z3884⟩,⟨(R u7 Z723 7),Z1958,(R u57 Z3111 57),Z3982⟩,⟨(R (R Z991 u18 18) u28 28),(R u37 Z2285 37),Z3446,Z4105⟩⟩,⟨⟨Z158,Z1473,(R u121 Z2525 121),Z3761⟩,⟨Z514,Z1758,Z2806,Z3914⟩,⟨(R u32 Z774 32),(R u56 Z2030 56),(R u63 Z3225 63),Z4004⟩,⟨Z1058,Z2344,Z3528,Z4129⟩⟩,⟨⟨(R u71 Z320 71),(R u32 Z1556 32),(R (R Z2615 u52 52) u59 59),Z3803⟩,⟨(R u92 Z591 92),Z1865,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3939⟩,⟨(R u82 (R u65 Z843 65) 82),Z2126,Z3324,Z4041⟩,⟨(R u7 Z1141 7),Z2369,Z3613,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u56 Z1201 56),Z2437,Z3661⟩,⟨(R u71 Z364 71),(R u32 (R u30 Z1609 30) 32),(R u37 Z2706 37),Z3868⟩,⟨Z682,(R u37 Z1908 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3966⟩,⟨Z922,Z2262,Z3392,Z4086⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u92 Z1377 92),Z2485,Z3719⟩,⟨Z458,Z1726,(R u56 Z2766 56),Z3896⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1974 7) 37),(R u63 (R u57 Z3118 57) 63),Z3987⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R u101 Z2311 101),Z3500,Z4111⟩⟩,⟨⟨Z164,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2547,Z3775⟩,⟨Z546,(R u43 Z1773 43),(R u63 (R u56 Z2811 56) 63),Z3921⟩,⟨Z780,Z2064,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4008⟩,⟨(R Z1072 u69 69),Z2351,Z3560,Z4137⟩⟩,⟨⟨(R u71 Z328 71),(R u63 (R u32 Z1560 32) 63),Z2641,Z3828⟩,⟨Z626,Z1870,(R u57 Z2923 57),Z3944⟩,⟨(R u90 (R u82 Z892 82) 90),(R (R Z2141 u44 44) u58 58),Z3331,Z4047⟩,⟨Z1151,Z2373,Z3617,Z1151⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1251 57),(R Z2459 u64 64),Z3670⟩,⟨(R u1 Z389 1),(R u37 (R u1 Z1666 1) 37),(R u101 Z2736 101),Z3876⟩,⟨(R (R Z703 u74 74) u94 94),(R u101 Z1932 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3970⟩,⟨Z935,Z2266,Z3417,Z4092⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u92 (R u90 Z1424 90) 92),(R u57 Z2490 57),Z3733⟩,⟨Z494,Z1732,Z2770,Z3900⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z2000 71) 101),(R u30 Z3168 30),Z3992⟩,⟨Z1041,Z2330,Z3508,Z4118⟩⟩,⟨⟨Z287,(R u32 (R u30 Z1504 30) 32),(R (R Z2566 u18 18) u58 58),Z3782⟩,⟨Z557,Z1818,(R u63 Z2824 63),Z3927⟩,⟨Z797,(R u57 (R u43 Z2076 43) 57),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4014⟩,⟨(R u82 Z1109 82),Z2358,Z3577,Z4150⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u63 Z1566 63),Z2645,Z3833⟩,⟨Z635,(R u101 Z1890 101),(R u57 Z2927 57),Z3949⟩,⟨(R u90 (R u82 Z901 82) 90),(R (R Z2166 u74 74) u122 122),Z3339,Z4053⟩,⟨(R u71 Z1174 71),Z2377,Z3632,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1355,Z2471,Z3696⟩,⟨(R u65 Z431 65),(R u101 (R u65 Z1692 65) 101),Z2753,Z3880⟩,⟨(R u7 Z714 7),(R u101 Z1938 101),(R u92 Z3098 92),Z3975⟩,⟨Z961,(R Z2273 u107 107),Z3434,Z4098⟩⟩,⟨⟨Z141,(R (R u92 Z1445 92) u96 96),(R u57 Z2503 57),Z3756⟩,⟨(R u43 Z500 43),Z1750,Z2796,Z3906⟩,⟨(R u32 Z768 32),(R u56 Z2025 56),(R (R (R Z3206 u94 94) u122 122) u125 125),Z3997⟩,⟨Z1051,Z2336,Z3514,Z4123⟩⟩,⟨⟨Z293,(R u30 (R Z1525 u26 26) 30),(R u82 Z2586 82),Z3789⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1843 u44 44) u52 52),(R u56 Z2863 56),Z3933⟩,⟨Z811,(R Z2112 u107 107),Z3319,Z4037⟩,⟨Z1129,Z2365,Z3591,Z4156⟩⟩,⟨⟨(R u7 Z339 7),(R u63 Z1572 63),Z2677,Z3858⟩,⟨(R Z647 u69 69),(R u101 Z1896 101),(R u121 Z2937 121),Z3954⟩,⟨(R u90 (R u82 Z905 82) 90),(R u43 Z2188 43),Z3372,Z4058⟩,⟨(R u56 Z1189 56),(R u63 (R u43 Z2388 43) 63),Z3644,(R u56 Z1189 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
