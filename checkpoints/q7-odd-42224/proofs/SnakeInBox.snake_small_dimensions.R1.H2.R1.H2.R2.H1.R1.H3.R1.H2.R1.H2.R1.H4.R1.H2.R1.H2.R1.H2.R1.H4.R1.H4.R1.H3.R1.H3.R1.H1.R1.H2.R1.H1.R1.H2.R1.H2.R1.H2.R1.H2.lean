import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2458819 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123158187999296) (lf 286725) (lf 286725)) (lf 62125695688745) (lf 6241869907) (lf 17114783959)) (node (node (lf 5436219409) (lf 138553901154406) (lf 5436219409) (lf 5436219409)) (lf 173731159187484) (lf 15772475619) (lf 3162371)) (node (lf 1318945) (lf 56630687899719) (lf 132506789388489) (lf 3342687)) (node (lf 127005875314855) (lf 1827023) (lf 110621361578709332567638062) (lf 11274616860))) (node (node (node (lf 581639) (lf 15302418532) (lf 581639) (lf 581639)) (lf 97318390276241) (lf 12839492374438441861196) (lf 17114816747)) (node (lf 47830836387863) (lf 106115691372719) (lf 1062975421309026468) (lf 3260687)) (node (lf 53330676293649) (lf 3837319128084159954952) (lf 15906726059) (lf 1105948)) (node (lf 468400752277356552) (lf 132505178579089) (lf 62129856946225) (lf 11544100904))) (node (node (node (lf 79791760605864921497911300) (lf 138551887888456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 34638307680295) (lf 140202833862875) (lf 69827243663455)) (node (lf 1270064574955216914) (lf 35738154827808) (lf 9076870068535266394278) (lf 3326257)) (node (lf 15235113123) (lf 12175328519692063703106) (lf 139104396091627) (lf 1695879)) (node (lf 129204361715875) (lf 48934106488855) (lf 9445818464107209818288) (lf 12886310976))) (node (node (node (lf 1302673) (lf 123159664394326) (lf 1302673) (lf 1302673)) (lf 1107989974287311014) (lf 141302345490649) (lf 9408965512754617893054)) (node (lf 4228112411) (lf 1614019) (lf 7584161893) (lf 3195211)) (node (lf 15369347237) (lf 7315497029) (lf 9298240007368016167084) (lf 11274616856)) (node (lf 7449468971) (lf 6510288983) (lf 2056419) (lf 109963377180726)))) (node (node (node (node (lf 9518817198302440767492) (lf 138551351017536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62125695639569) (lf 16846151899) (lf 16577650871)) (node (node (lf 11879456905) (lf 139654889193596) (lf 11879456905) (lf 11879456905)) (lf 69823350956087) (lf 1876069) (lf 3252619)) (node (lf 35736342749209) (lf 127008023060679) (lf 1080992019110461608) (lf 3162479)) (node (lf 6715398561535624495238) (lf 62127843418185) (lf 132507192090799) (lf 548892))) (node (node (node (lf 1630343) (lf 16107724912) (lf 1630343) (lf 1630343)) (lf 132503030833297) (lf 53332690034775) (lf 2056411)) (node (lf 84023517546408279781031942) (lf 140200686117023) (lf 61029942616103) (lf 3195163)) (node (lf 123708011454609) (lf 7969930299079227113608) (lf 15772442795) (lf 1409159)) (node (lf 128105521225897) (lf 132506252353681) (lf 508967238281003056) (lf 13087604776))) (node (node (node (lf 1155085) (lf 15033172047) (lf 1155085) (lf 1155085)) (lf 279253416822489110) (lf 140202833862815) (lf 572024230805094462)) (node (lf 51131384569883) (lf 106115288670369) (lf 9076870067985174806694) (lf 3277117)) (node (lf 55528088969221) (lf 1925325) (lf 139104127639725) (lf 15033491552)) (node (lf 130304007577771) (lf 4353854988144777773078) (lf 974947) (lf 1409103))) (node (node (node (lf 1433735) (lf 138552827412566) (lf 1433735) (lf 1433735)) (lf 12953526455) (lf 1153045214564843680) (lf 141304358904033)) (node (lf 6375858207) (lf 1613893) (lf 57731139051561) (lf 3342667)) (node (lf 30239724216359) (lf 14027432077) (lf 9298240007367613317292) (lf 548888)) (node (lf 4058562945784431853606) (lf 5973401625) (lf 2023543) (lf 123157516910646)))) (node (node (node (node (lf 2483101701) (lf 1695811) (lf 2483101701) (lf 2483101701)) (lf 11216124835161333678096) (lf 1126021967331868826) (lf 8389615723)) (node (lf 1812127763) (lf 69823216672799) (lf 468429893160960036) (lf 3350935)) (node (lf 35736342732825) (lf 1646665) (lf 1925227) (lf 3309935)) (node (lf 26940786663461) (lf 53331750363153) (lf 140203773485287) (lf 1695772))) (node (node (node (lf 40133852209157) (lf 17047249022) (lf 40133852209157) (lf 40133852209157)) (lf 132504104607889) (lf 53332690001951) (lf 68727664771132)) (node (lf 18143619768329) (lf 17114325151) (lf 4353927054535982596134) (lf 3178789)) (node (lf 2617548835) (lf 647245) (lf 68727060930667) (lf 12886007872)) (node (lf 8560118005452542083208) (lf 5839151123) (lf 132507192107241) (lf 117659019165736))) (node (node (node (lf 253969) (lf 15435874383) (lf 253969) (lf 253969)) (lf 531458844581478422) (lf 9371950412022486253726) (lf 141304358953151)) (node (lf 414364153214640154) (lf 1153027620231119008) (lf 57731273498697) (lf 3350935)) (node (lf 11342749859) (lf 1925315) (lf 139104396091597) (lf 15436144742)) (node (lf 8707655931444491223180) (lf 9076798002144061571270) (lf 1007667) (lf 15302230116))) (node (node (node (lf 927837191354318982) (lf 131956428636256) (lf 927837191354318982) (lf 927837191354318982)) (lf 105565532897448) (lf 6913040483) (lf 141304224686273)) (node (lf 12819112095) (lf 11953832472922519257092) (lf 7047028777) (lf 3342673)) (node (lf 56628540203047) (lf 1062963875027648652) (lf 62129856929839) (lf 1695768)) (node (lf 11745452199) (lf 5973286937) (lf 974903) (lf 138550679928886)))) (node (node (node (node (lf 1105927) (lf 14362894422) (lf 1105927) (lf 1105927)) (lf 106114751783081) (lf 68725987057741) (lf 17114833147)) (node (lf 1237015) (lf 12953575607) (lf 130307497435301) (lf 3326221)) (node (lf 53330676293661) (lf 3837319128084159971396) (lf 7449960491) (lf 3219847)) (node (lf 26940786647049) (lf 101553901283135817486237712) (lf 9372026984762365821102) (lf 15435874332))) (node (node (node (lf 40134926016521) (lf 123158724870216) (lf 40134926016521) (lf 40134926016521)) (lf 1378131176212152338) (lf 105784551419033653416149022) (lf 17181942010)) (node (lf 48380189523976) (lf 35738356162593) (lf 131407143526599) (lf 3309863)) (node (lf 11476967587) (lf 745551) (lf 68727060930637) (lf 1597575)) (node (lf 11611234467) (lf 1728709) (lf 141303419347121) (lf 131952670539816))) (node (node (node (lf 647199) (lf 16912449615) (lf 647199) (lf 647199)) (lf 135802102669479) (lf 436900847076180048) (lf 9445881521099734106302)) (node (lf 2214846487) (lf 565315) (lf 62129454243881) (lf 3211591)) (node (lf 15369281699) (lf 5436448837) (lf 139104127590573) (lf 16912539772)) (node (lf 1433647) (lf 9076798002144061472918) (lf 549504032302579762) (lf 17047060606))) (node (node (node (lf 3288473609) (lf 131956697071716) (lf 3288473609) (lf 3288473609)) (lf 16778608794) (lf 6913024035) (lf 1157564759124345024)) (node (lf 14966579355) (lf 15369576645) (lf 128108608659625) (lf 3342685)) (node (lf 96218610196643) (lf 778319) (lf 69826438324327) (lf 15435874328)) (node (lf 16040452263) (lf 15101272265) (lf 7986798679) (lf 109964048269376))))) (node (node (node (node (node (lf 548869) (lf 125357211287616) (lf 548869) (lf 548869)) (lf 62126769446959) (lf 6376087579) (lf 17114783927)) (node (node (lf 9731940489) (lf 139653412798566) (lf 9731940489) (lf 9731940489)) (lf 1564735) (lf 15504007331) (lf 3187075)) (node (lf 18144022470681) (lf 98530627489893313900199942) (lf 132506789388457) (lf 3228009)) (node (lf 100617059360931) (lf 1958095) (lf 110621361574202983892762670) (lf 1409052))) (node (node (node (lf 1122439) (lf 15435874371) (lf 1122439) (lf 1122439)) (lf 132503030833321) (lf 12839366271999406604316) (lf 17114816731)) (node (lf 47832447000599) (lf 106115691372703) (lf 1062977070777794724) (lf 3293455)) (node (lf 87045020344130017658339344) (lf 128107668906183) (lf 16040943843) (lf 11274616839)) (node (lf 101716705222823) (lf 132506252353737) (lf 62129856913489) (lf 100066832859176))) (node (node (node (lf 110512261177481) (lf 139651399532616) (lf 110512261177481) (lf 110512261177481)) (lf 34638307680279) (lf 123710025195679) (lf 69827243663423)) (node (lf 14698143899) (lf 106115691389105) (lf 8781695141208057757862) (lf 3195187)) (node (lf 1017906985415508131) (lf 1695949) (lf 132507057873069) (lf 14362001415)) (node (lf 15771984035) (lf 47834326425623) (lf 9445818464106941382832) (lf 1409091))) (node (node (node (lf 1433745) (lf 125358687682646) (lf 1433745) (lf 1433745)) (lf 1107989974287310998) (lf 1153045214564909264) (lf 141304359002353)) (node (lf 6375596059) (lf 1630403) (lf 62129454227529) (lf 3244363)) (node (lf 1368103) (lf 7315628109) (lf 8855504637150434525356) (lf 1409048)) (node (lf 4228243495) (lf 53332287348761) (lf 2056403) (lf 12214460470)))) (node (node (node (node (lf 1335431) (lf 139650862661696) (lf 1335431) (lf 1335431)) (lf 62126769446929) (lf 14967070875) (lf 1144050110474928310)) (node (lf 14026940553) (lf 69823350956079) (lf 59930162274341) (lf 3285391)) (node (lf 53328528793625) (lf 7896134315035445444742) (lf 1049465172316979368) (lf 3211631)) (node (lf 8486285992611741450374) (lf 62128917192781) (lf 140203907735783) (lf 1597468))) (node (node (node (lf 1122313) (lf 16912449603) (lf 1122313) (lf 1122313)) (lf 106114751733905) (lf 69825498701915) (lf 2072701)) (node (lf 118209782210711) (lf 12819292335) (lf 61029808365639) (lf 3178785)) (node (lf 105563922088080) (lf 8560262138234951729288) (lf 9224444023324234498218) (lf 12214255623)) (node (lf 6789194545579406164104) (lf 8265082710607389065360) (lf 508967238280806448) (lf 109962437656616))) (node (node (node (lf 1207006482650996740) (lf 15034081376) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 531458844581576742) (lf 140202699612375) (lf 572024230804963390)) (node (lf 51131384602653) (lf 141300197695665) (lf 1908841) (lf 3309885)) (node (lf 1315073083908046852) (lf 1794255) (lf 139104396091621) (lf 15301640199)) (node (lf 130303739125925) (lf 4353827965996922093590) (lf 974899) (lf 1695916))) (node (node (node (lf 1433759) (lf 139652339056726) (lf 1433759) (lf 1433759)) (lf 12416639145) (lf 9445746397715736690848) (lf 141304358904001)) (node (lf 3468267126628559306774) (lf 55530505183301) (lf 7584161865) (lf 3178833)) (node (lf 56628003282983) (lf 15906480325) (lf 1957999) (lf 1597464)) (node (lf 11879702699) (lf 6510288969) (lf 1040503) (lf 125356540198966)))) (node (node (node (node (lf 4630585349) (lf 1597519) (lf 4630585349) (lf 4630585349)) (lf 97318524526761) (lf 68725987057755) (lf 8389615707)) (node (lf 3422740499) (lf 11732417495893667069982) (lf 486444291670442020) (lf 3178761)) (node (lf 53328528777241) (lf 40136939708425) (lf 7449976939) (lf 3342703)) (node (lf 22542605918217) (lf 62127843385361) (lf 140203773485231) (lf 14362001436))) (node (node (node (lf 40134925950981) (lf 13422420040) (lf 40134925950981) (lf 40134925950981)) (lf 8855234388183685070992) (lf 69825498701855) (lf 68726725247036)) (node (lf 48929945346057) (lf 9371810785588483047582) (lf 4353900032388126785574) (lf 3309861)) (node (lf 6644080675) (lf 630851) (lf 68726792478821) (lf 548871)) (node (lf 1400875) (lf 1761491) (lf 132507192074417) (lf 123156577386536))) (node (node (node (lf 385041) (lf 15436734566) (lf 385041) (lf 385041)) (lf 105015777091751) (lf 1843297) (lf 141304358887615)) (node (lf 414364153013288972) (lf 1153027620231053472) (lf 57731273498665) (lf 3178821)) (node (lf 125905424130211) (lf 1925339) (lf 139104396091565) (lf 16107044871)) (node (lf 1062946280693907596) (lf 8191327264458147414166) (lf 811091) (lf 15436447846))) (node (node (node (lf 1187857) (lf 138553498501216) (lf 1187857) (lf 1187857)) (lf 12752076954) (lf 7181475939) (lf 141304224555201)) (node (lf 14966595743) (lf 11953940561512599404548) (lf 108807456308923179341512744) (lf 3178845)) (node (lf 88858040197222780681601030) (lf 1695823) (lf 69826572574823) (lf 14362001432)) (node (lf 12819226795) (lf 15101272279) (lf 8523800679) (lf 139650191573046)))) (node (node (node (node (lf 73735) (lf 15033172035) (lf 73735) (lf 73735)) (lf 132503030849705) (lf 53332555702301) (lf 16980599019)) (node (lf 30238247673875) (lf 12953575599) (lf 1062977070778040516) (lf 3162383)) (node (lf 35736342700049) (lf 3246987285079943315464) (lf 16040960235) (lf 196615)) (node (lf 468400752277372964) (lf 101553901350691461298487312) (lf 9372022478413690945710) (lf 16107044892))) (node (node (node (lf 40134926082057) (lf 125357748158536) (lf 40134926082057) (lf 40134926082057)) (lf 1515685) (lf 105785658228184424664121374) (lf 16980590828)) (node (lf 396334361072549896) (lf 35738289143856) (lf 135805726941383) (lf 3178801)) (node (lf 15235063971) (lf 876623) (lf 68726792429645) (lf 13422878792)) (node (lf 129204227498147) (lf 1777861) (lf 9445818464107210014928) (lf 138549740404776))) (node (node (node (lf 647215) (lf 16913129596) (lf 647215) (lf 647215)) (lf 135802102669463) (lf 436900847076180000) (lf 9445881521099733975230)) (node (lf 4228128799) (lf 581699) (lf 7047274569) (lf 3227975)) (node (lf 11611218085) (lf 6241787981) (lf 130307497500845) (lf 17046683655)) (node (lf 3288719399) (lf 9076798001593970114710) (lf 2056439) (lf 105565330604086))) (node (node (node (lf 5435957257) (lf 138553766936676) (lf 5435957257) (lf 5435957257)) (lf 68723839311901) (lf 15504023779) (lf 1157564759124213952)) (node (lf 12819095703) (lf 15369609413) (lf 132506789404873) (lf 3211615)) (node (lf 100616656707747) (lf 909391) (lf 69826438324271) (lf 16107044888)) (node (lf 16040583343) (lf 123159866687688) (lf 7986798647) (lf 12885549120))))) (node (node (node (node (node (lf 548883) (lf 126456722931776) (lf 548883) (lf 548883)) (lf 35737416572945) (lf 4501428942933745877018) (lf 16577781975)) (node (node (lf 10805715085) (lf 138554572243056) (lf 10805715085) (lf 10805715085)) (lf 35738356211759) (lf 15772442787) (lf 3195139)) (node (lf 35736342749213) (lf 98531217785703672605851654) (lf 128108474212521) (lf 3178861)) (node (lf 127005875298467) (lf 1712209) (lf 132507192090855) (lf 12214255644))) (node (node (node (lf 1237127) (lf 15436636262) (lf 1237127) (lf 1237127)) (lf 106114751766673) (lf 12839492372788972978204) (lf 2089211)) (node (lf 47832446984211) (lf 140200686117047) (lf 1892455) (lf 3326223)) (node (lf 87046201075363972919820304) (lf 119310502125705) (lf 16846282987) (lf 11275395112)) (node (lf 97318121824393) (lf 123709085524113) (lf 62129722499121) (lf 105564391079976))) (node (node (node (lf 92368641532038) (lf 14362001487) (lf 92368641532038) (lf 92368641532038)) (lf 30239992635415) (lf 140202833862871) (lf 69826438225983)) (node (lf 14631026843) (lf 106115691389089) (lf 9076843046387410583718) (lf 3195197)) (node (lf 1351717) (lf 1679555) (lf 139104127639781) (lf 14362402902)) (node (lf 1053937981860438178) (lf 52232641372183) (lf 9445818463007429755056) (lf 1597612))) (node (node (node (lf 1695889) (lf 126458199326806) (lf 1695889) (lf 1695889)) (lf 1107986675685179542) (lf 1013431976446263456) (lf 141304359002337)) (node (lf 4228112407) (lf 1728707) (lf 7047258185) (lf 3260747)) (node (lf 30239321546787) (lf 14027432133) (lf 9298240007368015970476) (lf 12214255640)) (node (lf 7449468967) (lf 5973401673) (lf 1859795) (lf 13893025846)))) (node (node (node (node (lf 1597603) (lf 13422362691) (lf 1597603) (lf 1597603)) (lf 11215908654132681310224) (lf 14698569883) (lf 2056315)) (node (lf 11879587985) (lf 69823350956063) (lf 486445941139456068) (lf 3293443)) (node (lf 53330676293663) (lf 8486430125394151096454) (lf 1080992019110232232) (lf 3244399)) (node (lf 8486322024707362447494) (lf 53331750395921) (lf 132507192058031) (lf 13422362652))) (node (node (node (lf 22541129293829) (lf 16913031292) (lf 22541129293829) (lf 22541129293829)) (lf 132504104607913) (lf 53332690034719) (lf 68727664902236)) (node (lf 100066162565254) (lf 17114325175) (lf 61029808136231) (lf 3277089)) (node (lf 123156108132496) (lf 8560262142083443769480) (lf 1941613) (lf 12214919222)) (node (lf 8560118009301034123428) (lf 1728595) (lf 508967238012370992) (lf 11274936360))) (node (node (node (lf 11543904397) (lf 15301640271) (lf 11543904397) (lf 11543904397)) (lf 531458844581576726) (lf 8265145767599913156766) (lf 572024230268092478)) (node (lf 270233571774644236) (lf 869299194036617376) (lf 62129454243941) (lf 3326269)) (node (lf 1315106069256880132) (lf 1925327) (lf 132507057823949) (lf 15301927012)) (node (lf 792728653582860428) (lf 4353854988144777674774) (lf 1007715) (lf 14362706006))) (node (node (node (lf 1695903) (lf 125359358771296) (lf 1695903) (lf 1695903)) (lf 106115288719529) (lf 1153045214162190496) (lf 141304358772929)) (node (lf 10805829787) (lf 42336097181701) (lf 7584161833) (lf 3211601)) (node (lf 56628540153895) (lf 13758931085) (lf 62129856929895) (lf 13422362648)) (node (lf 11879702695) (lf 53332287234073) (lf 974951) (lf 126456051843126)))) (node (node (node (node (lf 2483134469) (lf 1695939) (lf 2483134469) (lf 2483134469)) (lf 106114751783085) (lf 53332555816989) (lf 8523833451)) (node (lf 5570224147) (lf 11732696719620923834398) (lf 486445941139210276) (lf 3211529)) (node (lf 35736342732817) (lf 57729796874311) (lf 7315742819) (lf 3252619)) (node (lf 26940786663433) (lf 62128917192721) (lf 140203773452463) (lf 15033171996))) (node (node (node (lf 22541666230281) (lf 13893173320) (lf 22541666230281) (lf 22541666230281)) (lf 3691405347) (lf 69825364451415) (lf 140754468946156)) (node (lf 17593863946248) (lf 1581121) (lf 4353927054535982366758) (lf 3211559)) (node (lf 3615787041520735256611) (lf 745549) (lf 68727060930661) (lf 1597447)) (node (lf 96218878664867) (lf 1794259) (lf 141303419347177) (lf 125355600674856))) (node (node (node (lf 647185) (lf 16107044943) (lf 647185) (lf 647185)) (lf 105015777091735) (lf 53332690051153) (lf 141304358756543)) (node (lf 414364153214640140) (lf 1153027619828400288) (lf 7584161895) (lf 3195205)) (node (lf 11611185315) (lf 1053962173398220994) (lf 132507057627309) (lf 16107233392)) (node (lf 1062944631225090188) (lf 9076798002144061571222) (lf 811059) (lf 16107536496))) (node (node (node (lf 3288473613) (lf 139653010145376) (lf 3288473613) (lf 3288473613)) (lf 16778772650) (lf 6778806307) (lf 141303419248833)) (node (lf 10671579287) (lf 13758963909) (lf 132506789404901) (lf 3195229)) (node (lf 88859811084653856798556166) (lf 663631) (lf 62129856897071) (lf 15033171992)) (node (lf 16040452267) (lf 14564384969) (lf 8523800663) (lf 12885450816)))) (node (node (node (node (lf 188423) (lf 15033983072) (lf 188423) (lf 188423)) (lf 132504104607919) (lf 68725987057693) (lf 16980599003)) (node (lf 47830433718291) (lf 12953575583) (lf 1062977070778040484) (lf 3211535)) (node (lf 53328528744465) (lf 3837319124235667931144) (lf 15906726115) (lf 1105944)) (node (lf 468396903785332744) (lf 123709085556937) (lf 1974385) (lf 16912449564))) (node (node (node (lf 79790579942186610048679940) (lf 126457259802696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1507492) (lf 105785658223678075989245982) (lf 17181941996)) (node (lf 48380659310600) (lf 35738289143840) (lf 135805726941351) (lf 3211569)) (node (lf 11476983971) (lf 745539) (lf 13429734148749317144652) (lf 1695751)) (node (lf 15772000427) (lf 14497235140) (lf 9445818464107210014896) (lf 139649252048936))) (node (node (node (lf 9961593105864873607174) (lf 17046683727) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 105015642742935) (lf 436900846807679008) (lf 9445881521099197104318)) (node (lf 6375612447) (lf 680003) (lf 7047274537) (lf 3342663)) (node (lf 125905692598437) (lf 7315529805) (lf 139104127393965) (lf 17046757502)) (node (lf 4228259887) (lf 1777753) (lf 2023651) (lf 12214362166))) (node (node (node (lf 3288604689) (lf 139653278580836) (lf 3288604689) (lf 3288604689)) (lf 173727132655644) (lf 15772459235) (lf 1157564758318907584)) (node (lf 14966579351) (lf 1026932878649893058) (lf 132506789404841) (lf 3277151)) (node (lf 127004935774371) (lf 1712335) (lf 69826438291503) (lf 16912449560)) (node (lf 1450033) (lf 1794139) (lf 7986667575) (lf 13893107776))))) (node (node (node (node (node (lf 548899) (lf 131954281152576) (lf 548899) (lf 548899)) (lf 62126769446953) (lf 14967070931) (lf 16577781943)) (node (node (lf 14026940557) (lf 139654083887216) (lf 14026940557) (lf 14026940557)) (lf 35738356211743) (lf 8634112179769926238370) (lf 3227907)) (node (lf 53328528793629) (lf 98531217821735768159698950) (lf 132506789159081) (lf 3309933)) (node (lf 127005875364007) (lf 53331750395977) (lf 140203907735787) (lf 12885426204))) (node (node (node (lf 1368199) (lf 16107044931) (lf 1368199) (lf 1368199)) (lf 132504104607917) (lf 1826911) (lf 2056427)) (node (lf 47832447049751) (lf 140200686117039) (lf 61029942616135) (lf 3211543)) (node (lf 123708011454623) (lf 8560262142083443769540) (lf 16040943787) (lf 1409031)) (node (lf 128105521160359) (lf 132505178546321) (lf 508967238281003088) (lf 11274838056))) (node (node (node (lf 109960827576454) (lf 14362992726) (lf 109960827576454) (lf 109960827576454)) (lf 34638307581975) (lf 123710025162911) (lf 572024230805094494)) (node (lf 33537319477275) (lf 141300197744825) (lf 9076870068535266164902) (lf 3244349)) (node (lf 55528088969251) (lf 1794253) (lf 130307900350637) (lf 15033171975)) (node (lf 97318390292645) (lf 4353854988144777773126) (lf 1007735) (lf 13423181896))) (node (node (node (lf 1302663) (lf 131955757547606) (lf 1302663) (lf 1302663)) (lf 1107989974220062870) (lf 1153045214564909216) (lf 141304359002305)) (node (lf 6375596055) (lf 1859779) (lf 7047258153) (lf 3293515)) (node (lf 56627600613411) (lf 15906513101) (lf 9298226494919463764140) (lf 12885426200)) (node (lf 7449600047) (lf 48934106505241) (lf 137455464104146) (lf 117659958689846)))) (node (node (node (node (lf 13020446854) (lf 13423370312) (lf 13020446854) (lf 13020446854)) (lf 11216124826914795094032) (lf 16846119067) (lf 8523849851)) (node (lf 14027071633) (lf 69823216672815) (lf 486445941139456036) (lf 3326211)) (node (lf 18143888220177) (lf 8486466157489704943750) (lf 1080992018976014504) (lf 3285391)) (node (lf 1384489) (lf 62128917192777) (lf 140203907735727) (lf 647196))) (node (node (node (lf 22541666164741) (lf 17046683715) (lf 22541666164741) (lf 22541666164741)) (lf 132503030800529) (lf 69825498701911) (lf 68727664902204)) (node (lf 117658348609670) (lf 17114325167) (lf 4353927054535982596166) (lf 3293473)) (node (lf 1335331) (lf 8560262142083443753096) (lf 62129722712165) (lf 12885426183)) (node (lf 8560081976655523119240) (lf 6107619411) (lf 508966138500743216) (lf 13892911144))) (node (node (node (lf 13691388045) (lf 15302516836) (lf 13691388045) (lf 13691388045)) (lf 531454995955236886) (lf 9371954918371161129118) (lf 572022031244836926)) (node (lf 414348759850500108) (lf 1153027620231119024) (lf 7047274597) (lf 3277119)) (node (lf 95119098552483) (lf 1794243) (lf 132507057823917) (lf 15435874311)) (node (lf 1062946280693907620) (lf 122610110881991) (lf 1007699) (lf 15033794656))) (node (node (node (lf 1695919) (lf 126458870415456) (lf 1695919) (lf 1695919)) (lf 12953526441) (lf 1859683) (lf 141304224686305)) (node (lf 10805829783) (lf 55530236715013) (lf 62129453998121) (lf 3293521)) (node (lf 56628540137507) (lf 15906480269) (lf 69826572574827) (lf 647192)) (node (lf 12819243183) (lf 6510288921) (lf 974935) (lf 131953610063926)))) (node (node (node (node (lf 4630814725) (lf 14362001475) (lf 4630814725) (lf 4630814725)) (lf 132503030849709) (lf 68725718605853) (lf 8523833435)) (node (lf 369322658980085779) (lf 11732696719070564040734) (lf 130307766132901) (lf 3195149)) (node (lf 53328528777233) (lf 44535120453641) (lf 7449960547) (lf 3187075)) (node (lf 57727649128487) (lf 101553310987325458780586000) (lf 8855513644349823500462) (lf 15301640220))) (node (node (node (lf 40133852274697) (lf 117661166649416) (lf 40133852274697) (lf 40133852274697)) (lf 3691405331) (lf 69825364418591) (lf 140754468946156)) (node (lf 48380659310614) (lf 35738356260913) (lf 135805324288167) (lf 3227943)) (node (lf 11208532131) (lf 876621) (lf 62129722662989) (lf 1105987)) (node (lf 11745468587) (lf 14698602707) (lf 132507057856689) (lf 126455112319016))) (node (node (node (lf 385055) (lf 16107823216) (lf 385055) (lf 385055)) (lf 135802505339063) (lf 53332555735073) (lf 9445881521099734106334)) (node (lf 1302559) (lf 1597507) (lf 62129454243913) (lf 3227973)) (node (lf 125905692565667) (lf 1679437) (lf 139104127590605) (lf 16912449543)) (node (lf 1062946280693858444) (lf 9076770979996205891734) (lf 679987) (lf 16912842876))) (node (node (node (lf 2214731785) (lf 126459138850916) (lf 2214731785) (lf 2214731785)) (lf 16778772634) (lf 7181492323) (lf 1157564759124345056)) (node (lf 12819095707) (lf 125907840344261) (lf 128108608659657) (lf 3277149)) (node (lf 88859811120685952352403462) (lf 647239) (lf 69826572574767) (lf 15301640216)) (node (lf 12819226791) (lf 123709622509769) (lf 8523800631) (lf 13087801408)))) (node (node (node (node (lf 319495) (lf 15301640259) (lf 319495) (lf 319495)) (lf 106114751766697) (lf 68725718491165) (lf 2072827)) (node (lf 30238650343447) (lf 17114341567) (lf 1044961022799544484) (lf 3244303)) (node (lf 53330676293657) (lf 3837319128084159971336) (lf 16846266603) (lf 229383)) (node (lf 468400752277372936) (lf 132506252353741) (lf 62129856946257) (lf 17046683676))) (node (node (node (lf 79791760533807327459983364) (lf 131954818023496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1499191) (lf 123710025195735) (lf 2089087)) (node (lf 1269787) (lf 35738289045536) (lf 9076870068535266394310) (lf 3309873)) (node (lf 15235080355) (lf 876635) (lf 132507057873125) (lf 1105999)) (node (lf 11745452195) (lf 1761367) (lf 8892402629997261095088) (lf 12215222326))) (node (node (node (lf 1187975) (lf 17047347326) (lf 1187975) (lf 1187975)) (lf 855785096552431766) (lf 436899747296051232) (lf 9445881518900173848766)) (node (lf 2080595991) (lf 811075) (lf 57731273269289) (lf 3162443)) (node (lf 15369314469) (lf 6241755205) (lf 9298240007368016167116) (lf 229400)) (node (lf 7449485359) (lf 53332287348809) (lf 2023635) (lf 13087719478))) (node (node (node (lf 5436088337) (lf 131956831289446) (lf 5436088337) (lf 5436088337)) (lf 173731159212093) (lf 15369789603) (lf 1157563658807279808)) (node (lf 14966841503) (lf 1630279) (lf 128108608430249) (lf 3318163)) (node (lf 127005338443943) (lf 1695943) (lf 110620845065368920025317422) (lf 17046683672)) (node (lf 35737416622121) (lf 6376104027) (lf 17114783975) (lf 117660629778496))))))
set_option maxRecDepth 524288 in
private def p2458819 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160e1bd8582887b0de421e443986f210e221dc37908750bce16c82f285e30b6417840418036010201fc01b007d00f600d803c860f0084183430580420c12181c02106050e5e1ba839687370dd41cd40a9803a02a2509c2ad142501160118044808f008c02343ab86fa0eaa057c025015d02b601280ac831b009c0c6418b804e062a2cbc3830b2d06260138188889f0e0422742fd85c20bf22ccc3830b31121e173848688a30e04228444d87021132187c2e3061d0c2e171830a8b370e0c2cd430d85c60c32492c3811249232e01288ca94170e041be8a0a943315cc50bc4710961285622284669263181418484be8d431a8402e46a7801224c43534a138c06284631286608d9f19242d482010c8e16a4074820905271b3c1494a0f8146093a506c5dd09411a163428008941711944254a098ae61922503c16d0339281616f85d89407139c27688789403169c2d7856f041223524ffc1bb039d27f606e845893f7109c33048ef811a23ba4fcc47f028527de2f084c093eb11144f9c3a307ee118a10bc229042e01c24f8c1b904e91b861a0857f0dc21c6438549ef8c1202ac13149ed804a009c12f49eb8c4e06f413a49e98c1e18b24f3c5350c5927962a784a293c7189c290827493c3031413b49df853e19724eec437086a23524edc47b09ea126a355c6ab00b9276604c895c826b059409a49d780ba048c355c69b0e2e1aaa4eac54f02ba128a4e9c5910cb12746141824c87b305b42b984b487a70f4c2ef83d8939f13dc24d470f8402082414ac2950d9f1b3c02e46a18e1e1a824b7c5eb12dd27362f785f10fcd272e2aa85c093930a0c4d4875d11e1271e14f82d2938b13ec2c585c29387040416949c180560cb24dfc47b093926f60ae847b093d197e2b5864885430a8c15080708457178c32b42198456086232ec65f0bb619724ddc38f0b5d26e6280849a936f183c31849b588f6268a4d9c099084e0f524d8c6090bcd26be0a781b9039926b60dc814293570ebc21483c69353183c32546818e2e1a0400446d78e2a1b5a4d3c2830495269605180b8934717fc2c584be934317fc24185e6933f107431846e98dd20d024cec52d0c750c961d983249337177c1de499987220c7a192c3d5064a0f6a4cbc5e50991265623b84791149264e04f809b0d1126461c7832091a70ba429684a082f705ec469498f814617f4126498d860212ca4c5c225042a01c244fc20d113e01724c4c56b0b81261e1f68970930b0fb44b44983814602da34ec69d00b92606180897f88e212ba4bec05d0dd61c5c34d497b82320b024bcc15f12ef09bc11e497586da12824b9c4f5093925c61c7845e92df17c43f946e38dc60d024b6c111057925ae238848c92d3044c4b3c03b0179259628385c492c70bec25046e58dee1a2e1a0868b0dc925862f1895f85ea0fd41de495d80760fc405c493d88f613e449e495b89de0e3c18f495988f6181418484f7098922be2fd88ae92af028c4354955803a007c12749538bea183c488495184ea09cc314894f81ea03124a6c16d09be06724a5c29904ed0a5e02e82970d9f1a8438786ce929314d4317494785f60ef24a2c47b05f213dc24f4943853e19624a0c289057524fe1da83bc927b054c24e493b843601c249cc53f08fa126a49bc2f507791b7e118821d00e11a0e34186df068124d62b9842f0c9924ce238848e92631c64342492f84160e542d7492d84ee102c330492b8c1e18ba494c51b0b3207ec0fa8274913b17dc144857309b22272493c07900ee0afa492c0f90816113a327c31d00f60c62326c64f0b8e1932491c5cb0ba2192a473c66f11cd24862e88630855706dc155491f85f2126a48ec5730b4d246e33388d0923311fc24e49178dc20d02155c2ab04e9228e15788a2922b1114300865a9227187c312888891e30a6c4784911885e192a484c0ed04ee09e40788908921f199447e490d854e0aa4038490b8372073a484c1f300e1241e1d9860107ad24160b085590939240e0aa823c9203152c24e48ff861218141eb48fd8c3218e247dc5db04ed23e60ad823c91ef0be424f48f588e2133c24848f3839a073c1b7804e91e30a7403848ef83de03c403848ed86fa0dfc1964219843201c2475c151047923a614f827691cf154c31b48e585f21282471c60107a91aa638c86a8843f087c0ad826f03552386470821f0446201a470c7c1045a1f5246fc3a3065923762f283bc91b7199440048d981f2031246bc5750ada235602e83410d3a1c6437048d384c2099407d80ae91a3186431b48cf87660f5a466c61f0bcd232e07a80ac9193081c2b985a8918f10bc22d48c582220b02461c4270c8d23061d983d4917f05b425848bd87d220da45dc3b307a122e60af823c916f028c1f480b6916b17ec25885d5049d1a9636e869180ba1a4435248b3883a116a458c22705a522be0b6824a915b153c0b0849c915717ec44e48a9823e0af2453c3a908d11a26004805d0d0a1c6434e468780121a2434348a580120d0434387150dc5228e158807091430174107889f8d361c5c35d435186a2003a44ec16d09621754125489b8bfa028c1f183ca913305c42ba84b0912f0f242eb824c912b0e2c20d845e91271054214845a912322441f083eb106d224643083e51071223e1f083ef0ee5223617c83bc9117222c43b84d510f1222e27084cf10fd) (q (ReplayFast.packedGroup 6 0x7940ef819a9647160c2d64b2183be1b8258fc47309192c7641f886712b221fa58dc5d309650536340814c8ae308042b84b198b0e188432b4ad586f60ddc237847b15aa214223ac6e308ea1a1a58bc247033d2a1e36a8abf150e235258ac1ff05160aea589c4fb0c0e120c0c284c096231a7402e86850d7e084456c4095812a17621a0c53d06821c1a587c211033d2c3603e80bc96170814584c11b05812c1e085809f01752c161f88b0380760c72372c6e508452c0601d831e95ff14e43164afd80fe16ba57dc26915f308f457bc16115eb05643844af386ea0de422c495592aa1caa578c37506f6169a55ec47515792bbe3e487270f862352576c84d103e1d2c46a4aeb8c7a18e42a885410c3a2a0a574c61f0c712b9e01b80bc854709a416a82a305a12b9634d8ae38d760842358c24b146e09320a6c6b102992b8608d868c95bf11fc2504add805e05240d04adb82120af256cc1a10262067a56bc113016d15c62b885a895ab17b42574ad384d20a94130497d92fa0e5a568c85b001a1f7a567c54b0c692b3630d861d15872b1c5614acb806a043c05e4a4f949e2b262a9855d15892b1e2a58557158b215c006800e958721e44278551001a1c62550cac30aa62a82561c7d50a961f42526ca4d0f812b0608f82c0957f0a44147869c957b051c2474abb84d208f255cc10b156f039405b4ab5822202da559c035155128f63b8861b0c3a28f2530c5af14c20e5434e4ab1833600440cf4aaf80760672556c47909652aae00e801b01752aa608d80bc954f199c339887491b7236c4054aa5954a221c3378874954b1994331887095470dd41bd85ac9543156443c4a9f823e2a6a54ec2e505ce179a54dc37506f2117254cc85d0cce1fea54bc6730ce221c254ac21103352a4e1e284ae94c7181427b8a62952321243378854951f2a3c4058663100d2a3e3338671110d2a362ac863a8d4f081408d82be81531a9c0544a8b81b6037432546ab8d560492544c37b06f2191a502c2dd140929862d785a907162982543c5770c912a0e3d78a82950b14dc3714a83801a1c52151c2a30dbd2a062b985f30c8d29fe2978473091d29f62b7852f0b5126e617b89b8939f0bdc4e74a7b8c36151431d4a7985aa0b44151898a94ef13244294a75803a006c05c4a7387321a0c3754a71833e058c1328a6f813202e2536c51b0b2d29ae08f81110f2929a63f2800d0f89299e0b0823c94cb12fc26281f90b31298e184847b12b212fc0fc85990312146c09b849c94c315bc36a49118bea2442504c5f31411297e34686db060929762fd816d09a6296e23884b2827704ec2f340ff81ee03fc2084a598aa618f252bc42b0866235252ac035023a02f24cbc99707b5294e05e80b7006a264a528c02f0339025e04d8096949f1f2c3ea85511481293631c861d0c7a292e2ae854914931ff400687a8948f0e2c46a4a45884e290e17f83d2948300343844a3f840e0afa51ec00d0ed528ee006872092b700ec1f6895a946f05a451b4a39884e196a51bc165132528d61bb86a5060d08ce03082329467107408c80d09463080c29888d4945f183c4d482bd057618c406e83ff087201f43488700945b0b5c37a86889457097c13185db0c0e09d40dc818a9453089c33a82d2944f212c512c3ef0ee1286e50d884a94471dac1f4878a94430fbc3b24a1f911e21841f48774943b18a42084a1b87c2211a48bc7e107e21d92484c77f07e2210a45ec909117a1db2484c3e507e21dca474c8310eea0fc441c483187de0fac3b6482d87a60f54302830c905311f42f34825828617741334821855a207631282749033189447448158f6a14d43dc44c78c6618bc20b841f0c221b8a261c4c30bba131a409c1b703721bfc038480f87d625c23fbc0671211003e3aa800e8e931d2440747df8eb21fda3b5c71d0ed51f1639687de8f531cc43e2478b8e8a1ea239ac7510f151c8639087348e331d3438c47178eba1c5a38ac7250e291c2639487088e071cec38147398c3a286a1aac74106a91bd639f86f48da3006436842e380520b8a16bc73705ad0c3e1bf830e86170dfc185430d86fe0c3237fc7410dfd0c1e1bb8306860b0ddc182430386ee0c0a183c2db060d0c1616d830486070b6c18143558e720d52006c00d06a9003e414800e901f207400747f7905a003a3b5c76b001d1f7e3ef800e8f8b1fdc00747a99032003a3c5c825001d1cd63c5800e8e33208400747179062003a38ac7a9001d1c263e2800e8e07203c00746ff902a003a37ac813001d1b4639a800e869f0d3c00742e385c6003a16bc2d7001d0b96172800e868b0d1400742e185c2003a173c2e7001d1a3e368868e8d9b1b4436646c18da21b0234cc6d10d310d0637f834080bb1bfc02e40098dfe0022357c6ff0d5d1bbe37f86ee8dcf1c5438146b78e2a1ada36dc7150db508e638c82388dab1c6448b46858e321a12362c7190de91b0e38c86d48d471c6436246978e321a5a34dc7170d351a7e38b870886831b9c1a042398d8608e202ec6a300b91a6e34d805c8d1b1a7c02e40098d1a0022347c68f00111c3e103870e932700744c946e186f61b824cac2df132924a61c18928925b18a4496490980da242244cc5fb1131286e1da84109267133c4994177803e05da0b9c01f02e505d600f81748b030dec2c0439986ea0e622bfc37b0afd) (ReplayFast.packedGroup 6 0x92a631c6270c4a1662630c3b30bcd26b60be89ac98bf0a0c15d41d383a607342968145091d258e0ab855b12c531662a38c5898bb028c61c4c5b8aba15240064c598ab6003262bc5350929266601c899898ab01e405e4c538412080452b4c518c2e10ac323859f08b1207614f881c989f170c1b385bc988b070c6224c4d8c96079c3234c4b806a02ea624c05d0e21311e01d87e0988b189c13c4c438a7e1272620c5410c6d2886144861f0fe2288420e8784944331042178a21023e116a620c2890c4e18a4534863f12c23102510c2891441310643582890fcd30fe43e82890fd530f629d84190c6530ee3078bdf125618c429d841311a930e601d80ba986f156c2504c3582aa1f7a618c923115d26b6241814f13592ebe0b685fb00762ebc6184c3387662dda618c16d0bf600ec4578251129a067c11a8149040a07fc4c94c2f8aaa150c5684c2d837a150c2c2852a982313842d646358c3e18d25ebc5530fb12a1e2fb8a86977300d45dc4b4185b62d020bdc00b02f52cfe2428b3e8ad30dfc1c184c28ac315841a485688d9f2a243674b9584162e52543ca89150d28065788a0094630adc51848d79546235a5e7ca9b17ad2ed600d8bb4973f0b646084b9186f62e42523c375148d2d9e1bc8b9e912f17f444b4689803e1a225b1c5fd16c5272e2fe89ca967b007459e49dd86f2277255cc3ef157128b63688a2c94af0de452b4b4b8bf22d9a5a0c37916951a0616c868094770b745a0498189f228ea266c4cd13012bae3388aea946709ec5194bc78c022f1a4b9c47b12e5273e23d89ce937315344dc4a35804228d23fbc0610fed2b2627d8bce93b7152c4ed4ac78a922b22553c545158d236e55388da985719c452c4a418f9629025f1c62717c530a61b6804e861f00a4187430d80520c325dac035005e2ed2045c08b0089309e05183e315ad30961c784d70631308e0b68bb29843217c0068716983f11c4268848e8b5701fc03e85aa96cf2d9c1e54c1d8bba1272185c1810c0e0c2a60dc29904c12d5e3048bea86470f6c19183d4969710bc2158b4a861713e45ab41b180520c2a044c089008e06c260cc48302fa130252dc4d114b5305e1c8812108bd30561c8845c931b1344238898c974f2f7c5d34c1387220c82608c2eb05de2292607c60f0c8d303631282ad0cb1302e012802704c93026089841d08bd2c6e58d83ca980f15cc5994c058be60a2c2be86489807183c5044c018a6a24aa5ffc61f04ed2ff636086e897f70b841de4403880603025fcc5f7157e1a745fbc4330c952fd623884cd091d2fce2f98a1897e30e0c1c0865697df146c2cd4bed823e0fb25f5c0f5015d2fa601880bc97cf12042c284c8835b06141324089835a02240d84be58c1e267a51dc47b02a60b8c26247918f2228ea1f6c03b07da02f25f1c61f0c522b420fbc1f303ee050a5f0c559123508ae1bf83810706180411583da92eb0dbc4ba49ff8a8627fa5dbcbb7049d2f7e30885330c5d2f7620a842b08b52f6e1c7845888eb11cc23a45958bfe16525d4c41717512f6620a842b08b11a0634086d38da60bc22cac595054e19625ebc1dd08be116c04080e90d192f5635b868c97a7077c0ed84b097a318643318638965713d45954bcf8b0a1204498422d845a09bc0d64bcd80f201ec2d74bcb820202da5e4c01305e526d627a89b4973b2e743174bc7888a19a432b4bc580f601dc22e4bc396360f1a5e0c301078d28c614282870d361aec518841308322e541074a318d361aec31886330c2628c41074bbf841628c629c8a30977b10dc4d44bbb86020f325dcc11d01751a260b481650d112ede0c980b8976717ec05183e706022eca5dacb3b0d392ece1278bb18bae0f2a58bcb1701752ebe1438285033a067c0a48147040a264c34e8bad9676093a5d5c4131753184c3184ba78c6218bc1b18ba588261b8a5d1c12111a92e86102812105812e7e218842911a92e762e6848c97370c041e54b99970212325cbc28b051a23525c9c53117252e561018a3111aa2e4e308862e972315dc2b788d4971f0e3c26b891c971b044c4594b8b876622325c4c03907262e1e26b8301063d25fe26685f30ae625fa50cc4cd143126062fa857313012e1621388ba97070c144d54b818b9a18b25bfc607030a099a5bec6390b6a18ea5bdc63b0bc212725bcc38f08b92dde1eb83d101fa02b25baca090b9a12ba5b6c61516d92dce1458203057d2a162978a8496e30ecc1de4b6f8ae62824326861514ad2db630b88d496d70bac18c4b6981320f4a5b3c5d3095d2d9630b8646948f0e545234b6381460f8c4c785d707912d8618084ae96bf187431c4b5d823e0afa5adc5cf1665283e0b68a0e82f709ac0bd4b59851228225abc47b09892406281890096ab100c0684b53850e043415e4b518d0a2d3e36c8302969b07c409e81c4927708bc49d4b4b86061b6c37146a5896212bc0b586a4936702dc4d9845a8d4b1a941814b4985fa0ef25a3c39f08d92d1601780bc968717443244b41875e0ec44524b3f8386050a59ec0a1013a1a2259dc235046e1a1234ac2f10d861a524e5c0a304a10e8611483a113952ce622288ba966f164c32c4b35851217dc3254b338bea10bc3234b3182c22792597c47f11592cb610388c491af16bc2d483950716235a595c47b11592ca62c485c0964f0364073845a964b))) (q (q (ReplayFast.packedGroup 6 0x125a086c047056a216c2ce810d10be0a0424bc67d15d10a06144823f008e081c15a818f06fa0e0444e82bf10a6040423283f904e208f4023820709da063c2ce81450336058c2da85690c76125c287424194361804508410d90b617c4487884b021a09044d385ff0c02214c423816d049e028c3b8424190b617c4487884b021a011c103873d06e6093412589a302d2211c0538a3f0232048435086c905020aea086c047040e13b4408837f06e60e0c2ea82370b7605140cd81a102c605b41208853057e249c2ff810d09921a2423d80130922213a2ddc23f056a063c2b3c2710479108e2e78a80880304f40c4425d9346263c423422b82be2402023c56707060df412e8857008e16fc11587cb10961dc442d81fd06960d341a182270ffa31c4560422b8f961dc412e885706fa0e0c02385bf00ca088c11583dd07e220d402288ec8457097442b837d0706011c2df82230f5e159c42d85bb0cd2217c30786750ffa08ac3b881fd0e7a0dcc5728a27136e0b044a08b1512562c2c1b1811115161f9434886f90e26114c21181ab07f20cfc20083ff108e20d432383c7060215fa572c25d10ae0df41c180470b7619d43fe856718ee216a517c5e307b5289e1be8381058204042324a1186fe0e041ee88bb1435269e1c083831421011e023885b0acf09740e8c61f0c7506ae1bf838107e63232023c34d06960d0c2b38a271096215c11580470fca1e44408873d06e609ec5d48ae510be183c14489410c9224ac4db82bd0a26077c1b18a8b00fa2352023ca270ace0d2c1a6834318e2215c425822b04ba01941a18a2f0f5e141c13589a70f96056c023804f0dfe06ac09e81d0845717ac115866910bd28be425885715ca217c58a8c930c5e18c41b188110e7a0dcc1a5834d06862c441028a2f051a1a443808791175223542898c5f0872191a62fc4cb0a2a144c299884f0a0213d441a8b6110a528be318836310221cf41b9864b0c9228bc28989dc96230d2c1a683430ee223143c84ae584ba215c1be8381070619a42e0865d03fa317a513c567144e217c63b834b00da0d341a1879102320af4312828313c1289e22985670c560ad412e885706fa0e0c31f867b144e170253bc16d0491289e0fe834b069a0d0c63b897b0f21269e11187ca8acf159c3d787fd0b6f09bc47586fe8acf1ff412e885706fa0e0c2b385b7109516d62ed85e106fe0e0c0b1816d14ed159e3fe825d10ae0df41c185b50ace216a2dac4530b6a1f942f887fd10ae325442f89a70ee2289c55c80a309961ff42da87e50be2215c64a885f0c1e1dc42298a271572211c572864913462c442be81df10a6067c27d803b10692c4604f84cb10220dcc5da8b1103392b963b885b50fca132c3fe85f110ae325442f8453144e2ae404f873d06e60a3c639819d033600d45724c738996215c3fe8c9510be2ae4147809f162331cc52a809b013e132c42b88110e7a0dcc4c981471622213c01d8501106931ce39e8373156229545724ab990220dcc1278249051e0a445da80b893bf0f0c25949a790ae16d43f2816302da214c27a84fb08a60d0c4d385df0c0a0fec5a449a786fe0e0c26484830dfd268e1bf8381070622bc125824d10a6058c04c89968b6b1ff442b823f0ee2269c4d1884b13be211c2f78c7310be10bc2da867110b6324c4a98c4d0e7a0dcc52a8ab9052531ce1c083830cd632424efc9df0ee12fc60aa86fe93bf18241bf8381076622ec1ed83f50132257441a45678ce2159a4d3c37f07020f741f48c8e9347215c1be825d070616de33a85668b6b097442b837d0706159e63a85c084bb215c64b87cb1916159c3fe8857134616d4641852d06962b1c617825d134e214a12ecc7318f6217a115c37f07020e0c2f485eb0bda17c42f7885f10a61f94423865d17e208ac2f0825d0991159e1a5834d149e215c2968c8b134616d4427885b069a0d0c2b38c790b6e277c42f45b79346215c27d88350a5a322c2da8c990fca183c495862d18ba212c20e84131346215c27d88350a5a132c64185b7056a20441b98c89091e125423982eb0dd21b3413e4c5d86fa0e04231846907e60f74080884718ba1dc263cc18f0a16277c42f860f06960d341a18c7906fa0e041fc8462993332644298c9b1265326627d8c989937051455d4c99906a324c64c837d0702118c23483dd0202259c3b84c9986960d341a18c799932212a4d1c52d10ae268c63c866b0cea19c442f885b1096183c1a5834d06863266316841d0f2131e61be83830b8631d611387ca9347322c0c78c830a5a215c1bf834b00de0e041c187cb158e30bc63a885f134e214c4d185690906284c0c449a78ffa17b463c85d10c1a324c3f2827502da269a63ac52d10ae0d2c3e58ac7185e183c3fe8c750c5d325e2a787ca992b19ac4ef4c89828a3222649c3810706183c509885e99230a9432e4c8f908e323630488ba99171ebc42b87cb1906088c0ad8c8980ca23ca643c26b11f128461418a1097e3180c5f84c858c7e0aca641c7cb190306e437f49df87020e0c4ef4c7f846e31f604d824e98f731dc4954c798c5e31de1a58c75869a0d0c6384c738c4a17fc5f84c7184f61e424cbc605132d31be14f86670cb931b6427861f0c7615643e54c6b84de23aa634ca030f71319e611883e84a314d43f5424984a2172c1244c658c4a27c22e4c5d50b92) (ReplayFast.packedGroup 6 0x15fc3708713071a1a42639c57318e532465c88b6d0c91323e4818734991b03dc0624c8b8ae619325b4c16d09ba12d445a82ff16d1285e0b68a169913076c0ef8c839686092a485c155121500fe0cf8ab1007d32060b6898c920b13dc23d890498f7007400f824898f30d8c24a4c5b80fa316a63bc56b02c6130a63ac5d90c8612c2639c4b10b9a2a02211c423079131be2838c6e98e30eb41e34c6f874e0cb2636c0e50791317e5e2819e8b7716ec15e4c5d85f214041934c5b8102117262cca8d0f0519062e68641096130565e281a085bb0b6c16e8817085e0f1a09ec13d182930b6180878c984b007401083cc827b099c09e8274982b099c13a81f103152fc608b8c148df31be43898425067e15fa5f5c61f178d297e1bb8a5e97af107413d89b697ab051c3434bc795d218ec2a9867c835b181c0d64a79890629e25d1c00d0ed52dfe310862300192d5e1c283189643151c25049d38c42274a588c62308961982584c38506412bf6311844b0cad05fe0bf807095cb0a1410182ba9573003438c4a79830a1312522c2830ad6109c32e4a278a262c824fbc58b09fa27da512c4fd0b16130a4fbc9f7178d16462c884810991286e04c8a44943317b42f7886494270ab41334a1185d20d0a505c93b093d257e1d9895e93b72f5c31d49c98c5224ea4d1c66d134523f633388fc934f0fcc23349a38c4a24524cbc00d0e91262e1c285c0930313c4273883a92970e6422c493b85f6246e1aa800d05c1243e296891a921b003439a49018aae2342478c2f913b6052c43348ef8cce18e245cc47f0bcd228e17d855b0945226e53788ce90bf18942f3485b801a1c0a42bc14b10d1213e27884ed107d212e3318ace908f047c05b4813804a00a41eb481181ca02ea0c4c13703111ff62c584c0887b226c21e47e588be0ffc21e4219840e0b020a5c3b30295011e02382188f97011c62d47af808e31623b8c04712750a8e02382a28e83011c53c473d808e262a006c04700190a8602382a08dff011c47746df808e228a359c047121916de02389c8842f011c10b45b5808e1b7a1c1c04711e101c60238070870311ec2a7891e86ff18944d0434b89f226040444343933a1232120c4810c4e30b20a5c3f51119043655087d70a9e2212037c45b06b61172036c61f00cb2a8431d4047829604343f2806510b60d2c037806d06862f8c31c804705662782023c7710ffa019442d86650482212c08f80b70132028c0238846821b0e0c086437d86023092023c0470b3a0dfc1c083d307660fcc1ed86010cf9082e1058b0886e7082c15f41218242082c160434d8ce618e212ec26f11f107262988a8683530a0c47d406580ca1ff40a5c5b70219002600486b30295019663b825d0fca019442780470a6a204439e837309c217c431785d10b9a1844309848d069a18cc1af8285050e2e5446a8afd0581019663b87cb0b6a04343b8825d0fca057c1be81a900ca14b437f41a98bb607f40d482bb183a0a0c0e446ff8bb618bc49585d110be1804423898f050627c437f45b591f204321bec10d06fa1f941c1cc870f950df663b8047056a18ac2ce810d07020e0c0af837d03fa1f2c032852d0ee218bc49585d10c1a217c32b89a70cfe0af44c784530202211c1f98a0a86fb250415d89a710bd01963a0806d00ca204c0e7410d821a1eba1a6c0470a6a09743f288110e7a0dcc270824d05760af45ce863301b2082c101835f11a9097612e884f021a1ebc13588b884bb324c4a48046821b1f2c640810d0fca09741bf838104e609e414185e30bb616d412480990ee20f6c0518846821b043448087fc821b215c0238207056a0d340868c930c561674408873d06e60df41c0862510be19e431785390a620aec1608b150c620a3408084691096104c5d1485798ee04321a6c10d06960d341a188570ffa31c402388570ffa081c12e82bb050609da480c7cb17e22aea42bc25d1295214e29c8835883e18ca2ddc28313e1125e344824e84bb0d2c03680c482ef09ec596410d808e063c03783810706216c08687fd02ee1f942f88835109631bc30f885f092e16ec3b8825d0ba228244888853108e240446588570312100409b8275058e08f2480c06f00da09e420080ad10ad16ee3b8890102ee216c30f828304ee232c037818f04ea10043f2810d0ffa0e0c1c08c6f10be0a3c14885bb106a212c2f8873d06e605b412388531772215c34688470db610bc1e6895d060924060bb885b0c3e0a0c13b88cb00de063c13a84010fca04343fe8383070231bc42f85bb008e17c455c80a3108e215c429856918d923b630f8a8c90af0dfc1c08383132d07260e48274906b216c08687fd0ce605dc3f2837d0702118c1fc8c5d106916ee1be838107ba2894425867308c515a60b68a18892f2ba442d428184c22d5c12f4177821a1ff40bb885a8357044c22d41778532187c13a874100de01b4032834d157604e440981c4821b216c08687e502ee011c276820705020a0c30f8277092e217c02381ab0c762fac29685a90ae6214c5bf86fe82ef216c08687e50502011c103837d07020e0c30f8a1310be1dc451f81010212046c232804709da1cf41b983f90c7620d4296803b0b52067c56c85730aee2f540bb449787020e0c24b4281808e212c103838107061dc45ae82830502125e30c86030cc10a0602382b50b3a)) (q (ReplayFast.packedGroup 6 0x138462b4d43838609d23fec5ff0ff935061da888c9a7f152c0e847cb8c7a18e430e87ca9a7b14b40e84d3b8f5205543e04d398c4e323269bc3f316e134d61e483c7014e297a699c57309b205b445a4cb98c8e19340ee8b6c9583140c65c443d823e0fbc13d841d136e2b040ee8aab175218cc3188b8d08be2a6c1ae85cf0c2203a404088d50d420a5c16d86fd087934c63028c971539345e65f8aba99cb183c13d8cdf175233943174c49831e082c3eb4bbf82b20b9259cc735099e1c6256dc94502b20b8a518c0ef015d2856311841084c304dc13049f58bde0c0426d84b2915309a4130481181b62042176c03105da0c8241ac38907262eba105c7bf024305fc41a8d350be21f341f480a30f921c9c31f81211472114c33487d504162b945c986a10dfa27d431786310a72285457748359a6a0ecc300817f056a1c9c3e187c9106a19fc3e7859d023e0fbc16088a916720a0c518809918b6189421388e307b60fd456d48358cd21f5451c8ae50f062e4c10587c90f861c9c0888ba9058220d45774adb8c020f3c68b830c939b0dec624858082ff1f5c3df817f139a34d4090cadb0e4e1f0c3e487cf024222a256dca1f0e4e1f243e687cf0146047c59c4a39850e2b6a4e6c17f139a0fbc3e749cd8c021f3c69a87c90f861c9c4548ac1050628c462d8625147105fe3eb817f139a114c31f8d351a661efc3ea87cd01460fa41058d3115ca1f243e1872705820af414386a10dfa27d43178bbf17521e0a69ac27b0f0534ce2ce87270f921efc3e680a307d22ce4698c1110f052ce605d82c1057a01e41428287114128561d789f787fe0f224fac5cf0c2610ec1e4417f82fe0ecc3008b39088a180431289150cae179c15785230972165a0bfc3f3088a0ecc471860110262ce450a89f508c603bc18683a902fe27da655c547195520d65df883492e310744b84d2f87b60fd41864a1587e62852696c625135a2a724f2c50702ba0be44f2449b9276126a512c1811449212e30c884a82432b040908a3096730fcc59c4d2b8f5e1282563c23700111dc63b8822300161c22527cac7149e15043ea4d299702123a693c3b708960f5247cc8f90fb125961d3896486470f6c191830c9a4b348405e4cf9876e112c67c4ac3954e2b0c2a088789a4717f45d849f58cd227d2690c0370062341a68fc237046a229268ec781190e1e0a68dccbf0479302e605826b0e49346664387d8920b135427684eb09c21edc3d587b5120a1e820fac52703ea165a641c3551905345e2c58660956f036c55b4d13908a344a46cc40b11b1345600581bf00e1344e40b874311a92d362938b4c97fb14ec319420f9142083c3998bfc9a232f7c3e84d0f9512183c42c449188ea12420bcc179028534363be8d0b84f61d7a67bc2f719ed34263378a589a0f092c126817102de264a463c45d00de0e621f1c3e3118d341617c850502be127c2ee85e108fe2a72681c11119252d8e2178b629a030ef448dc2f5123533fe00781550fa933f617c832b01160c9a67dc5e509062fea67cc3db1196104267bc54d0945289e49589b706c60ffc5134cf587fa24ea679c627105133c634d86eb0735126e2a6849a99df18a42f34ced8a2633ae23b84ae9763028c5d84ce982220afa673c2e916e130d661a87d697632ec44c74ce58a762e5a671c2ef063931de0518b4318ee0922621c47d1885338620f834099bf081466b4cdd8bc6189c314893b0779336e314800c994b00cc65241f983862cfc29581f9031932463e5863a803f008400f84b28a5314a40a08486968717dc5a1898e9907003454e40d981b22a2c2e8824c81c715dc0b48c8281bf038c06f892304992da6475872095e717ec5b4497d86ea25f250bc5fb142d252e579894a975f326c64844e989d22eba1c6c37b071925f600d897c978717e45e14c738be631ca5bac5f316e911d616f84748c83171c3204a1789a6285a640c5fd190127de30089f68ad317cc2b44a5f8042297a637c04318dd26362fc898c90bf180c42f49bd89f226f21c0c4f50701258e23f8962962318045884afd8c022bf2509c6031425274e2ff89d28b2317fc2c84a798c0e29e2086c489021930be2a98c2e88030db417e41f183e2100262ccc590f2d336600d801f0e46081c276819e99af045416049bf967609321b9c4f9137d046e08d837282e71adc0b94cd58ac614846464cd38aae2902668c61b0c3a1e42570c55d0c7904260848ae0999f028c3e64ccd85b20b7c2464ccb846e0932664c03b033d25f601a803b12f9331e1c489dc998b183c32448df8a0e237a661c2db05be12ba4f0c3530c4e278265fccbf1983056c0a88708997f1e840aa87149233056448c4cbd990e1d8a65dc7f104d61eea358c1ff0d6132e62a785c4996f00ec27881a0996b14cc3164cb387da0e62358cc9b0d6232cc2e88bf899672cec358431b86360c8426d8306947b28f42ae876292971a4452b86f1129532c60f184b096f715645bd4caf978a02ea656c6d705e132ae23e849c9953157431d4ca78c2e10ac3254c7986be31e2591c70b1645329601c868896eb15cc5ba4ca385120af2650c2fd16e1327e23f88f6993b04c40ba4c9b86f60de43264bc387be137c1808bc2993310bc1ef8bda880b0ebc2024a059056183c5024c8d84ea323413c4c978906233264ac119192709ec15e438d948e) (ReplayFast.packedGroup 6 0x8ec57481d111da1cd4332855d188a27c40dc80f70566018c0f788f282431e64024880504a604843db8bc304e2071a090c18f0092201413d862b04a61fb43bc8111057a0a0c14488830c4a20f4090457184f6335a0f5c501123d04b60af84a2809304b4024887f0ce2220433588830ae221bc4d1852d0fa607ac09682cb12161cd2024c1eb025a012444082c70fa6187c41e404980921f4a0e4c613082618b2024c59d025a15c40f5862b0cee1de443783ef03920b2c163804907fa184c209890d0c5a14b429a887702c2073c0eb81f50f3225d45c685dd0bc227ea024c97d03d615c4437826f0f6e13b412987ed0be22144411874f114e05a41008ab1009216bc2d4838b03ce347c12540498b3a04b42b881eb0c5619dc12987ed04de1edc3bc886f09da206405f820102d2066c0a282cb0a5a075c02487990226107406748a792fa1674096857103d618ac33b863f0ef221bc1f7826f0f6e13b412987ed10a2208c3a788a7134f042c04f80b6914f291c45385390daa3554591497d8ae221bc308853112fa18b2453c5a70b5e160c104870b0e261b5434884190216117a071c28f01c507260f58349025a0b1c6b28ae104e904b60f587790ae221bc1f782530fda17c4411874f15d222044538a290f32044c20e8b8d08be109c1c28d65025a269c441860f085627a421987d306ba06f40e4827510fe0a0c161865f0b81269e40e829f0a4e1972096c86f0ef20fbc3cc8b8d121a0ff409689a7110504b64378799083a1de41f7811308be0e145c688230e9e18fc4f484330fa60d740e4887f13e604b2570c1bd0fa527ce16189f294530d5c1a488a704a61fb43bc857110de0fbc574888110461d3c3cc8113083a2e3422f8385134e220c4f48bdd08661f4c0e4887f044e04b44f9c5c10536166a0e4c60f072a0722096c22705a617042cd806300d604b24d3c4270c4a0a7c32d8601184e21924d1c97d13d1229e57488810ae221bc453897d883a1e62453c52d15d22204316860d1ace1f4c41ec9f10e6915c62b888810ce62b843e9457184a61fb40f5826f0f6e1de442888230e9e35c42b88865092e1e622b8c57110fe19d40f582530fda17c43a889a3110625f44d48427107a0b144538382907b07ac4d1888304a61fb42f88d7112fa26a4213857110fe19d413787b70ef2269c08089f3061a20f401d80bb01320fcc1e949a78ae2269c43f497d8ae221fc33a82530ea20a0c1f9897d05a62d1c51485b51aca0c3422382771727232c1e9497d850607ac6b8826f0f6e1de4080897d12ce20f24bec97d0fa528a61fb83a30cea0b4c23584470b69269e51487d281bb027c05b8ab701ba225a2b8c79903d6094c3f6826f0f6e1de442888230e9e35c42b8849710c924560878c4a892f028c2f88acb0206257405c802f122a0f2c2eb83b1092d24561828a5f0db205a45d64571922a269c2b8862d0a6a1f4c43b83b307e633746b6497d87ee0ecc6b78d6c8ae3268c44189151ae207ac12987ed04de1edc27684530ef2208c3a7841f082e2b2c0818a8717222e4c29885a7019615c44be80bc8207027c08180b6934f07ac16382c50506094c3f685f11346220c4d48427134d35c60f582530fda17c43bc875107ba0fa41f88865107a0ecc3e989a3110635bc6b68283058a0e0c4d483a5084e0b1c2354d6f92c235926b6c75113e22fea4d1c29f13452456306860f1ace220c33689149ad7076c51a4ae195c218e430e861b1219359e3078d669ad30a742da4d67853e220a684c6010cb107ae6848734838f299c3e941c5838e07ac0e2425384a609a414c8d670bb608f413087349acf094c14c827504d208f409c87349a13240c3e942538e6a094c13588ea84a720143bc87990e6a35a443787b71ace094c6844d2b876a0ee4695425388fe1f4c4b18a67037235940a1825304e934260888bc311021f4c30f89f11a120a0c51f887e9ad320143bc8d69110210f43cc4d699ad2114c31f8beb0fa535a644188050f32180c3a88779087a220430c87d3153a06e4410443d887a32526b3c7d302aa1cd2622cbe303a209e431c8c45037219bc2b14d658c52189c48643df87be0e4422c4d638f5e2b7a695c5e51a560b925e1c7d310ee1e6413d818f056a2144411874f17be1de439a811102aa06e415e823d19ca09c4410888289c714d4271848c958f133c23885f11266123400b8ac71a0d29162f684db06022912019c4f10bde05b41808bc313ea26ac25a84310baa11e423b85c9049e079c05280329ac3080410486a08067266446a869d070e1a14019831e995b005c6564cd795ca214c5ca828717452e565c98ba910a623545ca8cd6966f188459b4a4b94961f0264ec355001a0b8417283bc8327064c64e44238bea108a6afc57502d612d26aec0391ab708240cf4c0d8b1630321e7c3cf0361327e2808c9e9a7734ec11e4cc989be33226acc0f904ed355e0b68a77142e093c0f38bb4948b028c6918b4b148a0f324e4c62713913556104820111a932d63088cb49aa70e9c2e14d518c4e179a6a7c2e9127d289e30785eb1352192415d892b0b42289a6a6c60518c1352e21783cc9a930f7450f860507660c2447f88bb01fa113c2048cfb0bcd0a0614088fa99db18bc318836319da0d026a3c099142533ae2b68cea97472ea415d82bd020a2e524f1c38313c5155e2ab8ba29a8b)))) (q (q (ReplayFast.packedGroup 6 0x1644024473f937a012239dca7900910dfe1bf804887030e04024434b86960122120c24100911cde4d680488e632f9c02445958b2a0122394cb2b00911c9649880488e3b2994024460b95920122303c973009118164da80488bff273c02445b7962601222cdca630091165e4e280488b1b2684024458b927a01222c2c945009114364ac80488a1723fc0244187830e01220bec17d009106160c2804886130c2402445098b1a012227fc585009112e625c80488907120c02441818302012225bc4b7009113f62ff804889f7181402444f989fa012227bc4f9009113d627f80488993129428544c58c0e0122261c4f70091130627d8048831b12940c6418b894a062a25fc4a50b2d12f626480488977130c024448789820122240c4c5009111ee25f8048869b129444543438b160122187c4bd00910c3625d804884cf1294243421f890201220d4c47b009101a6252830e80cf12942cd4029894a1422013c4a50619009627a8048804712942864019894a182a005c71d0686006413380250e8a028c0058ab50e410066398800b0e4200943a2800b00461dac0138709043e1c94014874d04ce028c1a185f10e6e1cfc00c849700bf02e406e8d568053008c013821f0e4a00943a2826700161dac05183430be21cdc39f801914ce125c05c80dd005205b426e8a770baa2ed40f384b08053099c005826f0ed6283c392402580be06a413385f1005200941d983f310260f4c2ed8601084e23640338731069a1d642db88fa80cf06a4034806707e60ecc40986010eba00a401283d311b2109c133823f056a2cd4159860f17fe1d621aac60511f601241418c3084db066c03c819c83530d0c00587490ed609b401483550e8a1c5c300802507660f6c21381a907ea1cec4118427001623f43d4811f16f21ca2136c26704da08dc11a85d106aa1d142f8834300161dac0d487490ea2313432582910486219451680b900620fd439d475184ce09b41aa87450be20d0c005876b03521d240148025084e10cc1d983f507b61cec3028049100a099c11b82350ba2002c05b80bd048600c401b86490afa28b2136c26d00161ea43a883550e8a06a41fa873b10ee099c2f883430ed60ecc005874900ce00a4012888300921d5413387370e7e18043ae82891a49220e1d9800b0e92019c01480250c0a1d561ed8427089e2de43aa8bd11045220601d8a068ea30d543a281a907ea1cec005876b0e9209b43d488810ea22fb465f475180161ea4133876b0be20d0c43b82bf03fa0d543a281a907ea1cec1d987491106099c014802700461cdc39f80251a4200ec3a887250c0a06bc1ed84fd084e2de43aa488380160d0c05e876a9103099c11f802900160a2438b86250c0233e243fc03b196e25346b5819c84db002c3a4876b06aa1d140d483f50e7621dc013802307da09b243bc00b0ed620143a4486f82c211f4590435584ce002c3b583550e91219608e8cae90a324cc00b848c900b044c390472997a21d520d4c2670be2002c3b5874903521ca43a2472d8a6a169a0d4c029004a0f4c2138267119e2dc4302860105d201243ae8925035226a440289230c9619343ac8755049617340e884a90a5a152c246874c8e53099c0058355984e1c821a1c3430eb20f7413385f10052002c0128a23119e0f4c2ed8601084e1d744d482830f6d0d0e1a1873b07e21c721a1c72d07ba0d543a683430e52139c392435587ba00a401182f9111a0ca41da839d14f60d521a1c72d07ba002c5118029004a0ecc4678d3711fe176c174834300911cb61ee8029001600943a483e107d61d1439d83b3119e23fc2ed804916e2052c174874d16720d0e23883428e53132c014802306560be446f874d09c21d52136c725043e1ca2133c72d04da0094013800b04ce0a643d4828310a21d643b587210222302c51f875503a2154c3944851804a009c005826705321ea4141886484db1cb4005860704da0a0c14c82570f5221443ac800b10cb1c8413d800b12da1daa428c5db009208f40a288510e9a2674499485194ce1ca2136c26d0e5a214413489ec90a31c744f686070092176c012802714261d7400587a904d61c9426e806700be002c390870904ee03141a383fd009e214413d87590c76239c29688c90ea9214600581110e121cdc39f8019165a2c2c16082bd0eaa07f44738759125626dc296836303ae2e5c0b08bdf0e9909b638e872d0c121d14012802714261d740058749085e0f8413688238eb22e34390426d80161d2439689ed0c0e01242ed8025004e284c42882b504da1c9426e8823107a1d52428cbeb0e5120f6338863890471cb43048745004a009c509875d085e0f8430380490bd21cdc39f8019084631cc49a88230142078c30a86170526291c08e845c9047009c0128a810c961d44141860704cd201630286010092322c3ae47ed8ef61ee44338c670fdd1f4e312865b0f6f236413b479980ee0c7a3bcc29904e91d3e1ca8735841216ba083c38f17b23264217841b08ba2fc40838b91197216b233bc11912e1094e5c88cb90b5107be16a82d1044a0e0a0e3c2d11ad20b52090c3a700c6141c2e18bef12c901263cc81211102074457481c710de187c024880504a61fb408c87d3178e15742a4890d076a1de439a83ef016e309c4f8809910ca19543288d2f1a4d071e3e981211102187c0248253191e) (q (ReplayFast.packedGroup 6 0x15ac0508b4a91931f3c26b88710a020be459844d3929a0c4c52e40ef81de20e443684710b761ecc269884910361d243ca877511d204bc2f683550076200443987e9110205b40a48cc917a626f2077c86d01de20d640083558b761ecc11587cf1092206c3a387490f2a1dd413d811117be0af41418ce518ca21d2077c86d09ae21c43e7822710e61fa441a80ef07ea0ecc3f485bb0f66297417f8b7707a61804213892506aa21d2439c7cf04d221ca41ac7750b761ecc0b685ed09a6218450f80a314ee093c45a82830bae15ac1e484270c8a197443a405f8eea17b42dd87b31092206c4308a1f0146017a26bc4d710021e542dd87b304561f3c424881b0e9204bc0aa81b9157620743ba87e910ea25bc30780e3106a21b429a8569129227a406588c9168a294a41ac749106a08ac2dd87b309ae20043e781b9103a21d40aa8abb0fd21dd43ca897315be358c1de852d0c520f7449589e913a6032c5a248358b761ecc26b88010f9e06e440e887502aa2aec4b787e901c61dd4097879509da206c3a382e9144a21b417c89c9107223a413a89b50076040c14183fd106a0c82512c22b0b761ecc43a860f0eea13b4424881b0a6a15a44a48c5713d2032c0a488c914a5288e1f38b8689af16ec3d9822b0f2a09ec59687748443021c51142138442084c038417388e2135c6758a5b095e1b8c0f2817294470da41d549cf8a5a24aa2ddc5bb139e200250cc4fb06122dda2ddc5bb0ee927160de854703a916ee2dd887504561e5413d8a6b138a328c3f445bb8f9e08ac3ca827b14d618942dd874891932324474422d8cd61f4a0a8c15102fa13e41164a1389fa061456944c789c218bc2e6848d091e214c65684c6941f06140a14a0788fe0b9a4fdc02503521ff24f9c4fd068619624f6c1a90bcd21ce4818748845721cc30f822b0f9d274e56585eb025e1d1c40d884901c6264c6998483114e125c430422b8e9221cc115880112061f2c16389f08ab329ac05e422b90e61f3c15a822b0c3e1d2448189f104e20ab45f543258686195a115c9cf100208ac2ac886d10e61f3c64387e90eea063c3a3881b1092187c3a4812f0e6e27c41418325023614b45634559845616744e788730f9e156431e8a8d0c3219f2101c203050a0afa192c63b10e508ae3ba89d304d61fa41158861143e21c44e78801064a028c2f8828917622d0c12482ff0ad6058c25689e389f212ea2dcc3f50a1508ae1158748864b21c44398bd110e908ae4398871139e20043ba83b313a609ac3f48a6b04562334300887505120afc3e781fd0aa6242a115c22b02a20ecc2ee85e1090614a409f8ae903a209e46468b7d0b72232c20581af07b60c9401349d391d61d22115c47f0455273e6358748938b321c3e749bd817a02e40878992935b120c4d0c4c50bcd217e410852910bd03be05680fb01de0b4a468c38304ed07be2a288d083db027405c408d85a207b4077808d00e105e60df8178831b07bc4d088071346003c44388850c1e1484296826904de1dec11d879b0faa06e40c6855f06de0d9c0e682c305960b24139862d11b210742348870831b06e43dc847f0f5e25cc4fc86290bce27c44d6829b031a13ea4dac1b91919268e67f823c9343201c57489a3136a2684241800e936b21e423f800e934707bc443880713462a824d6c7ef10ce0064051858512ba20fa4d1c5eb15d224f430f84890ef60fbc4d088a710ce10bc4d687ef16c6028c4d1828f05220f34432836b05fa0c4452f49ad8c3e1de400781391575268e217845316c6028c1478291079a0f244328a5f075a0c441fd83bc934314b44998145047a0b1c4bec61f0faa293c4f8834e8a43148428f897586a6323249eca9715d107be403893d1039002e00581ee838f002c0e34973801634aa4b8c00b177d25b600589e29193002c46448838016220a411c00b104525960058d04900b002c402495980162fea023c00b008d25160058a9c8547002c151474180161d0239ec00b0e790b8600582e085cf002c173434f80160d3a1a8c00b06a10b9600582e4868b002c1a2482d801620b2150c00b05411bfe00586fe8dbf002c36f46b380161aca10bc00b042d16d600585b48707002c1c14071801601c249ec00f03721f5249ac1f509f924c620e8632921b0c0c55648ff82fa12ea47dc639159a18f2054c01d015123c62198a8b08b5239e1fa83d08da31dac201c8df0da223c2048c09108051b46368800b0c7e0ad417282e705c20d3c5fd8721022202dc38488cd03a22fac4768a4f1a6e0fe438c878b0e06133405184c50f891b463ef86d10f16239c3a4843d0e411b46368827b0e411b4600582e50dea1b4416b8bfb0e42044421e88c5016e02f415e874903ba028403c83f9172a1c0c01d88a091e3002c3b5871705ca0b9c312872102222a7442f86010f8a1e2c511898285db0e2417648e780160b941f98bfa91bf002c17082e507ba0ef22c7c58f054e1972252c1f504e9048625281208a53129429441f5894a07d2024cc0d00910dce1b980489193352402448a79a9a0122445cadb0091220e69880488ffb1ff40244877894a29b2191c4a50645208e696804890272894024480599f601223aecc77009107e625281f88eb33064024430b861601223aacc97009104f6252813c835b06b40244751894a28623a6c8f100911d164e980488b23) (ReplayFast.packedGroup 6 0x18da24bc4d709aa21cc3fd82bb025a0ecc1f989591546081c3d688eb04d6125a2e3c67315d10aee15d87750ff631ac37a44e987de1dba15dc7ad09d2135c2f687b30b8e0cec19c833100b6016402a837906f608ac323847110ba0aec576884b10a913a63fd889b09d2215244dc7fb0f5a1ecc2e384d706f20dec1ba8a810b4e243c42e47b389ba135a2e3c5cd0b8e08ac26b412d89ae0cec19c833100b6016402a87b30996137426d84d5099e1eb4419885515da0be42a5812c8f671ecc42283e10b76135a3d9c84511361eca464c4db0b75226e26b8a9109aa135c2dd83e90edd1ece26b85f90f6618e22ddc5f906f20ddc2dd4881874617122acc84509b60f942fc83790ab21fa23a3c4451a25135e440885d0c3218e4440885d0c32135c419866310aa26743a348818bd61ecc26b88330bd62a242e7888111230fc43b748818bd60cec19c833100b6016402a837906ee0f1c68984fb07661d544a248758bd6191a26bc8730ff60dec1ba887509ae130427a84c31122215243ac8730ff613f4262849710b9135e43a8845110217ac43987fb06f20ddc368876f09060fa426b848118e2179a43ac8730ff621d418483b30ede286439d840291231eb41038c111099220642e876f110219943e7488190e6135c3fd48758eea0fe2439cae9056a2a642f5867110aa21cc29687b30c7521ce19d83390662016c02c805515e213b427087ad12f22bb2438c0710b6a14242e1425395e2094a436c5fb1aad218613d8ba2898f14d426348498bf6341a41cc5fd1a6920d61f38a448417063c10540d981b603621aac5f906a9206e26f888081c717dc071449b868e126a06fc5f701bd08b614f822c90030fe468047e98bf22f0233fc4d91abd13be2778d5c8beb17d46a5448187f212022c7c66b0b1d19ee28189d488a7114c33d43fb88a60fea33ec4530cf911ae229867e8757114c1d5444f88a6113a226c4530899017e235805e88cb119402f446988d2017a233c46700bd118e231805e88db11b402f41298252017a093c12700bd10fe21f805e87e70fcc02f43f787ee017a1d4c3a900bd0e961d2805e87470e8c02f4447888e017a224c44900bd110e221805e8883110402f4445888a017a1cfc39f00bd0e761ce805e8cd319a402f446188c2017a33ac67500bd19be337805e8ccb199402f466d8cda017a339c67300bd0fe61fc805e8f9f017c1fc84810c711ece1bc837b0c1a1864323885c8f2b003437a477589ae1dba3a4c4e10b4d125e24b87e28903178c30d861d1a010dce27d8309090105760ae83728e8f13ac57843bb89e20eea2ddc3c70ab3174c11544e998561f2226bc3ef153d134e11187c8892f0a2464d43bb87e22c021aac3e517810aee26e837b06ea081c2d6422b86ee0dec25741eb95362f3c20c8ba483b7117c22d808116cd03be1c3841908bd028655b8bf680bf017c26b88710b761ecc3e7884910361d1c07782270e9221cc3ba848312161e543f480a10c52229c4308a1f092d03be02f85bb0f9e1d2424181550372240c0a1818504e1028626b88710f9e150c2aa899680bf1e543e781db0456028413d880103d603bc55d805f0fd107ae1dd886c814303bc430822b09ae16ec3d988491036028443681eb07760aec3ba8a1f10022c2c5358b450e9202dc0978b3c81430284499852d09ae21c43e7874906aa242c1138800814303bc0a280a106aa017c4008abb0fd10286050822b09ae16ec3d980ef10c218ac424881b0e8e21b40f582bb0776200433d8cdf0c7e1dd450f8a6b118a0af40cc80bb1022028c14b43bb8f9e135c438854f044e134a15dc0a109ae16ec3d984dd0bda21c40b58bd30962079c2be82bb077507ae5d485cd08ee18c4670862e81df07ac3ba80ef10e629ac40040ef81de20e42dd87b30eea00ec47480bc83d707ac43687cf09ae21c42a780ef0f9e16ec3d987e902da20e43ba8cc903fa134e485874883d716ec3d987e902da03bc41c84d709ba17b4424881b0e8e11c4269877511d200ec66481eb09d22f4c35e8b0d0421134e26988f487772004335887481df16ec3d988c910da0c441df84dd0bda206c3a3877501de1fa40b68a5d06061b6436181eb11ea24cc0ce8361005e0bc20f5c149028e1a1459d8c7c81df232443687cf01de076e0aa874881df2aec41a40a181de028443081db029623a20edc5bb0f6603bc0ed88c9107200ec3ba41db8b761ecc07781db02da1fa43e78161157620042ac877483b716ec3d980a110c207ac1fa88390eea00ec07784dd0bda06740a28cc903fa1f3c26b88710a9e076c2dd87b3014221840f583f510721dd401d80ef09ba06740a287cf09ae21c42a7846f07370eec25041db83b612c20f5c5bb0f6603bc05084dd03d60bfc2f688610f9e135c438854f044220e43ba88e9007633240ce81fd028a0e6c1748321070a17042b584b10b9a29bc1d9882d119e109c300864710e90e6e506889a8443140467e41eb81de17b43e784d710e2153c110883903d611bc25942218b761ecc188877500761f3c26b887101de153c47484b519920c7c2b581fd1315076e2b585c10442075a050c0ef077e16ec3d984dd119220e418088910f9e135c438854f091221243a3877500760c7c18e83590142005c17986c30dda02f43ca810f073502861c2803b0602137465b819d03fa076c04085c119e2))) (q (q (ReplayFast.packedGroup 6 0xe14231405987ee0162192c38304e908be1d485c2838b11041924121824e111c02f40598746111402a858f00b2017a076c22f0241011e13782cf05a2011c3fb80ed0c4e09cc11e88eb038922962d481e70435228613782cf05a2049c023489f836211ea0f9c44507a103c60eb81cf010a03c40f9489b891e24cc23789a091230d1c1a9855e853b0a0c14e83830c920ea42b5886c91030f7405e48758a52179a36ac6d51a0521ce0b684dd014622d2438c6250cb609d449a865c90db085c2e04861824e04a4038485d884a0dec37948598cca18e242ac3a900bd21361d485c083e707cc03848498a0e2202422c601088a196a419c21305623564330400b80160b3c09483828dab09ec5ef86d49027102c22747fb8cea04a409388708fc7310c505417f876613ec18488e7098205fa3e4c61f13b51ece094823105a50c9627e832489af13ec1d984d68f5b0bc434ac6d7064d010634a8040837706ec2a481ce8f2b2014453478f8d860bc20f7c61f120207bc64141738d0e0c32021c04302e5131e02184c68eeb010c4de41078086041a2b8c0430ae11dc60218ac68067010c019476f808635823a4c04315091d1e0218d548e5b010c676470f808621b237ac04319711ba60218a728dcb010c5ca46e38086218236ac04319c91aae02188a4841f010c10746a5808633c2248c04309211a8602188488d3b010c5cb469b80863292084c04302111a4602188a08d1b010c5b64475808611d2149c04305251a2e02189d68d13010c5da46838086227a305c043187518160218ba68b77010c5cf455980862fe227fc04316dd13a6021868889a7010c51d429580860a5225cc0431679110e02186a4881f010c530440d80861aaa204c043157d101e02188d48683010c1a043ad80861b921bdc0430d050de6021868a86ef010c36a437580861ba219dc0430d210ce602186a08663010c34e405d80860172197c0430d350cae0218a36864f010c371430d80861a32185c04314a50a5e021870e848b010c4ca42338086264a10dc043052d062e09b818a834b0e7c236417d8ce618f20afc129054101ae035823282bb2924096c00d0da103ee2ea824509650226206840f0bcd016e2818b2e80b3049c0384055874a04a402f404380aa13a40214055825a2164021837906ea116420e878e808704b402180550cda057202ac0430f66217433488550ff60cec19c833100b6016402a837b06ea0224576832b1546169c56a82070a5a1eb43a3815f11ca20ca044c12d10b20dec1ba874880870224426817d099621cc27384e5099e21543d688330746010c27f84d30b85010e1d183f901f606942e187710436110c021891b065d06960d283a307f203ec18685090972010c197891b0457102420385e680870fe407d804300e203cc23641a587460fe407d8c6f064e0cb417a81a50a1213fc03884430f2906962e181a5097505fe1d183f9087e0c24305891b064d05f607d817d0eea16ec42a80fb02fa0224426812d06f20ddc422822b07ba0fe41e7876f10660c2c0bf87ad079a343c051885d10261f8a115c84501f605f411583ad106508ae2dd885501f605f4044884d0746156442e84490456165c10b87c8845711c411545bb825a2164044872d1099022607d808910aa21cc302883307f20be42dd87c902c2358c37a46058c0a05843e4460582fa0cec19c833100b6016402a860507ca344c3bac559088a21723a3c15f112218161bd837706ea2b5418c88d30b4d022607d8605011220ca302c3f905f2140449c85bb0f2a23744dc45bb880e0ef2044c0fb01121eb4278831102fa156442e8445108a06c41f285bb0c0915660968d0e82ff0ddc1ba83ba82fb0cec19c833100b6016402a85eb0bde1d1c42e40898a060224281815f1886063c09680fb04d609bc3f187fb0ede17c4687885d088205fc49d867a8113057c188837b06ee022437a816302fa17b426d84b482bb1dd442e40fb90ea20cc07d815d10961ecc42e88770f2a2c6427e86010ab121de31183b508ce2564047841101da04ac03881bf103921d607d815d0746118a425c39f08c50eb61f2837906ee0dd41d6415d81f604b41bc837706ea0f741f983f9108a1dbc41981b10bde057442684e506160f34687831f0146217401d87e310261eb2185c4e50b75057646485ef025a181442540fb86f20ddc1ba885501f6211443988750bde05741ee83f90ede20cc0d885bb079a0c7c051803b0fc60c2c3d6415d90aa03ec43a884510e60dec1ba88770ff62b542d38aa30a5a081c3e487ad02c2057424e85bb0a0a0f94419487790ee1ecc42e487790aa03ec43a88450bde21cc1bc837706ea21dc045883307ca0eb61e38319075a0ba41de408b8986022a43bc85510ea21cc42a837b06ea169c551852d03fa1f240b081cf03ae07d432e86b30252021c02f4875909a04b442c88550a6a2bc4439c32b09c22132195c4d50996022c275883281170fe444582f90b0a0cac193815f01151d2629a87489097343c42e472d86f60dd439647b3825a1dd642c837906f61dd207dc12d10b20de41bd80fb10ba1dd6307887489af0c2447340fb87e60ecc47186010c4a196c32b80fb03f60aee038808f88ce023c231412d857604b4548885514b21f2224bc80109023102096c4d7057604b42ce849710ba18643008665088a196c32b81fb10ee) (ReplayFast.packedGroup 6 0x13dc47f834e802b000414484f9002a00fa036c61f124500fe4c98766802b000414483e10be20054148828f10ba13e401f8395126a243200ac00109f20054144806d028a08f43b3826f0ec101b627c885d00020a3c1488289085e0f841df85f105ba30940698b330b9a173c30b8615078e030413f8117060a1b641bb806f06be0d8c2d5849300d9045e27284eb00d9030652f868d062a0302069c5f107c210bc0008c25077e0b7400a84f910ba0a3c14882890266034c275811714be26ac06641178be20f84217800105220a3c42e80150266034c2d1845d022e138430f8c5881a70f842178c25077e0b74315857f0e1a1c2c38986db0dce1b1419d831901a6139403640d384fe13cc18283c71356034c2e9836306be124a18cc71306761c3436d838d07222e0a13fc6e108b504ce00082890ade0a0c0e8897d15d219c42a987c0802b005427384ed00d9041e0d4849c802b17c41f083bf05ba13e442e862b00020a3c1488289085e005401f894d04120e5412385ad08b216bc1e4851306c60ebc1bc86f701a500fe2178c25077e0b7401f8a5f107226ac5ad80cd8ade2e4452380c180de116420d868a807f10bc61283bf05ba041c3458b78802b26741f0842f0be230941df82dd09f221743158001051e0a44144803f129a2f14123816507920f342e783b1075e2ccc00a86d90e160c142bf8bf107be304c19b86f9002e1a3a00acbc50d521a8c36286850182005c00a827f18260c1436d870d0afe0cdc069807f08b6033421240d388b2117408b8424807f10bc1218c25077e0b7414782910512102419786bb007e034c1e483c7014a091c1088ab1033e1a1418b813308b211742ec868b08361a32069c05d0e220cbc35d86c50d461aa4186842f0b9e0ec41d78b33042203042bf83370a321ae418c819f09d2005c00a832104fe034a18cc3b10d520ebc06086a30d861a5c34d8011049e04d41e18bc904fe012c18c80d381a6115c066403f85220a3c19786bb0d260a2452f85f5048e084401f499d8be20f842178001184a0a3c148828913720cbc35d8a9500020a3c14883e1085e17c461289b9077e0b7442e824707920f341d8899d14bd26e621783e1126a30524cec001051e0a4414483e10d36068449a8865865e2b8a35cc68b084a116a27cc85d00020a3c148842f07c217c405183cd10ca297c4ae842f014617c41f083cd05fe0004121824f02c621741e485cf166615ac25d84cb051e0a44612886500ba1c4435c8a5f075e174c1df82dd051205d409884f919322e441b18683081d13e6265857f0a26123c4ce87b509f221e24cec4f7004a1ee242ec001085e0f842f8885d0146090c1e483cd049e173c2568b3290bb000421783e10be221740b684dd132e2654121c5d704860f224cac995049d265e21785d309560f1a4cac9df18e912ae2e684ab1665264e3bd89538ce22ba2491c18d0c75217600082890c7e08fc1df80190ec22174137876690bb187c475894480a31dac3b38c6b0ec100f62a5863a80032d8c21783e1077e17c463d82dd112e24443268923014e02942e786170c2a15ac12583c702c6079417f84ad09760e34265845900a20cbc02e88390d1a1a4c35c835f06421a6c01e800102e9014621785f107c2244430b8c7b077e0b743268615112e029c491824b03ca173c1e384ad071a116422e81630ad60bfc25d84cb12a601445e2811706420d7c42e46e180fe1162028c051085e0f841df82dd1222193449a85cf0c2e18541e3838d060a116436c86db06ee1c341b185af0afd00b621783e10be21c7c3c484f10066264c48888970c9a248c30b8615014e029412581e502ca1a6c1c6845906420d7c34686ab0dc2005c0164993877e0c440d883e10e3e1e2401984f1085e17c41448291051e26541e485d70b9e0ec41d7824f1666058c0b2869b0ad612ec4cb8391126a0f7c19081a106be005c35586870d1e144c2b786c71325265e3c4869b0e3e0cbc27486bb132e0e3c5ed8b9106be0c824cbc79b042200940d081490f2d2656144828f05220f8438f8789006613c421780a3048e2534345833900ba0cec5bc845b00de1b24388868d166615fc28989938df2262e13e862e929b10bc62f8935885e316a492c7870ebe00dc1f88aa8921f240c390490d9a7a16ba03bc71f0f12028c06e80b7017201dc2068b91051e1922480c0a3013e0c3411986db121923e659d89bf0496026c0b28684826b1a1c23a8147046a04d2474c1bd0a8e11f44e281cf0942089461448e58292294246ec1a9090d235601a8d5a91a70fe423645158a0a23da0edc6110c5e145428988c882b718c430881da81db346446a82b511a618ac07686790b3a1dfc46e87f3031e1d6c3cf827b1a0628e4160828503fa1f64348815b00e6239438b48dd8f3e1dfc08888d491a71dfc469880b11ba239e088879e91bb1dfc3f988dd116e21aa46ec88911ba187c54687d891bb2224076887d11ba2a941f984e10c3e1e545b884711421237644480ed11a61f2433e40ed91a61fcc3bf882f0eb6202c47c8ae9111223741ee890907d221ac11d83b314321e7c2018571110e1f6411180ed11cb06e447948dd8f3e1fcc3bf880b031e20bc3ad811104f6340c2b882c114720a1462a869091ab202c469c26f11f1138e29a8b8109c500b6104802d0341232626d8b608fef0e8c194458f884e)) (q (ReplayFast.packedGroup 6 0x5ce0518bba82df00a43df85f10f861c9c27e860109b61f340518301176605bc0b880dd079602e432783b1006205ca2fac66d0f82199462445ef89fa11ea2c1c48d163e11c42c145d9949e18f22d5c42706a915fe1a1866089630fc43b143618c0211143348b190686212c57e8a4085a320d43e642cd8c02115a130c6110c260c9a12fc5a90962169a12ec9a9084e087612e84688437109c232418b8be2137445f41378c8e19241488438815f13c4557406b8cea0b4403582ce811b0234167406b824e16d2014c0290afe02bc454860904d2097c0358a31059902be0148abb026e1c22035c029157615fc014826900d61f542da89ef0f9a035c10e81fd04361e843c18727028a062c04c876315ea0fa43e884e70336058c45484c5122a32dc56e88f5126605ac1b0832f0da501ae10d859d00d616ac2bf802904d21c2413081370c1202bc12f45ab957600a22d1c675054515fe14c802889530ecc1fa84a88a330d841ae83208387070c09c893b14821534250451787f20fcc287889e89f31b3c2d485a703ba12c6040868289570fcc5b842b98572259a0d6c3f103591216681878280531d8c3e08783022200a43e383f104360e364b387a0835b04444b3413b8cde18e2014c029027617ac2f685ef0fb21f3430c83b307ea12aa09dc7c1005204ec11d81ac83672f443ea41ad805206b40d981e98c3e25120d9c7c10ec6086c3d081ad04ca0fd43e683f903d21e0c08883110f86131430184dd0fb210bc0d9816708f22534258838d112601bc22e85790dd10996172895883d30f741f487cd076625620d6c0290ec606b41ee83ef07d212043e6814b16e20ecc30482f50bce121431c863b0cde158a0d6c7c10ec600a43c181110276086c3d081ad076618241fa81e90faa09940c2848309820dca132c6090766187c466847f0a5209e413a88d904aa0f520f4ca3f0506187c3aa88cd04ea11fc29441ad825e1f043b180290f06044409d821b0f421f0c3e681ad03d2061412d82650fb22acc30f8755076a18ec05b8a4f16e612e2132c7c10ec61e0c0888d47016d07a601487c104361e0c0d987d90ec6186408880b7013204f6156813c83671e8426e87630f8204443e18ab3036607a412dc11116890966324864d0b9a2a4a0d9c57d02d60a2c60286410c9906b609787c104361e843b187c3098a180c12d825704b21f6441281b30f062b2c0d68111168a07a625c80b6835b15f40b581ff051607a209dc23d0ec606b41ee83ef07d212043e683b30c1204ec4ac41ad84361e843b1878302222bd43e8814506221c9c5a28709025e04dc05b809904ca06b430488f512661f341b0809d0d0113ce23f85148053086c014421f898a087a10dc26b040b23ac38440298f821f5c3b1878304f61e8401487cd02960c443e88111087a1f0c39384c719261f5414186d50fb21894024c669108900a621e83f902221e8411f87c30e4e0efc1f488c5043207fc10287d50746340c25687d10daa1f6410d86030cd22044024802b033201a4014832c895b0e8c1fc808b00d23172255c9ad12b112a6184850b095222ea10fc21f1aa10f6626c83d8895303f422744a78c1e301a22cc54519a506460c885a888af0fcc46742818502306a02fc42700bd03d607a8410884b0fcc3ca441b8112104220ac41516aa116a202c1b109790f7e29d84068053122447a802905d21fda0c5c25f04c6062c26243c385d22d5a1c6c42f18e50c662f68b1a862b2adc10d41f387e60ecc30081f285db0e9403842dd82c6132c2b584a909f6237214ec3e901462ad403b425d87520e0a063c3f9074611b203bc75f01460fa411f8077056a0a246918b43049212b43c1890f04e21cdc20140778f061d7c3c380c70f3a183c1f4871f0f1200042f880770c5e27a413e86c70d921b2c35782dd0f2e0a7412e878085bb1e1c05189790f0202e405b80dd006a049214ec3e9014617c42738abd053a05243438237176d0a762478c790ba611cc1bc8435079101de05187870c1e14b403b879b0cea0a74113813397960b4a03bc0a30f0e183c29a85390f2e25e405c80770f0200d401d83af086a038c6998838818f000430f80c70f0e03363398638818f1d7c05183e90e3e1e2400085f10512348c5a18249112e0bfc25681e5086e10d4574875d0cde132c3cd811b06622e4452f82ed137d03061448a26805b00b41828b330db218541bb402d8c8617644cb81328003033400a83e10f3a1d7c05185f50be210bc1f08c0f0002090c1df82dd0c1e03340168289018209fc20c8413018e0f0c2ec84ab0267145c18281178db60c9a063c24f095a0c1436c86a3018e0dda066c015019a1074613877c819b17c41f08015085e116c08980cd181e1df2066c00105220f8421785f1184a0a3c13f832f0dd6116c0898459077e0b740168015051203044d580cd07320d744f4877c818310bc121828f0522297c4cb84a7095a2652016c117005a0054000828f05220a241f085f101822024137877d0f76028c0898c3881830f842178c25077e0b740604117805a005406981170f7626143be4117805a00041478291085e0f841df85f105ba3094060c0c1181d034e0c78d1a805b034c5b4802c81a7034c137802d805a1e02069c00105121e1a063c51313150306307842f07c210744598be517e227a422c80c70a260e1c2028406807f) (ReplayFast.packedGroup 6 0x105605a87d70f06105421e8762882b12c43e383dd02621c9c01487bf016a1f5c3e187830ae21f5413d83a302b61f641448415136d056e334844508c504c63e680290f7e056c2f186270c4a18a43ec8001026220043e3437f87f20ef20adc7830f9a056c3e3872700521efc1ab80b50fae1f0c2b887d504f60ad41bf841d083e105c1fc83a3082a0a2414382850fb219a4063846301e6344420380730255105639380290f7e02d43eb87c30ae21f5420e83a307f209ec2f882bd0202031c2328669084e26a43ec437f816a1f5c1bf8d030ec50f7e13d83df0d210dfe39380290f7e0d5c3e880b50fae1f0c13d8289050e0a143ec83df0f42082c3b1415b816a1f5c13d80290f7e1f0c39384b106fe107408c897b192a03bc142815a86ff02d43eb80290f7e1c9c3e1837f0fb215c43ea8415050612143b1437f816a1f5c1bf8762882b00a43df866913e620d43b14357816a1f5c01487bf0f861c9c1ab8763082a1f1c3c185711a061f5414182890fb21894334884505a227ca20ac7830ec600a43df8111029622dc3e64357816a1f5c3b1843d0f05096e1fc8d408343135446b411b913205c414285c8816b2ba405a87d50cde00a43df86630fb20a243c181190be21f0c393876307de0afc64480df01d6046c34840eb8232249c05e40df813e037c21980ea82370a2412d86b0816b0ad401480b514f600fc3e38af50e1208f42798270816b1e0c0e88613007e16742b183570a5a00a43df87d109c2187c3e18617040606843b184150236160c247848d002e01041a280b5025e08ca2c1c0290f7e11bc2ea8471131e229c3e6441580521efc3e882030b3a0744309856306ae2ba401f852d09c21c9c14482870fb2199449783ef06620cec36187130d162c7c2c18aef0b520adc20a468b85e2004c05e41a180521efc3e882030b3a0744309856306ae2ba401f852d09c21c9c10385a9057e0a2414387d90cca24bc198833b0d861c4c2c182f10292004c0d0461782221d8a309c1d10b3a187c1a4835319a9162e27084d501161f421efccdf0c662f7c5d483de8a4f054c384443b8a4e12f21d7cc73084e2bca1d6c0f9102500c61f584e50be2000452b828f0856192419381e50afa1b6c63f824b060e08d434385bb00620c721b2ccb50c5a14ec1ba40d384de034a0ecc1d9040b1e840f1c26f040907660988763130a1e0a098c76303b212c401487bf0f9a028c05c81d90f9a00fc3eb80190fa204c429a87d50a7614cc3b1803b0f4200c401487bf014617c42588727016e1e0c3848111025e1f042698b9b02a1076601f87d700321f4409885350faa14ec29980290f7e1d8c25883110f861c9c1d983f3095625646508365025e1e0c08181d90f82340c13d828502222ea4573840683b319d4236810110c202dc05e81d9032700c401b8232826300fc3eb80290f7e1d8c00c87d109ca12c43e187270b1604c42ea85d308e211cc5c081930f9a0fcc25584fb05d230cc24a82ff0f06051418e827b047a00ec3e0826f0f41064e2f884e50146263c1d7824f079203a41d681e306b631e41af8321006e064c35b830c826300a43df87630be200643e884e509621f0c393848f091a0ba417784ab0f9a028c21d85d70762093c098895d001110ee1e5831301710ebe30983af13ee18b21d6c0a30be20ddc37d843b0c5a11641d6443b814617442e7860f0875162e01f87d700521efc3b185f100321f4427284b10f863444495862f0ba217342e78613091a0ba417584ab06ee1f3437d80a30877263c1e480e90875116606580b686ff00a43df8289090905be08f892f046602da01fc0290f7e1d8c00c8ae90c3e18ec258803f0f9a028c0b787d911fa199442387c082df00a43df8763014617c43e18727000219cc33787c10faa158c144811b06ae225c5a18249086a10dc0f28bae807f00a400c87d10c3e18ec188803f0c9e12ac1b58a40807f0ecc01487bf0ec6187c31d852d09ca12c43e187270f061c244418113130a04bc2388c1f016e214404d80088033006401487bf0f861c9c0b787d90f060dfc2f283b5148225c425084590a9a1f5c3ea8571007e1f021bfc311077a162c3e683fb06fd17d63328ae886ff00a43df87630e120dfc61187a10bea20d22c5c6250c0222e44a2438d95d2199c3e0416f803200f43c140c38512340a01ec0290f7e1d8c01f87c1051200f468187d6807b1f0431f876300521efc30f803d15d219f414e84ab0f9900fe01487bf0ec625e43d0898512ba12ac667401980521efc3b18311127605bc3ec86170bb600fc2c587d5003213ec01287cd03621d74000828305121f0433a827704ea1ecc38480c31a29006601487d7003200a43b183110c9e0e340898782871b1e0c3ec860f071a267a327c3b507e610fc41688cb14390e363b184b104f61f044bc838c8b1700a43b1893b02de1f6401f87d70c1e185c1da82fb062216742b2858b00322a042138a1d11961e0c41683f3022610744c3458b89f6162c3e6464389d600a43df85f10076038c05d832101b20e4c577458b80521efc05187090b1612664ae87a0807f185c2ed816f0fb20c4401487bf007a18ec57487d50a5a1264494864309f61f340d88001007e19cc2b34643876a0c4400c8b8f07e610fc39c8641919620b230bc3b51392185a0b7c3b505d21d8c258862302de185e2f3847f0e11))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0c02487c104de0e320ecc7d700521efc3d083bf06221f0c39387830ec60dfc20e838d090a27a43e8852d0a020be411d84a2826f18fc12280d0821713b42b9810a81bf13542b985f1141217445ba824d14361932068c3bf00921f0401487bf0be21c9c339866d0cea1f5c3ec87d50c1e034426580df09f60c2427a84c30f421f4429a89e9026e15ac0ec89a9050608b412184bd0bc21eda121c02903e209d42f189510a1508b627d83d10bca178c25e81f104e9076618484fb170904de32386490b5203a41ff876f0dfa04da06fc4cb00521efc2b980df021705b41d740df8ae6132c02480290f7e1c9c3d085050fa214d46018291051e097a068c0490f8219d43ea866d0fb200a43df85f101a215cc26a80df0216076417f846f095d037e06880490f8219cc3eb86750faa19b43ec822d01be0f4c2ed802918060a0c4658276845b13542b9804900521efc39382ff03821e846018291051e097c4bf852d0fa2149c60e41d981a201243e086730fae19d43ea866d0fb2042c17f80290f7e070426a857300921c9c6018291051e097c4bf852d123e1f420e0c5f107b1042e06888bb01bf01243e086750faa19b43ec86730fae183c2138a8081a301243e086750cda13ec18480d106e61c9438e8b4d0a4a25d2068c5e10f2901361fb8445108a0154359404582160a4406f403d8226203a00cc019008a1f1c01e87d7009a01243e080290f7e076447e861b0fb218ec000852d0a3a1f341d98b8f09f62332026c0490f8201341a981d8809b01243e087d50ce2176201ec03d0faa006402287c70ec6013402487c100521efc30787d90cd608b41ef860105a100f602287c7096200641c7876318121e0a00cc0450f8e03443b1862700321f640e080490f8219b401487bf0e8a21141684019808a1f1c25880190faa13ac06880490f82070c3eb876300521efc2f885110f86183c4db892b180214e43e889790f061e8420b803d00760ddc17486fb0c860c84051859f026d070e339815b8c3618e200cc0450f8e01243e081d900320ea41cf804500921f041c187c70ec60d4c0ad87cd07660fcc650895908fa33740e1827482b700a43df80490f8219d405180470931006602287c70032034602481d90f81006600c80490f8219d42348129024e21842da858912da170200cc0290f7e01143b187c700320fcc1e787cd01461f3421384b100921f0401487bf0be2225c1e682430602093c0b181d905060d4c2c8873108a2176c6ac4019808a01243e08675003211b43b187c700921f0433a812710c2076402487c10b6a00a43df87c706920d4c2c48ca10b821f34228851f106a165200cc0490f8219d402287c708da006409388610a7e16d459440458ec60114068815b092f1f5401487bf0f9a028c1f480490f8219d45e580c68653272c17ac243049d056e02287d501a20e8c02487c10cea0ca41d9815b02421f642da80c716e2118c43082f5087e290424b85890fae273c2e040d1865201143ea831100921f0401487bf0f861c9c06887cd0ec61e0c1c6826f0f420dfc24287d10476327c384448582260fbc5a2839d89ce17c40b68a1714ba31fc18186d911f21a1459d81e7028e093c1368900871b1d8c08983ef00521efc1d987c3047a1c2457a8cbf1432051409787d109ba05b4238819b0316077c0d9cb45061503463b1804500521efc00087d903661f5c3ea80a301a10ca602280290f7e0fe41fa87cd00021f6419481b30fad0ca61fc80290f7e0fd43e680010fb21d8c05180450faa03460e0832900921f0433580290f7e17c4318892107be093c023816d0f41011601487bf008a1f6406883f907ea00043e640d1808a0344122c7d900521efc00087cd0ec60fbc393878302262f7444a837f0ae6078c3d08d3303162d1404d824483c701240f187c086ff0ecc50c40d180921f0406882850fad03462c580290f7e1d8c02287d90f861c9c307862f0a6a14c429c87d1011625944db8a0915021e84147829107fe05b446a8406808b1d8c02487c1008a199c3eb866d10321e0c05f841d022603420e0c049053e1f02022c0490f820a7c1c687d7008a178c311862112360dfc306804d933e1e0a022c0450c02342420a865b0a46112c4af8a40808b01243e08045090a01341fc82ed166e164c2ee85df0a5607044ac404d87f201342208876809b0fe402487c11482246c1ce82ed06e2018c02644858b3a01243e0881910e21136205836781f21132022c38d0fae167402487c10ac212142b28367008a14b43198329883a1e0a022c2f907f2022c176806900c60ca44b28044890b16741c6856105f20d4c28d86590cba12141fc899a890b01243e0844d01f2206220ac60118c10bb6430846708da112417643df80921f04335860d053e27ca1c6c04907190d8627d84a886af15cc0c542858ce61f3a098c53509c22e7205ac46d0caa1192024c357016a1f5c01487bf0f861c9c3c1827b1752344402487d90512183c4a089b7144e0af4602841f00fa0414203404980521efc05a87d7082a04c439383570fa21f0c3c185710faa189430084850f8e012464a83f306c2111401388ba809315c41418287050a012413d841d12f6305c1ef4485816a1f5c3c1827b06ae00a43df84151a222ea409887270f8615c43ea8311090a107408c845f0c660b041ae80810dd112161fa83a302b5) (q (ReplayFast.packedGroup 6 0x11f62a4801888c30e8c26087fa8873155400c408d811a098a1d0c3a1003110862968af709410e4e2a0855102b90dee00c837b0efa02fc31f82b50ed61f2c0e885530cf90dee685860f017e267c3af4115990e006205fc115017e343208ac0bf0efa1da41bd81150ebd0dee3078c050516289a08ac0bf0efa24ac08a82c103fa14b40edc01912161daa08ac0bf0efa183c2f58631082e24ac1b1852d0e361da408281150dca0cec203877b0e0214cc28987770c8e10e423e80250a02076c3b642d187f2223210dc55d003102fe30f80bf05a21dda09dc66f159d02fe05f813b0ef502fe15a80190c761524654815d076a14b431c84e109ea02fc3b683f9092e143423785cd0b5e179c1c284c50eca0a2459a821b057d02fe2448311017e0bf449f40bf87fa0064270871b0ed2118410280bf0b9a11cc28685a90b5e15dc2f583890726277434e864a817f1ce405f875f07fa0064270862b0e361da4247848d002e0bac28685a914fa16bc2bb837706ea0dec1c983310d321bcc082804b0842033a286c2070ec21cdc3b544f5856a11c4267813b0ef6006424b83f9040a13343b644f387ba11b4063839f194222f2261c903003112f633783e0896321bc00c44af91da006224cc019092f18ec654852d0a9205746a7848c88fb24643b54451837227c44fc8257034e09c221dc5af03be169a20ac54f00310f8652c80188703154c00c42dd90da00620cbc4d90ae60e3c1ca838b03c6041c639864d0c8e05ac2e685cf0c2a1a342578377082a2d3a083c4d90ae60e3c1ca838b085e10cc221847714ae2d0433f4039860e28d436c80390a320dda05ac16d0996139c16e81071406260405a887d00020e8c0cb88030ff6000433a80c6832f0b742738107016a21f411f8c3f032e055e3bb8ce900ed02d60838a0302c605b426587fd0bc2260416e815707ba0f841d186690b2e27cc37f80b482af058c265816d020e280c1a184bb05fe1ff42f084fd05ba17c40ab83cd0796109c2eb89d10afd055e273810705ba028c3bb4107899605b4083884f03522bdc47b4107820e05b41c0410782da132c27880190a9e041c0ab870286e72f8400c42dd89da13c4265816d02c60b7423e84e70eed0b760b1816d09e217c411f83730932125c16e87f90a1a1ffa16ec16d09da13c40b1823f0be20dcc24c84e70876125c22882dd0512340c3c9449789e2139c276843b08a2183c2658803092e30fc32f84ba8933139c24c89810953218c1bfc3f506fd126627884ed163a12642868d3f1081126641b874d10d10e061c08018892f139c4c0830910c50dce0b1816d09ce132c24b8a031302218c1b985e1093220f443d449982c6132c0b684971302139c4318309097615ac1b985e50bc213ec27884ed087611442f8823f0c1e19243238283084e012413b449782c605b427884ed099611f60d4847d1639122e11885be890b055c00c42e3801a0b8a16ec60f05120b74324447d915a006221dc4f1099610ec41d886314060c241a184ba88a321ac43e850d108510ee4fd8b1c85cf120c1734437988e1e8a216ca470b4d10ae27589ba882b10c4636407f80fe1e6210dc10104350f1e1ca8c5b182100b62178b3303c619342e885cf005a0f1a06dc5370a5e13b42f5838f00760c842458cb70b42314c1048b790c9a036c37a4409882631440e443df8c1e17ac2bb864903ba16b21ecc41915fd0f4e2968ce709190f464f58018869717ac21b864a830306041a543cf8bee0a4420484e917590efe3128942875f05b42fd88bf116a11e41194227844e00621c6c60f0b4e163c323427f84fe31344a542ed8db60c32168ca8d0031091e401887910f619c447d424585b21a541794243806e0c7c03f80ba814f1a1c053830c845b0fcc45d420587e61dca0ecc1d908bd078e2158b6483b30ffc22e41c383ce32c20e0c471003e296c25781e514ae16044e6870b085a0dda0dfc5e50bbe0ecc1da8971093a128449d82f906a206c40118185087627e20a9c483030a13142db84048283054c27941378efe013600087728093232c1ed403f872616ba014c6271a8500663c180190fae078c3d08763009a1f1c25880490f8200fc4b481c2803301243e082050ec601343e384b1159600a43df8019009a1f1c25880490ec626142f8803b09e21c9c4b381030172032c04c80a30f9a0ecc1f9882d084e11143ec860f13d2192c6268647048e0cbc0cf86bb0b420842026c04d0f9a00a43df81370ec6309c3c14137809a1f3409b83e90ec504de09b87d7037e1f6402687cd003200a43df87830ec6028c24b814108b227a20dfc0490f820fe433682ed053e20740df87d30bbe25620a0c0290f7e01343e680490f8204dc3eb8763014614d43e8808b12f234cc3d04137809a1f3402487c100521efc142800111fa1f62068c4e9049d01361fa804d0c52189c4b08a40809b1e0c06880490f82013440c827711a20a0c09b8129074a11b209bc7d901a201243e0838d04de2ba43eb81d90c1e1f545048794809b04dc38480490f82034402687d9076600a4465850b0f7e236402a83d307060bfc45082750f4206fc0e08861018e1f5209bc3b3005201243e088cb0a161d8c3c183bf06221efc3e18727071a09bc3d08485111a1f42068c0490f8203443ec8601103a189420a81411289034606880490f8204dc3ea867103b2) (ReplayFast.packedGroup 6 0x73400c41bd8ae600720c5c2db05be12ca09dc03518b62c5a092c8b10031046e3af80a30f25042e00c873d05a502ce10b80188163358c00c407d8c3e2b0c31d405d8fca117202ccc2d0f2500760b684dd116a01642f88cc310e601741f784b518fe007404f818b08f222ac04081dd026e0c0c40d803b023601f44c88017075d017602c80b1021601740b684dd031e17c463f88b51986062c25a88ab013211bc2e6847905fe046c1ee80b3033a051400c813b05f230dc092413b87ba22f41d9882d059a109c3238908824b0be412d822110de2b1208dc4dd02da007404081dd013e046c18186d90dba1a1419d802f1619046e0ee809f003a01f415c886480fb01f44b3410b82da13742f8811b116a330c0c588d5024a007404f85cd08ee0fc401d8cc9103602f4100840d075e005c19083890b4a101c20b862c81630164058810b07e20492085c0b1021620ac3ab84dd00b205b446a859d00ba063c092818b116a0c4401d8cc9103611bc23b809f004608040a2830d00320ebc36d801706360e2424f8cab19ea101a085c05902160172092c4dd02da23542f88c7f1986062c25a88b508f200840408303013e0804176410b824a042c17c825b07f2052c4cd813b10d619940f7413b913a0a143ff410b804e20dc0f983f30216210a092c59d031e0c4440d8023028a2dec00c40b180ba122402c818f047e02c4188881b004e0514092861f0276219c01183b307e62ddc60e8ac3087e2e4c39c412580ba02c44348311004e0fcc1d980591036051402e816d09ba22ac45a8af305060264223843f07ae043450689e1127502c6092861f027602c2092c857108102c6433814b107d017602c805d024a05b426e85f1047e22ac45a8a17096a026405182ff10c602c41668c3e8163016402e8a170162091a092c3ef016205b426e85f118fe22ac45a8cc3031612d400e80a3013e11e404081dd026e049418141378dba295419d4125942e2fb412340b182da13742f880b107de31fc45a8cc3031612d446a801d0146027c23c808104020c341d786db005e0c0c0ce838f002e0c82058c4dd0be202c408dc20702da046c66188d515620eba058ca1710f6200c0c5816d09ba17c425a84790baa1d2c40f816d09ba17c463f824f014602042f8816d0baa093c04f80a30b920a0c23c86730e96207c0fe820104120c3411986db05a60c0c08083f11689017602c816d09ba17c409b805d18fe330c0c58a17115622d425a88d508f21d2c051809f01020adc100876f061a08cc35686db005e0c0c0ce83f112ce005c4c88321024a16940658b8080bb016409b816d09ba17c450b881f0e9631fc0c588ab116a12d423c84770146027c04082b703ba06f40f5811d0162017435f8b0e83d70fbc0f586db12ce0c0a0dec8030be213740b6818b116a028c43185cd10f219d40de8647084e0fcc57941bd82da13742f885d508e221f42e4824f096a0a0c04c80a305fe218c4228601088a28ba09bc16d09ba17c463f8cc30316285c45a84b50b9a11e423b874b0146027c17f86310c5e218c040813706c611dc2e6834108260ffc0f9864710f904de1b1874b0e8e2ea43cb408199922ac45a84059831e08fc02c8271142e2be43bb405982da13740c785f1026e1df450b8777031617542e688af049e12d407282ff00b202043b683010ee608140f98af311861dfa040c46f0e360c441fc82f919fa14043bd84211702169c2d4835b010207741cb816186761bc202cc1370efa01640c58a170eee1c6c3b481610ee600cc3b6846f05f21dac0ac820d094214b45c04161826e1df40c58a17037a0584106c41d0ebd05862378777170214b400c8161073506f62f884dd02da04dc3be84b505fe062c2ea824f01322bcc2138c0f120e1dfa02cca170eee0f7402c83eb111e2e2c3b6405987ba05b426e85f100b21dec45a84b507821dcc0858af3088a1dfa02cc3dd142e1ddc09b877d0be206f402c877f0c1e230c57941bd895a22f202cc67500b2009c0f941378c3e04dc0de88ef0efd06f62b98992826f285c3bb813706e61dfa09bc16d002a17a426e88ab142e1ddc0c58477116a039405f871b0ed2078c14781d10a5a152c216877a807306f400c40158072187c31d80150eee15142ab403983961d9430f80bf11fa18e400a877f0ce21ddc3bd8137076e23344bc89ed08de0d5c3b040158396187c47e86390efe19c43bd80150071048e13b827503ea24b41b38660802b0c4427080bf0e360dec2f58767024615cc2388015047e072c3048773111e10bc211825901ca0f1c0e182928247048c26281ca824718fc05f876506fe04da00ac7650ad2138405f8765002a0ad43b484710ae617dc4bf889903c60c0c36e86db0d821d242d385a9072a083201cc0bf0eda00e469e8b8e807302fc3b285f70eda0fac1c784e10b3a005424482b50e361da4286818f01c6143c01c843301b2117201cc38f024600e419b852f140100e61c78375071e266410480390b5d048e19a833f03c6048c2b5899909de0bfc0b184ba8a1b1d8419ccc6b0ed507a61bd8766839707a43b3861f0ef200640e881cb1575048e1c7833914ae101c3568b7917b2048a1baca3506762dac1ba41e986f61dfc30c82ad003227c40f442a180321d0409381290e7a0a8416744f5843618f205fc4f50cca19cc3bf80bf0ecd13d631e8a3d0c71))) (q (q (ReplayFast.packedGroup 6 0x18ac13683631a72178430686250f2205e40a1879f08a6019c0d381a316b2313c3cd405995d2187c42c879b00321e5c1368471099e1e7c33e849912fe0fcc1fc80588033006410682170f220ed43c38af70da211fc3148af9037222e415b827902860a0c12b81f701ee058c3c282b304921b4408d835708fe0aac5bf86010bcd00663c3836915ee1b44250849d06ae2bdc57c89c90032179a1b4c78708fe1b4209ec6250c060adc13b813d069e253a190c38f07d60c82181c4af0f3905be08f820302dd078e26281e285ab105430341e383c61e12136c78704da1e04149c34d0da109b63c38373031e08ec368827105ce06e45074235876616e2108c29f0c4a19b4430865b138e112412341e389fa13ec3cf80770f2505f610d817c832b07bc424413b821a1c8209bc4cf0bda15cc5f9819703c605ac608891d04120654297853709fe2044203408183721c82010c4390f21006e14980530cd6006c1a184fd077d006e11380530cd60ad41f7859d003a008409b8081003504de2b5816d031e1674188803b1992132458381df10ca170c6278073075502061f785f10042137400e822700a619ac2ce80808043008452e874a810315ac0b682b5010222bc127828301ca079c169865d052a0404213813a810305b42ea84b301022c1c0cf81df026e219418180a3177102060b685d5096608d42eb8c7f031600bc0cc814d0102028c1e48a7701d21c3a00dc4dd02da17c40c58b25033a09b40cd801b005e08444808bad0d790a4e029823f031e0d0457b801d0ad6159c57b84150cd6089c2e085bd03ae0da404385010755014e149805302261e7a149c053052603b43de88e7101619d443e84e70202031c42189090076088c43589a5101604041bc429385aa202c33a82930fe6014c08082a286f3168c3f942d591ce014a058c48501610a4e029829311ce202a149c2d51212210c02981010cea03b43de803b09e2088c4d2886a84470fcc255846d05d22c220ecc75b105e03b43de8ad90d0e067c274830d0fe605ac13484c514e1014e0ec837900a6088c1f780ed0f7a106422f835d06b20a4c43e84e717310de620983791111104e1c081d086f3088c149887d196a10743cf4293844603b43de8717052614041f6884280a7088c1f781d9016e014c05187f300ba10b4405436189861c5a02ec43d0f3d014e07687bd105e167411183ef00a60de437e8a5507da02dc374805d01ce11720ecc7c91111014e11183ef00a61fcc3e488890826116c214886b0c1203b43de83ef07660fb44d983f51085014e076859d047e014c4448ae9151e19c413884c30805014e1fe822307de03b43de84130392076422d842900a621f44b3886b044603b43de882f0eb6210c1b0839d89ce0e740b688e480a7088c07687bd0b3a12241a0853d003a1c14383869f0dde16040298cb2813b027405b4223844612f4444442d95760c560aa871684470c54113867501da1ef438b81b9021a0554111841502520ea446984f312ce210a18ac0ed10160c5411f842384e208f40aa86d0862b1e7c6818283062a0f741f4890910d60ecc1e884ab12b2246c31482b6862b1e7c13d82c101da1ef40ff827b1616340c3ad831487ff06dc0e742d587f20e8c28082f918ba096c0a58939184201a42a685fe859f0db43dd40f185aa03c416741c7870604a40e342618c0a30f413043d789be2d821e3c06d0f710f062818c42875f14d45cc439b876a0cfa1cbc5e306c60b921c4c5b30b62073a1b6c7f10efa21a4611884086d7178c1de8959193a0dac1b681b903a90dd61b583bc8033114400c400b801600621b9c90f00310d9e4748018837706ec00c40f181e2006202dc05b00310d8e4da80188427084c00c435b8e7e00621abc97300310d3639b80188483090400c43418e52006219fcc9100310cee5608018866f32ac00c43358cf6006218dc9e500310bb6654801885bf228c00c42cd985e006215cc7af0031074e0e98018856f27c400c42ab92c6006214ec9ff00310a4e597801884b32cc400c42478e7a0062119ca2b003108a64d78018844b0aac00c422391e600620dac1b5003108861148018842b085400c42178a8e00620dcc1b9003107560ea8018841b156c00c41cf839e00620ebc1d70031082e2a18018829f053c00c415582aa00620f7c22300310306112801880fb22bc53b8099148603ea036c06d041a201a036c06d022a1fba036c77b00da22143cd827b00fa209c11f81ef0182221a0f7c4fd1046082a036c06d0c3e1dec03e879b022207bc13587ef042e109445b8866842f2ba40f7826b0fde0ad430f807d0cfa085c2c6800e842f1dec3cd83b3184e219a03ec77b00fa22143cd80d3100e044413d82bd050622140f7826b0fde0a244438625041627c400741238a5a0436485801880fb187c086888715d2048c328800f042e122445c83b500f9085e08681ef110e048c141800f025e1b7c0398ae90ca6194413587ef0c3e063c413875310f200643b888330a5a242a091c1d1021a085c44385f507de07bc13587ef0f36044409186011306219a091c61f04ea07d4091892d07662a9c29488cc842f221c47e8806821b18fc0f7861f0c5601b415a826b0fde2ba433e863b00320434550834d08e20a7443383f3092d083613781ee83f707ec25f41ef91d6003a0f5c3f311c506de0db8018839b) (ReplayFast.packedGroup 6 0x20bc3ad8113130a309c5a280b7108621ac195859b003a15d4480405d80ee222402e877e81270fbc3bf4077895e00ce3bf80ed0f7a00cc42180770126202c57486730193261400c40938066210c07687bd0efe24244b380818222006203bc77f1112020440580ed0f7a014c03b888681032224040888701da1ef4019884310fa1dfc484842d0fe6024c2718131012f259c0658018812721f404080ed0f7a00cc421803b09ce221c29a8abd105e0bbc4ae89670032027c04d810f0eea08040ec403390fa00cc40580930c56244c1b08ae9058e0adc38b4093885a1fcc444871701da1ef418884e7105e1d6c09780190efe014c4438535098e024c1fc816f077a0ba46a28b99091a2c7c0a4841f082e03242ea85d3012e1aaa049c53509ce0fbc20e8c0902260ebc0e48cb507162d143d6408180a61dfa019c87d0efe014c44380ed0f7a00cc444807782ee0062019c77f00a603b43de82b509ce2ba433e83f9090218ec176852d08fa30841da893f12b20ba4261827112d626b2010c66d103a0a7c43881b708922184085401980320364019879700421e6c27080190f121c7c1b9811b04d21e043c2875f0ad201dc071879301261e74040804507de0dfc3c6895b071e036c39a8a34812700641b982690f0a01dc3c983b300661e5c08d878100421e6c2b481e30ebe17ac27087890e3e14d44f4809309560fcc1748b7714320bfc582878c8127038c0e480450832103c500820908aa094a040c019019a19cc27a8cd080ff19d443081248043008408d8780804303743cf813b0bd600640bc878500ee1e4c1b9802105060e0c16382c500fe01cc2138093086603743cf85eb0276329c30786490f0a00cc3cb84e700320ad43c4871f0ebe020413e8261187a182c0ef81e503c22b7463f813481270fcc42a40818d9a1a8c3078ca70ab20d940ef81e5164a15ec20c8add18fe051c355402182f2024c0d1808104820064113872105ce04340448020834703743cf878500ee1e4c1d980330f2e297417f808111960f6c46783ad07e5020604082728127176c049417982f2006208dc11b0031037606e801882f309a41b9413d889a09da06ec0dd06e609a43c240dd81ba18fc00c83730ebe09bc00d8780827700644a9879c823709bc5b440dd8032089c00c866b053e0b4c43081b7103900ce18180330f36105400c8227027500ce019801901ba25e43c280190f0206f406cc0d90f3d04261c2846881bb2bec00c40d98c4a0a7c049c2b70e4101fe00c8283053e26a43cf40798cea071c0354033803225e43c080790066022c3c680190ebe0fc401d84f101261e7c0f182b50e3e0d0457d879b0f0a01dc07180bd12ba1e4c06c809907e6103446782ff00fd024e0f180790066006433686250b2a084203cc0190bd617b42f8879f0f0a284c390403389120064049878d15ee0d9c0848415041a1e441da8629006601e406e403381261e3408484150f3613ac296838f0b4e15ac2158af700320d9c1068791039200cc3c083eb09120ad438f829f16221e4c0d8811b09ee06a42f7411b871e169c21d856d06fa2e1c0098bcd048a1a0c20c89fd01dd01e63cd838f09b60fac3c4871f0f3e183c48e8409150215cc1ef83d90a6216b452b875f064e047403c86d717d20bcc190410980322bdc084403395ee0064019810981421c82019c0930f1a13c40c78af700320d9c1f587890e3e14b420a820d0f361e441c785a70ad604245c7879f053e04f4588878500661e4a084caf700320d9c10687910c520ed406ec1e313d9028656f81b913920c9406081ce81270be40498af715be1c82049c4150f361d7c1f78019056a1c7c0a587930e4211fc24285150b0a2bec3c084a70f0a295408d801d02da03741248575052901660bd86d080331e1c02c879d012600643cb826d0e3e028429a853b0ebe04240bc87850c1e0454602878102de068c141828d07a206ec1f983f90f261e3461683bb124a1a920ddc1bb0c520adc4ac41bb86e6256411d81a786d60d8a0d1c16f02121e1408a87810f0e01643ce875f02f209b43078c0500321e5c050853b0a660dcc04985ed0f121c7c353864b084e27743c9860907e60f5412a808112a105e63cf801904da04243c2885f02df0ed41cb410980b21e7400c8797014214d43cd852d06e61e1c11f827103de03de08686d081430dcc3c380190f2e09b43c4871f0ebe1b4409781b901421e7c3128821056e1e1413882830dbe063c039877081431e1c02c879d00321e5c13686d1025e1d7c23884cf091a0ba442880930f121c7c3078c050c5a0d7c255879300ee0fa43c281150f022acc25c895d016e0bc436b810880b3024c0e8838100b1024e049879d03a202843c2875f07de1e1c368812f01261e7400c879704da11c426787890a5a0e04428816f0f3502a60dd81a3167d028668e80930f3a187c3c3875f07de047c05e86d101261e7400c879704da1e2438f833f0c760ff4296838112661e6c0cc8a3f156e068204ac5e30735024e3af8787023e0fbc00c879704da11c42f687890da202dc05e812f037203dc11f81150f022acc017809310421e7a049c60f0142301425c80a90126025207bc7870da206e409783ef023e02f41b9823b00321e5c13687890e3e1e14138818f02f218a415b8279050603dc49382130ee214b40e741798f0e1b440dc83730476)) (q (ReplayFast.packedGroup 6 0xfe42f1893717c5056615b86d080df20ac3ab83ef023e0f64145828d02c210bc22e806f02b20a3414583ef0bd604dc103839514fa297c4d5869c82c30a243f883ef108220ac3ab8869076618240b08137046a0b9c677416190d2047c1f788410eae22140b0847115660a3414585eb065e0a043758645118d0f6608f83ef108220ac3538b5d147e22141ec886907ea05840cc8ce711e90f662f58ca7085e0f6448843df80c21eec3be81ad835a0062114c1150fe1064e36880bd016e04bc0c94061831e102465d828904520afc0fe8061078e1b44149810d16b22244306836280c307f4030422987be0062030c2b5022a1b440868229059a10e4027862900c6018464282b6881323ac36843f190f6133c27382930f750f7e088877c87b7057c15c836480f309bc03c43ad82be0ae4116430f85660eb2154c7bb003a1fc2153c2a9054e01c2117c675098a176c25b830f03e20c94118822e85c70bcc2f082f105a20b8c23d40fd853e0d7a07ac0fd01e90f6622e806f0c2a1ba21b4c4830bcd08d611a836909ad0f5e2608d5287ab201c25e880887a31ffc1f480a30ff206c401d87a51a4609241808163062a278a1e4c3b307e60ae40af82a310590efe13c840b08d2021c114834e8773202446d8a4c876f0ab41e843af86020f9c18e43ad855a0d7a1d3c2ad094a0e5a1cdc3e713490e5e0d382ad00650e4e1d9837519410da607e836886fb038c0d941fb86ca07ec1b04379874201c216ec20b05b90dde31f867c86e718fc229436b8c7e19e21b4c63f089d019e31f806686cf18fc2cc40338cc200ca1b2c65700650d8632d803286bf1964019434b8cba00ca1a1c44900650cfe3368032855f0abc01942b1856200ca154c2a900650a9e15380328677112c019429f853e00ca194c65100650a961528032864f195401943218b0e00ca18ac34300650ab61568032861319ac01943038cc600ca17ac66700650bce27e803285e3188c01942d18c4200ca15cc60100650ace301803285470fd446042918c3200ca0e0c4d10381055e1448156851f09ec372407d8bf601f2143c4f110fd0a0600f8442832f17cc0cb41078be6041a13ec47110a107862fe81e084db17f417a4261851e322212ac27b1261053e63d89be8153053c05442538bf22322128c3ef134d09162fc83d6842f13ac19040a1890a0282108c2d90f59010614c82808027004c02040fb8b9603ea0fcc3f112cd07de03687ec80a7121402941f383de0cea0f5c50119ed07960368c6880430fc401041e38352022c20241e187d2028c19441df888200ca0ecc5e507721282055c6090156111c1ea412d841a085c09641c78cca00ca046c269011a22a20e2c67316bd070e1a4849a8013063c270812f069a11c45fa8851001106ee2b68575148d069e312803282b30fbc5f68ab302b106660cc80bc83470edc67741798cd200ca0bac25b07f20be41d1850118ba24e4171849b0bca251a0b0c3f50766130426b83090a16109c04c845d01760e144e0415f888a00ca0acc161073101ae13486750546057c035413b887e119209ac3a70915042e3f580010951019643c810b0c3a0192085c2b507260742061c4bd1081008609d884102ea245c0bc80330032008406187f8804322f41ee813519420ecc4ac847f02b205d409d884107de042c2128021107e060c42d853f078207e20c1c43f0c8210420bcc175026a22f41d983ef088a07cc0f580271196285442d8621084905d645e83b307ba0ef409a8ca10c121c0c4e488b8827722f41ee8135095e328209ac3dd117a0ecc087c95906920d1c0aa81a682170f741f8810b19ba20ea085c3dd091232841a286270c5205541b5402191be042c010803282170fc41f7810b0c1e282400c860f150203a42b984d50bda0ad42ce815512ee043c00e80570f5603643da410f8c1e1f8439584f901b20942085c269098500861f7859d004103b62e285c10992142206bc4cf09ba1ed2039c3830249015e24488150c5a0f1c4a484e10e461e9c20e80cb083e105c010816f1a2e00cc3d18761197e1c5402b812f0372035c0768b1f150e01cc5e68383064a02f4014862907ba0daa076c7230f4e0ba400b83bd095600241ee809d0f61035e62b8a7f05d22a1c1de8bcd1101015e3d1860f0ec20a441a587b101ae015c29d862d083e006206bc3b307e614cc25582e9163e13942678a190f55015e2f58291013e332c06b82910f4e015c04f860f06961ec41f983b301da043c60183c70b6a133c39186ab02161754428811b8a5a04344ac410f86ee1ad40ba8248821717ac12640ed825e256206ec7bb0ec2037401980ed02161e8c1f787b50c1e1c8c3d3878102262e34604841d17ba27a465a85350a7600c403dc6e900f602f2085c26901b61e92018c391006103b657b8761003210f420e87a513d214b4050871481bb1d843dd80dd0f4a09a43d180ed0c021ec4613801881db1eec06e87a5103a18940dc894481bb1d8406dc43d0031036617c825b016103360e280328127070c074825e80ef2b9442986e5050e1b8a02ec11d179a02f2029c183036a27e2019c0ed0f7a01dc44480190066202c3bf805302ee221a019c0ed0f7a00cc3bf842d0fe60c5402e816f0e2e0b4405082b91086193c4ab895c80bb006402e880b06c209a44b787f30efe024c07687bd14aa014c44384ed0066) (ReplayFast.packedGroup 6 0x11f45414087819a021c05a812b01ad033621180d6810f035c00c80cd010e05e43bd814d822209ec15e828302b1021e06b8019019a108c043812b834e042e15682b70805021e043877a819b03340bb81a7055a03d615b876a819b00f407a820704f623143b2408587f20e8c0428462810f0acc0d382ad010e05bc18a82b70199042620f8bfc81eb14d413d823f0be218bc09885d105b2255403b40f3859a077c2314085818e0e8c079812b03be0214084832102ba246c21c8370811f057c1e483b307e6212c085815d05e203d4233808f0255042e168832107b5042616e83a102b9035e0d38d3b04e21ea4064c2ad056d02d605f877c810f069c18740838686091a02fc291038e18e201ec03d10f6020c401805f0ce607140ad817d1571017e3cb803d10f6020c401895300bd01f617a8ae880bf055c01e887b10f2017c48287b50eee044c1f780831006207c3a58abb0fd61c645a2812f036602dc1008169013605340cd405f8106034c401403d8eee020c40181af04d209bc3f587b5007a280c02f801b0106200c0d7826900be09bc01e80d70f6a042c4c0405f8106200c0d7826f007a035c13487eb0f6a02d44c08a030cea0e8c0bf846110c60fa4051824907f2017c136403d8106200c0d782690fd617c4137803d05060b1c16182c500fa03243078cc50c9615ac213810910f228241c1829b08d21ed41c283a5010e20ec010850f00760c7c17f84bb03e206240e641098106200c0d782690fd617c4064860f007a0a0c325842700fa0b14163821c8193020c401829f007901f601e808310060a7c0418803035e09a43f585f10c1e00f4141864b084e0004431826f0f6a03241fa807d09ad00f6084803d083a1e5a01ec083100606bc13487eb007a09bc3da8109003607d411389e90a5a0434000886307ea09920fac1af0106200c084826f0f6a0326064883a823b04741c8845e833f13a40cf812184c2219204bc92b012e27a2084c083100600f411381af04d21fac33a82d302020484084898310c504260418803020206bc13787b5021207e441d41098106200c33a826f0f6a09a43f583a307ee0422090c083100619d40d7826f0f6a09a43f583dd00420fa41d18863021304841d9820b08c610fc40040d1880e1aac04d8bb8807b00641128083100606bc13787b504d21fac43c80d107de107401e8b8d1076109c07c8001037a135c43140f9834e0d2c13a836103ea0bca068c083100606bc07c82c901a206ba07cc083100608940d7826f0f6a09a43f5887905a607f410a8247021206f41738719056e06e42ed8c6304e6145c07c846682130d0c1a5856b021216b2143c1a706960d7c15c844c844b06bc041880305960346315823b0e3204340dc8029039a0dbc2af4035806a1a24068412187460fdc0bf8121003a16d44c441af847a055e0aa8718819b179c1af832104cd020e00c808304f6033408a87770fd6044415e813f85060a1a066c2b5084600640b78777010610f4088827b0f6a231410c81fd10f2340c14180cd072a18ba066c60d0c1e089413a82b310ea033208dc16f023618ba066c179034e0c541798241019a0d7c55c82b106f102260d382af02ad020e3bb887b00c20a4417686d109860a9c43c8019012a0c0c3da80a915722d7c0e383ef022a1fac0888155052606e415b827905620abc19383291196022405b821300e204fc05181cd10c6020c19181ae86071ddc0888291147e0a0c15b42a786060f8213fc8f104fd074e1798315054e0b8c0e94287851205660d3815884b3140417c8258833b1eec415832f0076027c0a4832b033e06640898018813f00ec04d809f014606741438ce309d10cbe051886907660264415875710820e742dc42fd82be0d82140c03b042d074e18a830906bd023615982a50119055e0db827481d723ac3ef406f87e60e4a032c3590421018600c806f00ca018415a861f02ae05bc17682fd01d6074c1e3828106ee18ec255847d06f61b4465f815d022206e407f82bf03fa07340278063190a04544d687ab0f6a13343d842818c3e0bb431a8b5f08fa05720e9c41300c1055e03280610c3e01bc1bd81110c7628fc1c080b3107d03ae30f8275056e00e41a7815c816706b41bd406f8506018430f815880cb019408a806100ca02cc075837b023e0afc0fe82b50da2187c086806f0c7103ae1bd82831442056206fc11f057e03ac34840b3803202cc25e806d09020fe4368837b11d6044413587eb03a6055c3f5828907f2037a0e9c79502af22dc43140b3897a01b4270848107f218ec36880950a5a0ef4174848d08e20a4a032c0610166120431d852d07f2019415a86d1012a0ef421182e9135a035c4b540b381660182040c61f010102ce30f80b282770fd43ca40b3856a0206574863b00df0e041bb406580de019415a859d06ee2ba2037c7b507f212f4240863b140621e429682070b5215cc3ca880500de268404a86d080df218c0ab87ea80c30f7c42083f100c21eec43d82b50efa01bc1fc8281110a02041d18869076605fc2388161084626c411280ab0a5201c405981d3010a1b4409d83628503081c00c8111057e0a0c19740818efa0fa442087bb00de0a041ec8081057d0f663be87bb056a0584211816f003204440fe819911360e5629680f6865f0fe40b082b704c90a0642087bb0efa01bc141815902c3)))) (q (q (q (ReplayFast.packedGroup 6 0x13a076c1550e76054c0dc838880d300ac3b0806901da1e9207ac27b003103b606e80e78012183c00c827b118a1b44317807983fa048a034c02b078e1d8406e8d170f4601a43d8800b8146089c33a800b001217ac03c8283058a097203cc675044e00840994069805603241e3402b81ba002403c83c703de07a407383a307f2141c08a80ed0056002430780f4805703943ff87db07d2028c1fc8069065a00ac05c40ed87f200240f7860f01da03d600c827b023503b601e817f099e11c41fc81ef0f520f4c08640e780f203741e381ef022a039c075800903d200f423880df003209ec1ca892a81cf07bc07380eb85260392073c3b307e600243078027003230cc2ed811b04f61ea40c1836281cb0d343d440df804217ac3fc87ff0fb60c0412980a301bd038636887a880f301e41e340df879a191469140dd878e12f4004806107aa1eec25e807481af254c3f840cd8c721874066863c819f31ac38140c987e619d41c98ca1034a0e7c09388610b6a03b2048c86706fe20fa032caeb0f75017e2678471003e05b40c5839c8093254c3be4009807a017c02480c900120fbc2738019083a044c5a2804b0a6a261c032404b87de139c6048113116610745a2898514aa02dc59380650a760e6437686970d52012c04880ce80130024024862b00be035668d826f01b9032600480c5834e0a7c07a40ad880e0cc43c78b1e815305b4457824f01ca0a5c0d040498012017c01e8049015202b41f780c9018a1fc415982a504c6026456b8018819309a43f880c58032044c05ec3ef09ce063c52a819d016d02b6024877c81530124004808d8f7601d613780ea808f0a7c023405d871631e422f404980fa0022021c08d0f09004e0d380fc80230a540a783308013010c0088009054e01b2004c07500220a44021818f00be00f400480190232138408a8cc10eca0bb41f7823d0da20254054800d018a032402480bd112a18ec188852d00ba004c246400980ea0044148804305da03540ae8b5f0c7614b401e84e100be24bc66683b50be208fc1488293027e0564238801f009209f407f8329064e25140568009054608dc350824d014a1dca06ac35306c60d42024c05f004e035c15c833b00921ce2064c2f306d101d6021801100ea2a3c0368381052218da03ac0110522017c2ce80d501be1f6c15980c9076e01d4176815d04ce068a06fc019007a017c3b383ef0226004414880430fea1cbc3d480b70c76026c296800881ab004406a804281af0fec5a440d585e60a441a6894480eb0acc14882ad027a0e9a008c04300be00f4008807501aa006406b814d07de1d5c08f818f0be204fc15f81a7052605bc06284cf17a6094406f40d78b3a00440d7804281ab00440ca80758efa0044021805f007a035c0c780e10a6614ec3af816904f604641608c9503ba10745a98bab041e01d406a40e184aa1d7a06bc01100be00f406b875f04f604c206bc3eb0cee1d7a008c04300be00f4404876701ae01b400884cb099e0bcc18a8759034e2512008c8e107de1fd400c841d02262e346048cb5022a1ea43ed834d021a02f42f8852d01c205ec008806481c303bc1c883170381035e404803d0086035c3b3404381ce1e9402f815f07de038408f8291007a0a9c00c83c70112225431d87a507de0a9c1e38423056608fc08f87a7052214b4066892f07fa0ed406285e7091a1b4405e812f0906004c18985ed0085033610d80cc81cf057c070829101ce066c085842283370a9c40340e782be017c1f7803d09ce038414880e7023e28fc1038cd9156e108c11f863b0a5a24bc45240e782be017c1f7803d09ce038414887870226066c3ff863b0a5a292c19d80e708e21234174893f07ea07161f687f881cf1ffc26b87f900760e3c4ad8b79017616bc21d80e7041228d20cdc11307de139c44a8b450e5e224c04e84750c7614b455e848d03f21a020afc0e10ece108c15981ca81c3057c07088090256108c404415f81c2057c0cac019087a017a032c1c908be32d40328b9882f70fbc0e48d29092a123c20c84730d2a1a2a0afc0e100be1e1c1f78b8d084e069c0b78d3b04e20acc1cb82ad076e179c15b836104ce0c5423540e18ec203843be40f38bca0ecc20240e18ece017c01e87690e36006420e811904f632545d48cb505822e8461e81ff080e038451940c588de11c417985e6811300f427081e4810f0ae417e408586ea2d22041c2f105a22b4202fc07100bd01fe19f81a706c209dc1a181df018901c619f829f0112218403f82d3010603e202fc05f010a021c0798071029b057c3f84071810a01c40a6801880b30acc02c40f3810a01c40bd808703360fe40d78179074603cc0ca41af99821b440ac81a703720d8c15888910426073a0cdc019004221040cd8179011e055c434419b822220ac036817d8406064a0bdc08502f601c2098c13105b2131a0bdc019027e340a038c08700e205a665e876482bf09ac2044071810a1df438d8769010e1d7c13d857100da07bc0bc8159027e069c04482b1057a1b44038810103720efc1b1415787ce0a4c09f83011a4502161dc8087007a1d9c06b880702f2023c0ad87db02ae02143fc415b856605ec3d4415786221ffc0d387a9056e0e6c14183d081af14d43fa872f034e04543d487db00120adc2f8823701362742043c0870f4a1d840958422819b) (ReplayFast.packedGroup 6 0x41ce402b800e00644a98985000e0fbc00485eb007a00640898bdd15562d1401587ef0fc222541bf87e7085e00b404e845d0ade11d4355859f0422051c249402b800e0fbc004803d0032044c5ee8aab168a139c00080450122038c44a802b0a5e1d3c056402b880e03440b288d48017143400f862b000e002401e801902260fbc5558041008a00ac26780d300ca0f1c69e800a80570024003804100020fbc00c811317ba254c04483c7112a00c41c7802a806300c43d5837f0f6100c613788eb019e0dfc3c5402b8056169c5c8856f00f100ae0038009000200f4296852f0c7601543068037150d007e003803d0032007c3be88090fe2044c03a80bd0f75007e0038009007a0064307841d00561cbc0f487db02260fbc000845f13d21ffc1ae8533003e2e3404980310ff100ae00c8007083a00ac004803d00d227a429685330a760264020850d003f00f426780090bd611c4003801f00321074015860f02260fbc22f88b317ba00c40038019022601ea034c019000e1074015800900d227a42968099809602563bd822703b5024e0038009027618a411a404b807a001c00c841d0056012a034c019000e107401580090c1e00f41e3809302260fbc034845f13d20e1c2998aab171a00c402040938ec205443b540698032001c20e802b0012183c2f5803d02260fbc22f89e906ba14cc55580d300d1021621187a480f32f3402a4069800e002413f87ab000e0024213842f09ae1ec202ac007071e0fac01e831f042e0c1c17581168083034c3d14015800e002401e8765000215a400a84fb0ee500ae004860f13ce00f2005c009007a11c42b9889904bd001e00c800900aa00ac005804107ba0fcc0f48069001217ac01e862b04f604446818b0b162a04245ef8ba915560a241468d130d3a0cc404e800704722812034c02b0012002c02081e9031e0f7439783f30ffe0fe43fc803b03da01e40348807036201ac07687a880f300ec01e84e7001211c4129898d075e15e40b382ef0b760bac269843506a901060058055001207a4132804104f60444495807905810106015800b007a021404a806909ce201c049823b04ca00f40b7804103720ef4174809908e21234296810d03aa08840274099848203344d640958056002c0c78271012501a600c8055007a14d4004860f0056002c03483f9129227a40f4827b019607e43fc4069807a00ac02a85350012002c0f48177010a05bc04f826500d20ef44d6821f0c52246a035c2711a750156005800900c220241ea802b031e1ea4261809504e2187c0e889ad0a5a027a020c347069203341b1400b8082006400580c707f20ad4007818d098606e408680c105860c9401480cc80170104005826900d6268a005c00b00821dec3b2809900aa1daa04cc76d005600f46408205010901561138155053a00ac0c7848302de06e40868143087208bc66d8368801700ac0c7802100161f8421b80410fde19d4113802b007a139c00480550bd607e44ae810105a60a0c4d48223084e1f9c23483c5070a0eea005c08507e60084015805500820ad45658a750206026c0058837102e026204dc827107e026601e84e7001217ac0908add0076257404d819e810b09940aa816f03720212020c055005601041fc80990031027e01e84e7001215cc499819117e5026615a806904d2024e261826480d300f429a84e7001217ac4f4841f082e2af466680690e361d9413281bd02de06e40aa8805077a28640a182e90ee6058c62b8b1f091a05242ea86ab014a093a034c03d0a6a139c004892b13d2032c20b841f0c1e17ac13280690e561b3c0b78573077a286417487e718ae12341f4809d029211d2034c03d09ce333455e8009037a038c0d983e9100a055401e84e7199a2af400485eb02de06e41de8a1902860ba43a18163163e239463f86aa8083010400c403f841200fa020c055005601a401e85350012183c49589e901960104037c26909861daa020c23f007a139c00485eb056a063c01080b7155602643678269053201042b98187046501a601e8535001200ac27385eb125627a40658abd199a01a438d876d0eca05bc0de80e30ed60b9c0aa81b90286058c2778085040a01bc0a482ef1a8901be0378092810b0ef4042840103a9024e1278249046e0f3a037c0a5014d01a601081f9168a1f84071830a80ab015449e8885018e02d402a80570b8e221403785c70fe200ac01d818f073603244344055803201bc03483f9050a058461a87df047a06e415b8363064a09e4163840b00a901be1348abb054219cc61a4069816a008401e802b0012171c41588410fe2038c2738a7515962574081809f01360c340a48bd480af030c41f402b801200f4015806900ae01bc3d240578056002403480930f76183c01e859d00ae0062066c5e30c523402049c673019901a606980690056024c004859d0c560dac01e853509c217ac1fc838d0ae60d341324093805600f4270800901a601a41fc80611012120431d82650a5a292c49f82e9091a11c41a640698056002401e806900df018429a80f5125501a603480b5001200f40698809022a03940e8847100de037a034c02b01a61cbc072803d001217ac27085350c1e11c42b98c0301262a02015c0dd00561d8403480e70f4901a61e38069018f0fe433a8227018e0994430812902aa06d40e681cf0872)) (q (ReplayFast.packedGroup 6 0xc041f2831901f6092c4fa82830ba616ac1a540378006009c1d688bc806b000c11386750bda0494039828307522624662402f800600ec2b98cc30602288c0178b8919d619fc663403393b2115a002c0050ed100be00187e90ba60912016c00309aa15cc2f6811307de330c55581970b59005e00181130356117c5558106801302bc004401190c20b241ff4009804a000c004875100221df444780d301a2000c3dd88690fe20aa400180a302da0064089882b019e0784442824f086202ec2ba86888023000c06980090ea2010400c841d002201bc00187610e361da43b2802d003a069c14f856b04ee11341438033061217743bd80b1002d004606880190226223c20e82b508be2aac5c68427005e0f8c4498431019e004406a8035034e0a7c15b87c4806b000c26a801d02da062c0dd40118006044c55587ef078e209c00e80a3168a29dc5dc81e7002100be001841d102e1f9c3d8801d0ad600bc14f834b0612219c2cf8017802e18b2017c003037a219c05e800300d2020c11380cd00aa075c027806300ce04d2012c04107f2030417283bc802f07242e880a8801b330400b806500920172005c2f100bd000e0578002800b0b6416d880d00420092001c00d0ed200144158003001600643fa8827007a09ec088803704321e9a002c005001b02bc006402d809a1d92012c4f1160500163b480bd05b20b6c04b809d101a008441384eb063a00b401d8004802b012c036400d802a036400682e7098a202403c8025006a00f401b80bd005d01e601e8037007f1eec42080b3101100de262826b015900d617382f1076a2682017c0c900f2017a006c00d098a0b9c01f8025098a0b9c05e8019005e00d401b805f0a4201e6168809f00f1017e03f815d00ca017a029c6d10f49003600580e1030a05540f4803d06d61314173801900f6014c59f803506ce003406380f304560fcc05582ba806b00f401a40d9802a0346134801e8003281c00040cf84b20002066c1eb0001032e0ba8000819304b400040c783c60002050c0a10001030e1e0800081830364000405380a6000205ecaf7000102e616f8000816f12c400040b188420002057c4af000102b60c08000814f22e400040a58282000204fc1bf0001027616a80008137096c000405b80b6000204cc3570001025e2c28000800f001c396409383e60002048cadf0001022e19b800081130cd4000408586360002041cc430001020648c800080ff24ec000407b8556000203cc829000101d624f800080d314040004065841a0002030c2fb0001017e250800080bb128c0004055882a0002025c5030001012617b800080830be400040178a0a000200ac0150efa005c00a800103d2010200bc015002e0004020c2f3035200fa00bc01500020d043bd80010bd62bdc2c281a90eca1c6c3b684eb06721d840718019007e1dac2ed84fb06c6028415b877307fa14b400b403f800205bc2f3876b139218a4058401793d200fc141841f177a2eba00ac017002a0102012c00105e606a4012831503860b8c23d88a7111606c2020c00110121fc41a08af7003222142c28111004205f4420403785e2077c1da841a802b00040d48af700ea1eec00a82f306ae1f7c2f382ab010500560008af70b0a210401d8341110a13b43f880e3003226141cd8014806b10f40158806805f000457b82f309ee0d6c16f833702ba0bc41da88b905c1005e00b802d800200b40c7827115f100b60758084805710f4089841d130e1fe200bc02b003200dc0168001006e022c0108041002e1f843e280970a5a028200bc0010116008427685eb01c629d45658103061a1b6c01780158002022c57b8015002d00be051895d01720c14017803507620f2a00bc0010042040c56581a9106e1e2c51a81b9007604bc0a18775063a058c00b80ae805b0bcc016404180020ad41a0800f031a028201bc001031e0fbc089841d006e203c57b85850fc21c0c613812f106e0df4020403780020ad40d4804905e600dc0d3829f031a179c13a800f02720762024c001083a06a44f48af70a5a128405082e0808b109c0f04041800206a40d388a6807b000457b8584806f00040d4802503860bcc18a830903a60b8c243847b06ca018c11883d7031206c419d87e28057006401580d500e100b614f807e8057035406987a30002022c010802b0f62028c38a80a10a5a27a422c892a805700040d483f3076613ec4a38715114e33cc66d401f95f2000200ac00103520fcc66e88a680170d04000400982960002003c4890003005400587f50002000e13484c305ad000600a800b0ed2005400587dd0012001c01e80150016000440b87f50bd6000c406809300be001606987a680070054005800707de1fd419e833305b20014001873305b600f4272831d092200ec0a289770f4d0056003800900322f5c030400b8016007c0158015101100ae00481e9009604543d2401f803e001c005806f07de00640898009007a2aac5ee802b09ce2d1455d826912a6130c0a28345001e017453f8351069e261409b821110b6124411a809d0f1500ae68b800a803f002c037800b003e012c68b401f986a2aea005c00b003e00560048081000d002e00f862b001600ac00a80490ef500ae0048007007a002c00f801902260fbc555802b026e254c3f7816d005a00c66648199015d00b60038009007a) (ReplayFast.packedGroup 5 0x32c00b8011003a015c0598048803b001400b81e900320154088827b058207f400dc10d01c1005e001800500221e9400481e901961fe401380bd00aa005c007c003000a00ec26d80e101220ba41d7800f0ffd005e002806a8023001402d80e08013004400b8009019e02bc42080b30f75002600280af0011005e0028011015e2022008c00503d2036c00281e900221e943c381130027033c0e24011800a18ac004c3730011003e30480328013000c2ce801500aa024c0448cc103de021403080c30b7a0eac0318066800b0344002800f00960014009833f15d2000c0048011000a003c0098027075a0db2008c00500260cfc57480108027000c0078005002605b403e800910622104017879c8027001403e8011811a003e004800f0fc21d940088013002e000c004818f0b3a008c01a4013801e1d940088013002f00140384013800a1fbc1848043001226143f0400f8006001400480170b3a003c00e816d0ad600c419f8037003600f4009401b867e00243b6829f034e03e41ed801a8063000c00b8005001e00242ce818f004600c40628035817a0a04000c2e9000201d2018c009053e069c15b8702801f00240278037056a0144001833f001e16742f68003067e034c14f81a701f2021c21381730f61003e004800e802f001400b80708027004c001833f02da206c66481fd053e270c0cc401b808a20da00bc003002200742b5816d000a005c0188309007a006c009c7730572004a018c003000a00240fb82b90766069c0538944802f002441f8309053e069c1438276802300140278070801f011c3d54005800a003c05787f0801f000c00781bd015e0014046400f800a003c06b87ee801f001400785c7110a19d4008400f801e000c004883102da006400b80af005f000c3be81130061005e004884112a620fa007c3c712a60232002c003006a003c26c859d031e001430785f30012009c0de8023122e1f8439587651502109c01787e7017a022c1f98099045a02e42ed818314d100460018055017a089c0e780f1002206dc01c807300ce2132007c035031e00140018009056a007c00b8023031a02040074035806a000c2ce860f0012034c0118a09017a0a0c04580b9150618a415b8714806b0f1c002801f002f015405e80110069001602e8019009e013400483eb000610740de8005002e1d9202ec04d0032013c02e89850ec9017600185f30c1e10741f588f113d214b40048005003a025400185790afa10740898aab023a03bc5ee8406809f18ac06a404d800600243f0804d037a002441f805501421c0a026c00901a61eaa025c07d0fe101261e384bd0f7500f600184db0bda))) (q (q (ReplayFast.packedGroup 4 0x24a000c005000602f4005800f09aa16743b38009001a1e9401280270ff2008c1d6803b0ffe00041d7400d8006001400784d500161d9c004800d004e00843fc83ad0ffe004400987da8023001400183010bda1cbc0518bb31a46090c1e6817101d20a52006c005001a010404d80b71491002e00280090ece003c008801507de167405780bd08d620240158b8d0082109c05b801f01f2002c12b8270802b00140578809005602943d4400b8006001400481fb0bc2002a009c0050012056a007c003000a00543d2880700aa1d9c004801302f2032c04780270ff21ffc61187db017a003a009c005002a004440380050ece044c00987a4802b0014403801500aa02043d44011800a1e1a004c005003200240f480110222005c057801b003a1eec01f8207008200b405b809b07f205bc0878ad0803b00140048019002207a4088801b002e183c13d82c10c5e07f4103852d021a014a00dc005015e2214307827b058218bc0fe852d0035005e002801903d20044088800900da005c002801d015e20ac5b981150fe2038406080210326210200ec005015e20ac1f780e1014a21045b981930451005e00184d50ae617cc3078c0316b20a2c1468cc3051e04543954011801200144038003000a02bc4048c030506038403d82b70052336a004c59d0012) (ReplayFast.packedGroup 3 0x136c2f680070b9a184412989f502d62732007c00d000a000405f8d0d001e0af2005c003004a1db40048027075a1dcc1808001017e343405a871b0ed201643b280770ef605e4005400d800600140048025015e004401383ad00260b3c00482ad0019004e00180af000a009400888410012009c1d68869000201640ab87f08023000400c8d03001f0a0c006c00100120562002c0050002006408c80af0efa343420e8633058214b40fe80f6800b0064000843d07de046400480bd015e20ac0028841047a1b440d680991976069c3dd80a70326309c02d82b90406219a002c00500020024368812b014a108a005c0890786)) (q (ReplayFast.packedGroup 1 0x600180010bda001400680b5017e343438d87690012009400c80270eda2ea41d684db0ee60c04005876119be003c08280070cfe0a3a003c0030602) (ReplayFast.packedGroup 0 0x1200140008025006d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458819 : (runProg 6 (evenMask 217) (s2458819,get4 s2458819 0) p2458819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h22 h26 h28 h58 h60 h64 h74 h90 h93 h94 h106 h110 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u90 (R u74 Z476 74) 90) 106)
  have u76 := (R u106 (R u90 (R u74 Z482 74) 90) 106)
  have u78 := (R u106 (R u90 (R u74 Z485 74) 90) 106)
  have u66 := (R u106 (R u90 (R u74 Z486 74) 90) 106)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458819 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4072,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1189,(R u37 Z2281 37),(R u121 Z3037 121)⟩,⟨⟨(R u7 Z344 7),Z4160,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1525 u22 22) u26 26) u29 29),(R u121 Z2525 121),Z3317⟩,⟨Z758,Z1773,Z2685,Z3757⟩,⟨Z952,(R u101 (R u71 Z1999 71) 101),Z2830,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4092,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1220,(R Z2350 u42 42),(R u121 Z3142 121)⟩,⟨Z500,Z1584,(R Z2592 u122 122),Z3386⟩,⟨Z778,(R Z1844 u164 164),(R u101 Z2736 101),(R Z3898 u78 78)⟩,⟨(R (R Z996 u28 28) u148 148),Z2053,Z2863,(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z164,Z4112,Z164,Z164⟩,Z1352,Z2411,Z3225⟩,⟨(R (R Z625 u5 5) u29 29),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2642,Z3551⟩,⟨(R u65 Z856 65),(R u37 (R Z1888 u5 5) 37),Z2781,Z3920⟩,⟨Z1062,Z2179,Z2909,(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4140,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1389 u89 89),Z2467,Z3263⟩,⟨(R u7 Z719 7),(R u101 (R u65 Z1692 65) 101),(R u60 Z2658 60),Z3663⟩,⟨(R u90 Z908 90),(R u37 Z1911 37),Z2801,(R Z3940 u76 76)⟩,⟨(R u7 Z1145 7),(R u60 Z2229 60),(R u121 Z2939 121),Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4077,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1201,(R u101 Z2316 101),(R u121 Z3041 121)⟩,⟨⟨(R u71 Z366 71),Z4167,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1560,Z2541,Z3322⟩,⟨Z764,Z1799,(R Z2695 u124 124),Z3818⟩,⟨Z964,Z2023,Z2836,(R Z3966 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4096,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1224,Z2383,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z519,Z1589,Z2601,Z3443⟩,⟨Z804,Z1866,(R u101 Z2745 101),(R Z3902 u22 22)⟩,⟨Z1014,Z2057,(R (R Z2881 u64 64) u184 184),Z3986⟩⟩,⟨⟨⟨Z247,Z4118,Z247,Z247⟩,(R (R Z1362 u28 28) u155 155),Z2418,(R (R Z3233 u64 64) u191 191)⟩,⟨Z662,Z1649,Z2646,Z3602⟩,⟨Z880,(R u101 Z1892 101),Z2788,Z3926⟩,⟨Z1106,(R Z2193 u171 171),(R u57 Z2920 57),(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4145,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u90 Z1421 90),(R Z2485 u110 110),Z3298⟩,⟨(R u7 Z725 7),Z1712,Z2663,Z3670⟩,⟨Z922,(R u101 Z1935 101),Z2805,(R Z3946 u76 76)⟩,⟨(R Z1151 u151 151),(R u60 Z2233 60),Z2999,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1206 u22 22),(R Z2325 u110 110),(R u57 Z3110 57)⟩,⟨(R u1 Z398 1),Z1572,(R (R Z2565 u58 58) u178 178),Z3328⟩,⟨Z770,Z1818,Z2700,Z3824⟩,⟨Z971,Z2029,Z2843,(R Z3970 u78 78)⟩⟩,⟨⟨⟨Z156,Z4102,Z156,Z156⟩,Z1228,Z2389,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z551,(R u93 Z1595 93),(R Z2616 u179 179),Z3488⟩,⟨(R u1 Z814 1),(R u37 Z1873 37),Z2755,Z3910⟩,⟨Z1020,(R u57 Z2080 57),Z2886,Z3991⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4122,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1366 u28 28) u155 155),Z2434,Z3244⟩,⟨(R (R Z675 u10 10) u142 142),(R Z1655 u94 94),Z2650,Z3613⟩,⟨(R u90 Z892 90),(R u101 Z1899 101),Z2793,Z3930⟩,⟨Z1125,Z2217,(R u57 Z2925 57),(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4149,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1445 u76 76) u124 124),(R u57 Z2490 57),Z3305⟩,⟨(R u71 Z739 71),(R Z1734 u42 42),(R u60 Z2667 60),Z3696⟩,⟨Z935,(R Z1957 u110 110),Z2810,(R Z3950 u76 76)⟩,⟨(R u71 Z1167 71),(R u60 Z2243 60),(R u60 (R u57 Z3003 57) 60),Z4048⟩⟩⟩,⟨⟨⟨⟨Z88,Z4088,Z88,Z88⟩,Z1213,Z2343,(R u121 Z3132 121)⟩,⟨Z493,(R u93 Z1580 93),Z2586,Z3380⟩,⟨Z774,(R Z1839 u164 164),(R u37 Z2716 37),Z3868⟩,⟨Z982,Z2034,Z2856,(R Z3975 u78 78)⟩⟩,⟨⟨⟨Z160,Z4107,Z160,Z160⟩,(R (R Z1256 u26 26) u29 29),Z2404,(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1614,Z2632,Z3505⟩,⟨(R u65 Z843 65),(R u37 Z1879 37),Z2767,Z3914⟩,⟨(R u93 Z1054 93),(R u106 (R u74 Z2152 74) 106),Z2900,Z3995⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4128,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1376,(R (R Z2456 u64 64) u176 176),Z3259⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1666 1) 37),Z2654,Z3644⟩,⟨(R u90 Z899 90),(R u37 Z1906 37),Z2797,Z3936⟩,⟨Z1129,Z2221,(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4154,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R u93 (R Z1498 u89 89) 93) u94 94),(R u57 Z2503 57),(R Z3312 u124 124)⟩,⟨(R u71 Z746 71),(R u106 Z1752 106),Z2677,Z3749⟩,⟨Z944,(R u37 (R u7 Z1973 7) 37),Z2817,(R Z3955 u76 76)⟩,⟨(R u71 Z1174 71),(R u106 Z2260 106),(R u57 Z3013 57),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4073,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1191,(R u37 Z2291 37),(R u121 Z3038 121)⟩,⟨⟨(R u71 Z361 71),Z4161,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1553,(R u121 Z2529 121),Z3318⟩,⟨Z759,Z1787,Z2686,Z3795⟩,⟨Z954,(R u101 (R u71 Z2000 71) 101),Z2832,(R (R Z3961 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4093,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1221,(R Z2351 u42 42),(R u121 Z3143 121)⟩,⟨Z503,Z1585,(R Z2593 u122 122),Z3388⟩,⟨Z779,Z1852,(R u101 Z2738 101),Z3899⟩,⟨Z1001,Z2054,Z2865,Z3982⟩⟩,⟨⟨⟨Z186,Z4113,Z186,Z186⟩,Z1353,Z2412,Z3226⟩,⟨(R u93 Z641 93),Z1637,Z2643,Z3555⟩,⟨(R Z859 u89 89),(R u101 Z1889 101),Z2783,Z3923⟩,⟨(R u93 Z1067 93),Z2185,Z2910,(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4141,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1390 u89 89),(R Z2482 u110 110),Z3292⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1698 65) 101),Z2659,Z3665⟩,⟨Z917,(R u37 Z1913 37),Z2802,(R (R Z3941 u22 22) u76 76)⟩,⟨(R u7 Z1146 7),Z2230,(R u121 Z2940 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4078,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1202,(R u101 Z2317 101),(R Z3050 u124 124)⟩,⟨(R u71 Z367 71),Z1562,Z2560,Z3324⟩,⟨Z765,Z1813,(R Z2697 u124 124),Z3820⟩,⟨Z966,Z2025,Z2837,(R Z3967 u78 78)⟩⟩,⟨⟨⟨Z141,Z4099,Z141,Z141⟩,Z1225,Z2385,Z3158⟩,⟨Z538,(R u93 Z1590 93),Z2606,Z3469⟩,⟨(R (R Z805 u76 76) u78 78),Z1868,Z2748,Z3905⟩,⟨Z1017,Z2059,(R (R Z2883 u64 64) u184 184),Z3987⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4119,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R (R Z1363 u28 28) u155 155),Z2420,(R (R Z3234 u64 64) u191 191)⟩,⟨Z668,Z1650,Z2647,Z3603⟩,⟨(R (R Z885 u22 22) u26 26),(R u101 Z1895 101),Z2790,Z3927⟩,⟨Z1109,(R Z2194 u171 171),(R u57 Z2922 57),(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4146,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u90 Z1422 90),Z2486,Z3299⟩,⟨(R Z728 u143 143),Z1724,(R u60 Z2664 60),Z3689⟩,⟨Z924,(R u101 Z1937 101),Z2806,(R Z3947 u76 76)⟩,⟨(R u71 Z1158 71),(R u60 Z2240 60),(R u60 (R u57 Z3000 57) 60),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4083,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1209,Z2332,(R u57 Z3111 57)⟩,⟨(R u1 Z401 1),(R Z1574 u29 29),(R (R Z2566 u58 58) u178 178),Z3351⟩,⟨Z771,Z1822,(R u37 Z2703 37),Z3825⟩,⟨Z973,Z2030,Z2847,(R Z3972 u78 78)⟩⟩,⟨⟨⟨Z157,Z4103,Z157,Z157⟩,Z1231,Z2392,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z555,Z1604,(R Z2618 u179 179),Z3495⟩,⟨(R u1 Z821 1),(R u37 Z1874 37),Z2758,Z3911⟩,⟨Z1023,(R u121 (R u106 Z2093 106) 121),Z2892,Z3992⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4123,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1372,Z2435,Z3246⟩,⟨(R (R Z677 u10 10) u142 142),(R Z1656 u94 94),Z2651,Z3632⟩,⟨Z894,(R u101 Z1901 101),Z2794,Z3931⟩,⟨(R Z1126 u94 94),Z2218,(R u57 Z2926 57),(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z334,Z4151,Z334,Z334⟩,(R (R u93 (R Z1494 u89 89) 93) u94 94),(R u57 Z2493 57),Z3306⟩,⟨(R u71 Z740 71),(R Z1737 u42 42),Z2670,Z3742⟩,⟨Z938,Z1958,Z2811,(R Z3952 u76 76)⟩,⟨(R u71 Z1169 71),(R u106 Z2250 106),(R u57 Z3010 57),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4089,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1215,Z2344,(R u121 Z3136 121)⟩,⟨Z496,(R u93 Z1581 93),(R Z2588 u122 122),Z3382⟩,⟨Z775,(R Z1840 u164 164),(R u101 Z2729 101),(R Z3895 u76 76)⟩,⟨(R (R Z992 u28 28) u148 148),Z2035,Z2858,(R Z3976 u78 78)⟩⟩,⟨⟨⟨Z161,Z4108,Z161,Z161⟩,(R u90 (R u74 Z1328 74) 90),Z2406,(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2637,Z3545⟩,⟨(R u65 Z847 65),(R u37 Z1880 37),Z2770,Z3916⟩,⟨Z1056,(R u106 (R u74 Z2158 74) 106),Z2906,Z3997⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4129,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1377,(R (R Z2458 u64 64) u176 176),Z3260⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1672 1) 37),(R u60 Z2655 60),Z3645⟩,⟨(R u90 Z901 90),(R u37 Z1907 37),Z2798,Z3937⟩,⟨(R u7 Z1135 7),Z2222,(R u121 Z2935 121),Z4035⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4156,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1516,(R u121 Z2516 121),(R Z3313 u124 124)⟩,⟨(R u71 Z748 71),(R u106 Z1755 106),Z2679,Z3752⟩,⟨Z945,(R u37 (R u7 Z1974 7) 37),Z2821,(R Z3956 u76 76)⟩,⟨(R u71 Z1175 71),(R (R Z2274 u76 76) u124 124),(R u57 Z3014 57),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4074,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1199,(R Z2299 u173 173),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z362 71),Z4163,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1558,(R u121 Z2532 121),Z3319⟩,⟨Z761,Z1788,Z2689,Z3810⟩,⟨Z958,Z2011,Z2833,(R Z3963 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4094,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1222,(R Z2354 u42 42),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z509,Z1586,Z2594,Z3390⟩,⟨Z782,Z1853,(R u101 Z2740 101),Z3900⟩,⟨Z1002,Z2055,Z2875,Z3984⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4116,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1355,Z2414,Z3231⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z1638,Z2644,Z3599⟩,⟨Z864,(R u101 Z1890 101),Z2784,Z3924⟩,⟨(R Z1072 u69 69),Z2188,Z2911,(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4142,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1391 u89 89),(R Z2483 u110 110),Z3293⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1703 65) 101),(R u60 Z2661 60),Z3666⟩,⟨Z919,(R u101 Z1932 101),Z2803,(R Z3943 u76 76)⟩,⟨(R u7 Z1148 7),(R u60 Z2231 60),(R u121 Z2942 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4079,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1203 u22 22),(R u101 Z2320 101),Z3105⟩,⟨(R u71 Z368 71),Z1563,(R (R Z2562 u58 58) u178 178),Z3325⟩,⟨Z768,Z1814,(R Z2698 u124 124),Z3821⟩,⟨Z968,Z2026,Z2839,(R Z3968 u78 78)⟩⟩,⟨⟨⟨Z153,Z4100,Z153,Z153⟩,Z1226,Z2386,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z540 u73 73) u76 76),(R u93 Z1592 93),Z2613,Z3472⟩,⟨(R (R Z806 u76 76) u78 78),Z1869,Z2753,Z3906⟩,⟨Z1018,Z2064,(R (R Z2884 u64 64) u184 184),Z3988⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),Z4120,(R (R (R Z294 u66 66) u69 69) u78 78),(R (R (R Z294 u66 66) u69 69) u78 78)⟩,(R (R Z1364 u28 28) u155 155),Z2430,(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R Z673 u10 10) u142 142),(R Z1653 u94 94),Z2648,Z3604⟩,⟨(R (R Z889 u22 22) u26 26),(R u101 Z1896 101),Z2791,Z3928⟩,⟨(R Z1123 u94 94),(R Z2195 u171 171),(R u57 Z2923 57),(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4147,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1425,(R Z2487 u110 110),Z3300⟩,⟨(R u71 Z733 71),Z1725,(R u60 Z2665 60),Z3690⟩,⟨Z926,(R u101 Z1938 101),Z2807,(R Z3948 u76 76)⟩,⟨(R u71 Z1161 71),Z2241,(R u60 (R u57 Z3001 57) 60),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4084,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1210,Z2333,(R u57 Z3116 57)⟩,⟨(R u1 Z402 1),(R Z1577 u29 29),(R (R Z2567 u58 58) u178 178),Z3352⟩,⟨Z772,Z1824,(R u37 Z2706 37),Z3854⟩,⟨Z976,Z2031,Z2850,(R Z3973 u78 78)⟩⟩,⟨⟨⟨Z158,Z4104,Z158,Z158⟩,(R u57 Z1250 57),Z2394,(R (R Z3205 u110 110) u122 122)⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1606,(R Z2619 u179 179),Z3500⟩,⟨(R Z833 u145 145),(R u37 Z1875 37),Z2764,Z3912⟩,⟨Z1050,(R u121 (R u106 Z2096 106) 121),Z2896,Z3993⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4124,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1373,Z2437,Z3247⟩,⟨(R (R Z678 u10 10) u142 142),(R Z1658 u94 94),(R u60 Z2652 60),Z3633⟩,⟨(R u90 Z895 90),(R u101 (R Z1904 u69 69) 101),Z2795,Z3932⟩,⟨(R Z1127 u94 94),Z2219,(R u57 Z2927 57),(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4152,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R u93 (R Z1495 u89 89) 93) u94 94),(R u57 Z2497 57),Z3310⟩,⟨(R u71 Z742 71),(R u106 Z1749 106),Z2674,Z3743⟩,⟨Z940,(R u37 (R u7 Z1962 7) 37),Z2813,(R Z3953 u76 76)⟩,⟨(R u71 Z1171 71),(R u106 Z2251 106),(R u57 Z3011 57),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4090,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1217,Z2345,(R u121 Z3137 121)⟩,⟨Z497,(R u93 Z1582 93),(R Z2589 u122 122),Z3384⟩,⟨Z776,(R Z1842 u164 164),(R u101 Z2732 101),(R Z3896 u76 76)⟩,⟨(R (R Z994 u28 28) u148 148),Z2048,Z2859,(R Z3978 u78 78)⟩⟩,⟨⟨⟨Z162,Z4109,Z162,Z162⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2408,(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2638,Z3546⟩,⟨(R u65 Z849 65),(R u37 Z1882 37),(R Z2776 u22 22),Z3918⟩,⟨(R u93 Z1058 93),(R (R (R u106 Z2164 106) u110 110) u122 122),Z2907,Z3998⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4130,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1384,(R (R Z2460 u64 64) u176 176),Z3261⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1677 1) 37),(R u60 Z2656 60),Z3651⟩,⟨Z903,(R u37 Z1908 37),Z2799,Z3938⟩,⟨(R u7 Z1137 7),Z2223,(R u121 Z2936 121),Z4036⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4157,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1521 u22 22) u26 26) u29 29),(R u121 Z2519 121),(R Z3315 u124 124)⟩,⟨(R u71 Z749 71),(R Z1761 u66 66),Z2680,Z3754⟩,⟨Z947,(R u101 (R u71 Z1988 71) 101),Z2824,(R Z3958 u76 76)⟩,⟨Z1182,Z2276,(R u57 Z3015 57),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4075,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1200,(R u101 Z2313 101),(R u121 Z3040 121)⟩,⟨⟨(R u71 Z364 71),Z4164,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1559,Z2537,Z3321⟩,⟨Z762,Z1791,Z2692,Z3816⟩,⟨Z961,Z2022,Z2834,(R Z3965 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4095,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1223,Z2382,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z512,Z1588,Z2600,Z3424⟩,⟨Z794,Z1865,(R u101 Z2742 101),(R Z3901 u22 22)⟩,⟨Z1005,Z2056,(R (R Z2880 u64 64) u184 184),Z3985⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4117,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1358,Z2415,(R (R Z3232 u64 64) u191 191)⟩,⟨Z655,Z1639,Z2645,Z3601⟩,⟨Z868,(R u101 Z1891 101),Z2786,Z3925⟩,⟨Z1103,(R Z2191 u171 171),(R u57 Z2919 57),(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4143,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1393 u89 89),(R Z2484 u110 110),Z3294⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1704 65) 101),(R u60 Z2662 60),Z3668⟩,⟨Z921,(R u101 Z1934 101),Z2804,(R Z3945 u76 76)⟩,⟨(R u7 Z1149 7),Z2232,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z4080,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,(R Z1205 u22 22),(R u101 Z2322 101),(R u57 Z3106 57)⟩,⟨(R u71 Z369 71),Z1571,(R (R Z2563 u58 58) u178 178),Z3327⟩,⟨Z769,Z1817,(R Z2699 u124 124),Z3823⟩,⟨Z970,Z2028,Z2841,(R Z3969 u78 78)⟩⟩,⟨⟨⟨Z155,Z4101,Z155,Z155⟩,Z1227,Z2388,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z541 u73 73) u76 76),(R u93 Z1594 93),(R Z2615 u179 179),Z3473⟩,⟨Z811,Z1870,Z2754,Z3909⟩,⟨Z1019,(R u57 Z2076 57),(R (R Z2885 u64 64) u184 184),Z3989⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z4121,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,(R (R Z1365 u28 28) u155 155),Z2432,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z674 u10 10) u142 142),(R Z1654 u94 94),(R u60 Z2649 60),Z3610⟩,⟨Z891,(R u101 Z1898 101),Z2792,Z3929⟩,⟨(R Z1124 u94 94),Z2201,(R u57 Z2924 57),(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4148,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u90 Z1431 90),Z2488,Z3304⟩,⟨(R u71 Z736 71),Z1728,Z2666,Z3694⟩,⟨Z932,(R u101 Z1941 101),Z2808,(R Z3949 u76 76)⟩,⟨(R u71 Z1163 71),(R u60 Z2242 60),(R u60 (R u57 Z3002 57) 60),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4087,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1212,Z2339,(R u57 Z3117 57)⟩,⟨(R (R Z410 u10 10) u137 137),(R Z1579 u29 29),Z2580,Z3373⟩,⟨Z773,Z1825,(R u37 Z2712 37),Z3866⟩,⟨Z977,Z2033,Z2855,(R Z3974 u78 78)⟩⟩,⟨⟨⟨Z159,Z4106,Z159,Z159⟩,(R u57 Z1251 57),Z2401,(R (R Z3206 u94 94) u122 122)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1608,Z2629,Z3501⟩,⟨(R u65 Z840 65),(R u37 Z1876 37),Z2765,Z3913⟩,⟨(R u93 Z1051 93),(R u121 Z2102 121),Z2898,Z3994⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4125,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1374,Z2450,Z3258⟩,⟨Z705,Z1659,Z2653,Z3635⟩,⟨Z897,Z1905,Z2796,Z3935⟩,⟨(R Z1128 u94 94),Z2220,(R u57 Z2928 57),(R Z4015 u22 22)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4153,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R u93 (R Z1496 u89 89) 93) u94 94),(R u57 Z2499 57),(R Z3311 u124 124)⟩,⟨(R u71 Z745 71),Z1750,Z2676,Z3746⟩,⟨Z943,(R u37 (R u7 Z1971 7) 37),Z2815,(R Z3954 u76 76)⟩,⟨(R u71 Z1172 71),Z2254,(R u57 Z3012 57),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4091,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1219,Z2349,(R u121 (R u93 Z3138 93) 121)⟩,⟨Z499,(R u93 Z1583 93),(R Z2591 u122 122),Z3385⟩,⟨Z777,(R Z1843 u164 164),(R u101 Z2734 101),(R Z3897 u78 78)⟩,⟨(R (R Z995 u28 28) u148 148),Z2051,Z2862,(R Z3979 u78 78)⟩⟩,⟨⟨⟨Z163,Z4110,Z163,Z163⟩,Z1341,Z2409,Z3211⟩,⟨Z599,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2641,Z3550⟩,⟨(R u65 Z853 65),(R u37 Z1885 37),Z2780,Z3919⟩,⟨(R u93 Z1060 93),Z2170,Z2908,(R Z4000 u22 22)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4131,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1388 u89 89),(R (R Z2461 u64 64) u176 176),Z3262⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1678 1) 37),Z2657,Z3661⟩,⟨(R u90 Z905 90),(R u37 Z1910 37),Z2800,(R (R Z3939 u76 76) u78 78)⟩,⟨(R u7 Z1139 7),Z2228,(R u121 Z2937 121),Z4037⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4158,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1522 u22 22) u26 26) u29 29),(R u121 Z2523 121),(R Z3316 u124 124)⟩,⟨(R u71 Z751 71),Z1765,Z2683,Z3756⟩,⟨Z950,(R u101 (R u71 Z1997 71) 101),Z2829,(R Z3959 u76 76)⟩,⟨Z1187,(R u37 Z2278 37),(R u121 Z3036 121),Z4071⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458819 ok2458819)
