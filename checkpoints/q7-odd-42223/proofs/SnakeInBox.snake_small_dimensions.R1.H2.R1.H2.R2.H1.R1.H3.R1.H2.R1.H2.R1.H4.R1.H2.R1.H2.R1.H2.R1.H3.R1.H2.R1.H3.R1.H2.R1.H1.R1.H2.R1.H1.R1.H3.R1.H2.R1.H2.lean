import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2475657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912810024) (lf 57349) (lf 57349)) (lf 1026913085091496068) (lf 1794255) (lf 16980484301)) (node (node (lf 95118293082253) (lf 14362894422) (lf 95118293082253) (lf 95118293082253)) (lf 270242368941539340) (lf 4353854988144777773126) (lf 8255135803)) (node (lf 954848892909928580) (lf 491540) (lf 139103053766869) (lf 3260721)) (node (lf 990879889489084556) (lf 811075) (lf 486445941139456068) (lf 1695879))) (node (node (node (lf 1409359877) (lf 139649520484396) (lf 1409359877) (lf 1409359877)) (lf 96218610196643) (lf 14832738501) (lf 140203773485287)) (node (node (lf 1695889) (lf 125357748158536) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 48934106603545) (lf 141304359002337)) (node (lf 100615985488019) (lf 105565532897432) (lf 1826911) (lf 3293515)) (node (lf 1302683) (lf 125908377215173) (lf 127558852591782) (lf 92369177608216))) (node (node (node (lf 188423) (lf 12482797626) (lf 188423) (lf 188423)) (lf 468400752277372936) (lf 1712209) (lf 1153052362329948336)) (node (node (lf 14026940557) (lf 17046683727) (lf 14026940557) (lf 14026940557)) (lf 11215841098488869093392) (lf 123709622509781) (lf 3293443)) (node (lf 119309428007061) (lf 12953542815) (lf 122610245099679) (lf 3244397)) (node (lf 106113677910173) (lf 8486466157489704943750) (lf 128108608659625) (lf 139648178307096))) (node (node (node (lf 79791760605864921497911300) (lf 13893107776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1400875) (lf 6107619411) (lf 1876181)) (node (node (lf 1220629) (lf 139653010145376) (lf 1220629) (lf 1220629)) (lf 11879653521) (lf 6241869907) (lf 3277079)) (node (lf 120407060603027) (lf 1144019870683611294) (lf 123710025179297) (lf 11275395112)) (node (lf 8265006124671624741008) (lf 128107668906181) (lf 16040960235) (lf 2064540)))) (node (node (node (node (lf 9518817198302440767492) (lf 105564659515436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 25841275035683) (lf 1925339) (lf 139104127393965)) (node (node (lf 918820095555379332) (lf 15302418532) (lf 918820095555379332) (lf 918820095555379332)) (lf 792728653582860428) (lf 122610110881991) (lf 2089087)) (node (lf 47830836387863) (lf 64874877435926) (lf 139103322218709) (lf 3309885)) (node (lf 2214846491) (lf 46734412161093) (lf 59380608049220) (lf 14362402902))) (node (node (node (lf 10000343173) (lf 13087719478) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 14832738445) (lf 16040960177)) (node (node (lf 1695903) (lf 14227767375) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 5973401673) (lf 141304358772929)) (node (lf 7896026205551422750854) (lf 67624059232299) (lf 53332690001951) (lf 3342673)) (node (lf 1826975) (lf 8412670172896167502018) (lf 7047274597) (lf 105563317338136))) (node (node (node (lf 1237127) (lf 13893058618) (lf 1237127) (lf 1237127)) (lf 97318121824393) (lf 12396576851988690042896) (lf 974947)) (node (node (lf 11879587985) (lf 125358553464916) (lf 11879587985) (lf 11879587985)) (lf 11879702701) (lf 123709622509721) (lf 3211529)) (node (lf 7969714099905612644488) (lf 17114341559) (lf 9371950412022486253726) (lf 3285391)) (node (lf 123708011454623) (lf 57729796874309) (lf 15638241481) (lf 12483526714))) (node (node (node (lf 110511187370117) (lf 125357211287616) (lf 110511187370117) (lf 110511187370117)) (lf 102816082665643) (lf 48933972254741) (lf 974935)) (node (node (lf 46730922074117) (lf 16913317990) (lf 46730922074117) (lf 46730922074117)) (lf 483379) (lf 14967087323) (lf 3178785)) (node (lf 981871590655615122) (lf 4362567728) (lf 9445746397716005191888) (lf 12214919222)) (node (lf 11476967587) (lf 8560226109437932765320) (lf 1941613) (lf 102265856147496)))) (node (node (node (node (lf 1597573) (lf 11543371820) (lf 1597573) (lf 1597573)) (lf 56628003282983) (lf 6241787981) (lf 69826438291503)) (node (node (lf 647185) (lf 2064579) (lf 647185) (lf 647185)) (lf 1062944631225090188) (lf 122060287959190) (lf 69827176611934)) (node (lf 84022336846697872777953286) (lf 12416639127) (lf 139103322218653) (lf 3211591)) (node (lf 6375596059) (lf 55530236715013) (lf 61029808136231) (lf 15301927012))) (node (node (node (lf 11074117765) (lf 116560447045686) (lf 11074117765) (lf 11074117765)) (lf 127005875364007) (lf 663631) (lf 15906709713)) (node (node (lf 2214731785) (lf 15033172047) (lf 2214731785) (lf 2214731785)) (lf 1450033) (lf 53332287332377) (lf 17248821441)) (node (lf 396330512580509704) (lf 12550758555) (lf 105784551419033653416149022) (lf 3178845)) (node (lf 53330676293663) (lf 1630279) (lf 7047274537) (lf 10201194520))) (node (node (node (lf 22541666164741) (lf 125356808634426) (lf 22541666164741) (lf 22541666164741)) (lf 128105521160357) (lf 15101206729) (lf 1007699)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 119311307448473) (lf 3244303)) (node (lf 7969822190145161560200) (lf 12550856863) (lf 53332689952801) (lf 3187075)) (node (lf 106113677893777) (lf 3837319128084159971336) (lf 1049465172316979368) (lf 13423050824))) (node (node (node (lf 110512261177481) (lf 13422362691) (lf 110512261177481) (lf 110512261177481)) (lf 129205167038635) (lf 396363501956268052) (lf 8523800631)) (node (lf 86321931657363) (lf 3691405347) (lf 1810525) (lf 3211559)) (node (lf 86322065875085) (lf 12953526449) (lf 9445746396616225063072) (lf 12886007872)) (node (lf 125905424130211) (lf 647245) (lf 15906726117) (lf 109962437656616)))) (node (node (node (node (lf 1597587) (lf 123156845821996) (lf 1597587) (lf 1597587)) (lf 56628540203047) (lf 7315628109) (lf 17114718443)) (node (node (lf 9961593105864873607174) (lf 13893173320) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 1777753) (lf 17249067231)) (node (lf 118207768879251) (lf 106115288719513) (lf 139103053652125) (lf 3162443)) (node (lf 10805829783) (lf 97926681079912863791333380) (lf 131407143297191) (lf 2064519))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 1712335) (lf 17248886961)) (node (node (lf 5436088337) (lf 15435874383) (lf 5436088337) (lf 5436088337)) (lf 35737416605737) (lf 6510288969) (lf 3227907)) (node (lf 119307280507029) (lf 4362575917) (lf 123710025195679) (lf 3211615)) (node (lf 53330676293649) (lf 98531217821735768159698950) (lf 57731139051561) (lf 123155503644696))) (node (node (node (lf 40134926016521) (lf 12885450816) (lf 40134926016521) (lf 40134926016521)) (lf 8560081976655523119240) (lf 8265082710607389065360) (lf 679987)) (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 12953460909) (lf 977398781112287384) (lf 3178773)) (node (lf 87421711769747) (lf 17114259631) (lf 436900846807679008) (lf 10201653272)) (node (lf 123705863905425) (lf 114912455614601) (lf 7315742763) (lf 14362574934))) (node (node (node (lf 7379454317793297612932) (lf 1695939) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1053944579064422562) (lf 990910679573102740) (lf 8523833451)) (node (lf 117108525703317) (lf 4094058517) (lf 1567303803656110156) (lf 3244331)) (node (lf 121506572181645) (lf 1597507) (lf 7181492323) (lf 13422362631)) (node (lf 125905424130181) (lf 1695949) (lf 139104127639725) (lf 117659019165736))))) (node (node (node (node (node (lf 155653) (lf 139649252048936) (lf 155653) (lf 155653)) (lf 1026915284114751620) (lf 1925327) (lf 16980484269)) (node (node (lf 112710479126669) (lf 15033172035) (lf 112710479126669) (lf 112710479126669)) (lf 486421748326440972) (lf 4353854988144777773078) (lf 13946306040904549089338)) (node (lf 1237015) (lf 1499191) (lf 121510733455517) (lf 3326257)) (node (lf 990878240020267148) (lf 1614019) (lf 59380608049250) (lf 14227767303))) (node (node (node (lf 4630585349) (lf 102266795671606) (lf 4630585349) (lf 4630585349)) (lf 100616656707747) (lf 15906480325) (lf 9372022478413690945710)) (node (node (lf 1302663) (lf 126457259802696) (lf 1302663) (lf 1302663)) (lf 1450159) (lf 53332287348809) (lf 141304359002305)) (node (lf 118209782145171) (lf 101717040758936) (lf 53332690034775) (lf 3342667)) (node (lf 14966579355) (lf 117111478853765) (lf 1071984270166769830) (lf 94568200896536))) (node (node (node (lf 319495) (lf 13087752250) (lf 319495) (lf 319495)) (lf 57177826205704) (lf 53331750395977) (lf 1153052362061512880)) (node (node (lf 10805715081) (lf 17047347326) (lf 10805715081) (lf 10805715081)) (lf 11215908654132681342992) (lf 119311441764553) (lf 3326211)) (node (lf 119309428072601) (lf 17114341563) (lf 8265145767599913156766) (lf 3309933)) (node (lf 123705863954589) (lf 1646665) (lf 15638257865) (lf 11275567144))) (node (node (node (lf 84122371432581) (lf 116561118134336) (lf 84122371432581) (lf 84122371432581)) (lf 32438613270563) (lf 102157552558725185994768402) (lf 16913301716)) (node (node (lf 1677893651) (lf 126459138850916) (lf 1677893651) (lf 1677893651)) (lf 12953460881) (lf 6376087635) (lf 3326231)) (node (lf 120409073885339) (lf 1144016572148727966) (lf 123709890961617) (lf 11543085063)) (node (lf 1335331) (lf 128107668971721) (lf 15906726059) (lf 17046929534)))) (node (node (node (node (lf 1106053) (lf 11543273516) (lf 1106053) (lf 1106053)) (lf 30239321546787) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 918828891648401540) (lf 15435874371) (lf 918828891648401540) (lf 918828891648401540)) (lf 1062946280693907620) (lf 122609976533143) (lf 69827243663455)) (node (lf 47832447000599) (lf 531454995955236886) (lf 123709890928797) (lf 3326269)) (node (lf 2214846487) (lf 55530505183301) (lf 15638241445) (lf 15033171975))) (node (node (node (lf 11074084997) (lf 109963377180726) (lf 11074084997) (lf 11074084997)) (lf 127005875314855) (lf 15906480269) (lf 17248936169)) (node (node (lf 1695919) (lf 14228774996) (lf 1695919) (lf 1695919)) (lf 1433767) (lf 5973401625) (lf 17249050849)) (node (lf 1253401) (lf 270248416591036442) (lf 69825498701855) (lf 3227987)) (node (lf 1318945) (lf 7822338331541218279556) (lf 57731273498697) (lf 10201096216))) (node (node (node (lf 1368199) (lf 116560715481146) (lf 1368199) (lf 1368199)) (lf 101716168335497) (lf 14027432137) (lf 974931)) (node (node (lf 14027071633) (lf 126458065109076) (lf 14027071633) (lf 14027071633)) (lf 106114751783081) (lf 119311441666201) (lf 3227913)) (node (lf 7969822190145161576596) (lf 17114341551) (lf 1843297) (lf 3309935)) (node (lf 88521223381137) (lf 44535120437257) (lf 15638241449) (lf 12886179904))) (node (node (node (lf 110512261111941) (lf 126456722931776) (lf 110512261111941) (lf 110512261111941)) (lf 129204361732267) (lf 51132995510293) (lf 974903)) (node (node (lf 5704458261) (lf 139653412798566) (lf 5704458261) (lf 5704458261)) (lf 417827) (lf 14832853147) (lf 3211553)) (node (lf 981886983952629915) (lf 4362567712) (lf 9445746397716005191840) (lf 12482723847)) (node (lf 11476983971) (lf 8560262138234951729288) (lf 59930565189677) (lf 105564391079976)))) (node (node (node (node (lf 1204359) (lf 13892943916) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 7315529805) (lf 13503516619794991923246)) (node (node (lf 385055) (lf 17046683715) (lf 385055) (lf 385055)) (lf 1062946280693858444) (lf 118761685827734) (lf 69827176546398)) (node (lf 84023517438318590189256710) (lf 12282290327) (lf 139103053717709) (lf 3227975)) (node (lf 6375596055) (lf 55531042086981) (lf 4353927054535982596166) (lf 15435874311))) (node (node (node (lf 13221601413) (lf 117659958689846) (lf 13221601413) (lf 13221601413)) (lf 6715398561535624495238) (lf 647239) (lf 15906709681)) (node (node (lf 3288473609) (lf 15034081376) (lf 3288473609) (lf 3288473609)) (lf 26941189365801) (lf 5973385289) (lf 3162371)) (node (lf 396334361072549896) (lf 12550750362) (lf 105785658228184424664121374) (lf 3244381)) (node (lf 35736342700049) (lf 56630687899719) (lf 57731273269289) (lf 13892780056))) (node (node (node (lf 40134925950981) (lf 126456320278586) (lf 40134925950981) (lf 40134925950981)) (lf 128105521160329) (lf 123709085524113) (lf 1007667)) (node (node (lf 1543675923) (lf 125358687682646) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 123709622395033) (lf 3260687)) (node (lf 1269787) (lf 17114292407) (lf 53332555735073) (lf 3219847)) (node (lf 123705863938193) (lf 3837319128084159954952) (lf 1925227) (lf 1278031))) (node (node (node (lf 110512261243017) (lf 13423370312) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022243) (lf 414379549934518292) (lf 7986798679)) (node (lf 117108257235091) (lf 3691405331) (lf 53332555817045) (lf 3227943)) (node (lf 121506572230805) (lf 12953526433) (lf 6913040483) (lf 1597447)) (node (lf 125905692565667) (lf 745551) (lf 16980484331) (lf 11274936360)))) (node (node (node (node (lf 1597603) (lf 125355869110316) (lf 1597603) (lf 1597603)) (lf 88858040197222780681601030) (lf 14027432133) (lf 17114718439)) (node (node (lf 1187975) (lf 116561655005256) (lf 1187975) (lf 1187975)) (lf 7449485359) (lf 53332287348821) (lf 17114718431)) (node (lf 100615985504407) (lf 101717107875993) (lf 9298167940976811344076) (lf 3195211)) (node (lf 1319071) (lf 117111747322053) (lf 130857454854342) (lf 17046683655))) (node (node (node (lf 7231862348606289805445) (lf 16912924726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26391030841352) (lf 1695943) (lf 1153052362330144976)) (node (node (lf 5436219409) (lf 15436734566) (lf 5436219409) (lf 5436219409)) (lf 26941055115281) (lf 53332287234073) (lf 3252619)) (node (lf 119307817394327) (lf 1423172670715281452) (lf 140202833862871) (lf 3277151)) (node (lf 10625612834976808763408) (lf 127008023060679) (lf 7047028777) (lf 125354526933016))) (node (node (node (lf 40134926082057) (lf 13087801408) (lf 40134926082057) (lf 40134926082057)) (lf 8560118005452542083208) (lf 5839167571) (lf 549504032302579762)) (node (node (lf 10403094675) (lf 125359358771296) (lf 10403094675) (lf 10403094675)) (lf 11879686289) (lf 1008925627771322520) (lf 3227925)) (node (lf 102815008792731) (lf 17114259615) (lf 436899747296051232) (lf 1277959)) (node (lf 123708011454617) (lf 128107668906183) (lf 7449960547) (lf 15033663584))) (node (node (node (lf 1155085) (lf 14227767363) (lf 1155085) (lf 1155085)) (lf 1417261) (lf 1761367) (lf 8523833435)) (node (lf 117108257235077) (lf 491570) (lf 123709890978005) (lf 3309867)) (node (lf 720662262378037388) (lf 565315) (lf 6913024035) (lf 13422878792)) (node (lf 125905692565637) (lf 1679555) (lf 16980484325) (lf 123156577386536))))) (node (node (node (node (node (lf 286725) (lf 100067101294636) (lf 286725) (lf 286725)) (lf 1026915284316102788) (lf 1794243) (lf 15906480301)) (node (node (lf 95118293049477) (lf 15033983072) (lf 95118293049477) (lf 95118293049477)) (lf 130303739125925) (lf 4353827965996922093590) (lf 16980484317)) (node (lf 30238247673875) (lf 30239925518358) (lf 139103053766813) (lf 3244349)) (node (lf 990879889489035404) (lf 1630403) (lf 57181383442500) (lf 14228185172))) (node (node (node (lf 4630683653) (lf 105565330604086) (lf 4630683653) (lf 4630683653)) (lf 127004935774371) (lf 13758931085) (lf 16040960233)) (node (node (lf 1433735) (lf 16913072200) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 6510288983) (lf 17249067233)) (node (lf 118209782210711) (lf 105565532782744) (lf 69825498701915) (lf 3178833)) (node (lf 1302679) (lf 125907571875973) (lf 130857387475110) (lf 100065759117336))) (node (node (node (lf 581639) (lf 109963645616186) (lf 581639) (lf 581639)) (lf 92919941079177) (lf 53331750395921) (lf 1153051262549885104)) (node (node (lf 11879456905) (lf 117661971955796) (lf 11879456905) (lf 11879456905)) (lf 97318524526761) (lf 119311441764505) (lf 3350935)) (node (lf 119309428007049) (lf 12953510063) (lf 9371954918371161129118) (lf 3211631)) (node (lf 106113677910169) (lf 44535120453701) (lf 15638257833) (lf 11544002604))) (node (node (node (lf 92918464454789) (lf 117660629778496) (lf 92918464454789) (lf 92918464454789)) (lf 10994736874783114616866) (lf 1744981) (lf 1040503)) (node (node (lf 5704425491) (lf 16913301604) (lf 5704425491) (lf 5704425491)) (lf 7084346957107568115856) (lf 6376087579) (lf 3195163)) (node (lf 102815008776339) (lf 1581121) (lf 141302345474265) (lf 11543830572)) (node (lf 441380254091886627) (lf 8560262142083443769540) (lf 16040943787) (lf 94569274638376)))) (node (node (node (node (lf 1204357) (lf 13087637548) (lf 1204357) (lf 1204357)) (lf 56627600613411) (lf 1679437) (lf 69826438324327)) (node (node (lf 918828892453707908) (lf 15436636262) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707655931444491223180) (lf 122060287959238) (lf 572024230805094494)) (node (lf 47832446984211) (lf 64874877337622) (lf 139103322218701) (lf 3350935)) (node (lf 6375612447) (lf 55531042054213) (lf 1062977070777794724) (lf 15033491552))) (node (node (node (lf 13221568645) (lf 12214460470) (lf 13221568645) (lf 13221568645)) (lf 100617059360931) (lf 8707854109071898083468) (lf 16040927441)) (node (node (lf 927837191354318982) (lf 14362001487) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 53332287332425) (lf 17249050817)) (node (lf 13745439023113) (lf 549472143847866394) (lf 69825364451415) (lf 3277139)) (node (lf 35736342749209) (lf 8412634141899923931268) (lf 57731273498665) (lf 13087473688))) (node (node (node (lf 1630343) (lf 117660227125306) (lf 1630343) (lf 1630343)) (lf 101716705222821) (lf 15101206733) (lf 974899)) (node (node (lf 14027202705) (lf 16913170516) (lf 14027202705) (lf 14027202705)) (lf 11879702697) (lf 123709622493385) (lf 3162383)) (node (lf 7969822186296669536392) (lf 17114341535) (lf 53332690051153) (lf 3342703)) (node (lf 106113677893785) (lf 3837319128084159971396) (lf 128108474212521) (lf 1278019))) (node (node (node (lf 92919001391241) (lf 16913006656) (lf 92919001391241) (lf 92919001391241)) (lf 102815948431523) (lf 414379549934633028) (lf 8523800679)) (node (node (lf 5704425477) (lf 17047715966) (lf 5704425477) (lf 5704425477)) (lf 417811) (lf 14967070875) (lf 3244321)) (node (lf 981886983952621714) (lf 4362469408) (lf 9445746397716005126304) (lf 12483354682)) (node (lf 93469629776035) (lf 8560262142083443769480) (lf 59930162339885) (lf 11274838056)))) (node (node (node (node (lf 1335431) (lf 116559775957036) (lf 1335431) (lf 1335431)) (lf 30239724199971) (lf 6241755205) (lf 13503584176538449985582)) (node (node (lf 647199) (lf 17047249022) (lf 647199) (lf 647199)) (lf 1433647) (lf 999917878962077846) (lf 69826908110942)) (node (lf 84023517546408279781031942) (lf 101167352037526) (lf 121510330736797) (lf 3260743)) (node (lf 423355959239458838) (lf 55531042021381) (lf 4353927054535982596134) (lf 15436144742))) (node (node (node (lf 11074183301) (lf 123157516910646) (lf 11074183301) (lf 11074183301)) (lf 8486285992611741450374) (lf 778319) (lf 15906513073)) (node (node (lf 5435957257) (lf 15301640271) (lf 5435957257) (lf 5435957257)) (lf 35737416622125) (lf 48933972287513) (lf 3187075)) (node (lf 396334361072533512) (lf 4362575931) (lf 123710025195735) (lf 3277149)) (node (lf 53328528744465) (lf 98530627489893313900199942) (lf 7047258185) (lf 116558433779736))) (node (node (node (lf 22541666230281) (lf 16912957498) (lf 22541666230281) (lf 22541666230281)) (lf 6789194545579406164104) (lf 14027399313) (lf 811091)) (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 11879686313) (lf 1008925627905638600) (lf 3293455)) (node (lf 50031738740763) (lf 17114292399) (lf 436900847076180048) (lf 3277179)) (node (lf 123708011454621) (lf 128106595147973) (lf 7449976939) (lf 1695900))) (node (node (node (lf 6198790635083801870468) (lf 1695811) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 837765199746654370) (lf 14832836821) (lf 7986798647)) (node (lf 117108525670547) (lf 3959840803) (lf 53332555767885) (lf 3309863)) (node (lf 121506572230797) (lf 17248559265) (lf 7181475939) (lf 1105987)) (node (lf 95119098552453) (lf 876623) (lf 15906726061) (lf 13892911144)))) (node (node (node (node (lf 873787397950718084) (lf 126455380754476) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811084653856798556166) (lf 14832771277) (lf 16040911023)) (node (node (lf 1302673) (lf 117661166649416) (lf 1302673) (lf 1302673)) (lf 7449468971) (lf 48934106603593) (lf 140754603065566)) (node (lf 118208171548823) (lf 106115288604825) (lf 9298167940976811344028) (lf 3244363)) (node (lf 14966595743) (lf 125907840344261) (lf 130857454854310) (lf 17046757502))) (node (node (node (lf 1105927) (lf 139650191573046) (lf 1105927) (lf 1105927)) (lf 57177826205734) (lf 1827023) (lf 1153052362330144944)) (node (node (lf 9731940489) (lf 2064463) (lf 9731940489) (lf 9731940489)) (lf 35737416605713) (lf 6510288921) (lf 3260675)) (node (lf 119307280507017) (lf 12953542839) (lf 140202833862815) (lf 3318163)) (node (lf 10625756950164884619280) (lf 7896134315035445444742) (lf 15638257893) (lf 126454038577176))) (node (node (node (lf 79790579942186610048679940) (lf 109964048269376) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034123400) (lf 6107603027) (lf 2072805)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 106114751733905) (lf 1794139) (lf 3211543)) (node (lf 120407194837147) (lf 864793395251757214) (lf 123710025212121) (lf 1278087)) (node (lf 123708011454609) (lf 128106595147913) (lf 8255299691) (lf 15302099044))) (node (node (node (lf 86321394720901) (lf 14228676692) (lf 86321394720901) (lf 86321394720901)) (lf 59927477723179) (lf 52232641470487) (lf 8523833403)) (node (lf 117108525670533) (lf 4026941460) (lf 139103322218715) (lf 3178801)) (node (lf 8117288054694580748428) (lf 581699) (lf 1876069) (lf 1695751)) (node (lf 774711505958748292) (lf 1794253) (lf 15906676941) (lf 125355600674856))))) (node (node (node (node (node (lf 286739) (lf 102266124582956) (lf 286739) (lf 286739)) (lf 1368103) (lf 1925315) (lf 139104127590573)) (node (node (lf 112711552966797) (lf 15301640259) (lf 112711552966797) (lf 112711552966797)) (lf 130303739076749) (lf 4353854988144777674774) (lf 140754468831452)) (node (lf 30238650343447) (lf 64874877435942) (lf 123709890928845) (lf 3277117)) (node (lf 1302559) (lf 1613893) (lf 59380406698052) (lf 14362001415))) (node (node (node (lf 9463472261) (lf 12214362166) (lf 9463472261) (lf 9463472261)) (lf 100617059377319) (lf 15906611405) (lf 16040960209)) (node (node (lf 1433759) (lf 139651399532616) (lf 1433759) (lf 1433759)) (lf 1433771) (lf 53332287348761) (lf 17249067201)) (node (lf 6715326495144419672198) (lf 1531963) (lf 69825498701911) (lf 3211601)) (node (lf 14966579351) (lf 117111747289221) (lf 1908841) (lf 102264782405656))) (node (node (node (lf 1122439) (lf 12482895930) (lf 1122439) (lf 1122439)) (lf 128104447402149) (lf 53331750363153) (lf 1007735)) (node (node (lf 14026940553) (lf 123159530176596) (lf 14026940553) (lf 14026940553)) (lf 106114751783085) (lf 123709622509769) (lf 3178761)) (node (lf 6789122479188201341064) (lf 12953510047) (lf 9371954918370892693662) (lf 3244399)) (node (lf 123705863954585) (lf 40136939708425) (lf 128108608430249) (lf 12215091254))) (node (node (node (lf 92919001325701) (lf 123158187999296) (lf 92919001325701) (lf 92919001325701)) (lf 10994736881380318601250) (lf 46734814781461) (lf 974951)) (node (node (lf 1677893637) (lf 139653278580836) (lf 1677893637) (lf 1677893637)) (lf 450611) (lf 4501428942933745877018) (lf 3244315)) (node (lf 120409073868947) (lf 35738221944865) (lf 123709622460577) (lf 12214255623)) (node (lf 11208532131) (lf 7969930299079227113608) (lf 130857723322538) (lf 100066832859176)))) (node (node (node (node (lf 1335429) (lf 109962706092076) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 5436448837) (lf 69826438324271)) (node (node (lf 253969) (lf 2064451) (lf 253969) (lf 253969)) (lf 1062946280693907596) (lf 999917878962077846) (lf 69827176611950)) (node (lf 47832447049751) (lf 12416639143) (lf 123709890863261) (lf 3178821)) (node (lf 2080595991) (lf 46734143692805) (lf 1892455) (lf 15301640199))) (node (node (node (lf 10000375941) (lf 13893025846) (lf 10000375941) (lf 10000375941)) (lf 127005875298467) (lf 1695823) (lf 17248919785)) (node (node (lf 1187857) (lf 14362992726) (lf 1187857) (lf 1187857)) (lf 1958063) (lf 6510288981) (lf 141304224555201)) (node (lf 396334361072549908) (lf 549471593488007194) (lf 69825364418591) (lf 3342675)) (node (lf 53328528793625) (lf 8412670172895966150788) (lf 7047274569) (lf 109961363914776))) (node (node (node (lf 1122313) (lf 123157785346106) (lf 1122313) (lf 1122313)) (lf 128104984289445) (lf 14027432081) (lf 1007715)) (node (node (lf 7674638256168252833928) (lf 139652204838996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460911) (lf 123709622493337) (lf 3211535)) (node (lf 7969822190145161576584) (lf 12550856879) (lf 53332690051105) (lf 3252619)) (node (lf 123705863938201) (lf 3837319124235667931144) (lf 15638012073) (lf 1597596))) (node (node (node (lf 110511187435657) (lf 139650862661696) (lf 110511187435657) (lf 110511187435657)) (lf 129204227498147) (lf 414379549934632980) (lf 8523800663)) (node (lf 10182981044251920580612) (lf 3959873587) (lf 122060556427418) (lf 3277089)) (node (lf 121506840682651) (lf 35738154827808) (lf 9445746397715736690848) (lf 12885426183)) (node (lf 95119098552483) (lf 8560262142083443753096) (lf 1639370194860736556) (lf 13087604776)))) (node (node (node (node (lf 1335443) (lf 117659287601196) (lf 1335443) (lf 1335443)) (lf 56628540137507) (lf 7315497029) (lf 16040943847)) (node (node (lf 647215) (lf 13422420040) (lf 647215) (lf 647215)) (lf 3288719403) (lf 122060220711062) (lf 572024230805094494)) (node (lf 100615582834835) (lf 106115288719529) (lf 139103053717661) (lf 3342663)) (node (lf 10805829787) (lf 97926090784102505085681668) (lf 4353900032388126785574) (lf 2064391))) (node (node (node (lf 13221666949) (lf 125356540198966) (lf 13221666949) (lf 13221666949)) (lf 8486322024707295297670) (lf 909391) (lf 17248886993)) (node (node (lf 3288604689) (lf 15302516836) (lf 3288604689) (lf 3288604689)) (lf 35737416622121) (lf 5973385241) (lf 3195139)) (node (lf 101715094462613) (lf 4094124077) (lf 140202833862875) (lf 3162463)) (node (lf 53330676293657) (lf 98531217785703672605851654) (lf 7047258153) (lf 117657945423896))) (node (node (node (lf 40133852274697) (lf 139650460008506) (lf 40133852274697) (lf 40133852274697)) (lf 8560118009301034123428) (lf 15101206673) (lf 811059)) (node (node (lf 3422740499) (lf 16913186902) (lf 3422740499) (lf 3422740499)) (lf 106114751766673) (lf 1008925627905638552) (lf 3326223)) (node (lf 1270064574955216914) (lf 17114292383) (lf 436900847076180000) (lf 10200743943)) (node (lf 106113677861009) (lf 119311039013063) (lf 8255283307) (lf 14228357204))) (node (node (node (lf 7379454313395251101828) (lf 1597519) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053937981860438178) (lf 14832803989) (lf 7986667575)) (node (lf 86321931657349) (lf 3959840787) (lf 1567305453124927564) (lf 3195179)) (node (lf 121506840682645) (lf 1153027619828400288) (lf 6778806307) (lf 1597575)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 130307900350637) (lf 116559507521576)))) (node (node (node (node (lf 1089541) (lf 16912842796) (lf 1089541) (lf 1089541)) (lf 88859811120685952352403462) (lf 15906513101) (lf 17114718383)) (node (node (lf 1433745) (lf 123158724870216) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 5973401685) (lf 17249067261)) (node (lf 118209782161559) (lf 105565532897448) (lf 9298167940976408625308) (lf 3260747)) (node (lf 10671579287) (lf 112713432342661) (lf 1071984270166769830) (lf 10470227992))) (node (node (node (lf 73735) (lf 105565599039546) (lf 73735) (lf 73735)) (lf 57177356419080) (lf 1958095) (lf 1071986469257216176)) (node (node (lf 10805715085) (lf 2064591) (lf 10805715085) (lf 10805715085)) (lf 35737416572945) (lf 5973286937) (lf 3285391)) (node (lf 101715094446217) (lf 12953542831) (lf 140202699612375) (lf 3178861)) (node (lf 88521357631641) (lf 8486430125394151096454) (lf 128108608659657) (lf 16912678936))) (node (node (node (lf 79791760533807327459983364) (lf 12885549120) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034107016) (lf 5704933395) (lf 2072789)) (node (node (lf 84672462880915) (lf 16913268832) (lf 84672462880915) (lf 84672462880915)) (lf 12953460905) (lf 6376104027) (lf 3227927)) (node (lf 102814874558611) (lf 1144019870952046750) (lf 123710025212113) (lf 11274616839)) (node (lf 8265006124671624773776) (lf 114912455598217) (lf 7449960491) (lf 15436316774))) (node (node (node (lf 95117487743109) (lf 14362001475) (lf 95117487743109) (lf 95117487743109)) (lf 59927477755949) (lf 52232641372183) (lf 8255266875)) (node (lf 954846693886673028) (lf 409620) (lf 123709890977949) (lf 3244337)) (node (lf 990879889489084564) (lf 680003) (lf 59930162520133) (lf 1105999)) (node (lf 1026915284316102818) (lf 1925325) (lf 15906676909) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23be46284a5118d 0x23c646884a9113d 0x23c425284b91139 0x120c32c830891e3) (w 0x23d6087852911e7 0x23de28285190815 0x84c2ca8657060d 0x101e203801c91f3)) (q (w 0x97247dc1e904ee 0xa3a47ec5c50456 0x1d4437e48ff8662 0x1bf604c82c10d9a) (w 0x1b0a480c31d06ed 0x1f42361c0090d8a 0x1c72481c84502c6 0x241fb86b90e9e))) (q (q (w 0x1f42483c393120b 0x40c18448f791ee 0x242e17382fc9213 0x1ae2486c2e905f5) (w 0x1aee00486b98d76 0x26435b87530d9d 0x15cc2c1490f8012 0x17a447b86869223)) (q (w 0x15cc44c88730b06 0x186c45186190b52 0x23de32e88a10d3a 0xbea489c0810525) (w 0x211448ac2e9066a 0x24660db836a922f 0xa4c14781e904f1 0x247617482fc9237)))) (q (q (q (w 0x247e170806d04b9 0xc1a47cc67511f1 0x7ac11b49218426 0x249604080ce9247) (w 0x1b5a47bc8f71149 0x1c5c362c0990d8a 0x249e2d888a28daf 0x1652494c1d90159)) (q (w 0x149c2ab492b8426 0x67c06e8126925b 0x1b3c3a9871a925f 0x190a498c09907ee) (w 0xb7c31e493385be 0x210c3b6801c926b 0x1e1445580ac9087 0x24e622883ec926f))) (q (q (w 0x95243ec87d0039 0x1bda49dc31d05a2 0x3cc0a646f78ea6 0x173412c493d89a2) (w 0xb7c404493f83ee 0x1d4c372494185aa 0xeec2d046e58dba 0x127c22d84709287)) (q (w 0x251e0ed8148928b 0xfb41f5841b075d 0x9740f382029293 0xb2c056494b84be) (w 0xb2c113825c929b 0x253e0cd80ac8597 0xd0405649518546 0x255617382fe92a7))))) (q (q (q (q (w 0x255e1c1838507d5 0x16a42c24959803a 0x88c18a495b8ae6 0x886110825892bb) (w 0xdda4afc95b10d1 0xeec24949618336 0x1c563a4871492c7 0x8ac12d49658dc2)) (q (w 0xb54301864492cf 0x25ae0f8825a92d3 0x97a4b6c2a70159 0x207a4b7c2d503ee) (w 0x79c12f49718672 0xd34056497384ba 0xcd440349758696 0x134c2b849778672))) (q (q (w 0x14440e7897988a2 0xa0c2ec826692f7 0x3e40a442678502 0xccc0cd896c8503) (w 0x1a422ecc1970507 0xcfc4a9496d8a4e 0x25f60e7814892a7 0x2b24bfc26d0665)) (q (w 0x20124c0c35506ae 0xdda4c1c823066e 0x171c435498585be 0x262638d83f6930f) (w 0x125a4c5c15f01bd 0xaac12e498d8776 0xd3c1a880ac931f 0x264e4ad87fc9323)))) (q (q (q (w 0x9524bec4d312f9 0x19c41844995858a 0x7340e78866932f 0x266e35588c69333) (w 0x1a424cec0811321 0x1a4a4cfc64d0ca6 0x11c2349c6950c8e 0x3ac25a82fd0cb2)) (q (w 0xf3c05a83cc8d2b 0x268e22d84829343 0x26960d184ed0a89 0x176e2ea85db0b01) (w 0x269e05980b106d9 0x26a61e085c70779 0x243a4d5c7530d6d 0xc1c0868219042e))) (q (q (w 0x47c4b149ad8612 0x1ad438c83f6935f 0x1c6622a80ac8d6b 0x26c617182cf0159) (w 0xfaa4d9c22b0b39 0x16824dac0690746 0xb3405649b78456 0x26ee0d5836a9373)) (q (w 0x166a4dec5350919 0x17cc31d49bf8c2e 0x1b624e1c6191383 0x2407786b30ea2) (w 0x271606480ac8db3 0x271e06d84eb02d1 0x7fe0ff800f0409 0x8fa102c0eb0601)))))) (q (q (q (q (q (w 0xda24e4c2130b66 0x84c11e49cb8672 0xc2a4e7c5ad139b 0x95a4e8c0410086) (w 0x19d449049d38b82 0xeec2df85a09243 0x275e08f831493ab 0xa42494c1c71251)) (q (w 0xcdc48649d984e2 0x2776327858293b7 0x23824efc19f02d9 0x84c2cb49e18d56) (w 0x2796107830693c7 0x1c7a4f3c0870525 0x191235fc3f70d7e 0xb7c322471f8b9e))) (q (q (w 0x1a1c215818493d3 0x3ac17f49eb839a 0x27be075847093db 0x4d24f8c66711d5) (w 0x27d625a89f380b6 0x12b44fbc38d08e5 0x161432a847093f3 0x277e06e89de93f7)) (q (w 0x12c44fec1b7025d 0x2806103823c93ff 0x1602501c11f0925 0x116c2364a058ae6) (w 0x1c7638e83f6940f 0xc52504c66b1079 0xae41214a0b8246 0x283e22d846e941b)))) (q (q (q (w 0xa42508c60913cd 0x68c0b64a13810e 0x285e15c836e942b 0x26250cc5730b25) (w 0xb1c05646cf8d9e 0xecc2cb42c785ae 0x42c33b83089437 0x287e2908496943b)) (q (w 0xbfc510c65908dd 0x28161c68a049447 0x28960838105121d 0x166a513c65108dd) (w 0x15ec4824a298776 0x3ac09a4a2b8af2 0xc54155894e945b 0x28be22383d0929f))) (q (q (w 0x28c6174833505f9 0x222391c72307ed 0x186c2cd40898852 0x28d61d884809467) (w 0x11b2365c74f0d95 0x1cc12e4a37870e 0x28ee07581ba9473 0x2251ec299060d)) (q (w 0x612359c7510d66 0x26444ce8a3f8396 0x28fe0408a3e9483 0x118623085230901) (w 0x290e30d85c30b39 0x2916170807104b9 0x8a6114861d0b39 0xa22523c26d03d9))))) (q (q (q (q (w 0x9da524c1ef04da 0x14842484a4b8bca 0xbf2527c103149b 0x1db40564a219442) (w 0x294e30d869c94a3 0x147628f83fd0a39 0x121228fc2dd06ed 0x10e43214a5588b6)) (q (w 0xc744c24a57887e 0x296603680ce930b 0x2b252dc11f029d 0x253252ec35906b6) (w 0xb9c17d494d85ba 0x1d842dd877a94bf 0x249e49387f094c3 0x298e1c1838507c9))) (q (q (w 0x249c2dd85af0ffd 0x29963358838924f 0x299e025804d0b45 0x29a61a383450159) (w 0x29ae210841d07c9 0x27c2536c1030905 0x13a424649f18cca 0x29c6305868e94df)) (q (w 0x14760e681db0a39 0x191421385e10815 0x47c0a54a738c86 0x2426484814a94eb) (w 0x29de21084270b19 0x161253cc1f70b19 0xa4253dc65508ce 0x37a148c08503ea)))) (q (q (q (w 0x127c2364a7d834a 0x40c1854a7f88b6 0x17d43204a81892e 0x186c3214a838c32) (w 0x25f43ac4a858b86 0x2a1e02480470eba 0x29ca1d7c383075d 0x2040bd4a6394c6)) (q (w 0x2a26173830694e7 0x2132492c4551249 0x2a2e42788570a4e 0x2a36334866b1065) (w 0x2a3e257849f11a1 0x1ee2548c2e71241 0x2822549c4af096e 0x182c2d14a098cca))) (q (q (w 0x11fe23f85968b47 0x522369c7490da5 0x2a5e0818a95809e 0xd8a24ac3bb0929) (w 0x29e254cc09f013a 0x182c2ce4a9b8bfe 0x1b343a886e8953b 0x2a8604c81bb153f)) (q (w 0x227a551c20b03c9 0x123a552c4b3095e 0x1202553c7890a42 0x262554c555078a) (w 0x17fc2c64a9f953e 0x2ab653d846c9557 0xc8c1bb4aaf871a 0x2ace075890a9563))))))) (q (q (q (q (q (q (w 0x288a55ac3411361 0x3ac5114ab781c2 0x2aee075812e9573 0x123a528c84914a1) (w 0x187c3204abd823e 0x2ae625b8ab8957f 0x2b062138429051d 0x544214802f0119)) (q (w 0x1bba561c06d14b2 0x1d12380c7010e92 0xfdc309871b0ea6 0x2b1629086908e37) (w 0x55c00486b90dcd 0x1b9e03789248d73 0x249616d82c90159 0x160c563c65705fd))) (q (q (w 0x2b2e32b85829593 0x2542566c0eb05f9 0xe342c449518192 0x2b46137828a959f) (w 0x22569c06504a9 0xfa444c46b78d6e 0x2b5e358897895ab 0x26ae00489ab0db9)) (q (w 0x1b84369c6d30131 0x2b6e2b9859495b3 0x2692497c049125d 0x5cc4e349a5887a) (w 0x271e1548a4a82e7 0xefa03cc04700f1 0x10fc31143bf870a 0xef61c283bc8c47)))) (q (q (q (w 0x151a1e0c3850781 0x10f42a14547887a 0x152621e85488a87 0xea21d6c3830759) (w 0x10f42a243a98706 0x23be54788ee8a8b 0x8ca11bc04b046d 0x12c11a42338096)) (q (w 0x248e1528922846b 0x4a2093c049024d 0x10e422c41298092 0x1d6023807488b3) (w 0xeaa03bc04700ed 0x171411443ab8706 0x44e02081128453 0xed208ac0410229))) (q (q (w 0x1141db43b5808a 0xee602283b8876f 0x17a02ec03f00b9 0xfc030405f807e) (w 0xe5e1bd839680c3 0x14c2299c4350a65 0x10dc3094531886a 0xe661bd83988c27)) (q (w 0x1852224c4310891 0xdfc2314615886e 0x876021821c88c7 0x86a088c0410221) (w 0x10c10f421b8086 0xb2e18b82ca843f 0x265a4b7c5cb12dd 0xe144d4499785de))))) (q (q (q (q (w 0x292e2d489109353 0x27624e1c69f1385 0x13444da49d98bf2 0x2a3e0ed8ad6936b) (w 0x291253cc5c114f1 0x14644f54a458b9e 0x28b625b8a2c93d7 0x2522488c5ad1221)) (q (w 0x2a42ec494992ae 0x255e24f8a0e8bb3 0x1c6a515c3811455 0x19dc47a471b886e) (w 0x28960208a2491eb 0x2aa2531ca5714c5 0x19cc4d64aa98946 0x1af635e8008935b))) (q (q (w 0x262004c6c10011 0x1b3404c46c18da2 0x26636a80988d9b 0x118a1fbc72107ed) (w 0x1cbc23146d18e5a 0x118e39584628dab 0x1cda341c7550d05 0x1d4436647218ea2)) (q (w 0x1ade3a986b68d9b 0x1c4a395c7531311 0x1d3c36d47138e9e 0x1b7e3a786de8db7) (w 0x118a379c74f0de5 0x1d2435e44638e9e 0x2639e80088d7b 0xfda04cc73d0131)))) (q (q (q (w 0x1c3437143f78e7a 0x1c0e38687028dc7 0x72385c70d0e15 0xfec00e43838706) (w 0xde61bc801c87f7 0x721c2c3850039 0x1dcc00e4405880a 0x1cb643b801c8e1b)) (q (w 0x72397c8790039 0x203400e473790e6 0x1d263f7801c8e7b 0x723a7c8950039) (w 0x1f3c00e47519112 0x1d56446801c8ea7 0x723b9c8810039 0x20a400e47cf90b6))) (q (q (w 0x1eb63d6801c8fdf 0x72406c8910039 0x64205401d910a 0x46008840a8033) (w 0x102a00dc01b0815 0xdf41da440b8eee 0xede1be83b6876b 0xed21dcc37d0771)) (q (w 0x10cc1db43b58866 0xee621983b8876f 0xefa397c7810e5d 0x10ec1de43bf8876) (w 0xf0621d83c0877b 0xde23bbc04b1245 0x1341c243798eea 0x1c3601e870c870b)))))) (q (q (q (q (q (w 0x102a396c77f0e59 0x10ec4d4440b8f02 0x1cde3bd87369053 0x1d2239ec7650e79) (w 0x1e743a747498ec2 0x1d463c887508e9f 0x1d523a9c75d0ea5 0x1e243b947558f2a)) (q (w 0x1dce3c2887c8ebb 0x1fba3c2c7710f9d 0x1d643d647cf8ed2 0x1fbe3cc880c8f5b) (w 0x176200ec78d0039 0x4410045d98146 0xa242fa85ff0036 0x1cbc056480d851e))) (q (q (w 0x1dca42dc26904da 0x9c400888738032 0xc2243bc8ab04da 0x15dc32d487985ce) (w 0x1afc36886c310fb 0x220629285270e46 0x1d3a442c5750cb5 0x222633289f1045e)) (q (w 0x223617582ed0d75 0x22460378455019d 0x22560b3853509dd 0x2382491c4a5115d) (w 0x22ca4c4c7c1097a 0x22ca4d4c8990972 0x88c0f649239246 0x95a56bc26d03de)))) (q (q (q (w 0xa2209fc259027e 0x3740944add8102 0x1fb448740dd833e 0x16dc3fd419f8fe6) (w 0x18842cd4adf91b6 0x2b8e338830695c3 0x2b96107820b1449 0x1d4a439c01b10e5)) (q (w 0x210a573c01b0032 0xc1a574c01b0032 0x19c4177899715ca 0x55c372811295d7) (w 0x1cf2372c0d502af 0x992576c0190036 0x177c577c0090df6 0x2bce2fc85e695e3))) (q (q (w 0x2bd604c874b0c25 0x6c00c80110f09 0x2be622f846e95ef 0x2bb257dc0190ea1) (w 0x204c3008aed8022 0x98c2bd81e495fb 0x4bc02a8a2484c7 0x6d409a4aff826a)) (q (w 0x14ac4984b0180aa 0x17a43434b038a4a 0x2c1e3018686960b 0x2c260d081a909dd) (w 0x27ea574c01115d1 0x2c362dc8b0b871a 0x84c2d685730b2d 0x1c4c1db4b0f8cea))))) (q (q (q (q (w 0x19bc4b64b118d82 0x111c2218b029627 0x13cc27a8722962b 0x161258cc6c3162f) (w 0x3b44824b1b871a 0x19f45894b1d81ca 0x2c861558234963f 0x2c8e09285450919)) (q (w 0x6c00880190f9d 0x40c0984b25905e 0x112435a8724964f 0x2ca629581148e4b) (w 0x4c2591cb230925 0x2b9a098c041007e 0x218457b4ae78022 0xddc1a382c695ef))) (q (q (w 0x21ce00888729657 0x11ba394c6e30e51 0x1122596c45d09e6 0x3c07f47298e52) (w 0x6c00c8748965f 0x3ac5184b318022 0x2cc63fa8b309667 0x2cd62bb8a7b0cb5)) (q (w 0x19f459bc52b0d21 0x2cd617a8b349673 0x2cee1bf83810cb5 0x2cf621b84350d19) (w 0x1a4235cc0d50d71 0x64c3484b3f831a 0x139435c4b418cfa 0x2d0e4d581148d73)))) (q (q (q (w 0x3ac5a2c2e905fd 0x2d262938114968f 0x2d2e22e84df08dd 0x21ba5a6c65d11cd) (w 0xda25a7c6ad0d3e 0xac411e4b51856e 0xdfc1bd847096a7 0x2d5e22e865a96ab)) (q (w 0x13da5acc6b70de1 0x116c4a2846f082a 0x1b4c398873b0a62 0x13da39dcb4b0d9a) (w 0x11c25adc6bf0e6a 0x15625aec46f082a 0xe625afc431086a 0x1b0c38782f510fa))) (q (q (w 0x27825b0c7230d6a 0xfc09949e18d3e 0x13cc2ab4b638082 0x2cec177882696cb) (w 0x2da602d823e96cf 0x11bc5adcb5d16b5 0x6cc09a4b6b9696 0x223417f4b6d80aa)) (q (w 0x2dc61748acc96df 0x268a5b9c5fb1035 0x4457d4b758cd2 0x2bee45b86010036) (w 0x90a5bbc60115ed 0x17ec57d4b798576 0x2dee0758ac895f7 0x21ca5bec6010d0d)))))))) (q (q (q (q (q (q (q (w 0x643f748739156 0x2dfe45f801b0022 0x207a5c0c29f0481 0x2d1c3df4b838572) (w 0x2e1e4668b8590aa 0x1b025c4c0510485 0x2ccc42a41b38366 0xc1c57283089667)) (q (w 0x2e36105823c9717 0x160a5b8c33716e1 0x27443b34b8f8aee 0x2e4e0c7832e9723) (w 0x2e561bf837b08d9 0x2e5e21884350aa9 0x11225ccc4bf1135 0x4540994b9b8e4e))) (q (q (w 0x2e76177832e822b 0x16725cfc39513f5 0x2e8e2e18ba1845e 0x1aea5d2c53b14a5) (w 0x1a725d3c71d0aee 0x19542cb4ba98c32 0x279617789e49757 0xcb25d6c29b0e35)) (q (w 0xa6c11e41898312 0x117c32d4baf853e 0xbd443e42f785ee 0x1bdc3a2861290fb) (w 0x6260c4836a8def 0x1d160c581930aad 0x11c25d8c5750b05 0xeec5194bb388be)))) (q (q (q (w 0x2ede0708944976b 0x11b2250c4a1141d 0x8ca507c5810caa 0x149c3464bb9855a) (w 0x182c2c94bbb8cde 0x2efe3388690977b 0x24824f1c67513c5 0x16ce2d989e30cae)) (q (w 0x1ada4f1c10b0619 0x7b25e0c2f105e6 0x17ac5d84bc384e6 0x2f16329868e9763) (w 0xed25e3c45107dd 0x16542c982110dae 0x2f26389871c8daf 0x2b1c2c243b5876a))) (q (q (w 0x2f2e1c383e6958f 0x9da4dcc2e11371 0x4025e6c2a503d6 0x4060a7814d0396) (w 0xdaa5e7c6e10225 0x2ef434e4bd18362 0x16ce1d985b2977b 0x2552563c0eb158d)) (q (w 0x74428f4bd381d6 0x2f5e0db836c97ab 0x164a5ecc5270aa9 0x13d458e4bdb8766) (w 0x19642414b1d89e6 0x2f7608584a7143a 0x2f2a5efc67b0d19 0x24c25e5c585009e))))) (q (q (q (q (w 0x267c1834be18cf6 0x8ac411867117c7 0x116c2404be5840e 0x2f8633c8be097cf) (w 0x12340d380d9024d 0x186c2d24be98926 0x2fb61c3858097d7 0x1b625f7c5dd0cb5)) (q (w 0x6a41af4bf1804a 0x2fce24883150556 0x9e25fac0d30221 0x2fde14982890bc6) (w 0x196a5fcc38d158d 0x2b2c17d4bfb911a 0x2ef62908bbc97fb 0x2ffe15f81b906dd))) (q (q (w 0x2952600c6711511 0x2f043674c038766 0x40c1d88492980b 0x49a603c30b0b2e) (w 0x82c4874c09834e 0x1ce4299490f841e 0x1ce61d984868a67 0x1a52605c2d50c79)) (q (w 0xecc2404695871a 0x2d40588558981b 0x186c0d4869c816b 0x14ec352869c981f) (w 0x304e2de8a329823 0x240260ac51915d1 0x303c38c4c17839a 0x19744284719950a)))) (q (q (q (w 0x28a260dc5b51833 0x22a4eac9d51772 0x30760bf817b0852 0x2b260fc4c30919) (w 0x130c4b14c218382 0x42c075884d1096 0x694411887912aa 0x1e9c0e08377062e)) (q (w 0x8a405641c1982e 0x308e424876d08aa 0x294452283171531 0x308c3218a850c3a) (w 0x306c42282df0382 0x21543e486ad0b4e 0x2a2441141c1907e 0x7060e082070456))) (q (q (w 0x306260dc5b71831 0x1fa40e088530b52 0x21520e0c8551836 0x29c45144c198cba) (w 0x306e328845b109a 0x3052611c2d513cd 0x168260ac8490a0a 0x15045f2884d146a)) (q (w 0x215c2778c1b0a42 0x2ba4056869f02ba 0x305404380810d0e 0x180c424876d1236) (w 0xec45f3454185aa 0x1a7c4268a8b0edb 0x18f4514859b0d56 0x180c16a85410c2e)))))) (q (q (q (q (q (w 0x8a442589770f92 0x211442987e90cbe 0x21442da85a90b6e 0x169c42a81c11832) (w 0x8ac2dd87e88383 0x169c514859d108a 0x213441188570c36 0x19a4335866510a6)) (q (w 0x16720e0c1c10cce 0x185c51445418c2e 0x2f960e88c20946b 0x306617d86570b09) (w 0xbea4b4c6ab12d1 0xa642ca4c1b8cae 0x6644dc4c218536 0x8ac12e8151029a))) (q (q (w 0x6640a64c258636 0xc6c47e4c2782a2 0xc6c08d814e9853 0x259e18d89669857) (w 0xe5e359870f072d 0x303c4d8834b0e31 0xe3425989fa985b 0x30c62788686985f)) (q (w 0x13142494c338bd2 0xb745344c35823e 0x2e9e2ba8ba6986f 0x1c7436886790cb5) (w 0x30e619d82fa8da3 0x30ee23886550b01 0xbb461ec0e305fd 0x31062fa8ad0987f)))) (q (q (q (w 0x125a621c0db09dd 0x7b2622c43b087a 0x13ba623c2a70556 0x4d2624c651158a) (w 0x2712625c05b0976 0x1ab449949c5832e 0x1f563ea8ae6989b 0x7e40f883850b41)) (q (w 0x95c062825a95cf 0x3400b8200989f 0x314e19a836a98a3 0x1fe262ac5b917f1) (w 0x315e3fb87fb0936 0x53a016c02d075d 0xc52014c14b0052 0x185c2d24c59845e))) (q (q (w 0x312e0db8c4a98b7 0x97a62ec07104bd 0x17843114c5f80e6 0x10fc21e869c98c3) (w 0x19c459b86ce98c7 0x319e153827698cb 0xeba634c7030e45 0x7e412f44238846)) (q (w 0x1a3a636c06b18d7 0x207a637c66d0c22 0x2040c04c71866e 0x31d6115831498e7) (w 0x121263bc45507d1 0x7d412f4bab9756 0x196169806518f3 0x31ee024804b0629))))) (q (q (q (q (w 0x31f634e81a90a85 0x125a63fc07d02f5 0x6a424b4c81934a 0x32160d283149907) (w 0x149c58986510901 0xe2c1c88904990f 0x322e22383d29913 0x286e2d585731435)) (q (w 0x156a646c15f0305 0x125a647c4470372 0x14643434c918246 0xef602683bc9927) (w 0x29a264ac4f113f1 0x14941da4c9797aa 0x171c4a143b58a4e 0xf6c24849438456))) (q (q (w 0x17a45f643db892e 0x2b4e0fa8ad297db 0x9da238c38d08e1 0x102464cc333067e) (w 0xcca64dc167002e 0x59c00b840918ce 0xccc0f4827682cf 0x643a74c67867e)) (q (w 0x161264ec8c30036 0xecc4534c9f8722 0x328e01086d89943 0x2c6a652c2710665) (w 0x52a653c5730b56 0x2082654c1030356 0x5bc1414cab8672 0x32b6274854882df)))) (q (q (q (w 0x3012657c2a706c1 0x8d2602c05500a2 0x134c5e34cb183d6 0x230c0088c9c978f) (w 0x2140af874e993b 0x2b42659c18502fe 0x1341df4ad183e6 0xf0602683c0877f)) (q (w 0x2ba2414c04d1051 0x204c57648499092 0x2bb63568b0695d3 0x28d25b9c60316e5) (w 0x2742ec4a358b86 0x22264448a088bb3 0x2dd257ec60315f9 0x17346364b75893e))) (q (q (w 0x16ae2d58a0498db 0x2b42502c2d315a5 0xbd413145f78bee 0x16fe2df89d484c7) (w 0x2b9a4eac6051845 0x132c4d74ad18b82 0x253e63d894e935f 0x30b20cfc75f033d)) (q (w 0xdec1cb4ad38d3e 0x2b9e18b8c96872f 0x2c0a1dac4350769 0x19bc3464b03886a) (w 0x278e33b89e29847 0x243a5eec67717b9 0x19dc479490f8086 0x30b63378c8691e7))))))) (q (q (q (q (q (q (w 0x312258ac4351629 0xdec6444c498c96 0x301601f8c04990f 0x2daa612c5c51849) (w 0x10d439d4b6b886a 0x2d861bd8b608e77 0x167a440c4351101 0xed2644c43b087e)) (q (w 0x2d545b543b586fa 0x220659d888096ab 0x179a59dc16309dd 0x2dae13885f50c2e) (w 0x2dfa64bc1630305 0x2a7265ac6050bea 0x6a46574a9d840e 0x19c443c4caf8666))) (q (q (w 0x19d4109830a996f 0x7bc5234cb985ce 0x32ee4cf8920948f 0x2dfa54fca9f0379) (w 0x4ca65ec5fd0be2 0x9c45924cbf80b6 0x2146498505051e 0x1ab430182d915da)) (q (w 0x330e2f98b249983 0x58c64c4cc58a0a 0x326630085f3164a 0x22440ff83a90075) (w 0x1e9403180f7182e 0x20bc4a9807d1572 0x5ba663c8310ed2 0x2ad4663416f83a2)))) (q (q (q (w 0x197c32e84f102de 0x330464c86871926 0x1ab40078769105e 0x5ec0d0816c82df) (w 0xa4c135803517ca 0x260c16c8085051e 0x1a1c6498505164a 0x1ab40068769105e)) (q (w 0x180c4c14ab582de 0x2ad641d816f156a 0x18f264cc2690511 0x109c6624cc184a2) (w 0x331e4c1890c998b 0x144441a84af1445 0x13c423b88311076 0x54c195447781c2))) (q (q (w 0x190417480c102f6 0xd0c4ba89b11046 0x179c5f282610352 0x20bc30c834b0d3a) (w 0x2ae43d2432b8ed2 0x1c8c292899e9993 0xbac23686c30726 0x3b407282fb0cb2)) (q (w 0x209c195883d1442 0x11dc278882d0ece 0x2c942e98cc50d5a 0x197441b85050a32) (w 0x20d428b8831095e 0xcca195c83b0a22 0x11540ba86410bca 0x2abc41544779122))))) (q (q (q (q (w 0x305c3f384770b6e 0x20bc511895305c6 0x14645928cc50ed2 0x12bc32e88370a0a) (w 0x33243568511106a 0x13c441d85171062 0x1a442928b60955f 0x20f45048b618cfa)) (q (w 0xe3441586e712ea 0x39453d846d0726 0x1f9c2db82ff01da 0x260c17482d9182e) (w 0x1d9c6648aaf1046 0x13c43b4882f105a 0x141428c8b250ba6 0x20c4257865d106e))) (q (q (w 0xcac28888350a2e 0x3322195c83b0d5a 0x145c418832b039a 0x25d2195c4f11076) (w 0x1d2a557c37705c6 0x1540994cc58132 0x2141494133836a 0x332e48688229993)) (q (w 0xcb2666c5f30d0d 0x2ad4667c67d05d2 0x25d44a9883d1046 0x6143b4882f0116) (w 0x2ad6195817f02a6 0x10ac41d86ad1925 0x2ad61958185156a 0x254a668c1630301)))) (q (q (q (w 0x208a669c769105e 0x2ad40708cd3168a 0x334e2db8ac8956b 0x326c07f8c170fce) (w 0x3843448a9902de 0x20dc55a82e30bd2 0x1804592865f0bf6 0xcac3568ccd0d0e)) (q (w 0xe342598c3a82df 0x260c1804c3b8b6a 0x3840b7883d0686 0x58c54c416f9076) (w 0x20ec3568ccd164a 0x614041817f0d12 0x5be55a832b02de 0xd0c55accc71045))) (q (q (w 0x20ea0b7c16f107a 0xcac0b78c9b95da 0x190c20f863c82df 0x2ad41958c9a998f) (w 0xed61da85928657 0x7443b489530655 0x87a0b7c82f02de 0x3a45cf421f8de2)) (q (w 0xcae075846e81d3 0x1cda4bfc16312fd 0x22a55ac00b002a 0x326e0bf8183017e) (w 0x203266ac059145d 0x2b2406c28f0c0a 0x2b741998c470342 0x2b76136801503de)))))) (q (q (q (q (q (w 0x311c15782870bcd 0xccc0d0899106c2 0x20400d89531302 0x9b400a897f010e) (w 0x32fe0858cbe850f 0x287266bc1b70f7d 0x335c1b64cd985ce 0x249456e880c99af)) (q (w 0x684143801512fe 0x20e256ec26d0666 0x14542164cdb92aa 0xa3c2f4858299bb) (w 0x321e643839699bf 0x2fd2523c225148d 0x26ae07680e51356 0x33865ca80e50d6d))) (q (q (w 0xc1a527ca4f0d21 0x2292671c6570c92 0x16dc4644ce5871a 0xa1c4064ce78fee) (w 0x24941368a4712fe 0x6f2143c01506a2 0x1934182497f8dda 0x273c4184305861a)) (q (w 0xc04076888c861b 0x232407587ba939f 0x32141a780ac99d3 0x33b65ea895299d7) (w 0x15b2677c6791605 0x33c635781d50a22 0x33ce28c85050035 0x22ea571c2ef15c5)))) (q (q (q (w 0xb7c52b4cf58b4a 0x17a45254cf78b96 0x22ec2e28c8899f3 0x292c45d4cfb99f2) (w 0x33c667887d499fb 0x22ea67fc69f18c5 0x33ec57d4d0199f2 0x1b3a67dc4010806)) (q (w 0x340e39582b5057a 0x272a67dccfb117d 0x22ec2e28a570562 0x33fc46149cb9496) (w 0x204c2f489ca94af 0x22dc57d8cbc9397 0x272e20084031396 0x190c45b85c51a01))) (q (q (w 0x272c43082df19ee 0x22fa4e5c439087e 0x2a41b04cf78d5a 0x8ac67e4d018156) (w 0x22fc57d869f1a02 0x33dc2f484010806 0x272e3fa8cfb1396 0x100465ac6031969)) (q (w 0x22fa4e5c9cb19f7 0x28046444d018bf6 0xae452588bb1913 0x22dc2db85e91026) (w 0x34042008cb510c2 0x16dc6444d059396 0x190c1588cfd116e 0x22dc2f48439087e))))) (q (q (q (q (w 0x341e1098ae29913 0x34046828cf71911 0x32fc3d94c899396 0x133c24c81ab115e) (w 0x10f42b4856d0982 0x22ba65fc5090872 0x169458982071502 0x22ec2c186570c9e)) (q (w 0x10f421f88b31496 0x2a0633585a70876 0x22dc5678cbf1155 0x22642e18cfc997f) (w 0x33fc4618a81197e 0x2a0645b85a7105e 0x1ecc2408c35115d 0xaec02d83c71606))) (q (q (w 0x81c11e823f0566 0x162432a838b0b4a 0x22cc4d48bb10b06 0x21d43be843b087e) (w 0x22643328acf1156 0x244445d85c319e2 0x2bf454083491186 0x10e421e83f9117e)) (q (w 0x272c2f484010806 0x22dc644862f0b4e 0x22663328a568c5f 0x22ec11e82070b49) (w 0x10ec21f82b91496 0x204c45b85a70bd2 0x272c317886119f6 0x2122317cd011912)))) (q (q (q (w 0x100c1fc89db067a 0x190416c88130802 0x33dc21c862f087e 0x272e67b86409353) (w 0x218252bcc311571 0x169c11e49a99352 0x84c67a4a818562 0x1ab43208a81040e)) (q (w 0x10ec21c843f117e 0x26a441788610c5e 0x2a060fa8cc89353 0x26a43fa82df1395) (w 0x18bc21c843f10c2 0x272e0dc86c49353 0x32260af831101bd 0x297a65fc88d05f5))) (q (q (w 0xae41b44cc98672 0xce42e587f519e3 0x33de292869099eb 0x94461888d0e3a) (w 0x16142f685eb06a6 0x194c32b8acb1092 0x22dc17d8301122a 0xce4664882f19ea)) (q (w 0x10bc200840307f2 0x22cc2d388750efa 0x26a445f88991026 0x216e042885a99eb) (w 0x13c408f8ab90f65 0x197c34388ab188a 0xa4a67dc62f0c72 0x1f5467d828b10b6))))))))) (q (q (q (q (q (q (q (q (w 0x100c21e83f91922 0x10ec20080a90142 0x24c2050c62f0f02 0x156414d84110176) (w 0x6dc084836d0aae 0x42643a877d085e 0x4243d980f101bd 0x19e433d84830206)) (q (w 0x57c58986930ca2 0xa4c29380850e5e 0x1f54317828b04da 0x426200840307f2) (w 0xe341c9872917e9 0xcac0dc81b1087b 0x29fc4ab845b16ea 0x22dc45585570aaa))) (q (q (w 0x1a1c32e865f09e2 0x248c29381090c72 0xc0c31780a1115e 0x33fc46189151092) (w 0x10041fc88991166 0x10f453f40a18806 0x197c45b88ab1446 0x155444c84830b16)) (q (w 0x10f632886908213 0x155c0dc81b10212 0x22bc29389231132 0x11ac2c241099166) (w 0x2c4c4cf864f05fe 0x22dc45587298a4e 0x230c2d3858b0cbe 0x6dc084458b99fe)))) (q (q (q (w 0x248c293858b0aae 0x33fc4618303115e 0x27f2050c0a11166 0x22ac24c87b301d6) (w 0x197c5918103023e 0x22cc21d8401188a 0x28645f8cff0142 0x2ac054869f06c1)) (q (w 0x22fc67a80a106ca 0x2c448740a99352 0x3b4072836d0e8a 0x255465b8c010486) (w 0x13c43fa8c631186 0x190434382b105aa 0x10bc21c843f0152 0x169c45f862f10ea))) (q (q (w 0x26a467a80a1105e 0x197c45988ab095e 0x144434340a1917e 0x100c1fc87d50153) (w 0x28431786ab0802 0xac41b440a1917e 0x1ab4430863f0157 0x10fc21c862f0c76)) (q (w 0x218419c88128213 0x906108824087f3 0x2b52200c64f0b29 0x90c1c3838d009e) (w 0x22ac45d85b712b6 0x197432f859b116e 0x4241fc82d50fea 0x18ec35682b10876))))) (q (q (q (q (w 0x18bc21c843f0c7e 0x45c18a40a18142 0x28605088be8213 0x7921fcc1eb0465) (w 0x149c4d144038aee 0x5ec0138076885f 0x1de0428182804f 0xcea21cc6c30e2d)) (q (w 0xe344f7443b8e16 0x140428987d4887f 0x140c5bf45138a2e 0x162e46687e10a2a) (w 0x10462ab84110ab1 0x207a317c65d1191 0x207a397c8e916d6 0x162a3becb730bfe))) (q (q (w 0xf92280c4090a02 0x1d23c0c5c308a2 0x19344f647b38186 0x204e07589fe8feb) (w 0x21b2417cad113a5 0x2694248484992e2 0x614275816c90b7 0x19d4435486182f6)) (q (w 0x2840564875904a 0x22660508952815b 0x25d2455c0a11321 0x28414148af8142) (w 0x22ce05089288507 0x26c245bc0a11339 0x28452048bb8142 0x230e050894e917f)))) (q (q (q (w 0x2602491c0a11249 0x28452e49258142 0x253e05089509253 0x6a4a8c0a114d1) (w 0x284163401b8142 0x660508018858f 0x2caa008c0a10021 0x2844dc49538142)) (q (w 0x26060508ad292eb 0x30924c8c0a117c9 0x28438c499d8142 0x26a60508ae68e33) (w 0x27124d8c0a1186d 0x28456e49b98142 0x274e0508aae938b 0x2532406c0a11019))) (q (q (w 0x284143494d8142 0x27f60508cea850f 0x33ca520c0a119d9 0x302424640a18142) (w 0x29a610681e494bb 0x10fa557c65d1199 0x186c2ce44b5896a 0x238428887e295a7)) (q (w 0x231c28887d695ab 0x239c62a88ce95bb 0x124a573c8a71006 0x23b2591c049009a) (w 0x2f963328b2b8cbe 0x40c5f28abb119d 0x23644f883bb0926 0x6dc09589890cd2)))))) (q (q (q (q (q (w 0x2626332886f11c2 0x16c5168b2b119d 0x23840db8989114e 0xbfa4c4c66510de) (w 0x1fd44674abb8c9a 0x199433488d90986 0x302459584da9813 0x2626332812b1312)) (q (w 0x28d43c0839b1939 0x131c4de84c70776 0x19a446c89f10776 0x16dc5634c098cca) (w 0x1e0432e838711ce 0x236426389f10776 0x233c47686650cd2 0x23b23c0c6651812))) (q (q (w 0x2f945738c098cba 0x199440189890f02 0x1804225863a8f03 0x245e1a989169313) (w 0x17cc5bb4ae79056 0x309619a87e896ef 0x2ed261bc01b0e6d 0x170c5194bb58b86)) (q (w 0x31561a98854988b 0x318e33583351076 0x318c675c64d05f5 0x197c436865f0f02) (w 0x20c41a9884a98c7 0x19ac63187f519db 0x33b2679c3350f02 0x19346798acd122a)))) (q (q (q (w 0x1e063358c630f02 0x318c3c087f510c5 0x186c2e1863a8f03 0x2836506881698c7) (w 0x1f7a608c61b1821 0x1a845294cf38a22 0x19945f288ce94a7 0x6c008875499eb)) (q (w 0xd2441d4cfb8032 0x33d433587810cbe 0x6400d838299fb 0x33f41a4883099ff) (w 0x1e0667a866b0f02 0x33d62dd85b71141 0x723c0c7f50f01 0x1fd600c80110036))) (q (q (w 0x1d7267ec6651811 0x340600880190036 0x19a446c89431411 0x341633289f10f02) (w 0x233c68284b5114d 0x192c67e88e717ca 0x2fc0f044b58cca 0x6660bf81830332)) (q (w 0xcd45f2c3531099 0x1194289858a9a0b 0x342632f883a8a27 0x2a32685c65f11d1) (w 0x2b4a682c6691a0a 0x342c686c22b0b8a 0x342633586671a12 0xd641de89750e31))))) (q (q (q (q (w 0x8ac34f859f181e 0x299c3348a8d11ae 0x962533c5c50c36 0x31c30180110406) (w 0x14fc321863d198e 0x1a7c494869d05c2 0x1e0468484b49a1f 0x2e865d08d0e9a13)) (q (w 0x26ca687c65f10d9 0x26ce30d87810b8a 0x2352688c16f0f8d 0x20e2689c6670cd2) (w 0x1a643434d158692 0xccc06c8285131a 0x2192142cc8d02be 0x2c9234cc6691a0a))) (q (q (w 0x212a682c5050a32 0x34664318d17866a 0x186c32e85411741 0x1e0411586990b8a) (w 0xcd44214ba1896a 0x2c00a87851a37 0x12d41a98ba10026 0x341414287ce9743)) (q (w 0x1c4570806504be 0xb4c52385c70776 0xa163b489250102 0x197441b85b51615) (w 0x201441182851056 0xce419a80eb0f8e 0x2e8419088251062 0x12d43c0812b0d32)))) (q (q (q (w 0xa1625e866b1a12 0x2b86436833518a9 0x3156335883b096a 0x315268ec33510a9) (w 0xd4c4294285850a 0x20e468fc33518ab 0x199c25a828510d6 0x246443142858cd6)) (q (w 0x193456682851a12 0x343441a4285850a 0x12d43c0828511ba 0x3442142c66b0cce) (w 0x19ac25a82850692 0x4c0058754850b 0x343619a87c89a13 0x34744364d218f96))) (q (q (w 0x2e8457088ec9a47 0x2cec5924ba18cca 0x188428880a90c12 0x1a743e388051046) (w 0x209429d8339066a 0xa14350866b0d32 0x20ea692cba11412 0x2e865d08d250cd6)) (q (w 0x27c43338d1f10d5 0x199c5324d1f9742 0x233a532cba11a3e 0x2994326865f159a) (w 0x299c3c04ba18cca 0xa145d086a1174a 0x2e9633288ec9743 0x16724d9c9b31742))))))) (q (q (q (q (q (q (w 0x2e62414c5a51052 0x30445464b99896e 0x26ce4d98a09050a 0x298a566cacd1195) (w 0x11444ba856909f6 0xefc09286a50b9e 0x13042468b230922 0x27c4689853b0f02)) (q (w 0x199c3358839050a 0x26cc3338acd1366 0x2a32092c64d14ca 0x14ec52947818692) (w 0x19ac3c083491076 0x34540928285096a 0x494333866b096a 0xe342dc8584824b))) (q (q (w 0x12d60788784850b 0x168e10383b10b45 0x31d2142c6490509 0x72c0a846498636) (w 0x26ce03780ac8f03 0x542529c06f0f01 0x226a532c0f700c6 0x2272251c8c50946)) (q (w 0x128e251849b095a 0x25aa566c3bf1405 0x31ec494496b8446 0x336066863c9647) (w 0x72c3734ba18c76 0x2c8a608c2db0dcf 0x25d447e4b238636 0x6400d87509a2b)))) (q (q (q (w 0x72c0564d1f8022 0x47403680ac9a4b 0x1eb2693c14b02a2 0x14fc34e4d298032) (w 0x302e2e28c0a9a57 0x7160eb81c50159 0x1912696c4210a35 0x2044304d2f85c6)) (q (w 0x2a1622a8a849a63 0xbea699c28511cd 0x30444554d358672 0x229c69cc8211a6f) (w 0x2454142833910ae 0x197c46787e305f6 0x4943e08a090c9a 0x23b433288e70f3a))) (q (q (w 0x200a69dc66510de 0x282408f8d3b0c92 0x4943e0866911b2 0x192267eccfd0cca) (w 0x19746994d3b823e 0x132c46788a7174a 0x3c43f14ba5898a 0xc6418a88891a67)) (q (w 0x19a446c8a09023e 0x52c33281250f82 0x33f408f83190052 0x4943e0866911b2) (w 0x23645d28a090cca 0x199409287c10cd2 0xa463a88028053 0x282408f8cfd0632))))) (q (q (q (q (w 0x4943e0866911b2 0xd140e240298cca 0x1e740148cfd1113 0x282433281250f82) (w 0x282619a8cea8053 0x24545d2c3530f4d 0x1e943d48c758052 0x235a67ec1250cd6)) (q (w 0x72c0a44d3d8cba 0x350607b80631a7f 0x33ac014865d15c1 0x351632e883a9a87) (w 0x351251bc4f1146d 0x21b26a1c66b1a86 0x14640084d458cba 0x2f9648a8be49a8f))) (q (q (w 0x35260148669151a 0xcd4335865f19d9 0x13c42ab4ced8052 0x33b66768cea9a97) (w 0xa26a6cae11075 0x35346754d4f976a 0x33b6014866b19da 0x21426a8c0f71a7d)) (q (w 0xa145734d5386a6 0xa433589af1aa6 0x24926a9cceb066a 0xa14411882b14a6) (w 0x2aec07087c7122a 0x354c41b8769063e 0x33f411c80290cd6 0x2aee6768d491a86)))) (q (q (q (w 0x2aec3348d4f10c9 0x33b4142885c99db 0x2aec434865f10c6 0x2b844124ced9a86) (w 0x193455d8ced05f6 0xbea55dc0290cd6 0x1936014864d0d32 0xa40928ba50f49)) (q (w 0x214234cc3350cd6 0xd4c5738d19050a 0x131419a80290cd6 0x2aec34c84cb0cba) (w 0xa144154ae18c9a 0x19ac57088371062 0x1a64265865d098a 0x20ea34cc64d1576))) (q (q (w 0x1a646a64ae186a6 0x1a6667580290cd6 0x218c32e828510d1 0x1ea4265885d098a) (w 0x1a643268abb024a 0x34a2142c69910da 0xa2326c0110036 0x344234cc2850692)) (q (w 0xa1634c82850cd6 0x1ea234cc12518e9 0xa409286990692 0x19a453387f8824b) (w 0x1fa234cc2850052 0xd4c14287eb1412 0x1a6408f86490052 0x4960148349024a)))))) (q (q (q (q (q (w 0x331c6958cc30c79 0x171434f8c0f12ea 0x2a343f387690c36 0xa14014866b024a) (w 0xa160368d148053 0x20ea34cc9151099 0xa633581250052 0x27c4092c91518a9)) (q (w 0xa4435866b1072 0x20e44f883490cce 0xa601486670cd6 0x27c6015803907d1) (w 0x2826091885b01bd 0x48c06f89a51921 0x299e0a188c28247 0x50c546c1cb1185))) (q (q (w 0x2b9e050817e9577 0x61401d85190751 0x72c031807d174b 0x2f0c1988ae698ab) (w 0x262a63ac22f03da 0x3dc3b94cc7822e 0x3dc3ae4ceb81e2 0x3dc3f74ced81e2)) (q (w 0x4ec5464cfd81e2 0x321409e8d149a53 0x8ac2e285a09a57 0x2740d080269a87) (w 0x2b403187ee804f 0x9c1af8351198e 0xc540a38231045e 0x135408f8c7b1a52)))) (q (q (q (w 0x6c42ab402788ca 0xe3455689f89a93 0x15d42bb8b1c93f3 0xe342c289f9161a) (w 0x211458d8850963b 0x33d417d865705d2 0x3536301828e9637 0xec0fd89f911c9)) (q (w 0x13c4275851b0842 0x22ac0428a3f02f6 0x22943cc87ef0b76 0x126440084651092) (w 0x2ac0674d4f998e 0x5ec275851b083a 0x1fbc455807d030a 0x11946638d4f0f32))) (q (q (w 0xda45c188009a9f 0x2e0e6a789c512e2 0x353e4218d1b1239 0x141428c8b6b0021) (w 0x1f462a818503fe 0x1974232800b1156 0x1cb42db8b1c98ab 0x1cdc3a483790e1a)) (q (w 0x19746448c550ea2 0x57c1c2849686f3 0x18c05e817b134a 0xde463d81471156) (w 0x7fc63a472d823e 0x1cb632e872d138a 0x101462ac545092d 0x3dc62c8c7b070a))))) (q (q (q (q (w 0xd44396814101e2 0x135408f8abb0932 0x2c74428472d88ca 0x21043b58847108a) (w 0x3096612833519ea 0x1fa263ac0ed0601 0x309458d8d53922a 0x1cb432e84991aab)) (q (w 0x9c0a28b828e5b 0x119426a811f1576 0x316467e40278e5a 0x245442a4b838282) (w 0x1cb45c180271aaf 0x9e23284d5023e 0x16ec58e8c0911cd 0x33c4403472d914e))) (q (q (w 0x215a5c1cd53122a 0x2dac4394c0993b6 0x205451f85050a32 0x17cc57e4d59926e) (w 0x357632f8d589ab7 0x357e1a88141069e 0x35761a783511ab9 0x35746b0c0f919d5)) (q (w 0x197c26a4d5d98b2 0x357c6ae811f1ac7 0x357e19c8cf09abb 0x35726b2c65f0fed) (w 0x35760138d651abe 0x197c6b3c9151095 0x35766ae80271ad3 0x233a6b5cb1f0ff1)))) (q (q (q (w 0x1cbc2c54d6d8cbe 0x61409d8a669adf 0x1fbc0428d6f147e 0xce407c8cc7138a) (w 0x299e2c788cd12e2 0x22fa6b7c0850ee5 0x3ba45fc0f90f32 0x1bec36d80990002)) (q (w 0x61403d82670df2 0x6ac0d881b9167a 0xc0432982eb05da 0x207c15c82fb06de) (w 0x233407c8475117e 0xc9c0958a6716a2 0x3574013880111da 0x235c58f88548003))) (q (q (w 0x3be6b384c500f7 0x3bc133c91510ad 0x60138d5d0002 0x2c74013c65d0fb9) (w 0x1f343ad87d30b76 0x3be24c87d10f86 0x3bc36dc65f0fad 0x1b0415b836c81df)) (q (w 0x3be00080ee8df7 0x1f2245fc9150f91 0x1f82533c7d9163e 0x1c72000c00101de) (w 0x2c4c5968b5d0cf2 0x3be22d81b117ea 0x13cc39586791625 0x3bc6aec5570822)))))))) (q (q (q (q (q (q (q (w 0x1c4438b87130dc6 0x2dd42408d71876e 0x35d62938d7388b6 0xce440b880b1022) (w 0xedc2078bc89aef 0x29fc2aa86790cf6 0x2f262938b13185a 0x16dc6bcc65d11a5)) (q (w 0x1b326bec2431af7 0x1b243638ce10412 0x35f411e80ed00be 0x35ec1e184991446) (w 0x12641e1858f1792 0x8260dc81b106ce 0xedc2408d7b175d 0x19e45f0872b0e22))) (q (q (w 0x153c34886930ca2 0x163c10484f509e6 0x6e40d884990786 0x11452a87868413) (w 0x30b443f4d7b8082 0x30b44564d7d86fa 0x35ec6be82090866 0x2c3ae42098932)) (q (w 0x30446bfc8ab0026 0x19ec5d64d81938a 0x2c4c34984110cf2 0x35f41b68d810a4e) (w 0xf0c2658d770412 0x4ac18184990b1e 0x211c5458d728413 0x4ac104884d1082)))) (q (q (q (w 0x132c1e1858f0606 0x24da104c3350932 0x360e1a78d739822 0x824425881506a2) (w 0x82619c833509a2 0x1fb43fb8d750ff1 0xc0c09582090fe6 0x134426583c30b1e)) (q (w 0x34e442b42098932 0xcd419c82090f3a 0x273c17d42098002 0x2c424e7c8ad0d82) (w 0x21fc4e74b118866 0x34e62938be6939f 0x6c40dc8b11139e 0x273e5a88d7b0786))) (q (q (w 0x1264265858f06d6 0x44406b82fc9aeb 0xedc4b28d8597ea 0x25962938d3916ea) (w 0xc0c0958d750ff2 0x2f4426583c30b1e 0x360c40a4d758932 0x1fdc6b383511abe)) (q (w 0x34da6bac4d11aea 0x20846c1c2670f3a 0x99a678ccf11b0f 0x33c44014d899156) (w 0x82600082091aea 0x1b8c0c280ef1a95 0x1c5c38980851576 0x2dd41db87ef0206))))) (q (q (q (q (w 0x33f42938d39198e 0x271444788bd11ae 0x23b469188cd12e2 0x163c24c83030256) (w 0x23344b288d6998f 0x82466388ed17a2 0xf0c2c783030256 0x126400084d10996)) (q (w 0x15d42ea85828413 0x19e43ee8bbb0b6e 0x1044279872b0cba 0x1c4c37180ef0aae) (w 0x2dd41db87110e2e 0x1f4c3ec85271a72 0x1f5c3f187c30f9a 0x4ac10480ef8fc2))) (q (q (w 0xf0c2c784990606 0x600084d10996 0x155c20884f30e55 0x25965d7868e8413) (w 0x1b4c39085310cf6 0x14c60de86ef0dd2 0x1ba6009800b0039 0x1a4c3778baf0da5)) (q (w 0x1fd2298c531037a 0xcc4282851915e6 0xbfc0708a3f02f6 0x271437488ab0102) (w 0x634349899f0c16 0x1e2c458812b0a62 0x271437488ab015e 0x237c3ed83391032)))) (q (q (q (w 0x2ada298c335109e 0x23fc0c0817b09e2 0x14c41b682b10c06 0x47c55d88ab0102) (w 0x227c26a85bb08f6 0x237c23284990ff6 0xce440c89c50dd2 0x34dc3ed8335109e)) (q (w 0x213c40c89c50dd2 0x238419a83390fb6 0x1ba64cf82fa8a63 0xafc1b446ef831a) (w 0x22c409586ef153e 0x1fec1b58b510f16 0x237a298c8e10a62 0x2dc54f46ef8cbe))) (q (q (w 0x1bbc463472186d2 0x21a2000c0010a62 0x217c58e85319a8a 0x2ade2dd88590ede) (w 0x2bce433885d0932 0x2fd408880d705fd 0xedc0c587170dc6 0x21942938d3916ea)) (q (w 0x4ac57983c30996 0x21bc24c858f0606 0x197443440d790ce 0x217238bcb1d0dc7) (w 0x126443387eb156e 0x35743884ab78002 0x21942938d39076e 0x35c55b83c30996)))))) (q (q (q (q (q (w 0x126442c885f0b1e 0x4433886f0fd6 0x2ade687886281af 0x1c5a000c00101ae) (w 0x31ec69540d78b76 0x2bce18d822b062a 0x972663c3bd1a85 0x8ac03985c70156)) (q (w 0x34c36c40ab8636 0x1944536831499e3 0x32144ba4d2b9626 0x2bcc0004d4b98f6) (w 0x2bce1158d2a8003 0x235a695c8650a4e 0x362e3498d758a4e 0x23326c6c10316e9))) (q (q (w 0x2dd2217c8d7085e 0x1f5c3ec8d8f8a4e 0x364e15788289b23 0x218643081a102f5) (w 0x2e0a6cac9151085 0x2146ca4b8392ee 0x50c0a088611706 0x3656282817e90c3)) (q (w 0xd4424b89a50a8a 0xefc091814310c2 0x21860a080010996 0x1f726cbcd5f0f89) (w 0x1f4c3eb87d1163a 0xa4a6ccc7cd0eb6 0x181e3038d9b9246 0x21846ccc65d1b31)))) (q (q (q (w 0x132c24c8927098a 0x2f0c57348618002 0x197424b81ff134a 0x2f0e1df89c5061e) (w 0x9bc2f3860b0d25 0x26940bf8ae70d0a 0x2f0c5c184970a42 0x50400084cb077e)) (q (w 0xcca137c8610286 0x365c1368ae79902 0xefc430826f117e 0x5ea137c0010996) (w 0xd3c056807d1902 0x218600583bf06a2 0x48c0a187491aa6 0x1f0c0a08001077e))) (q (q (w 0x35525c1c26f0996 0x1f0c5c18bc30cba 0x132c262826f0fee 0x50c0a084990002) (w 0x132c1df8ae684df 0x2b9c641835e95cf 0xaac65884cb077e 0x9be13783150002)) (q (w 0x2b403e8b531121 0x16c400586930b22 0x207439e8527185a 0x20521afcd5f102e) (w 0xd3c1af4ae79abe 0xd4413784d51912 0x50c0a084990002 0x57c53980ac86bf))))) (q (q (q (q (w 0x30440564a738026 0x102c1008a1296a7 0x180c2f38b530016 0xccc0b1865d069e) (w 0x102c45b4a1386a2 0x5fc0bd85050a32 0x182c509833104e2 0xd7c6c085270d26)) (q (w 0x9bc26a81410286 0x22de6af881686bf 0x1c924d9c0471365 0xdb42088559057e) (w 0x3dc6af873c8e4b 0x6ac3924a1381e2 0x51c33c867b0866 0x284c2938b13185a))) (q (q (w 0x18444984a13916e 0x3c407b8b5d0eaa 0x6c40dc814701c2 0x11421987250356) (w 0x1a4c32886790cf6 0x149c5898c2d1ae6 0x26cc6be8a131b02 0x424c835f069e)) (q (w 0xd4413784d50786 0x18440dc86d286bf 0x1b845e8869306d6 0x284e19c8bd11b0a) (w 0x22ac009800b0e91 0x120c50987e51822 0x1fdc3fc845b0a4e 0xd7c3ff87f30ebe)))) (q (q (q (w 0x424c83030256 0x2fd21afc26f09aa 0x2f843698b5d0dc2 0x2d443088d7696a7) (w 0x1c940d881b916a6 0x19ec219869316ea 0x30b4293845b0cf2 0x35ec6be88b71626)) (q (w 0x284c2414b8395ce 0x1fe43f2852708b6 0x1ffc3f9875f0fee 0x4ac1af89c51706) (w 0xf0c00084990606 0x2d4a1afc26f09aa 0x1c945e1c1b10372 0x19e433d861116ea))) (q (q (w 0x211c3b5884b0ca2 0x2c7c589869310a6 0x32066be86990a4e 0x424c83030256) (w 0x1fa26b9c4d50786 0xd7c6b98d6b9ad6 0xecc38d435f84de 0xdb42088725056e)) (q (w 0x197c1af4d738866 0x18445e18d7286bf 0x2c4c34986790cf6 0x10cc1be845b0a4e) (w 0x149c5ba83031787 0x1f646bd8d3901de 0x13541e187d70606 0x1142434d9d8932))))))) (q (q (q (q (q (q (w 0xecc3e84d9f8082 0x1b6a6d1c7df1b43 0x4ac6ce8da588ca 0xd7c3e1835f04de) (w 0x229c58e8b4c84df 0x1e6c26284cb119e 0x23ac2d888c11126 0x126413788030002)) (q (w 0x361e6af8d8686bf 0x13526cec5191939 0xd7c401865f1b0e 0x9be13787e304de) (w 0x721afcd5f0ff5 0xc540a08c8910c2 0x132c1a789c5046a 0x62439048619576))) (q (q (w 0xba419a8c5316a2 0xd7c40c41898cfa 0x2c454f486190c2 0x322660884d48163) (w 0x357c40c88ab0cbe 0x4ac0c4884f10c2 0x1fec3c6878b1162 0x413787db11c2)) (q (w 0x13541e18b8284df 0x1264181812b0cbe 0xf0c69b8c8090c3 0x1264181812b09aa) (w 0x124430865f0002 0x3592430c26f023e 0x21843fc852716ea 0x2186137811f0206)))) (q (q (q (w 0x3222640c5051a8d 0x27146598c898a2e 0x357c41082671156 0x47c02488611006) (w 0x2186137813b0272 0x21840818da51b21 0x21843f1826f023e 0x22ac6448a3e90c3)) (q (w 0x6246af884f1032 0x1fec3c588b10256 0x4e443088e10fb6 0x4e61378049023e) (w 0x2172137c1bf02f5 0x131426588630e2e 0x1dbc42c885f0932 0x6ea38bc8670fd6))) (q (q (w 0x2fd405c86df0dda 0x255c2ab85550e8a 0xe542358b6e8377 0x21a45d8895b0e3a) (w 0x1dbc42c885f0cba 0x219c27984f50b62 0x267c23582fe8ddb 0x21ac32e886912b6)) (q (w 0x149c1818b750376 0x218a0ddc86710de 0x21940dd88618cbe 0x21ac2d8812b0e2e) (w 0x4e43f584990002 0x1c5e37081108273 0x2f825b7cd5f103d 0x1a4c0d884430c22))))) (q (q (q (q (w 0x323c2ab85550d22 0x6142788b95143e 0x33f409187ef010a 0xefc08f89c51576) (w 0x22f426588a511d2 0x45b78d570932 0x23b409c87970272 0x4e426288cd0272)) (q (w 0x10bc5e18d388887 0xc0c09588e911ae 0x23b424c8d7b08ca 0x21fc29384809913) (w 0x30b2659c37d06fe 0x235c4528d378766 0x359605a82429a8f 0x23342688d4711d1))) (q (q (w 0x110c24c80011912 0x200409c88ed0272 0x110e09c87e10272 0xda41b582bf153d) (w 0x4e422188de9913 0x361e05c8aa08887 0x4e609c844310d9 0xc52221c2a51961)) (q (w 0x17fc6cd4b219642 0x364628287f49963 0xdaa6cdc4c50fad 0xecc69c4da58a9e) (w 0x1b464180ac9b4f 0xc5469482ab028e 0x36a608f831b18f6 0x214c6d5c67d0d21)))) (q (q (q (w 0x36be4dd81469b5b 0x36ce18d8db180ce 0x36ce6d98dab1085 0x119426a83bf1b51) (w 0x125c1a885449b6b 0xc5411184051a9e 0x353e07880f718f6 0xc6c6da8db781c2)) (q (w 0x119426a811f077e 0x197465387dc9b6b 0x46da87df0fa2 0x1a2c2ca4db58272) (w 0x18345814db98c9e 0x125a6ddc68f18de 0x1ca26dec651158a 0x19743a8846f0b52))) (q (q (w 0x3dc3ae875508b6 0x34a40a380e101e2 0xb026dfc4cb0932 0x19e433d861118d2) (w 0x1a4c1b684111426 0x1d6c3e984830d22 0x2bc634c5270f9a 0x116c18181ab1186)) (q (w 0xe1c2e78c769b83 0x299c1a880ad128a 0x1f7c6e0814701c2 0x88c1558dbf0fb2) (w 0x12640958c7b062a 0xf04039831b0472 0x36d409c80010996 0x36fe52280ac98ef)))))) (q (q (q (q (q (w 0x1d726e0c0bb06d9 0x22444b9825f0062 0x370e03985cf12ea 0x36ac4264dc596ea) (w 0x37140568b75069e 0x370c0564dc58636 0x1a64293831b069e 0x23526e1cdc50a4e)) (q (w 0x4ec6e14dc59b1e 0x45c08d84cb0206 0x4e46da8c770092 0x51c67e87e098ef) (w 0x31ec056822300da 0xc6c1a7831506a2 0x353c3f04db5823e 0x353e08f831b01c2))) (q (q (w 0x47c6da8abb0fc1 0x353c0918db29577 0x41df8abb1a46 0x135408f895d18ee) (w 0x2aee09c831b08ca 0x2aea6a7c0f71b51 0xefc26a811f143e 0x51a50fc4650002)) (q (w 0xc6c4ae8d2919fa 0x88c1a88dbe9577 0x34926d9c34f1a53 0x1cc55d4d25837e) (w 0x235c2938d8d0272 0x31dc50f84cb0fc2 0x25746758da8943f 0x51a55dc31b098a)))) (q (q (q (w 0x358a63bc06d0396 0xefc50f81391576 0x31a43ec4d8d8002 0x358a634c6910ca2) (w 0x363650f8d8d1b36 0x31dc67582231489 0xc6c1a78351126e 0x231458f884b0fae)) (q (w 0x4e46c684cb09a2 0x120c4264a45943e 0x363634886510cfa 0x36366c689151515) (w 0x36d6293843d0905 0x47c6b184d1118a 0x287c24c8a450206 0x2aee55d8d9a948b))) (q (q (w 0xd3c1a887990159 0x358e18d80f918ee 0x1f826cdc3b31149 0x2aec26a807b1ac6) (w 0x287c09c8001077e 0x13444664abb948a 0x235c6cd84869ac7 0x40c08f8d7511d2)) (q (w 0x12645228d631576 0x22aa50fca1f0002 0x291618d80f918ee 0x257463b8d4f0969) (w 0x31ec1a78351015a 0x19f441f87cb0636 0x132c1df81390d22 0x6fc05644b58002))))) (q (q (q (q (w 0x3dc63b81471577 0x2e6c2ac4d6380ce 0x1d140c584f50412 0x18fa104c67916a6) (w 0x1b9c4a584550bf6 0x358c1a88975015a 0x182c436834f0b9e 0xc6c58f8693107e)) (q (w 0x219426a80730ee2 0x287c09c8465096a 0x1b9e58f883e896b 0x218c2628a4510ca) (w 0x287c3b88139096a 0x10f621e8480896b 0x12d650f84b50f95 0x21725a9cb7510c9))) (q (q (w 0x2d4c43184d10e72 0x12d4081811f10ca 0x287c000886b0932 0x132c1df8496896b) (w 0x14842938865023e 0x12d60008a1f096a 0x1f6a39ccb1f1095 0x3c400e4a1f9b52)) (q (w 0x287c3ed8d4f16a7 0xc6c265895d077e 0x291448a884e943f 0x1bc410d4b9b8f1a) (w 0x2e6c3ed421b8d6e 0x31dc55d46f189aa 0x213c1a787db1577 0x1cc0a381ab18a6)))) (q (q (q (w 0x2e6e3c6831b0de2 0xc6c1a7878d1a51 0x2d4e07b8b529a53 0x213c3788d290fb6) (w 0x287c5cd80e11462 0x1bbe37784d48de3 0x7406783e300c9 0x2b5c455808105a6)) (q (w 0x1e3418d83391032 0x236c2b98c2080cb 0xac405b8c6d153e 0x1e2c458836b06d2) (w 0x287e4ba8c6c87c7 0xda405b82b5153d 0x25d412a4b9b86d6 0x2b5c5cd881898db))) (q (q (w 0xc6c09583e3003a 0xf8e433878b1162 0x236c4b58a1f0039 0x353e3c685a70b52) (w 0x353c433806507c5 0x31bc39040658636 0x213c33e833518a6 0x1e2c458812b00ca)) (q (w 0x2dd429787db10ce 0x234437784d1118e 0x45c08d813b027a 0x4e43788103023e) (w 0x12d4433800111ba 0xd4463d80ac80cb 0x12d618d8c77069e 0xb140fa822704a9)))))))))) (q (q (q (q (w 0x1bbe00580671ac6 0x36c418d8d1b12ee 0x257409184b50e9e 0x1f8c6db831b023e) (w 0x132c1df811f0636 0xd3c62988568247 0xc6c0a381ab1576 0xc4c12e44b58f3a)) (q (w 0x1cc18d89750de3 0x12d43ce85cf0236 0x2b225ac86f00e6 0x7bc12a82c505a6) (w 0x1d3c6d988568e43 0x38407b80f11462 0x119426a87e3096a 0x4e4091879d0636))) (q (q (w 0x12d6032886f0002 0x233c3ce8a4504cd 0x32ac17d4a458fc6 0x1e746364cab83ea) (w 0xce4390882098db 0x31b465582fb0e9e 0x196432a8597040e 0x45c08d813d090a)) (q (w 0x16bc3ce831b0206 0x233c26888a70766 0x12d4522849911d6 0x409c812311b2) (w 0x285a000c06510de 0x19ec5ab40658672 0x1d0439f888d0d6a 0x10c1bd83930bde)))) (q (q (w 0x165c4ad8b5f0c1a 0x48e2b98a4b0b26 0x48c09cc39512b5 0xce42e4813d90a2) (w 0xd3c2d3836b066a 0x124c1d8804d015a 0x5240d581bf0396 0x42c78acd023e)) (w 0x96b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,76775054664260659010805878),(4,14942159955973048942596),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(19,16979820644),(20,119),(22,1026937276964839561),(46,9740061028098951421956),(47,9740205143287027277828),(48,9740205152083120300036),(50,35737148137504),(58,756688309946753156),(59,8117346601489736564869),(60,900812294652502148),(61,1135024766324826209),(68,995381289220677764),(76,14942214005766452543494),(80,1139539363417579677),(84,1153060608667295901),(85,69822882498114116888567868),(86,95668115996806),(88,237708063293524588112805699590),(90,436900846807162889),(102,9445804952208547651729),(107,344397658763500197699562739827091408494598),(110,117659959255191),(116,3837377679278167236613),(119,23203724960951690704375024141618214122469391253528),(128,4381525416581650894388878852030596),(132,828762947891437715),(136,10256632915856673923090),(137,10256777031044749778962),(138,5638727773255976118991888419274760),(145,1416257950665934535928562926713308814929821700),(146,1148544361098428481),(147,819742003801809042),(148,963870386419851410),(152,48380189507591),(153,3579064689608527888401),(156,56631627522053),(158,20828472474151880550754882384090668940523328602144),(159,70124191552762045392953493),(171,27204003916432668312657938),(179,120409074008211),(183,106115087179830),(185,121506639339669),(196,314465787076142182837384314886),(204,554663635604186041877978603668),(207,415961757322706005379592093700),(217,980472087565787576298069237766),(221,345768926292549040855944478117760223150104),(224,837727260957450298),(226,869290396399902854),(255,125355869667493),(258,5704744985),(260,6378289423551578293245254311298297544228626096240952774623238),(269,1338772745269375909803418336673796),(270,10847144907794660253730),(271,14462706750640181534754),(272,70124191579785292424700040),(276,15503581353),(281,819750800968704162),(282,1035923583082487970),(283,1035927981531652258),(288,3837386664484639416328),(305,463903200232390691),(307,139650460008513),(311,5866771765253798789260),(320,65289853292827638014066824),(321,842261651340263558),(322,571983915489817486131840819334),(323,8523238035801056239773),(328,8707642418996274503813),(355,869292046472691846),(357,8560158545546373832840),(379,4501537032622934810643),(386,3691298838),(390,64079783518344469130117161),(405,414379549934632985),(431,1008898681950707757),(444,1551058360348785763360299088242439175184224980246561751125),(449,887298196832829572),(450,109412279795844),(459,207996898847158477818741964804),(460,11953940561512800755716),(468,1026937276964864197),(469,954875284611965060),(470,1026932878649892996),(471,1026937276964839556),(474,172883050740102098074403659647592524513352),(475,179227241021511),(476,179227241136199),(478,14362935495),(479,15436677319),(480,15436792007),(493,1049460773398061206),(497,167635062037651664029769333100125516262899747719184414),(507,14942340130748496445506),(508,819750801170038951),(509,923326993851793540),(512,4538430527368699109414),(513,454891052973998115),(514,986377388634980484),(515,1058434982672908420),(517,128657491853447),(520,436900846807654432),(529,1067478470241067140),(535,623986465153172550493227646998),(540,12064467880474358890500),(541,1842007436060737580),(542,4686004471161208627270),(543,3726638666391285735449),(545,126455314186407),(548,1513254010118275088),(556,1008921229187940496),(560,4353868500592994476102),(561,14647120165776485146642),(568,3726638666391285735444),(571,348488360719830128715675258667707669880977),(575,292185285143130409415026720791),(586,8523395679932774949014),(592,414379000178352148),(593,963886881912397913),(602,104501241280808248705918515765442898473455279982871587872435773505),(640,121510733455444),(649,15705284821),(654,9298154425228448768153),(655,9445602261633785397393),(664,12885721152),(665,14462814860124271362078),(672,129208187412646),(673,1008928926708973726),(674,1144037465621479582),(675,1144037465621446814),(676,1144036915530088606),(709,138554170384468),(721,1044962114592628775),(725,486445391383535689),(729,463918595274367017),(735,69823915659915026832359586),(748,12550676639),(749,499958389490360388),(763,1058471818326024355),(771,76473007478623960367726726),(777,1648378493627318318),(778,1648386740300103726),(785,1144045712696983726),(791,139102448812116),(804,1040432130579177622),(806,1053962173263577112),(833,14757962780147769360442),(841,8523726942),(842,454910296508039193),(844,117660227125313),(857,14351864145614343290884),(858,14352044320389790793794),(859,14499438098204019703812),(860,235228555994759613458237407236),(861,14647012050793696116740),(862,14794586003383372529668),(863,14794766178158820032578),(864,14610172612439680614406),(865,15089733908562725355524),(866,15089787958356128956422),(869,3252489),(870,14351918195407746891782),(871,14462598659850004201478),(872,36541956653704932515147708198584287634233619791890),(873,14794640053176776130566),(874,15052948535398095282194),(875,1315893708236805254329856215789287278739849222),(876,207993875130454222513822023684),(877,16979820628),(879,3252503),(881,139101106634816),(882,3320801259330159706135),(883,7084387463660657369152),(884,8523595836),(886,5132004284893712257284692821516329),(887,455617249196601954610082660485),(888,70124486763723117422633096),(889,3252519),(891,1346637318593495086),(893,980472087565765057750176497670),(894,193133457167108237248782532614),(896,2498849),(897,3350833),(901,3350845),(902,89070240825351),(905,3252551),(906,3285319),(907,14757638469841804517394),(908,77380661335255885706281094),(909,33551602663466231138893870),(910,14610298737421724516418),(911,9445795929614049476777),(913,15053020595190753755202),(914,144295842370696159163004228405001034473504),(916,38387232150448702803861589),(917,14499618272979467206722),(918,42207045660082018896831953472814653446),(919,1135036311263821868),(923,900808995714924616),(924,7822257226609039433812),(925,1947346557157528768147616300138502),(926,774708206148550700),(930,436899747295649815),(932,756693807639068712),(935,1144003375592931454),(936,1026909785281298532),(937,89070912028804),(938,1035916984536039526),(942,963859390498111574),(950,7342335617775384059989),(953,954852191243370580),(955,126456052408487),(958,130307496640556),(960,65288783368158364619120776),(962,864780198695960640),(982,729666712316706840),(985,756693258285949060),(999,819744202422255670),(1002,128657491853468),(1015,138549337931908),(1018,1053965472738410592),(1030,8043573144790947397772),(1033,436895897461399574),(1044,1071983719269867686),(1047,69823915520289693616095378),(1057,837758600931737658),(1060,138551351410749),(1069,9371954914522668687510),(1072,139101106503744),(1081,1053962173800874068),(1082,1035933479626268736),(1083,65894279507321682803384404),(1084,7919296534),(1086,4501537034272000925731),(1088,11602029752402043787644045980056605914803732529156),(1090,4501537037571811065906),(1092,869295344202227846),(1094,1787965339372404740),(1096,7416383839136856023180),(1098,8302025745498272915603),(1100,106115422617734),(1109,102816619298950),(1111,140200685731974),(1113,1013405584475758726),(1115,963864884029169705),(1117,106114751643782),(1119,12483526721),(1121,828762947555868816),(1143,123159665344601),(1144,123159665246297),(1145,423386749323370518),(1146,436897548205482015),(1147,1153061707239194696),(1148,495453140528062505),(1149,52594619603403980974112900),(1150,8523224525002375504008),(1151,8707705472689860993164),(1152,9445602257235738886297),(1153,986398279959380026),(1154,2150158270771006118228631549427716),(1155,144296506903552030783294527340900364894212),(1156,534845713462633787400282103858),(1157,4026982420),(1158,491579),(1159,1582191373794258791636246970105860),(1160,59380540940329),(1161,8707655931444088512657),(1162,532539),(1163,1148527868423766081),(1164,53330676514841),(1165,71335257271255916770336908),(1166,4027015188),(1167,8560118005452541993105),(1168,56628540227625),(1169,97318390186118),(1170,140200283078790),(1171,126457260343401),(1172,140200014643334),(1173,35667370430758769427669033),(1174,4685909894469522219040),(1175,100065961246871),(1176,2150158270771006118235229424582662),(1177,9445804950007913652393),(1178,9445804952208547520681),(1179,954858789118541908),(1180,8560302678878136615048),(1181,58337054131054968682258568),(1182,64382716314343088936083592),(1183,69218419556783805007446152),(1184,97318120980524),(1185,1040449724912951465),(1186,47834460618772),(1187,68010047216041584393093256),(1188,574473094970082794893887996036),(1189,574473093789329028645026594948),(1190,869292046204256390),(1191,11879587974),(1192,106115154182278),(1193,77378373727311667429376134),(1194,450580),(1195,50583374045204),(1196,574469467638996418572978274436),(1197,6913040452),(1198,828762948092846230),(1199,1026926275069509696),(1200,1153027619828400287),(1201,1040450275608436886),(1202,4686022498754931056681),(1203,70126220757662197494259848),(1204,9335097460119601258665),(1205,70126146975197199200444552),(1206,572024230804987991),(1207,1031425481348817032),(1208,138550008356925),(1209,8560118009301034098824),(1210,97318121750662),(1211,102266124640317),(1212,9445746396615218036889),(1213,9445872500153563455641),(1214,68009493651589786521206920),(1215,14610253670086147768336),(1216,9408979015304679530630),(1217,837769597792264246),(1218,1153027618821636249),(1219,8597088067438211022912),(1220,9445872507302469804233),(1221,842259452048605331),(1222,1040453574143320214),(1223,8560118009301436801160),(1224,869290396399935622),(1225,1026913080929976360),(1226,55617044841914395788607624),(1227,69822948237334),(1228,725165861937872960),(1229,1157564206682996820),(1230,571993586896374400416123781254),(1231,8523595827),(1232,3837319124235667931153),(1233,4353854988144777797654),(1234,139653010940059),(1235,4362215433),(1236,9445602261084029558918),(1237,1724168240717330734747493656076294),(1238,17115575208504904992873408160784760836),(1239,1040449724912951449),(1240,869295345276100742),(1241,905319193217540233),(1242,8560248627436069265541),(1243,1044962120432017577),(1244,797232802361991302),(1245,10805059644),(1246,1013430327178879174),(1247,129208187412678),(1248,9445872507302671352016),(1249,1148557008972873936),(1250,102815948365981),(1251,131403183644834),(1252,463910897484898312),(1253,1012664271464551554390421651462),(1254,468430989786742825),(1255,2386453344369669120656804500168742196654448673),(1256,64874877435911),(1257,9445881489759491326086),(1258,923333042709495965),(1259,968375087236694169),(1260,9335110950025413558412),(1261,483373),(1262,67627213717605),(1263,119859250946199),(1264,141304223744096),(1265,47832447107097),(1266,531457195314110505),(1267,8707786537483153735837),(1268,9445795942808658911401),(1269,77380587431181601234690196),(1270,5704663065),(1271,396363501956268057),(1272,8560226109437932511365),(1273,3246955742287815188500),(1274,3136275277845557878804),(1275,3726656682439263985684),(1276,31435797989182995167879241),(1277,3837377679278167588884),(1278,6899911046515263668358),(1279,3579051192003785310228),(1280,91816200634409),(1281,972895730301067417),(1282,6789181034780523896965),(1283,414379550068875332),(1284,76775054659769703767113875),(1285,968375087236694163),(1286,64683877497765661541474312),(1287,32644834507276465109377092),(1288,9334975835989278490781),(1289,172880558173908958089307422139775419867142),(1290,1004422576154566802),(1292,4353927054535982620742),(1293,4353895527688249614374),(1294,47832447205401),(1295,69218419592810402264694917),(1296,414379549934452756),(1297,50583441154068),(1298,1582191373794443236556237485244420),(1299,553993337607725076),(1300,1071984270166909129),(1301,255045572327589054522597621764),(1302,46731391868936),(1303,31435650374687562276151304),(1304,4362559508),(1305,140203303690438),(1306,129208120172745),(1307,995403825450491986),(1308,70125113957525223174881433),(1309,87045795246994351309627408),(1310,531454995955327023),(1311,8117346601489669456017),(1312,77378373740823015798841478),(1313,140203236335782),(1315,1040434329870999715),(1316,6899875012220888047756),(1317,7248601189),(1318,118761685434463),(1319,7969961783589587566615),(1320,837765198806908986),(1321,65289410679056260041703569),(1322,4353827965997123420182),(1323,1153060608666148889),(1324,62870636635070971071570060),(1325,65289927187904618030112904),(1326,65289927250954462520598674),(1327,491575),(1328,109962438172777),(1329,633895425966095133300089233584),(1330,65288783381671362860032133),(1331,963872585308692577),(1332,3800470659438259544099),(1333,8560284664479895593158),(1334,5571448186699267104850),(1335,995415928669397190),(1336,131400163344502),(1337,463042169349179571497212215443),(1338,65289927187904618030112916),(1339,1044961022464073892),(1340,8707903660212067082409),(1341,468429892288667669),(1342,87421510385811),(1343,50583374045252),(1344,8707655931444424056965),(1345,9445881512850846253229),(1346,9445881510651353235601),(1347,1013420427010170904),(1348,7919296550),(1349,9371954913421210411066),(1350,6789226066378147176598),(1351,1013430875927879833),(1352,6912663593),(1353,123155503587413),(1354,7969714099905612644361),(1355,7969714099905477402633),(1356,139650460467345),(1357,1044961020786090153),(1358,127558851878951),(1359,237708063293524588112805756934),(1360,193137990638882247014325813254),(1361,3615809563917187096611),(1362,123158724812885),(1363,7969885235041178214486),(1364,292183169190877664491053064261),(1365,1044961020786090148),(1366,31435797966662797806305301),(1367,15369666644),(1368,77378373718300619548393624),(1369,46733271162905),(1370,109960961777736),(1371,12885590080),(1372,6174711833),(1373,3732394221288635107801040443048070),(1374,8191327264457341984921),(1375,9445881513400602067119),(1376,995408229403304106),(1377,300845505733192607123278528083850012336273),(1378,122604070322294),(1379,468429892288544793),(1380,59380608049172),(1381,59380608049203),(1382,8486475169636829028505),(1383,486445941139349577),(1384,8523427179288354660498),(1385,140203303690406),(1386,1144053408405110880),(1387,842273747243442339),(1388,10293634499191645536262),(1389,4353927054535982620710),(1390,1139532215987470420),(1391,1026943871617933408),(1392,140204645507126),(1393,69822948237350),(1394,1582191373794258791633498526580740),(1395,954857684640210985),(1396,1053962173263740972),(1397,2576059158259343650326785458044932),(1398,139102986444973),(1399,2150098839976533167854894152990724),(1400,2251510887994791519974630409420804),(1401,38385190794793653917787806666421108823),(1402,274854729019061305799199555590),(1403,1053962173263904832),(1404,414379549934125075),(1405,1139541013557887076),(1406,1139541013557887020),(1407,119792354467904463218360025467838519214084),(1408,3579064689608527872017),(1409,2576128492272046993798200480104454),(1410,140754468700269),(1411,140754468700333),(1412,14765744287),(1413,3837377679278167629844),(1414,3726638666390681493524),(1415,463926291654434857),(1416,30830265051100522454581254),(1417,69827176439895),(1418,2576128492272047016320048250077190),(1419,123314344747336099095494722),(1420,17614238568164229386743440200291106820),(1421,8412616119797315764265),(1422,17282012708760842292155419066460610566),(1423,69825498636347),(1424,8486331036854419472534),(1425,1148518521636069520),(1426,1053962173263822902),(1427,680091923922452488),(1428,688333048816540436867087261714),(1429,17047396478),(1430,436899197540278292),(1431,954852741401976978),(1432,1053962173263708200),(1433,1135009366383534105),(1434,302093036734689096263195189269),(1435,572024230804987935),(1436,572022030372134943),(1437,999920078253678749),(1438,69827176611919),(1439,572024230804463647),(1440,572022027821768727),(1441,1744450650320982405170890815881220),(1442,483348),(1443,5704736793),(1444,688333048816540419273290604562),(1445,427891998285537300),(1446,139654956302436),(1447,141304223744064),(1448,35738154819625),(1449,8264871014483444801632),(1450,32040076422540174180368404),(1452,10883876259756947587076),(1453,17614218285756137261368010798925365268),(1454,396363501956341780),(1456,11601985134576597347284628698306083625461891514372),(1457,48380659310599),(1458,3579091738698311180320),(1459,819722210310119483),(1460,468414496172720153),(1461,129208119943341),(1462,3246919713490326421521),(1463,138550008356905),(1464,46733203972121),(1465,139104126533676),(1466,51682885672982),(1467,1139541012483932224),(1468,468399103009759240),(1469,486445941139349529),(1470,140754468700365),(1471,138554170360012),(1472,4095645585116200509448),(1473,2386468324270903699539862795842821435007770648),(1474,138550948593749),(1475,138552693702808),(1476,468400752277266437),(1477,2393517471826331020040672383205380),(1478,468404601037856803),(1479,59380608049187),(1480,100063477383175),(1481,4501271293853754974231),(1482,50583441154115),(1483,53332488683599),(1484,116561655046169),(1485,237708063994622468350447648774),(1486,549471593823551514),(1487,3837377679278167195653),(1488,1153052362330144913),(1489,1071983718397567139),(1490,344403642622235656689043412658842315587717),(1491,2048768509300306193827614299308036),(1492,140754603040990),(1493,292185285143085369019565654038),(1494,33551602663466231138893873),(1495,61029875048489),(1496,58830852235309),(1497,396363501016350739),(1498,140203236450505),(1499,81919455436868),(1500,1076460377775333538),(1501,572024230268117079),(1502,633902373489015165746366111814),(1503,69827176415287),(1504,14499438109751106387972),(1505,11601817866735947878391402132773287056640955310086),(1506,69826908110899),(1507,8560302670631463493768),(1508,21103563479053288114964906377971564610),(1509,534852968530387127012348936201),(1510,128654404575399),(1511,14757782585029880373266),(1512,53330676514847),(1513,5704704025),(1514,9445602261633785372817),(1515,53330676416537),(1516,4685909894469522219088),(1517,35667370430758769427931209),(1518,436900846740365337),(1519,572022031244836955),(1520,2576170576490284032236265043787782),(1521,572022030170775590),(1522,1148535565005275201),(1523,4353854988144777797702),(1524,7969961822626277163157),(1525,140203236311206),(1526,1067461420562292834),(1527,4353931559784541732914),(1528,207994783005455591848856928262),(1529,628938829884197114714682482838),(1530,10256632915856673923093),(1531,56221544649715656311455884),(1532,468429892288585753),(1533,982961267783963183703075635204),(1534,59380608049212),(1535,436884902009708561),(1536,8523276326),(1537,35667112104275346490728470),(1538,1582191373794627758048966672064521),(1539,4381532824272802590414346522083366),(1540,139650460008493),(1541,9445804952208480247977),(1542,35667112131297494145056841),(1543,140754603008159),(1544,905318643394617489),(1545,140203236565190),(1546,9335106465118356217914),(1547,9445602257235738861721),(1548,57181383196732),(1549,811068),(1550,51989713908682455394680964),(1551,999917329072070854),(1552,4353900032388126613551),(1553,572024230268092503),(1554,4624884621869544163756504047427645),(1555,7969822189595405746312),(1556,8523220017553987543176),(1557,65288746528717261757423752),(1558,572010484896292934),(1559,468429892288585748),(1560,140754468831325),(1561,140754467790941),(1562,968391031162069145),(1563,70730204146716229030150216),(1564,1423172670513889324),(1565,486444290798067732),(1566,3355648019),(1567,204819),(1568,1058442681066487971),(1569,999920078253367443),(1570,140203236335814),(1571,11745394851),(1572,990912324880556115),(1573,3578997148809330630676),(1574,9335124485565656342697),(1575,8560118005452542083217),(1576,125355601207443),(1577,4362559520),(1578,76775054668776904028569750),(1579,8265105231901643972648),(1580,1040432681274597526),(1581,129208120033446),(1582,70125113957525223174865041),(1583,70125113957525223174865049),(1584,1144045712898310318),(1585,9445881513402145833161),(1586,7951019038277249810684646955024390),(1587,8633945524040033935514),(1588,160148062456294297744853150342121732455579874299674640),(1589,70126146975193350909526149),(1591,69827176489007),(1592,138550008324155),(1593,8117346603139205382289),(1594,5704744965),(1595,55616823408919120069165201),(1596,70124486732196270763475077),(1597,12349530247),(1598,9445881514501187780822),(1599,5903665253400882323589),(1600,1139539363417530501),(1601,118210788843670),(1602,101167352037535),(1603,144296506903549554903474224508181382479876),(1604,1947304460243947265236514482880518),(1605,31435650374687562141933576),(1606,8117409651884117090444),(1607,3579082729848782200849),(1608,999917328065290387),(1609,1153060608667132061),(1610,8153915797474005032980),(1611,8117553783565471350924),(1612,6899875013320668119180),(1613,66498447125092136012382340),(1614,1144042962843959422),(1615,468429893161000965),(1616,9371846778646071795783),(1617,207993875130454222513822048262),(1618,129205167038618),(1619,56631627522121),(1620,7969822186296534376471),(1622,1144036915731415198),(1623,9371950397727022956698),(1624,8449387998665067561094),(1625,7895778485578060464195),(1626,15906586797),(1627,8523276310),(1628,56628540153878),(1629,572013783833567273),(1630,138554371776730),(1631,1787965339976384516),(1632,77380034168466581625315493),(1633,9335119974269179052086),(1634,13540261456164526620678),(1635,1040449175090028713),(1636,4362526765),(1637,102266795687990),(1638,140754468823260),(1639,69823015378970),(1640,8117553783565672751244),(1641,59380406231060),(1642,31435650374687562276347921),(1643,1134990675491168304),(1644,5838921753),(1645,126456051843092),(1646,71334482607099957166186636),(1647,53199119402182096639008866),(1648,973048679419169814176044466180),(1649,6644228134),(1650,1135017064038834245),(1651,1026937274548166740),(1652,1026937273474383893),(1653,7822149156714415562836),(1654,7895936133009253769302),(1655,2576170582233382696727547050328070),(1656,207993875130454223613534978052),(1657,1139537164663234662),(1658,125357748199465),(1659,572024230804987995),(1660,15905644645),(1661,1053968771273293926),(1662,1134996177076560021),(1663,8634058123378244501636),(1664,1053962173935091798),(1665,17614096554156082120668578286408024070),(1666,9335106465118087782454),(1667,572013781484757033),(1668,126454709936230),(1669,15436783718),(1670,102265050898493),(1671,14295760960),(1672,12953501750),(1673,15436791927),(1674,69822255308815611099938950),(1675,954865381221605437),(1676,954868686601748541),(1677,6862918458832794951741),(1678,138550947881021),(1679,1053967671761666148),(1680,105565599793213),(1681,138551351525437),(1682,783714856385847430),(1683,4381532844222661455497714086346886),(1684,554657893022192533489690288224),(1685,314456467778512647889927874333080394858560),(1686,9298167940976811344069),(1687,9445795942808658911377),(1688,460565986559529553624057397393),(1689,1143998427992055934),(1690,4362485805),(1691,4685936918816065511497),(1692,38387748641263419956830278),(1693,1040449723704877209),(1694,15369683030),(1695,65287787225962336526409864),(1696,7969700589106730508421),(1697,127006882062505),(1698,15369502784),(1699,76170222742974937070051416),(1700,3579091739248066830367),(1701,828762948629766310),(1702,1139507474359206028),(1704,65287787225962336325009541),(1705,102265856204840),(1706,564561111068059590302307622977),(1707,16912957505),(1708,344404141082701892613715093762369957560364),(1709,139104127500332),(1710,65300901399142436643686897128162476064),(1711,4362444841),(1712,729669461565677652),(1713,455614528965879823710009999493),(1714,31435650401717404901384209),(1715,116560715481153),(1716,139100703850561),(1717,7896044225445879357480),(1718,139654956302420),(1719,64079451742694310860136532),(1720,778584069082781440256820674749009136574702336413907746839),(1721,1237835654360820280514395700397278791760945184),(1723,19549502436270950742384990197467414201698919825432),(1724,139102583029846),(1725,963835197349601287),(1726,963840145755930691),(1727,7896048737294193131606),(1728,529899092236484930190328406102),(1729,628934295231696354799946547265),(1730,10256659950648980340759),(1731,200569862779104514964201865222),(1732,9371770227350091841601),(1733,1135024762365263969),(1734,5152286701149518248245867202486294),(1735,572010484829167638),(1736,76473192175779617627676768),(1737,1040449173412192422),(1738,9335038877586894831764),(1739,94568469504041),(1740,626461740326242242652021653545),(1742,76776124651994073097543806),(1743,531476438982516743),(1744,900805694293991495),(1745,1035937875927687239),(1746,436901396898914364),(1747,314472437090631398117404745801),(1749,69826907979835),(1750,8486340013263992701022),(1751,55616233081580814252646460),(1754,4686004472810476068886),(1756,38387933203288546393972774),(1757,21103969179242167676440714274173747206),(1758,7932991746893222428755),(1760,44534583263249),(1761,1311966605755511468384311383351831260609751756640820404246),(1762,69521130406317959513022486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475657,get4 s2475657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b3425a83dd1405 0x280a25ac0010b1e 0x29342ac47218762 0x1d0601c83ef0882) (w 0x70419c81f30279 0xe141a7836b12ee 0x1340568c530e82 0x6ac0df81cb0926)) (q (w 0x2b34504811f0292 0x180c31f413d8b1e 0x1fa442a8d5f100e 0xa8c157834f122a) (w 0x424989b307b2 0x182c50c4741823e 0xac40f9863f10a2 0x357c12188070c06))) (q (q (w 0x24543f488550b62 0x280c1ec838506a2 0x4f402780690e82 0x42c78acd1412) (w 0x25dc0428288827b 0x253c153834f06d6 0x180c14943d98356 0x1341ec80ac942f)) (q (w 0x311c4ac43d98926 0x124c02680ad07b2 0x47c0a481bf0396 0x42c78acd1412) (w 0x311c1c243d9827a 0x282408f84931366 0x2b341ec8069027a 0x8ea09ec0010b1e)))) (q (q (q (w 0x6a4248423b8572 0x15cc2d4859687b3 0x4f408f83d8948b 0x425a87210002) (w 0x48c0fd87dc827b 0xdac3e183391b2e 0x35343e24123803e 0x7a41b587e10672)) (q (w 0x48e1d88123070a 0x6ac0ef80c9017e 0x124c1df83dd0292 0x4504811f0b1e) (w 0x67424841e98b4e 0xf661df83dd0292 0x47c2c781e91406 0x15cc66f41e98002))) (q (q (w 0x17243e287dd04da 0x169c3e188bf00ca 0x32405f803b070a 0xf740a481ab03be) (w 0x163c24983bf07aa 0x7a40008a09023e 0xf640008a0283d3 0x47c2c7800103d2)) (q (w 0x48c2d887c283d3 0x6ac0ef80c9017e 0xefc50487410292 0x163c08f80010926) (w 0x124c3a083be8247 0xf562c7811f0002 0x32405f8a170f89 0x5240d581df00ca))))) (q (q (q (q (w 0x43f087c307aa 0xd440f48123023e 0x2d92091c13d117e 0x1cfc2f7413d8a4a) (w 0x7a61c981df8d6a 0x205c42689c51afd 0x6ac0e5806518a6 0xf0c6c08b8287ab)) (q (w 0x1f6434c83030256 0x227458e8d7887b3 0x21fc2d888d707b2 0x48c3fc88ad0f0e) (w 0x367c5e1412388ca 0xf6669c852716ea 0x15621eec12b0606 0x18440d582091b82))) (q (q (w 0x26cc58986930292 0x1fc43f48351069e 0x4181812b07ba 0x367c23d8cb308b6) (w 0x10cc58f852716ea 0x29b40918d390766 0x48e091852708b6 0xd3c05689b31a7d)) (q (w 0x12bc091420986a2 0x21746d388648247 0x163c0008209159a 0x2b1424843dd8ee2) (w 0x12bc1ee87ca896b 0x12d443243dd8246 0x163c000812b0376 0x20fc33e886d095e)))) (q (q (q (w 0x21921eec12307ba 0xf74081811f1b1e 0x194c17f41238246 0xc02390c4b507bb) (w 0x38467e89c512e2 0x33b44e288b68e7f 0x38400087210e83 0x12bc1ec8123026e)) (q (w 0xbfa45fc12b0606 0x3842488521133e 0x4ac1ec88bf0fb2 0x48c09b80010606) (w 0x369451048bf895e 0x1f941ee83390d22 0x3dc0788749138a 0x38445f87c31413))) (q (q (w 0x1a6245fc4af0246 0x28c43f483d90e42 0x285e25780e10606 0x4dc000812b117e) (w 0x1bb442441378246 0x271440483011446 0x38407b80f10f0a 0x1fac25786ed8f96)) (q (w 0x22fc5a2883e917f 0x48e09180e1026e 0x4de53980630ee5 0xd3c49b81cb0292) (w 0x432f8ae7138a 0x13410448bf86a2 0x2a52526cacd0926 0xae403282430356)))))) (q (q (q (q (q (w 0x1e641048d4694db 0x8262c78001149a 0x129446b858f1499 0x409188bf0412) (w 0x22fc09186da917f 0x23ba45fc8bf0fc2 0xfc6514a4d8cbe 0x90c18082eb05da)) (q (w 0x235a54ac2b905f6 0x1b6c3f04acd894a 0x22fe18888be968b 0x271440a83391529) (w 0x4ac07c887b19d6 0x1b6e2d886db152b 0x16c445f8a950fc2 0x2ec2ac48bf8246))) (q (q (w 0x1fdc32f880096af 0x22fe09188bf16bf 0x35a25b2c0f90f85 0x22fc6ab88bf0246) (w 0x2e0e51887c8917f 0x311e0708d6701f2 0xe5a5b2cb650fed 0x48c4304c6d882e)) (q (w 0x48e45f886d117e 0x230a45fc0f90f95 0x328e0a6814b0186 0x18c3ae4cab823e) (w 0x283469fc8ab138a 0x5440248117009e 0xf643ec83d50296 0x32ac181812b0b62)))) (q (q (q (w 0xd3c4d943d5895e 0xecc08187f1029a 0xd442938d3916ea 0x32ac25783d50ff2) (w 0xd3c06180ac87ab 0xf52061c14d0296 0x5421eac0010246 0x271449b81cb026e)) (q (w 0x1f5c5738351069e 0x409183d50fee 0x35ac1ec8698826f 0x4ac2578cab07ab) (w 0x4dc6b380010606 0x1ce446241378246 0x2b44d981008e73 0x5c007822d06a2))) (q (q (w 0x31ec5908315077e 0xc02506c11f0926 0x271440b8d478672 0x4ac1ec87d919da) (w 0x27143f24d4f81c2 0x149c4d187491426 0x1f0c3fc80f701e2 0x35ec0958d4f0fe6)) (q (w 0x283447781370606 0x2836000858f0246 0x1fdc2d88a950fad 0x285a506c137141a) (w 0x311c000811f0256 0xc0c09583d49427 0x4dc50988ef0e72 0xf5632f8137941a))))) (q (q (q (q (w 0x40c24186511625 0x235c29382090e73 0x32ac56680011956 0x48c1ea87e10002) (w 0x4dc23286da8413 0x82407c87c30412 0x82407c87e1026e 0x32ac03d4209826e)) (q (w 0x824091800107aa 0x299c08f8bf287ab 0x48c00083d501f2 0x328a09bc209026e) (w 0x32ac4328b750206 0x32ac432852710c2 0x21b409b80010246 0xaec6b24209826e))) (q (q (w 0x53c0e587ca8577 0x8b41a880ad1366 0x1dc42c783151642 0x425a422d823e) (w 0xf5641f867d023e 0x47c24983bf045a 0x4dc091858f0002 0x8b625286ec8247)) (q (w 0x8b611688bf10c5 0x348c07c81bb10c5 0x20fc17482fd0f96 0x48c43284a5045a) (w 0x4dc3f5820901c2 0x3542091c58f0256 0x29cc00e80630622 0x22ac1a783510396)))) (q (q (q (w 0x18c00e41378f1a 0x6ee0e58a7302a2 0x4dc455834f06a2 0x1f6c6af8819138a) (w 0x622104c7fb0f1a 0x213c09588b10f16 0x2062104c7fb0412 0x1f6c6af8b53138a)) (q (w 0x48c43382090ff6 0x62442742098002 0x1e2c3fd88670412 0x48e09581231162) (w 0x52405e885b02f5 0xd3c02680ad0396 0x8261a8811f0926 0x2c4558d3f1aa1))) (q (q (w 0x72c455422d801a 0x8b43ae801314e6 0xc441a7828706a2 0x8b610488d5116e) (w 0x2b4137c15b04dd 0xa1c3f780851a82 0xc461a78799103e 0x1e0225ac1bf0309)) (q (w 0x22dc65588ab1a7e 0x32ac63d80c3022e 0x48c000822d06a2 0x1f442dd8d98845b) (w 0x26bc36dc7d7095e 0x1f7c3ec87e10cbe 0x249a116c123045a 0xce40328a6d139e))))))) (q (q (q (q (q (q (w 0x29cc3aa46ed8002 0x342445581cb1a82 0x1bb440e89c5069e 0x44658dc50206) (w 0x197440d46ed86a2 0x367c6bb85bb163a 0x10cc23d8cb30a4e 0x1b4a3c0c4a51a72)) (q (w 0x2d446c286e117fe 0x10cc6af878117a2 0x4ac5738d391346 0x197c2938d9f0606) (w 0x1bc1bc4781894a 0x129445581cb0292 0x19e45d64379850e 0x4f41b68b130d26))) (q (q (w 0x11c0a481ab0822 0xde6252852706f2 0xde4061cc7b0185 0xd3c13d83511ab2) (w 0x40c5ba8d5886f3 0x413d834f06f2 0x1bb41a88cb30a4e 0x48c23d84a50cbe)) (q (w 0xc421bcc1230f02 0x2dbc39c827b1316 0xde447484a50a4e 0xc4611681230002) (w 0x197c36d83c301dd 0x1f8423d84a50606 0x48c095822d0622 0x8b632e8c2481df)))) (q (q (q (w 0xc4619a885312c6 0x2c6a1bcc91510a5 0xc441bc89630cba 0x3bc000811f0246) (w 0x197c0778d67095e 0x35c2188c0ef1aae 0x268c69c822d0786 0xcd44238a8b109a)) (q (w 0x8b66b388ef1966 0x1b4c4d186e11b09 0x35ec4238a8b109a 0x2f445a88bff122a) (w 0x23bc6b38303045a 0x8b6091812b0cbe 0xc4403d80ef0622 0x8243e140ef81de))) (q (q (w 0x3bc48a87e90002 0x116c5548a7e8413 0x1bb65d385848623 0x16d44a280e501da) (w 0x13cc32e87fd071a 0x1fb43f9831109ea 0x357239cc5270ebe 0x26cc38881490356)) (q (w 0xd3c39c87f1076e 0x34e44d1810306a2 0x1fcc09180010fee 0x12946b585270fda) (w 0x197c07782090ff2 0x2072077c0ef1002 0x439042099abe 0x1c8608f80ef01c2))))) (q (q (q (q (w 0x1ce63aa89c50411 0x116c23785b70e51 0x1e066af881a8e53 0x3843948751138a) (w 0x23bc32e80f101ee 0xa1c67547418e82 0x3c439c874115ce 0x1ca4013428781ee)) (q (w 0xa1c3eb88ef0fb2 0x1c8407780e10246 0x1c8411642878cbe 0x1cfc3f0422d850e) (w 0x3bc1168d57050f 0x1f0c50487e8845b 0x3bc07084af122a 0x8b40778b65045a))) (q (q (w 0x8b62788a2281df 0x26bc06bc0d710b9 0x1fac3b7885910be 0x13c41884721895e) (w 0x1bc05e885d030a 0x72c5ba81030292 0x3841ee8b128e53 0x219429388ab0e52)) (q (w 0x48c43580010e42 0x3bc3e580ef0ee2 0x2192091c0ef10da 0x20fc33e83d512da) (w 0x343c07788630246 0xd7c43340ef81de 0x2d4c09b81ba8247 0x20641a789c51156)))) (q (q (q (w 0x62442783510246 0x1e2c458812b0fb6 0x443387fb0f1a 0x11541f640ef81de) (w 0x1f5c6d18d388247 0x2aac03383aa826f 0x7dc2e5896f13aa 0xd7e1d9843c8377)) (q (w 0xf5608b80f10299 0x256407b8c27143d 0x1cc1ea85cd12d6 0x3dc1c247218636) (w 0x47c6558a0312ba 0x40c6e147298636 0x1f6425181368e73 0x128e4ad88d4826f))) (q (q (w 0x2b40e58739029d 0x231434c834f06a2 0x1ce618d807307aa 0x31a239fca450fbd) (w 0x53c46181ab015e 0x2dd408183030256 0x149c3ef88ef0fae 0x25cc4ac47418fb2)) (q (w 0x48e2e781228fe7 0x2dd424383b31135 0x216e023814c890f 0x1cc1d085cd07d5) (w 0x25d44da87f28743 0x1ca23f9c0730b9e 0x1ca618d8cab01e2 0x1ce444e838d0945)))))) (q (q (q (q (q (w 0x234c462831b18f6 0x30c07887508947 0x40c1a8895d1ac6 0x245442889a3069e) (w 0x31ec32e865f1192 0x40239cc5270636 0x358c061806d01e2 0x21141a8834f015a)) (q (w 0x121c21e81030766 0x40618d8c7b0cbe 0x40c1a88bb70185 0x36b44518dc5071a) (w 0x197c18d81011196 0x30e58f87390a4e 0x24da080ca8d029d 0x2dd4425834f0246))) (q (q (w 0x1cc08081030236 0x197c18d8b1f0186 0x23bc25185270782 0x197c07780010e52) (w 0x81c39f40c38cba 0x47c50183150762 0x4dc03987408203 0x406187dd0202)) (q (w 0x197c077831b0472 0xa1405640c38cba 0x8ac4148c85055e 0x40618d8c7b1a76) (w 0x2bca061c0ef0186 0x129429380ef0636 0x2b444b341238fb2 0x1f2a09bc22b0b82)))) (q (q (q (w 0x1e12142c0010e52 0xf544ae814d01ee 0x2dd4430443d8636 0x2174039843d0206) (w 0x1f2c29384a506be 0x4435828510ca 0x46c68a428581de 0x21942528d2a887b)) (q (w 0xc6c06182851a76 0x3ec1c240c381de 0x1ca43f040fb927a 0x532142c0ef0002) (w 0x121e18d895d19fa 0x1cc2438103085d 0x149c474835f114a 0x31dc461442f91ae))) (q (q (w 0x121e07c831b0296 0x128e056834f1b19 0x3e418d81510396 0x1ce6243811b0206) (w 0x46c39c806d0945 0x31ec21784870206 0xa14077831b0002 0x1243f9442f8186)) (q (w 0x1cc1ea814d184e 0x10bc47788f101f2 0xf04077831b0002 0x30c3f080c3050a) (w 0x19240818db4850b 0x235a217c8ef11ae 0x314c42644a39b6a 0x54405681ab069e))))) (q (q (q (q (w 0x1294478807314a6 0x121c081811b0946 0x48c217831b01f2 0x41428c7b1a76) (w 0x21b406180ef0636 0x34a442740c38186 0x5340708b531462 0x268c44f810300e6)) (q (w 0x213a091c31b06be 0x6fc51880ad069e 0x5340a780e10396 0x2062142c78d0636) (w 0x10be43383390376 0x361405c86df12fd 0xe3446d842f06d6 0xa1402783cf07a2))) (q (q (w 0x16bc1d984850206 0xc6c181812b113e 0x231c091852f08b6 0x407780c310ce) (w 0x22ac5a98a52879f 0xce44278819138a 0x213a217c78d066a 0x5441f181ab18a6)) (q (w 0x219c039831b07aa 0xf8c070830087c7 0x1c8446d43e38b52 0x14bc1e7842f07c6) (w 0x1e3418d88c70246 0x30c46888dd10ce 0x197c00080ef0e52 0x3bc0008729149a)))) (q (q (q (w 0x30c46f80c30fb6 0x46c6c980ac8247 0x1e3418d806d062a 0x10f414243cf8456) (w 0x219c3ed878d0636 0x30c0918d3b079e 0x1f8a061c0ef0002 0x1cb2077c8211b06)) (q (w 0x12bc46088930f36 0x48c6af80ee8247 0x30c43788e11006 0x72c3ce8d8881df) (w 0x2082091c31b02a2 0x1d3c42b8ad71a8e 0x48c07080f71462 0x21bc3f1831b07aa))) (q (q (w 0x48e061800101de 0x1b8455d82950da5 0x11bc0708bf50296 0x14a4081854d088e) (w 0xecc2408a5507a2 0x13c03988a70b5e 0x1ca446c845b0246 0x4181812b11d6)) (q (w 0xc6c3ce88c10f36 0x238425787e301de 0x607781010186 0x233a077cca711cd) (w 0x2fc2000c0c30002 0xbec18082eb05da 0xbac17686d88203 0x306c17d8301193e)))))))) (q (q (q (q (q (q (q (w 0x30c59580008247 0x1b4c15f823c8003 0x14ac061c1130dc2 0x267c02084370c22) (w 0x248465c88f905e6 0x1fc449382858426 0x16c414243cf9056 0x132c41987f907a3)) (q (w 0x20c21e7c12b079e 0x194449084831786 0x367c5898c2d133e 0x164434943d58a4e) (w 0x194c1838d3907c7 0x1f9c3fb842f977e 0xafc367443d8a4e 0x1a3c395836d175e))) (q (q (w 0x193c2ba84f50a9e 0x14941c6858513f2 0xe3440744478a56 0x193c5df44879036) (w 0x203c24384470b0a 0x206c3b188111016 0x34c237444799ea 0x1adc5e0845f0612)) (q (w 0x13ac69644a3972a 0x2140c2817b0076 0x17c0108b9e8a9b 0x6e410786c10d96) (w 0xdb411e82430362 0xe542c240218b6e 0x2e4421b8af48e43 0x2efc4cf86930cf2)))) (q (q (q (w 0x1cb60428ba48e53 0x2f2438884f50e55 0x10cc1db86790cf6 0x11ec6be8d391626) (w 0xc24086890e8e73 0x1bcc10e473f860e 0x338c38e868f053e 0x13cc32785750aee)) (q (w 0x16244fc85850832 0x83c30946f3871a 0x267c3498679060e 0x2d5a3a0c5271626) (w 0x184406147f3816e 0x32e447c82f30326 0x30e10989211976 0x32ec65c8ce308fd))) (q (q (w 0x2ee2179c2130b62 0x11fe2d0859b03ce 0x1622308c1631b29 0xe4c53f88298832) (w 0x22de32e883690c3 0x249c45fc83b163a 0x209c41688311056 0xc08948f18ece)) (q (w 0x1b3c36084a30dbe 0x238a251cc8f0e8a 0x222c45c88a3163a 0x23a2445c2850f26) (w 0x4ac445865d050a 0x126447884d508f6 0x232a445c9270002 0x23c4493888b050a))))) (q (q (q (q (w 0x409584d508f6 0xf6441c42858932 0xf3c46a43d99066 0x222e1ea8738879f) (w 0xf3c44583d51195 0x4ac14283c30996 0x22fa142c4990002 0x209c416882b0b76)) (q (w 0x66c1b043cf8ece 0x10b401c820086c3 0x2cec68f808713ce 0x18dc31585a50912) (w 0x128c27886870c72 0x197423d8499116a 0x10b65b58603138a 0x193c1c08b3d174d))) (q (q (w 0x39407684f509e6 0xe344aa89f90b0a 0x1a3c66a8cee8c57 0x168430583b10d26) (w 0x128c27a842d0b3a 0x12643158887116a 0x81c43c865d08f6 0x10b6544820b041e)) (q (w 0x319429586790e49 0xd9c35b890f027a 0x8407280ed057e 0x225c450863992aa) (w 0x83c105842d10e2 0x2a246aa8b91088e 0x12641738a5f1abe 0x12d4658442d8cba)))) (q (q (q (w 0x13c43f781fb010a 0xa1c4e284a31316 0x25c4081820f0416 0x2e4445e87991a46) (w 0x229452f88791512 0x11ec24c812b05ce 0x1354095842d0cc6 0x424c8285079e)) (q (w 0x16ec32e88a4885b 0x1dca216c42d19ea 0x34c36c801f1316 0x33ac081820b12aa) (w 0x20544e288791512 0x1e0c43d8d5f1ace 0x4095842d1062 0x197431c88d2885b))) (q (q (w 0x297c544820f0416 0x22b43c3887f11ae 0x409587391066 0xeda223c3c30b1e) (w 0x126422344398872 0x6e439444b58996 0x23d4392820f0c73 0x2efc33c867b1512)) (q (w 0x21ec45488c50a4e 0xf0c26584b51062 0x4142858f085a 0x35c43142858932) (w 0x35e42c885f0ede 0x1d02216c49910da 0x34e41db87130e8e 0x10b41e184cb10ca)))))) (q (q (q (q (q (w 0xa1441288631522 0x262a142c4990002 0x361c2aa442d8232 0x33243f244b58aae) (w 0x22fe27889f88e83 0x2b415882691019 0x6ac0df816306da 0x22fc51f81850306)) (q (w 0x10b43a4800b010a 0x22fe4e285b50fd6 0x22fc07b80f10e91 0x19743fe8741138a) (w 0x1fac24c84d50fe2 0x23c600087e70fee 0x132c3fc843d0e71 0x249e3fb84990786))) (q (q (w 0x1fac49388f11aa5 0x1bca478c001050a 0x16d41c6892792b6 0xa144788800927b) (w 0x15dc2ba8b18850b 0x106426f8ba691e3 0x3943278bbf155a 0xe3456789550b0a)) (q (w 0x7400f865d11b6 0x20644e28b53085a 0x16ec0c48d5f109e 0x231c44188b1113e) (w 0x219c00088350f16 0x126426a81898256 0xafc4d382428833 0x2b7c4aa80ed0e7e)))) (q (q (q (w 0x132c468810f0cba 0x22c417388790832 0x20d43fd88c71106 0x237c14288670002) (w 0xcc1d64285850a 0x259e32f82848833 0x35ca4b6c4c511ad 0x25fe10787290372)) (q (w 0x300447a84810d26 0x19e433d8d7d05e6 0x12642938bbf0ca2 0x268e41d896d098a) (w 0x19e433d897f060d 0x30b44d7c99f0d26 0x20024e7c8f51626 0xa1400089671346))) (q (q (w 0xa144b3886c850b 0xa144b388de850b 0x1f6426586da850b 0xf0c44587d692cf) (w 0x4ac4b3847b09aa 0x21ea4b3c0010932 0x10c18249a3972a 0xa144b349e78082)) (q (w 0x19e433d872492cf 0x259c3f04725977e 0x6c44e54967850a 0xa144b387c29397) (w 0xa143ed82850f96 0x149c2d989ce92cf 0x1f0c3e687d90fa2 0x1a4a2d9c4990f8e))))) (q (q (q (q (w 0x19ec6be84811ae6 0x149c5df86510cf2 0xa1400085b2939f 0x1f2c4b384d1098a) (w 0xa1614287db050a 0x1f9c41884af079d 0x16ce078842c879f 0x9a41b682b11a99)) (q (w 0x294c0a880ad0356 0x1a407b8085184e 0x27141e785b30f9e 0x24546af8823100a) (w 0x1f9c3b48285063e 0x7a44ad49678002 0x259c41941e99496 0x20ec00087c70002))) (q (q (w 0x111c1e748338002 0x20c425787e707b2 0x20cc23d812b0002 0x243c2958724879f) (w 0x39407682bf06ce 0x297c54489550042 0x279c43888971142 0x271400f877287b3)) (q (w 0x82c40a80d30db2 0x2a246af85b312aa 0x4ac43d8d67196e 0x3dc03b472593ce) (w 0x1d444d284f100ef 0x82c4e284910946 0x206c45a8103041e 0x18ac65b8a891abe)))) (q (q (q (w 0x16cc4f3847b0256 0x4ac67a83d91aaa 0xf3c32e8725050a 0x20ce034814c8947) (w 0x271407081030eaa 0x82466d8cb70b66 0x182c2d2420986f2 0xc2410386530d1e)) (q (w 0x40c4b14379860a 0x82610483bb06f2 0xa1409583d10946 0xf3c23d8001063e) (w 0x128c25787248947 0x3dc3a444a3879e 0x12bc3a089c5117e 0x20ca45fc7fd0b66))) (q (q (w 0x1d044e2874901ee 0x40c32e88bf0fe2 0x24543f48cb70b66 0xc7c14284a30fee) (w 0x32c2251c3cf0002 0x52c04281fb037e 0x27142d982870fde 0x1e6440f8d230206)) (q (w 0xc7c6af8a5f196e 0x12bc31588e48e83 0x12bc67a83d913ce 0xf4414280010412) (w 0x1d04392812b08f6 0xf3c000831f050a 0x82625188010946 0x2352251c4f50e35))))))) (q (q (q (q (q (q (w 0xf0c223888b07a2 0x111e47780010256 0x149c47a8639139d 0x2a24315820f11a6) (w 0x33d41ec89e71522 0x409584470cba 0xf661e7820911de 0x30b458983d5135d)) (q (w 0x35f4462852711ea 0x2dd465489ce87ab 0x1ec46b82870a4e 0x4ac47783d507b2) (w 0xf3c000831f050a 0xafc1b6407b8412 0x43c0a5873f0356 0xa1e1738cb70206))) (q (q (w 0xc44349829f0945 0x2efc33c867b1512 0x315c293843d0e72 0x1ec3f687f70ff2) (w 0x1ee1e780010412 0xeec24a810306f1 0x19f452789968413 0x252401c83ea8623)) (q (w 0x123c1d8859686f3 0x16b41098cb90206 0x1a2c1da43d58ae6 0xaf41b643b58cf2) (w 0x36ec30681e90372 0xe341c983b50d1e 0x15cc2d4852512b6 0x258c44587d883d3)))) (q (q (q (w 0x1f7c08186db0786 0x40958a91196e 0x1ec3e187d7095e 0x1ec3f08285079e) (w 0xed605d86fc80f7 0xa6c1e7cbc5060d 0x258c06b43d98532 0x40c65d886b10ca)) (q (w 0x12bc436899f0612 0x2c5c25a40d790c6 0x35c086810f0d86 0xc24390820f0416) (w 0x267c3278679060e 0x1dbc42c885f0d22 0x35e2db8863095e 0x21ac104862b10b9))) (q (q (w 0x1484293886507aa 0x351443485b701ae 0x12bc412876f0256 0x1bb206bc8630002) (w 0x255407280ed08d6 0x196c1c98ba68413 0x3940768a7b08da 0x2b6a1eac2e712aa)) (q (w 0xa1406b443d8426 0x6203dc07b0fd6 0x6206bc15f194a 0x5ec0bf80870a0a) (w 0xccc138826906c2 0x1a4a223c0f102be 0x128e5448d390b46 0x21ca25ac20b19e1))))) (q (q (q (q (w 0x12b458e45a38be6 0x47608e848e8c57 0x2be20b4c1a102d1 0x117c089463981ca) (w 0x126c251468b88b6 0x1b6e1d2858c8947 0x1b62376c65f00f5 0x1fbc069820b003e)) (q (w 0x16cc4e28cb71802 0x207c52f89551a46 0x1194095888f0f2e 0x200441d87e11abe) (w 0x1c96000807b0dda 0x362a1e8c2f307a1 0x43c600848112fe 0x21e432886790cf6))) (q (q (w 0x235c29384a5177e 0x4ac41d83d1111e 0x439286ed1002 0x1bb620981de87a3) (w 0x1c6c3a684450d89 0xa7c2c884458c26 0x23d424086930ab2 0x194433c867b060e)) (q (w 0x12942938bbf0ca6 0x5a60b483328d8b 0x1ee1e88d0f00f5 0x6221e8ca4f10f1) (w 0xbcc0614189954a 0x258c0c440c38b62 0x32dc143810311a2 0x255407080ed0fb6)))) (q (q (q (w 0x30c46e8285063e 0x20d43fd8867118e 0x22c4441878b0002 0x1ec46f807b0256) (w 0x1ee03d88df0cbe 0x62651080ed197d 0x13d42a78be10d21 0xad415e86c10312)) (q (w 0xce45e8836906d6 0x20b441387670313 0x3262142c4af104a 0x50c55d8287858a) (w 0xa1c056413b8276 0x34140c28a3f037e 0x7d407b808513b2 0x208c4e284470f9e))) (q (q (w 0xa143e38805122a 0x4412876900f6 0x249a142c0011062 0x197440d84870b6a) (w 0x1ce2143c4cb101e 0xf0c2938d3907c6 0xa1c24c84d5102e 0x8e440588111802)) (q (w 0xa1e24c828500f6 0x3942f684f3174d 0x2b3c2c289f901da 0x21a42da838d12aa) (w 0x217c265885d0cba 0xbce24c876f10b2 0x1a4c251859110d5 0x261a1f1c5271512)))))) (q (q (q (q (q (w 0x2a2434983e30b22 0x219469c84878a4e 0x332417984a389aa 0xa1424c807b050e) (w 0xbce6648814850f 0xa1e142828710c6 0xee436089a7145d 0x1adc38a8215042e)) (q (w 0x44c36e86e10dbe 0xb043818b168e2b 0x1d145df836d0cf2 0x24c047852b0362) (w 0x221a38ac9e70e2a 0x1c541bd83810b0a 0x19c0fa82588e2b 0x271422387510e4b))) (q (q (w 0x16d40e087dd05aa 0x8e409587150b4e 0x2aea0e0c20704f6 0x7d43968143132a) (w 0x111c55a873700ce 0x1c563e88845138a 0x1d0621b84350d25 0x3b407281c10e29)) (q (w 0x297c48a82ff01c2 0x132c23d82e70932 0x30041038cb70206 0x1ec000865d0e82) (w 0x28420e0c285050e 0x50c55d83a9058a 0x34040a186108e2b 0x27641f0839f04b6)))) (q (q (q (w 0x1d740fa80850076 0x1f6434c89c5088e 0x6e44d643e180e6 0xf84362873911ea) (w 0xb9c4e880e101da 0x1d0424c8d7d0786 0x33b23a4cc01040e 0x1f6434c83e1138a)) (q (w 0x43a4895487c3 0x70426a8285050e 0x23c42c241c180f6 0x21a42da838d13f2) (w 0xbfc07680e50cba 0x1d263b7885910be 0x1d146328679162d 0x1b840898093011e))) (q (q (w 0x24e36186bd0d6e 0x21723a6c0e51765 0x126417384cb0e92 0xa1403d81c10946) (w 0x1c5439641c18932 0x19c042803b0016 0x6ac30844a383ea 0xf841cf86c510e6)) (q (w 0xec4ec84a30996 0x19c0fa80850cba 0x27142238ceb0ee6 0x300408182070fae) (w 0x22a448a884b196e 0x704431878310f6 0xa1403d8001050e 0x149c21787388383))))) (q (q (q (q (w 0xf8607682fe850f 0x156a217c0ed12a9 0x128e0dc836d0176 0x24c37082150da6) (w 0x2e5431c87450226 0x1d046008cb713ce 0x32bc4034715895e 0xdb43f982c08e5b)) (q (w 0x1d0458b87031396 0x271422383848e07 0x1c0c3e6884100ee 0x1cb4217871509e2) (w 0x14844d28693053e 0x124c664867d0cf2 0x4ac23d83d10922 0x70403d82390002))) (q (q (w 0x32dc0818c0113ce 0x1ca2381c285095e 0x6e41d98729853e 0xa1c47a8d390d26) (w 0x1d044f385270d8a 0xac4508472d895e 0x6ac0b1836d0022 0x13c40a489d90306)) (q (w 0x1c5403381f5010a 0x111c2178ced0eba 0x1a6440b87d9138a 0x1c0c6be81890e5a) (w 0x32dc60087410206 0x409584af13ce 0x10be14281c100f6 0x24c089821515b1)))) (q (q (q (w 0xad456c81128d33 0x1c0e1b48bd1057a 0xed238ac2990769 0x1fce1b6855b0536) (w 0x55a419c52b1a91 0x2ce434880d509ca 0x19f41738cb7065a 0x1cb45f140d5866a)) (q (w 0x1c542ad41578a4e 0x258c42e432d86da 0x12bc10b874910d6 0x3944aa44e585ce) (w 0x216442f83e10126 0x139425782e70ede 0x40c544812b10ca 0x1bcc434409390f2))) (q (q (w 0x21742d3886b0b82 0x1a4c24383e30b22 0x2a2404985271a72 0x216442f807b0472) (w 0x16d44fc4093895e 0x16a450c43e3895e 0xec4ea83a8890f 0x141427743a9810a)) (q (w 0x70404944e582c6 0x3262049c42f050a 0x6fc1b680ad0562 0x35040a4842f8356) (w 0x2c03381f5010a 0x1bce4e2877319d6 0xce438180d305f9 0x1f5c2d986f3102a))))))))) (q (q (q (q (q (q (q (q (w 0x24544258cb70206 0x22a43c1812b05ce 0x16443944703918a 0x300461686930e53) (w 0x21e4362810f0372 0x22a443d87830002 0x24c43187030a4e 0x1c0e03d82850382)) (q (w 0x16cc43186f305e5 0x58c282807685e7 0x1bce081887880ef 0xa140e0807b05e6) (w 0x706049870311de 0x1f5c0e080d51095 0x129443182850256 0x1532049c0930e06))) (q (q (w 0x27143f740d583ea 0x62440f41c18b66 0xa164478797117a 0xa146ab80d50381) (w 0xa1c46b40d58fc2 0xa1e24c84d50786 0x2140fa813b01a9 0x704005806701ee)) (q (w 0x1f8414282871aae 0x356436883b0932 0x7d46a0842f0a99 0x40c03380f7010a) (w 0x355c65b87990382 0x4ee41d82850fc2 0x4ec6be815711ad 0x21b406a84af1076)))) (q (q (q (w 0x2334049807b0002 0x16d45fe40938126 0x4ee138828e81ab 0x1ca20e0c65f0125) (w 0x23d461686930372 0x35f460087410d8a 0xa1629382e713a2 0x235a143c19d0a89)) (q (w 0x126441d8285850a 0x14040c142f3898a 0x52424889a5050e 0x19c0428cb70206) (w 0x3e44e2842d0fde 0x11943f088491a46 0xbcc03d883b14be 0x24e04980010382))) (q (q (w 0x24c41d8acd0509 0x1b52049c1c10002 0x70443642858d86 0x62c54f40938126) (w 0xda41b58299016e 0x7d432e83a88383 0x27145a9801d00ce 0x1f6c40c884f088e)) (q (w 0x30040e08339066a 0x22c403d812b10f2 0x24c41a88670f16 0x14140c141c18002) (w 0xec1cf87f502c6 0x740fa808513b2 0x1cc22389c516a6 0xa1c6648818850f))))) (q (q (q (q (w 0x219c000883500f6 0x24c0e087db0126 0x70619a8a5e80f7 0x441a807b109e) (w 0x1ee32f809310ce 0x2dc14d8b3f153d 0x1ec46f428786d6 0x18ac5a6407b8126)) (q (w 0x132c45380938b76 0x233c46088930f36 0x20f2179c07b11c2 0xafc01043a99522) (w 0x12bc47a82e70e7e 0x1d3c00f865d11ce 0xcd442b89c5088e 0x2304449879b0256))) (q (q (w 0x20f41738d351042 0x297c010c86f0fc6 0xbcc46c84d50786 0x2384000883d119e) (w 0x1bcc4b142f380f6 0x239c2db862b114e 0x2304449879b0cba 0x24c010442d91c2)) (q (w 0xbcc52f842d11b2 0x1e6c46783a911d6 0x238441e88c11126 0x197c000807b1006) (w 0x1dc4ea8c9c8043 0x1d3c0fa808513b2 0x208442b89c5088e 0x297c4378339066a)))) (q (q (q (w 0x1ec000883d0fc6 0x16448740018042 0x1ec00088ec8043 0x2f4468183688003) (w 0x1eec55c88c880b3 0x30fc07287b480f7 0x16242c18025174e 0x1a3a049c5b71592)) (q (w 0x77c33c82f38baa 0x40efc3390126 0x1ed40db855a885b 0x111e1c9840f085f) (w 0x1954209846d085d 0x10b422385850b12 0x432e807b0b6e 0x12f454987b480f7))) (q (q (w 0x10be33d8cf6885b 0x1043c188130ead 0x2e5c4d1807a888f 0x4216842f088e) (w 0x1b0c179872280f7 0x30fc04982eb01d2 0x13cc1ee82ff0b6e 0x202c40d80eb09ea)) (q (w 0x111c19c87a3102a 0x153632e8001085a 0xeec48989f10401 0x234c15884550b86) (w 0x163c39c8bd716e6 0x312c08188a11642 0x1eec67488c91026 0x1b0e4e282390672)))))) (q (q (q (q (q (w 0x20a20efc44703bd 0x16dc0ef86c5882a 0x27bc3d541df8002 0xdfe1bf837b10f6) (w 0x153619c88110a99 0x1b0c3a0842f03bd 0x19742a68c7b1156 0x10b41bf8239064a)) (q (w 0x2cdc37d41df8002 0x2c0402882ff111a 0x6dc0758a2d07ba 0x77c3d38d67108e) (w 0xcd4216844706fe 0x14ac4cf41df8002 0x1ea192c88d0df6 0x2ae4418407b83be))) (q (q (w 0x3b43da41df8f4a 0x2554069890f01ce 0x77c6008cb70946 0x10b44198b9706fe) (w 0x14419282fe87bb 0x6dc51680eb00aa 0x111c3d28831105a 0x28b40288afe864b)) (q (w 0x15363dd8ce9036e 0x13cc2a685b70411 0x8261bf844709ea 0x255415f80e715c9) (w 0x197410487b517ae 0x82c107842d06fe 0xc946008cb70e82 0x10b41bf807b07ba)))) (q (q (q (w 0x175438e407b8002 0x194c104c88d0d1e 0x1f742db8ac905fe 0x14455c84f50cba) (w 0x6dc51680eb027a 0x1ec3cf87d70fa6 0x4216837f088e 0x4f655c87a280f7)) (q (w 0x1eb42fc82710521 0x146428280d70c9a 0x250c3de4291938a 0x7a629381e90f6e) (w 0x29cc0c280850f59 0x6ac0f48556857f 0xf8c07087af057e 0xa444e28b971446))) (q (q (w 0x19741a887bb0f42 0x4f455c834f0002 0x181a09ec3390002 0x103c643432583ee) (w 0x79407380e30b0e 0x19e414b82ff0dda 0x1c541da86530c9e 0x2e5c3f9836d0d1e)) (q (w 0xa5e0db855b1066 0x23221dac6031225 0x26c0408325052e 0x1fdc40a834f126e) (w 0x111c1a8813d0f6a 0x10bc03d833906fe 0x40ef8001085a 0x1e9c55c884a827b))))) (q (q (q (q (w 0x4f60008335027a 0xb9c5cb83e10d31 0x20cc5cb832c83bf 0x18e40ab81de852f) (w 0x128c14b81b70f6a 0x4f41818c01196e 0x10b41bf84471066 0x4f603d83390002)) (q (w 0x1ef43d789430f6d 0x16144ad85b50e72 0x1ebc0f4899e82af 0x1ec4235838d05fe) (w 0xf843a68ba683bf 0x13d40ef81570cae 0x1e843dd87b109e6 0x55e32e80010f4a))) (q (q (w 0x1840478b490169 0xe5435b86c90dba 0xbac176843f13de 0x28b417f81df8cb2) (w 0x7a60db80eb1026 0xf1c2ac8d391651 0x1b7438783990796 0x27bc01186b70d66)) (q (w 0xa5e32c82eb05da 0x204c07581e905fe 0x13d40ab81b7145a 0x7d4035825a82af) (w 0x2e9c2c287ad0b4e 0x39423587af1316 0x13d44aa893d01c2 0xf843d0874109e6)))) (q (q (q (w 0x1e8c3dd89c505ce 0x418183210cba 0x32dc0818c01040e 0x1ae19c815717a6) (w 0x21440abc95503d1 0x1ac3d380eb0cba 0x1b4a035c3350002 0x1a44347852b0c1e)) (q (w 0x13e439a86bf0cf2 0x23144a1889a83d3 0x256c29385b51196 0xc9620a84110d8a) (w 0x2bc192842f03d1 0x22a41a78351126e 0x6142ec81e083d3 0x262c3b98085140a))) (q (q (w 0xc9407082fe864b 0x300465b82070206 0x7a4190883105ce 0x20540db89c50c5e) (w 0x1ac3da87f71a32 0xdfc223813d09e2 0x1ec19c8001085a 0x19740ab87dc80d7)) (q (w 0x1ac3cf87d701d6 0x10b41bf844700f6 0x32fc360406b8002 0x1ee5e88bff16a2) (w 0xd441a789bb057d 0x1e843d18291138a 0x384076807b0312 0x1e9c52f83010f4a))))))) (q (q (q (q (q (q (w 0x1e7c00087b1122a 0x1ed203dc001040a 0xdfc035807b1232 0x1ae000842d088e) (w 0x1ee0008ab90f71 0x13dc09ec4df0d21 0x27bc1ca888d0e66 0xbfc329865916ba)) (q (w 0x236c075878b1106 0x1ee4549807b0cba 0x1ae03588c70002 0x10fc35b86c900c1) (w 0x18632c82eb05da 0x77c04980510411 0xbfc27a8653052e 0x4d44ff89551572))) (q (q (w 0x10b40758b2d036e 0x237c4478797117a 0x233403580010f7e 0x1414668406b80d6) (w 0x17e4138828a80f7 0x276404284068127 0x27143c687f501ae 0x22ac16d8912826b)) (q (w 0x2234231865a82af 0x4bc0118b428313 0x27bc295854f145a 0xbac176899f1626) (w 0xbfc4aa86530cb2 0x3ac3b788591572 0xe54446412f8962 0x1ea4097886683bf)))) (q (q (q (w 0x1ae03588630002 0x4be28c850515ed 0x2bda0f4c7050675 0x2d6c51342098c12) (w 0x16c2dd82428523 0xafe2ff8644852f 0xeaa190c1fb1961 0x119403543258066)) (q (w 0x37a196c68906ca 0x1a3a0ccc15f0332 0x300a1cccae3153a 0x173c5e343cb893a) (w 0x127460643dd80e6 0x173c49c443f88b6 0x53c11388b2888f 0x53408f83c088c7))) (q (q (w 0x12762698073088e 0x2b2258c4c9198d 0x137e2e7897518ba 0x486090815901bd) (w 0x40c08f83cb11ad 0xdac0c68c8882b3 0x143c06b43cb96a2 0x204141454d89fe)) (q (w 0x57c2a6817e8b0f 0x6ce0d681b28a9b 0x35a303c18d153d 0x33a307cc8d010e) (w 0x13f43ea462f80c6 0x1b0e3048b248d33 0x1b5628686090d0d 0x1bb600c8011186d))))) (q (q (q (q (w 0xa42058c03f0161 0xa4633c867b0ca2 0xbf2379cbc10611 0x95237dc0e505da) (w 0xa941fc470380da 0x1066212841887f3 0x1402387c5fb1979 0x15f43be450188ca)) (q (w 0x10b62a5842c8e2b 0x21e2394c0291511 0x19cc50d472d8052 0x1ce60228b108e6b) (w 0x274a21fc673087d 0x19bc69c47498d4e 0x10f62d6843c8cdf 0x358a2d6c6471b71))) (q (q (w 0x2c19046478016 0x1df663d89fc8643 0x12c21c0c381174d 0x192c6de44b189a6) (w 0x111621b84448c97 0x26b22dcc5b90c55 0x19dc39f462b93ce 0xf4601483d08e7f)) (q (w 0x19ba030c03f00c1 0x19d421e466f8936 0x1f4e2da8ace887b 0x33823f9c4ad13f1) (w 0xa41ea481381da 0xda405b860687ab 0x132453a460786d6 0x267c184482981c2)))) (q (q (q (w 0xc220c8c191031e 0x20b60c58b3f0ca6 0x20ce420867d16cd 0x211e46b811f0f7d) (w 0x21e602280430b2d 0x1df2445c4c91955 0x12c4115899d00da 0x145428180d68963)) (q (w 0x330a0ccc1990a2b 0x14c01048bf8c02 0x235630180a88043 0x2f1a38bc6bd0e2d) (w 0x23c62e48069074a 0x52201cc0390705 0x71c61548b39166 0x249e2e789689227))) (q (q (w 0x191249cc41908f1 0x3f40c2493d8c0a 0x259e014806a9287 0x13ba1ccc6710731) (w 0xcca497c497125e 0x35c3aa45e38bc6 0x2f724b4c81d138a 0x129c496497f8a4e)) (q (w 0x86410b8a24894f 0x3062496c3070612 0x262e4528987871a 0x1ed2080c1011831) (w 0x1a241b28001065a 0x2a43e849958cca 0x30642c1838d0bd2 0x1aac4bd499d9836)))))) (q (q (q (q (q (w 0x4c00587ac92f7 0x248c09d8b7e9347 0x58c0ad850f196a 0x1fbc042817b030a) (w 0x73c4e28cfd0a9a 0x357c3cc87e1103e 0xb0438081bc8277 0x252c2e7898a837b)) (q (w 0x1b452c808100fa 0xd3c1a880ad08ae 0x200418d81cf0f32 0x23a405588a48583) (w 0xac416085a90b6a 0x51a160c80106d2 0x23a4452806702b2 0x1534258849d0fde))) (q (q (w 0xb044b889c519fa 0x1f8440081cf0636 0x19944ca813b0f32 0xa1c34741598f7e) (w 0xda43cb88550cfa 0xd940ac8d230e82 0x239433289950a96 0xa1e2e7864282b3)) (q (w 0xdac17d8653167d 0x1e8c19c82c19736 0x1aac3cf8511160e 0x26542a587570f62) (w 0x1902258c1590cca 0x1484349860b1ab6 0x6ac4bc856f09fa 0x1aac1b4836b0562)))) (q (q (q (w 0x11b2380c45109a6 0x2c342f48a7b1862 0x16dc259838d0fa6 0x1aac380899c8f63) (w 0x203a4bccd5f0b6e 0x262e35587d111aa 0x4c08b81731165 0x9c44d981690666)) (q (w 0x1a1c27e87d506a2 0x1f141a786030daa 0x262c269897b1a42 0xd946af87b112f2) (w 0x2a434c41738d56 0x1a6636a80930d0e 0x13c4459caad08e5 0xe343e985e90d0e))) (q (q (w 0x1aac2da84b312f3 0xc6c055849c933b 0x2cfc303819f0ef2 0x3b432982eb133e) (w 0xad418082fb01c2 0x2dc37d87410a96 0x2ae332836906d6 0x2ae05587011315)) (q (w 0x25ec3e189270f89 0x2ac19c898b08a2 0x5644ca8173133a 0x2c1c3c040ab8962) (w 0x5ce35587dd0a22 0x2dd4148882911a5 0xdac0c6818b167e 0x206c25983391736))))) (q (q (q (q (w 0x14444bd8b071142 0x1ff418d87dd039e 0x221c45a86ab02e6 0x56425880ab0f1e) (w 0x2ae33289950a96 0x14445838cc90f45 0x1e943df86ab0f3e 0x19940614159932a)) (q (w 0x4ee09d8d568187 0x1aac4bd87b11055 0x20b405841738f8e 0x8f41b68243041e) (w 0x1d042db86650572 0x1d2c2ba86128163 0x39453d80090cb6 0x25541f08baf0416))) (q (q (w 0x279c06182e71802 0x26540ac813b02e6 0x63633285b70e82 0x202c0cfc6ab11a9) (w 0xe4c2c2449d8f9a 0x19ec183820f0e36 0x634329864f0cf2 0x12743a089e70186)) (q (w 0x4ec2a581730162 0x19944ca85b702b2 0x161407289068187 0xc1c390820b12aa) (w 0x194c32786790cf6 0x2c424e80c30d1e 0x1d0409d817313ce 0x19944ca854b0b6e)))) (q (q (q (w 0x267441540b182b2 0x26543e3883b12f6 0x6f2061c0ab02b2 0x2dc3478b3f0536) (w 0x40c67e897c8277 0x1cc68e872d138a 0x1fba0b9c81f0fc2 0x81c67e854d0e4a)) (q (w 0x171468e8c01138a 0x5cc4528ca711d2 0x73c19c881f05aa 0x265452f88010fc2) (w 0x30c05580b102b2 0xdac4168b9a82e7 0x6364f387410cca 0x30c0dec9950a96))) (q (q (w 0x1f9446a87c2893b 0x28f454f44b18d56 0x2dc09d882d0ca6 0x279c3a0836906d6) (w 0x26542a5849d0cca 0x30e06180ab0162 0x7d44c583af07b9 0xb5436a8699133a)) (q (w 0xcd43e287c90c06 0x2c419c84b10d56 0x26540b980ab02b2 0x32bc59d40b18186) (w 0x1a1c4038afd02c6 0x2c42888b07199a 0x30c19c86ab066a 0x2654344836502e6)))))))) (q (q (q (q (q (w 0x30e47280b18156 0x2c1c40d83390319 0x152c06186ab0a22 0x1f740558837132a) (w 0x2c646680ab8162 0x35840c2854d1add 0x199416040c3938a 0x1e0c45489950a96)) (q (w 0x266c583413b8156 0x14442a5813b102a 0x2ac3eb89950162 0x346406188148277) (w 0x2c4288813b0672 0x2ac3da87d7039e 0x1974055c99506ca 0x118a061c7bf0163))) (q (q (w 0x25d44ac825d022e 0x111c489896b009a 0x172c26988f100e6 0x384445413b8636) (w 0x2cfc5ba829111ae 0x152c54f86070316 0xdac3cb888f117a 0xda415e82b50cca)) (q (w 0xc6c09d88a50966 0x56606180ab132a 0x5660ac81bd1075 0x24fc41d82071801) (w 0x4ee16a80730276 0x20ec18d81bb0fc1 0x56440f813b14be 0x4ee06180ab132a)))) (q (q (q (w 0x20120acc9c50ea9 0xf2c3744173938a 0x1e5c45e89950a96 0x4ee058813b1002) (w 0x2aac0c5c4250649 0x17fc0fb82d50526 0x63640089710b96 0x57c45581d318e5)) (q (w 0x25543f784f11076 0x1e6425b81fb1446 0x22520ddc0eb138a 0x1fbc06b88d709e2) (w 0xe941ce894508e6 0x27142e48aab070e 0x1a445c0873a837b 0x27d40d683670d1e))) (q (q (w 0x6f445285bb00b6 0x3ac5b682910376 0x22f444787970fc2 0x199425b832d0a96) (w 0x6ee32e89711a3a 0x7dc07581bd0fc1 0x25c40dd818d1002 0xcb4232865d1a3a)) (q (w 0x198a0ddc665096e 0x1a1a0dec1bb08ca 0x334c5b9422d845a 0x2fec39942c18bd2) (w 0x2d541ca84f70aea 0x31244f7832b16ba 0x11941bf80eb0d22 0xc960b184dd0256))))) (q (q (q (q (w 0x1aac1b3c60314ad 0x33341928afc8797 0x204428880a90522 0x1aac1e5881b0f8a) (w 0xdfc075854b0cca 0x4c40958465096e 0xcb40de80eb0672 0x6ee0dd8665096e)) (q (w 0x3474690819f12ed 0x199419683650376 0x60c2c3817e8377 0x33a148c163037b) (w 0x6ec102432580e2 0xf2e1c085848377 0xf7643f87871261 0xc92223c66917cd))) (q (q (w 0x22b41ee432592ea 0x113c16d893c87bb 0x11ce29f84e488c7 0x12763f0850f11bd) (w 0x20d2258cbd31075 0x1a7c58344f792aa 0x15363048c9c8a1f 0x18ea2c3cbd31079)) (q (w 0xfa22ffc5fd0b92 0x177c0f2460780e2 0xd7234cca2b0b2a 0x17cc57d46d58336) (w 0x1c0629f892e8dd3 0x5fa392c4550e3d 0x12c239dc183017e 0x11ac1e5474b86a6)))) (q (q (q (w 0x2cca3aac4f509e6 0xce4402474b8e96 0xd9a3c0c20517a6 0x1d2c3c083678d3e) (w 0x9c430c85e68f03 0x1ec65e987c68f0f 0x25da3c0c3530f01 0x8143a5878106ce)) (q (w 0x1d2e0cf88e086cf 0x161e0dd83670b0d 0x7d454089d90a99 0x60403d815f0e9e) (w 0x27144708ad503a6 0x153616987e30102 0x1964030802313dd 0x224c0fb82ff11ce))) (q (q (w 0x28b41da880301d6 0x22ac25b82d3015e 0x200c3f1879d0b0e 0xce4410833510ae) (w 0x6ec102836711da 0x161c455854d036e 0x2084476879d1006 0x81419a88570672)) (w 0x2082011c1bb06ce 0x23b43f183390e96 0x1860dd8367040a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(4,14942159955973048942596),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(16,1582208708279871308746537518120969),(17,46733606584345),(19,16979820644),(20,119),(22,1026937276964839561),(28,887299847174111366),(44,17614238560734473457059873700251541510),(46,9740061028098951421956),(47,9740205143287027277828),(48,52782262919193),(50,35737148137504),(53,9371954912322101698678),(58,756688309946753156),(59,76472638606797828695203973),(60,900812294652502148),(61,9335038892430503157900),(68,995381289220677764),(73,9335110950025614958756),(76,14942214005766452543494),(80,1139539363417579677),(84,1153060608667295901),(85,1026937271796375576),(86,95668115996806),(88,1139527262480637976),(90,436900846807162889),(97,954846692409614360),(102,9445804952208547651729),(106,59380406493244),(107,8043699253277296402579),(110,117659959255191),(116,3837377679278167236613),(119,9371972879435638153289),(125,4320650957624447180485462869581960),(128,31435797930621904481353734),(132,828762947891437715),(136,10256632915856673923090),(137,10256777031044749778962),(138,5638727773255976118991888419274760),(142,8191327264457341788313),(144,824246153520513171),(145,257522056647686170009592332294),(146,1148544361098428481),(147,819742003801809042),(148,963870386419851410),(151,9335106465118758871104),(152,48380189507591),(153,3579064689608527888401),(154,5132004292755456750469421982785632),(155,69823915515782244624121992),(156,56631627522053),(157,7821991491139132686360),(158,572024230804955227),(159,70124191552762045392953493),(171,71333523263800539251712134),(172,69520134489333801914761318),(179,120409074008211),(180,981887534513750162),(183,106115087179830),(185,6899902028320287932460),(196,540388671790952996629501863867461339758596),(197,116561655931021),(198,76170776199380473509027880),(200,572022027553333275),(204,4543787171710048949956116472823955),(207,139103321825437),(217,119686534126683053747281926),(221,69824693149721),(222,66497819940297229514997894),(224,4362559543),(226,869290396399902854),(239,119989614221898740826267654),(244,1783460640904921132),(255,125355869667493),(258,5704744985),(260,76473302901278406086074432),(269,1338772745269375909803418336673796),(270,10847144907794660253730),(271,14462706750640181534754),(272,70124191579785292424700040),(276,15503581353),(278,9445872506193293516820),(281,819750800968704162),(282,1035923583082487970),(283,1035927981531652258),(285,292758717542481928),(288,3837386664484639416328),(305,463903200232390691),(307,139650460008513),(311,6899798442230055862412),(320,65289853292827638014066824),(321,842261651340263558),(322,1825629815405912092242252031639556),(323,9445804936813304217769),(328,66499000594977138003837062),(331,40135395975193),(349,31435650401717404700057617),(351,9445777926760881848493),(352,1139541000805752852),(355,869292046472691846),(357,8560158545546373832840),(377,572024230805086315),(379,4501537032622934810643),(386,3691298838),(390,64079783518344469130117161),(392,7969961783589318647863),(400,1031419433027993733),(402,515043811100873989199422914694),(405,414379549934632985),(406,1008876143438897217),(431,38387748668288316323061833),(432,1144019870683611297),(435,140193437327385),(444,574473094970082794893888233608),(447,116558433812547),(448,250093812170447533423001124868),(449,887298196832829572),(450,109412279795844),(459,207996898847158477818741964804),(460,8560329651542330662967),(464,69218973125754597615673497),(468,1144014369366794281),(469,954875284611965060),(470,1026932878649892996),(471,1026937276964839556),(475,179227241021511),(476,179227241136199),(478,14362935495),(479,15436677319),(480,15436792007),(485,2109620689871418346621655161290756),(487,572022031244517414),(488,972895725535838263),(490,166075077070114352216599731842723371999238),(492,572022027553480751),(493,1049460773398061206),(494,529870376669163829950157144080),(496,5704663045),(497,454916894853079113),(507,14942340130748496445506),(508,100067035119783),(509,923326993851793540),(512,4538430527368699109414),(513,454891052973998115),(514,986377388634980484),(515,1058434982672908420),(517,128657491853447),(520,436900846807654432),(524,125357748953229),(529,1067478470241067140),(534,116558433886297),(535,69826908004443),(540,252561531298705554139634515972),(541,1842007436060737580),(542,495452590638030889),(543,463922444504834121),(545,126455314186407),(546,18445188629502782599727253331441336326),(547,423386749323616326),(548,1513254010118275088),(556,1008921229187940496),(560,4353868500592994476102),(561,1153049061714403473),(568,3726638666391285735444),(569,9408979008708549238941),(571,348488360719830128715675258667707669880977),(575,8560329690579020873893),(579,531485236082286662),(586,8523395679932774949014),(590,138553297838176),(592,414379000178352148),(593,436899747295928337),(595,4685909894469454659609),(600,138550679609369),(602,13958232730961254925734971625667870724),(623,60755311621173496046141574),(626,1139532766213791901),(635,123157516910612),(640,14832853205),(647,140204712886445),(649,15705284821),(650,8154420250116200046739),(654,9298154425228448768153),(655,9445602261633785397393),(664,12885721152),(665,14462814860124271362078),(672,129208187412646),(673,1008928926708973726),(674,1144037465621479582),(675,1144037465621446814),(676,1144036915530088606),(709,138554170384468),(721,9335119974269716103252),(725,486445391383535689),(726,4686026994657910317094),(729,968376734759198867),(732,250093207523070283725272326150),(735,69823915659915026832359586),(748,12550676639),(749,499958389490360388),(753,130307900006554),(763,1058471818326024355),(767,9445804948358646309065),(771,70125372288515545213771921),(775,66498963701488990584733843),(776,9335038892430503157908),(777,1648378493627318318),(778,1648386740300103726),(785,1144045712696983726),(789,2089303614319446410262867207127044),(791,62870636594534725597626501),(796,50583441154067),(803,55617007930405251917725829),(804,1040432130579177622),(805,968382781603176531),(806,1053962173263577112),(823,572010484829167686),(833,14757962780147769360442),(837,10256772556582583205911),(841,8523726942),(842,454910296508039193),(844,10779767806758110685256385341051922884310413131780),(857,14351864145614343290884),(858,14352044320389790793794),(859,14499438098204019703812),(860,235228555994759613458237407236),(861,14647012050793696116740),(862,14794586003383372529668),(863,14794766178158820032578),(864,14610172612439680614406),(865,76473302901278405414985782),(866,57181383401549),(869,3252489),(870,14351918195407746891782),(871,14462598659850004201478),(872,36541956653704932515147708198584287634233619791890),(873,14794640053176776130566),(874,864793395251757217),(875,1315893708236805254329856215789287278739849222),(876,207993875130454222513822023684),(877,8707908163812029923461),(879,3252503),(881,139101106634816),(882,3320801259330159706135),(883,7084387463660657369152),(884,139104127500388),(886,1053962173263970376),(887,455617249196601954610082660485),(888,70124486763723117422633096),(889,118781315506006525321723908),(891,1346637318593495086),(893,5704744979),(894,193133457167108237248782532614),(896,77077138554231571273400472),(897,55617081717386495296479377),(901,3350845),(902,89070240825351),(903,15906676954),(905,3252551),(906,15906676780),(907,1338772741642229448518014897012740),(908,77380661335255885706281094),(909,33551602663466231138893870),(910,14610298737421724516418),(911,9445795929614049476777),(912,468429893161099269),(913,15053020595190753755202),(914,9445795925764081000593),(916,450598),(917,14499618272979467206722),(918,450582),(919,1135036311263821868),(922,463926292795432998),(923,900808995714924616),(924,3763460089245669244944),(925,990878240020267153),(926,774708206148550700),(927,1764762774113129236898307928883204),(928,1040463),(930,436899747295649815),(932,1148524020200898694),(934,48384216432659),(935,1144003375592931454),(936,1026909785281298532),(937,89070912028804),(938,17282012708762353449429908762405158916),(942,963859390498111574),(950,7342335617775384059989),(953,954852191243370580),(955,126456052408487),(958,842274297670320272),(962,864780198695960640),(963,1148547663123669165),(982,729666712316706840),(984,100066027806745),(985,756693258285949060),(999,819744202422255670),(1001,59380406591561),(1002,128657491853468),(1015,138549337931908),(1017,3837377684226439815241),(1018,1053965472738410592),(1030,8043573144790947397772),(1033,118780356374410377707036678),(1046,572022027553349663),(1047,69823915520289693616095378),(1049,837769594772832323),(1057,837758600931737658),(1059,1135007721545449496),(1060,138551351410749),(1069,7969822186296669536391),(1072,468429892422901837),(1081,1053962173800874068),(1082,1035933479626268736),(1083,65894279507321682803384404),(1084,531481937547378695),(1086,4501537034272000925731),(1088,11602029752402043787644045980056605914803732529156),(1090,4501537037571811065906),(1092,869295344202227846),(1094,1787965339372404740),(1096,7416383839136856023180),(1100,106115422617734),(1109,102816619298950),(1111,140200685731974),(1113,3837377681477392310340),(1115,139100435546166),(1117,106114751643782),(1119,1139541012483850294),(1121,828762947555868816),(1143,123159665344601),(1145,423386749323370518),(1146,436897548205482015),(1147,1153061707239194696),(1148,495453140528062505),(1149,52594619603403980974112900),(1150,8523224525002375504008),(1151,8707705472689860993164),(1152,9445602257235738886297),(1153,986398279959380026),(1154,2150158270771006118228631549427716),(1156,534845713462633787400282103858),(1157,4026982420),(1158,491579),(1159,1582191373794258791636246970105860),(1160,59380540940329),(1162,532539),(1163,1148527868423766081),(1164,53330676514841),(1165,71335257271255916770336908),(1166,4027015188),(1167,8560118005452541993105),(1168,56628540227625),(1169,97318390186118),(1170,140200283078790),(1172,140200014643334),(1173,35667370430758769427669033),(1174,2393579372455478598790872412848132),(1176,2150158270771006118235229424582662),(1177,9445804950007913652393),(1178,9445804952208547520681),(1179,954858789118541908),(1180,68916889258320926084333709),(1181,58337054131054968682258568),(1184,97318120980524),(1185,8117526747124300087429),(1186,47834460618772),(1187,68010047216041584393093256),(1188,574473094970082794893887996036),(1189,574473093789329028645026594948),(1190,869292046204256390),(1191,11879587974),(1192,106115154182278),(1193,77378373727311667429376134),(1194,450580),(1195,50583374045204),(1196,574469467638996418572978274436),(1197,6913040452),(1198,828762948092846230),(1199,1026926275069509696),(1200,1153027619828400287),(1201,1040450275608436886),(1202,4686022498754931056681),(1203,1144037464883069055),(1204,569518312055557765267955957804),(1205,70126146975197199200444552),(1206,1135026417404420182),(1207,1031425481348817032),(1208,138550008356925),(1209,8560118009301034098824),(1210,97318121750662),(1211,102266124640317),(1212,77380586976267456704323657),(1213,1139534414273028249),(1215,572010484828921881),(1216,9408979015304679530630),(1217,837769597792264246),(1218,1153027618821636249),(1219,468429892288585788),(1220,9445872507302469804233),(1222,1040453574143320214),(1223,8560118009301436801160),(1224,869290396399935622),(1225,1026913080929976360),(1227,69822948237334),(1228,725165861937872960),(1231,8523595827),(1232,3837319124235667931153),(1233,89070643503128),(1234,139653010940059),(1236,9445602261084029558918),(1237,1724168240717330734747493656076294),(1240,869295345276100742),(1241,905319193217540233),(1242,8560248627436069265541),(1243,1044962120432017577),(1244,797232802361991302),(1246,1013430327178879174),(1247,129208187412678),(1248,9445872507302671352016),(1249,1148557008972873936),(1250,102815948365981),(1251,131403183644834),(1252,463910897484898312),(1254,468430989786742825),(1258,923333042709495965),(1259,968375087236694169),(1261,483373),(1262,67627213717605),(1263,119859250946199),(1264,141304223744096),(1265,47832447107097),(1266,531457195314110505),(1267,450567),(1268,9445795942808658911401),(1269,77380587431181601234690196),(1270,5704663065),(1272,8560226109437932511365),(1273,3246955742287815188500),(1275,3726656682439263985684),(1277,3837377679278167588884),(1280,91816200634409),(1281,972895730301067417),(1283,414379550068875332),(1285,968375087236694163),(1287,32644834507276465109377092),(1290,1004422576154566802),(1294,47832447205401),(1296,414379549934452756),(1297,50583441154068),(1300,1071984270166909129),(1301,255045572327589054522597621764),(1303,31435650374687562276151304),(1304,4362559508),(1305,140203303690438),(1306,129208120172745),(1307,995403825450491986),(1308,70125113957525223174881433),(1309,87045795246994351309627408),(1311,8117346601489669456017),(1312,77378373740823015798841478),(1313,140203236335782),(1315,1040434329870999715),(1316,6899875012220888047756),(1317,7248601189),(1320,837765198806908986),(1322,4353827965997123420182),(1323,1153060608666148889),(1324,62870636635070971071570060),(1325,65289927187904618030112904),(1326,65289927250954462520598674),(1327,491575),(1328,109962438172777),(1329,633895425966095133300089233584),(1330,65288783381671362860032133),(1332,3800470659438259544099),(1333,8560284664479895593158),(1335,995415928669397190),(1336,131400163344502),(1337,463042169349179571497212215443),(1339,1044961022464073892),(1340,8707903660212067082409),(1341,468429892288667669),(1342,87421510385811),(1343,50583374045252),(1344,8707655931444424056965),(1345,9445881512850846253229),(1346,9445881510651353235601),(1347,1013420427010170904),(1351,1013430875927879833),(1352,6912663593),(1355,7969714099905477402633),(1356,139650460467345),(1357,1044961020786090153),(1360,193137990638882247014325813254),(1361,3615809563917187096611),(1362,123158724812885),(1363,7969885235041178214486),(1364,292183169190877664491053064261),(1367,15369666644),(1368,77378373718300619548393624),(1369,46733271162905),(1371,12885590080),(1372,6174711833),(1374,8191327264457341984921),(1375,9445881513400602067119),(1376,995408229403304106),(1377,300845505733192607123278528083850012336273),(1378,122604070322294),(1379,468429892288544793),(1380,59380608049172),(1381,59380608049203),(1384,8523427179288354660498),(1385,140203303690406),(1390,1139532215987470420),(1391,1026943871617933408),(1392,140204645507126),(1393,69822948237350),(1396,1053962173263740972),(1397,2576059158259343650326785458044932),(1398,139102986444973),(1399,2150098839976533167854894152990724),(1400,2251510887994791519974630409420804),(1403,1053962173263904832),(1405,1139541013557887076),(1408,3579064689608527872017),(1409,2576128492272046993798200480104454),(1410,140754468700269),(1411,140754468700333),(1412,14765744287),(1413,3837377679278167629844),(1414,3726638666390681493524),(1415,463926291654434857),(1417,69827176439895),(1418,2576128492272047016320048250077190),(1425,1148518521636069520),(1426,1053962173263822902),(1427,680091923922452488),(1430,436899197540278292),(1431,954852741401976978),(1432,1053962173263708200),(1434,302093036734689096263195189269),(1436,572022030372134943),(1437,999920078253678749),(1439,572024230804463647),(1440,572022027821768727),(1442,1278036),(1443,5704736793),(1445,427891998285537300),(1446,139654956302436),(1447,141304223744064),(1449,8264871014483444801632),(1450,32040076422540174180368404),(1452,10883876259756947587076),(1454,396363501956341780),(1455,11274977320),(1456,11601985134576597347284628698306083625461891514372),(1457,48380659310599),(1459,819722210310119483),(1460,468414496172720153),(1461,129208119943341),(1464,46733203972121),(1465,139104126533676),(1466,51682885672982),(1467,1139541012483932224),(1468,468399103009759240),(1469,486445941139349529),(1470,140754468700365),(1471,138554170360012),(1473,102265050898452),(1474,138550948593749),(1475,138552693702808),(1476,468400752277266437),(1477,2393517471826331020040672383205380),(1478,468404601037856803),(1479,59380608049187),(1480,100063477383175),(1481,4501271293853754974231),(1482,50583441154115),(1484,116561655046169),(1486,549471593823551514),(1487,3837377679278167195653),(1488,1153052362330144913),(1489,1071983718397567139),(1492,140754603040990),(1493,292185285143085369019565654038),(1496,58830852235309),(1498,140203236450505),(1501,572024230268117079),(1502,633902373489015165746366111814),(1504,14499438109751106387972),(1509,534852968530387127012348936201),(1510,128654404575399),(1511,14757782585029880373266),(1512,53330676514847),(1513,5704704025),(1514,9445602261633785372817),(1515,53330676416537),(1516,4685909894469522219088),(1517,35667370430758769427931209),(1519,572022031244836955),(1520,2576170576490284032236265043787782),(1522,1148535565005275201),(1524,7969961822626277163157),(1525,140203236311206),(1526,1067461420562292834),(1527,4353931559784541732914),(1531,56221544649715656311455884),(1532,468429892288585753),(1534,59380608049212),(1535,436884902009708561),(1538,1582191373794627758048966672064521),(1539,4381532824272802590414346522083366),(1540,139650460008493),(1541,9445804952208480247977),(1542,35667112131297494145056841),(1543,140754603008159),(1544,905318643394617489),(1545,140203236565190),(1546,9335106465118356217914),(1547,9445602257235738861721),(1548,57181383196732),(1550,51989713908682455394680964),(1551,999917329072070854),(1552,4353900032388126613551),(1553,572024230268092503),(1556,8523220017553987543176),(1557,65288746528717261757423752),(1559,468429892288585748),(1560,140754468831325),(1561,140754467790941),(1562,968391031162069145),(1564,1423172670513889324),(1565,486444290798067732),(1566,3355648019),(1567,204819),(1568,1058442681066487971),(1569,999920078253367443),(1570,140203236335814),(1574,9335124485565656342697),(1575,8560118005452542083217),(1576,125355601207443),(1577,4362559520),(1578,76775054668776904028569750),(1580,1040432681274597526),(1581,129208120033446),(1583,70125113957525223174865049),(1584,1144045712898310318),(1585,9445881513402145833161),(1587,8633945524040033935514),(1589,70126146975193350909526149),(1590,269896318663066720822047588356),(1591,69827176489007),(1592,138550008324155),(1594,5704744965),(1595,55616823408919120069165201),(1596,70124486732196270763475077),(1598,9445881514501187780822),(1599,5903665253400882323589),(1600,1139539363417530501),(1601,118210788843670),(1602,101167352037535),(1605,31435650374687562141933576),(1608,999917328065290387),(1609,1153060608667132061),(1610,8153915797474005032980),(1611,8117553783565471350924),(1613,66498447125092136012382340),(1614,1144042962843959422),(1615,468429893161000965),(1616,9371846778646071795783),(1618,129205167038618),(1619,56631627522121),(1621,7969961814929762885780),(1622,1144036915731415198),(1625,7895778485578060464195),(1626,15906586797),(1632,77380034168466581625315493),(1634,13540261456164526620678),(1636,4362526765),(1637,102266795687990),(1638,140754468823260),(1639,69823015378970),(1641,59380406231060),(1642,31435650374687562276347921),(1643,1134990675491168304),(1644,5838921753),(1646,71334482607099957166186636),(1647,53199119402182096639008866),(1650,1135017064038834245),(1651,1026937274548166740),(1652,1026937273474383893),(1657,1139537164663234662),(1658,125357748199465),(1660,15905644645),(1661,1053968771273293926),(1662,1134996177076560021),(1663,8634058123378244501636),(1664,1053962173935091798),(1666,9335106465118087782454),(1667,572013781484757033),(1669,15436783718),(1670,102265050898493),(1672,12953501750),(1673,15436791927),(1674,69822255308815611099938950),(1675,954865381221605437),(1676,954868686601748541),(1677,6862918458832794951741),(1678,138550947881021),(1679,1053967671761666148),(1680,105565599793213),(1681,138551351525437),(1682,783714856385847430),(1683,4381532844222661455497714086346886),(1687,9445795942808658911377),(1688,460565986559529553624057397393),(1689,1143998427992055934),(1690,4362485805),(1691,4685936918816065511497),(1694,15369683030),(1697,127006882062505),(1699,4362444820),(1701,828762948629766310),(1707,16912957505),(1709,139104127500332),(1711,4362444841),(1712,729669461565677652),(1715,116560715481153),(1718,139654956302420),(1735,572010484829167638),(1736,76473192175779617627676768),(1742,76776124651994073097543806),(1743,531476438982516743),(1744,900805694293991495),(1749,69826907979835),(1751,55616233081580814252646460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475657 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6f432e80350401 0x55c55c88ff09e2 0x1845eb82b10582 0x2f4c41e88ab0102) (w 0x215c4e280230472 0xce419a87e31042 0x1e7410288ed01d6 0x95a011c1bb06ce)) (q (w 0x140c64b406183e2 0xb0601188cc8377 0xd9e21b8cc50c29 0x19a41d985af0b2d) (w 0x7640e28000876b 0x15360c9872c8a07 0x28ca2c3c04910b5 0x1d543f945978b8a))) (q (q (w 0x16d44fd80e501da 0xafa256c38d095a 0x3d40cc42bf8b96 0x120408787388333) (w 0x43421c44838906 0x127c22d8b750902 0x4341db84848873 0x14b438e89050e26)) (q (w 0x121624f845b0872 0x30e061865f0f7d 0x21ba296c4550c85 0x17e4104461592ce) (w 0x196633e868e8413 0x1ca2104c2091011 0xe6c67f4669840e 0x75c44c439b8746)))) (q (q (q (w 0x46424943a386ee 0xba433e865a8233 0x3844aa47398052 0xcc21283ae8e97) (w 0x1e062768a14884b 0x236dc5cd0db5 0xa424689bd0a7e 0x257407d814c8fe7)) (q (w 0x131418d811f186a 0x171c12d40fb80e6 0x127c223414d80e6 0x170c30b863c84b7) (w 0x156c05d82429023 0xa5a0dac1b500aa 0x67c3ef482984fe 0x17c42fe801090b7))) (q (q (w 0x21fe04289428bfb 0x992443c16312d1 0x2c8a37bc20b0dee 0x222e18d811718ee) (w 0xc6c11187031645 0x22564d883768e07 0xf92015c02b019d 0x232a456c3e9028a)) (q (w 0x197447148d59a16 0x49441c48f191d2 0x1aa092c8eb14be 0xa409286891a16) (w 0x33ea035c3650a96 0x143c28285190f0e 0x197c465832d11d6 0x1f7c429881d0c06))))) (q (q (q (q (w 0xa447483350672 0x622035c54b00d6 0x88c03041258052 0x6260338c6a80c3) (w 0x173c3218c610e49 0x26a23c3c455013e 0x1ac43587df0f2a 0x241e35688e891ff)) (q (w 0x23fe035886b11fe 0x244e035890710d5 0x23fe47f8a5f1071 0x232a493c31d0745) (w 0x22e43c98d0b095a 0x2ae4465492f91e2 0x2c1c3de84f10a2e 0x1f7c474881d182e))) (q (q (w 0x244c47f82df066e 0x226247fc06b10d6 0x24bc45183430f0e 0x244c16f88ff10a6) (w 0x23fe3ca806b10d6 0xe8c489c2e31131 0x226417184768747 0x184467d8ccd0be6)) (q (w 0x20e44aa80e113d6 0x73447483a30632 0x1ac43587df0f2a 0x11de19e83228747) (w 0xb8c0e8893d86ee 0x1e5447f83a31132 0xe8e035886b0fbe 0x2262489c91306ed)))) (q (q (q (w 0x228a49fc91303a2 0x23aa1d1c3a3125e 0xe4c2e988af16c2 0x1ef42368cfb1822) (w 0x1d5453d85050a32 0xf8458380eb01ca 0xbec19b881d05fe 0x232c25684af1146)) (q (w 0x22e43ca87930cbe 0xba4035886b0052 0x23c42db83a310a6 0x1f7c47488ff0ffe) (w 0x1ae035886b120e 0x56607880f702b1 0x97a1d1c4cb14b5 0xe823c9c073063a))) (q (q (w 0x1b459143a189a2 0x23c60ea83769173 0x23c242dc85b1039 0x214c4ed881d05b2) (w 0x23743588795127e 0x8c43587df00d6 0x23c63de8d0b1196 0x23fe5118c331591)) (q (w 0x33cc46e49078b6e 0x17a4669492f80d6 0x20e418b86870ffe 0x3ac47888e312aa) (w 0x1ef4011886b0d5e 0x1974497806b11ba 0x23723dec8d511d2 0x214c4ed806b10b6)))))) (q (q (q (q (q (w 0x238c3e988a28fff 0x1ac46e85fb12f6 0x237405485e90f7a 0x23ac35087df00d6) (w 0x232c3de812b0276 0x197c03588dd0672 0x21c04288868153 0x14440ac818502fe)) (q (w 0x1ef403588dd039e 0x1ffc05487df103a 0x1f4c47140a991d2 0x23a4343865d0bd2) (w 0x56454788a282b3 0x1abc497865f1196 0x23743de80a910d6 0x1e02035c8e900d6))) (q (q (w 0x6c13c40a981b6 0x2c009875281b7 0x8c0584159802a 0x4c3dec77304f3) (w 0xa023efc0150016 0x1f7c2678753039e 0x1e1433280470002 0x54009800b067a)) (q (w 0xa0602483530f3a 0x268c011865f126d 0x2c19e87850502 0x29405180150026) (w 0x4ea140c7990136 0xa04528413b8046 0x1da405280a30136 0x1ffe30c840a8503)))) (q (q (q (w 0x1e4240ec65f0f31 0x245414048398cba 0x5400580130f0a 0x216e486828090a7) (w 0x268a435c51715d9 0x21ac3b9831913da 0xc5400a80130016 0x216c19b873d0ea6)) (q (w 0x5400580490026 0xba43cc87690096 0x522140c28110a6 0x1dc40ed87698e96) (w 0x123c29d879d0fbe 0x12dc3c4878d0eb2 0x197c3b9849f095e 0x5400580490026))) (q (q (w 0x1264140804d008e 0x2a9c2ab478d8f32 0x1e34026804912ae 0x1f7e3a582808f3b) (w 0x242c19c850f0e79 0xa0400a80130016 0x169c4a4877a90a7 0xf43c883cb095a)) (q (w 0x39402680470efe 0x4c005877301da 0x214c235865d002a 0x1e640e687850002) (w 0x13c427a84f30ea6 0x20743b9801d0cd6 0xa0400a80130016 0xce45f780588797))))) (q (q (q (q (w 0x1ac3b28a2b0b26 0x1e442e58c131536 0x1dec1c683c9078a 0x148c1c3840f07ce) (w 0x418f845b14fe 0x123c0e687890f0a 0x3b429084410ea6 0x18e43ce85570ab6)) (q (w 0x6ac3ef85870796 0x1dd43bf803d0092 0x19ac181804d008e 0x20743b982e7003a) (w 0xa0400a80130016 0x1f7c0a440598f1a 0x166023804900b2 0xa021e4c5b71071))) (q (q (w 0x207449b43cb92aa 0x28c04d80eb0b0f 0xf2e4d183cb014a 0x128202cc01500b2) (w 0x39c17f44a181d6 0x214e32e87988f3b 0x36aa1e5c0150795 0x1a0c1ea485b8a4e)) (q (w 0xf429385230d7e 0xf5614087750efe 0x2a8448782b30479 0x2dd42ab82bb021e) (w 0x2ec4430875507aa 0x3b4072865d0f22 0x1d841e489db12aa 0xf40248147063a)))) (q (q (q (w 0x7402387750efe 0x7341b287730256 0x4c00a87530796 0xa043c6881d0016) (w 0xaee140874b0eca 0xf5602580471275 0x8f411f80b300bd 0xf436586bb0416)) (q (w 0x8fa341c2810eea 0x1e52059c23d0166 0xa040268213188a 0xcec42d874f0e52) (w 0x255407286830e0a 0xf543b083c914be 0xf2c095801d07c2 0x4c00a83650ee6))) (q (q (w 0x11ec26a83c30016 0x19ac173881d00b2 0xaee15d827b0502 0x51c18e865d0401) (w 0x12415d895501c2 0x1d4c0e68281008e 0xf2c0058013002a 0x1243a581468577)) (q (w 0xf2c14081cd008e 0x1d842dc88388793 0xf400e83c9063a 0x20743b987750efe) (w 0x1dec00a80130016 0x1e241e580590996 0x4c00a87530576 0xc0c18f42bb8016))))))) (q (q (q (q (q (q (w 0x10743ff43c98502 0x180c34f86450c7a 0xce4308873d0a1e 0x94417382fb1a36) (w 0x1e1400083c9049a 0x19ac00a800b0026 0x11c02481470502 0x24c1ae424d8796)) (q (w 0x275416a85050816 0xc0c05280a30a1e 0xa0433580010502 0x1d92126c3cb049a) (w 0x1e14173824d1a6a 0xa0400a800b0026 0x11c0248147063e 0x93614083030796))) (q (q (w 0x12c5488beb0f29 0x43b08281009a 0x1361e582810cd6 0x1d5425187450df9) (w 0x25543c880ed01ca 0x95412e81f70b4e 0x1ca41b682990562 0x9ec02682390e5a)) (q (w 0x12c023877f007a 0x1e343c2881d0ee6 0x540058013003a 0x9340a181ab0502) (w 0x1d9201ec0590796 0x1e143a9803d1992 0xaec00a800b0026 0xf63cc87df0502)))) (q (q (q (w 0x11c02484c9128d 0x1360cf873c8097 0x90c48780bb07a5 0x214c3c883e1071a) (w 0x1ca4086810f0042 0xb9c3ba877f0e5a 0x1e243bd82810f1a 0xc7453087610096)) (q (w 0x11c0248759028e 0xf4543877103aa 0xa043a5828117a6 0x294051809b0b0e) (w 0x5400580130ea6 0x1e6419c804c808f 0x297c00a800b0026 0xa04023803d02b2))) (q (q (w 0x4e2f8863a8017 0x1aa00ac5bd00d5 0x163c1df403d91fa 0x1262c78622808f) (w 0x1aa025c58f0781 0x166c035404d8c36 0x26e2d0806a80b3 0x1aa051c59d00d5)) (q (w 0x169403540a58b3e 0x50e2c782368177 0x1dda0acc58f0469 0x170c035419f8b1e) (w 0x8de2c785d0846b 0x1aa126c5c700d5 0x171403542518b82 0x8ae115806a8503))))) (q (q (q (q (w 0x1aa15dc61700d5 0x187403543bf8c42 0xeee1dd806a8783 0x1aa117c22f00d5) (w 0x16640354225844a 0x8c6118806a8793 0x1aa1e5c96300d5 0x28cc03543d59486)) (q (w 0x161e4db806a8817 0x1aa2ccca7900d5 0x2e8c03542298452 0x16764c0806a8b37) (w 0x1aa2cfcc0f00d5 0x28d403545418a82 0x16962df806a8b43 0x1aa2deca2900d5))) (q (q (w 0x2b4403545bf8e32 0x170e62d806a8b83 0x1aa2e2ca4700d5 0x2dac03545c7931a) (w 0x185e417806a8ba3 0x110a24ac49500d5 0x192403544438b1e 0x18762c788748c37)) (q (w 0x1aa310cbb500d5 0x3454035462398c6 0x1a0e605806a8c93 0x344a35fca8500d5) (w 0x316403546cb8b1e 0x11fe23f806a8e33 0x1aa09bc13700d5 0x26fc035474b9a86)))) (q (q (q (w 0x1d86614806a8eb3 0x1aa1ccc39900d5 0x534035476595a6 0x165e2cb806a829b) (w 0x1e1a035c81100d5 0x197c3b9458f8b1e 0x1dd652e84928ee3 0x181e2e784550c0d)) (q (w 0x280c08f84c918a9 0x1fbc01187708eef 0x1dee32f87bc8ee3 0x1dfe2958b3f0aad) (w 0x1f1a3c3cd111049 0x33720b9c82302e6 0xa8411943a7874e 0x1e3600588fa8f13))) (q (q (w 0x2262056c00b0159 0x2c45547918016 0x1e6600588ae8f2b 0x22ea141c00b0505) (w 0x2c49147bd8016 0x1ffe00589248fbf 0x253a408c00b1251 0x2c4a8481d8016)) (q (w 0xfee00583fa905f 0x2562203c00b080d 0x2c20248398016 0xe0e0058382880b) (w 0x254a163c00b058d 0x2c4ba48538016 0x1676005859c90b7 0x16fa430c00b1321)))))) (q (q (q (q (q (w 0x2c4d445bf8016 0x21d600589b890d7 0x25323a4c00b0e91 0x2c52048878016) (w 0x222600588889133 0x349a324c00b0c91 0x2c0e248a38016 0x22ae00589b0838b)) (q (w 0x137a0abc00b02ad 0x2c19244df8016 0x6f600581bc864b 0x349201cc00b0071) (w 0x2c1cd48af8016 0xa4600582908737 0x249a281c00b0a05 0x2c48948bb8016))) (q (q (w 0x2356005893e9197 0x5a2005c00b1129 0x5a600b826d138a 0x28ba16ec2dd14b1) (w 0x3b41c0489580ae 0x42c4cb474d8e9a 0x22bc04e8d3091bb 0x238e44583591646)) (q (w 0xa446f832d13c1 0x1ab443348e9918e 0x25e2474c8df11d2 0x1aa475c89f154a) (w 0x1e4441a82e31522 0xd944cc88cb0632 0x1a1c28287f50f72 0xb6403548f19926)))) (q (q (q (w 0x276c39c88190ae6 0x1fd453d88f1109e 0x1a1c27885051446 0x137448248f19926) (w 0x941c9857501ca 0x16242c18ac90fea 0x17a42f98601171e 0x220c45887db11e2)) (q (w 0x1a1a3c5c8eb0f16 0x256c2f485a11b22 0x38423489eb0b12 0x236c11c8adf11d6) (w 0xba419e884e88d3 0x255417f88351107 0x22c423487da9163 0x2384463878b11de))) (q (q (w 0x1ee432e8adf11b6 0xb8c41744698472 0x22c618c878b86ee 0x167454883491069) (w 0x197446d8adf11d6 0x231c46f823908d2 0x305c3ed446991d2 0x1b441748eb85be)) (q (w 0x22c644488b091df 0x1ee423488eb0ff5 0x2f34199446991d2 0x6960d2812691d7) (w 0xf418a804f164d 0x220c17f48f18456 0x13dc23488c701d6 0x11a6463846901d6))))) (q (q (q (q (w 0x1ffc151881106b9 0x1a7431e8ba10352 0x20d41a9884e8547 0x23844aa8a3109ef) (w 0xa42348867065a 0x24544334835918e 0x9cc63f801c9107 0x31f42f385b30662)) (q (w 0x23ee3ff86190396 0x1a1c28285190fea 0xcb447080230f72 0x2ff247ec02910ce) (w 0x17a430188190672 0x219c46d8adf11fa 0x213c32e8239118e 0x20d407087db1106))) (q (q (w 0x20d646f88e908d2 0x220e4ed86031031 0x18243fa86850521 0x1ffa148c8df0bf2) (w 0x33343fa81630e76 0x220c42786010d0a 0xcb447088df11d2 0x384014846910ce)) (q (w 0xa8a441c8c70fb6 0x13da151c04d0502 0x206419c891514be 0xa4433832d11c2) (w 0xa9c1ae48fd918e 0x23ec2f381a911c6 0x72471c6191752 0x238c3fa401d83ea)))) (q (q (q (w 0x23f434385050a32 0x23a407087db1106 0x238401187b911be 0xa42348867065a) (w 0x1fd641a87fb118e 0x14642d9801d0269 0x13da00ec9c50a0a 0x238417e82e705d2)) (q (w 0x231c0148867065a 0x213c00e8818826b 0x4d419a83390fb6 0x1a1c278895711a2) (w 0x231c43380230f72 0x27145a98290803b 0xce43ed884f1032 0x219c01187b9066a))) (q (q (w 0x1fec3fa801d118e 0x237c4748469106a 0x1ffc42d86be826b 0x1f4c2d4889f0b3e) (w 0x236c4ed884f17fa 0x238430185fb1032 0x17a44638029065a 0x1fec3fa801d026a)) (q (w 0x23a42348867106a 0x7646f865f11be 0x4d607d80471869 0x265c10e810516b1) (w 0x7140a7429195c6 0x17cc15d863c865b 0x11a614086ad05be 0xf2a27bc2bb0bcd)))))))) (q (q (q (q (q (q (q (w 0xa0405243cb8986 0x1ee6026869c8d7f 0x28e208cc3bb0231 0x1ef42df47db863a) (w 0x1e622dfc34b0b3e 0x5323fac74903ae 0x173c62f414d844a 0x1cec141817e8ff7)) (q (w 0xf6477803c8507 0xb1616982c50159 0x2c3a39dc60b0879 0xb0a1e3c9c9078e) (w 0x6ce05b86ff0366 0x1f02161c605074d 0xe9e01480010186 0x8c6b6865f12cd))) (q (q (w 0x17d414746ff874e 0x60c0ad81e10192 0x9c407e808510fe 0x335c3278c208193) (w 0x2c543978c6f0b5e 0x314c42a888f0052 0x33e41dd48198ba6 0xac424688a5051e)) (q (w 0x155c66b88d71032 0x11d44d284a70ab6 0x9c40648ca509e2 0x27143b8808516c6) (w 0x6dc62988550332 0x239440f801d097a 0xa400088ed0cc2 0x1bfc1d38023119a)))) (q (q (q (w 0x78406582c28193 0x144c5bf887f0bb2 0x21407e81bb0192 0x207c4e281990ee2) (w 0x314c42a8023119a 0xa400083a7036e 0x2462000c6ff003a 0xe9c00080c98672)) (q (w 0x197c3f04001803a 0x43f1800112ce 0x21b432f86148003 0x10dc2c940018002) (w 0x197445e41998866 0xb0e2548c0c83c3 0x6621d3c2df0fb5 0xa40f088b50b52))) (q (q (w 0x15cc0f088b48333 0x197c45e41998332 0x22a20f0c4b31152 0xf341c684378cbe) (w 0x10c432e88b50b6a 0x7860f088bd0866 0x2aa218c3bb0135 0xb7c45d44758cbe)) (q (w 0x237fc6ad0c2b 0x2702000c69f0d56 0x133400e47db8576 0x1abe357801c899b) (w 0x720eac1d50039 0x1a8400e46a98d52 0x1aae355801c8d43 0x72284c5090039))))) (q (q (q (q (w 0x159400e44cf899e 0x1ac6358801c8acb 0x722aec55d0039 0x74c00e45118a22) (w 0x73e0e7801c83a7 0x72285c50b0039 0x143400e46a58d4a 0x141e283801c8a1b)) (q (w 0x72226c44d0039 0x14dc00e453b8a76 0x14e629c801c8a6f 0x7229ec53d0039) (w 0x114400e455f8abe 0x114e229801c88a3 0x7222bc4570039 0x158c00e45678ace))) (q (q (w 0x134e269801c8ac7 0x72263c4c70039 0x130400e44c98992 0x15862b0801c8983) (w 0x720edc1db0039 0x13f400e44fb89f6 0x13fe27f801c89fb 0x7229ac5350039)) (q (w 0x71c00e41c98392 0x70e0e1801c838f 0x720eec1dd0039 0x15c400e41d983b2) (w 0x15a62b4801c8ae3 0x722b5c56b0039 0x15bc00e456d8ada 0x151e2a58546803b)))) (q (q (q (w 0x15122a1c54b0a85 0x152c22c45458a96 0x146e2a5851a88b3 0x136a26bc54b09ad) (w 0x152c26a44db8a96 0x6356800089ab 0x2a6a2a5c50915b9 0x27c281456f8b96)) (q (w 0x17fe22585fe8a07 0x36aa005c3170015 0x19c432c48198ce2 0xb760eb82dc8cb3) (w 0xe9a08cc4cb0231 0x27419243a78b9e 0x12ee25d8894864b 0x64201ec31d0079))) (q (q (w 0x10c10d41918ce2 0xb0e33982c28437 0x12b22dcc1e10b71 0x19dc24144ad83c2) (w 0xd7e336835e8907 0x24b2188c6710621 0x19dc21c48358cea 0x1e00386988873)) (q (w 0x1a6626981db0ae1 0x1ef4427c3c10c85 0x6740ee8867815a 0x2302441c5690ae2) (w 0x1a723a0c59d0e82 0x10cc12d48958a76 0x106c008425b886a 0x9e220dc3ed07d6)))))) (q (q (q (q (q (w 0x14ec55e427988ca 0xf7431088c08867 0x2541f883f304b6 0x10dc1fa8091012e) (w 0x10dc23280230162 0x225a048c74110be 0x1912048c09103c2 0x664048409588a2)) (q (w 0x25e28686868123 0x2c62b580cb0ad1 0x22f20ccc3bb183d 0x115c3cc40918122) (w 0x16841cd83e483c3 0x114426685350776 0xeec26383e484b7 0x114c0ee801c8737))) (q (q (w 0x1e8c011880887bb 0x59c2f1801887e3 0x5c4017842b01fe 0xf9e22983e682e3) (w 0x1dea1f9cc930fad 0x2bdc00c801b0022 0x25e357809687eb 0x15c2215c2e90f91)) (q (w 0x79c0ac4435889a 0x10de1a3877682b3 0x18aa2f1c0011925 0x24457546218122) (w 0x1b0604886c08c57 0x1b3238ec0910e39 0x24404c46cd8122 0x1b3e04886ce8133)))) (q (q (q (w 0x1c8a369c0910da5 0x24439547238122 0x1ad604886b48e57 0x24c21fbc09107ed) (w 0x2445c547418122 0x1b5e04886d68eef 0x1b4242fc091121d 0x24460246d18122)) (q (w 0x1cfe048873e912f 0x2f821c0c0910701 0x24437e489f8122 0x8604880208dfb) (w 0x241241ac0911069 0x2443aa48a98122 0x1e04880068eab 0x1d32242c0910909))) (q (q (w 0x2440d9474d8122 0x6ce2fc86c28123 0x2d32009c2bb0025 0x160c47346c38b6e) (w 0x8b432b85e90bf6 0x1b0c07584b713da 0x22d6075822c8d87 0x35b40118b4f0d85)) (q (w 0x307c11a825a8d87 0x724433425b8776 0xb2433c6b103ba 0xe6c2b883ed14d6) (w 0x8d426383bb10ce 0x1144433439b88a2 0x22f627685449177 0x230627e850d07e9))))) (q (q (q (q (w 0x184a141c1630505 0x216c32148c78e8e 0x1c6038825891a3 0x2b204ac5cf0129) (w 0x13fc2b648db854e 0xcdc42548df83aa 0x238e22b882e91c3 0xfb2474c4570039)) (q (w 0x1cec46448fb88a2 0x23f619c88148e77 0x1ad627c86b50e61 0x1a4c2ab84110bba) (w 0x74c290842d0d22 0x141403d8b3b0356 0x4ac332887b09ba 0x21cc30485e28bbb))) (q (q (w 0x233432e80ab0bba 0x32940568081119e 0x345c1a88353069e 0x178e28c88728bbb) (w 0x182665281bd0a0a 0x178e03d85e30301 0xd940bb850f06c1 0x310a0bbc33304d2)) (q (w 0x1dcc05688770352 0x2140bc8081010e 0x182413481770bc6 0x17744668ca50666) (w 0x58c47e8d17138a 0x168e30085a282ef 0x7260e481dd0159 0x236a2eec7df0c81)))) (q (q (q (w 0xa2c05f85e38336 0xb5438f40bf8526 0x20bc0ee800a8c13 0x1cc62548d368e3f) (w 0x90a46dc0af1069 0xb842c748fd9796 0x13f428688728b1f 0x242e50085c2920b)) (q (w 0xfce43985a307e5 0x2b2487c5370f71 0x16bc5ed491383a6 0x186c08b81369247) (w 0x20443b828e826f 0x1f5c16d85190a0a 0x218a492c339102a 0x1a1c3ff89250686))) (q (q (w 0x2e846088236924b 0x1d2439d87990646 0xd2c3eb881510c2 0x24944258d19066e) (w 0x233452f82391062 0x17a446788310afa 0x3dc078874e8e77 0x249601283008e93)) (q (w 0x3c463b81210159 0x8ac2a04121822e 0x321432449278502 0x140c46149298456) (w 0xd9a1d1c3a3023e 0x26840c9829f0bb6 0x10fc52a87350b26 0xd9e1d98573071a))))))) (q (q (q (q (q (q (w 0x2b22c9c06d0c91 0x2f4c3e045db8452 0xd3c056492d907a 0x163e493858f125f) (w 0x2ffc2db805f0485 0x1b242c788030572 0x20f445386b706a2 0xf8c63a885705d6)) (q (w 0xce44ed82fb1992 0x18e401188930f36 0xea42e8458f895e 0x229c42b8c110f2a) (w 0x224c3cd85b9122a 0x1d3a1d4c0230f82 0xb544e280d71502 0x3334278858f1042))) (q (q (w 0x99c2f9840907fe 0x1e562828d9c8d93 0x169c114878d027d 0x216c5a68bfd1496) (w 0xccc07b81a9179a 0x59c0b182831676 0x1a1c2f48601193a 0x197c46780230f82)) (q (w 0x1e5458388210672 0x2acc3e0413f8002 0xb7c467883d182e 0x99c437865f10d6) (w 0x1ea3c6c857066e 0x2354141837302e2 0x4fc343886f0dfe 0x1e54410878d0cbe)))) (q (q (q (w 0xa0c0708ac880f7 0x17a430085b7193a 0x1e5432e88e70d0e 0x1e5458388211812) (w 0x1ec5be8c9c827f 0x1e54583813f1006 0x73c269857080f7 0x333403d413f88a2)) (q (w 0x1f04458883c8f1b 0x182c361843d0f2b 0x239c30486411006 0x17cc16c806b0cba) (w 0x2a443ca443d80f6 0x1ec2f9806b0d86 0x27b43e046c3914e 0xba43618803182e))) (q (q (w 0x10f422a879110ae 0xb643c68517119e 0xb8c3c8443d914e 0x20844ed86c310ae) (w 0x305c496443d887a 0x10f4401886b05be 0x239a21ec65f119e 0x144432e88cf0d92)) (q (w 0x21bc03d878d0a2e 0xea441046c3887a 0x197446788e70b1e 0x1e3427885170a22) (w 0x200c21e886f00f6 0x1f4c467407b8d86 0x17a42fd88e70cbe 0x12b447343a980f6))))) (q (q (q (q (w 0x1a1c46785110cba 0xea403d879b0cbe 0xea615c8a0080f7 0xc2a03dc00100f5) (w 0x10f6173823f152e 0x2a8a2c7c3931151 0x1b0e35d838105e2 0xc1c082820b0d6d)) (q (w 0x2552364cbc10de6 0x11341d546f381ce 0x1e5635889348f1b 0x1c6a38fc6b10e3d) (w 0x231a38dc3d3082a 0x19e424083b70e26 0x129458986930ca2 0x2e42aa47138a4e))) (q (q (w 0x1c4c05a871a8173 0x182c1d880a50b4e 0x16442228555040e 0xc1c14f86510902) (w 0x19e4479810f133e 0x279c23d8cb30d26 0x19ac2528b130cf6 0x1410e40b58a4e)) (q (w 0x10541e9802100ba 0x120c44f86c70dea 0x155405a86cd0132 0x164405284450b4e) (w 0x1204103829f0762 0x19ec33c860b060e 0x267c087810d0ca2 0x32cc4798b130d26)))) (q (q (q (w 0x129423d866b13ce 0x305a002c97f0a4e 0x20fc3e482df0d5a 0x155a010c7e90f4e) (w 0x197c464405d8172 0x29611284048133 0x2d60bf802f0301 0x116c2368aa90905)) (q (w 0xf142aa40b980ba 0x436252844714fe 0x7210ec4510c75 0xe4c24243c58d62) (w 0x174c32e87dd071a 0x255c23687d501da 0x19ac278850d09fa 0x127c3ad87cd000a))) (q (q (w 0x2bc3c8441588b6 0xf844ed873f0f92 0xb9c3e68aed0f8a 0x1f2a222c72d021e) (w 0x1054222865d0156 0x1f845a284650256 0x1056394820b1522 0x1f2c222c65d08e9)) (q (w 0x12040ed89848903 0x1f0c09580050002 0x1c8a20ac7e1082a 0x2f4c5a244818876) (w 0x152220ac4150f3e 0xff4226856d0352 0x121622885708907 0x114426c4591899a)))))) (q (q (q (q (q (w 0x10c2349c56d0ad6 0x72c5394225844a 0x3c43ff835506ae 0xaf415a86c08d9b) (w 0x764229801c856b 0x1bd629d8811057b 0x20443ff82af0da9 0x114c05646d58d3a)) (q (w 0xe8402581368e27 0x2b207dc07301f6 0xf3209bc1d9038e 0x22a20e3c4170826) (w 0x22ac01e43a189ba 0xf362748542807b 0x1d7439b87310e9d 0xb7c3fd471b81e6))) (q (q (w 0x30d438d479b8636 0xbc331871b808e 0x172c31b814714b2 0x95412f82230626) (w 0x1fd4356882f00da 0xf4444831b05be 0x2eaa12fc6b10f36 0x12a41d985af0cce)) (q (w 0x97c444800a8c6f 0x1cc269814e84bf 0x23421484828cc7 0xd140e281468853) (w 0xd1419644838636 0x1ab443587d0865b 0x3cc241479b914a 0x133c0a84803822e)))) (q (q (q (w 0x197c423483d83b6 0x215e01e812b0e62 0x224e45886ad11d9 0x120c41e834910ae) (w 0x1e6c12f831b006a 0x231e398803c90af 0x20bc22b8ac30ae1 0x93c18d81ef0d62)) (q (w 0x20ba473c1db04be 0x24b60ed86b111d2 0x3e447384050a92 0x76c267883d1856) (w 0x11c61a831b118e 0x20f63448803007a 0x235c356886b0fb1 0x11c61a879b107a))) (q (q (w 0x224a41ec857007a 0xd243a748578692 0x20f641e88568e9f 0x231446787310e3d) (w 0xf418d8a0b0692 0x115c21482dc9127 0x76c358882f10d6 0x23141a488cf0e62)) (q (w 0xc6c3b981ef13ae 0xb7612f8247007a 0x76c41788e314b1 0x47c46788c50e62) (w 0xd401884830692 0x1e6c41e889305ba 0x97c123824f007a 0x93e18d832c848f))))) (q (q (q (q (w 0x25ca123c5cf048d 0x26d46158839110e 0xb2c0e2831b09a2 0xf409a804b1006) (w 0x1d74103863685bb 0x221c4b9825d0e6e 0xc6c1278c2b0206 0xf409a82cb038a)) (q (w 0x1c6a165c2dd1006 0x18dc08184830692 0xf409a875d0e6e 0xc6c12e82071006) (w 0xb7c16e82cb099e 0xc6c45589728597 0x46c44386f085bb 0xb2c196c0350906))) (q (q (w 0xb2e16e825f0636 0xcb2214c60709a9 0xcb6123825f0636 0x45c24180f10fad) (w 0xb74165832d0ee6 0x1ab43f04247848e 0x10dc214871e8597 0x3c401c8385080a)) (q (w 0x20bc1a4800b0596 0xc6c241814f006a 0x88c123846504be 0xe61898227038a) (w 0x11941d384d50e3d 0x15c2165c039048e 0x1524274882f08ae 0x76c1a4892d0d62)))) (q (q (q (w 0x3ba16ec2cb068e 0x3be3ec87d10e62 0xcb64698b0b1139 0xcb452a8d8f1941) (w 0x22c41ba815101c2 0x169c01e86670692 0xc6c1a3888704ba 0xb2c12781030072)) (q (w 0x7c412382dd095e 0x221c12e85cf04be 0xcb601c831b068e 0xf41d3834901dd) (w 0x73412382dd0072 0xf6165831b02a2 0x73401e81f90ea5 0x45c18d825f02a2))) (q (q (w 0xf619682cb049e 0xd43ae8d8f0e9d 0x45c16e832d007a 0x97c165824f0206) (w 0xc6c01c89d7048e 0x352c030403591de 0x321201cc31b0446 0xf618d885b0492)) (q (w 0x2b2030c13b1135 0xf40d08257044e 0x3cc06f806d0636 0x19740c6403d822e) (w 0x217411c803d00c2 0x1cdc59188a7006a 0xf603680670072 0x2b41a78ccf1089))))))))) (q (q (q (q (q (q (q (q (w 0x3cc06f81530342 0x7dc407833900c2 0x45c59188a7007a 0x2174033806d0e6e) (w 0x140a01ec039006a 0x2454056884506a6 0x65c42d825d044e 0xc6c07980df028e)) (q (w 0x45c2d3803d0cce 0x16bc42e85a91142 0x245c45340ef806a 0x217419c80ef00c2) (w 0xf44b7880f006a 0x16a4450831b0b4e 0x191c3e8403d8b5e 0x62442d82cd0236))) (q (q (w 0x228401c803d0e6e 0xc6c2d385af0b52 0xf60338c788073 0x24ba077c0e11a8d) (w 0x34346d740f382ca 0x3840788b8282cb 0xd4c4458164831b 0xd4c0c681170636)) (q (w 0x34cc0a3416580da 0x45c18d81650a06 0x10ac17e416580da 0x5963338164831b) (w 0x482079c0f301bd 0x91e18d89d7044e 0x2c8c69980f304cd 0x86a079c11702ca)))) (q (q (q (w 0x13242194117853e 0x2ac32f88d682cb 0x219446c812b0afa 0x34f4469421b806a) (w 0x2f94432421b8436 0x1d2210dc21b006a 0x91c07b8cfd0ef6 0x92618d811f12ba)) (q (w 0x1f843eb82790fc5 0xa428181470492 0xd3c056806d06a6 0xc54115813506a2) (w 0x210a124c31b023e 0x25dc68682470dde 0xc6c08f895d0492 0x1bbc3c24249866a))) (q (q (w 0xcdc6908809048e 0x47c4ae8035064e 0x14c2123c2490636 0x38424c864b08e2) (w 0x51c0a7804710ba 0x1b428188630746 0x21bc11580ad026a 0xd4c1a7831506a2)) (q (w 0xc6c0148247107e 0x4d6124811f006a 0x13b445e835302d5 0x48406f8c910342) (w 0xc6c65584c9023e 0xc6c32387ca8243 0x230a0b5c035023e 0x19c0a3816b013e))))) (q (q (q (q (w 0x4820b5c11f0636 0x89c11584cb008e 0x5ac3c28a0b1956 0xc6c08f895d006a) (w 0xd407887ca82d7 0x1f2a123c21b02d6 0x5ac123878501ee 0xc6c08f895d006a)) (q (w 0x7640a7416b8436 0x11c55e424780da 0x2b433182498352 0x89c11582471186) (w 0x47c18d84c913ae 0x92405642478436 0x1b44eb82270456 0x47c18d814f00e6))) (q (q (w 0x4d41b542498436 0x86c0d5816b049f 0x93c10d42498492 0x89c4eb424f82d6) (w 0x63212fc21b0636 0x38409d87e306a6 0x93c0d581470fae 0xc6c033825f0c8e)) (q (w 0x924262816b026a 0x24720c6c21b023e 0x20444218c7701c2 0x10142a2875306a6) (w 0x4d418d895d031a 0x47c24b81a9048e 0x267c17e418d8436 0x14840b5813501e6)))) (q (q (q (w 0x384115811f092e 0xc6c50582270242 0x186a079c21b031a 0x92426580f3008e) (w 0x23ea079c21b023e 0x14ca090c07309a6 0x4d65ae8b4b0e56 0x8d40b5c3bd0175)) (q (w 0x15b20c6c765009a 0x1fea10dc53709fa 0x11544f8422785aa 0x4862e78120848f) (w 0x137c05682471295 0x15b2123c5cf10b6 0x130424942498a72 0x97e22a8324849f))) (q (q (w 0x30e2133c65d103d 0xe04446870b0e72 0x11b41c9871d0e46 0x99c40d85b714f6) (w 0x208451180ed085e 0x1e8c01a83490fca 0x12bc2e986391572 0x141428c851115d2)) (q (w 0xa440587630f8a 0x20541b2881f09e2 0xb7628887c48597 0x10c2112c24d0449) (w 0x197c40f4315846a 0x20244bb82fa865b 0x248a19ac80705d2 0x164a08bc735022e)))))) (q (q (q (q (q (w 0x45c115877d190a 0x195c17582ed193e 0xcd4181880b05f6 0x1f9407985b50636) (w 0x111441041178052 0x20821d1c12b06a6 0xe8c424442988ea 0x45e19a8809022e)) (q (w 0x2024424812b0851 0xe8e2be833506a6 0x2c8c1ac809d048d 0x203c039857d0636) (w 0x3cc23d804b022e 0xe1c60c44298fca 0x2494636442b87d6 0x30645fe82eb05da))) (q (q (w 0x173c215443385f6 0x10a441080ab09a2 0x4ac40485a90096 0x1cc2be80f308f6) (w 0xe8c3f28117101e 0x93448f877c8747 0x45c40783a30456 0x45e3f2831b066a)) (q (w 0x4243be85c1189d 0x94618d82510456 0x313c4b581f90e79 0xc6c084877d00da) (w 0x45c40d87e5066a 0x1f9408b881b0b96 0x20544d58b548747 0xed42bd85790cc2)))) (q (q (q (w 0x1cc41af852f08fa 0x202c3b184a90c6e 0x944079812b0606 0x81c19a81171036) (w 0x2122128c7e50746 0x3ec40a813b0cba 0x1f944048251101e 0x208207dc1171036)) (q (w 0xcd407d811786a6 0x94617582fa81f7 0xfc419ac32d1029 0x197c40a40fb81f6) (w 0xe8e32f884886bf 0x223415b809106d5 0x10cc17d8925052e 0x8c40a83a31832))) (q (q (w 0x20242db880b0ec6 0xe8c080442981f6 0x16dc4058763102a 0x119405581168747) (w 0x2454403857d0746 0x3ee21480fb1012 0x3ee07d82671035 0x1a9c1a581c90ad9)) (q (w 0x7542858590822f 0x1ac404a43a38d62 0x10ae3de83768853 0x3ec21bc6ad103d) (w 0x10ae07d83470856 0x3ec41781d10f89 0x16ec5b4442b8856 0x17a4343881e88e3))))) (q (q (q (q (w 0x99c40d85b71592 0x1e8c07583170fca 0x3ec23282cb0632 0x3ec35683350856) (w 0xb8c06740fb903e 0x2f543cc41d783ae 0x205c00288210d46 0xc74039814f0996)) (q (w 0x99e0e680fb100a 0xb2e07d89551009 0x2a4424a81a31179 0x1440b84cb0d12) (w 0xb2a0d1c0fb100a 0x68c60e833581c2 0x203c034806f039a 0x1440b84cb0ed2))) (q (q (w 0x73407d8805101e 0x51c081872c8347 0x11bc06981128857 0x1a2c2a985510172) (w 0x86c313869c8173 0x73c3438d5b0a6e 0x11d63e2846f8a22 0x201223ec0230155)) (q (w 0x652241c0fb0382 0x41e08381910a56 0x2bc3108bcd07a9 0x205c3ff88f50666) (w 0x17cc6ad847302c6 0x208424188071016 0x12bc23280230156 0xd7c32e83e10f8a)))) (q (q (q (w 0xf5607d880505ce 0x270c2e78a910fc9 0x146422a8ae90c46 0xf5434387ff0a0a) (w 0x1a7c24188070f8a 0x8c32e80ab1042 0x3ec402835f08ca 0x1a7c1b283f108ea)) (q (w 0x8c32e80ab1042 0x11ba1eac35f08ca 0xf5440787c5095a 0x206c05588210d3e) (w 0x8c23287630cba 0xd7e1b2835f07e2 0x25521eac7450611 0xd7c40f43f19026))) (q (q (w 0x142445d859086bf 0x173c31e446f8d5a 0x14f438944739282 0x11d60e4856b0ae2) (w 0x120e26981db02a1 0x2022083c1af020d 0x324a0d7c35f086e 0x1cb440244379ab6)) (q (w 0x208224ac10301f6 0x61428881a30f32 0x52403780690116 0xf0c3f2833513d6) (w 0x68e1af8809039a 0x68c18e82670cc5 0xd7c40481cd092a 0x2f4c40a41a3835e))))))) (q (q (q (q (q (q (w 0x1e8c07d8805065a 0x3ac16541a38346 0x207c0d187c4835f 0xd041a185448347) (w 0xb2e1fe843684cf 0x205426581af0f45 0xc2a0d1c1a30986 0x148c21c430b90be)) (q (w 0xd341e6869c866b 0x305a1e6c6a3077e 0xf3454887e51282 0x1e8c28c850515d2) (w 0x1f1435182e7143a 0x20140d188171042 0xf361af880901f6 0x1a1c2f48a4b0b39))) (q (q (w 0x1a8c32e881b079a 0xf361af88091042 0x1e8c269834b08e9 0xb9c0d18817143a) (w 0x208435180fb100a 0xb741e6835f1012 0x1a643d143cd879a 0x197c40a8451035e)) (q (w 0x141af88090d5e 0x205c07d8805079a 0xf3400282dd0346 0x68c40b80fb100a) (w 0x3ac61d40fb903e 0x13c41f185108347 0x206c3e985e90d0e 0xcb440a880f0cba)))) (q (q (q (w 0x1ab407d881f0f8a 0x3ee40f835f1012 0x24720d7cc950d0d 0x19f41cc42dd866e) (w 0xd7e19b8a5e865b 0x168a1ccc8991096 0x212c17f80e10506 0xf36173868713b6)) (q (w 0x233c24680051189 0x11a41a18267008e 0x146443985110786 0x212a133c3cd0a0a) (w 0x136c133843793b6 0xe6418e83cd0a22 0x21aa133c6ad0786 0x218c13388310d5a))) (q (q (w 0x1ab446a843684cf 0xe6632f80fb10c6 0x22c4069872d1061 0x1e0c43d87b50db2) (w 0x1adc181821e81a7 0x30fc23883230566 0xe44069812b052e 0x21ec5648589171e)) (q (w 0x87e3fb85bb0f06 0x3041918d6102f5 0xb8c320833d0662 0x13dc3c8886104e6) (w 0x1414439833f0576 0x87c2f48c930d0e 0x20c210fc9db1096 0x87c4ad83c7067a))))) (q (q (q (q (w 0x1fdc46489db1096 0x99c1cc865d0d5a 0x87e07d865f10c6 0x103443988610c21) (w 0xc8c1cb84690452 0x2354069812b01c6 0x212c07080250aee 0x276c4aa85890b06)) (q (w 0x1ab432e88c90f06 0xbc07f40d38606 0xd8c0bf818102ce 0x15b42d181a909da) (w 0x75422884290452 0xb7c60b859d0a22 0x1094303402f8d5a 0x2b44308455064a))) (q (q (w 0x276c42583410452 0xbc00288c50776 0x3ec18180d319ce 0x226c2ce88cf0cba) (w 0x212c19b8bfc805f 0x20c44358ce7067a 0x197446480fb005e 0x28042a0402f8d5a)) (q (w 0x1ac3fb8ce70562 0x1a1c282887308d2 0x8d401785e91926 0xbe44d86ad0cba) (w 0x212c13f833d0619 0x16a43c189db0866 0xbea069c65d1192 0x20c4173879111c2)))) (q (q (q (w 0x1fdc43582df0e4a 0x232452585e901a6 0xbc44d86ad0cba 0xbe431821f01f6) (w 0x34e3e080050f6d 0x5aa017c65f005d 0x11620b5c22f0b36 0x11443c640cd819a)) (q (w 0x99e0e18912845f 0xa0415188870c79 0x22a2139c59f009a 0xa8e236845f08ba) (w 0x11b2171c65f0f69 0x9fc525430d89e6 0x6c40dc86ce8683 0xf362928bde8733))) (q (q (w 0x103627184e10aa9 0x10de2f585ed0e55 0x21e4232813b06cd 0x1ec3f143678ae6) (w 0x9d415280a280f7 0x14437445f938e 0x1fd224ac82510ca 0x126c23644a9863a)) (q (w 0x118e23180fa8937 0x3ea268c7df1019 0x2ef421f42d985b2 0x3ea21fc6730766) (w 0x9c41ae44d590a6 0xa9e2fc85e7054e 0x10021aec1370039 0x14f400e44018cce)))))) (q (q (q (q (q (w 0x2dfc28887d489c3 0x1276286849c89c7 0x101428d44e389c6 0x25cc0a144f387f6) (w 0x140e0fb80fa8287 0x2312291c675180d 0xe12292c7b70046 0x14be00d80110032)) (q (w 0x1a620f9c1f301f5 0x13fc271453188a2 0x152635385be8a67 0x14343ed84fd1a3d) (w 0x64441681948aa3 0x1e4a0c8c52b0e8a 0x3ea0cac5cd03ee 0x11441ae41f7960e))) (q (q (w 0x121e333848686bb 0x154e2f9860107e9 0x1ee22c9c2350b79 0x19322cdc6a50a76) (w 0xecc243459f8a1a 0x1706133879e8b7f 0x1e7a2cfc4fd0b3d 0x2df432645f98a22)) (q (w 0x184635585f90a6e 0x187c31685c10ad9 0x1aac2fc86110d3a 0x170635585f9199a) (w 0x1ee2308c6ab0d0d 0x17cc32685371496 0x1eec30885e90c02 0x2ea230dc6ab0cba)))) (q (q (q (w 0x186c2cf89c30abe 0x1e9a2cfc6ab0b82 0x14e419b87bd127a 0x8d4433856d17fa) (w 0x1e842db87d30f5e 0x1eec666864d0bd2 0x1ea457680fb0cba 0x1ed42cf87c10186)) (q (w 0x17e434386010cbe 0x23ac03845c18d56 0x2b41b187af18ce 0x15b40d487d309da) (w 0xb7c38f822910ce 0x19342f485c10502 0x2bb432e87bb199a 0x167c3e080c30f52))) (q (q (w 0x1a1c300865f0f6a 0x17a452586ab0bf2 0x17e4343865d0f76 0x1f4c3d7459f8d56) (w 0x197c3da859f08a2 0x1a1c32e85e90f76 0x219a2cfc6ab0bf2 0x196a2e0c451046a)) (q (w 0xd4c3e045f985de 0x186e48a87a70186 0x1ea4356886b0f3d 0xcf43d346218c36) (w 0x1ed45118a7b0e72 0x1e842cf842d0b6e 0x17a4343862389e2 0x18b62b986ad1496))))) (q (q (q (q (w 0x18b631683490f81 0x18de217858f08d9 0x3b453d85770aea 0x8b4278862301ca) (w 0x10b435687ab0d0e 0x1f0401487a10b6e 0x1ed425687af0b3a 0x167c3d4862d0eae)) (q (w 0x15d407283a08b3b 0x2b2432683950726 0x18042c48583171e 0x1eac2ce85e90be6) (w 0x1e842db87b50eae 0x186c32e87bb0c42 0x3b45cf43a18cbe 0x186e06187a88b3b))) (q (q (w 0x341c1eb8c4d0f41 0x182c1ed85c7092e 0x19c44cb868f0206 0x1e9433e868901a6) (w 0x14842cf84db0742 0x1a2406983d11032 0xe843d2867d0b3e 0x182c1e740d38cbe)) (q (w 0xeec04d85bd040e 0xf5e2d888f8879f 0xf6e22885c90c89 0x3660a780d902a1) (w 0x248203dc07b11d9 0x3cc3f5414f85de 0xa2407d4621904a 0xa7e14f87288513)))) (q (q (q (w 0x248a134c26901f5 0x236c3c846238ae6 0x192e02a8b788c8f 0x3ea331c5050505) (w 0xb5407d42d785ae 0xb4e16980fa85ab 0x3ea0fdc1fb01f5 0x7d407d41ef83de)) (q (w 0x180e30180fa83eb 0x3ea302c60501f5 0xa4c07d45f58bea 0xa2e14580fa8527) (w 0x7fa101c27b0405 0x21c07d41ff84f6 0xa3e14780fa810f 0x3ea146c28d01f5))) (q (q (w 0x9ec13a46759236 0x9de13d827684eb 0x22a172c27b05c9 0x9ec0fe408b84f6) (w 0xb4616880fa83fb 0x3ea136c26d01f5 0x9c407d4085810a 0x23613d808c84e3)) (q (w 0x3ea164c2c901f5 0x9ac07d42db85b6 0x1fe03f80fa84d7 0x260a040c08101f5) (w 0x28fc07d468b84f6 0x1abe54180fa8d33 0x3ea36cc7df01f5 0x2b0407d46ef9492)))))))) (q (q (q (q (q (q (q (w 0x1c2e57680fa8de3 0x3ea163c2c701f5 0x2fdc07d471390ee 0x1cae62080fa8e37) (w 0x3ea0b3c27b02cd 0x17dc07d473d99be 0x1d2665a80fa8bef 0x3ea3a7c9c501f5)) (q (w 0x9ec42447539822 0x35e06b80fa8ebb 0x25c23b1ca7301f5 0x9ec4bb476584f6) (w 0xc8619080fa8ef7 0x3ea03bc07701f5 0x55c07d40938126 0x1e1654080fa82af))) (q (q (w 0x3ea3c6cca501f5 0x143c07d41bd837a 0x15be2b780fa8a1f 0x3ea28ac51501f5) (w 0x9ec64d42bf857e 0x1e6e43f80fa8f27 0x3ea341c68301f5 0x171407d45d18ba2)) (q (w 0x16662cc80fa8b8b 0x3ea0b8c27b02e1 0x5a407d42c5858a 0x2fe05f80fa82d3) (w 0x3ea307c60f01f5 0x1b3407d46098c12 0x17762ee80fa8d9b 0x31c20d9c1b301f5)))) (q (q (q (w 0x89c07d47a384f6 0x87e13d821e844f 0x91a017c27b005d 0x9ec22f424784f6) (w 0xf601e80fa84f7 0x3ea22fc4d101f5 0x65407d42a7854e 0x656141860e81f7)) (q (w 0x6400887710f59 0xeec337886489a3 0x8c3d2460f8762 0x13423b8c8251062) (w 0xd43af44d18036 0x1d5e3ab87670ede 0x56622181590519 0x1efa0a1c14304b9))) (q (q (w 0x8343f342c18582 0x113c28d4443842e 0x1eb608783088f4b 0x1ede3c881dd1195) (w 0x1f061b282e70f0d 0x12343e2c0470451 0x13ec29a856b0392 0xa3a27dc6b10982)) (q (w 0xaec3ca47d5810a 0x15b429a84d88f2b 0xc5c47847d78ae2 0x2c3c3c747df85be) (w 0x4bc3e54045808a 0xc6444484d48f1f 0x17bc1fb87428fcb 0x105c131800707ef))))) (q (q (q (q (w 0xbd4106845d13f6 0x1c8443e8b35171e 0x2d1c31640078ae6 0x341c3e389db0fca) (w 0x1f2435687dd08ca 0x53c3e342638472 0x1f2413187e30692 0xa3c0fa8088829f)) (q (w 0xddc54c85e3017e 0x276c301870b0952 0x1f243568035063a 0x1e7a044c7c305be) (w 0x1f240a78089168e 0xcf454887c6817f 0x27b20a7c0bf0f86 0x185419e879f0f82))) (q (q (w 0x197435680bf029e 0x53e3588530817f 0x4d205fc0bf0fc1 0x64c2bd85791356) (w 0xe4161843f14aa 0x1f343ad87d11b42 0x1f843f186a10cce 0x1f1c079845b093e)) (q (w 0x2fc3e580230f3e 0x3cc23d804b0242 0x4ec3e380230f3e 0xe605f87cb08ca) (w 0x15c209ac359026d 0x26cc22983e7146e 0x116c09a8359015a 0x1bd43ec804b093e)))) (q (q (q (w 0xd6c011879f09a6 0x119409d87e30d42 0x4d605f87cb0fc2 0x195c2bd89ab05f9) (w 0x10fc52a8193026f 0x1f6422d8da10586 0x1f4402384b302ca 0xe43e185b1026a)) (q (w 0x199c3e6875b0d42 0x1f1c3f080230f3e 0x1f2c232813b0fc6 0x14a409b4039817e) (w 0x3684161843f14aa 0x199c3e6875b08b6 0x119409d87e30046 0xe425780bf0f96))) (q (q (w 0x9a09ac7d10b5e 0x1f843e6875b0b72 0x4dc07987c2826f 0x1f2c011879f026a) (w 0x1f4401c87c7017e 0x90209ac7e10002 0xe641b54137856e 0x1adc363805f026e)) (q (w 0x16c45ff82510d66 0x181c056405f8046 0xe1c0a3811b026f 0x153c5108a7f01c2) (w 0xe64088829516ea 0x1b741b581ab0362 0x11ec02580730636 0xf0c02f87c301e6)))))) (q (q (q (q (q (w 0xe42578c75026a 0x1f1c3ad87cd0df6 0x2fc3e580230f3e 0x1bec63a82510d6e) (w 0xe652f87cd0eb6 0x1f8a02fca910f85 0x3484222811186a6 0x1f84011805f0f8e)) (q (w 0x17e01c80bf0f96 0x1ffc3928ca70fa1 0xce4000860305aa 0x19743ee805f0072) (w 0x1f2c01184450fc6 0xe469087e1017e 0x2e4c5e74039817e 0x2cd42ba8aef0d7a))) (q (q (w 0x19f439c8415132e 0xf844ed87cd0eb6 0xbfc53d80e513da 0xa44f285b705d2) (w 0x1b04057879880bf 0x1f8c3e6875b0d76 0x82c1948402817f 0x163c2c2411b966a)) (q (w 0x2fa09ac64f0d02 0x1f343ad8aef1726 0x2fe3e6875b026a 0x1f1a0b2c67f1109) (w 0x1f8c05f834913ca 0x2d044d540bf8b6e 0x1f343ad80bf00be 0x3944f683e113b6)))) (q (q (q (w 0x16dc17f8a7b02ca 0x1f8a02fc02905d2 0x46c33e87c70692 0x1f1a05fc5b7166a) (w 0x1f92120c3490612 0x1f8c4cb87c70002 0x1e7c05f805f0482 0xa44f682fb05fe)) (q (w 0x1ec202fc2e913b6 0x1e7c25b80eb0fbe 0xe402f87c30112 0x17e3e4865d0fba) (w 0x1f2402f89150f95 0xb9c4f6879e80bf 0x1f0c02f87cb0dfe 0x430182728113))) (q (q (w 0x332423e87e3017f 0x1f0c01c84650afa 0x22a2044c0270112 0xf8439f4241866a) (w 0x2bc5ba810f05ce 0x1a7c3dc87ff0a42 0x17c3e684150fc6 0x217a087c0390112)) (q (w 0x1cb407287550e8a 0xb9c4aa83e10e52 0x166c3ff84af015e 0x16dc02f87cd0eb6) (w 0x1f6401c8089004e 0x17b44544263821e 0x1a5c327867b0b06 0x44c5d8854d0c26))))) (q (q (q (q (w 0x1c143a386e10676 0x82c10786bb0d7a 0x3ac07287290e5a 0xb9c52f895507c2) (w 0x19ac19387cd0eb6 0x43c02f80890b6e 0x15f413187e308fa 0x9e01c8465004e)) (q (w 0x9c3e382790221 0xcf43e5403980be 0x17c01387c70072 0x46441c40278fc2) (w 0xe61268073044a 0x2d1202fc2d101f5 0x1ac43db4027804e 0x3ee2e7852c8113))) (q (q (w 0x1212087c1d5004d 0xc82088c4cd0b82 0x9a08cc08504de 0x142c01341cf839e) (w 0x9360178026844b 0xe2131c06d0855 0x3e401342738996 0x8860f8822081f3)) (q (w 0x72126c3390499 0x5ba147c571195a 0x2e3c13f8b8d067a 0x18da14ac5b704a2) (w 0xf84072875514f6 0xa40b787c112aa 0x1ac42578295067a 0x21543cb888f10da)))) (q (q (q (w 0x11f42db89db1762 0xa56000857d08ca 0x5bc4528669074d 0x1e5c400833d095a) (w 0x1ac400089db10aa 0x11f4436807b052a 0x42be807b08ca 0x11f4436416f804e)) (q (w 0xa8a14ac57d08ca 0x1d343278577027a 0x16142f585ed01da 0x2164014858913f6) (w 0x15f4232847d0ede 0x162209ec38d0b6a 0x21741c685b5160a 0x11f414a8511027e))) (q (q (w 0xa8e013857d08ca 0xe1c1a78351026d 0x11f439c80210b0a 0x8622d857d08ca) (w 0x4ac01085a90e95 0x8402589288043 0x188418d807308f6 0x119423e88250fd6)) (q (w 0x8d42a040218afa 0x9fc11e8207041a 0x39421788a904a2 0x17b4343822d025e) (w 0x160c3908bb10bd2 0x1dbc42c80290b6e 0x9c2be846508fa 0xe43f9841a825f))))))) (q (q (q (q (w 0x1cc2e785a10776 0x85c20140398996 0x17ac13e842f1152 0xe44ad8a4b0726) (w 0x12541f082fb01ca 0x8418182e712aa 0x2164014812f0fd6 0x4f442e82950ede)) (q (w 0x119423e816f0546 0x308a010c57d00f6 0x149c11580a30c16 0x1ec01c8865092a) (w 0x4be2b982350c9e 0x11b409bc3930701 0xbfc0728755085e 0x4bc3f585b707c2))) (q (q (w 0x217401086570caa 0x5bc01482a3027a 0x1ec232847d0ede 0x144409f40218afa) (w 0x12bc259885d025f 0x11f414a80270042 0x1ec0b7857d08ca 0x4f6487807a8043)) (q (w 0x117a09fc5150329 0x7d4144416f84d2 0xa2622f8195858a 0x355a094c4cb0251) (w 0x297c013812f15c2 0x119409d807b0d4a 0xa562888026825f 0xa8e14a86ab1999)))) (q (q (q (w 0x2bda15bcd6710c5 0x15b217ec4fd0a1a 0x1aac15182fd0daa 0x167c0e7856c8653) (w 0xca635583290046 0xa8c19484fd09c5 0xca432f82b68653 0x99c01343298ffe)) (q (w 0x1804268821b066b 0xca404f86ab0546 0x197c4828686874f 0xe9e15186ab074e) (w 0x133c0ec89050ad9 0xca415186ab074e 0xf9e10d84e2874f 0x8c2cf81d90ada))) (q (q (w 0xca435582a3074e 0xbf419a856c874f 0xa8c194809f074e 0x197c34942fd8d56) (w 0x1aac2b185670653 0xa8c268870105fa 0x11440238563089a 0xe9e35587b905fa)) (q (w 0x15cc491870110c9 0x21a457b885d0c3a 0x11c22682a3074e 0x158c32e87b908a2) (w 0x1d3c6ab05fa 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2105597),(2,69825498636343),(3,1360506087669607978072003437171516112829177862),(4,14942159955973048942596),(5,1153027619761234080),(8,128657491853445),(9,9445791439210440949862),(10,15638241382),(12,128657491853459),(13,128657491853475),(14,9445732883617782431840),(16,9371810764692325572653),(17,5704785945),(19,156),(20,119),(21,62870636617056572025176197),(22,1026937276964839561),(23,1139497023025184813),(26,106115154387097),(28,7933005280784667582566),(30,70124486732194070666453036),(34,1026877343580626951),(35,13423403111),(36,1144045712696524903),(37,14362927207),(38,17114718310),(44,130857454583910),(46,436900847076179985),(47,8449514115398290841644),(48,7822320277002144718908),(50,35737148137504),(53,9445795944457456451686),(56,70125113921492577663877265),(58,756688309946753156),(59,76472638606789032333582380),(60,900812294652502148),(61,2080894),(63,79724056453164),(64,86321394720812),(66,86321126219820),(67,112710479093804),(68,106115422945376),(69,918813498284212269),(70,918820095353978925),(72,119685464129957286161620998),(73,9335110950025614884908),(74,9445795925764081000544),(75,1139540461855711328),(76,139103522553940),(77,127556637737062),(80,1139539363417579677),(81,130857454321766),(82,8080435104440829116518),(84,122608030015637),(85,1026937271796375576),(86,11678236816),(88,9445732885817342435424),(89,57177356419089),(90,990879889489084549),(92,25394906831442475888808679184642010394784627359767),(93,130855172620390),(95,1148557004542623788),(97,83571407069208),(100,53330676391961),(102,633897239908289924001361887329),(105,9334921779596522643480),(106,59380406493244),(107,8043699253276222578732),(108,7969822190145161552008),(109,8634058123377506631851),(110,117659959255191),(116,3837377679278167236613),(119,9999753261),(121,100616656592982),(124,14295441557),(125,9445804932963335741585),(128,31435797930621904481353734),(131,572010482681241625),(132,828762947891437715),(134,3579091739247999885385),(135,12953329760),(136,77379369982105933885259872),(137,10256777031044749778962),(138,5638727773255976118991888419274760),(139,9408839397669386854496),(140,69217902962370351694127148),(141,160630559199361996874853504314246160474133),(142,8191327264457341788313),(144,905332388095271008),(145,257522056647686170009592332294),(146,65965413987461547400737329299561955332),(147,819742003801809042),(148,65591642124953267836477586),(151,7416280221156490354748),(152,48380189507591),(153,3579064689608527888401),(154,167436538905666562519114555965692975300612),(155,250093812170479054772102021124),(156,56631627522053),(157,954832945695694908),(158,1153041909586640992),(159,7859155234852183367724),(161,574459795531526292528778248295),(166,60755311598652749063069798),(167,990902431893364832),(171,8707705476537547726892),(172,584360897698986167643012915244),(178,4353913542086423437362),(179,120409073803309),(180,119859318120492),(181,1071974371340607590),(183,65893357039503161764708396),(184,586847658589499257930197868589),(185,819744746271850540),(187,66196510885647647783788605),(196,70126146975193350909665413),(197,116561655931021),(198,140202095198310),(200,38387748641265619046948895),(202,6272654180269088088108),(204,999917329072070758),(207,100067035111527),(209,486444290798067737),(210,100065759912082),(215,633901773379523445728943349780),(217,9335119974267701608492),(218,31435650392710205176750097),(221,8080633273820288024716),(222,8117409651884519751724),(224,4362559543),(225,88521357631584),(226,106114550341785),(227,4021858630813608386630),(228,106114550341728),(231,10805780576),(233,88521223315552),(234,106113677893728),(235,7674714813513627435144),(236,88520954880096),(237,106113677860960),(238,106113677795424),(239,119989614221898740826267654),(240,140201759875168),(244,1783460640904921132),(247,92919806844972),(249,125905155678252),(250,92919806599212),(251,140754468700204),(253,125905155432492),(254,756695457980252205),(255,125355601207341),(257,1026911435622481965),(258,5704744985),(260,9335119974268372779052),(269,77380661434344975260450912),(270,9445804952208547586144),(271,9334759612622918123565),(272,70126146939164004134969480),(274,14832803936),(275,7416419872882415575084),(276,11745435750),(277,100616656707686),(278,9445872506193293516820),(279,954878033189175392),(280,100617059360870),(281,819750800968704162),(282,15638012006),(283,1049464070926041191),(285,292758717542481928),(288,9683585817366372338850920081747791491992215666692),(291,4624887101376990835993006503428141),(292,77379370009131377726054496),(294,139093858557997),(295,968391031161798752),(296,491555),(301,968391031362732128),(303,905316444572622988),(305,55616823422429918817034295),(307,95668317429856),(308,102816082649132),(309,129204361715756),(310,102815814148140),(311,6899798442230055862412),(312,129205167022124),(313,7933005268139209949286),(314,837765199679471661),(315,1053937981793255469),(316,139096744435777),(317,8560127013751039508525),(320,15637749862),(321,990912327095394452),(322,1825629815405912092242252031639556),(323,9445804936813304217769),(324,8043546114944832413740),(325,1062946280492531756),(326,8707655929794820931628),(327,633902074873617554223677030496),(328,172880391391568124506847047286924408569860),(329,1062946280089681964),(330,16980353120),(331,40135395975193),(335,7449534511),(337,16980467808),(339,76473339799255858810175532),(346,14610114067294798987270),(347,116561118969940),(349,16040943718),(350,77379443782593024921575520),(351,9445764404414980104236),(352,138552693424193),(353,463922444504809545),(354,97318121750572),(355,106114751643692),(356,11879702572),(357,1153060606586363948),(360,106114751733804),(361,97318121644076),(362,11879653420),(363,106114751537196),(364,12953460780),(365,11879456812),(366,3959791636),(369,139098422149144),(370,7084346957107299483693),(377,572024230805086315),(379,4501537032622934810643),(382,77078356052852335168716896),(386,3691298838),(389,19607451713049867542484281890147794948),(390,3579078226249960276036),(392,972895725535322167),(394,118210990227558),(400,1031411185482768428),(402,7674750851107746095244),(404,633901772863550604347197030496),(405,414379549934632985),(406,1044904939383906359),(410,11678261344),(416,463926291050405933),(430,77379443782593026330927200),(431,3959873581),(432,1144019870683611297),(435,19608222563472465615807667543755726908),(444,574473094970082794893888233608),(447,116558433812547),(448,30529029805961730265759748),(449,108312768168068),(450,109412279795844),(459,207996898847158477818741964804),(460,14462684238689358585862),(461,633894216818887559941291032672),(464,139100503080984),(465,959377234501804128),(467,5172640913694444100856751391096928),(468,752158316737962025),(469,954875284611965060),(470,1026932878649892996),(471,1026937276964839556),(474,463924643527991334),(475,179227241021511),(476,179227241136199),(477,118210990497894),(478,14362935495),(479,140203773485158),(480,16040452198),(482,8191327260608715554912),(483,3800484182883337429033),(484,131404995551334),(485,968391031363125350),(486,572022031244861531),(487,70125630542893539249668151),(488,972895725535838263),(490,35666890761361408227950623),(491,60480052191273),(492,572022027553480751),(493,9445795941158921568352),(494,77379443782593027605930080),(496,5704663045),(497,454916894853079113),(499,633902378470221598478071758944),(504,118780356374410379116429318),(505,9445872505102507081812),(506,9335106463470297022591),(507,4021867639112307589164),(508,100067035119783),(509,112710814679172),(512,554003234286264358),(513,454891052973998115),(514,120407396073604),(515,129203489095812),(517,140203303420006),(518,436899197540261968),(520,436900846807654432),(524,125357748953229),(529,1067478470241067140),(530,125358554259597),(532,8707768532430694457440),(534,116558433886297),(535,69826908004443),(536,1044953324540182630),(537,3837377677078271852550),(538,9445723876418326364256),(539,14499631789826468495405),(540,16949563708187679802494784191038799876),(541,1842007436060737580),(542,4381396661448205501247892283007014),(545,819747498070695971),(547,423386749323616326),(548,1513254010118275088),(550,14027432032),(552,14027399264),(555,14026940512),(556,941364485729419361),(559,8043546120443598569516),(560,4353868500592994476102),(561,1153049061714173996),(564,1139539911294394470),(567,76473118339252731033469024),(568,40134926188569),(569,77380034168475377247715372),(570,633902377252655413823825887328),(571,869297544836219032),(574,1026937271796539457),(575,8560181062994285076582),(576,262470491963644319402769727532),(577,60755643707594021924831328),(578,9445723876418057928800),(579,60480052568134),(589,3579082729299831832644),(590,14832738400),(592,50583374045209),(593,436899747295928337),(595,4685909894469454659609),(596,140200685936793),(598,454916894383218694),(600,138550679609369),(602,13958232730961254925734971625667870724),(605,3837359656632313913361),(608,119311441764448),(611,119311441666144),(612,119311441272928),(614,119311307448416),(615,119311307055200),(616,1053962173263577153),(617,119310501748832),(618,9445602261634724921388),(619,977398781111894113),(621,977397680794959969),(623,7416419875631530279070),(624,77380661267705738512556128),(625,128657693294688),(626,1139532766213791901),(633,76170481051454408871673953),(635,129758144053350),(637,66196621683229327168446560),(638,139103053766752),(639,121510732996704),(640,14832853205),(641,125905424130092),(643,121510330736736),(644,139103053717600),(645,121510330343520),(646,139103053652064),(647,140204712886316),(648,139103053258848),(649,15705284821),(653,9298154428528259072097),(654,9298154425228448768153),(655,9445602261633785397393),(657,534855080571475257047529177126),(658,963886878691082305),(662,9445804950007443751057),(663,128657491853511),(664,9445723868171183792224),(665,128657692794976),(666,122610245099616),(667,140202699612256),(668,122610244640864),(669,140202699579488),(670,140202699120736),(672,129208186880102),(673,1004422578033639521),(674,1144036915529629793),(675,1144036915261194337),(676,140201223004262),(677,139103052759124),(678,6375792671),(680,5192923326320816279305572678664288),(681,1139541012483932287),(686,122610379333728),(687,122610379268192),(688,122610110439520),(689,121510599204960),(690,141302077005920),(691,119311038685280),(692,9445732885817342951520),(693,9445732885817342558304),(694,9445732885816805687392),(695,125907236102188),(696,9445723876418527690848),(707,1044943977483411558),(709,138554170384468),(712,9445723874768790487136),(713,130856313757798),(715,140201021481062),(716,8707894634869057962028),(717,140202161782880),(718,468429892490010629),(719,139098422247448),(720,129207046316134),(721,1139541012484096084),(722,69218936178212807294337126),(725,486445391383535689),(726,4686026994657910317094),(729,968376734759198867),(732,30528955996465791244771334),(734,1071984269093052518),(735,495452590638293065),(737,129205905178726),(738,842266049990410284),(739,999917328266346598),(744,129205166456876),(748,12550676639),(749,92919336927334),(750,9445804952206936621100),(762,15906725932),(763,1058471818325942316),(764,4501537032622733484087),(766,130307497607301),(767,1153052361860161737),(769,16980484140),(770,15906480172),(771,905332389907341457),(772,9445795929614049419308),(775,497712046936370435849636716608),(776,139104060407904),(779,69217792367483099657945190),(781,105563317854232),(784,7084238822330750910504),(785,4353927053986092474441),(789,314456719431473752424658894852),(791,62870636594534725597626501),(796,50583441154067),(803,477901376246550317024478961668),(804,6789226070776260657254),(805,468399103009824785),(806,1053962173263577112),(812,69826370822199),(817,1139531114798620820),(823,572010484829167686),(826,71335257271255916770066476),(833,9445804952204318916652),(837,837769590343122989),(841,633892403614634591978979000416),(842,454910296508039193),(844,8117274541696272703532),(850,17249067104),(852,141304358510688),(853,17249050720),(855,9445881512850846253100),(856,17248559200),(858,3911128627875431415874),(859,14499438098204019703812),(860,235228555994759613458237407236),(861,14647012050793696116740),(862,14794586003383372529668),(863,1071965574308085862),(864,1783450743219552262),(865,540385181999502115706661357786036221034500),(866,57181383401549),(868,973056536625205465882197803012),(869,14362271847),(870,9408681737044121247788),(871,1765436344710070278),(872,4460688068079215394915491723459994948917936146),(873,1805968741356404742),(874,9445881505702946807952),(875,160631556181250641397687499302824799502342),(876,11879563308),(877,8707894637617837539461),(879,3252503),(881,139101106634816),(882,3320801259330159706135),(883,7084387463660657369152),(884,139104127500388),(886,1053962173263970376),(887,6899875010021461950508),(888,995408229403279404),(889,3691192325),(891,2251609940123301666887350513639463),(893,5704744979),(894,14811038588914364519153670),(895,1139516821147558041),(897,77075773301490041740353689),(901,139102986444844),(902,89070240825351),(903,15906676954),(905,65894279507321682668453932),(906,15906676780),(907,1338772741642229448518014897012740),(908,828762947690086502),(909,56221544649710708374732844),(910,1783483732595408962),(911,106115154387040),(912,468429893161099269),(913,1837526928123854914),(914,9445795925764081000593),(916,450598),(917,1058442680462499884),(918,450582),(919,1135036311263821868),(920,572013784035156041),(922,463926292795432998),(923,900808995714924616),(925,5192821800122258492688246824927273),(926,53199008586589874149933100),(928,262470491963644309505084358662),(932,15906586668),(933,108863933456486),(934,2048768509300675169246986050379782),(935,102815277228076),(936,1026909785281298532),(937,905309847033094188),(938,2109620691987591973776025626656772),(939,288260065650212871),(940,129208187142246),(942,138551350501421),(944,6752301057431114416230),(945,463042168869555217831149330476),(946,138542827675693),(948,7969714099905612546103),(950,7342335617775384059989),(952,954868686333870134),(953,954852191243370580),(954,7969961822626277163154),(955,292173798576740436888661393412),(957,102258943959085),(958,842274297670320272),(959,38387896309796549945917471),(960,122608030015634),(962,8707655929244595298348),(963,12214337590),(964,819752450236145826),(965,1153027619828457632),(966,129205166882860),(967,1139539363417817152),(968,12953542800),(969,66498447057536491931598893),(970,71335294371918992561193056),(973,8117526747124300029996),(974,3355648005),(977,138542559223853),(978,76170481078503498654556257),(982,531472588476923935),(985,756693258285949060),(988,140754602934374),(990,12953460894),(992,12953501747),(994,109964518875305),(999,819744202422255670),(1001,59380406591561),(1002,8707655929794351112236),(1003,5192841618348624176098336503431264),(1005,9445872505653202387046),(1007,58337423065901253399879700),(1010,1153027619761102892),(1015,138549337931908),(1023,17114292368),(1032,17114259600),(1033,118780356374410377707036678),(1036,69825297080375),(1038,1450145),(1044,4021719004379605180441),(1047,12953510032),(1049,837769594772832323),(1050,31132275073019899883421700),(1052,70125667436400930001584260),(1059,1135007721545449496),(1063,9445777915213862264934),(1067,106115154255998),(1069,11879653534),(1071,163424709428498568361369796612),(1082,97318457319579),(1084,531481937547378695),(1088,11602029752402043787644045980056605914803732529156),(1089,633895425929192633554361434208),(1092,106115154321561),(1094,1787965339372404740),(1096,7416383839136856023180),(1098,1153061708313059424),(1099,163424709797464981081071755273),(1103,314473947251642101741538902022),(1105,534855083523274103454310801556),(1108,262470491963644302907209203716),(1110,70125372288515545213903001),(1111,95668317429913),(1112,140750441865369),(1113,3837377681477392310340),(1114,9445872506193293516825),(1115,139100435546166),(1116,1148518521636069513),(1119,1139541012483850294),(1120,9335106465118758625376),(1128,9445804950007913455774),(1133,43827361287577307082596356),(1134,572004985391734809),(1135,77379443796107674778837088),(1140,9445732883614561083488),(1145,423386749323370518),(1147,1153061707239194696),(1150,4381515518200931344485162485678121),(1151,77380586976267456704323604),(1152,9445602257235738886297),(1153,986398279959380026),(1155,77380586962749510794944532),(1156,534845713462633787400282103858),(1157,8670861484551158759465),(1158,491579),(1160,59380540940329),(1162,532539),(1164,53330676514841),(1167,8560118005452541993105),(1168,56628540227625),(1169,4353927053985891147849),(1171,129204898570342),(1173,35667370430758769427669033),(1177,9445804950007913652393),(1180,68916889258320926084333709),(1184,97318120980524),(1186,47834460618772),(1194,450580),(1197,6913040452),(1199,1026926275069509696),(1200,1153027619828400287),(1202,4686022498754931056681),(1206,1135026417404420182),(1219,468429892288585788),(1220,9445872507302469804233),(1223,8560118009301436801160),(1225,1026913080929976360),(1227,69822948237334),(1231,8523595827),(1254,468430989786742825),(1261,483373),(1262,67627213717605),(1263,119859250946199),(1264,141304223744096),(1265,47832447107097),(1266,531457195314110505),(1267,450567),(1268,9445795942808658911401),(1270,5704663065),(1273,3246955742287815188500),(1275,3726656682439263985684),(1277,3837377679278167588884),(1283,414379550068875332),(1285,968375087236694163),(1287,32644834507276465109377092),(1294,47832447205401),(1297,50583441154068),(1309,87045795246994351309627408),(1317,7248601189),(1322,4353827965997123420182),(1323,1153060608666148889),(1327,491575),(1329,633895425966095133300089233584),(1330,65288783381671362860032133),(1332,3800470659438259544099),(1333,8560284664479895593158),(1335,995415928669397190),(1336,131400163344502),(1339,1044961022464073892),(1341,468429892288667669),(1342,87421510385811),(1352,6912663593),(1356,139650460467345),(1367,15369666644),(1368,77378373718300619548393624),(1371,12885590080),(1372,6174711833),(1374,8191327264457341984921),(1375,9445881513400602067119),(1378,122604070322294),(1379,468429892288544793),(1380,59380608049172),(1381,59380608049203),(1392,140204645507126),(1393,69822948237350),(1400,2251510887994791519974630409420804),(1403,1053962173263904832),(1405,1139541013557887076),(1408,3579064689608527872017),(1409,2576128492272046993798200480104454),(1410,140754468700269),(1412,14765744287),(1414,3726638666390681493524),(1425,1148518521636069520),(1426,1053962173263822902),(1430,436899197540278292),(1431,954852741401976978),(1432,1053962173263708200),(1436,572022030372134943),(1443,5704736793),(1447,141304223744064),(1455,11274977320),(1459,819722210310119483),(1464,46733203972121),(1465,139104126533676),(1466,51682885672982),(1467,1139541012483932224),(1469,486445941139349529),(1470,140754468700365),(1471,138554170360012),(1474,138550948593749),(1475,138552693702808),(1476,468400752277266437),(1479,59380608049187),(1480,100063477383175),(1482,50583441154115),(1484,116561655046169),(1486,549471593823551514),(1488,1153052362330144913),(1492,140754603040990),(1496,58830852235309),(1501,572024230268117079),(1512,53330676514847),(1513,5704704025),(1515,53330676416537),(1516,4685909894469522219088),(1524,7969961822626277163157),(1526,1067461420562292834),(1532,468429892288585753),(1534,59380608049212),(1546,9335106465118356217914),(1559,468429892288585748),(1560,140754468831325),(1565,486444290798067732),(1566,3355648019),(1567,204819),(1576,125355601207443),(1594,5704744965),(1600,1139539363417530501),(1601,118210788843670),(1602,101167352037535),(1605,31435650374687562141933576),(1609,1153060608667132061),(1615,468429893161000965),(1619,56631627522121),(1632,77380034168466581625315493),(1636,4362526765),(1637,102266795687990),(1642,31435650374687562276347921),(1644,5838921753),(1650,1135017064038834245),(1651,1026937274548166740),(1652,1026937273474383893),(1658,125357748199465),(1662,1134996177076560021),(1664,1053962173935091798),(1666,9335106465118087782454),(1667,572013781484757033),(1672,12953501750),(1678,138550947881021),(1679,1053967671761666148),(1681,138551351525437),(1687,9445795942808658911377),(1694,15369683030),(1699,4362444820),(1707,16912957505),(1709,139104127500332),(1711,4362444841),(1712,729669461565677652),(1715,116560715481153),(1735,572010484829167638),(1743,531476438982516743)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475657 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9c30588950651 0x1aac17e85630ace 0xe9e6538d1e8653 0x13bc68086231a3d) (w 0x182c30f80ad0342 0x132447b86cb0d3a 0x158c32e88110652 0xbf4226845708a2)) (q (w 0x68615186ab0f72 0x68417ec55d0d0d 0xea459843298d56 0xe9c2cb818d0753) (w 0x133c37685a30b6a 0x64268838509a6 0x2ddc57d801b0022 0x197419486010c06))) (q (q (w 0xa8c0d0853b0a6e 0x165c2d383a88343 0x641c2840b031a 0x14dc5bb801b0022) (w 0xa8c35587b90b36 0x1b520c6c6030c02 0x14dc27e856b0162 0xa8c3558d1f0653)) (q (w 0x292c30085fb0342 0x4820c6c18d0bd2 0x642688b31070a 0xca21d3c01b0022) (w 0xa8c27181a10d56 0x1fda0c6c18d0c22 0x11d20d0c7eb0046 0xa8c04f81dd07ce)))) (q (q (q (w 0xca60c686ab08a2 0xea605681c909c1 0xea2167c2cf157d 0x63422882cf0652) (w 0x138c08b43298d56 0xca417e818d0546 0x63416781c90436 0x136217ec4510d56)) (q (w 0x138c08b85710a76 0x1aac16781c90436 0xbf40c6865f0546 0x6320e4c18d03c2) (w 0x1a6c32042cf83c2 0x63408b853d0f7a 0x1aac10d84e30d56 0x6340e481db0546))) (q (q (w 0x152437641c9859e 0x180457d85b50b52 0x6340f081168437 0x27b41264117852a) (w 0xb3e5fe8acb03c3 0x22fc52f87d30499 0x167c29883490dda 0x14dc57d821b059e)) (q (w 0x18043018295022e 0xa8c0c681c90bd2 0x134c1f241178d56 0x292c3768451046a) (w 0xe1457d85e90fa6 0x6c00880190706 0x636300865f0b46 0x2bec30185e9059d))))) (q (q (q (q (w 0x7860f08a5e8393 0x6360c681c90b3d 0x63435584e30d0d 0x86e6498026831b) (w 0x1f6a17ec2df0129 0x2402194c451046a 0x8dc15d43a983b6 0x158c26986410c8a)) (q (w 0x13dc1fc85c287cf 0x1aac194440b8be6 0x636151818c8653 0x1ba417e865d1141) (w 0x63435585af0b52 0x10562da86ec8547 0x191432e844d1a3e 0x6342d386ab05fa))) (q (q (w 0x106e151846905be 0x22fc215cbd30b3d 0x16d439b874b0242 0x6c0088019070a) (w 0x106c3008afb0b46 0xa8e0c682a308d2 0x1a1c300841515f5 0x6342d3846908de)) (q (w 0xa8e35582a30a12 0x16a437482fd1141 0x1aac32e82a30b5e 0x16c43fe42a3831a) (w 0x180404b42fd8b52 0x16d43f883291662 0x25e151818d0b6e 0x1aac04b86e90d0d)))) (q (q (q (w 0x1ff42288cf4812f 0x10562d386ab0aa2 0x16d459883290fe1 0x25c28684150b6e) (w 0x25e32e82a3031a 0xa8c04b865d05f9 0x11f44644097831a 0x295c2cf418d90d2)) (q (w 0x152c34342a38042 0x1aac28881f685fb 0x1aac1518329804e 0x197c0c682fd022e) (w 0x45c03d86ab0be6 0xfd44608b7c8547 0x1ec04b86ab0546 0xa543434097822e))) (q (q (w 0x25e32e80968547 0x9a151c6ab0545 0x8443141c38386 0x278c3b844158156) (w 0x28c3f582070456 0x219416785a90b6e 0xce41b7441b8256 0x28a1b7c18d0836)) (q (w 0xb3415081a11222 0xdbc29a84ef10ea 0x180c2f481ab0562 0x63434386330c52) (w 0x45c03d865d0cbe 0x686355809709fa 0x6340d084150b3d 0x1974343865f0c06)))))) (q (q (q (q (q (w 0x1ec355809709fa 0x840fb41a1822e 0x19740c680ab10c6 0x1ec355809709fa) (w 0xa8632f859f022e 0x11f4166cce7059d 0x131c29c841b10b6 0x18cc3eb85710ada)) (q (w 0x1a1c2f486290c6a 0x634150812b0342 0x25c27e865d0cbe 0xca408b807b0d56) (w 0x354030885c8343 0x18603d84c1031a 0xbf423e869510b9 0x1ec0c680610bd2))) (q (q (w 0x18c40514061898e 0x11c1e082310d0e 0x15a4246826708a2 0x13f429a86ab0ad6) (w 0x17a40d14231812e 0xadc3bd868710ba 0x13042638061031a 0x9c0fb81630462)) (q (w 0x45c03d86ab0cba 0x25c27e853509de 0x47c264849080c3 0x25c29a80610b3e) (w 0x11f40d1885c80c3 0x16d41674231831a 0xbf60c682311136 0xdbe2d385a9109d)))) (q (q (q (w 0x11441478267059e 0xa8403081a105fa 0x1ec355865d031a 0x9c04b8539022e) (w 0x17a417e84510ad2 0x25c27e865d0546 0xa8408b807b0d56 0x1aac04b84fd03ee)) (q (w 0x74c013428f8cbe 0xdbc19a869283a7 0x68414784d908a2 0x18415185e9059e) (w 0x63443180210b3e 0x25c27e865d0cbe 0xa8608b807b0d56 0x23400b80ff0f25))) (q (q (w 0xc9403880310406 0x14e42768561015a 0x16dc3f5822b0542 0xb3c2d3836f0b52) (w 0x136415184510bd2 0x6841fe80210b3e 0x13f432e818d051e 0x45c03d86ab012e)) (q (w 0xca4030865f10c6 0x180c077866280c3 0x11f46b382a3004e 0x45c03d865f00c2) (w 0x1392030c0970cba 0x336401385250a6a 0x11f46b3812b1062 0x10ac43140718156))))) (q (q (q (q (w 0x25c32e8071104a 0x236030811700f6 0x218c04680210651 0x45c03d818d00e2) (w 0x197c03080970cba 0x60405a808a8043 0x115c276802700c3 0x1c2c1fe85710ad6)) (q (w 0x25c27e802103b6 0x18d412440718d56 0x1aac34383770f7a 0x22e010809709fa) (w 0x23648885ab0fe1 0x23405aca910ff9 0x237c318862700b2 0xc740a0817f09da))) (q (q (w 0x22c43c3808b0bd2 0xef4013802f0d0e 0x76c29880710992 0x8438583650cba) (w 0x1c604b86ab09fa 0x49c19187c5092d 0x584417869306c6 0x184276816302ba)) (q (w 0xff408b87d708ae 0x22c038865f0e16 0x25c27e802103aa 0x2dc4428408b8d56) (w 0x2dc43f4408d8b3e 0x3bc2db8b7a81df 0x5c454c871f011a 0x13b4030817f0302)))) (q (q (q (w 0x17a404584510ada 0xff40ea802f0d0e 0x197c38583650cba 0x25c35584fd0042) (w 0xbe08b80710b3e 0x9a030c2cd1191 0xb04436402f805e 0x22e1d1802680e3)) (q (w 0x9a046c65f1731 0x234452409781fa 0x3be0e68026811b 0x9a07fc02f1149) (w 0x141401341178a66 0x57627f8026824f 0x1441d41718ada 0x23320d0c8d7031b))) (q (q (w 0x276c42a41cd805e 0x21b2101c33d03ab 0xfe42f34249805e 0x4463588110851f) (w 0x72150c4551a5d 0x1912151c4c70a6a 0xa843c842cd88ae 0xe6a167c6ad0c06)) (q (w 0x61401342fd8d62 0x189c31288ac864b 0x336066863a866b 0x146a1b7c2010e35) (w 0x9a1cdc3ff0812 0x1ea10fc0eb043e 0x1ac41d443a38952 0x14ec03d441585be))))))) (q (q (q (q (q (q (w 0x10ae2b988788837 0xada21fc6a500f5 0x1dca15bc365064e 0x146406b87130faa) (w 0xac40fb86030a0a 0x6dc032874f17ae 0x2334013802f0002 0x2abc05582b71096)) (q (w 0x103c209858880cb 0x103e13885e6864f 0xfd420381f50125 0x5dc1b682b101ae) (w 0x6dc03287f71232 0x2ac06482cb0e9e 0x212c1b280010cba 0xbc4668027056e))) (q (q (w 0x153437e4065919a 0xdb4418892b0432 0xd4c2d485730b2a 0x148434e87b90c16) (w 0x1a1c05784f10aae 0x12f46b380290ffe 0xbc34f8603036e 0x19403d8783119a)) (q (w 0x63c37240939192 0xb54140803c8157 0x1ec05f88cc807b 0x1b3401340bf80ca) (w 0x19403d81c11096 0x9c3a9889a8193 0x42459182070e6a 0x324418831b01e6)))) (q (q (q (w 0xb12064c06500f6 0x7bc1118703190a 0xed444d41778636 0x7d412a8227040e) (w 0x3cc0bb877300ce 0x5de16a85730636 0x2143c28bed0075 0x1dcc6b0806703ea)) (q (w 0x70442580270e9e 0x32416a81771062 0x1ec05f85a90ae6 0x232404987b500ca) (w 0x1a7c1a9873a8077 0x2454488884b119a 0x1fdc464806500f6 0x3204287403b8076))) (q (q (w 0x1b343a78773119a 0x1ec01d8d670ba2 0x9c04987b500ca 0x297c1a988308077) (w 0x19403d8d670672 0x13403d403b8076 0xee557803a809b 0xa32032c69f00f5)) (q (w 0x1e943174093833e 0x5ec05686d902c6 0x2fe457808504de 0xb1403f81f50525) (w 0x85c39440c9813a 0x1ee434e86191a0a 0x94419c80010a1e 0x1ea0bbc521004e))))) (q (q (q (q (w 0x128c367418f84f2 0xce428784f11026 0x67e1738a5f05fe 0x67a0dbc4f10a1d) (w 0x1ee4257854d0432 0x10c0c785210002 0x1a7430c8d04833f 0x1a1a0f7c50f0383)) (q (w 0x38433188bf0382 0x208c0f783390602 0x1ca20e0c001004e 0x245429081c1033e) (w 0x5de01d818f02ee 0x51c53281291055 0x18c3f3831f0b72 0x22bc13781b30192))) (q (q (w 0x3dc04280770ffe 0x22dc36687cf06aa 0x208c3b8876702e6 0x1ffa031c027104e) (w 0x6c415a40778d32 0xbec1b58369111a 0x30540fb833918ea 0x2ea41a9876b1082)) (q (w 0x9c0c781770002 0x32648a85210076 0x2154094c35300f5 0x67e52f883a82ef) (w 0xec19c813b02ee 0x2fc0c241b3922a 0xd543f788af010a 0x1d3c67e807b0d9a)))) (q (q (q (w 0x16cc08c87ee817f 0x2fc23e85271a7a 0x9c0d9874f19fa 0x215401d80230f7e) (w 0x1d8a064c0c9122a 0x6341a78351115e 0x4643f785b31a7a 0x1d3c05f8cfd08fa)) (q (w 0xec01187bf004e 0x2b8208ccd57017f 0x1ec48a88551992 0x46419c813b030b) (w 0xad41b441198076 0x63619c82fb111a 0x1fb20d9c33918ea 0xdf422380f31abe))) (q (q (w 0x8c1d084af0366 0x3cc11d875e8367 0xa401f80431b3e 0x7045e881b28383) (w 0x8c1d084af0672 0x143c0c741b38076 0x1abc16d88108383 0x77c38e41ef8002)) (q (w 0x77e59682ff13f6 0x70601d81b30381 0x2dd408188b9028d 0x55a0fac31b01e6) (w 0x320460a80a10402 0x7d46ad81ef0cba 0x288c0d5844101c2 0x13c428285570aaa)))))) (q (q (q (q (q (w 0xe840d989150382 0x32401384af0046 0x28601d8119031e 0x112432e84ad106d) (w 0x23c0d884110ab2 0x1d9c35b818d0e4e 0xbec52f82eb104e 0x12bc19c8c750df6)) (q (w 0xec0db818e811f 0x1b0436f80b882af 0x10e205cc215042e 0xe640898219021a) (w 0x1cb405c83f10dba 0x1742aa83d50e52 0x12bc01181570aae 0x39407682e70052))) (q (q (w 0x1dc3d540b98076 0x2e45ca884109e2 0xb9c4aa8b9101c2 0xd9448a808f00c6) (w 0xa401384af0046 0xec08c818f0192 0xc143b340638142 0x1fba020c0410086)) (q (w 0x117a03bc0fd01ea 0x2140c181970376 0x1dc09f87ef0f36 0xd94691874f0582) (w 0xcc40ca80270672 0x2143cd8183032e 0xb0403b813f0fde 0x9c1b28d230e9e)))) (q (q (q (w 0x6ec144408f8672 0x1dc09f87ef010a 0x162c13880270e9e 0x348c1608465011e) (w 0xd82047c33906ca 0x56c1a8817b0ffe 0x21404780a7013a 0xb0403b813f0fde)) (q (w 0xce41b28d230e9e 0x214144408f804e 0x1e3406b815b0fde 0x1d3c1ff840904e2) (w 0xd9469180270672 0x21c0b780ac8143 0x1a640de8b7f02b6 0x21e3a78cfd0506))) (q (q (w 0x21c28980bf0a65 0xd9469180270672 0x2dfa043c0a1011e 0x5ec0678163083a) (w 0x1b434c81cb05a6 0x1b63a78cfd0102 0x2b404282690329 0x1d3c0af815b0fde)) (q (w 0x144c03185328173 0x21c03680b9037a 0x1d3c0478cfd0142 0x9c19c83651a46) (w 0x197c031802e80db 0x2464036c06d010f 0x67a050c329011f 0x1fbc3cd8267069e))))) (q (q (q (q (w 0x21543a78077027e 0x23c285806d0142 0x245401380230076 0xdac0d682b480ef) (w 0x1b417d888d06d2 0x23c0108797111e 0x1dc6a380e706ca 0x1de29b807a8043)) (q (w 0x9a047c0f5004d 0xa7457840a18a2e 0x2fe01d88628173 0xea064c13b0075) (w 0x12fc04640d788fa 0x39e0fc86da811b 0x297a07ac5f309ed 0xb8439240fd80da))) (q (q (w 0x44e16a82be821b 0xaf2009c0150025 0xb7c214413b89a6 0x3ee17080fa827f) (w 0xc320abc4bf13e5 0x134c1ae416f88ba 0x63e33b87ac831b 0x248a0cac25b05f9)) (q (w 0x199434641978ce6 0x6ce4f386c8835b 0xf9a0dbc67306cd 0x21e436b41bb8aca) (w 0x6463388190837b 0x1ea08dc2f50235 0x1a9c03d41c18d46 0x7d630c807a83df)))) (q (q (q (w 0x1ea0fbc61f00f5 0xd0c03d41f98692 0x86629f807a8403 0x1ea111c35b00f5) (w 0xd2c03d422786b2 0x9561a6807a8477 0x1ea12dc35700f5 0xefc03d426786aa)) (q (w 0x9e6354807a84df 0x1ea141c53d00f5 0x1a24024407b8d3a 0xa2634485468093) (w 0xd8a14ec6890a89 0x57c01342b58d12 0x5860b0802682bf 0x9a0adc15b004d))) (q (q (w 0x58c013417582ea 0xade28c802682c7 0x9a041c083004d 0x72c01340f181e2) (w 0x7460e880268397 0x9a07bc0f7004d 0x214013407d80fa 0x5e60bc8026810b)) (q (w 0x9a040c081004d 0x5fc01341bf837e 0x60e0c1802682ff 0x9a0bec17d004d) (w 0x5ec01341818302 0x182c2df804c804f 0xa1e42d828682f7 0x2b20b8c1d302e1)))))))) (q (q (q (q (q (q (q (w 0x2c62b580b10386 0x5420e1ca911049 0x22a2034c06901ee 0xc0417d80ed05d6) (w 0xaf622d849a83a7 0xa7215fc16302fd 0xa7624981a7834e 0xcca160c9db107d)) (q (w 0xb16136816902c6 0xb2e07c822508f1 0x21a42db8b0517f9 0xb92169c0010cba) (w 0xaec03582a51742 0x2bdc07a85d10a82 0x8d441f8127056e 0x2ff442e82e90bd2))) (q (q (w 0x1dbc2db84ad05f6 0xb4c01780010472 0x197c05f42d38dc6 0xb4e43682d305b7) (w 0x2ada170c4190649 0x8d410e42e5840a 0xbae0408324843b 0xbd629081030b8d)) (q (w 0x12a0c0c0810301 0x106c24842fd8996 0x13435f43058982 0xcbc35c8690861b) (w 0x8d4296431f8cfa 0xcbe300821a8653 0x1c3425643398d5a 0xce400d80190022)))) (q (q (q (w 0x86c68f4339805e 0x1ab432e83390dd2 0x1bb219cc6ad07e6 0xce63568339065e) (w 0xf8a1a1c28113d1 0xbc19c85f31862 0x217c39443498d5a 0x6441d88cd50697)) (q (w 0x33a445887870816 0x18e45ca836501da 0x11a43fe84b91862 0x8b435685f3005e) (w 0xaec06685a70692 0x12e419c85f307fe 0xd26356865d005e 0x934174840f1095))) (q (q (w 0x48a1a6c30105fe 0x21ec1b2824d043e 0x31440b641238f06 0x2741a7c0270526) (w 0x190422c80c10196 0x384091840f05b2 0x19741a488c9069a 0xaec06685a708d2)) (q (w 0xce42f9802f07fe 0x1b0c38e40c18d5a 0x11b445883930f0e 0x16740728a7b085e) (w 0x30c455c822d0f5e 0x226c3f88029095e 0x304450877910e2 0x3d406682610b4e))))) (q (q (q (q (w 0x174c23482bb0be6 0xbc1b2833907fe 0x5fa060c6ad0cba 0x1c2c07789db1206) (w 0x38407581270f5e 0xc7407783768673 0x226c19c80c08693 0x2c4aa882a8673)) (q (w 0x66c0e885da869b 0xd363568339069a 0xd343f88cf511fd 0x228444d84af0672) (w 0xce6356865d005e 0x2b2441b833d10a1 0x180c2f4895505ba 0x48e3e98122869b))) (q (q (w 0x58c077812702fd 0x276c091885119d2 0x17a4301834d01c2 0xd3609386868247) (w 0x197467a86ad0246 0xd32091c3390182 0xd4e06083518d5a 0x74413b8b2f02fd)) (q (w 0x58c0b387910666 0xb7442842778812 0x8a41a4827719d2 0x49c3e987fd05be) (w 0x93406a42778d5a 0x17a430182771192 0x30419c812306a6 0xb7c1a440c18cba)))) (q (q (q (w 0x30632f80c081ab 0x48e1e581a70331 0xf941f5845500e9 0x2c94458874b09ae) (w 0xbc3568d01000a 0x69e32f80c1046a 0x16dc0e482a1105d 0x22c43a5864d1662)) (q (w 0x320a0e4c2350d5a 0x181c13980ad034a 0x10c41e081c90466 0xfec3a881a70b26) (w 0x8d420383850706 0x420d3c0c10cba 0x1ab42d081c9865e 0x135c1f242778182))) (q (q (w 0x18ec3c483c91162 0x18041cf83430c8a 0xbc35687db0022 0x9d416c42dd846a) (w 0x3d43c8863d054a 0x112c00882bb0be6 0x8d435682dd08aa 0x442a081c88023)) (q (w 0x1ab411a81a704ee 0x6a008c65f0182 0x1ab415d81a7865e 0x726060823500b2) (w 0xf2407a89890035 0x69a0f5c23503d6 0x8d40e481eb0a82 0x620d3c0c10d5a)))))) (q (q (q (q (q (w 0x8d43568541065e 0x7260d380110182 0x1ac3c8827b05b1 0x14bc2f980f50542) (w 0x1ab40e483c91312 0x1ae0d380c1046a 0x1d445882330135 0xd0c1e0842107d2)) (q (w 0x18044c482a10d0e 0x1ac3ac80190896 0x1ab40d38011001a 0x49c008c0c1046a) (w 0xf9401683ec80d7 0x3d6187878a805b 0x6740d3c1d10159 0x135c18980f5092e))) (q (q (w 0x1ac3438627005a 0x197432f802f1162 0x26c00883fd0d5a 0x30411a80590782) (w 0xddc3d983e880d7 0x171a07ac6290c4e 0x13a41f584d7034a 0x3d4150868700ea)) (q (w 0xc8c00b800f075e 0x197411a802f0466 0x1d61e083fd0d5a 0x60a07ac3510021) (w 0x340d2849709da 0xfa42118425006e 0xb426b868500d6 0xff402c80f50c4e)))) (q (q (q (w 0x30411a865d0022 0x137a01bc65f005e 0xdc125824512c2 0x197c356807505be) (w 0x1641e0809b0022 0xde03580c1046a 0x1ab41bb86290699 0xf0401b81c50022)) (q (w 0x1d6060823500b2 0x3c1d783350699 0xdc03a831d0466 0x26c02c83c100d6) (w 0x304356865d046a 0x3e00883fd0cbe 0xddc01bc19b034d 0x1ae35683c10c52))) (q (q (w 0xad203acb090f79 0x66c155882f0f22 0x28c03a83770652 0x4411a86ad00d6) (w 0x1ab41a686850182 0x2dc4426406b8022 0xe8419e80610cde 0x197401788b1062e)) (q (w 0xeec1d8865f0d5a 0x17a403580c1001e 0x13ba030c0f50c06 0x3d4008868502c6) (w 0x30400783bb0512 0x2743c84011805e 0xcb442640118022 0xbc1b28787000a))))) (q (q (q (q (w 0x30400783bb046a 0x1902007c01100c2 0xc8a008c601089e 0x32c3c383770ed2) (w 0x1904244848b018e 0xd9423485f30816 0x7e43de823b015a 0x13412a807b0a86)) (q (w 0x1ae017800f0d5a 0x16405d82810465 0x7e4035852f0036 0x1ef411d80ad0022) (w 0x1ab4007804d04aa 0x1ae394868a8023 0x81c03587291995 0x86438583bd0176))) (q (q (w 0x80403d801109d2 0x8ec056832903f2 0x3c02682550f7a 0x9543de40118d5a) (w 0x1d6297805880d7 0x109c017815d16fd 0x215446e88d68137 0x31e2688af68183)) (q (w 0x1d621f813d00e9 0x1ec2af81a911a1 0x1ac449940cb8502 0x2b207ac5cf08a2) (w 0x20ea0c1c2550476 0x26a0cdc80107ae 0x2444472409b8be2 0x6960178800833b)))) (q (q (q (w 0x283a0e2c41b00f5 0x23342da84b3071a 0x17a411288a511ca 0x26e04d802f09e2) (w 0x134c0628183018d 0x190c1c183e507d2 0x17f4297801b0032 0x10fc21385f10b92)) (q (w 0x2dfa062c09b08a2 0x2002063c02f084e 0x17a411a85cf033a 0x72601780c50136) (w 0x207400e84cd00e1 0x10fc40082870506 0xb20f5c02f08a2 0x12c0f584d3044a))) (q (q (w 0x114421f8643084e 0x32c40041eb8136 0x32e21f802f03d6 0x81c11e85b711c9) (w 0x190c158802f0146 0x67404d8451087e 0x1ac01785e90196 0x114421f81c90c86)) (q (w 0x7140ae80c50136 0x178406340a3887e 0xea051c15d0146 0x1faa01dc0c30046) (w 0x17a45bd40c385a6 0x26c07a88010b6e 0x23942138b7f0bc2 0x894466815d0e1e))))))) (q (q (q (q (q (q (w 0x1db446b40c5805e 0x244411a8195005a 0xbc46688e508a2 0x235c5258194818f) (w 0x7429080c7093e 0x233406287bf09a6 0x3d44008225021e 0x28c33285e90d62)) (q (w 0x2dfc2f0870f11ca 0x1144017842702ba 0x89406b409b8136 0x574387809b10da) (w 0x235a04dc02f0146 0xe34062ca07038a 0x10fc10e88a50966 0x894466809b09e2))) (q (q (w 0xe3445940c7805e 0x22942da80cb8966 0x35c43686b1043a 0x15f404d84f1018e) (w 0x31e0178225119a 0x31e06382bb022d 0x2152016ca6b0059 0x80c436415d867a)) (q (w 0x182c0fa819b01ae 0x80a0cac02f0afa 0xae447e419b805e 0xac44e6419d88a2) (w 0x6540cd86411076 0xbc40084650b52 0x67443681958d62 0x200422885730b52)))) (q (q (q (w 0x720cdc02f0b9e 0x35c0e7843f0836 0x6540cec86d00e2 0xbc2e7819b0096) (w 0x66e23284510afa 0x6520cec02f0339 0xb4025819d027e 0x31c2be809b0336)) (q (w 0xb6232811708a2 0x1efc46b845b0655 0xb424c84d3098e 0x2332016c02f09e2) (w 0xbc0168195844a 0x229465381948337 0x6560cd802f018e 0xb2a0cdc65f01ad))) (q (q (w 0x332437e419d85c2 0x20ec173818f07b2 0xda415880b70ec2 0x1b43cb866506d6) (w 0x229401c88d700e6 0xd9401087bf0b6a 0x2de2db88010b52 0x4020c7c657193d)) (q (w 0x2dc232802100da 0x66c4728797111e 0x243442a40b781ae 0x66e05b886d067a) (w 0x10bc645838b0da1 0x15c081824f0052 0x11c01488350612 0xb9c2b98c9f0786))))) (q (q (q (q (w 0x24e4192405788f6 0x894260810f0393 0x66e0cd819e83d7 0x215410cc33d1075) (w 0x1e42119c2e905ce 0x3bc0a842458102 0x120c00288d70996 0x2554070831d00e6)) (q (w 0x23320a8c0351076 0x1054256800512da 0x1e5c18481030296 0x255407082e7063a) (w 0x54445280351076 0x20ba0a5c0ef0052 0x3c40a38325017a 0x146a05ec8890632))) (q (q (w 0xac149414787fe 0xae03f8427083a 0x1fe02c81c50779 0x92e137828f0175) (w 0xf2c1dc8cd51149 0x84c0d9871111ae 0x6ce0858103111e 0x472109c0fd1075)) (q (w 0x190208ec4c90506 0x12945ec424f88aa 0x9de0ed83c484eb 0xb6a13dc6b11161) (w 0x33414087eb0b72 0x21b401785f30002 0x1dbc42c886910ba 0x2dc066c2bb07fe)))) (q (q (q (w 0x30c413a42898b42 0x43ed8441051f 0x8d4436802f0be6 0x2dc14480cd10ca) (w 0xa2604080ac819b 0x69a0eec1dd0a3d 0x20ba0d3c33f0bb2 0xf3a150c4d503a2)) (q (w 0x2e418f42a5846a 0xaae10588a88173 0x15602a88970615 0xaee30583d70099) (w 0x101a02ac12d00a9 0x20404280ad14fa 0xa4c135817902ea 0x21616c872b0516))) (q (q (w 0x1eec25b8ce90459 0x35405a412d9192 0x2d600888b1106e 0x1e42096c65f025a) (w 0x4b20bac1630302 0x49c15f417996e6 0x20dc4aa80e10dd2 0x4b43dd80ef067a)) (q (w 0x4b60bc833710a2 0x27b4173833d106d 0x93419b8851025a 0x81404c412d82f2) (w 0x26609680b50f76 0x26205ac1a702e9 0x197c03140998d5a 0x2640438868825b)))))) (q (q (q (q (q (w 0x3e40ce408791ca 0xb1a04cc225099e 0x9b4279417584aa 0x57c28d86f10056) (w 0x204192802702c6 0x6fc13380ac8057 0x98c0c141798396 0x6fe20d8abc833b)) (q (w 0x6320e5c5910131 0xb2436c818d8506 0x7bc1948182845b 0x52420d80dc84c7) (w 0xa2419240dd8ad6 0x2b20a4c25b04ce 0x160212dc26704b6 0xe342da8c3b0e9a))) (q (q (w 0x7d42ee426b8966 0x1dc24e809b074e 0x114400e85710506 0x72a00ec4d3087e) (w 0x72e11281cf087e 0x15ac3e984d310b9 0x17a410480bf00ee 0x278414a86870cbe)) (q (w 0x261a104c1cf10da 0x4bc452426d8b6e 0xbc0e588cd04da 0x4be043820900da) (w 0x312104c3bb0495 0x4bc0d240c589e2 0xef44858b7e825f 0x15ac21a841b00ee)))) (q (q (q (w 0x2ea125c43f005e 0x13241de823d040e 0x329c063804d0496 0x2ee01785b7114a) (w 0x134c228802d0ae1 0x1e02016c43f0176 0x5f4056800d04ce 0x106422b8283075a)) (q (w 0x16442b8856b086a 0x89407c84cf0596 0x21b415c802d017e 0x73c043802f087e) (w 0x2fa016c1a5025e 0x1a1c32f85e916f6 0x1ea443689e1052a 0x2ee04385b7005a))) (q (q (w 0x84097c59f0f7d 0x1e8205dc02d0176 0xb405d87eb0042 0x2ee2698484805b) (w 0x6320bec4b7120d 0x7d40e240a7814e 0x69611180ac831b 0x28c3a480770ad1)) (q (w 0x92e026868280ef 0x1afa141c22b0619 0x73c04c42898456 0x1340538286852b) (w 0x4f43a4428788a2 0x127c0bd81b70d06 0x760e7801c827b 0x7445285b50279))))) (q (q (q (q (w 0x25200ec23900da 0xb54269845100ee 0x2fc00e88d680ef 0x10fc05f8023025e) (w 0x2560ec88e8803b 0x13405680470239 0x1dc0e2809503ee 0x7421f84c90836)) (q (w 0x4bc043802d0492 0x7612480bf0046 0x1de02682810c85 0x297a04ac43f050d) (w 0xa2208ec83b0eca 0xf0c653817b077a 0x29c0258648827b 0x4f445280730242))) (q (q (w 0x47418d88d7087e 0x29e0438249005a 0x29c23d80f30239 0x7405f8249005a) (w 0x92405f8023025e 0xb610b88a8803b 0x1efc0e5802f0039 0x7601782490042)) (q (w 0x372053c2d91561 0xb2c2b8817f07be 0x9e426780f90132 0x376112801d021e) (w 0x374191817506ed 0x37600e810f04f2 0x3c40a087810161 0xddc04083250302)))) (q (q (q (w 0x9540c1823b058e 0x2c608782790402 0x127c0378ce5140d 0x106c2af88d7019e) (w 0x9bc062406f89e2 0x22941c684b3194e 0x20408b806f0276 0x9540c180b1058e)) (q (w 0x37446681db04f2 0x4bc043801d0606 0x21543d18a5e80df 0x1bc00e82010163) (w 0xd940fc878680df 0x20ea037c06f003a 0xf7404640c583f2 0x42c479408d8932))) (q (q (w 0x148420d88d70956 0xc1446640dd9076 0x1ddc18480e90206 0x2341778a1d11ae) (w 0x8040c18855015e 0x19ac2db888f04f2 0x21c00e883b01ba 0x740fc806f1002)) (q (w 0x604054832480df 0x5c45bf408d8102 0x94c20d818d08c6 0x115c50e80cf11ae) (w 0xc743df82790102 0xdcc0c1806f05ce 0x8040ea801d06e2 0x60a054c83b003a))))))))) (q (q (q (q (q (q (q (q (w 0x74037827903ba 0xbc00e81f90152 0x1be08c886c803b 0x20444840a9803a) (w 0x42e031801c81bb 0x21c03685b70201 0x2a4447879708ca 0x21b2080c80110da)) (q (w 0x40608081198042 0xc1c43282070629 0x2e3c2c185750482 0x70c42e802910b2) (w 0x11b41c982e7095a 0x2554072875514f6 0x12bc2ce876f104a 0x82c201411d8b6e))) (q (q (w 0x179c43282610482 0x21643b7820904de 0x522090c82510ba 0x46c09a413b82f2) (w 0x4843c7813b107e 0x17a42bf865b0bae 0xb9c52f802910b2 0x29ec236839301c2)) (q (w 0x20944aa80e50eaa 0x16dc257859d0ede 0x219415d8592826b 0x4d408e413b8482) (w 0x1dbc25687a90386 0x155c02e8a3a823b 0x123c29084e702aa 0x219408f84cb0776)))) (q (q (q (w 0x1c241db833b08c2 0x22a400487110dd6 0x193c2ba80e51026 0x2b241c9846b08ce) (w 0x292c5c785890b06 0x2174014885917fa 0x12bc2ce876f095a 0x1a041fb40098b6e)) (q (w 0x5941c9857f0cb6 0x39453d875508da 0x21643b782e905fe 0x16dc257859d0052) (w 0x20fa004c7a90012 0xb6c08e80090252 0x26080801d010e 0x21643b78b8f0275))) (q (q (w 0x1762db8bb110ba 0x2d3c08ec78f0d0d 0xe4c02e85e90242 0x39453d875508da) (w 0x20940e182e712aa 0x2ec42ce876f095a 0x20fc09485b7095e 0x21c00482db13b6)) (q (w 0x150a004c101003a 0x1760fa807b0446 0x47e03d81a9054d 0xb6c232810b0011) (w 0x4b400e40098202 0x180c52b82da8217 0x8c16d4121969e 0x240808121026b))))) (q (q (q (q (w 0x4ee075817c8243 0x934172413d969e 0x48409a813d0283 0x2608080870012) (w 0x7432f80630fd5 0x2192004c0090202 0x4243f741018072 0x1340b5822b007a)) (q (w 0x426079847b0636 0xa6c0dc81b10df9 0x1e5c0cb836b06d2 0x4242d484330ae6) (w 0x3f441d80f300da 0x1e5c3df80a908ca 0x2411c801d010e 0x86436802110da))) (q (q (w 0x2a61738217060d 0x1a1c3c781f5023d 0x3ce1818603169e 0x1a1c3c7812700b9) (w 0x2094310847b0c06 0x1765a7823901e6 0x2fa079c0f30041 0x4a432f883f168e)) (q (w 0x17407988250f52 0x1760108009003a 0x5bc50784f504d5 0x172079c4af071a) (w 0x8600e8021025a 0x8202ec10110b9 0x42c07ec86d030a 0x43412d883e8203)))) (q (q (q (w 0x292c52f85e9066e 0x99c160410980ca 0x3ec03d81a9015a 0x12b442e8109009a) (w 0x1922084c0650ede 0x89c123410b8446 0x12c01080090446 0x2418d80730216)) (q (w 0xef465382828097 0x188423d804b10ba 0x8e400e8109104a 0x8408080fd0012) (w 0x3f432f80bf010e 0x12e5e987a88043 0x42652585e914ad 0x13407d82270349))) (q (q (w 0x217402588250212 0x1943d4876f095a 0x3f4004808705b6 0x2600e80210202) (w 0xfa2010c98f0285 0x792025c3ef05fa 0x173c0104065842e 0xc7401a82df01f7)) (q (w 0x1fa207ec00900e6 0x297c54883370402 0x40600483650f0e 0x3f600480fd03f2) (w 0x9540c187bd049d 0x12b412682fa8217 0x22c43f8875f0f82 0x3f400e81c10746)))))) (q (q (q (q (q (w 0x402086c009010e 0x2411c81c11162 0xe8c4004101821a 0xf1c42b883a821b) (w 0x40408688a512b6 0x3f607e8009010e 0x297c19b82010f4d 0x4061b283a10f0e)) (q (w 0xc0443c821f0865 0x404084810d849a 0x199c2d4857306ca 0x2404380fd0382) (w 0x15cc09d810c81fb 0x2152080c6670b52 0x3f4086c9db0402 0x7440c140fd8012))) (q (q (w 0x22090c377023f 0x98a07ec0fd0022 0x354400406b80d6 0x3f4086800881ab) (w 0x229416f826281fb 0x1aa094c04d1002 0x7d4660406b809a 0x42c11b4085810a)) (q (w 0x60c0fa8ba10217 0x180c10d834d1662 0x241d181c101fa 0x482096c0090022) (w 0x60a042c2d1010a 0x80404286750102 0x704301870b0476 0x4243d0408585a2)))) (q (q (q (w 0x21c04287f7026b 0x4b400481c101fa 0x18f2042c0090022 0xb643c382bb0216) (w 0x1f9411c83650c06 0x42e00481c101fa 0x60c1638081069d 0x3f4004820104aa)) (q (w 0x440858084825b 0x5d4090410b8012 0xc8a0a1c1c1027b 0x8e4085814303f2) (w 0x21607e8009010a 0x98a085c2d10691 0x2294548804d05b2 0x20043f284ad1076))) (q (q (w 0x60a0a1c7970216 0x27b43df414991b6 0x55641d82e7119a 0x20041688121062e) (w 0xba444681e882cb 0x8144f6839502d7 0x1efc0b285b7158e 0x223c3cb83650286)) (q (w 0x21c04281ef119a 0x21607e8009003a 0xd418e819d1075 0x1d24096414381de) (w 0x60c04083250a02 0x197c07c814301de 0x4b600480fd010a 0x50e39484b50e59))))) (q (q (q (q (w 0xb9c447879d0291 0x1efc09083171076 0x23403d414985a2 0x1d2408f84590a02) (w 0x92c10083c3083e 0xb44094804d00ee 0x4b400e81491002 0x3f4042865f1002)) (q (w 0x7600481ef0012 0x90c0c389e500a9 0x80415882c710aa 0x7bc014888f0242) (w 0xc0c4aa86f30646 0x1efc61f85b70472 0x24096801d018a 0x21c042865f01fa))) (q (q (w 0x760f7813c8013 0x20433a839b0649 0x1560c1823b06e6 0x1de28084ed02fd) (w 0x21c2ba88810d21 0xb42d6407b8012 0x11ac32d8555085e 0xb9c4aa80e514f6)) (q (w 0x16a425781390ae6 0xb604380090cca 0x1104016828f0c41 0x21742e780730096) (w 0x17ac4af8ca7070e 0x21c52585e90bda 0x43f588590ede 0x21b416d8009005e)))) (q (q (q (w 0x22a2016c009016e 0x39413e842f00ca 0x17b4173895514be 0x15cc43c8a4b0bd6) (w 0x16a44ad837b0272 0x12e04380090cca 0xc6440086ad0f15 0x52a042c0ef006a)) (q (w 0x12c5af82fb049a 0x352046c0870012 0x35601780c58d62 0x2143e08787011a) (w 0xb600480b7005a 0x2174256824d14bd 0x2400288650072 0x1b9a01cc76f010e))) (q (q (w 0x8ac18d891f0efa 0xa0401c88250c42 0x2405b886d0fd6 0x12b40a888a48073) (w 0x2363cb8009010e 0x3f626282291145 0x235c04688cd01f2 0x1e1c4008005063a)) (q (w 0xe40778085001e 0xb60168009016e 0xb401780c510d9 0xb6a016c009016e) (w 0x21b430d80010212 0xe60048087016e 0xe5c35e86bb00ad 0x233425e80e300ca))))))) (q (q (q (q (q (q (w 0x12c12687bf11ae 0xdec02082fb04fa 0x25544ad85ed004a 0xc0c17380051496) (w 0x2404385a90ae6 0x1ab408483a0804b 0x1efc07581de8097 0x17ac43c837f0096)) (q (w 0x11942578a4b0bda 0x212a025c5a90ae6 0x28417d833d05d2 0x15e356824d0d0e) (w 0x15c0cd87a302b9 0x1e1c0258a4b0bd2 0x2dc3328039004a 0x15e043802d0012))) (q (q (w 0x256c42a83910c8d 0x8942c888a513b6 0x223c17389ed119a 0x196358810f005e) (w 0x2004032871f0f0d 0x15c017812f10da 0xb400480b7010e 0x21b40f0861a80af)) (q (w 0x1961738009016e 0x130c09181670ee9 0xe2c03d40858776 0x19944ee85830b12) (w 0x23604385b50012 0xee410a84bb113d 0xe04388812503ca 0x2421b871d1152)))) (q (q (q (w 0x31604385ed05ce 0x196c31f84410819 0x19ec1e6807b0c16 0x17a42f6827d018a) (w 0x22942da8bb1011a 0x233442a80e3010a 0xbec4ed89550f3a 0xa0425e810717a6)) (q (w 0x20043df88d705be 0x1940078797111e 0x199418182e7000a 0x8c2032c009010e) (w 0x17a405f85870c1e 0xa043c786870cbe 0x33430d88250002 0x2405b886d0fd6))) (q (q (w 0x3c101878680f7 0x2405b806500f6 0x235a032c057005a 0x255450e80e103d6) (w 0x8cc5e988cd0222 0xbc00480b710da 0x20ea03dc087018e 0x21b4400807b0e3e)) (q (w 0x15c032802f025e 0xb600480b7005a 0x22a413e82f914d1 0x241c217863903a6) (w 0x2fc27884af0e42 0x21b4000865f0d0e 0x15cc43c8bb1016e 0x24442f685e90b6e))))) (q (q (q (q (w 0x244ad837b0cca 0x1ab44584057810e 0x1e1c03dc15d00cb 0x276c05b8a9100ae) (w 0x40417140578012 0x8341cb40858d5a 0x10cc1a0823d1712 0x17b42db857310f2)) (q (w 0x267a046cc3f1222 0x20a415982fb1606 0x1efc325808d052e 0x2ec405b804b010a) (w 0x17b42db857310f2 0x256c1bd86651222 0x943c380870012 0x2405b80570072))) (q (q (w 0x162426e8136804b 0x17a42a980e50b06 0x1a1c25789070b3a 0xb4c000878f049a) (w 0x2dc436876f019a 0x9400480870b6e 0xe4c155843c8073 0x2294217846d0996)) (q (w 0x16740728a7b0eaa 0x21c2db84af095a 0x235c070888f0cca 0x662025c009000a) (w 0xf4202bc12300ee 0x12c46684c513ba 0x1446b8bb10082 0x1f0417f80b70f0e)))) (q (q (q (w 0x21c4ed85b700f6 0xe4012800f01de 0x14c0a140778012 0x229403b827f0486) (w 0x235c02588cd00ae 0xbec17f800501c2 0x1f043c38041111e 0x276c05b807b001e)) (q (w 0x21c2db80091762 0xe4077812b004a 0x504000813a8073 0x2dc043886d0c36) (w 0x1bcc3bb404b8012 0x1e1a029c66505ce 0x21543258053067a 0x2dc007888f0f7e))) (q (q (w 0x2404389db0b6e 0x9601c804b004a 0x1e440f6807d0fdd 0x8f4198815f040e) (w 0x9fc192885502fe 0x2c343e987a301c2 0xbc2db84b304da 0x2644664039832a)) (q (w 0x6540a788a50072 0x8e40ff8087005e 0xb40128249039e 0x22201cc009016e) (w 0xbc4ed885508ee 0x92401c804b8472 0x2405b802d004a 0x40c6c78846804b)))))) (q (q (q (q (q (w 0x206417a8996805b 0x1de33e85f88073 0x42a03ec1050509 0xaa402440858d5a) (w 0x81c1bc8258811b 0x182c24385950762 0x1cc2e784cb08e6 0x217443286030002)) (q (w 0x199406b802510da 0x21c2d485730012 0x229437f88448133 0x31e03980fa818b) (w 0xc0c0128941018a 0x85c05c40c5863a 0x2d9c17b89971672 0x31433e8ae30cb2))) (q (q (w 0x250433285730132 0x104002802501ae 0x21c00483e10606 0x9cc452409985ce) (w 0xc74008803d11ae 0x35c012809900ba 0x42201ec009000a 0x21c436861b0002)) (q (w 0xb3c3d3405d8012 0x1efc3d785cf01a6 0x27b404cc0250012 0x47202ec2e700ba) (w 0x21b406686030002 0x26205cc009004a 0xf402e80b917a6 0x3ca01ec00901ae)))) (q (q (q (w 0xf202ec0870b6a 0x21c1818041095a 0x81c20081ac807b 0x1d8412e860b0b52) (w 0x173c18d852708e6 0x1884301800100e6 0x94436885d104a 0x3a020c009010e)) (q (w 0xd441d882b018e 0x1060048041063a 0x186c30180011169 0x94257800910da) (w 0x19e433e84808173 0xbfa062c0250012 0xa84000819b02d6 0x1f7c098837f0272))) (q (q (w 0x2640758787062e 0x12bc04380410172 0x9400480d71282 0x30c415e4041807a) (w 0x26643686210002 0x17a404c80350f0d 0xe34095875700ba 0x3ac0d7405d810e)) (q (w 0x21b430d86030002 0x2660128009010e 0xa840008bf90f7d 0x17404c8787062e) (w 0x9401e80410b6a 0xf6004808701ae 0x110c45483931325 0x10bc59885230ba6))))) (q (q (q (q (w 0x1d7c3f682b7024e 0x16a42b980250e16 0x199404387eb001e 0x243f380050ff2) (w 0x1417387f90996 0x18e435687e50fce 0x4e4012870b09e2 0x243f5800f095e)) (q (w 0x4d40434041810e 0x176004800f0d5a 0x17402084ad0fe1 0xf43af88010fd6) (w 0xf600480d7010e 0x19640d5800b1061 0x182c220884b0ab6 0x173c2398609059e))) (q (q (w 0x13c4301800901ae 0x2fc35680250e16 0x29bc14e848c8083 0x6ac18b84d480bb) (w 0x231400284a71062 0x10402384db00ba 0x13c4042842d0f6a 0x1fdc38586ad001e)) (q (w 0x9401e88cd017e 0x9945ce403d8012 0x11c5f481ea8083 0x287446b40858982) (w 0x20ec17380850133 0x2dfa042c02f0f7e 0x220a05cc02f09f6 0x31e3588507089a)))) (q (q (q (w 0x13ec05c87490f29 0xa0401284c1018e 0xb9c04580850132 0xbc3df871f1076) (w 0x92440086b10216 0xbc0128009016e 0xad415785dc810b 0x9400481a90abe)) (q (w 0x23c04b87ee8133 0x31e12283248173 0xbfc3e782e902e5 0x38404b808f12aa) (w 0x31c060408f804a 0x43c04781eb0cbe 0x9400482250f0e 0x242047c12f06ca))) (q (q (w 0x55c64f8299111a 0xdec012829708e2 0x21c2db86570b0a 0x246238804305fe) (w 0x43c1928081105d 0x3fc04880e1044a 0x4bc0428025011e 0x53c14a40858116)) (q (w 0x922042c085044a 0x214045c009016e 0x23e25b89f6810b 0x4fc45285b5185d) (w 0xad2048c02f0bd2 0x15b415787490a72 0x3fc22880f5027e 0x21c27880910346)))))))) (q (q (q (q (q (q (w 0x3ac087800b0012 0x1ac416c83a9025e 0xa8c531400b804a 0x131c22885cf0ae2) (w 0x128404788d701fe 0x97a047c0eb005e 0x68c3c880ff0102 0x3ac04780910016)) (q (w 0x1ac440083a9025e 0x94043802f05b2 0x21406b8249021e 0x4c40b5400b8012) (w 0x3a407589ed040a 0x21c2db8025096e 0x2406b888f011f 0xbc005812f010a))) (q (q (w 0x1be42ba80408123 0x1aec4f2858502a6 0x394076811b02fe 0xe341368c2f01c2) (w 0x16dc332814f114a 0x19f44478797021e 0x35c35887e50f0e 0x2440128009010a)) (q (w 0x2292020c0870016 0x6ec13b84510196 0x13c408b809b0132 0xb6435887e50082) (w 0x16dc11c802510aa 0x2e04880870016 0x329c2b8872f022d 0x22440eb88a5028a)))) (q (q (q (w 0x224122879108ae 0xbc00582d90d62 0x43c01280870122 0x1bdc5ce400b8116) (w 0x940048ae30cb2 0x2c04281cc8083 0xbb407282fe8017 0x82c1788306810b)) (q (w 0xcec38286bb0117 0x942ce8a5f01ca 0x119401e85b701ae 0x2c3328087095e) (w 0x2e72048c9550012 0x10bc05580410bbe 0x279432c89971a0e 0x1433280910cfa))) (q (q (w 0x2c232803d0012 0x2406b8787011e 0x1060058465007a 0x1043cb8045001d) (w 0x119401e80d70f0e 0x2292007c0090016 0x20bc04088910b72 0x2c232803d01de)) (q (w 0x9416c800f010e 0x10404787be8083 0x2c232803d01ae 0x1941d040418012) (w 0x35c020808f008b 0x240058465007a 0x10ac0304041801e 0xf42db80410f2e))))) (q (q (q (q (w 0x1994043800b08ca 0x1c2a007c00f0012 0x3c4478b9509e2 0x3e00584af004a) (w 0x74c06280070875 0x3341c988a90e46 0x1e3c217846d0ba6 0x241c343875514f6)) (q (w 0x16dc2ce8001010a 0x21c00584af007a 0x180c3b788590cca 0x119406b800f10da) (w 0x1e1a000c0250012 0x2c0048365000a 0x33543698706800f 0x6441d8833b041e))) (q (q (w 0x13c402e82fb087a 0x22940e482e70972 0x3e426280570622 0x3bc466883b11ae) (w 0x199401283650002 0x21c2db800b0012 0x8fa003c7bf000e 0x16dc003803f0086)) (q (w 0xf40054007810e 0x235c18e80fc801f 0x2c004800516be 0x3c07c80ef0002) (w 0x1efc00383650f0e 0x446640078022 0x1c64628871a807f 0x9c28089df02da)))) (q (q (q (w 0x20bc1a38081064a 0x3e419e82d9068a 0x940778319006a 0x44003803f0f7e) (w 0x20c4548800e800f 0x2a443c3400f8002 0x2422020c00706ca 0x200446b831d098a)) (q (w 0x104688800505ce 0x19b400580ef01f2 0x1efc003800f0012 0x20c4548803c801f) (w 0x3c00580010cbe 0x2843854007800e 0x3400b836e801f 0xc94013850102da))) (q (q (w 0xd1441783470102 0xcf401f80f905b2 0x1c01280ef006a 0x1e00380450f7e) (w 0x171405c81a7018d 0x5e2ea871c801b 0x2004006872f0a25 0x71c00b400d804a)) (q (w 0x15dc1d88583024a 0x229414884970b6a 0xa7c08181050a42 0x265c40c8039085e) (w 0x3442a867d0cb2 0x1e5c25e86650002 0xb9c3ce800511ae 0xfc41d80090016)))))) (w 0x6c007010e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1867861),(2,69825498636343),(3,15302402072),(4,1867902),(5,1867872),(6,76170739220314040048304168),(7,139102516682796),(8,16980123750),(9,1153050712592744550),(10,15638241382),(12,128657491853459),(13,128657491853475),(14,106115221143596),(16,70124486759219517795139687),(17,5704785945),(18,1867821),(19,87971266199692),(20,119),(21,5111692163220653989626438203744300),(22,76169078824165984933945368),(23,2072672),(26,106115154387097),(27,12953436321),(29,116558434132033),(30,125358553440296),(31,16913301716),(35,13423403111),(36,1076488965479981159),(37,869278297409036329),(38,16040050790),(41,4685770262536953995280),(42,343043842382530363240527253364864854007852),(44,130857454583910),(47,8449514115398290841644),(49,14227873857),(52,7969898764533436194949),(53,110513871634534),(54,532541),(55,138552693751905),(56,138552693751960),(58,71939720388244204157714528),(59,4686004473359829000247),(60,900812294652502148),(61,106115154255930),(62,122515942996420459395015581964159135301636),(63,77380034150460426097049696),(64,9731940396),(65,13758505101),(66,696339),(67,1867876),(68,106115422945376),(69,64874877362211),(70,1076488965278654567),(73,584362711161498060632718368812),(74,7416352310089361440864),(77,15906611296),(81,130306959982688),(82,8080435104440829116518),(83,77378373718296220964945964),(84,64878098702371),(86,11678236816),(88,138550947799085),(89,57177356419089),(90,990912327498293292),(91,15301861441),(92,138552760615061),(93,9445723868168969199712),(94,8117436687775868043411),(95,14228652116),(97,864783494277496892),(98,68913310022441747842859069),(99,8117436689975361044524),(100,116556755902524),(106,106113140523048),(108,7969822190145161552008),(109,8634058123377506631851),(110,7416383839136856023084),(115,1062975419631083653),(119,12953329817),(120,10268876947),(123,10268876933),(127,13422559304),(134,138551418142765),(135,12953329760),(137,1153047412648255532),(138,5638727773255976118991888419274760),(139,15705284704),(140,16913006617),(146,65965413987461547400737329299561955332),(151,10201333784),(153,3579064689608527888401),(159,1062960025931423840),(163,9298217480572712419425),(166,60755311598652749063069798),(167,990902431893364832),(170,138552693670040),(172,584360897698986167643012915244),(173,12550660251),(176,14698111123),(177,14698373275),(179,120409073803309),(180,119859318120492),(187,138550747054138),(191,120957017735316),(193,12953190526),(196,70126146975193350909665413),(197,116561655931021),(199,468429891483099141),(200,4685909894469521956895),(204,999917329072070758),(207,16912924732),(208,1135024766056390753),(214,69827176546398),(217,23021025977955923591312393955707145230251427241988),(218,31435650392710205176750097),(222,19608344260406572436241149817239355408),(223,65289927250955012343316576),(231,10805780576),(234,16912957485),(235,7674714813513627435144),(247,17248559230),(249,125905155678252),(252,12953510014),(253,125905155432492),(254,756695457980252205),(256,12953542782),(257,138551418609709),(265,16912924737),(268,138551418642486),(270,9445804952206466400352),(272,70126146939164004134969480),(278,77378668843675153561550892),(279,954878033189175392),(282,15638012006),(285,12953444478),(290,106115422593068),(296,491555),(298,12953313406),(308,102816082649132),(312,129205167022124),(314,572010485164728400),(317,106115154255968),(320,15637749862),(325,1062946280492531756),(326,8707655929794820931628),(329,1062946280089681964),(336,1153027619828457516),(338,7933005245047116709943),(353,463922444504809545),(354,12550692908),(358,9445795942806511034464),(360,106114751733804),(362,11879653420),(363,106114751537196),(364,12953460780),(373,990879888885030956),(377,572024230805086315),(394,118210990227558),(400,1031411185482768428),(402,120957017686156),(403,57181383303245),(406,1044904939383906359),(421,19949305350153568038027268),(431,3959873581),(449,108312768168068),(469,954875284611965060),(477,118210990497894),(478,14362935495),(480,16040452198),(493,9445795941158921568352),(507,4021867639112307589164),(508,100067035119783),(514,120407396073604),(515,129203489095812),(522,106114214731872),(534,116558433886297),(535,69826908004443),(543,17248010336),(552,14027399264),(555,14026940512),(575,8560181062994285076582),(600,138550679609369),(611,119311441666144),(612,119311441272928),(617,119310501748832),(641,125905424130092),(649,15705284821),(653,9298154428528259072097),(654,9298154425228448768153),(672,129208186880102),(693,9445732885817342558304),(695,125907236102188),(716,8707894634869057962028),(722,69218936178212807294337126),(734,1071984269093052518),(762,15906725932),(763,1058471818325942316),(767,1153052361860161737),(770,15906480172),(779,69217792367483099657945190),(789,314456719431473752424658894852),(826,71335257271255916770066476),(856,17248559200),(858,3911128627875431415874),(861,14647012050793696116740),(864,1783450743219552262),(866,57181383401549),(879,3252503),(887,6899875010021461950508),(889,3691192325),(893,5704744979),(901,139102986444844),(903,15906676954),(906,15906676780),(907,1338772741642229448518014897012740),(908,828762947690086502),(910,1783483732595408962),(911,106115154387040),(916,450598),(920,572013784035156041),(926,53199008586589874149933100),(928,262470491963644309505084358662),(942,138551350501421),(946,138542827675693),(959,38387896309796549945917471),(963,12214337590),(968,12953542800),(974,3355648005),(977,138542559223853),(990,12953460894),(1007,58337423065901253399879700),(1010,1153027619761102892),(1015,138549337931908),(1047,12953510032),(1049,837769594772832323),(1052,70125667436400930001584260),(1071,163424709428498568361369796612),(1088,11602029752402043787644045980056605914803732529156),(1089,633895425929192633554361434208),(1160,59380540940329),(1167,8560118005452541993105),(1168,56628540227625),(1171,129204898570342),(1186,47834460618772),(1194,450580),(1197,6913040452),(1202,4686022498754931056681),(1227,69822948237334),(1261,483373),(1270,5704663065),(1285,968375087236694163),(1294,47832447205401),(1317,7248601189),(1322,4353827965997123420182),(1336,131400163344502),(1339,1044961022464073892),(1352,6912663593),(1378,122604070322294),(1408,3579064689608527872017),(1471,138554170360012),(1474,138550948593749),(1475,138552693702808),(1501,572024230268117079),(1513,5704704025),(1566,3355648019),(1567,204819),(1642,31435650374687562276347921),(1678,138550947881021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475657 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2e41348037018d 0x21c12286ef0e7a 0x1f200bc02505a2 0x265c03b80a9085e) (w 0x15cc000800b0012 0x9c42894037810e 0x215412280170e7a 0x342b985a9006e)) (q (w 0x1994012880105a2 0xb9c3ce80050f2e 0xfc41d80090016 0x2ca002c007010e) (w 0x16dc02981330366 0x20ec173879d000a 0x21c33284bd007e 0x16003800b0012))) (q (q (w 0x20bc1ba80e105d5 0x9418b82a10fbe 0x1e72006c00b097a 0x14408a4017831e) (w 0x183434740038006 0x1a4461e8880806f 0xba43ce867d0f2e 0x4043833d10aa)) (q (w 0x24332800b000e 0x249c2894039800a 0x3600088cd001a 0x292c043841712b5) (w 0x14400800d0072 0x3401b8087000e 0x200419e88550cfa 0x2400380050cca)))) (q (q (q (w 0x153c0018124801b 0x17540d68bbb0a56 0x15d433c86df0b06 0x427c86b50e66) (w 0x16dc3628c3f097a 0x10bc04380090016 0x1c3cb86650606 0x1400680090016)) (q (w 0x1dfc4b287408007 0x240da87970cca 0x2c04385b7097a 0x194c06282fa800b) (w 0x15d41798582806f 0x19941b28037000a 0x16dc00380090006 0xf4a002c087001a))) (q (q (w 0x664452805b0716 0x155413a852111ae 0x2c25e8009064e 0x21c2db8001119a) (w 0xe421780048073 0x1c00480030cca 0x1aea002c00b001a 0x8340de86c1002e)) (q (w 0x18342ca8bbb0422 0x2401b877f07ee 0x15cc61f800b004a 0x105c21780871222) (w 0x14488801792b6 0x342db8003036a 0x21c33284bd0f2e 0x1c1b2800b0012))))) (q (q (q (q (w 0x94007803c8007 0x3a002c0030016 0xa006c003004a 0x6d400b40378022) (w 0xdc38584f11222 0x343c180050b6e 0x240438665097a 0xd94000800b004a)) (q (w 0x223c001c003000e 0xc43d8025001e 0x2dc43640038002 0x2fc32f80030012) (w 0x1984000c0010006 0x1619688548007 0x2003c5cd0001 0x19740004009873a))) (q (q (w 0x362e580008017 0x2007c7150001 0xe9400040178b1a 0xde2e48000804b) (w 0x201cc1f10001 0x1c3c000403d8bee 0x10630b8000807f 0x2021c3210001)) (q (w 0x17fc00040458ade 0x15e089800080a3 0x202dc0e70001 0x16940004015802a) (w 0x18653b800080bb 0x2032c1890001 0x7cc00040138026 0x1f61ed800080ef)))) (q (q (q (w 0x2043c5990001 0x140c000405f80be 0x2460fd8000811f 0x2dfa000c2210001) (w 0xa2a04bc6050bea 0xc5423f83f905b2 0xa4a04cc2350776 0xc0aa40a18316)) (q (w 0x54002883a8153 0xbfc070802a800b 0xb9c00182d90f22 0x3c407b84048057) (w 0x13ac1628245004e 0xc00280b50a3a 0x29402040ab8152 0x20ea020c28100ca))) (q (q (w 0xb7c02040658162 0x2bc1a54041863a 0x5fc27881910f22 0x255404280e101da) (w 0x59c0b180411002 0x223c41d84af01de 0x2ac0018065119a 0x9c400c40418152)) (q (w 0x16c14580090706 0x17404782d1010e 0x284043401982d2 0x16e001808f05a2) (w 0x20040758b0100a5 0x23343df888f1076 0x10b4020801900b6 0x179406d40198006)))))) (q (q (q (q (q (w 0xb44043828b0012 0xc541568099011e 0x6402082350b7a 0x3ac580862a80a7) (w 0x20ec42a88010de6 0x14c02d88cd0f7e 0xc21680191066 0x6602080970cca)) (q (w 0x6441d80ef0055 0x247a002c1a1000a 0xc743c88729040e 0x2dfa015c2810033) (w 0x79c2a087910106 0x62c00b803103fa 0x13c11f40318006 0x3354056885f03ae))) (q (q (w 0x11fc31f83b10782 0x56c0c880610f7a 0x9c278851b083a 0x223c0018031064a) (w 0x229440080ef1076 0xa9445285bb002a 0x255404280e101da 0x20ec257802b1002)) (q (w 0x1040018665119a 0x1403280a9000a 0x160d08041007e 0x14013c00300dd) (w 0xc46640058016 0x3c16c863c8057 0xc6026801503de 0xc2004c009002d)))) (q (q (q (w 0x9c0088005021a 0x287409740058016 0x26c44184c711ae 0xa043588451027e) (w 0xe40a6401185ce 0x1cc06c80691072 0x43c140831d09a6 0xc4008883a8063)) (q (w 0x1b40644011800a 0x4401cc86d0063 0xc03840418006 0x140208011012a) (w 0x2334258812e8023 0x1054020c0050006 0x3474064404f800a 0xc027803880a7))) (q (q (w 0x13421f807e809f 0xa04008804f00b7 0x4c08b4011800a 0x104358814f08a2) (w 0x1060018039000a 0x18f2027c6b1014d 0x1ac416c800f14e2 0x5402c405d802a)) (q (w 0xe3c076894480b3 0x115c3c8885480c3 0x3c02e86450cfa 0x1400a86b105b2) (w 0x150408b405d8052 0x132456282070ad6 0x1efc08788d7060e 0x162032c6b1002a))))) (q (q (q (q (w 0x19423d83bd14e2 0x1e4401f82cc80b3 0x13c40bf816306e2 0x19ec38e838908da) (w 0x1aec02c86510cf2 0x5435880890116 0x22944478797021e 0x3b404282e71002)) (q (w 0x1e8c42a895501c2 0xb9c25982fb13da 0x174466883b114a 0x440018029000a) (w 0xa600180390082 0x1400a806b00b5 0x10fc007821c807f 0x5402d4041809a))) (q (q (w 0xfe014803e80b3 0x872020c04100b1 0x13421f80bb0146 0x1d7406180230f7e) (w 0x73c02c8003017e 0x1d7406180230f7e 0xa401f80bf0082 0x4600180050022)) (q (w 0x1144028801300e9 0x13400a843f00b6 0x1401780108027 0x1419e8b86800b) (w 0x5601380118006 0x5e0128091002d 0x21b2011cb850055 0x46001803b0022)))) (q (q (q (w 0x4600880150025 0x58405e81470ce9 0x3c3f780f101be 0x276c04082d70086) (w 0xb438c833d10aa 0x2334417809f013a 0x1418c812b0006 0x44002827b0022)) (q (w 0xe2002c00503f2 0x4a008c0050006 0x44001800500de 0x181400440058016) (w 0x2a2003c08f000e 0x82004c023067a 0xdc18e807305be 0x3744174011800a))) (q (q (w 0x4e00480ef05b2 0x200400aca911075 0x14004805f0026 0x4600880088027) (w 0xb9c00889211001 0x1ea008c0051076 0x24009801113b6 0x2c01540118016)) (q (w 0x6e01e801a8027 0x3c12b818b0125 0x3416f808f008a 0x860028011063a) (w 0x8e40080150009 0x101a010c4650042 0x564021803d1416 0xd141a380810cea))))))) (q (q (q (q (q (w 0xb6418c8035105e 0x1cc446b8005067a 0x4401088a5001e 0x8600280130012) (w 0x200200cc00d0031 0xd7c42a80191522 0x8410180051076 0x2a2004c00b0012)) (q (w 0x15200cc00903f2 0x1dc20380f10006 0x20414986750086 0x80412a81830476) (w 0x43400782d9003a 0x2600580190012 0x233438f8bd30f0d 0xc01783650f7e))) (q (q (w 0x354004802f1002 0x10c03c40198012 0x20bc22b8081019e 0xb64087804f068e) (w 0x2402580110472 0x1f9400a40118032 0x5635880050016 0x75410c8a910009)) (q (w 0x640088015005e 0x2c08c80098012 0xc00580708023 0x2401340158012) (w 0xcc04982588033 0x54002808f00ce 0x1240398000803b 0x541fe84090756)))) (q (q (q (w 0x232000c003000a 0x62c1d5828d07fe 0x6a010c003000a 0x10fc0008021000e) (w 0xe0c11780570c7e 0xb540228019003a 0xc007800d011e 0x1e004886c8003)) (q (w 0x360078037002d 0x14a000c0010045 0x2c0004017858a 0x6e00180308003) (w 0x7600a84c9037d 0x1bec010c1930e2d 0xecc12882c314aa 0x3fc46b84b308b6))) (q (q (w 0x740368797111e 0x7c00680470036 0x6418186670fde 0x4c00880070002) (w 0xc00b400d800a 0x3c116807c802f 0x82007c015087e 0x295437d801580c2)) (q (w 0x12cc22d83b30586 0x1e5c44780ff11ae 0x1b40078047003a 0x1c00681e3002e) (w 0x418186670032 0x2c00280130022 0x43ae819e8003 0xba40bb40098012))))) (q (q (w 0x363b280c905f6 0xc0008009000e 0x84c00340018016 0x94400a8a548013) (w 0x12cc22d83b30586 0x1e5c44780ff11ae 0x3c023801d00da 0x406886670036)) (w 0x24181800700c6 0xc00280130022 0xc0038009001a 0x16))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  intro h14 h18 h26 h28 h56 h58 h60 h62 h64 h94 h95 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3997 u62 62),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z914 u90 90),(R u101 Z1895 101),(R u120 Z2793 120)⟩,⟨⟨Z287,Z4088,Z287,Z287⟩,(R (R Z1097 u18 18) u150 150),(R Z2191 u171 171),(R u57 Z3124 57)⟩,⟨(R Z491 u90 90),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u58 58) u154 154),Z2361,Z3548⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u58 58) u178 178),Z3920⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4016,(R u1 Z37 1),(R u1 Z37 1)⟩,Z944,(R u101 Z1936 101),Z2843⟩,⟨⟨(R u71 Z322 71),Z4108,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1161 71),Z2227,Z3293⟩,⟨Z531,(R (R Z1443 u90 90) u124 124),Z2382,Z3668⟩,⟨(R u95 (R u71 Z745 71) 95),Z1752,(R (R Z2644 u113 113) u123 123),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4051,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z995 u28 28) u148 148),Z2011,(R u120 Z2909 120)⟩,⟨⟨(R u71 Z364 71),Z4130,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1205 u56 56),Z2250,Z3325⟩,⟨Z588,(R u95 Z1582 95),Z2421,Z3813⟩,⟨Z787,Z1817,Z2677,Z3959⟩⟩,⟨⟨⟨Z164,Z4069,Z164,Z164⟩,Z1023,(R u57 Z2076 57),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z440,Z4152,Z440,Z440⟩,(R u120 Z1227 120),(R u37 Z2281 37),Z3427⟩,⟨Z632,(R u95 Z1604 95),Z2468,Z3900⟩,⟨Z809,Z1858,(R u101 Z2729 101),(R (R Z3978 u14 14) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z918,(R u101 Z1901 101),Z2799⟩,⟨⟨(R Z295 u69 69),Z4092,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1123 u94 94),Z2201,Z3211⟩,⟨Z500,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2367,Z3603⟩,⟨(R u7 Z707 7),Z1723,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3924⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4037,(R u65 Z63 65),(R u65 Z63 65)⟩,Z950,(R u101 Z1940 101),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z331 71),Z4114,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1171 71),(R u60 Z2231 60),Z3300⟩,⟨Z545,Z1456,Z2389,Z3696⟩,⟨(R u95 (R u71 Z751 71) 95),Z1759,(R u60 Z2649 60),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4055,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1002,(R Z2034 u56 56),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z368 71),Z4134,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1212 120),Z2256,Z3352⟩,⟨Z594,(R u95 Z1586 95),Z2434,Z3823⟩,⟨Z794,Z1830,(R u120 Z2685 120),(R Z3964 u14 14)⟩⟩,⟨⟨⟨Z182,Z4073,Z182,Z182⟩,Z1051,Z2132,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z455,(R Z4160 u62 62),Z455,Z455⟩,(R u57 (R u26 Z1242 26) 57),(R u101 Z2304 101),Z3469⟩,⟨(R Z647 u69 69),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2482,Z3906⟩,⟨(R u65 Z843 65),Z1867,Z2753,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,(R u37 Z1907 37),Z2824⟩,⟨⟨(R u7 Z306 7),(R Z4100 u62 62),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1127 u94 94),(R (R Z2219 u105 105) u123 123),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z514,(R u95 Z1373 95),Z2371,Z3644⟩,⟨(R u7 Z720 7),Z1728,Z2613,Z3928⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4041,(R u65 Z67 65),(R u65 Z67 65)⟩,Z961,(R u37 (R u7 Z1962 7) 37),(R u120 Z2897 120)⟩,⟨⟨(R u7 Z339 7),Z4118,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1182,Z2236,(R u120 Z3310 120)⟩,⟨(R (R Z570 u28 28) u140 140),(R u95 Z1487 95),Z2404,Z3742⟩,⟨Z768,Z1765,(R u60 Z2656 60),Z3949⟩⟩,⟨⟨⟨Z155,Z4059,Z155,Z155⟩,Z1011,(R u120 Z2054 120),(R u57 Z2924 57)⟩,⟨⟨Z387,Z4140,Z387,Z387⟩,Z1219,Z2264,Z3385⟩,⟨Z598,(R u95 Z1591 95),Z2444,Z3866⟩,⟨Z798,(R Z1843 u164 164),(R Z2697 u124 124),(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z186,Z4079,Z186,Z186⟩,Z1058,(R (R Z2141 u58 58) u170 170),(R u57 Z3012 57)⟩,⟨Z467,(R u57 Z1250 57),Z2329,Z3500⟩,⟨Z683,(R u95 Z1637 95),Z2487,Z3910⟩,⟨Z894,(R u37 Z1873 37),(R u120 Z2780 120),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,Z935,(R u37 Z1913 37),(R u120 Z2834 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4104,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1135 7),Z2223,(R u95 Z3247 95)⟩,⟨Z523,Z1426,Z2375,Z3661⟩,⟨(R u71 Z736 71),Z1735,Z2639,(R Z3936 u62 62)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4045,(R u65 Z71 65),(R u65 Z71 65)⟩,Z970,(R u101 (R u71 Z1988 71) 101),(R u120 Z2903 120)⟩,⟨⟨(R u7 Z343 7),Z4122,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1193,(R u60 Z2240 60),Z3321⟩,⟨Z576,(R u26 Z1511 26),Z2412,Z3752⟩,⟨Z778,Z1791,Z2663,Z3953⟩⟩,⟨⟨⟨Z160,Z4065,Z160,Z160⟩,Z1019,Z2059,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z415 65),Z4146,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u120 Z1223 120),(R Z2273 u124 124),Z3412⟩,⟨Z626,(R u95 Z1597 95),(R (R Z2460 u64 64) u176 176),Z3896⟩,⟨Z802,Z1851,(R u37 Z2710 37),(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z191,Z4084,Z191,Z191⟩,(R Z1075 u69 69),(R Z2165 u105 105),(R u57 Z3116 57)⟩,⟨Z479,(R u26 Z1294 26),(R (R Z2354 u14 14) u62 62),Z3521⟩,⟨Z696,Z1659,(R u57 Z2499 57),Z3915⟩,⟨Z906,(R u101 Z1889 101),Z2788,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z915 u90 90),(R u101 Z1896 101),(R u120 Z2794 120)⟩,⟨⟨Z288,Z4089,Z288,Z288⟩,(R (R Z1102 u18 18) u150 150),(R Z2193 u171 171),(R Z3129 u62 62)⟩,⟨Z493,Z1341,Z2362,Z3551⟩,⟨(R Z703 u94 94),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2563 u18 18) u58 58) u178 178),Z3921⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4034,(R u1 Z39 1),(R u1 Z39 1)⟩,Z945,(R u101 Z1937 101),Z2858⟩,⟨⟨(R u71 Z327 71),Z4109,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u95 (R u71 Z1163 71) 95),Z2228,Z3294⟩,⟨Z535,(R (R Z1444 u90 90) u124 124),Z2383,Z3670⟩,⟨(R u71 Z746 71),Z1753,(R Z2645 u123 123),Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4052,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z996 u18 18) u28 28) u148 148),Z2022,(R u120 Z2910 120)⟩,⟨⟨(R u71 Z365 71),Z4131,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1206 u56 56),Z2251,Z3327⟩,⟨Z591,(R u95 Z1583 95),Z2430,Z3816⟩,⟨Z788,Z1818,(R u120 Z2679 120),(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z178,Z4070,Z178,Z178⟩,Z1028,Z2086,(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩,⟨⟨(R u26 Z443 26),Z4153,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u120 Z1228 120),(R u37 Z2287 37),Z3430⟩,⟨Z635,(R u95 Z1605 95),Z2472,Z3901⟩,⟨Z811,Z1861,(R u101 Z2736 101),(R Z3979 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4003,(R u65 Z19 65),(R u65 Z19 65)⟩,Z919,(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨(R Z296 u69 69),Z4093,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1124 u94 94),Z2214,Z3225⟩,⟨Z503,(R (R Z1365 u28 28) u155 155),Z2368,Z3604⟩,⟨(R u7 Z710 7),Z1724,(R u122 Z2582 122),Z3925⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4038,(R u65 Z64 65),(R u65 Z64 65)⟩,Z952,(R u101 Z1941 101),(R u120 Z2890 120)⟩,⟨⟨(R u71 Z332 71),Z4115,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u95 (R u71 Z1172 71) 95),(R u60 Z2233 60),(R u120 Z3304 120)⟩,⟨Z546,(R (R Z1468 u31 31) u157 157),Z2392,Z3701⟩,⟨Z758,Z1760,Z2650,Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4056,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1004,(R u120 Z2049 120),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z369 71),Z4135,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1213,Z2258,Z3353⟩,⟨Z595,(R u95 Z1588 95),Z2435,Z3824⟩,⟨Z795,Z1831,(R u120 Z2686 120),(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z183,Z4074,Z183,Z183⟩,Z1053,Z2135,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u26 Z456 26),Z4161,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u57 (R u26 Z1244 26) 57),(R u101 Z2311 101),Z3470⟩,⟨(R Z649 u69 69),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2484,Z3907⟩,⟨(R u65 Z849 65),Z1868,Z2760,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4007,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,(R u37 Z1908 37),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z314 7),Z4101,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1128 u94 94),(R (R Z2220 u105 105) u123 123),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z515,(R u95 Z1384 95),Z2372,Z3645⟩,⟨(R u7 Z723 7),Z1729,(R Z2615 u179 179),Z3929⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R u65 Z68 65),(R u65 Z68 65)⟩,Z964,(R u37 (R u7 Z1971 7) 37),(R u120 Z2898 120)⟩,⟨⟨(R u7 Z340 7),Z4119,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1183,(R u60 Z2237 60),Z3317⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2406,Z3745⟩,⟨Z775,Z1773,Z2657,Z3950⟩⟩,⟨⟨⟨Z157,Z4060,Z157,Z157⟩,Z1016,Z2055,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z389 1),Z4141,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1220,Z2267,Z3386⟩,⟨Z599,(R u95 Z1592 95),Z2450,Z3868⟩,⟨Z799,(R Z1844 u164 164),Z2700,(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z187,Z4080,Z187,Z187⟩,Z1067,(R (R Z2143 u58 58) u170 170),(R u57 Z3013 57)⟩,⟨Z470,(R u57 Z1251 57),Z2330,Z3501⟩,⟨Z685,(R u95 Z1638 95),(R u57 Z2490 57),Z3912⟩,⟨Z897,(R u37 Z1879 37),(R u120 Z2781 120),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4011,(R u65 Z33 65),(R u65 Z33 65)⟩,Z938,(R u101 Z1932 101),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z319 71),Z4105,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1139 7),Z2224,(R u95 Z3257 95)⟩,⟨Z525,Z1428,Z2376,Z3663⟩,⟨(R u95 (R u71 Z739 71) 95),Z1749,(R (R Z2641 u113 113) u123 123),Z3937⟩⟩,⟨⟨⟨Z87,(R Z4048 u62 62),Z87,Z87⟩,(R (R (R Z991 u18 18) u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),(R u120 Z2906 120)⟩,⟨⟨(R u7 Z344 7),Z4123,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1194,Z2241,Z3322⟩,⟨Z579,(R (R Z1524 u14 14) u62 62),Z2414,Z3754⟩,⟨(R Z779 u14 14),Z1799,(R u60 Z2667 60),Z3954⟩⟩,⟨⟨⟨Z161,Z4066,Z161,Z161⟩,Z1020,(R u57 Z2067 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u65 Z418 65),Z4147,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u120 Z1224 120),(R Z2275 u124 124),Z3415⟩,⟨Z628,(R u95 Z1598 95),(R (R Z2461 u64 64) u176 176),(R Z3897 u14 14)⟩,⟨Z803,Z1852,(R u37 Z2712 37),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z247,Z4085,Z247,Z247⟩,Z1076,Z2170,(R u57 Z3117 57)⟩,⟨Z481,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u58 58) u154 154),Z2356,Z3524⟩,⟨(R Z699 u94 94),(R u37 (R u1 Z1666 1) 37),(R u57 Z2503 57),Z3916⟩,⟨Z909,(R u101 Z1890 101),(R u120 Z2790 120),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4000,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z916 u90 90),(R u101 Z1898 101),(R u120 Z2795 120)⟩,⟨⟨Z290,Z4090,Z290,Z290⟩,Z1109,(R Z2194 u171 171),(R u122 Z3201 122)⟩,⟨Z496,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2365,Z3601⟩,⟨(R Z704 u94 94),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2565 u18 18) u58 58) u178 178),Z3922⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4035,(R u1 Z44 1),(R u1 Z44 1)⟩,Z947,(R u101 Z1938 101),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z328 71),(R Z4112 u62 62),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1167 71),(R u60 Z2229 60),(R u120 Z3298 120)⟩,⟨Z538,(R (R Z1446 u90 90) u124 124),Z2385,Z3689⟩,⟨(R u95 (R u71 Z748 71) 95),Z1754,(R (R Z2646 u113 113) u123 123),Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4053,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z999,Z2026,(R u120 Z2911 120)⟩,⟨⟨(R u71 Z366 71),Z4132,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1209,Z2253,Z3328⟩,⟨Z592,(R u95 Z1584 95),Z2432,Z3820⟩,⟨Z790,Z1819,(R u120 Z2680 120),(R Z3961 u14 14)⟩⟩,⟨⟨⟨Z179,Z4071,Z179,Z179⟩,(R Z1046 u5 5),Z2117,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u26 Z450 26),(R Z4156 u62 62),(R u26 Z450 26),(R u26 Z450 26)⟩,Z1229,(R u37 Z2291 37),Z3443⟩,⟨Z637,Z1606,Z2473,Z3902⟩,⟨(R (R Z833 u18 18) u145 145),Z1865,(R u101 Z2742 101),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,Z1905,Z2817⟩,⟨⟨(R Z298 u69 69),Z4094,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1125,(R (R Z2217 u105 105) u123 123),(R (R Z3232 u64 64) u191 191)⟩,⟨Z509,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2369,Z3613⟩,⟨(R u7 Z714 7),Z1726,(R Z2590 u113 113),Z3926⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4039,(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,Z1957,(R u120 Z2891 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4116,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1174 71),Z2234,(R u120 Z3305 120)⟩,⟨Z548,(R (R Z1470 u31 31) u157 157),Z2394,Z3703⟩,⟨Z764,Z1761,Z2651,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4057,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1007,(R u120 Z2051 120),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z370 71),(R Z4138 u62 62),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 Z1215 120),Z2260,Z3382⟩,⟨Z596,(R u95 Z1589 95),Z2437,Z3825⟩,⟨Z796,(R Z1839 u164 164),Z2689,(R Z3966 u14 14)⟩⟩,⟨⟨⟨Z184,(R Z4077 u62 62),Z184,Z184⟩,Z1054,(R (R Z2138 u58 58) u170 170),(R u57 Z3010 57)⟩,⟨⟨(R u26 Z460 26),(R Z4167 u62 62),(R u26 Z460 26),(R u26 Z460 26)⟩,(R u57 (R u26 Z1245 26) 57),(R u101 Z2317 101),Z3471⟩,⟨(R Z651 u69 69),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2485,Z3908⟩,⟨(R (R Z859 u89 89) u113 113),Z1869,Z2772,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,Z928,(R u37 Z1910 37),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z315 7),Z4102,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1129,(R Z2221 u123 123),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z519,(R (R Z1391 u89 89) u123 123),Z2373,Z3647⟩,⟨(R (R Z728 u31 31) u143 143),Z1732,(R Z2616 u179 179),Z3930⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,Z966,(R u37 (R u7 Z1973 7) 37),(R u120 Z2901 120)⟩,⟨⟨(R u7 Z341 7),Z4120,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1184,Z2238,Z3318⟩,⟨(R (R Z572 u28 28) u140 140),(R u26 Z1501 26),Z2409,Z3746⟩,⟨Z776,Z1787,(R u60 Z2661 60),Z3951⟩⟩,⟨⟨⟨Z158,(R Z4063 u62 62),Z158,Z158⟩,Z1017,(R u120 Z2056 120),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z398 1),Z4142,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 Z1221 120),(R Z2270 u124 124),Z3388⟩,⟨Z615,(R u95 Z1594 95),(R (R Z2456 u64 64) u176 176),Z3870⟩,⟨Z800,Z1847,(R u37 Z2703 37),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z188,Z4082,Z188,Z188⟩,(R Z1070 u69 69),(R u122 Z2155 122),(R u57 Z3014 57)⟩,⟨Z473,(R u57 Z1253 57),Z2340,Z3505⟩,⟨Z687,(R u95 Z1642 95),(R u57 Z2493 57),Z3913⟩,⟨Z902,(R u37 Z1880 37),(R u120 Z2783 120),Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4012,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z940,(R u101 Z1933 101),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z320 71),Z4106,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1145 7),Z2225,(R (R Z3258 u123 123) u125 125)⟩,⟨Z526,Z1437,Z2378,Z3665⟩,⟨(R u71 Z740 71),Z1750,(R (R Z2642 u113 113) u123 123),Z3938⟩⟩,⟨⟨⟨Z88,Z4049,Z88,Z88⟩,(R (R (R Z992 u18 18) u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u120 Z2907 120)⟩,⟨⟨(R u71 Z361 71),(R Z4128 u62 62),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1196,(R u60 Z2242 60),Z3323⟩,⟨Z581,(R u95 Z1580 95),Z2418,Z3756⟩,⟨(R Z780 u14 14),Z1813,(R u120 Z2674 120),Z3955⟩⟩,⟨⟨⟨Z162,Z4067,Z162,Z162⟩,Z1021,(R u57 Z2070 57),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u65 Z424 65),Z4148,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1225,Z2276,Z3424⟩,⟨Z629,(R u95 Z1600 95),Z2462,(R Z3898 u14 14)⟩,⟨Z804,Z1854,(R u37 Z2714 37),(R Z3974 u14 14)⟩⟩,⟨⟨⟨Z284,Z4086,Z284,Z284⟩,Z1085,Z2183,(R u57 Z3118 57)⟩,⟨Z484,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z2358,Z3545⟩,⟨Z700,(R u37 (R u1 Z1672 1) 37),Z2541,Z3918⟩,⟨(R Z911 u90 90),(R u101 Z1891 101),(R u120 Z2791 120),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4001,(R u1 Z15 1),(R u1 Z15 1)⟩,Z917,(R u101 Z1899 101),Z2797⟩,⟨⟨Z293,Z4091,Z293,Z293⟩,Z1121,(R Z2195 u171 171),(R (R Z3208 u94 94) u125 125)⟩,⟨Z499,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2366,Z3602⟩,⟨Z705,Z1712,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3923⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4036,(R u65 Z62 65),(R u65 Z62 65)⟩,Z948,(R u101 Z1939 101),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z330 71),Z4113,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u95 (R u71 Z1169 71) 95),Z2230,(R u120 Z3299 120)⟩,⟨Z540,Z1447,Z2388,Z3690⟩,⟨(R u71 Z749 71),Z1756,Z2647,Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4054,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1000,Z2029,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z367 71),Z4133,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1210,Z2254,Z3351⟩,⟨Z593,(R u95 Z1585 95),Z2433,Z3821⟩,⟨Z791,Z1822,Z2683,(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z181,Z4072,Z181,Z181⟩,(R Z1049 u5 5),Z2126,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u26 Z454 26),Z4157,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u57 (R u26 Z1239 26) 57),(R Z2299 u173 173),Z3445⟩,⟨Z644,Z1620,Z2479,Z3905⟩,⟨(R u65 Z840 65),Z1866,(R (R Z2748 u113 113) u125 125),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4005,(R u65 Z22 65),(R u65 Z22 65)⟩,Z922,(R u37 Z1906 37),Z2821⟩,⟨⟨(R u7 Z304 7),(R Z4099 u62 62),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1126 u94 94),(R Z2218 u105 105),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z512,(R u95 Z1372 95),Z2370,Z3632⟩,⟨(R u7 Z716 7),Z1727,Z2594,Z3927⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4040,(R u65 Z66 65),(R u65 Z66 65)⟩,Z958,Z1958,(R u120 Z2896 120)⟩,⟨⟨Z334,Z4117,Z334,Z334⟩,(R u95 (R u71 Z1175 71) 95),(R u60 Z2235 60),Z3306⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1473 u31 31) u157 157),Z2401,Z3706⟩,⟨Z765,Z1763,(R u60 Z2655 60),Z3948⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,Z1009,(R u120 Z2053 120),(R u57 Z2923 57)⟩,⟨⟨Z386,Z4139,Z386,Z386⟩,(R u120 Z1217 120),Z2262,Z3384⟩,⟨Z597,(R u95 Z1590 95),Z2439,Z3854⟩,⟨Z797,(R Z1842 u164 164),(R u120 Z2692 120),(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z185,Z4078,Z185,Z185⟩,Z1056,(R (R Z2140 u58 58) u170 170),(R u57 Z3011 57)⟩,⟨(R Z462 u14 14),(R u57 Z1248 57),(R (R Z2325 u105 105) u125 125),Z3472⟩,⟨Z682,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2486,Z3909⟩,⟨Z891,Z1870,(R (R Z2777 u56 56) u62 62),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,Z932,(R u37 Z1911 37),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z316 7),Z4103,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1132 7),(R (R Z2222 u105 105) u123 123),(R (R Z3237 u31 31) u191 191)⟩,⟨Z522,Z1425,Z2374,Z3651⟩,⟨(R u71 Z733 71),Z1734,(R Z2618 u179 179),(R Z3935 u62 62)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,Z969,(R u37 (R u7 Z1974 7) 37),(R u120 Z2902 120)⟩,⟨⟨(R u7 Z342 7),Z4121,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1187,(R u60 Z2239 60),Z3319⟩,⟨Z575,(R u26 Z1505 26),Z2411,Z3750⟩,⟨Z777,Z1788,(R u60 Z2662 60),Z3952⟩⟩,⟨⟨⟨Z159,Z4064,Z159,Z159⟩,Z1018,(R u120 Z2057 120),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z401 1),(R Z4145 u62 62),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1222,(R Z2272 u124 124),Z3390⟩,⟨(R (R Z621 u5 5) u14 14),(R u95 Z1595 95),(R (R Z2458 u64 64) u176 176),Z3895⟩,⟨Z801,Z1849,(R u37 Z2708 37),(R Z3971 u14 14)⟩⟩,⟨⟨⟨Z190,Z4083,Z190,Z190⟩,(R Z1072 u69 69),(R u122 Z2162 122),(R u57 Z3015 57)⟩,⟨Z477,(R u57 Z1254 57),(R (R Z2353 u14 14) u62 62),Z3519⟩,⟨Z691,(R Z1658 u94 94),(R u57 Z2497 57),Z3914⟩,⟨Z903,(R u37 (R Z1888 u5 5) 37),Z2786,Z3990⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4015 u62 62),Z35,Z35⟩,Z943,(R u101 Z1934 101),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z321 71),Z4107,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1148 7),(R u60 Z2226 60),(R u120 Z3292 120)⟩,⟨Z529,(R (R Z1442 u90 90) u124 124),Z2381,Z3666⟩,⟨(R u71 Z742 71),Z1751,(R Z2643 u113 113),(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4050,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z994 u18 18) u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),(R u120 Z2908 120)⟩,⟨⟨(R u71 Z362 71),(R Z4129 u62 62),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1199,(R u60 Z2243 60),Z3324⟩,⟨Z586,(R u95 Z1581 95),Z2420,Z3810⟩,⟨Z785,Z1814,Z2676,(R Z3958 u62 62)⟩⟩,⟨⟨⟨Z163,Z4068,Z163,Z163⟩,Z1022,(R u57 Z2074 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4151 u62 62),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u120 Z1226 120),(R u37 Z2278 37),Z3425⟩,⟨Z631,(R u95 Z1603 95),Z2463,Z3899⟩,⟨Z808,Z1857,(R u37 Z2716 37),(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z285,Z4087,Z285,Z285⟩,Z1091,Z2188,(R u57 Z3123 57)⟩,⟨(R Z490 u90 90),(R (R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58) u154 154),Z2359,Z3547⟩,⟨(R Z701 u94 94),(R u37 (R u1 Z1677 1) 37),Z2547,Z3919⟩,⟨(R Z912 u90 90),(R u101 Z1892 101),(R u120 Z2792 120),Z3994⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
