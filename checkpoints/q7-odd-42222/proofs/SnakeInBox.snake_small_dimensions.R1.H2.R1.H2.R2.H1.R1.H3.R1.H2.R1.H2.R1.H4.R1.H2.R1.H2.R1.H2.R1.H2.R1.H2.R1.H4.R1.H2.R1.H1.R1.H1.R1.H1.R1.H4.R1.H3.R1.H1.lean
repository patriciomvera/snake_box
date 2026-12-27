import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s1593576 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543371820) (lf 155653) (lf 155653)) (lf 7449600047) (lf 5839151123) (lf 974931)) (node (node (lf 1543675923) (lf 16107044931) (lf 1543675923) (lf 1543675923)) (lf 106115288604825) (lf 14967087323) (lf 16980590812)) (node (lf 119859250970779) (lf 864796144299262110) (lf 1843297) (lf 3277119)) (node (lf 2617548835) (lf 876623) (lf 1126030764565946538) (lf 1867783))) (node (node (node (lf 581639) (lf 116560312827956) (lf 581639) (lf 581639)) (lf 62125695639569) (lf 119311307415701) (lf 2023543)) (node (node (lf 83418980840616371454885892) (lf 14228774996) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1126002723126591642) (lf 68725987057749) (lf 3162371)) (node (lf 2214846491) (lf 565315) (lf 1013430876934635680) (lf 3178833)) (node (lf 56627600613411) (lf 7315529805) (lf 132507057823949) (lf 13087473688))) (node (node (node (lf 110512261177481) (lf 117660227125306) (lf 110512261177481) (lf 110512261177481)) (lf 8855234388183685070992) (lf 9076770979996205891734) (lf 16577781975)) (node (node (lf 84023517438318590189256710) (lf 136353669906516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8389140509) (lf 139103322218701) (lf 3244303)) (node (lf 18144022470681) (lf 1026937276964839618) (lf 4353927054535982596134) (lf 3285391)) (node (lf 828759099802173576) (lf 647239) (lf 110620845065368920025317422) (lf 10469629980))) (node (node (node (lf 1302663) (lf 131954281152576) (lf 1302663) (lf 1302663)) (lf 12349513876) (lf 136903762026697) (lf 17114833147)) (node (node (lf 119307817394325) (lf 16107995248) (lf 119307817394325) (lf 119307817394325)) (lf 69823350956063) (lf 53332690001951) (lf 3277089)) (node (lf 87045020344130017658339344) (lf 468418346611163204) (lf 66528037642313) (lf 12482723847)) (node (lf 97318390292621) (lf 101553901283135817486237712) (lf 62129722499121) (lf 109962437656616)))) (node (node (node (node (lf 9518817198302440767492) (lf 123156845821996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 981902380739748034) (lf 1007667)) (node (node (lf 46730922074131) (lf 16913031292) (lf 46730922074131) (lf 46730922074131)) (lf 864792845361676440) (lf 14967070931) (lf 572024230805094494)) (node (lf 6241394717) (lf 4362592289) (lf 53332555735073) (lf 3227973)) (node (lf 6644129827) (lf 1695949) (lf 68726792478765) (lf 16107044871))) (node (node (node (lf 1630343) (lf 126455917625396) (lf 1630343) (lf 1630343)) (lf 106114751783085) (lf 990909030104334484) (lf 991351)) (node (node (lf 117110136348821) (lf 1867855) (lf 117110136348821) (lf 117110136348821)) (lf 8389140539) (lf 68725718556749) (lf 3227907)) (node (lf 2080595991) (lf 1614019) (lf 13060772241828601151522) (lf 3178845)) (node (lf 6912598055) (lf 14027432133) (lf 139104127590605) (lf 126454038577176))) (node (node (node (lf 112711552966797) (lf 131953878499386) (lf 112711552966797) (lf 112711552966797)) (lf 417827) (lf 119311441764553) (lf 16712122552)) (node (node (lf 1253401) (lf 15302574166) (lf 1253401) (lf 1253401)) (lf 8388976669) (lf 121510330736797) (lf 3195157)) (node (lf 53328528793625) (lf 98531217785703672605851654) (lf 135255904018630) (lf 3187075)) (node (lf 828759099802173576) (lf 1695943) (lf 140203907735787) (lf 15302098972))) (node (node (node (lf 1187857) (lf 1695811) (lf 1187857) (lf 1187857)) (lf 4228177943) (lf 123709622395033) (lf 17114816747)) (node (node (lf 7969714099905612644488) (lf 136354877866086) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823216705583) (lf 105784551419033653416149022) (lf 3309863)) (node (lf 123708011454623) (lf 468418346611146760) (lf 1925227) (lf 1597447)) (node (lf 96768634470540) (lf 132506252353737) (lf 508966138500743216) (lf 117659019165736)))) (node (node (node (node (lf 4630585349) (lf 138550008840236) (lf 4630585349) (lf 4630585349)) (lf 62125695688745) (lf 51132995510293) (lf 549504032302579762)) (node (node (lf 46731190542357) (lf 117661166649416) (lf 46731190542357) (lf 46731190542357)) (lf 1531963) (lf 9224371956933029675162) (lf 572022031244836926)) (node (lf 86322065875085) (lf 106115691389089) (lf 53332488618016) (lf 3260743)) (node (lf 29140078338083) (lf 1794255) (lf 68726792233005) (lf 16912539772))) (node (node (node (lf 40134925950981) (lf 139650057355316) (lf 40134925950981) (lf 40134925950981)) (lf 106114751766697) (lf 531476438915366982) (lf 7986798679)) (node (node (lf 1237015) (lf 16107044943) (lf 1237015) (lf 1237015)) (lf 3959791645) (lf 139103322218715) (lf 3326211)) (node (lf 12819112095) (lf 46734412161093) (lf 1876164) (lf 3277151)) (node (lf 26940786663461) (lf 14832738501) (lf 1957999) (lf 92369446043676))) (node (node (node (lf 253969) (lf 13087801408) (lf 253969) (lf 253969)) (lf 12550840499) (lf 136904298930391) (lf 2056315)) (node (node (lf 18143619751945) (lf 138552827412566) (lf 18143619751945) (lf 18143619751945)) (lf 11658900736126092673052) (lf 8265136760400524181660) (lf 3227927)) (node (lf 53328528777241) (lf 8486430125394151096454) (lf 1108016365720617126) (lf 10469212167)) (node (lf 10994736874783114616866) (lf 53331750395977) (lf 140203773452463) (lf 138548935098396))) (node (node (node (lf 3288604689) (lf 14228676692) (lf 3288604689) (lf 3288604689)) (lf 64874541793302) (lf 8265118743802991411352) (lf 16846119099)) (node (node (lf 1269787) (lf 139654083887216) (lf 1269787) (lf 1269787)) (lf 96114251527134608856825886) (lf 140202833862871) (lf 3178801)) (node (lf 123708011454621) (lf 972891882211819716) (lf 7449960547) (lf 13422878792)) (node (lf 129753983303820) (lf 8265082710607389065360) (lf 132507124990160) (lf 136350717116456)))) (node (node (node (node (lf 1105927) (lf 12080144436) (lf 1105927) (lf 1105927)) (lf 62126769446957) (lf 414377900465750036) (lf 2056403)) (node (node (lf 46731190509573) (lf 136352864600136) (lf 46731190509573) (lf 46731190509573)) (lf 855786745484361882) (lf 53332555816989) (lf 1148555360443547838)) (node (lf 990879889489084564) (lf 106115624206496) (lf 1013431976714764496) (lf 3244363)) (node (lf 10773096719422698307588) (lf 1053962173398220994) (lf 139104127639781) (lf 98966247473176))) (node (node (node (lf 40134926082057) (lf 109963645616186) (lf 40134926082057) (lf 40134926082057)) (lf 106114751733905) (lf 135804653084887) (lf 16712130791)) (node (node (lf 2080579607) (lf 117661971955796) (lf 2080579607) (lf 2080579607)) (lf 4362510365) (lf 139103053766813) (lf 3227913)) (node (lf 14966579351) (lf 125908377215173) (lf 61029808365607) (lf 3195245)) (node (lf 468400752277372964) (lf 14832738445) (lf 69826572574767) (lf 105563585773596))) (node (node (node (lf 9961593105864873607174) (lf 117660629778496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12349513906) (lf 136903762043033) (lf 8389615675)) (node (node (lf 17593863929864) (lf 131956428636256) (lf 17593863929864) (lf 17593863929864)) (lf 4362592303) (lf 1826911) (lf 3277083)) (node (lf 35736342700049) (lf 57729259987013) (lf 62129454243881) (lf 11543085063)) (node (lf 128655344124075) (lf 53331750363153) (lf 1974385) (lf 102265856147496))) (node (node (node (lf 11879456905) (lf 1867843) (lf 11879456905) (lf 11879456905)) (lf 136902151184565) (lf 9150593986187708924056) (lf 8389501021)) (node (lf 10404368998033204142098) (lf 140200686117039) (lf 8265145767599913156766) (lf 3244349)) (node (lf 8265006124671624773784) (lf 972891882211819656) (lf 16040960235) (lf 14362001415)) (node (lf 7449485359) (lf 5839167571) (lf 132507124760752) (lf 105564659515436))))) (node (node (node (node (node (lf 286725) (lf 13892943916) (lf 286725) (lf 286725)) (lf 11745452199) (lf 14430150867) (lf 974899)) (node (node (lf 3025491222364862709779) (lf 16107724912) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 136902151184553) (lf 14832853203) (lf 139105000063196)) (node (lf 1286173) (lf 1144019871287591070) (lf 53332690051153) (lf 3350935)) (node (lf 6644080675) (lf 876611) (lf 1941613) (lf 1867911))) (node (node (node (lf 1122439) (lf 117659824472116) (lf 1122439) (lf 1122439)) (lf 62126769446929) (lf 990910679573217476) (lf 8523817079)) (node (node (lf 99516339658901) (lf 14362001487) (lf 99516339658901) (lf 99516339658901)) (lf 4362559541) (lf 53332555767837) (lf 3187075)) (node (lf 2214846487) (lf 581699) (lf 7181492323) (lf 3211601)) (node (lf 3154452519) (lf 6241755205) (lf 132507057823917) (lf 13892780056))) (node (node (node (lf 756688309946753158) (lf 123157785346106) (lf 756688309946753158) (lf 756688309946753158)) (lf 1466419) (lf 9076798002144061472918) (lf 1144050661371723990)) (node (node (lf 118208171548823) (lf 138552693194836) (lf 118208171548823) (lf 118208171548823)) (lf 3557138461) (lf 123709890863261) (lf 3260687)) (node (lf 35736342749213) (lf 1630279) (lf 4353900032388126785574) (lf 3309935)) (node (lf 101166882300070) (lf 778319) (lf 110621361578709332299202606) (lf 116558702215196))) (node (node (node (lf 1433735) (lf 136352327729216) (lf 1433735) (lf 1433735)) (lf 4228276263) (lf 119311307448473) (lf 16980599019)) (node (node (lf 119309428007061) (lf 16913301628) (lf 119309428007061) (lf 119309428007061)) (lf 4228341807) (lf 69825498701855) (lf 3326241)) (node (lf 87046200935750735069642768) (lf 360328107062231048) (lf 66528037642281) (lf 12483354682)) (node (lf 130304007577771) (lf 123709085556937) (lf 508967238281003088) (lf 11274936360)))) (node (node (node (node (lf 1589382) (lf 15302230060) (lf 1589382) (lf 1589382)) (lf 1450033) (lf 1744981) (lf 811091)) (node (node (lf 46732801122323) (lf 17047249022) (lf 46732801122323) (lf 46732801122323)) (lf 1116998273120764072) (lf 14967070875) (lf 572024230805094462)) (node (lf 6241361941) (lf 4362477601) (lf 53332622934096) (lf 3342661)) (node (lf 3615787041520735256611) (lf 1679555) (lf 68727060930637) (lf 16107233392))) (node (node (node (lf 1122313) (lf 131953475846196) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 990910679573102740) (lf 8523800679)) (node (node (lf 116558702772373) (lf 1867983) (lf 116558702772373) (lf 116558702772373)) (lf 3959857197) (lf 51132995575837) (lf 3252619)) (node (lf 4228112407) (lf 1630403) (lf 15839568068) (lf 3277149)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 139104127590573) (lf 131951596797976))) (node (node (node (lf 112160656195725) (lf 138550948364346) (lf 112160656195725) (lf 112160656195725)) (lf 417811) (lf 136903762043093) (lf 136905708208312)) (node (node (lf 18143619768341) (lf 126458199326806) (lf 18143619768341) (lf 18143619768341)) (lf 11658630516849915559964) (lf 139103053717661) (lf 3227925)) (node (lf 53330676293663) (lf 98531217821735768159698950) (lf 135255904018598) (lf 3219847)) (node (lf 101166882300040) (lf 1827023) (lf 140203907735783) (lf 126454307012636))) (node (node (node (lf 2214731785) (lf 1597519) (lf 2214731785) (lf 2214731785)) (lf 34088216215574) (lf 136904298930329) (lf 17114816731)) (node (node (lf 7969822186296669536392) (lf 138553901154406) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 69823216705567) (lf 105785658228184424664121374) (lf 3195179)) (node (lf 106113677893785) (lf 114912455614661) (lf 7449976939) (lf 1105987)) (node (lf 129754184655018) (lf 123709085524113) (lf 132507192107217) (lf 123156577386536)))) (node (node (node (node (lf 2483200005) (lf 139649520484396) (lf 2483200005) (lf 2483200005)) (lf 62126769446959) (lf 50583239802948) (lf 2056439)) (node (node (lf 29138736029701) (lf 15302459464) (lf 29138736029701) (lf 29138736029701)) (lf 4228341787) (lf 1810525) (lf 140203773386943)) (node (lf 121506572230805) (lf 869299194036617376) (lf 123710025212121) (lf 3342663)) (node (lf 29140078370853) (lf 1794243) (lf 13429734148749316948012) (lf 17046757502))) (node (node (node (lf 22541666230281) (lf 105565599039546) (lf 22541666230281) (lf 22541666230281)) (lf 132503030833321) (lf 531476438915366934) (lf 974951)) (node (node (lf 17044108140563) (lf 16107823216) (lf 17044108140563) (lf 17044108140563)) (lf 8389091373) (lf 123709890977949) (lf 3350935)) (node (lf 10671579287) (lf 46734143692805) (lf 15839568068) (lf 3318163)) (node (lf 22542605918217) (lf 15906480325) (lf 69826572574827) (lf 94568469331996))) (node (node (node (lf 385041) (lf 109964048269376) (lf 385041) (lf 385041)) (lf 1482805) (lf 123709622509721) (lf 8523849851)) (node (node (lf 17593863946260) (lf 139652339056726) (lf 17593863946260) (lf 17593863946260)) (lf 1564735) (lf 9298167940976811344028) (lf 3277079)) (node (lf 35736342732817) (lf 8486466157489704943750) (lf 1108016365720617126) (lf 10470088732)) (node (lf 102816082665643) (lf 62128917192781) (lf 8855513644349823500462) (lf 139648446742556))) (node (node (node (lf 5436088337) (lf 14362001475) (lf 5436088337) (lf 5436088337)) (lf 64875347099670) (lf 9150593986187843240088) (lf 2072701)) (node (node (lf 50031738724379) (lf 138555109113976) (lf 50031738724379) (lf 50031738724379)) (lf 106115691405487) (lf 123710025162911) (lf 3309873)) (node (lf 123708011454617) (lf 7969930299079227113608) (lf 7449960491) (lf 1105999)) (node (lf 129754184654988) (lf 8855378520966094717072) (lf 132507124990128) (lf 138549740404776)))) (node (node (node (node (lf 73735) (lf 13087703092) (lf 73735) (lf 73735)) (lf 62125695672337) (lf 50583239688212) (lf 2056371)) (node (node (lf 46732801187861) (lf 138551887888456) (lf 46732801187861) (lf 46732801187861)) (lf 1126004372998078634) (lf 68725718605909) (lf 1148555359906676926)) (node (lf 990879889489084556) (lf 869299194036617376) (lf 1013431976714764448) (lf 3260747)) (node (lf 10773132750418740527108) (lf 1679437) (lf 130307900350637) (lf 102264782405656))) (node (node (node (lf 79791760533807327459983364) (lf 12482895930) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132504104607913) (lf 9076798002144061571270) (lf 16712130775)) (node (node (lf 5838675991) (lf 123159530176596) (lf 5838675991) (lf 5838675991)) (lf 8389140533) (lf 123709890928845) (lf 3326217)) (node (lf 14966841503) (lf 125908377247941) (lf 56631493189671) (lf 3244397)) (node (lf 468396903785332744) (lf 15906480269) (lf 69826438324327) (lf 10469531676))) (node (node (node (lf 1187975) (lf 123158187999296) (lf 1187975) (lf 1187975)) (lf 101167217918100) (lf 123709622493385) (lf 8523833451)) (node (node (lf 101715094462613) (lf 138553498501216) (lf 101715094462613) (lf 101715094462613)) (lf 4362592287) (lf 53332690034775) (lf 3178785)) (node (lf 53328528744465) (lf 40136939708425) (lf 66527500755017) (lf 11543830572)) (node (lf 1417261) (lf 62127843385361) (lf 62129856946257) (lf 105564391079976))) (node (node (node (lf 14026940553) (lf 1867971) (lf 14026940553) (lf 14026940553)) (lf 101716973658265) (lf 6376104027) (lf 68727664902236)) (node (lf 102815008792731) (lf 140200686117023) (lf 9371954918371161129118) (lf 3277117)) (node (lf 8265006124671624773776) (lf 972891882211803272) (lf 15906726059) (lf 14362402902)) (node (lf 7449468971) (lf 6107603027) (lf 132506990543024) (lf 11543273516))))) (node (node (node (node (node (lf 286727) (lf 116559775957036) (lf 286727) (lf 286727)) (lf 16040452267) (lf 14698586323) (lf 1007715)) (node (node (lf 1220629) (lf 16644595832) (lf 1220629) (lf 1220629)) (lf 136902151184537) (lf 16846135515) (lf 16980476124)) (node (lf 18143888236565) (lf 1144019321196232862) (lf 53332690051105) (lf 3178821)) (node (lf 2886000675) (lf 876635) (lf 68727060930667) (lf 15435874311))) (node (node (node (lf 1237127) (lf 123157382692916) (lf 1237127) (lf 1237127)) (lf 91882494582086001678942224) (lf 990910679573217428) (lf 8121147495)) (node (node (lf 117108525703317) (lf 14362992726) (lf 117108525703317) (lf 117108525703317)) (lf 4362559533) (lf 68725987057741) (lf 3195139)) (node (lf 4228128799) (lf 680003) (lf 6913024035) (lf 3244369)) (node (lf 6912548903) (lf 7315497029) (lf 139104396091565) (lf 117657945423896))) (node (node (node (lf 900803498022609030) (lf 15302344762) (lf 900803498022609030) (lf 900803498022609030)) (lf 434227) (lf 9076798001593970114710) (lf 2039929)) (node (node (lf 86871620378758) (lf 139652204838996) (lf 86871620378758) (lf 86871620378758)) (lf 8389042221) (lf 139103322218653) (lf 3293455)) (node (lf 53328528793629) (lf 56630687899719) (lf 4353927054535982366758) (lf 3342703)) (node (lf 96768366002312) (lf 909391) (lf 110621361574202983892762670) (lf 117658213859356))) (node (node (node (lf 1433759) (lf 138551351017536) (lf 1433759) (lf 1433759)) (lf 4228276247) (lf 136903762026649) (lf 16980599003)) (node (node (lf 119309428072601) (lf 17047519358) (lf 119309428072601) (lf 119309428072601)) (lf 4228341791) (lf 69825364451415) (lf 3178789)) (node (lf 87046201075363972919820304) (lf 468414498119122952) (lf 62129453998121) (lf 12885426183)) (node (lf 130303739125901) (lf 132505178579145) (lf 508967238281003056) (lf 13892911144)))) (node (node (node (node (lf 1409359877) (lf 126455380754476) (lf 1409359877) (lf 1409359877)) (lf 26941189365801) (lf 51132995624981) (lf 811059)) (node (node (lf 15944596496389) (lf 13422420040) (lf 15944596496389) (lf 15944596496389)) (lf 1116994424494424216) (lf 14698569883) (lf 572024230804963390)) (node (lf 88521223397525) (lf 35738289045536) (lf 53332622934048) (lf 3211591)) (node (lf 24741763391523) (lf 1794253) (lf 68727060930605) (lf 16644104312))) (node (node (node (lf 22541666164741) (lf 136351522422836) (lf 22541666164741) (lf 22541666164741)) (lf 132503030849705) (lf 1761367) (lf 8523800663)) (node (node (lf 116560313385109) (lf 15435874383) (lf 116560313385109) (lf 116560313385109)) (lf 3959857181) (lf 68725718556701) (lf 3260675)) (node (lf 6375596055) (lf 1728707) (lf 1933541) (lf 3211615)) (node (lf 95668787273862) (lf 15906513101) (lf 130307497500845) (lf 138548666662936))) (node (node (node (lf 112161729937549) (lf 139650460008506) (lf 112161729937549) (lf 112161729937549)) (lf 3959840803) (lf 119311441764505) (lf 136905708208312)) (node (node (lf 13745439023113) (lf 131955757547606) (lf 13745439023113) (lf 13745439023113)) (lf 11658900736126495391772) (lf 139103053652125) (lf 3277077)) (node (lf 18143888220177) (lf 127008023060679) (lf 130857387475110) (lf 10200743943)) (node (lf 58827831861283) (lf 1958095) (lf 140203907735727) (lf 131951865233436))) (node (node (node (lf 3288473609) (lf 1695939) (lf 3288473609) (lf 3288473609)) (lf 64875347197990) (lf 136903761928345) (lf 17114816699)) (node (node (lf 7969822190145161576584) (lf 139653412798566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8523341871) (lf 105785658223678075989245982) (lf 3244331)) (node (lf 123705863938201) (lf 114912455614601) (lf 7315742819) (lf 1597575)) (node (lf 1062946280693907596) (lf 132505178546321) (lf 132507192107185) (lf 126455112319016)))) (node (node (node (node (lf 4630683653) (lf 102266661453876) (lf 4630683653) (lf 4630683653)) (lf 35737416605737) (lf 50583239802900) (lf 2023635)) (node (node (lf 46730922074117) (lf 126457259802696) (lf 46730922074117) (lf 46730922074117)) (lf 4501284809600976371738) (lf 53332555817045) (lf 1148555360443678942)) (node (lf 121506572181645) (lf 106115624272048) (lf 123709890961617) (lf 3162443)) (node (lf 24741763391493) (lf 1925315) (lf 13429788191944845393964) (lf 85772107743256))) (node (node (node (lf 40133852274697) (lf 12482797626) (lf 40133852274697) (lf 40133852274697)) (lf 106114751766673) (lf 531472590289027094) (lf 974935)) (node (node (lf 1677910035) (lf 16912449615) (lf 1677910035) (lf 1677910035)) (lf 8389091357) (lf 139103053766869) (lf 3178761)) (node (lf 14966579355) (lf 11953832472922519257092) (lf 15839568068) (lf 3342687)) (node (lf 26940786663433) (lf 13758931085) (lf 62129856929839) (lf 98966515908636))) (node (node (node (lf 647185) (lf 12885549120) (lf 647185) (lf 647185)) (lf 3557072917) (lf 136903762043081) (lf 8389615723)) (node (node (lf 13745371906056) (lf 15302656096) (lf 13745371906056) (lf 13745371906056)) (lf 4362592315) (lf 9298154428528259072156) (lf 3195163)) (node (lf 53328528777233) (lf 1646665) (lf 66528037642343) (lf 11274616839)) (node (lf 129205167038635) (lf 53331750395921) (lf 9372026984762365821102) (lf 94569274638376))) (node (node (node (lf 5436219409) (lf 14362894422) (lf 5436219409) (lf 5436219409)) (lf 106115288703145) (lf 9150562459341049888920) (lf 8389615725)) (node (node (lf 50031738740763) (lf 139654889193596) (lf 50031738740763) (lf 50031738740763)) (lf 106115691405471) (lf 140202833862815) (lf 3178813)) (node (lf 123708011454609) (lf 936859236700815496) (lf 7181459499) (lf 1695879)) (node (lf 3288719399) (lf 8855446076609906966672) (lf 1085498367919390896) (lf 98967589650476)))) (node (node (node (node (lf 188423) (lf 109963242962996) (lf 188423) (lf 188423)) (lf 35737416572945) (lf 121510599237829) (lf 1728691)) (node (node (lf 46732801122309) (lf 139651399532616) (lf 46732801122309) (lf 46732801122309)) (lf 1126004372998078618) (lf 51133398294557) (lf 1148553160883421374)) (node (lf 990878240020267148) (lf 106115221553312) (lf 1013431976714698912) (lf 3293515)) (node (lf 1368103) (lf 5436448837) (lf 139104127639725) (lf 105563317338136))) (node (node (node (lf 79791760605864921497911300) (lf 13893058618) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030800529) (lf 8191327264458147414166) (lf 17114783975)) (node (node (lf 5838659603) (lf 126458065109076) (lf 5838659603) (lf 5838659603)) (lf 4362444829) (lf 139103322218709) (lf 3162383)) (node (lf 8191210140627843104918) (lf 954875284611965122) (lf 61029808136231) (lf 3309933)) (node (lf 468400752277372936) (lf 1695823) (lf 69826438324271) (lf 13087506460))) (node (node (node (lf 1302673) (lf 15302393920) (lf 1302673) (lf 1302673)) (lf 101167217918100) (lf 136904298930389) (lf 8523833435)) (node (node (lf 119309428007063) (lf 139653010145376) (lf 119309428007063) (lf 119309428007063)) (lf 8523358271) (lf 69825498701915) (lf 3211553)) (node (lf 53330676293657) (lf 44535120453641) (lf 66527500754985) (lf 12080021511)) (node (lf 3288703013) (lf 62128917192721) (lf 62129856946225) (lf 11274838056))) (node (node (node (lf 14027071633) (lf 15435874371) (lf 14027071633) (lf 14027071633)) (lf 136901614280873) (lf 6376087579) (lf 139105000063196)) (node (lf 120409073885339) (lf 140200551866543) (lf 9371954918370892693662) (lf 3326269)) (node (lf 8265006124671624741008) (lf 745549) (lf 16040943787) (lf 15033171975)) (node (lf 4228243495) (lf 5704933395) (lf 1007735) (lf 13087637548))))) (node (node (node (node (node (lf 286739) (lf 117659287601196) (lf 286739) (lf 286739)) (lf 16040452263) (lf 14698602707) (lf 1007699)) (node (node (lf 29138736029715) (lf 16912449603) (lf 29138736029715) (lf 29138736029715)) (lf 136901614182553) (lf 14832853147) (lf 2089087)) (node (lf 2214830101) (lf 1581121) (lf 53332689952801) (lf 3195205)) (node (lf 6644097059) (lf 12175328519692063703106) (lf 62129722712109) (lf 15436144742))) (node (node (node (lf 1368199) (lf 15302295604) (lf 1368199) (lf 1368199)) (lf 91882494649641645491191824) (lf 972894631594852500) (lf 8121147479)) (node (node (lf 117110136316053) (lf 15033172047) (lf 117110136316053) (lf 117110136316053)) (lf 4362559517) (lf 68725987057693) (lf 3219847)) (node (lf 6375612447) (lf 811075) (lf 7181459491) (lf 3342673)) (node (lf 6912532515) (lf 7315628109) (lf 132507057627309) (lf 15302066200))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (lf 483379) (lf 123709622509781) (lf 16712122584)) (node (node (lf 117658348609670) (lf 123159664394326) (lf 117658348609670) (lf 117658348609670)) (lf 8389042205) (lf 139103053717709) (lf 3326223)) (node (lf 35736342749209) (lf 98530627489893313900199942) (lf 131407143297191) (lf 3252619)) (node (lf 101166412513416) (lf 1712335) (lf 132507192090855) (lf 123155772080156))) (node (node (node (lf 927837191354318982) (lf 13423370312) (lf 927837191354318982) (lf 927837191354318982)) (lf 3422871575) (lf 136904298930377) (lf 16980598971)) (node (node (lf 6789122479188201341064) (lf 131956831289446) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8523341883) (lf 69825364418591) (lf 3309861)) (node (lf 106113677910173) (lf 468418346611163144) (lf 66527500509225) (lf 12886007872)) (node (lf 130304007577741) (lf 132506252353741) (lf 508967238012370992) (lf 116559507521576)))) (node (node (node (node (lf 2483101701) (lf 131952938975276) (lf 2483101701) (lf 2483101701)) (lf 35737416622121) (lf 46734814781461) (lf 679987)) (node (node (lf 29139004497941) (lf 116561655005256) (lf 29139004497941) (lf 29139004497941)) (lf 1116998273120665752) (lf 16846119067) (lf 572024230268092478)) (node (lf 121506840682651) (lf 106115691389105) (lf 53332622835744) (lf 3227975)) (node (lf 29139809902627) (lf 1925325) (lf 62129722466349) (lf 16912449543))) (node (node (node (lf 40133852209157) (lf 138550545711156) (lf 40133852209157) (lf 40133852209157)) (lf 132504104607919) (lf 52232641372183) (lf 1040503)) (node (node (lf 116560313417877) (lf 15436734566) (lf 116560313417877) (lf 116560313417877)) (lf 8389091381) (lf 105181121531399715726917660) (lf 3285391)) (node (lf 6375858207) (lf 1613893) (lf 15839568068) (lf 3244383)) (node (lf 1384489) (lf 14027432077) (lf 139104127393965) (lf 139648178307096))) (node (node (node (lf 139271) (lf 12885450816) (lf 139271) (lf 139271)) (lf 3959840787) (lf 123709622509769) (lf 16711876792)) (node (node (lf 18143619768329) (lf 136353804124246) (lf 18143619768329) (lf 18143619768329)) (lf 11658900732827557789724) (lf 9298167940976811344076) (lf 3211543)) (node (lf 35736342732825) (lf 7896134315035445444742) (lf 135255433986214) (lf 10201653272)) (node (lf 10994520702001000833058) (lf 1712209) (lf 140203773485287) (lf 136349911810076))) (node (node (node (lf 5435957257) (lf 14227767363) (lf 5435957257) (lf 5435957257)) (lf 64875347197974) (lf 9150593986187843240136) (lf 16846250171)) (node (node (lf 7969822190145161560200) (lf 138554572243056) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8523341855) (lf 140202833862875) (lf 3309867)) (node (lf 106113677893777) (lf 119311039013061) (lf 7315742763) (lf 13422362631)) (node (lf 1062946280693907596) (lf 132506252353681) (lf 132507191877809) (lf 131952670539816)))) (node (node (node (node (lf 4630814725) (lf 105565196386356) (lf 4630814725) (lf 4630814725)) (lf 62125695672361) (lf 46734747664404) (lf 2023603)) (node (node (lf 46732801155093) (lf 131954818023496) (lf 46732801155093) (lf 46732801155093)) (lf 105015911211163) (lf 68725987057755) (lf 1148555360443678910)) (node (lf 720662262378037388) (lf 106115624272032) (lf 123709890961569) (lf 3195211)) (node (lf 29139809902597) (lf 1925339) (lf 132507057873069) (lf 94568200896536))) (node (node (node (lf 40134926016521) (lf 13087752250) (lf 40134926016521) (lf 40134926016521)) (lf 132504104607917) (lf 531476438915268630) (lf 17114800375)) (node (node (lf 47830433718291) (lf 17047347326) (lf 47830433718291) (lf 47830433718291)) (lf 4362510381) (lf 121510733455517) (lf 3211529)) (node (lf 12819095703) (lf 117111747322053) (lf 1892455) (lf 3342691)) (node (lf 26940786647049) (lf 15906611405) (lf 69826572574823) (lf 102265050841116))) (node (node (node (lf 385055) (lf 116561118134336) (lf 385055) (lf 385055)) (lf 29140413874196) (lf 119311441666201) (lf 8389615707)) (node (node (lf 17593863946248) (lf 126458870415456) (lf 17593863946248) (lf 17593863946248)) (lf 69823350956091) (lf 9298167940976408625308) (lf 3244315)) (node (lf 53330676293661) (lf 44535120453701) (lf 62129454243913) (lf 11275395112)) (node (lf 128654538801323) (lf 62128917192777) (lf 9372026984762097385646) (lf 98967321215016))) (node (node (node (lf 10805715081) (lf 15033983072) (lf 10805715081) (lf 10805715081)) (lf 106115288703129) (lf 9150593986187843141784) (lf 8389615709)) (node (lf 10404224882845128286226) (lf 140200686117051) (lf 140202699612375) (lf 3195197)) (node (lf 8264866511433774596240) (lf 972888033719779464) (lf 4501501009324950700074) (lf 14228185172)) (node (lf 4228259887) (lf 1728595) (lf 1085498367919390896) (lf 102266124582956)))) (node (node (node (node (lf 319495) (lf 12080242740) (lf 319495) (lf 319495)) (lf 62126769446953) (lf 121510599237781) (lf 137455463973042)) (node (node (lf 83417800140907063963435012) (lf 14227767375) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1126004372998013082) (lf 53332555767885) (lf 9408965512754617893054)) (node (lf 990879889489035404) (lf 1597507) (lf 1013431976446263456) (lf 3342667)) (node (lf 2751782947) (lf 6241787981) (lf 139104396091621) (lf 10201096216))) (node (node (node (lf 110511187435657) (lf 116560715481146) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607889) (lf 9076798002144061571222) (lf 17114783959)) (node (node (lf 5838725143) (lf 131955623329876) (lf 5838725143) (lf 5838725143)) (lf 8389140525) (lf 123709890928797) (lf 3211535)) (node (lf 1318945) (lf 1026932878649893058) (lf 4353927054535982596166) (lf 3211631)) (node (lf 468400752277356552) (lf 663631) (lf 69826438291503) (lf 109961632350236))) (node (node (node (lf 1433745) (lf 126456722931776) (lf 1433745) (lf 1433745)) (lf 12148162708) (lf 123709622493337) (lf 8523833403)) (node (node (lf 101715631349909) (lf 15436906598) (lf 101715631349909) (lf 101715631349909)) (lf 69823350956079) (lf 69825498701911) (lf 3244321)) (node (lf 53330676293649) (lf 44535120437257) (lf 57731273269289) (lf 12080701492)) (node (lf 7315234853) (lf 101553310987325458780586000) (lf 62129856716849) (lf 13087604776))) (node (node (node (lf 7674638256168252833928) (lf 15436636262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 136901614280857) (lf 4501428942933745877018) (lf 16980590828)) (node (lf 119857371906203) (lf 140200551866527) (lf 9371950412022486253726) (lf 3244351)) (node (lf 8265006124671490523280) (lf 876621) (lf 16846250155) (lf 15033491552)) (node (lf 7449468967) (lf 6107619411) (lf 974947) (lf 109962706092076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238247bc61704b1 0x9ba47cc8df0aaa 0xb6c47dc4330c1e 0x10d247ec0bf09c2) (w 0x9b247fc6350176 0x24060d285410c1a 0x1a9c352819f0011 0x9f432649038d7e)) (q (w 0x241e0b88318920b 0x2426334866b0731 0x1bc20f7c29703dd 0x16411286bd0e92) (w 0x2435986b08de3 0x24362c1852c9217 0x1c62487c39709a9 0x241c386a90e8e))) (q (q (w 0x244e042825e9223 0x17e02e805f0601 0x14aa48ac59f0a59 0x101c22249178762) (w 0x1aae35586a89233 0x1d2c35f491b8012 0x247600480590d4a 0x219e3b888670015)) (q (w 0x97248fc27d0c91 0x1194325425d8146 0x248e31b86489243 0x1ffc492c5a30a59) (w 0x9b40ce81c2924f 0x5a40ba80669253 0x24ae023807e82d3 0x1b1a253c4a70a19)))) (q (q (q (w 0x1c4c359c0590d66 0x24be13d8260925b 0x18341384931814e 0x97a499c6330a82) (w 0x1d2435a49358152 0x24de02c803d0d7a 0xe6249cc4030875 0x1a0a49dc4c30966)) (q (w 0x137c286493d8996 0x4ce09980c4927f 0x14324a0c6670c3d 0x11024a1c4a302ae) (w 0x18e432449458806 0x2526330867e928f 0x10924a5c4cb0d01 0x18e4323494d897e))) (q (q (w 0x25463a58716929f 0x254e02c83870d7e 0x192a4aac2e70d19 0x3fa4abc63b0896) (w 0x9e43274959826a 0x257613e864e92b7 0x17e24afc27f0c9d 0x9d40e349618476)) (q (w 0x11b422b88ce92c7 0x72611d81c8919f 0x2596234817301d9 0x2a4b3c61b04b1) (w 0x19a4b4c8370ec6 0x218a450c7771142 0x25724b5c2870502 0x94412c496d88ce))))) (q (q (q (q (w 0x25c619c837692df 0x2a4b9c27512dd 0x25ba3efc7df0eae 0x16ac296497584f6) (w 0x25e630d868292ef 0x1baa4bdc3390a61 0x8c40e246eb8e96 0x25fe2d5867e92fb)) (q (w 0x8ec40749818cce 0x8cc43049838ff2 0x7024c1c9830462 0x193a4c2c23104ea) (w 0x22140054987850a 0x220c00548858f1a 0x1d2c36a48838f16 0x2626251841a8dab))) (q (q (w 0x2a4c5c34d0a9d 0x10fa428c76710a2 0xfa42fd498d8c7e 0x105a4c7c5a3046e) (w 0x1014212499187f2 0x26562d2867e9327 0xa724cbc3290a61 0x1ff4005499985ee)) (q (w 0x9c0e3499b8eb6 0x267e31c854a933b 0x19a0e5c2310395 0x11ac07649a185ea) (w 0x91412b49a382e6 0x1d3c3d0800a934b 0x26a6309829c934f 0x26ae31c863b06a5)))) (q (q (q (w 0x2a4cbc9970015 0x1904220481b9036 0x1d0438849ad869a 0x26be330867c8e23) (w 0x19f24d8c5cb0d2d 0x17d24d9c3b30762 0x167c29a49b58b06 0x26e631b8646936f)) (q (w 0x23ca4ddc5ab0a55 0x1ddc00549bd8576 0x26fe05280ea8eef 0x26fa4e0c2bb0f59) (w 0x128428849bf88ca 0xbe417d80669387 0xadc15187f685f3 0x271e3a9800a938b))) (q (q (w 0x206a4e4c4c50d01 0x1ef44e3481b8ebe 0x1dde4388776938f 0x2a3dec7bd0015) (w 0x962438c77f10ee 0x294074487784fa 0x271c15c881a9397 0x273e26f868c939b)) (q (w 0x23d24d0c2f31341 0x3a24e8c6670cda 0x100c21249d382da 0xa724eac0a50996) (w 0x274616982dd13a2 0x209a4ebc619087d 0x18fc34c49d992ee 0x167c43049db89e2)))))) (q (q (q (q (q (w 0x21b400549dd90ba 0xbf417f806693bf 0x27862ba829485fb 0xe1a4f1c4f50d31) (w 0x2ac12f49e58e2e 0x27a6262879493cf 0x14aa4f5c34d0889 0x16dc2f149ed8b06)) (q (w 0x72e13a81ca93df 0x9ba4f8c46913a5 0x1a324f9c62f05ce 0x1a3a4fac6030c12) (w 0x10ca2fec6910bfa 0x122c27d468f87f2 0x1ac1864691826a 0xca429949f780da))) (q (q (w 0x5e402e817e93f3 0x88c1ee85e880bb 0x1a8c38a838682f3 0x1c543a4870482ff) (w 0xe1c04e86a3866a 0x195c32a84150826 0x19a38ac67b0c0e 0x26c24fdc23f045e)) (q (w 0x8b403349b18cc2 0x27f62cc852c845b 0x27ec17d84f50d39 0xbee2e5863d0bf2) (w 0x27fe27980c3087d 0x1a54500c4f1069d 0x172c31e89090a92 0x1b0c3a087009407)))) (q (q (q (w 0x4d42e9869a8e03 0x18f414d829d03aa 0xc6a502c66d0c2e 0x121c07f431b8502) (w 0x6942af81ba940f 0x7400f82709413 0x18cc0d2826c9417 0x262e320898a941b)) (q (w 0x14ba507c1d503e1 0xe406a452f8b46 0x222c3c9800a9423 0x68c171826c9427) (w 0x285e02481f2942b 0x1abe1c386af0e35 0x47a38dc5af0d09 0x28660b586850776))) (q (q (w 0x284a50dc20b0625 0x25c20b4a1d8cc2 0x2886024811e943f 0x192a511c1010231) (w 0xe406c4a2588d6 0x28a62338646944f 0x289a515c32f0835 0x11543234a2d82a2)) (q (w 0x28c63058416945f 0x34a519c4590c99 0x14140694a3582ba 0x28e638c8386946f) (w 0x28b251dc3d70a21 0x28c12f4a2d8122 0x28fe1fc8414947b 0x1af2520c6130c91))))) (q (q (q (q (w 0x290e02c87210e92 0x4020f8c04903e1 0x38c2144135826a 0x96a522c6190846) (w 0xa1c4904a478152 0x292e14289209493 0x1a9c35fc6bf00b1 0x29362d885f68d4f)) (q (w 0x293e05d863504dd 0x192a0d0c1a10a85 0x13642224a5188a2 0x95c307841494a7) (w 0x19ec19789ec94ab 0x247252cc41b14af 0x105252dc0b9016a 0x296652c8a5d8c0e))) (q (q (w 0x105252fc4670c9d 0x14944884a618942 0x25c06c4a638a46 0x299e30e825e94cb) (w 0x1092534c3d906cd 0x18542114a6b8996 0x29be31d864694db 0x97a538c5830d05)) (q (w 0x1c7c1c34a7384a2 0x29de13a826094eb 0x10a4215840308ed 0x29ee1dc804a94f3) (w 0x234a53ec6390c99 0x9f41304a7f8c6a 0x2a0e31988ec9503 0x2a1631e85cb0a91)))) (q (q (q (w 0x1c5235cc7470d71 0x12842f483d7073a 0x25c04d81608e2b 0x2a263a38708950f) (w 0x2a2e3a486a10011 0x2a3632b8655070d 0x10c2547c6530d19 0x75a548c3ff09b6)) (q (w 0x1d8c0334a938afa 0x2a5e197852a952b 0x134a54cc0b1087d 0x152a269c4d7071a) (w 0x67446b863d0b96 0x17ca26bc26d141a 0x17a22e6c0670b9a 0x21d400548d787ae))) (q (q (w 0xe2c1c984ce90eb 0x2a6e1fc84348717 0x17e254ec6070825 0x39a54fc3cd078e) (w 0xe3c4874aa18046 0x2a8e04d8a3e921f 0x1a7634e86130d35 0xde2552c3cd0796)) (q (w 0x1dc2553c0230052 0x1a72554c7570ace 0x2aae4fd82f909ea 0x2ab63f0855d1129) (w 0x2abe194832b06e1 0x2ab42b3855b0fd9 0xbec1f38a02955b 0x2a14013832b0792))))))) (q (q (q (q (q (q (w 0x280e2e5863d0a96 0x2ac601380290aa1 0x284a559c61d087d 0x5cc2694ab58c46) (w 0x15e41cc4ab782d6 0x2ae62fc85fb076e 0x2a43fc87f0015 0xcbc2984abb8716)) (q (w 0x2afe4f6867a957b 0x1ac419a87030e15 0xea560c009074a 0x67c0dc81bb0442) (w 0x1a8439d80090b26 0x1d2c3a487470d6e 0x15b438387050e12 0x103c1d28611066a))) (q (q (w 0x103e1fc84128077 0xbe42e681670631 0xfb4269877f11ba 0x168c2fd8a9f131e) (w 0x275c34c45cd846e 0x1a8631f84f1089e 0xfe4383c0970829 0x19c11483188e13)) (q (w 0x165c2fb49d785f2 0x8dc54f4ac38b92 0x200c3fe8ab8958b 0x2b1c11f8aaa958f) (w 0x1ff4259893b0b92 0x8fe1f488030eb6 0x8c3a989f10e9d 0x24ec3db4aab804a)))) (q (q (q (w 0xbdc18c4ac7906e 0xbdc48387c89593 0x173415782c7158e 0x19cc20585010d0e) (w 0x2b141f482371586 0x2b0e16387b28b9b 0x1cea11fc5cd047e 0x2742c983351512)) (q (w 0xfe42078415074a 0x2b2e16983188b9b 0x1364279868d13f6 0x1734403844f0a3e) (w 0x5c449d867b0ad2 0xd5424982c70f66 0x1ff43fd83e90bb2 0x188c32988030eb6))) (q (q (w 0x2a11fc23f1026 0x11c26a83938726 0x16c0ba804100fe 0xd041bd4acd876e) (w 0x151c0e2437b955e 0x17e4195802906a6 0xd06194834086a7 0x113c1a0835306e9)) (q (w 0x17ec1db840b06f6 0x8dc562898f07d2 0xc644d08ac68683 0xd4e28b82c7055e) (w 0xb1c157829f158d 0x147c0b48209040a 0x2ae424284870902 0xfa42fc8353155e))))) (q (q (q (q (w 0x165c56683410046 0x2b1411b83e90bf6 0x13520b4c6730816 0xd0603f83b9008e) (w 0x21321a9caaf1571 0xb4c54787931342 0x147c240835286f7 0xfa43398ab708d2)) (q (w 0x5d418e4517846e 0x151e11b831c82eb 0x17ee3a989a10f6d 0x5c416382af062a) (w 0x94c14681750a8e 0x5a428b82370c8a 0x5a6205823f158a 0x21020bac3ed1255))) (q (q (w 0x8fe421884d09be 0x1e4c3bf84df0ef5 0x2ad41bd823f1342 0xbdc3b182f887db) (w 0xe4426743ed87da 0x121c14e45178712 0x102c55d4485890a 0xfb418c45478ce6)) (q (w 0x5d428b8457055e 0x5a42698ab7046e 0x28321f6c6730816 0x1f64423892b848a) (w 0x168c3c14aaf855e 0x94074811503e6 0x134c11b83ed0a8e 0x102c0b48673156e)))) (q (q (q (w 0x2ad63ad854687db 0xee608b83b90099 0xfb60b483ed1569 0x19ec30885710b99) (w 0x914329868907f2 0x20d4426823f1082 0x2a5c20d45cd855e 0x2ae60118546956b)) (q (w 0x2a1f6c16907da 0x6740e24ac58046 0x18a41228acd84da 0x5bc0ba4acf85a6) (w 0x9c0e24175846e 0x2b4e2d8855095a3 0x9b4329868b033a 0x1904157884d048a))) (q (q (w 0xd542e68aaf069a 0x268417c86290bb2 0x168c54b45cd85a6 0x1d3c04b87830836) (w 0x173611b8acf0b9a 0x7cc54bc5830cf5 0x21408a84150c0e 0x186c14c41158926)) (q (w 0x2b442a34299853e 0xa3418a429f846e 0x8dc0ba85cd053e 0x134c249864504a6) (w 0xfb4339840b0a2e 0x14d4405417582d2 0x181c197867b0b06 0x1e5c04b84150836)))))) (q (q (q (q (q (w 0x60400b8a5a853f 0x1041468312862b 0x2ae40ba45cd82de 0x124c0b483ed053e) (w 0x121c08a811682d3 0x1fe03f83ab099e 0x2adc11a803f008e 0x5d6339840b09a6)) (q (w 0x7ca14fc3ab07e9 0x45c24384cf076e 0xfb621785428757 0x1621fac7410d85) (w 0x884217c2f10e02 0x9c40de812b0422 0x282c5578847034a 0xabc41d87d9048a))) (q (q (w 0x1c0619783748d87 0x3a422b877b081e 0x940118029022a 0x134c55b84930a8e) (w 0x102c28b8175053e 0xb1442881690ce6 0x95433a803a9573 0x28fc38a80110116)) (q (w 0x2b3e2b18245081e 0x28fc5678255037d 0x2145154acf8ac6 0x1dec22b80e906e6) (w 0x1dfc3c58757159e 0x643b9876b0052 0xd542498547004a 0x102c28b829f0192)))) (q (q (q (w 0xe2c562820b0ce6 0x8c431486730816 0xb140b481751572 0x19cc2058851156e) (w 0x6944c5880c82eb 0x1d6c005429f833a 0x19cc205838b058a 0x2ae601580e89457)) (q (w 0xeaa0bac1751455 0x5bc11a8047022a 0xeae339840b09a6 0x16e44e1815b14b5) (w 0x5c0c0867b0bb6 0x295420d86530d16 0x9b4137884d0bb7 0x20ec17c8097048a))) (q (q (w 0x212442188350ec2 0xb4c15787630f36 0x9bc04b85da8ec3 0x1d3c3c9824504da) (w 0x1dcc3b5877f0f16 0x1d844d082f70032 0x145c24982d30756 0x1fa2edc6730816)) (q (w 0x5bc11a80470b9a 0x102c269864504a6 0x8c568407f8ce6 0xc4c146854702df) (w 0x17362ed864504a6 0x1c524e1c17f0e09 0xff41228a0b1582 0x105420d8017031e))))) (q (q (q (q (w 0x1d5c04b856314aa 0x1dac3bf878b0e9e 0x8c400587158ee6 0xe2c1aa85cd0416) (w 0x173624986730816 0x299438a81b714a9 0x1d3c0b78757012e 0x4fc1aa84930a8e)) (q (w 0x1c54033416f8b9a 0x5bc10582310452 0x176c03f85cd02ce 0x145c26983550926) (w 0x1fe31486730816 0x162c0b7c6a3070d 0x5c33d85850b9b 0x105420d860707f6))) (q (q (w 0x203c3cb8097134a 0x5d403f87fb1002 0x21440b483550926 0x120428f407f858a) (w 0x2adc1f5803f0682 0xf1c28f403f88d2 0xdb42a641758796 0x16dc4f888470a3e)) (q (w 0x1a2c0ce80b10b62 0x914136826f0ca6 0xdec424884d09b2 0x4540ba82f91342) (w 0xfc1698469156e 0x176e15786730816 0xe261c4839109a9 0x3242ed81151555)))) (q (q (q (w 0xe242fd4391858e 0xfc15782c70722 0x110a01fc6730816 0xfa1c8c641069a) (w 0xb1c563403f82d2 0xb1c4e344d5855e 0x243c4d084d48bb7 0xe26339840b0712)) (q (w 0x27404582550075 0x110a01dc40f147e 0x241a21ec43d0c2a 0x91401d403f807e) (w 0x44c0ea82988077 0x1512221caab1276 0x1f2c26ac1a50b6e 0x1f4a2fdc343069a))) (q (q (w 0xabc3db46a3858e 0xfc2ed4715858e 0x940118964807f 0x6742d8854c8bb7) (w 0x9b4329868b121f 0x9141578aaf109a 0x4dc28f896506da 0x268403382f90276)) (q (w 0xb4c18785db02ea 0x11a4339840b156e 0x176e4fc887a86db 0x2c07d829903c6) (w 0x1db422141e380ce 0x28144f144438206 0x110c0f149658cda 0x8a411a836d0192)))))))) (q (q (q (q (q (q (q (w 0x22ba0f1c03f0462 0x9c40ce81a51316 0xf241e5843d0162 0xd3426a88468887) (w 0x30c279843d0686 0x194c33d803b1082 0x282c23480c906aa 0x158c1578835048a)) (q (w 0xf3c2d885e689ab 0x19a427a851f0d36 0x158c03384d5109a 0x2b1c42487d90ec6) (w 0x102c55b8493055e 0xdb40f184690ce6 0x8d4114820b0206 0x11a401f823102ea))) (q (q (w 0x5a4339840b156e 0x13cc2fd843c83c7 0x19ec01d87c50186 0x158c4b286a30ca6) (w 0x1eec3d8836d00ce 0xb1c3e687530ea2 0x5d411a822906aa 0x2adc234803f0462)) (q (w 0x5a406486730816 0x78c38a81e30926 0xd0201dc99b0c52 0x241a01fc3eb0082) (w 0x12cc0b8803f1342 0x229422783708083 0x105420d83f9065e 0xf1c1e487a3012e)))) (q (q (q (w 0x1e6c527884082eb 0xc6416981e3855e 0x211a1a0c245089e 0x1a2c1fb89ad0b6e) (w 0x293c32984151082 0x1e6c424884d012e 0x91413782af0162 0x241c1b6c2d305f2)) (q (w 0xfc0ba80410682 0x12cc249840b0ce6 0xa5c0f4403f82e2 0x110c4524041822e) (w 0x9143d187e50e12 0xfc146831c82eb 0xfe0b8864504a6 0x10540f58607152d))) (q (q (w 0xabc3b1829783aa 0x1dd43a7893b012e 0xfe249803f0eda 0xa640f080ad022d) (w 0x5c403389a101f6 0x22920f0c2350452 0x5d404b844f147e 0x113c0f141758f46)) (q (w 0xc5c12282d306da 0x5c4205825303c2 0x124c1188175046a 0x160427885d683c7) (w 0x19bc21e859b1316 0x1d8c227878303aa 0x25c51f82af0ef6 0x9c014874f1276))))) (q (q (q (q (w 0x5d40f180250eda 0xfc1188229051a 0xfe249864504a6 0x19ec2c185350f91) (w 0x105420d8607065e 0x5d61638795012e 0x19ea01fc493007e 0x181c1fd80170b9a)) (q (w 0x15a452a84150836 0x1e5c04b81751276 0x20043fe8803101e 0xec314803f0ff6) (w 0xd54428816900fe 0x17ca01dc2c50926 0x45a01fc68b0b62 0x1d9c55d407f83de))) (q (q (w 0x152a0b4c40b0ce6 0x7be2d881e38c82 0xd0635e87490db5 0x295a1b6c05902c2) (w 0x2c455043eb8c0e 0xbcc1d5826f00ce 0x145c18982d305ea 0x134c08a8245156e)) (q (w 0x2ac2179c6730816 0x1e1c34586410b62 0xb4c17b8a0d0f26 0x285c19e85348887) (w 0x173630b844489ab 0x175e2418481090a 0x110c2eb8a17099d 0xa4122867b0b06)))) (q (q (q (w 0x8c074846f0eae 0x2adc2698115004a 0xa0420586450ce6 0xbce2a3849305e6) (w 0x175c26783b7142d 0xbcc329879305ee 0x8c01480e908de 0x191408a8547004a)) (q (w 0x19cc2058ab709a6 0x13ea179c1690076 0x10f422084810c7e 0x29841fb83f90ef6) (w 0x1843bf874f012e 0x11e42a380250052 0x102c28b864505e6 0x3a2179c03b0ce6))) (q (q (w 0x11bc51f8443810a 0x94322840b0ef6 0x19042a945d78046 0x19b431f869e8bf7) (w 0x28342db82d30f26 0x16c42eb85fb0f0e 0xf5c28585e709b2 0x1e2c5548757048a)) (q (w 0x9c014877f0ee2 0x102c3398ab70a8e 0x8c411b820b0926 0x1dec26c843c8a8f) (w 0xf5c51f850b0baf 0x1dc43a7878b012e 0x2c01280290efe 0xbcc11b854708f2)))))) (q (q (q (q (q (w 0x102c1c584930c8a 0xbce01d81690ce6 0xa0418982d31251 0x19cc2058ab7048a) (w 0x1a2c0f7823e8627 0x21341bd819d0ca6 0xeac17c8aaf04da 0x19cc205851705a6)) (q (w 0xbcc122876302d2 0xd5c21841ef855e 0xdc0dd43578a16 0x1b740048a87033e) (w 0x1c5c3a3874b0d52 0x161412a83870e32 0x1cd21d5c08b0cf6 0x2427686b10e06))) (q (q (w 0x65c0c783fd07f6 0x1622a3ca55082a 0x7bc18c43418682 0x102c0b48ab70626) (w 0xfac20d43138ce6 0x1e6c04b8a5887d7 0x124c15788450626 0x1a7411f431385e6)) (q (w 0x133a34dc4d9055e 0x30c09e8487122e 0x8c442281ef0d36 0x8d4114806702ce) (w 0x102c26985170ec6 0x160c28584d90ce6 0xf5c2f385b10bd2 0x8dc42485611086)))) (q (q (q (w 0xabc179883902d2 0xc4c10584930076 0x1d841468316827b 0x8d40338167027a) (w 0xc4c11b82310452 0x94c15782f30ec6 0x5a428b84930c8a 0x18a4339840b09a6)) (q (w 0xe2c1d8833c827b 0x19cc205880b0a6a 0x124c329867b0b06 0x59e1628813058a) (w 0x5820b4ca3f0a8d 0x1c5c110874b0dba 0xeac33a8a8d0bd2 0x158420784db0662))) (q (q (w 0x58604e812707ae 0x19cc2058ab70631 0xabc3fb87f905ee 0x185c34f41ef858a) (w 0x179c14e84d90b62 0x15841eb80fb0a16 0x8ac11c898300ce 0x8ae105866d05ee)) (q (w 0xa7430b8a930d2d 0x8bc4fd80fb0532 0x201a117c66d05ee 0x16c434f863f02c2) (w 0x179c09384d902d2 0x203c1eb8a3b0a16 0x8ac3ea8567045e 0xbdc33681ef0416))))) (q (q (q (q (w 0x145c06481670d0e 0x20043fd87590206 0xabc3fb87ff0eb6 0xb143fc88090926) (w 0x586339840b09a6 0x1e5c04b83eb14c1 0x4f4404880b02c2 0x4f601d82c50926)) (q (w 0xc644d080470081 0xf1c2fb4041846e 0x1fc02389a1079a 0x22da03fc2370632) (w 0x160c33d80410ca6 0xbdc249811500fe 0x102c55b82370632 0x16c44da40418ce6))) (q (q (w 0xfbc329868b0cf6 0xb1c02083890fa6 0xbdc16986290926 0x102c55b82370632) (w 0x14542fb40418ce6 0x1a2c2cb80e90b62 0x1e4c49d81150ca6 0x1db43ba80230ea6)) (q (w 0xbdc13780b10082 0x2adc11b831905a6 0xb1c12286730816 0x166c47240418c52) (w 0x19ec329888b1276 0x2a03fc4930b06 0x22aa0b0c07f0bb6 0x194c33d858309aa)))) (q (q (q (w 0x124c0b0886d116e 0x102c55b8ac90816 0x240c02c41678ce6 0x68c21a80bf02d3) (w 0x6fc0dc803706b6 0x28fc199808b04aa 0x91450583f9081e 0x17ec45741ef8c52)) (q (w 0x2c4138819d034a 0x7bc4528453087a 0x21a445987e50ac2 0xf341e583bd0792) (w 0x18a4122849302c2 0x59c118820b0082 0xbdc4b289d682c3 0x8d40b082f7154a))) (q (q (w 0x102c55b81670452 0x3020b0c0410ce6 0xfec27284150116 0x1d1c38f86d1070e) (w 0x16436386c10e06 0x2a3c03485b9025a 0xb4c4d0826f0d16 0x59e32982451416)) (q (w 0x8ae27384e512a5 0x84411085dd0d12 0x18a41228a0b03de 0xfec48842398ac2) (w 0x10540cb818f07fa 0xb1c3de42f394aa 0xd6e55c81be8627 0x19ea0b0c1610625))))))) (q (q (q (q (q (q (w 0x1e4c19886530472 0x241c3bd82f7081e 0x3a414084530eae 0x102c55b811501ce) (w 0x1dac3b980250ce6 0x1db449d85690046 0x1dd424982c70ea6 0xbcc22984428627)) (q (w 0x19ec0f7858b0ef6 0x18a41228a0b0ca6 0x8c3b58773004a 0x144c34c43898ac2) (w 0xa6c089861701d2 0xe243c982f70532 0xc4c10582310eae 0x24ec2b481d50cde))) (q (q (w 0x1dd401187530f16 0x1040b080250eda 0xb1c339840b156e 0xb4c01f40418926) (w 0xd6a01fc653120e 0x9bc34580b10bba 0x6fc2f0836682c3 0x3a421e802b0686)) (q (w 0x58416989068627 0xbcc420825508a6 0x21242b0858b0472 0x1fc329867b007e) (w 0x20ec41a8a0b109a 0xb1c41e8ac70ad2 0x45418e82810fb2 0x102c55b82450e2a)))) (q (q (q (w 0x18a415780410ce6 0x28042a9403f8926 0x67431e85cf0d2a 0x241c169826d155e) (w 0xc74140803f1212 0x914339840b156e 0xb1c41e8ac70ec6 0x1c5426182af106e)) (q (w 0xc4a01fc6290082 0x13cc061808504aa 0x162c42082f308a6 0x282c329867b03de) (w 0xabc41d8835048a 0x103a03fc5610c52 0x210436185e706be 0x1a7431f863d0b62))) (q (q (w 0x242417c84f50d32 0x19c2b0807f109a 0x8a411a88490fb2 0xfc10582370462) (w 0x2b1c41b84c30ad2 0x10438a883d0ec6 0x214455b813d0076 0xabc16386730816)) (q (w 0xec43384930c52 0x21ec2c189f8807f 0x25c20a86070cf6 0x106249800b0f42) (w 0x1d3c49d8097052d 0x10624980410eda 0x15a420d833105e5 0x1dac3a7893b012e))))) (q (q (q (q (w 0x7843ab876d0ee6 0x102c12980410462 0x18a41228a0b0926 0x19ec4f688aa8083) (w 0x105420d8607065e 0x124c02087a3012e 0x2964422404190ce 0x124c157879b012e)) (q (w 0x4f442881750082 0xfe249803f0076 0xa72020c5790a59 0x8bc564407f81fe) (w 0x1a2c1f78a4c8187 0x45618c82d31342 0x7bc403845313fd 0x159c14686170c3a))) (q (q (w 0x3ec3ea8317053a 0x82c4fd898305ea 0x194c33d8583022a 0x94c33780c31026) (w 0x20043fd84930c8a 0xec3ff86290eb6 0x200c3fe893b02e2 0xfc3fc813d101e)) (q (w 0xabc3fb40c3858a 0x30e162803f0186 0x1e5c14081ef0fa9 0x276c4038a3f012e) (w 0xbdc18c83170416 0xabc3fb88010ff6 0x295418a841a822b 0x1a2c034809703fe)))) (q (q (q (w 0x26840b3826f04da 0x59e329824505a6 0x58435282ef0d4d 0x68c01b84530012) (w 0x6e40df8807033e 0x1e5c14087d503de 0x274045809704aa 0xc5c1058ab5010a)) (q (w 0x162c40581670632 0x204c329867b0b06 0x20043fd8759022a 0x15a412288030eb6) (w 0xabc3fb866f0ac2 0x5c449d80c30c52 0x1ff43fc813d0926 0xb1401f87ff1006))) (q (q (w 0xb1401f8ac30076 0xfe04b8a548077 0x19ea061c5cb0aa1 0x20f454a41158ca6) (w 0x1c5c3a5873e827b 0x1b5a0b0c3870b82 0x59e07c80090d56 0x1cda0bac66f0535)) (q (w 0x2429486b10e06 0x14742f7869c83c3 0x113c28c41ef89ea 0x146a114c4f107d2) (w 0x128433d422f81c6 0x16cc1108952846b 0x2211cc5e30bd2 0x254439642558d4a)))))) (q (q (q (q (q (w 0x2ec1384297870e 0xbd61fe861085e7 0x1a22189c3f500b1 0x2ec21943158ad6) (w 0x146a1adc3f9063b 0x21ec005438989e2 0x4ce01281328717 0x2a4a1d5c3cb0d21)) (q (w 0xcac1a843eb840a 0xd3e195834e86a3 0x13e21fac3cb09f9 0xf2c27f44438796) (w 0x134e1e685d4899f 0x102219fc329067d 0xf2c27d4409865a 0x6b601381ac8797))) (q (q (w 0x3121e6c3cd0ba5 0x9406340c5804a 0xfc61e383f0818f 0x1121e3c3c707e5) (w 0x8c02140458046 0xcf6194833c8087 0x3021f9c32b1355 0xefc1ef40c1803a)) (q (w 0xd1e010834687bf 0xd2a1a4c0210691 0x6c01e434b8042 0x13561e184ea807b) (w 0x13b2272c3c309d1 0xf142e244e78786 0x13ae1e285c089d3 0xf8219ac3210669)))) (q (q (q (w 0x7c0d543e1877e 0x13b61e285c28357 0x27ca279c2851345 0x167450744f5848e) (w 0x13ee2668a1889f3 0x298a27ec01b126d 0xf140b044ff864e 0x144e31a88fc82c3)) (q (w 0xd4a28bc01d14b5 0x1ab40044353953e 0x14a636080588013 0x1622a3c6bd00b1) (w 0x1c741c340598d8a 0x151e3a48546870f 0x1bda2e0c74b0d91 0x1d2c39c45c38e96))) (q (q (w 0x9563a582548b8b 0x1c3a2e9c74b13c9 0x1d1c36545d58e8e 0x17763a386d08bb7) (w 0x162004c7410011 0x1ccc1c340598e66 0x17be38186ba870f 0x1bf233ac7030dc5)) (q (w 0xca400546918e06 0xcb6196800a8653 0x2a1cac3950015 0xcac005431f863e) (w 0x1a6e3b4800a8657 0x2a351c86b0015 0x1db41cc400b9112 0xd1e19183468733))))) (q (q (q (q (w 0xd2a1a4c3230691 0xf041a3434b8646 0xd261e08348868f 0x277a1a5c3c10695) (w 0xf241a846a58eea 0xd3e1e4834e86a3 0xc7a1e4c3c907e5 0xa4195431f8ed6)) (q (w 0xfce00c869a8657 0xe6234dc7730d45 0x1e0c1c543998eea 0x1a8e3c3887e8717) (w 0x2a353c77b10e9 0x18d41ad400b8f22 0x19e35280668d53 0x9ba355c24504d9))) (q (q (w 0x113406346ad848a 0x109a063c0ef01ce 0x185c4d446b18c32 0x1af633689988d77) (w 0x10a2360c66d0535 0x19041a846c3876a 0x1242362c43d087e 0x8dc18c46c78ce2)) (q (w 0xc6e118831a8d93 0x1b2e18f869b1239 0x1092368c6b30e69 0x18bc13646e38c32) (w 0x9e452086808def 0xa9c15e87f68dfb 0x1c261d9833c8e07 0xd2a387c5310a5a)))) (q (q (q (w 0x6ea38ac3c1125a 0x6f20c6c19f031a 0x83628b81a3041a 0x145a38bc2170bd1) (w 0x136434c4719833e 0x1c7652786a905a6 0x1c6238fc4d90a19 0x2b4c34547198346)) (q (w 0x1cde15389c68e67 0xa9c425473992d2 0x1c6413647418fa2 0xb9c317824709ea) (w 0x1d2630986468e8f 0x1d2e3fa82a51029 0x152a3a9c54f0f0d 0x266a3b0c68b0b62))) (q (q (w 0x134a3b1c969054a 0x11142a983cb00ca 0x1a9c351819d08a2 0x293c506826d0162) (w 0xcac317824709ea 0x28742d2864705aa 0x184c33086630cca 0x19634086850c32)) (q (w 0xd0e26c83430879 0x5743b4c21f0619 0x10fc014832c8edb 0xf4c4a94775887a) (w 0x5743b488828f43 0x269a3dec8710f47 0x1963b1896900ca 0x1f4e02c874309d5))))))))) (q (q (q (q (q (q (q (q (w 0x1a2c14a81fb0ae6 0x19400541fb8cbe 0x1f96151896880cb 0x22123fec4510c8d) (w 0x214130406580ca 0x20f62e186be906f 0x5440a4815b05a2 0x1a3423e80f8909b)) (q (w 0x21a630d825e88fb 0x11444a7486b8d02 0x214437e881a90db 0x21d61fe84148dfb) (w 0x21ee34285ab0715 0x21ec43fc2ab1335 0x2226309854a90f7 0x20a445ca1d0d01))) (q (q (w 0x1bf2452c3fd016a 0x154a032c06510f6 0x6fa37ec641069a 0x36243dc0390aca) (w 0x254a457c03302b6 0xa52459c4dd09c6 0x23f60e888b781f2 0x1ff2032c0651109)) (q (w 0x1944b447fd8c76 0x95c0cb874680cb 0x238a481c247115e 0x17541a448e3924a) (w 0x2a484c529120f 0x16dc345406580ca 0x115432649178c56 0x24b60ab85109253)))) (q (q (q (w 0x187a49bc62d139d 0x16cc2e9493b865a 0xf641e888b292a3 0x260e1e7851c92cb) (w 0x26662a482070359 0x134a4d0c34d1316 0x81e2a4854f040e 0x245a4d1c15d10e1)) (q (w 0x197c49b49a98cbe 0x26d631d8a2e9357 0x1f1a4e7c15d0619 0x24da4ebc15d029e) (w 0x1c824efc65f05ae 0x14a24f1c3e102fe 0x2112170c2df05c2 0xf3c1ba49e592ee))) (q (q (w 0x6c06a49ed865e 0x25dc4cd49f1803a 0x27e62d2888293e7 0x27fe33185990d05) (w 0x1a32500c4070c3d 0x125420a42eb85d6 0x177c2fe4a0587f6 0x18ac3444a0f8a1e)) (q (w 0x2af420b4a198b6e 0xdc403d80429457 0x18ec528407b86ee 0x19603287de86e3) (w 0xba4517c5b90d15 0xf4c4a84a418cbe 0x174a4a8c5e90bca 0x85c4a885870b1e))))) (q (q (q (q (w 0xc9419386108b0f 0xf141e18688864f 0x293629185d28b1f 0x1a32528c34102c9) (w 0xcd252bc125024e 0xff420a84170746 0x151c35f870504aa 0x197c09682ea94b3)) (q (w 0x125426e847e85d7 0x11ec20a4a5b87f6 0x4b40694a6387f6 0xa8c40d4a8d828e) (w 0x295c17580d29527 0x293430842eb8cbe 0xff405b83310696 0x28441eb836906ce))) (q (q (w 0x296412a85d50072 0xc9c4f886bf0a52 0x1a0a05bc563140a 0x25c40d4a4d8b56) (w 0x8e418a85d2952b 0x127c28485050642 0x28142c78415082e 0x268632089a0862b)) (q (w 0xc54192858705a1 0x1bd42b1825302a2 0x163c52086bf0a8e 0x28144f882eb0cbe) (w 0xb43a342d18c46 0xc8420b46f581b2 0x298c2724a97864a 0xb9c527868d1543)))) (q (q (q (w 0x298c23f4aa58cbe 0x3ce1fd80f3093a 0x7ea23fc1090829 0x197c2c782e7141a) (w 0x2abe3968aa4893b 0x65420d83a70b29 0x2abc2e28255002e 0x91c0c08a97016a)) (q (w 0x6f42f381bf0ad6 0xbac4f885630bd2 0x1cc03880d5115e 0x656311803301b2) (w 0x264420a83a3095d 0x1ca439884e507f2 0x165653185470626 0x12be357872b095d))) (q (q (w 0xe8e20a83a3082d 0x1c000824f016d 0xf4c24f850a800f 0x17161d185d2816f) (w 0x1ca60168017037d 0xf5c0de81ff0bcd 0x143a395c2110072 0x1842557c3bf0786)) (q (w 0xb406c49e193c2 0x2ad60ae8aae9563 0x2ade1cf839d0835 0x2ae61df83c50bcd) (w 0x35a55dc28f04c1 0x7ea55ec01d0036 0x125428641fb848e 0xc9e12383269583)))))) (q (q (q (q (q (w 0xa52561c1f90d15 0x3c0de4ac58ae6 0xe8c2574ac78372 0x2b265318415095f) (w 0x17a44a883dd0d7d 0x2b4609580d2959f 0x3340de4ad58292 0x3360cf824904e2)) (q (w 0x2b5e17782ed0d7d 0x2b6610b821f0ff1 0x21fa56dc2d30d2d 0x21fe42e88170b56) (w 0x2a5c37a815d05a1 0x188c32f858f032a 0x174c0798a5085a3 0x2adc1ef85b3144e))) (q (q (w 0x2a5c32f85e90bca 0x27c435987270d7e 0x16cc1fc85c481e7 0x1a343458a6309ca) (w 0x214256eca970b1e 0x160c079820b0632 0x2b7416982d70d0a 0x1acc39a86bf05a2)) (q (w 0xbac4f88a41032a 0x188c2b1865f0b1e 0x7440c7803e85a3 0xa5428285b3109a) (w 0x161c375868d0d16 0x1b5400380f902ba 0xc543078a0502a2 0x65435f8a970dea)))) (q (q (q (w 0x197c4f88a410b1e 0x1e311856305d6 0x2544105831910fd 0x1c16986850b06) (w 0x2a5c50286f502ba 0x197c2c781950d7e 0x188c52089f105d6 0x82c18c40078ac6)) (q (w 0x1a142c1887f01e6 0x1c56e82d305ae 0x1afc359873505a2 0x29040ca89f105d6) (w 0x188c2b1865f0b1e 0x3ce042886a800f 0x222c00380971036 0x203c2cf880a800f))) (q (q (w 0xb461f4851c832b 0x220a18ac6270d1d 0x1a142c3c38b0b3e 0xcc0a680d88d1f) (w 0x1bd61f3851c8dd7 0x19f2003c0070d1d 0x1c4b4467d8b3e 0x1a32003c9a700ca)) (q (w 0x1c3bb406589b2 0x1a3e52183de800f 0x34a003c0070015 0x9ba426c0890166) (w 0x16d42f2487f85ca 0xbae31182ea92a3 0x290e0df81810379 0x66a56ec4f10a39))))) (q (q (q (q (w 0x1c641374adf8dca 0x7bc4fd4ae184da 0x33448d41ef8632 0xb8c18c85290416) (w 0x27ee1238ae105a6 0x36407c81511549 0xc4c01686d50e62 0x2d424e85170d7e)) (q (w 0x197c3468a6309ea 0xb9c13681a3033e 0xe8c488449d848e 0x27ae32089ea95c7) (w 0x1f7a572c44f0a35 0x1e044a94007800e 0x254a573c8a910f2 0x2ba640087590ff6))) (q (q (w 0x2bae4f88a9712a5 0x174c05985b50a8d 0x1c9439187211236 0x2ce2f485e507be) (w 0x294436e85b50ba5 0xff40414aed82ca 0xb4392891b049e 0x48450880d507be)) (q (w 0x17940398aed0246 0xf142f147258bd2 0x1a3c11c4aef877e 0x289c06c82eb0066) (w 0x8e63118a41157a 0x36420d802d0669 0x1ca419a468f944e 0x178c3078ac49483)))) (q (q (q (w 0x1c8419a83df082e 0x4ac0948a8b0e0a 0x2cc1088a59109a 0xb40698a27157a) (w 0xa52059c0d90066 0x62a094c12b0252 0xf7c2f481b7036a 0x16d409485470e42)) (q (w 0x93429381cd0aee 0x34c5138abd0166 0x13a2059c0d90066 0x180430583470a86) (w 0x105c4c88211036a 0xf7c19a85e30bd2 0x1d0c38687230e0a 0x2cc1c385d302fe))) (q (q (w 0xcc0168a270472 0x90c12f40b381b2 0x28144e1868e8317 0xc842094239952e) (w 0x4ac4a945b5864a 0x9b413882110442 0x242c314819f019a 0x74409440cd94ea)) (q (w 0x21ec10882210d7e 0x95437686e50336 0x2902094c91b1516 0x5fc108872b0e0a) (w 0xf0c285472b92a6 0x28143954743877e 0x1d0c2da89f10836 0x270e0da82728e57))))))) (q (q (q (q (q (q (w 0x48609281210529 0x1c945768573049a 0x1c9657789f10bca 0x2b1611080730bd1) (w 0x290c52087290251 0x4a6019822101aa 0x2906254858b0cf5 0x2a2c09086db02c9)) (q (w 0x184406685270aea 0x19ec562849b081a 0x196419382b51482 0x62c50580950112) (w 0x5243954575810a 0x8e63a188af0472 0x2bbc54b8a410165 0x2ce32c867b0936))) (q (q (w 0x2b8417282e312a5 0x35a36dc033005a 0x1a2a395c1490172 0x188c24e45bd8b7a) (w 0x5bc4c8449d85d6 0x364346802d09ca 0x2bac0b282e9144e 0x29d433a82eb0c46)) (q (w 0x21420b7c5d30e5a 0x1b5445b42e98552 0xb9c34542eb8ae6 0x164c1c3873c8e87) (w 0x16437982268e7b 0xaa41578816916f 0x5bc56280b295db 0x19ec24d84a11482)))) (q (q (q (w 0xabc40d416f8cb2 0x1bcc1138a4295e3 0x89e35f805904aa 0x295c579c0b901a5) (w 0x2bde13481bc95eb 0x1a572c4f115c9 0x25448d42e985d2 0x35431489c295f3)) (q (w 0xc6452882d30246 0x2b14392820b0422 0xad418389f10166 0x19ec254849b0942) (w 0x1c961c18aef0cb2 0x93429386290c21 0x270e1c186bf04aa 0xc1c55e86290ae9))) (q (q (w 0x196433d8aef0942 0x254610889508aeb 0x18a457dc2e515c1 0xe0c4e18afd8316) (w 0x6fc5458ade9387 0xcc1108adf9486 0x15d44a889c30443 0x2140448095081a)) (q (w 0xacc12983830e4a 0x1c9657786590cf6 0x18944a8c60b0a85 0xcd427481b5082e) (w 0xf7c01685e30bd2 0xc5450880d5068e 0x59402b81270246 0x1b74391873f0e0a))))) (q (q (q (q (w 0x174c0bf8ac50e1a 0xad454b80b302de 0x19ec254849b0942 0xc9a059caef0cb2) (w 0x934066416f8c52 0x2bbc066ca751216 0x22404a857502de 0x126c18387250166)) (q (w 0x2ce32c867b0952 0xd1c2a184ed0aed 0x26440cf8527039a 0xb419a862914b2) (w 0x289c389870b0e8a 0xc1c52886b301b2 0xf7e4f883830702 0xe0c1c0824715f5))) (q (q (w 0x28440918a2689d3 0x91c05c887e89db 0x91c1718ae08aeb 0x2852392c3830702) (w 0x15d41ef873f848e 0xe0c1c0849d0c52 0x2d454543df93e2 0x12761c1819b0dca)) (q (w 0x224c46482f90d41 0x1a8646a88ab0f06 0x239a26bc4d711b1 0x21fe44b88cd1316) (w 0x21fc4c78a031129 0x227226bc6a109ae 0x239447888dd131e 0xbe40f744d789ae)))) (q (q (q (w 0x1d6c40188091026 0x9a40d284d7101e 0x105c4c883690c1e 0x2c4129849d0e52) (w 0x6f40ce81bf1486 0xbac34541ef8c52 0x2a9413480b50e5a 0x6f431481ef048e)) (q (w 0x35406c807300e2 0xf7c02880690066 0x263c3b742eb93e2 0x1df43ac878106ca) (w 0x270a1efc0210036 0xe0631483810e4a 0x6fc4f0820b1595 0x1b9436b819b01f2))) (q (q (w 0x18442938a8b1236 0x14401982470706 0x18a444183df0702 0x22404a8411081a) (w 0xbae12982eb010a 0x2b9c57489251161 0x15d41238a1515d6 0x9a414a43818c52)) (q (w 0x1ca407c84170c1e 0x6f40e8819b0002 0x1b640388a43037e 0x35406c86ef0dce) (w 0x14401983870d5e 0x2a5c1c0805500a6 0x263c446405584a6 0xf0440088a906c2)))))) (q (q (q (q (q (w 0x7e40b04381877e 0x60c36d81ba8707 0x246c1268611030e 0x220c1ef83811472) (w 0x1034438816f0c52 0x15404480950822 0x126c25480b305d6 0x19ec15982b50942)) (q (w 0x14b445440558cb2 0xcd400181d08167 0x59402b84ed0242 0x1b7437787050d1e) (w 0x106c2e9838702fe 0x48629988a880af 0x5fc02b87050251 0xfec1fe832f0242))) (q (q (w 0x105420d82b50c1e 0x27c454b86790472 0x160c18382530cb2 0x15e2c5858d0b0a) (w 0x6ea066c16f0199 0x6c00f80050336 0x94c1c386e7019a 0x126c059816f000b)) (q (w 0x2242c585850b06 0x196402b858d012a 0x2540448004819b 0x2bf435f400582de) (w 0x66c19a887b0422 0x2a2c12a86e50e0a 0x3d414a412984a6 0xc6438282d30a8e)))) (q (q (q (w 0xe41058211066a 0x6240c181bb0372 0x4a41268611030e 0x3d40c58a0a81eb) (w 0x141fd84130c52 0x2140b780950112 0x13e0278220800b 0xc642c782f91425)) (q (w 0x47c1058629008e 0x1dcc3e08ab91002 0x3340278005077a 0x244044809502de) (w 0x16342c58057010a 0x1612986590b0a 0xbd2023c67900a9 0x1c2c19a404f849e))) (q (q (w 0x1c9411386b30072 0x7d445b405789d2 0x5c06a81bb0172 0x27c402b802d0e52) (w 0x7bc134868a80af 0x3640398071037a 0x1a401988af01aa 0x48439e856b00ae)) (q (w 0xfec1fe832f074a 0x105420d82b30c02 0x19644f88a97008e 0x11e02a8583060e) (w 0x15e2b6818b0c21 0x59a038c4e913f5 0xb4c1368295033e 0xcc56f820b0632))))) (q (q (q (q (w 0x183c505807100a2 0x94c1c2856f00ae 0x282c4fd4057810a 0x1444307814902b6) (w 0x2241d283a10826 0x6ea038c5b5012a 0x33648d81870306 0xe41238a0b0c22)) (q (w 0xfec5448413066a 0x1c42c9873d0e76 0x2542da82b300ae 0x1c632c82b50112) (w 0x23f207acafb13f5 0x67c48d86d70dda 0x82c18c82d304da 0x14c028803315be))) (q (q (w 0x104c1ef860f01ea 0x254044873d074a 0x33439d40518b6a 0x184407a85930066) (w 0x91c505837d07f6 0x94c02b807100a2 0x220c2da80950112 0x2cc15a86590566)) (q (w 0x1402386790c52 0x1c17480550b06 0x11e01680d4800b 0x1432002c0050eed) (w 0x269a028c123025a 0x25a40038af1000a 0x218449287f8800b 0x15615482b310ba)))) (q (q (q (w 0x15e1f4844f0a41 0x1a038c5b10d11 0x156002856300aa 0x293c136829f100d) (w 0x204c311824705ce 0x47a059c2b30ffe 0x1a2c47240cd809a 0x160c2f985b10b96)) (q (w 0x3d646f8629046a 0x17e426c807111c9 0x23541f482d105f6 0x224c46f80f50c52) (w 0x2a7c16989250f06 0x202a038c2370632 0xdac2f840f58566 0x20342e5852b150a))) (q (q (w 0x8d42c182b30ffe 0x3d632c80b301ea 0x203440483e905f5 0xacc3ad88030ffe) (w 0x220c03880f50166 0x19642b1855d0ace 0x2ce26c8a8e80e3 0x1eac49282b30f2d)) (q (w 0x158c02a80710f4e 0x25a43bb8007000a 0xb941718528800b 0x1c617389aa80ab) (w 0x24a207ac6371451 0x17440d641218c76 0x4a631c854f0a92 0x4b61f484670a41)))))))) (q (q (q (q (q (q (q (w 0x59e31c89990a9d 0x5be31684df0d11 0x15042d88adb04d9 0x29ca0c1c633034a) (w 0x6942a14189814e 0x1834506419b8c66 0x9ca0cdc55f0336 0x92c12a41d18176)) (q (w 0x182434541ef8492 0xb404680d88423 0x1ac41d886e28443 0x8e62ea8a38844f) (w 0x8b2126c65f1095 0x3c12b422d847a 0x93e13e896e847b 0xa7e31d844b1271))) (q (q (w 0x2052171c2a912d1 0xcfa172c2bb0552 0xec419f42e99366 0x12f434042eb884a) (w 0xbe613f8a2485eb 0x34a0cdc3450335 0x100c30f42fb82a2 0xdf60ae8a2686d7)) (q (w 0xe0625183d71259 0xbca1c2c45d0c95 0x128c51f4387834a 0xf7e331867e877b) (w 0x18e4208c4610c8d 0xf5c2b285e6893b 0x1a5426c850e89af 0x293c307843289d3)))) (q (q (q (w 0xf743d044ed8176 0x15b625a84248acb 0x7022b7c60b0a7d 0x19744a941c18416) (w 0xb7c109830c8b27 0x17c629688448ba3 0x10c232cc9f504d9 0x196c2c9468f87f2)) (q (w 0x15941d3850a8b27 0x16cc32e8953159e 0x24dc0a5815f0b72 0x1a2a1d3c30d0bfa) (w 0x1a862ef85650cb6 0xa7c09cc1390189 0x10ea14fc4030882 0x143a09cc4410272))) (q (q (w 0x63c28b46b187ae 0x6945048271032e 0x1b5e01c82450c66 0x129a36dc3f714c1) (w 0x155c4f744a782a2 0x16cc4a946dd87ae 0x18dc32546e78b72 0x1c2e31b89208ddb)) (q (w 0xbe2392c4590c9d 0x18dc48f47298c6e 0x1cf6052842a8e77 0x1dbe27884510879) (w 0x25323c0c1ef04e1 0x9523d0c0a914ce 0x153a3fcc089012a 0x2140c548038c72))))) (q (q (q (q (w 0x204e054894c901b 0x18cc05d83451535 0x112c31d813890f7 0x183c21a487f8806) (w 0x147c2408352911b 0x10c03b8079025a 0x10e23383e906f2 0x143203bc1ef0d7d)) (q (w 0x4dc34c412d8942 0x10ec21e8619018a 0x183c138437989e2 0x18cc05d8345086a) (w 0x6ce0d980d487d3 0x35a0b4c1a302d1 0xa0c327451f82b6 0x8ce11985f2912f))) (q (q (w 0x143a44ec9510861 0x1a52454c06f00d6 0xee408c48ab89e2 0x22c6320854e8773) (w 0x142a45bc63d1361 0x137428648e587ae 0x297433d44998932 0x6ce0d9827091fb)) (q (w 0xcac012863f1231 0x28021c9c3930d4e 0x252248cc66b0c7e 0x19424849298b56) (w 0x1a32496c3f70c0e 0x1a2249cc62305ba 0x18b426f853f0c0a 0x94414e4951868a)))) (q (q (q (w 0xb1c15c8864931f 0x70c03c81c69333 0x70e2568a3e80f3 0x1a62256c5c70aa5) (w 0x15da4d8c4ef0cd6 0x108a2bbc5650bbe 0x277429649b38652 0x124c34049c390ba)) (q (w 0x263e333898e93c3 0x225a4fdc96f05c5 0x16fc3454a0188ce 0x204216fc62b05be) (w 0x14b44134a038556 0xbae1758426904f 0x1a5c34a813b0885 0xeb403e83f0942b))) (q (q (w 0x1a2203ec5f30bf2 0x1140e343f18ca6 0x24dc3038430808b 0x2a454045f389be) (w 0x290e1ec850e8bf3 0x29461ec815f0a21 0x25a2022c0790089 0x1084384407984a2)) (q (w 0x257454085310a5a 0x155c2db89508a63 0x10ee30e843a8aaf 0xd3a384c65f12d1) (w 0x182c515434f8052 0x15be2b7843492a3 0x4ee09d84890795 0x208a244c5e10aed)))))) (q (q (q (q (q (w 0x284a2bbc81d0aae 0x6941f445e18c6e 0x28ae48980d287d3 0x19fa17dc0bb05f5) (w 0x7541504a8b8b3a 0xcc0168076953f 0xd46014835080ef 0x6521e4c0290791)) (q (w 0x28c4d3419593f2 0x2ae60548776954b 0x1c52385c2850e15 0x197452d47158042) (w 0x154631c855094b7 0x2292455c63f1155 0x18c42b748a58496 0x22ce1e188b28adf))) (q (q (w 0x8aa365c3f30d95 0x27411e422b8786 0x74631a81d0847b 0x13b2480c6331201) (w 0x7c0b444ed8c6a 0x23ee31a88fa82d3 0x1b9a2b2c3bf0ac9 0x18b42f946e7878a)) (q (w 0x25961e189648be7 0x1da496c6011259 0x18ec14f40778036 0x2b161e18ac8853f) (w 0x12222cac3c30b29 0x2a5c52c4489877e 0xe9e26f83a694b3 0x2b2601380290a99)))) (q (q (q (w 0x2292565c66d12d1 0xf2432348a58112 0x2b1654b8ac48793 0x1a8228fc0330a3d) (w 0x178432346a1877e 0x1b1e07e86c695b7 0x11ac56fc2870c9d 0x2ba64fa8a0c95cf)) (q (w 0xb4c16a8acb0d31 0x2bc60428a7295df 0x246a0b1c34102c5 0x24d21a0c197031e) (w 0x15ec0ba4afb84a2 0x19c407e829c82eb 0x297c142804295fb 0x2c0603c825e95ff))) (q (q (w 0x1a22581c03301ad 0x1a72582c68d0402 0xfdc20a4b078b92 0x2c2e262888a9613) (w 0x21d2360c2f70d81 0x19943414b0d8112 0x94412d4b0f8b56 0x2c4e17386f69623)) (q (w 0x97a01bc03714d1 0xedc340497992f2 0x2c563308a698cfe 0xd3a58bc27d128d) (w 0x20a258cc45908da 0x1e6258dc82b122e 0x293a4e0c15d1382 0x27041864b1d848a))))) (q (q (q (q (w 0x2c7e32989369383 0x23663f5821f11b1 0x9b2590c6671295 0x208a591c60d0bfe) (w 0xe40de4b258c5a 0x9cc301826a964f 0x9ce051826084d7 0x180e2338451069d)) (q (w 0x1522589c2471625 0xb7437b4b298c72 0x18fc1bc46f7848a 0x2cae2dd85d286f3) (w 0x1aca596c1a504d5 0x94451e4b2f82be 0x2cc619e8534947b 0x291a599c273138d))) (q (q (w 0x137c4a14a4784a2 0x2cde0ae86b0966b 0x96259cc6670d05 0x2cf630d8b3b81c6) (w 0x29c223fc10708fd 0x9dc12c4a718926 0x2d060b48270967f 0x10c25a1c4590879)) (q (w 0x5ac18d4b45868a 0x2d1e00884fc8637 0x25a25a4c6391491 0xa8c47987cf1642) (w 0x271a5a5c2bb0572 0xe7c2874b4d8996 0x132c479439f8a1a 0x23ba460c8c10f9e)))) (q (q (q (w 0x2d3e0ca88110b46 0x29325a8c2b90f89 0xa2453e4b538cce 0x12cc20386c696ab) (w 0x2d661a6813896af 0x284a174c2e90845 0xab44b44b5b8c5e 0x271a5afc7b916bb)) (q (w 0xe6449d4b619392 0x1a8c195816696c7 0x1ee25b3c63316cb 0x26664cc87d10576) (w 0x1a9a5b4c2bb0015 0x19b45094b6b8c6a 0x47c243810096db 0x1c1c3bb4117822e))) (q (q (w 0x1a0424986011296 0x2dbe31a88588c03 0x18043e482b910b9 0xaec428460192fe) (w 0xa0c300800b16e3 0xaec42f460196ce 0x2bb44324b7391d6 0x19b4576c9690546)) (q (w 0x266a5bac2530cc2 0x2de64288b77856e 0xa0c5ad8b750c02 0x1a941bd460196ce) (w 0xbf635282fc86f7 0x14d2116c6a50459 0x18d446546a5883a 0x2dd625e82e896cf))))))) (q (q (q (q (q (q (w 0x1c3a5b3c63316cd 0x18c44694b7b936a 0x28744a548d391da 0x1884300864891db) (w 0x9401484408c03 0x1806300888496fb 0x2dfe26c89e10a19 0x22aa5c0c0b101ad)) (q (w 0x166c2994b838b96 0xca61cc8328970b 0x159c449433b8676 0x2e265a6800a970f) (w 0xd0a300c6290c01 0x16bc0eb43438162 0xae415187b69717 0x94c5764b5f96be))) (q (q (w 0x173e2e7855295db 0xe225c6c6610d29 0xe262238171097e 0x234c315862d1195) (w 0x2e3e4c0896891a7 0xe0a5c8c2d712d1 0x18bc3d743838ad6 0x29fe3178a7e8f5f)) (q (w 0x1932541c62f1505 0x87c26b464d850e 0x2e5631086489727 0xb4c2d884d90d39) (w 0x1cf6265873c972f 0x2e6612982891729 0x26e45b38b190251 0x11644dc41299732)))) (q (q (q (w 0x4a65ad8b990252 0x1c3a5ccc4551371 0x2de44bb87ad1692 0xa1c3d34b498c02) (w 0x2d2430086210c92 0x2d6c15d8b6b1732 0x18d43d24b498252 0x25ac5198b6e8f4b)) (q (w 0x18043108b490f3a 0x18cc3d4479d8252 0x18845198b668c67 0x1e743008633050e) (w 0x1eba094c8850252 0x18b4468479d850a 0x18b446347af91ea 0x18b446648c791ba))) (q (q (w 0x1e745ca48f191e2 0x112c387479d8c02 0x253c14287a5136a 0x18043d38601128e) (w 0xa14491879c8f4b 0x180431987a50f3b 0x4a644281290f3a 0x180622286650795)) (q (w 0xcf402483b1023d 0x1e7638a83668c67 0x160c2d58ad90bd1 0x23d615c89c68f4b) (w 0x20c2094c6290251 0x22e2418c129164a 0x1b1a316c8c50c5a 0x167410346c7880a))))) (q (q (q (q (w 0x25ae184850c918b 0x19fa519c2b90f85 0x1f9440d4ad98cce 0x2d2619e89b6964b) (w 0x20ba5adcb691035 0x26ea172c2e515da 0x52c2864aed8c66 0x2dae199841296cf)) (q (w 0x21123a5c9c50e95 0x2943bb48458546 0x2dbe1da833e938b 0x198c3328a450676) (w 0x291626580a5023e 0x1fda5bcc9df1045 0x212a5cac80713be 0x2d225ccc8d113be))) (q (q (w 0x83c1864b498762 0x2d32170c52905c2 0x1ed25cdc969054e 0xe7411c4b9d854e) (w 0x142c32d865d0692 0x137c49b85f3081e 0x8454d87788473 0x17cc4394a9b803a)) (q (w 0xf0448448738646 0x1a3e26f868e9213 0x1a34107865b0fa5 0x2e7e18687690bfa) (w 0x2a8a521c1551485 0x137c4684aa38946 0x2e8634585fd0ca6 0x2e8e54782a9047d)))) (q (q (q (w 0x2a5d2c2a712d1 0x12e408c4ba78582 0x2dde5bb881a9753 0x2eae10f8563074d) (w 0xe7c287821d13c5 0x184c34049e3861a 0x83c1a28160975b 0xf04186839f13c6)) (q (w 0x2ec615b881a975f 0x10da5a8cb511045 0x1a9a5d9c01d0042 0x25ac5474bb589be) (w 0x1f3c23287c2976f 0x2ee615d88d08f9f 0x2d125ddc4a1176d 0x1f125a2c4df07f2))) (q (q (w 0x22ca5dec8d10582 0xb7e34582df0b76 0x208a5dfc4a3138d 0x2de440a4bb99772) (w 0x22e44a187c496f3 0x15de2bb882a9783 0x2eea5e1c4590d4d 0x13745604bbb89be)) (q (w 0x2f161e785109583 0x1a025e3c2d71081 0x2e8a5e4c4cb0dc6 0x2e665cc8bbb178e) (w 0x103a09dc13b0539 0x10221abc3f906ae 0x2945e44409891a 0x19632f8064891b)))))) (q (q (q (q (q (w 0x29aa2bbc5771051 0x8c0754a6b814a 0x2f1e0428a3e9747 0x2f2e2a086051431) (w 0x28325e6c0851611 0x1943ec4bcf8486 0x97c30e8251088a 0x1945e7825e80cb)) (q (w 0x874563406585ba 0x1b3c36981ef0626 0x16fc19184e30182 0x92c4fa801d078a) (w 0x2cb44808b230a86 0x192480c1a5141a 0x97a032c35506a2 0x20ca032c0650c2e))) (q (q (w 0x1f6c0d28b1314e6 0xd542378065158f 0x19614580dd01c6 0x226416e8aad1201) (w 0xb7448048998fc2 0x233c3f489018aba 0x2266064889908ae 0x2264429845710b1)) (q (w 0x197c49c406580ca 0x944222884709b2 0xd4412f86170c3a 0x23a442f88cb08ae) (w 0xa2c06e80e300ca 0x226626f8ae880cb 0x1a3c467c53d0bf9 0xb7449c860904da)))) (q (q (q (w 0x2ab626f87e70fe2 0x2f3e14580e304bd 0x19455682dd1131 0x2b1e14580e3158e) (w 0x9b45e8c1a302c1 0x196c32e849f0bfa 0x24e411c8bab0c12 0x1fb442f88bd05ba)) (q (w 0x23a43c2887d115a 0x137c2378355158e 0x1052032c065085a 0x7bc1fe826f0102) (w 0x1f4a3c2c5b504aa 0x17f432d8a0b078a 0x9b23e9c93913ea 0xa944b4487d83de))) (q (q (w 0x20e415287fe915b 0x111426c893891d3 0x185c03c832b0cbe 0x37606e8ac78c3a) (w 0x9b432f819d0ec1 0x185c12180dd1082 0xa2c5e7888504a2 0x174a06ec2dd00ca)) (q (w 0x197411c870d093e 0x24dc1e083490cb6 0x8e621688730d1e 0xf061aa85370eee) (w 0x9b413780bd02d1 0x11bc1e080648a6f 0x214416e80dd085a 0x208c49588ca80cb))))) (q (q (w 0x199c4bf8b7681bb 0x2dcc1e0c2a312d2 0x2e3c3ff47619052 0xaec15b82a31136) (w 0x1d863b0819b103a 0x22523ffc19b11bd 0x1d843ff881d1256 0x1f7c0b382dd01ba)) (q (w 0x2d140b3885e81bb 0x37442b885910a6 0x11642368b1904fe 0x9444a0406580ca) (w 0x97c30d897e81bb 0xec3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544757697216952384430357291049),(3,66498742336053757865033852),(4,14794586003383372529668),(5,2064508),(27,3837359656632314044433),(29,8154023897059201384501),(30,9740205152083120300036),(31,414377898519330841),(32,16040943845),(33,75264524615074624495222936),(34,900821091886612632),(35,184661330094096389),(39,4501537032622934810643),(40,53332488216599),(42,14610172621787475607558),(43,8892344074404871348384),(44,14942214005766452543494),(46,1008911880453062808),(47,105565935583377),(50,37222785689806248776183329130088939617),(51,95668115996806),(56,69825498636347),(59,193138595286318047908881178633),(60,12148170810),(61,7969898772232433631384),(62,8892402623398043582625),(63,75565907362117206267904156),(89,1004372544281559102),(91,508960090515742797),(96,10256777031044749778962),(97,9408947495606859382950),(98,10604445847),(99,64382089016960940734840968),(102,66498447125093785481150608),(110,1139545959749345461),(121,139102986346517),(122,140204444491977),(138,69827377856604),(139,6862909458232288379020),(144,136903627710648),(148,974901),(150,563003286044188704),(153,10403119255),(154,122610177753243),(156,9076770979996205891736),(157,628949106085844857721984532634),(158,837765198806908986),(176,277332120402588647808542720046),(177,1947304454500553425822304321011718),(179,136904701427880),(180,193138594917351635189179219972),(183,572024230268117079),(186,1067482317055287474),(188,4169450606599229415441),(191,14352044320389790793794),(193,631424986975536369779744325673),(196,117110539198617),(197,12147916851),(198,468399103009906696),(202,139104126631980),(205,463918595274424361),(208,35667149065323534627446819),(213,10847144907794660253730),(214,11678318759),(217,35665156537706858974199828),(224,828755251309903921),(225,562997787881611284),(228,8892199939422498898056),(229,869294245496037512),(232,47832916869145),(240,262474119589653374185372696580),(241,130857387614374),(247,1769950940862922756),(248,1062962223612510365),(253,172883050780657005901862081266930277285894),(259,9372054006909886062790),(262,141570425950819764567814723265310247419908),(264,572022031244574771),(272,184665178854596613),(275,1130522268021661844),(276,9408924968811891450057),(277,2576128491667288936085706539925510),(278,1085464828318040198),(279,68010268698585251703890069),(281,1085498367919104169),(282,563017030879158357),(284,314472437053737909420095504446),(286,382835108740145157),(287,9371954913421210411066),(294,1135009369202589819),(295,136901748498601),(298,14499438098204019703812),(302,828761849185149081),(309,4161060886),(313,101167217746073),(331,12950091770787864870978),(332,104466155389082),(335,9187451444438664528024),(360,8892344075504718520480),(367,1416263397509954253663455898288411655410941958),(368,8032148663392491718352965956927494),(369,12483272769),(370,1135012671697354817),(372,626473226154834541713504747720),(373,8412688192243150422164),(377,531472588141281305),(378,139104999973077),(380,1121531562246447257),(381,436896994557108244),(382,1148522920890466438),(393,14794640053176776130566),(394,544987237797502998),(397,7121298991500185804953),(398,531476438915366937),(399,67),(403,67078128689211),(404,128657491853509),(405,199),(406,1728646),(410,1459208065542299652),(413,1053968221517553861),(414,116561924391109),(415,125358017413317),(416,119988322805682997972582406),(417,972895723387936791),(419,179226167279687),(420,179227241021511),(421,179227241136199),(423,14362935495),(424,15436677319),(425,72845935074565467380719792),(427,35666890770370808653717577),(429,531476438915391513),(437,1126035161202991282),(438,1582186419313723367543556622385158),(440,136904298913976),(444,9408852906269715513496),(445,628931877675074408737221099578),(446,3578997148809330630676),(448,4169401056556357263389),(449,277332120513269112250800029745),(450,1121531562246709432),(451,4353895519989184929817),(452,9408852905719825440925),(453,228),(456,8523395679932774949014),(457,140202632503382),(458,1925254),(460,128657491853447),(463,53332622811168),(465,46734747738132),(467,172882219850887986820508720680906210541574),(469,139653010940059),(476,6346400623618463793296),(478,436896998315237396),(480,1139536611886243893),(483,1080978823225868432),(484,16711876807),(485,1144037465621479582),(486,1080995317913796782),(495,16980476139),(496,12396716465226405969936),(500,463918595274252313),(501,16040427691),(502,292185285143130409415026720791),(504,572025880072536158),(505,7),(506,1144037465621446814),(516,117661972979867),(519,50583374045252),(520,136905708183753),(535,2555776748051376657561661292544006),(541,9076798002144061472947),(542,999917878962077846),(545,1008928926708973726),(574,5719953981876340755230205973585938),(575,46734747377693),(578,995415926924337330),(580,1360499281025226840769628169463433708523732998),(582,1139529467276009625),(588,572010485097168925),(590,136904701550793),(595,563003286043729945),(598,9076883580983415718054),(599,168797668211071234014984479319514989953044),(615,1144036915530088606),(617,1144046262788374702),(618,12913288357932669026334),(619,4169459609948582707241),(626,12913153249393756520478),(627,12913288357382577635358),(628,77078245480485821390389280),(629,13503521126143666995246),(630,51682885484569),(633,9187491964736656031880),(634,8523309078),(636,1139539910891774092),(637,9334975845334053494932),(638,193140408490553001469529890820),(639,255045572327589054522597621764),(649,53332152950815),(651,193138595101796555179694358532),(655,436871705521209361),(660,14610172612439680614406),(663,132506520682669),(664,1121522214719889577),(667,19607877700601622512822469478997688324),(675,14351918195407746891782),(680,1121527164602728614),(683,4685981958111478079561),(690,2292174757820739162940200003551238),(694,9335038908376978964628),(695,4058752127208035762198),(698,64875145715737),(699,594280739987717655566857543732),(707,16980484208),(711,69827176611919),(713,2576170576490284032236265043787782),(714,20604981281222445425494349635869868038),(730,6174711875),(734,4686022498755132506159),(736,3219733),(737,3219773),(738,973052910733325468065098907668),(742,8191322758108935512214),(743,9408947492308324499622),(744,572019279445483552),(745,14499618272979467206722),(746,3252551),(747,7969885235041178214486),(749,3252501),(750,3252503),(752,16712130686),(759,3350793),(760,15839215674),(761,572010484829044798),(764,1121513417351700637),(765,1071983719337214118),(766,69826371108926),(768,42208120937321059761590064915854639254),(769,136904298930375),(790,1144031967324332116),(793,64080448024509075166568596),(806,1121531561642369177),(812,572022030170832934),(826,3350817),(830,1139548160853319900),(839,4686004472810408943686),(840,3350845),(845,79),(846,140203706269886),(848,1416257952161194309489453994390389930370252806),(849,1884262),(850,1062975420973654229),(851,1753174),(852,51682885672985),(853,64875347222566),(854,64875347222550),(855,14794766178158820032578),(856,508960090515644448),(857,15089787958356128956422),(860,3252489),(861,135802438246554),(862,1148524020402372762),(863,14462598659850004201478),(864,1148524020402372778),(865,8117526774615312072845),(866,67103352950441143751065734),(867,8191345281055881388189),(868,1085473625820471456),(869,1697253593662491852804),(872,12949965645805820968966),(874,3219739),(875,2089281329887581989890235014782992),(877,950328247362166804),(878,4685981960860659884105),(881,1130524467246309524),(883,2576145827663652890332513010057222),(885,184663529318678545),(886,140204444418232),(888,2271823009066154195719340926566406),(890,8892344075504718553248),(891,69823350874150),(894,1071983719337238694),(896,936859236700323909),(897,102266124640285),(899,414377900465627161),(900,12483289211),(901,1148554808472903833),(903,15369666760),(904,3285319),(906,3763523139640452431888),(907,4169450606598088400937),(908,193138594917351632440735694852),(909,139102986543277),(910,77078245480402807456940057),(911,122602056810528),(914,136903627571353),(916,1148554809278111897),(917,53328394526728),(921,609136322100148160639510954046),(923,10469515323),(924,12483526721),(925,140204444131497),(926,9335025395927688126617),(927,64875145846825),(928,1135009371148746817),(929,572024230805094459),(931,314460346467205027742626217988),(932,16846364888),(933,102266662387777),(937,1107994371125469286),(944,1139536611954237588),(945,12483657793),(948,508942496181854240),(950,4169401045560502591513),(951,9408960997608574730390),(954,1108007568621101206),(955,1736788),(960,118781315505997179472887812),(962,973056537584571277249391673348),(974,2109623164542644871220977918410760),(976,1013428677709832349),(977,8854874040282728701977),(978,626469297182688124894374920233),(983,1144052858179518583),(990,8855445997435404754969),(999,8006589573652508475420),(1001,172883549362874648922745686691443124715536),(1007,1376296),(1010,12482781237),(1020,118780098020886115820675078),(1022,16711950551),(1025,136904701427878),(1030,12147122197),(1033,8302007727800892956829),(1037,1474612),(1043,15839166516),(1048,139652339499127),(1051,12349513749),(1054,11695587048793571459078),(1058,125356808347701),(1062,382823562593116179),(1064,1572928),(1075,1638472),(1076,16845807764),(1077,139102986346644),(1078,136904701649111),(1080,1835104),(1081,963840145755758654),(1082,50583239294995),(1083,136901345820841),(1085,463918596079820825),(1086,118781315506010374686162948),(1087,1121514519011049624),(1089,1966192),(1090,2031736),(1092,138004683088038),(1093,16980344958),(1094,531472589483565078),(1099,136903694753961),(1100,4685936918815998197801),(1102,35667149065321336745279526),(1104,954858789118541908),(1106,46730989215763),(1108,53332622319625),(1109,1148555359906701527),(1110,12482781229),(1111,436871705521192977),(1112,127008023036070),(1113,2576128492272046993798200480104454),(1115,1148557009375518910),(1120,9150580424255361155100),(1122,628950013591942883427355246765),(1123,1144037465016688736),(1127,4685936917165657014311),(1129,139653413519479),(1131,4169450606599229481008),(1132,8855446054062535483441),(1137,138554639753340),(1138,508960090515800137),(1140,900822191598796865),(1142,139102516387966),(1144,1144046261109710960),(1146,10469515317),(1147,16577396917),(1148,1080990369707925609),(1149,51682885484566),(1150,563009333223923732),(1151,47834259308569),(1152,2576165636820381350675018540195864),(1153,2576106203607872226059147735670804),(1154,1121531561642467497),(1155,218259903807559),(1156,30830265051100522454581254),(1157,15089733908562725355524),(1158,1876077),(1159,127006881472551),(1160,2150158270771006118228631549427716),(1161,12148162581),(1162,16980517093),(1163,572024230469492798),(1164,140202431144114),(1165,14647012050793696116740),(1166,1582191371073917402547305542893572),(1167,136905707921577),(1168,1121531561441165465),(1169,17114800312),(1170,16175112365),(1171,1085493417700032556),(1172,140204712960173),(1173,56629010014249),(1174,75565981279679744934830142),(1175,99517144965268),(1176,117110136447129),(1177,495453140527923222),(1178,117110136520861),(1179,572024229395619902),(1180,572024231006289985),(1181,137455463710854),(1182,1139548160517644445),(1183,572010485164728352),(1185,436900846606229533),(1186,9076770979996407218326),(1187,16711999672),(1188,17114833132),(1189,139104999874717),(1190,8302007727800892760212),(1191,16711999704),(1192,125900725854228),(1193,2150158270771006118235229424582662),(1194,572024230804963387),(1195,136903627808952),(1196,122610177507483),(1197,136903694753973),(1198,136903694655657),(1199,136903694655641),(1200,1085498366040219817),(1201,869294245227577480),(1202,2576128492272047016320048250077190),(1203,16845832373),(1204,1523770),(1205,436900847075991615),(1206,1121520015763742889),(1207,12550865077),(1208,8449581680389965529224),(1209,106115422920873),(1210,102816485286041),(1211,16980418733),(1212,1139540462862246036),(1213,15369674953),(1214,869289847181066376),(1215,139105000005805),(1216,139103590375597),(1217,1013431976714305617),(1218,7121258459103539544200),(1219,136903694753945),(1220,436895897662758932),(1221,127008023060646),(1222,9408839395470833500310),(1223,1139515171880214682),(1224,47834460618772),(1225,990912329042010260),(1226,139105000104109),(1227,1876102),(1228,138551351279669),(1229,1409068),(1230,101166412267655),(1231,136905171460262),(1232,127008023060648),(1233,123149664657433),(1234,3557064724),(1235,1245208),(1236,572019281995743291),(1237,572010484828979259),(1238,8523368657784919367830),(1239,140204713017564),(1240,1148553160010981566),(1241,990910679573217414),(1242,16711868617),(1243,139104396026052),(1244,17114800344),(1245,139103590449325),(1246,1135043453592805429),(1247,75263491412734719762284680),(1248,76168968148188647481917488),(1249,139101106733120),(1250,86321931657300),(1251,1277980),(1252,139104999973021),(1253,65289853292827638014066824),(1254,12080873537),(1255,436884902143983641),(1256,6899884008971761623103),(1257,68010047053911997807755400),(1258,9335025397028340605081),(1259,1008892082800304153),(1260,139100301926452),(1261,1148555359034204350),(1262,1139541010738446400),(1263,572010484829003835),(1264,16980590685),(1265,1248986026960085592082140691559725640196628512),(1266,139100704579642),(1267,954862638751514776),(1268,9335065932719427125272),(1269,8523395679382683590806),(1270,905332385880088645),(1271,4685981960860727042128),(1272,1677885447),(1273,16980418604),(1274,69825297104947),(1275,35738288791561),(1276,139104127131760),(1277,101167217483841),(1278,16980467941),(1279,139103993372892),(1280,1121520015763841193),(1281,1135001672419336245),(1282,53332421550100),(1283,121506639347867),(1284,463910896545333256),(1285,7919255559),(1286,56629009989673),(1287,38387564173825979718180896),(1288,328785314464317460),(1289,2080894),(1290,77078245480485829914345686),(1291,1062962223813861533),(1292,572024230469492830),(1293,869299194036486193),(1294,16980598910),(1295,382851052867067929),(1296,8117490725474308169876),(1297,66498963696978244198965396),(1298,1121531562246471833),(1299,328785314934104084),(1300,136905708282057),(1301,815249391236620310),(1302,3579051196402905620505),(1303,4686022498755535159343),(1304,54431530385428),(1305,954848888547188789),(1306,436884899660742676),(1307,3579096243393221804052),(1308,14610298737421724516418),(1309,508960090381426720),(1310,102816485187737),(1311,50583374045204),(1312,563017031214604365),(1313,436900845800628241),(1314,626473527832797034120977031321),(1315,959369537316626589),(1316,1121531561441042585),(1317,1121531561441239193),(1318,1139548160047939757),(1319,47832916967449),(1320,436899746289295377),(1321,9076766473646993752159),(1322,414377898519330836),(1323,572024230804463647),(1324,14124629661441085538430061719322673156),(1325,572010485097603098),(1326,67626139820052),(1327,136904298799288),(1328,563003285440184340),(1329,52232909922324),(1330,382835107532316680),(1331,14161453204),(1332,16980590797),(1333,9335025395928627650713),(1334,1112510068736827588),(1335,16711876823),(1336,139104999022685),(1337,12550840468),(1338,15053020595190753755202),(1339,106115020169364),(1340,614085967448973804700899147924),(1341,121506505031821),(1342,136904701575352),(1343,17047404663),(1344,136901345747092),(1345,17047535735),(1346,140203907670214),(1347,713079154663467799570886598672),(1348,3252549),(1349,139105000054957),(1350,427877700808679444),(1351,572025880072405054),(1352,531478088451285062),(1353,12080128059),(1354,98961750958101),(1355,5704802324),(1356,9076798002144061571095),(1357,117655663714311),(1358,67626139820100),(1359,9224430485583491866778),(1360,105784551419031454325391380),(1361,436896998315434013),(1362,99516339626008),(1363,118761216090247),(1364,900812293511520361),(1365,8301940138067320078360),(1366,41210368156154607162703958017592270888),(1367,6510207008),(1368,184665178586120197),(1369,9076798002144061317270),(1370,53331616079897),(1371,46734680629268),(1372,99516339626068),(1373,9150449851205470584980),(1374,2147688455),(1375,1031432075196973148),(1376,572010485097603104),(1377,4686022498752112500783),(1378,307041169819196846699693965332),(1379,64986441331867806193360961),(1380,15973802119),(1381,17114816570),(1382,6494015097057497825330),(1383,1416251145683230387555718943855657895103545350),(1384,283744370790965268),(1385,1108012515215065199),(1386,436883800551792660),(1387,14462819353826145992710),(1388,16980476091),(1389,16711876734),(1390,9408852908468738850976),(1391,136903694557337),(1392,2393517471826589274457704316928004),(1393,144294679113638350865364395617479913684996),(1394,9408852908468738793632),(1395,136904298537113),(1396,572013783833624617),(1397,17614096571487847502423012084151386128),(1398,626466878703895658916027277460),(1399,1148553159808393279),(1400,12550840341),(1401,17594266624020),(1402,4686022498750031929364),(1403,3837206520499141795848),(1404,982950083301382103002163331078),(1405,117110539198621),(1406,986392784549593245),(1407,75264524615074624495427752),(1408,12147916858),(1409,184665178586136593),(1410,572024230804963375),(1411,1148550411903025342),(1412,116004651442196),(1413,139103321694334),(1414,50583239335955),(1415,1139536614571860141),(1416,102816686710932),(1417,8523309094),(1418,17114833101),(1419,136904701288617),(1420,136903761911961),(1421,72544035489869416978956340),(1422,47832916992025),(1423,572025878663061566),(1424,139102516633757),(1425,6644285478),(1426,12483723329),(1427,3837251556495415623705),(1428,136905171460294),(1429,973059258368722765155406544962),(1430,56629009915926),(1431,1012664271464551554390421651462),(1432,1062975420369567944),(1433,101167217713180),(1434,4685909891720541642781),(1435,4169401061504159588377),(1436,139104060407995),(1437,977380636888342677),(1438,1130522815629566101),(1439,106115020243097),(1440,19607695129199792226807735304943960068),(1441,9187478466035421749398),(1443,193140409339130255956431208457),(1444,76473450452714648235475141),(1445,1117009813629837365),(1446,139103053717532),(1447,1067479014090604588),(1448,963869286773473345),(1449,1139536614571597997),(1450,75264155639655804647571608),(1451,8302034752697527656605),(1452,74357461274957479163797656),(1453,16912908353),(1454,12482682909),(1455,105565599793205),(1456,139104999972892),(1457,9224480051020600803506),(1458,16711483494),(1459,436900847075991583),(1460,16911966261),(1461,414377900465790981),(1462,16845856894),(1463,125357748953229),(1464,12885925941),(1466,626473226154857059711641600200),(1468,64684394348895839225126964),(1469,136904567349460),(1470,1108004270019068039),(1471,1139548159644278816),(1472,83015275585544),(1473,9408965510005369086167),(1474,129207985799341),(1475,1026930674324283433),(1476,121510330073116),(1477,9335119983065339117739),(1478,1148557009711120606),(1480,102263104741439),(1481,4169459609948582846505),(1482,64684394312867042206162988),(1483,140195182403647),(1484,42208100588053021179603272137204998209),(1485,1139532216055316545),(1486,810733699196215348),(1487,1416257950333444938340986920340260737679228934),(1488,76170222414207216939442238),(1489,7969822186296669536391),(1490,12482781213),(1491,16911966237),(1492,9335038877586894831764),(1493,172883549261425458169246658303491752402950),(1494,16980566236),(1495,10231749296970681247706307921892605183819195424800),(1496,12080128045),(1497,64877494984711),(1498,117656267792479),(1499,38388006990260992337477697),(1500,1135024765921837121),(1501,38388006990260991867658305),(1502,1135024764311224385),(1503,85768417288277),(1504,64685353471484788189347905),(1505,136903761535062),(1506,114905475416096),(1507,81919790997589),(1508,1139529467276009620),(1509,314472437459624835183918432294),(1510,116008476704853),(1512,2271904730338006202847581962575911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1593576,get4 s1593576 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1593576 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb20c5c18b04d9 0x15745748b2d1646 0x1cc0b143ed834a 0x1ffe07e8ba882c7) (w 0x21c242fc2dd0315 0x4060406580ca 0x1afc29487850bba 0x8e2000ca5100a2)) (q (w 0xe7420945dd9132 0x225633389688f0b 0xf061c583c11035 0x22663298a410dcd) (w 0xc324a0c3c116b5 0xd941b081b50a12 0x14260af87d286c3 0x24e25a2c94110a1))) (q (q (w 0x9cc5a24b738ca6 0x199c3f2406580ca 0x2d1658882e28fcb 0x118c0728a451295) (w 0x2dde3338680948b 0x2e3e41182a31082 0x1a023f2c7e50d01 0x20b449c8ba98ca2)) (q (w 0x132c5c784df0fca 0x9840328465089a 0x1f9603280a5148a 0x2eba5c7c44d1771) (w 0x2ee60d187d302be 0x10c42fe8bcf9756 0xfb445a86f70a26 0x194c32d865d10e6)))) (q (q (q (w 0x282c26f89390c0e 0x11945a582dd048a 0x20ba5a5cb8f089a 0x137c5a5882d16e6) (w 0x21025a5c465171e 0x23445398b8f8552 0x9b25e9c0a5089a 0x22d432d865d179e)) (q (w 0x24dc2f989f50bfa 0xfb45d98513163e 0x2ece26f82dd10e6 0xaa44b480a514e5) (w 0x2d2c5e98bb311e6 0x2dca5a5c465089a 0x1fa43f98b7389be 0x1f945a58bb38fe2))) (q (q (w 0x21440328465089a 0xa8c5bb88428fcb 0x132c5228261104a 0x1f9442d8065014a) (w 0x6241548842948b 0x291446d82bb104a 0x19603287e510b6 0x202c4db8b490d01)) (q (w 0x1da43fb880f0cce 0x9aa3f2c2dd02ae 0xe2a3fbc01d003e 0x1da44418a45924a) (w 0x55c18682150fca 0xb7422b89c7054e 0x2a7654e868a8fcb 0x17d41f085b1073a))))) (q (q (q (q (w 0x201c35985a50e4e 0x83c10a84e3079e 0x2f04288820b043a 0x55c3b488cd061a) (w 0x22e43e283550946 0x1f9423788a30ef2 0x278a2d2c06505ba 0x1da449c865b0cba)) (q (w 0x227c3e1815705ba 0x11bc1aa85dd10de 0xb742d2842d09be 0x2cec53945a580ca) (w 0x169444245f584a2 0x1f2449287cc8b4b 0x115c3df8a511132 0x2ef426e84e30f66))) (q (q (w 0x2eec54782bf0d16 0x1f4416e86530942 0x1de63a887bb0f86 0xaf447788e31021) (w 0xb740ab87690582 0x1942d287790fcb 0x52e0a58b2e8b4b 0xb740cd81670f95)) (q (w 0x11b422c87c50f7e 0x2cd435347799632 0x66c0b388bc8f97 0x1f2e3e588b9111e) (w 0x1f2a408c977100d 0x11b422c877905ba 0x169603285a51632 0x1f5c15385f50fb1)))) (q (q (q (w 0x1942d287b10572 0x26419989888b4b 0x128c51d89c28133 0x2f423bcc85710a6) (w 0x196c32e826d07a2 0x27d42fe850b11ca 0xcf23e5c68d15d2 0x1e9434285330762)) (q (w 0x214c2b3891510c2 0x1f2c283885d10c6 0x128c42788530ef2 0x14da19ec8570f72) (w 0x105400a8155028a 0xfe4207850d13ea 0xcf422b885909be 0x1ee4251884f10aa))) (q (q (w 0xff41a0414590ae 0x26c23f8a55067b 0xec44db447f8946 0x944341848509a2) (w 0xcf420a43b1902e 0x27741d8809b14aa 0xf64430852910ba 0x213c42a85111476)) (q (w 0x215c3dc84a30eca 0x17d440b433d8cce 0xcf40aa852908fe 0x1ee43b2884f10aa) (w 0xbb417782d310ae 0xcf60a282e71066 0x242452d8b2b0d11 0x554082859315ae)))))) (q (q (q (q (q (w 0x14342858415073a 0x137c1fc840f0d1e 0xcf4429845710b2 0x21540a282ef05da) (w 0x1ee42518765109e 0x17d4419410590ae 0x219416382b5102e 0x2c42082c7b9020a)) (q (w 0x2a8c42b414584fe 0x94413f825882ab 0xec61738833067b 0x9fc4d5896f1065) (w 0x21640aa88170762 0x1f6c3dc810508b2 0x1d82082c0650b4a 0x209446a897f167a))) (q (q (w 0x216c15e88090572 0x8740a9830c82ab 0xb040aa88da8763 0x41442d80650f8e) (w 0x19745dc826c820b 0x24dc4fa85fd0cb6 0x5565d585130be6 0x1efc16e84df0336)) (q (w 0x1d443e087bb0f8a 0x17f20cdc7cf0f62 0x19744398431175e 0x1da449c86070cb6) (w 0x1a9c44284df05ba 0x194205819b02ae 0x414232844d08c6 0xe7c0fa859288ff)))) (q (q (q (w 0x9b4289830d1486 0xb740ab89390c12 0x1fc43f487e109be 0x11fc3f187dd0eaa) (w 0x113420580650336 0x2144082846508c6 0x185c21d406590e2 0xeac30e813a820b)) (q (w 0x1cca09dc391135a 0x9ac137819d0c12 0x127c0b0419b8c82 0x1f2c32889e08877) (w 0x16d223fc2dd1272 0x9b4191832106c2 0x159c16e89f508fe 0x7bc3078b6a86c3))) (q (q (w 0x294400086bf04de 0x6d43ce40018fee 0x1414281830d043a 0x6d42da8000836b) (w 0x138c42f81a3033e 0xb742b383610786 0x1d8451e88e91202 0xd8621680a30192)) (q (w 0x13d40588ac704bd 0xd844d08a3d108e 0x32421689010146 0x10b448088de86c3) (w 0x14de384893888ff 0x68c0cf81b50001 0xb740c580018786 0x28f429b887909c6))))) (q (q (q (q (w 0x32421689010146 0x2c43ba418b970e 0x20e429b84f509b2 0x11fc320818b147a) (w 0x2c40cd418b8192 0x211c0ce86fc8337 0x17f432f826d0b62 0x11fe16e893913ea)) (q (w 0x2c412f86171565 0x10b4480884709ea 0xd340cd83908a6f 0x11fc26c85370b4b) (w 0x1941b0818b147a 0x24044a080a305ba 0x24e20c5c0c9085a 0x93616e8a8f049a))) (q (q (w 0xd8647582a9108d 0x68c0da85b50001 0x187454c826e8003 0x1364320825f0486) (w 0x62c51e824d06c2 0xb7403280c91202 0x1ddc21689410146 0x52c53a418b910a)) (q (w 0x142c2868413073a 0x9b434081ff0926 0x1944303865b0cba 0xb7434689f50bfa) (w 0x62e0c587de8297 0x1fdc2fe83c50295 0xa94408414b85ba 0x137c12f82511082)))) (q (q (q (w 0xb7443980a30296 0x2eac21d83568297 0x1a3432e865b0bba 0x68c46485fd078a) (w 0x21cc57489f504da 0x52c5da82dd0fee 0x52e0c58941110a 0x22e44ef8a73107d)) (q (w 0x62c4a080a30296 0x6d65398b988297 0x6d445c8b1f1185 0x250405182dd0296) (w 0xd3c487414b8316 0x18241aa85fd04da 0x2ab449c87ed0472 0x1f9c3f887e909be))) (q (q (w 0x271c16e818b0296 0x40c56c87388297 0x55c3b482bd169e 0x62e339814b05ba) (w 0x2e1c000809910f9 0x83c35f85b51126 0x250c3fb8aaf061a 0x625181570762)) (q (w 0x237c00085a51191 0x138c26f89010316 0xb74064894309b2 0x1f943bb80650296) (w 0x892000c8850296 0x1d402c86a10de6 0x62e108826c8133 0x138c04c81f503f2))))))) (q (q (q (q (q (q (w 0x250c24c8511057a 0x1f9c16e84a3061a 0x43f187dd0eaa 0x6428814b02ae) (w 0x9820a5cbcd04bd 0x89605181b584fe 0x416e892b16c9 0xd5e2db85fc849b)) (q (w 0x20a221dc34f02cd 0x2454441447f929e 0x23844ca880a8a6f 0x28c13f825a8b4b) (w 0x896112881a8bbb 0x1522126c001049a 0x182450645498656 0x9344e346a1922e))) (q (q (w 0x2ba44af847e849b 0x208a379c2b905ba 0x1bcc4af84df14de 0x4032824d0572) (w 0x22e04588748003 0x9361fc83fd0181 0x164a000c0010fbd 0x17f434685b9016e)) (q (w 0x1a3432e86e687fb 0x164c34546f38bfa 0x442847098dce 0x1cce2db8bca8003) (w 0x19400089d511e9 0xfb4480475196d2 0x123400043ed85ba 0x2d34340448d80ca)))) (q (q (q (w 0x123447a47618cce 0x10c45dc8ba0891b 0x197405f8bab0dee 0x24e435686070cb6) (w 0x1e3c45a88d109be 0xb741f682bb110e 0x12345d980c9137a 0x6245cd40bf8ea2)) (q (w 0x100c40d80a7084a 0x1d4600080bf00ca 0xe563208b7d0729 0x23ac1548a3d108d) (w 0xcec1ca80c907da 0x100c21284b7084e 0xd340cd4395814e 0x2bec1b082eb135a))) (q (q (w 0x100c06483ed05ba 0x206c4e38395014e 0x2fc0328885174e 0x66e3ef87510002) (w 0x207c41184df02a9 0x55616e875d1032 0x20ec11f8513173d 0x55c15383b11082)) (q (w 0x29c5e4423f938e 0x5543fb8189047e 0x403280c907da 0x55616e819b017e) (w 0x5843a283d50d65 0x221211fc56509d6 0x14f411f415582aa 0x10c42fe850f03fe))))) (q (q (q (q (w 0x196c32e826d0a26 0xb7449c86090c0e 0x5543ef42eb89be 0x20bc5b9882282ab) (w 0x234457d8b8e86c3 0xbac5d58508872b 0x282c45a85130346 0x1824329887304da)) (q (w 0xec616e84df1272 0xe541eac2c1138d 0x3241f683b111a2 0x624171436186c2) (w 0x2ecc1b088f3105a 0x405f819b02aa 0x55605381b4817f 0x5120cdca4d0715))) (q (q (w 0x206a0a2c81b014e 0x6d6535861d0bba 0x6d415381550f69 0x194246814512d2) (w 0xcb2032c0bf0002 0x1945b441458f22 0x89605f8225036b 0x29c13f8b1112d1)) (q (w 0xd8641787d1054e 0x1ed4053827f1689 0x6d411283610582 0x214403280bf0002) (w 0x157c1a2889c8003 0x6000887080cb 0x17f205fc2dd0d41 0x2a720dac3c50786)))) (q (q (q (w 0xc4c04f81ff002a 0x30436786d30b82 0xc4a00ac1b50102 0x93434586d303fe) (w 0x6d400a84150c0e 0x20613d825c802b 0x105204fc0a3125d 0x183c12d8085177e)) (q (w 0x9b2112c27b0486 0x1a3c2fe89f50a7a 0x8e616e84df0472 0x57c18680750a21) (w 0x7fc1fe87d280eb 0x1a3c2fe815f068a 0x137c17582390a26 0x8e616e81b50fee))) (q (q (w 0x262126c1f50131 0x976186851103f2 0x25a21b0c4e316cd 0x54137439596ee) (w 0x8e432c401584da 0x144211cc2dd09be 0x55c24c830d049a 0x1d41b0826d002a)) (q (w 0xc84207424d85ba 0x20411242398472 0xaf412642258486 0x16d41b08075002a) (w 0xb740da87f70472 0x128c04f89c6802b 0x3244428225002a 0xf040008253035e)))))) (q (q (q (q (q (w 0x1a8a112c77710a2 0x6742d8853d0aa2 0x2c6437b868f0bfa 0x206c5e182dd09be) (w 0x431d864c8473 0x456f8224849b 0x2a0211cc2250472 0x41412c43b18146)) (q (w 0x136426f86a708b2 0xcac1d889c71286 0x89400082870472 0x206a082c77710a2) (w 0x2ccc40d422584f6 0x8964288b69044a 0x183c13d88370829 0x3241608015105e))) (q (q (w 0x221415c84a3035e 0x414000822510a2 0x89658f86a6802b 0x8e622c82dd0016) (w 0x9321d8c24f1035 0x89408280150472 0x2144082800b05ba 0x2c8442040158eee)) (q (w 0x15841d3410596a2 0x14f40ff87d31212 0x17cc2fe815f0616 0x1bdc0da82eb0a26) (w 0xb741228a0b10e6 0x23041ca415f89be 0xae4151810502be 0x41612986730816)))) (q (q (q (w 0x2d7a0afc015089a 0x275408242258ec2 0x57c00a82b9044a 0x4142328ade820b) (w 0x206a082c0150002 0x5400081051262 0x4498881b16d2 0x164a000c851002a)) (q (w 0x10142b6401583fe 0x60008870820b 0x284a0afc1c10619 0x25ac34640018002) (w 0x1e7a0e0c65d09ba 0xc94190886f143e 0x8e644a89e0844b 0x1cd2126c001134d))) (q (q (w 0x196c56242eb9216 0x974345430b8c0e 0x95435b803c874f 0xd8430383a68783) (w 0x25c502815d0e0e 0xe40c78a5887db 0xce00780970066 0x1a0a1fec49f0e11)) (q (w 0x1b9a213c4cd0b5e 0x138c507443189c6 0x12362e8830d0e12 0x126624f83d30a21) (w 0xfb2275c2230619 0x5742e883fd036a 0x2e404b8a05036a 0xfb615b876d0d5a))))) (q (q (q (q (w 0x1ab21fec097152d 0xff41f6401d803a 0x9340ae84eb003a 0x124c4fc8b38803b) (w 0xadc29b85a487db 0x7415189690cce 0x763bb887105ba 0x2da21fec0bb0d59)) (q (w 0x22a406b401d803a 0x7600e88508a13 0x10c634584310d19 0xf8401e85ef0e4d) (w 0x3640378ab706be 0x1a0a29bc41b0a22 0x162c37345518b52 0x15b600e881a8acb))) (q (q (w 0x123618682230919 0x1c622d2c925100d 0x36406b81bb012a 0x1fe430581a08b83) (w 0x6862ae841b0826 0x15c402780f903f5 0x1b6456088b305be 0x57455784e30626)) (q (w 0x196c2de404f8d16 0x1c8c39085d30a8e 0x1a4453a41fb87c2 0x197c32d865d059e) (w 0xd8412e868b0b7b 0x17ce56186f08bdf 0x44c12f464d8b7a 0x196648a838a8227)))) (q (q (q (w 0x1abc12485270c21 0x149e37c86fb1236 0x1bc44fb80f301b1 0x1a3434584e303f2) (w 0x2af40d785d91752 0x57418681b50926 0x181c3c285bc81e7 0xd1c0d0468f8b6a)) (q (w 0x7ec1bf839d047e 0x6860da86bf0b6a 0x68401c85670b81 0x9740fc82e10baa) (w 0x6d4347868b0bbe 0x16d403a8ac1061a 0x143426f851106c2 0x161c33f41a182ba))) (q (q (w 0xa94424866704bb 0x40c33981a10432 0x21e2170c15d061a 0x65424687fb12ee) (w 0xa94424437f836a 0x2ddc342837f0432 0x2b041708493093e 0x22140ae8abd061a)) (q (w 0xb86126801d0cb2 0x2adc06c835f03f5 0x144403a80911312 0x6d42da81a106c2) (w 0x1a0d0c15d1582 0x124c340866701e6 0x15b4339801d0342 0x2af400082e100ba)))))))) (q (q (q (q (q (q (q (w 0x1762ec824d02ba 0x17415e89150f91 0xf4c246405d85c2 0x6d42da85110342) (w 0x1f32079c15d1582 0x128c24f87bb091a 0x1f320d0cac1036a 0x68407982bd0432)) (q (w 0x7455e830d00ba 0xb84126815d0ce6 0xd2a02ec2dd110a 0x6861b183690ab6) (w 0x1fba0fdc1ef15c1 0x7ec170c7d5132a 0x1c9c51683e083f7 0x1bec1678ab70d66))) (q (q (w 0x19cc107821f0626 0x1fbc10980988697 0xd2c3ea87dd132a 0x5745578ac10a22) (w 0x944333829110ee 0x1e2204cc9cf15e2 0x93c4ca8755043e 0x3621a5c6670eb2)) (q (w 0xd841a5809900da 0x2660ae89cf15e2 0x87c24c87dd0bdd 0x197c34684dd0786) (w 0xf0c0fd434b861a 0x1fec4ca888083f7 0x83c0fd86be86c7 0x57418684e30786)))) (q (q (q (w 0x1d1a0fdc2e106c6 0x21a40fd42e18786 0x197c34686730696 0x21404a8969054e) (w 0x7ee0428a8102ba 0xd2e153815d0695 0x197c346887905c1 0x5740ca852d1562)) (q (w 0xf0c339834b0be6 0xc3432f868d09c6 0x57404c81fb12d2 0x1a9c22a843c83f7) (w 0x17ca170c32b10ce 0x13d405882e107ae 0x136428881fb035e 0x1a3426f84e30786))) (q (q (w 0x25a40ae830d0cbe 0x26603a83f30132 0x10c20fdc8770fbd 0x197c0ae8abd063e) (w 0x2e544da807c85c3 0x1f634585b1101e 0x82c03e89f90d09 0x197c148815d061a)) (q (w 0xa443398001000e 0x1f60da864c800f 0x2e40ae8abd061a 0x1c0d7831f09ea) (w 0x124c339823905c2 0x26424a849f0946 0x74126856d00ba 0x9f44b389e0800f))))) (q (q (q (q (w 0x21ac04288af0fbe 0x7404c8493000e 0x1e02e824d0ada 0x1a04cc0ab14e5) (w 0x854186400785ba 0x21dc3ef80ab82ba 0x1c16e88ad04a2 0x21c402e824d0ada)) (q (w 0x1762578a5c800f 0x9b41d180150bf9 0x5630486070616 0xe0a11cc4cd0aa1) (w 0x1d434589c105be 0xb7428883a10ed2 0x194c40c875d0fae 0x57441781c1176e))) (q (q (w 0xd841d342df8f32 0xb7c0d782dd05c3 0x128411a82bf0382 0x206440f815d0ca6) (w 0xb7e3cc882f0eba 0x1e6c1288aa504bd 0xb04154830b8f2a 0x12321b1c7ad0697)) (q (w 0x8d4346858b09ba 0x1fcc3ee87e30ca6 0xdfe0ae8abd0eda 0x23cc079849f0b79) (w 0x17da1c1c653110e 0x128411a8583178a 0x22cc1d08510874f 0x57455e82350ad6)))) (q (q (q (w 0x1a2c4e7820f043a 0x22021e9c4a10d1a 0x1bec16783d3074e 0x1a342d884e30626) (w 0x2af40da83830d16 0x83c10e820b02ba 0x13a1d3c291139e 0x23cc07982cf093e)) (q (w 0x138c18986fb110e 0x2af40da83830d1a 0x83c1d382e302ba 0x13e1bf89cf043a) (w 0x128434684dd05c1 0x1fcc3ee87e30ca6 0xb0407988f286ff 0x2af41bf804f0946))) (q (q (w 0x2ac3f9404f82ba 0xb7c1b1804f057e 0x13e000801d000e 0x2ae01c8567037d) (w 0x1eaa027c2dd009d 0xd842d885650466 0x160c34580750382 0x1e5c32984a1046a)) (q (w 0x6fe3cf874d0f5a 0x61c27f857103c1 0xb3c1238b130c22 0x254044840d0a4e) (w 0x138c03e806d01b2 0x1a2c346830d091a 0x128c24f84950706 0x221c45a88f301e6)))))) (q (q (q (q (q (w 0x1b60ae8abd035e 0x13741e185b505c1 0x194c25080f38d1a 0x6fc0ae8abd00da) (w 0xafc005406d835e 0x13c16e806d037f 0x13e000801d000e 0x206c036c00106c5)) (q (w 0x1aa20e0c007003a 0xd5438741e189be 0x151c39085d907c2 0x194c1d0867a8467) (w 0x8cc40542df8942 0xb7c55e840b148a 0xafc4e7821d041e 0x194c34684e30786))) (q (q (w 0x1e8c250815d0a22 0x13c40d827d0fbe 0x1a1c183840b003a 0xaa44b4825104b2) (w 0xc1c205801d1036 0xc1c20581c10d0e 0x1c00582dd0d0e 0x1e34383070816)) (q (w 0x1b2027c1b7139d 0x1b633983070d0e 0x1f7c027c04f01b1 0x25a4128825f010a) (w 0x57413e82dd0552 0x2aec042804e836f 0x6dc0d7815d060e 0x2af416e82bf01e6)))) (q (q (q (w 0x44fd806d02ba 0x194c00383070d0e 0x102c00e881b0942 0x932036c687060e) (w 0x13a0dbc3070d0e 0x94412f808502ba 0x13e0db82dd000e 0x1c4e781b11625)) (q (w 0x6dc16e804f12d2 0x6c652e80f2809f 0x123434684e300f9 0x6c4251849f0b7a) (w 0x2b0418680d913ee 0x1a3c288407d82ba 0x15c40b040f381e6 0x91c58986110a72))) (q (q (w 0x1a2c0fc8527059e 0x127c206848d0b7a 0x244044809501e6 0xc3456081dd00fa) (w 0x57455e8887116a 0x5740ee830c82c3 0x6c454b807c8363 0x2af4042807d836a)) (q (w 0xb740db804f02ba 0x102c00e800700da 0x3ca0e0c687060e 0x2440da81b113c2) (w 0x2af412f861b00fa 0x6dc027816102ba 0x74003806d05ba 0x70434383070816))))) (q (q (q (q (w 0xc1c205856c800f 0xa62003c0070d0e 0x1c438404f83ca 0x1f60ac86be80db) (w 0x1fe1cb866f00fd 0x206a079c52312a5 0x2fc47541618576 0x1a8a0d8c7f311de)) (q (w 0x6de3ef8883017e 0x1e620e0cb69105d 0x7e615482c10616 0x194c34585b10a91) (w 0x2c0db82dd0c72 0x83e235895e836f 0x28a410ec7fd0875 0x1b4107834a8467))) (q (q (w 0x6940e8420f9036 0x224c1f488c883a3 0x83c03687fd11be 0x16941f48926849b) (w 0x1b43fe82bf0d46 0x93610781b7049a 0x10e23383c90085 0x32403681b7049a)) (q (w 0x8cc03641b7841e 0xaec3ef81b70c72 0x13145bb41b78016 0x8ce47b82f8841f) (w 0x9364e382bd1335 0xa8c44a82b916c1 0x97c042841a85bf 0xbe6260871a85c3)))) (q (q (q (w 0xc2e128820f13cd 0x13141a5c1950d09 0x25a415382a5138e 0x16ac17c8b3086c3) (w 0x936107824c85f3 0xe2c20582f90ec6 0x269a17cc06d036e 0x272219ec81b067a)) (q (w 0xcf21b1c4670e92 0xd8c4e3433d85be 0xbe419e8969054e 0x206a19ec1b700da) (w 0x1a8a1b1c20f0132 0x13143428195122e 0xb5c15382a5138e 0x102c1b189690cbe))) (q (q (w 0x119c4a7833d0192 0xb7c0db806d05f2 0x2a0dbc06d036e 0x6dc12782d785c6) (w 0x1f60a3807c85f3 0x29f217cc2f916b5 0x1e64414846b050e 0xa1c13e8798867b)) (q (w 0x6dc57389a686c7 0x13d44b4437f80da 0xe9e43d86a68707 0xf0e411896d1121) (w 0xb74527824304b1 0xe9c1e1881b04fa 0x1b43fe81b700da 0x53c04880d2874f))))))) (q (q (q (q (q (q (w 0xdfe1d3837e8787 0xd8c58b82330f51 0x93c1c14233867a 0x2c5c1b888cb0176) (w 0x206c03681b704fa 0xdfc03681b70466 0x6de03682f905be 0x14c2119c27d0089)) (q (w 0x221217cc27d14be 0x124c4c1433d836e 0x4fc48681150bd2 0xb74346830d09b2) (w 0x87c1c5833d0ac6 0x220c3ef865300da 0xdfe2618a2086c7 0x165202ec60700b9))) (q (q (w 0xe9e345868d0b72 0x17632d865d00b9 0x206a1b1c3630015 0x27c3db43d392ea) (w 0xf4c18382a905ca 0x7e61b182c103f2 0x2baa172c15909d5 0x2bc41b1ca8d14c6)) (q (w 0x16cc2dc82e50b1e 0x194c5478a410d16 0xaa44b482dd03f2 0x9b4124851687c3) (w 0x208c0f1819d04d6 0x20643ae8b1b0456 0xb941b1809507c2 0x29042d885b30b72)))) (q (q (q (w 0xb742c78a8f0d16 0x220c15d865303f2 0x541d341e38016 0x540a38af2802b) (w 0x1bcc2558a5c802b 0xc4c3988aa10d1a 0xf0c2e880bb0172 0x1b4280814f0122)) (q (w 0x7bc137414785ca 0x25c18480d283f3 0x87c2b181bc8457 0x7e00d801f0eaa) (w 0xd8e3e48a4d0f65 0x271a0cdc19b1335 0x28fc35343a7898a 0x10364ec87f487c3))) (q (q (w 0xf220d6c2030359 0x18f42e742038c06 0x10c6051881a8793 0x1ab2246c1290d55) (w 0x280457f44958252 0x12be25c8b0e8957 0x2422260c6610d01 0x2c843bb40218042)) (q (w 0x160d7800489d7 0x932293c62b0e65 0xefc0b1424d9302 0xefe16e88dc82c7) (w 0x8fa032c63100c9 0x194c02e423f878a 0x6e00d803280bb 0x1032019c6611295))))) (q (q (q (q (w 0x25ba1e2c7df12ea 0x2974346428f851e 0x140435987351542 0x50c16e81b500da) (w 0x7e0d7801f147e 0x10642728321052d 0x181c32d865d0742 0x17f434585e50bce)) (q (w 0x16e400f4297836a 0x14042b18a3f052e 0xf140a182dd00da 0x78c18681070212) (w 0xcf415e85d905ba 0xf4c3ef401f934e 0x54c00f4107843e 0xb744d38107061a))) (q (q (w 0x68c0c5401f8572 0x279438141078b72 0x4262ec81e3054e 0x1824137401f803e) (w 0x1a0a091c12314ae 0x17a42c18667074e 0x1fdc186812302c6 0x6dc4428563020e)) (q (w 0x14042ec82dd03c6 0x50e10f801f00da 0x25e20a9c9e90009 0x28e4e384c50146) (w 0x17c20c5c583104d 0x54c051818b0546 0x48c0b185e90b06 0x41c3fb830d027e)))) (q (q (q (w 0x87c0a1833d0ac6 0x176416e81e30816 0x28e00f806d0a02 0x1f5a083c01f138d) (w 0x154c3514123947a 0x48c12880808287 0x13140cd82b71036 0x78c0518667020e)) (q (w 0x2064d3806d0bb2 0x1d2c3cd809f0fb1 0x1e9a083c1db054a 0x271c083879712ee) (w 0x17640f180a3003e 0x28c3ef41078102 0x27c4ec874a8147 0x7c4e381070146))) (q (q (w 0x48e2ec808103c6 0x16c41518889108d 0x67432889170d16 0x293442241538dee) (w 0x27c3a584c502a6 0x7c09189c70146 0xb74040810703c6 0x7e317806d0bb2)) (q (w 0x2062ec862f03c5 0xd4204fc1291035 0x18bc0db40a3889e 0x18bc1088a4e820f) (w 0x54e08388848247 0x2a5c16e81b5028d 0x7c0a78091157a 0xe420a3c1530c46)))))) (q (q (q (q (q (w 0x40c4f34163889e 0x7c064818b8816 0x5645a3419b84a2 0x204339801482b3) (w 0xb940da806d0a02 0x27c454b801f0c46 0x28bc03e4015803e 0x1f613781ef0c12)) (q (w 0x66c16e89130029 0x4220cdc15304a2 0x4260cd81530c46 0x13d40da883500f9) (w 0x1f65c8830d0196 0xb3c32f847d0529 0x61435f86d50b86 0x9b413785170172))) (q (q (w 0x6d4129825f0486 0x25404480850c46 0x20d432f8326830b 0x84c10c8184836b) (w 0x254172867300fa 0x4245c88015036a 0x188c00f819b0102 0x66c5c887f702a6)) (q (w 0x1f404f833c80fb 0xb7454a80148103 0x20403e8147003e 0x1f60a98776802b) (w 0x20644289a702aa 0x116423588310001 0x185430982e8813f 0x51e04081608213)))) (q (q (q (w 0x1f4405281451299 0x404f82b905be 0x206c18381290d0e 0x51c04089a700fa) (w 0x297c084864a80fb 0xcec2114081897a 0x1f603e8884813f 0x7b2084c1911221)) (q (w 0x5165b7833f0766 0x1a1c316801511e1 0x1f0c55c8a72828f 0xaa4160883f02a7) (w 0x41c41088c302ab 0x48c487826a830b 0x21b453f419b8176 0xb7449b41b59506))) (q (q (w 0x8460db877683db 0x253a0c2c1850252 0x12fc4d9429788ba 0xc863da82e9865a) (w 0xc9e12889350f89 0xcb612889350f7d 0xcb41f482970d45 0x1f1a196c2c1064e)) (q (w 0xcf61938afb03da 0xcb61608653065a 0x7b441482971049 0xcb440e882307d2) (w 0x204c4e342978ca6 0x1b12196c4030896 0x194c34684d91702 0x275c01c862f05ba))))) (q (q (q (q (w 0x18ec2018b7d0f7e 0x94419689350896 0x112c43f835116aa 0x32418381af052e) (w 0x25a4160818500fa 0x9440fd41858552 0x1d7c22e82e883f7 0x6140fd881a852f)) (q (w 0x293a0c2c2a912d2 0x61400542e9911a 0x193a0c2c00b0576 0xa5c3da432d8512) (w 0xba605d82e8852f 0x251214bc2c1052d 0x117414f43918c76 0x194c0f68822853f))) (q (q (w 0xe9e195887e8743 0x29d20c2c1851109 0x204a1e2c5910b12 0x4cc24843d3888e) (w 0x83c5194133888a 0x10363438307003a 0xc2a1a8c35110fd 0x11c44a744198192)) (q (w 0x223c1f488bd0832 0x29fc0db87e71172 0x208220cc0c90d0e 0x106441881b7081a) (w 0x137c276440d8d0e 0xe405d80d68833 0x275c3ef86a710ce 0x102c33382f509d6)))) (q (q (q (w 0x137c59b440d881a 0x1a0415c8b4c88fb 0x1a1c0da82108923 0x51c0db88be836b) (w 0x22e44ef88ba828f 0x1a1c4a788d3036e 0x231c0db88ba89cb 0x6d423884e48a63)) (q (w 0x186440941b58192 0x6d439b845d1392 0x2a4265886a836b 0x15261238a4e89cb) (w 0x197c43881ed0d4d 0x20820daca93036a 0x25a200ec687003a 0x61403e840d036a))) (q (q (w 0x198c332809e836b 0x117425e82f50c32 0x10361518824813f 0x11fe094862b08fd) (w 0xd422a8c1070eed 0x15441a8c44b129e 0x6d60da807d0192 0x154641081290039)) (q (w 0x220a2b2c1070fcd 0x11fc0db4015802a 0xa862bd82a088ff 0x1f0c2b6cab91501) (w 0x93c4b48107054e 0xb7c4104571836a 0x1a1c41881b7003a 0x161e2b88185060e))))))))) (q (q (q (q (q (q (q (q (w 0x18bc0db87fd0039 0x7618385710b0e 0x9f417c845d0101 0x1c42fc87c48103) (w 0x25a40408871054e 0x6140da801d049e 0xbe620f86808103 0x6d413e89570101)) (q (w 0x184c5ba4081803a 0x61422e86470c2a 0x125441241b5803a 0x15c458e85768ae3) (w 0x22422b8c6a70176 0x81a2c3c81d163a 0x132c3418b290af2 0x199c41182b90f8a))) (q (q (w 0x1a0a103c6870c72 0xadc2658809118a 0x1a1c41282b90f8e 0x18e4103847d0cce) (w 0x233458e882a840f 0xd3c2b88587040e 0xaf44ca87f4840f 0x2c745a8447d8f6a)) (q (w 0x199c10384eb08fa 0x2de441242078816 0x6d410389690546 0x7416e818500fa) (w 0x27c0c241b58102 0x209204fc1b5003a 0xd3c411819b0aee 0x81e58e86a68337)))) (q (q (q (w 0x6d404f89150336 0x20416e818500fa 0x1f4064801d074e 0xb74276401d910a) (w 0x297c13e80428103 0x41e0838820813f 0x1a1c46187af036d 0x66e3438530830b)) (q (w 0x29fc0aac1b702a9 0x220a0c2c1850d0e 0x194c35182dd122e 0xce403d41b18362) (w 0x7404f81b080f7 0x9aa0d8c07d0192 0x1a2c2d8899f033a 0x25a419382dd0176))) (q (q (w 0x1f432982a90582 0x1f420dac68714fe 0xb74186814f0f42 0x11840da88ef043e) (w 0x1f4064809f030a 0x6c63ef801d0362 0xaa4160833d12d1 0x18240f641b58ca6)) (q (w 0x234405d82dd04de 0x6c453f81b511b6 0x58403e8687030a 0x18bc0aa41858016) (w 0x1a8c1a6829e82ab 0x100c40987b1017e 0x27c160888302aa 0x61422a807d0192))))) (q (q (q (q (w 0xaec0834155803a 0xb04190410782aa 0x41c2018b7d0576 0x61422a863b02aa) (w 0x6dc0a94107803a 0x25a416086871506 0x4dc14d41538552 0x153c09d80c5035a)) (q (w 0x54c1a68b590c32 0x324154896904a2 0x1154083863b00fa 0xe9c343801d030a) (w 0x3160c2807d0192 0x740c282890241 0xc1c03e80c9018a 0x2fc45e40c58016))) (q (q (w 0x3240218565028e 0x1a1c46981b700fa 0x10e00e8467129e 0x199421183370651) (w 0x12f417a86190cc6 0x26d402140bf88ce 0x10e062801d017e 0x199c0a389951009)) (q (w 0x273c4b4821f042a 0x6dc45c82dd00e2 0x10c343819b14fe 0x26d403e80c50aca) (w 0x118403d4107803a 0xefc46c830c80f7 0x74447341218d0e 0x48416e876d119a)))) (q (q (q (w 0x139403e804313ae 0x652090c107018a 0x1a0433f8b4d057a 0x4842ec84110c26) (w 0x31608380c5003a 0x1fac3f484df0101 0x2044a780c48103 0x7408384610086)) (q (w 0x1f4064832d00fa 0x740838461060e 0x842021c01d136a 0x10a040c68714fe) (w 0x31600e846112ba 0x31400582bb052d 0xaec41241078102 0xaec1d0412191b6))) (q (q (w 0x23441fe882e826f 0x1a1c53f82dd026e 0x1f408380c50242 0x106435340c58102) (w 0x2fc03e82dd10e2 0x20600e8081018a 0xc1c23f87fd0aa1 0x18ec00e8455120a)) (q (w 0xe9a00ec0430102 0x20400e807d0192 0x14f4135401d910a 0x6a40d385168087) (w 0x1eda03ec26d04de 0x20613d827312de 0x1cda05fc92503c5 0x9343428969098a)))))) (q (q (q (q (q (w 0x188c03680150b3e 0x188c05f8015803a 0x540df899b003a 0x1b615f899a802b) (w 0xa3a00ac0150715 0x2fe32283070192 0xa82062c66f153d 0x61c13841078cde)) (q (w 0x1dfc49d41218bfe 0x94431f89db026f 0x219a09dca130d4e 0x178430f414787d2) (w 0x5409d4153910a 0x102400a81528277 0xb4c205829d085a 0x195c308415384a2))) (q (q (w 0x246c0f784d50242 0xc4c29486bf0e62 0x19c1bf83988243 0x21404a812100d2) (w 0x2a6c21a80d30646 0x540a98315114a 0xa7407d8afd01e2 0x18d405d83f9085a)) (q (w 0x4ec03681d303aa 0xa6c18482d905b6 0x486438825105a6 0xa74090810d04bd) (w 0xb044e3825105a6 0xf82086c01516da 0x4ee12f8121810a 0x4b426c86990c7e)))) (q (q (q (w 0x434250830904a2 0x2db400a8a1305a6 0x122c4ac410d802a 0x43634d810c82a7) (w 0xb8a0aac2511275 0x54509410d821a 0x61e16a8968830b 0x206a0cdc45106f1)) (q (w 0x494568410d821a 0x43615d810c824b 0x6b6330866d1095 0x2af20d8c10d0015) (w 0x229a0dac77d02ba 0x182c24441b7956a 0x13f400884170c0e 0x2a5c273850f0d62))) (q (q (w 0xc4c3988a0501b2 0x1ac4001803c837f 0x28140df84e7039e 0x1cc429486b901b2) (w 0xe02c86ef0626 0x10520e7c9db10e1 0x8141e641d187f6 0x109c5b141d38afa)) (q (w 0x7b65bf869883c7 0x12e4108c57916c5 0x1a5c3408a690cfe 0x29a4108867e84e7) (w 0xa5e36884e68423 0x6c450e825104e5 0x1442139c01505a6 0x5e61ee817914e2))))) (q (q (q (q (w 0x1a9a139c27312d1 0x9ce16a82730c7e 0x9cc20580c913cd 0x61e128818684e7) (w 0x28aa139c81b04e6 0x61c13983090176 0x9ce04883bc830f 0xa5a0c3c1871035)) (q (w 0x73a14bc6b1006a 0xb4c00a81b1143a 0x14dc249834a839f 0x1e0c033429f8bb2) (w 0x1a7c4cd8205149a 0x22a428884d90926 0xa5c27e806907ba 0x19e14d80fb1106))) (q (q (w 0xf74288849306c5 0x1a63e6829709fa 0xb64169806713a1 0xfb429b406785b6) (w 0xd3447c40fb901e 0x11144cd8a4d08f2 0x144426c8493087e 0x13f41ee88a902f2)) (q (w 0x19c30e80fb052e 0x3c14f806912d2 0x26945328a050036 0x6dc442822b0162) (w 0x102c06482d905b6 0x276c31f8097021a 0xb4c00a81b1143a 0x2af415182b70572)))) (q (q (q (w 0xc2435381cf030e 0x19c05d80d280cf 0x1502033c187012e 0xc2403340698aaa) (w 0x124c286887080cf 0x61c18482df0d02 0x6c450e869909b2 0x5403385e105a6)) (q (w 0x130c37a4067830a 0x3ee34a85c916c6 0x43601a802f00f9 0x1a8a0bcc2031509) (w 0x18d41744187950a 0x73e1d683c68363 0x4ce20384f70265 0x2e3428e85eb039d))) (q (q (w 0x276c2788ae500be 0x824180405f8c7e 0x13c402f8131171a 0xf0a02fc63f13b6) (w 0x4c61fb84450162 0x10fa086c10d01b1 0x28e1fb81310146 0xd4a098c6290219)) (q (w 0x8a4227898d080e 0xf0c05881311136 0x13c4048814f00ce 0xf0a0e7c887116a) (w 0x18a42ad854104ce 0x24641a942058c1a 0x81444d8229089e 0xbfc11681cf0486))))))) (q (q (q (q (q (q (w 0x2e0c47588ab0b62 0x276c3c882fd07de 0x2440e141cf8cda 0x8264838a38840b) (w 0x150a114c5e10c91 0x1cec442422b92a2 0x99e489837c845b 0x1a8c35381470fbd)) (q (w 0x27c10181790336 0x27e11688850192 0x944438826710cd 0x27c4da87df028f) (w 0x8b444282a912d2 0x944336813682f3 0x25a4128813a826f 0x5e409b84a10552))) (q (q (w 0x17841548969013e 0x5840058885002a 0x51c0fd409f8016 0x10ec35141378ffa) (w 0x1f7c353886707d2 0x3d409b825110ee 0x4de1548969110a 0x21dc3ef80670f79)) (q (w 0xaa44b4888504a2 0x13f204fc137013e 0x27c00541378426 0x27c0e08161013f) (w 0x178448f881a813f 0x134209dc015110a 0x28ec4fc41479232 0x124c33f88671336)))) (q (q (q (w 0x5450e8681056e 0x26d4103416182ba 0xb7c033887102c2 0x4ee04f88850276) (w 0x9445b18113020d 0x12e433f8b150bc2 0x221400a8a1d0d02 0x652089c81b013e)) (q (w 0x1f7c438815d0ed2 0x19c0898969054a 0x28744e4867f0276 0x248a089c09f002a) (w 0x44c12981618512 0x221409d83070192 0x2c543fe81468227 0x27a0a3c2510d02))) (q (q (w 0x5e6064840b0616 0x51c0bc84711371 0x2214089840b0192 0x51e00a809f143a) (w 0x3d4268848301b9 0x2c542f0840b028e 0x27c50e88850d02 0x3240b08113002a)) (q (w 0x27e442813b060e 0x27e04f81130e71 0x1352036c06d0f21 0x92c124801105d6) (w 0x3d6036815481bb 0x14cc2d6859b0731 0xfdc20b832f0716 0xcac2788b57088a))))) (q (q (q (q (w 0x44e0128a73010a 0x126c06a8a8d01b9 0x2ec1ad8a4f1322 0x18a408986a70242) (w 0xc7c005893b010a 0x19c00a8a7307e6 0x3d42808251013e 0x26440d4815881bb)) (q (w 0x21ec06980d5151a 0x21405d835b04d6 0x29cc35386a30d36 0x18fc31e81af00ce) (w 0x27a06ec0dd0c42 0x294a05fc0dd017e 0x48409680dd87ee 0x940ae84a1082a))) (q (q (w 0x21c4195800b010a 0x3d6128825f1276 0x21c400584a10241 0x2fc07a863f04be) (w 0xe6205fc81b04a2 0x2fa07ac4c30966 0x28c429f40bf96d2 0x4c42aa8011068e)) (q (w 0x1fe448d81ab01b2 0x9bc05a826d149e 0xb5a089c5d50c52 0x15cc08940bf817e) (w 0x28140df8953039a 0x1ba429486bf149e 0x9b40fa857500b2 0x16624c8629048e)))) (q (q (q (w 0x2342089c1ef1599 0x1f4404f80bb039e 0xf0c05f83d511de 0x4c605f83d50fa2) (w 0x44e3c788870225 0x226c20b81630145 0x44c048802f0022 0x1afc468863f09e2)) (q (w 0x2c405c80bb0056 0xf0c06c820b0426 0x19c09882e5061a 0x2440a7878f116a) (w 0xf543e8809f0c52 0x4dc29b402b817e 0x144405c801106be 0xf0c06c898900ea))) (q (q (w 0xac46d84a3061a 0x53c45a8067035e 0x2fc1ea87d10122 0x27c32280c9051e) (w 0xc1c4cc83d5105e 0xaa43db402b817e 0x2fc01587410582 0xae00582a91596)) (q (w 0x540158a1d04b9 0x28e1248af880eb 0x2e41378a350496 0x1be437d86290626) (w 0x1d643fd8801059e 0x86410982231012 0x27c033830d00ce 0x94c08182910ce6)))))) (q (q (q (q (q (w 0x1d400a802b1616 0x84c05c8312817f 0xfcc172830d146a 0x21434d88711106) (w 0x265416786fb14e6 0x19cc03380bf03b6 0x94c0818291143a 0x2fe00a802b1616)) (q (w 0x287433f8bb10329 0x44e05f80150056 0x213413780a31469 0x1be437d83130172) (w 0x19cc40c8825059e 0x6dc3148067157a 0x604007891c8147 0x269411280b9016a))) (q (q (w 0x25c24a8a65091a 0x102c06481b70146 0x2c2c051cabd00ce 0x40c148802b002a) (w 0x3c01e4131813e 0x8641098130826f 0x19c186811305ca 0x2c2c01540bf817e)) (q (w 0x574089c871002a 0x32404c40bf817e 0xa04cc0bf0816 0x6dc06980b90176) (w 0x19c3b48015036a 0x2732001c2230426 0xa04cc099017e 0x21454b8059115a)))) (q (q (q (w 0xb9400a876904be 0x2abc033830d157a 0x16654b80588007 0xc50e861703d9) (w 0xac00a8b0b0226 0x2fe04f809900ea 0x18a413780b91079 0x1a4c0a14113859e)) (q (w 0x1a9c18f844500fa 0x2c40ce80950656 0x293c137826d00b2 0x185c30e81130c52) (w 0x21c40018aaf0486 0xb9455e8213017e 0x1d43b488ad061a 0x264339809f00ce))) (q (q (w 0xac58582530206 0xac58589a3002a 0x10344214003802a 0x205458e884080b3) (w 0xa8c2a488228163 0x1a12058c0670162 0x28a02fc4c500be 0x84c172874b03b6)) (q (w 0x2762033c067061a 0x2c402f80670546 0x287404f830700ea 0x1d2c08180150056) (w 0x162033c0990006 0x19c0ae80b100be 0xac50e83070006 0x26439c8099002a))))) (q (q (q (q (w 0x563bb8003830a 0xae34385e10709 0x167c35286610cf9 0x1784208835080b3) (w 0xb8c1d8888480bf 0x93c2b6874080cf 0x22140338003105e 0x2a02033c7df16d2)) (q (w 0x198413e86ed05f2 0x25a434388ed173a 0x124203ac0150762 0x1d400a80998cc2) (w 0x563ef888500ce 0x19e12382d5149d 0x1d619183250869 0x150a04fc40307a5))) (q (q (w 0x28e31383450ab6 0x2c6053845f01dd 0x267205fc45b0849 0x945d140ef8046) (w 0x4c631e854e8227 0x4ee33386650201 0xd741a481a50079 0x284138840111fe)) (q (w 0x35c03a800d03de 0x189c15d80bb01a6 0x1444160800309ce 0x176c35c85d50d7e) (w 0x2af418987310a52 0x574286812f155e 0x17f40fb8592807b 0x69449940758d12)))) (q (q (q (w 0x15120a1c5b70ab2 0x15640a185270686 0x20a1c5b7034a 0x51e3098a250cc2) (w 0x47a0aac2af1405 0x137c21b41598152 0x15bc5cb843682c3 0x2c9a0b1c0bb0362)) (q (w 0x16456d41798abe 0x23c17d40598d0e 0x65632f8742830b 0x1d7c0cdc2bb0f21) (w 0x18dc208419d8ece 0x9b409580c08353 0x11944c3412b84e2 0x95401883668357))) (q (q (w 0xdc4a986bf07a2 0xde24581348063 0x36e07180db0881 0x9c410080bd0061) (w 0x183429285231646 0x28c548854509c2 0x189c0d2834500ca 0xd140b140318ace)) (q (w 0x832032c6250ab6 0x29408f40a3831a 0x58e31f8696826b 0x276a0c6c1f50e29) (w 0x34a0d8c2f70cda 0x1e020a0c0b90282 0xd24010870d0346 0x183c2008b408347)))))))) (q (q (q (q (q (q (w 0x35401681a3086a 0x18a437581411422 0x534581402d8176 0x49409388fa8283) (w 0x1b02092c0b901a6 0x197c4aa412784a2 0x68e2c68716829b 0x6d632b84970cf5)) (q (w 0x5a20dbc27f1241 0x3541388093010e 0x1cac12281290a3e 0x100c2268424837f) (w 0x168c11b81f28383 0x73e10d8ace839b 0x196c12b823d0211 0x364426868d13ea))) (q (q (w 0x5242718ad50932 0x1792084c129140a 0x73a03ac6e700ea 0x2dc03a405380a6) (w 0x2de0ee8a5480eb 0x73e2f185e50a06 0x1b9c567849f016d 0x14c03a81cf0b72)) (q (w 0x14e0948a050212 0x1d60f1859d1279 0xe2421e80b30f25 0x94527877b088e) (w 0x1e4a059c6290052 0x190431f86a306ae 0x4260ba8398816f 0x422094c2b70eb5)))) (q (q (q (w 0x2e2c1cc4109890a 0x24f414d8afd02ea 0x9341c5417580c6 0x7762a68786839f) (w 0xe620f1c52d0f05 0x16bc1cc41ed898e 0x2a2c25c839883df 0x271a0f9c4270d02)) (q (w 0x184c4ca41fb855a 0x81e15188508407 0x2b22106cac90f0d 0xe62109c68b0b62) (w 0x1a045348599096a 0x86650e8a131292 0x1e2a10dc1c50ead 0x1e2a111c6a30aaa))) (q (q (w 0xa7410182d3016e 0xb0c3c8813d1336 0x271c3af82c7055a 0x12040e089c5014e) (w 0x18fc26c83ab0796 0x251421e86170c26 0x18402d8029004a 0x1e420e0c40b00c6)) (q (w 0x80e15682c7072a 0x1d2112ca8b0731 0x19844cd861d0c2a 0x67415b8a6b020a) (w 0x294074816b10a2 0x1d63af8023004a 0x266c26384b50449 0xb0c1018791035a))))) (q (q (q (q (w 0x1d44e382ad058e 0x13e41cc40758ebe 0x6b602d84c714f6 0x6b459c859d03dd) (w 0x7be5a98782835b 0xb0c4cd81ad096a 0xb1c3c881ad8206 0x18c314814d027a)) (q (w 0x3a2101c06100b6 0x80c4e380a502d6 0x1d43c9800109be 0x18a401180250ebe) (w 0x1d60e0877b10e2 0x706212861d1269 0xaa409e80790189 0x43c3c8806d0732))) (q (q (w 0x70426584c9096e 0x3a413b885102f6 0x9403a80a70226 0x18c030805b0046) (w 0x1da44ca878a80eb 0xaa416a8791018b 0x214412f861b00f2 0x10c4089827b0eae)) (q (w 0x15ec4d741c184a6 0x263c14d810f03ae 0xc3409e807905a6 0x1b410a82a50cc2) (w 0x9ec3ab81c10eb6 0x4fc0bd84310226 0x94c031806100b6 0x1b631488510002)))) (q (q (q (w 0x136451f843d0ef5 0x10c44e389430946 0x214403680e9010a 0x21c40148023004a) (w 0x1b612980750eee 0x9451f85d70a19 0x271c251817b8052 0x44c09f816b010a)) (q (w 0x94036827701da 0x1d43bb88710046 0xadc0f7899a80db 0x2144036875f164a) (w 0x271c3c8816b0383 0x21c424984a30942 0x4a2101c0750eee 0x28ec3c1878b0a5e))) (q (q (w 0x103c19783730ee2 0x10f40b5877b10a2 0x26c26c83cf138e 0x80c0bd850d0a22) (w 0xa40118025027e 0x1ddc036875f10e2 0x2c141b6420380ea 0x1e4c039800714ae)) (q (w 0x36c26c863f0a16 0x29743bd83f7087a 0x640bd8a3f082a 0x21c431480290ee6) (w 0x21407687770192 0x80c07480af0206 0x1d40368023004a 0x7640f88398800f)))))) (q (q (q (q (q (w 0x27fc5a984af0b56 0x1d5c0c987831336 0xa040e040db80c6 0x124c250879101b6) (w 0x21405789a5000e 0x1d7c10180e901da 0x9403a877700da 0x28da003c8710046)) (q (w 0x1a02036c6a90176 0x60436540758c32 0x2ae43af89a5001e 0x100413881fd084a) (w 0x10cc47d83f70c1e 0x271c450806b0a0a 0x49403680d501a6 0x18402d80bb05f6))) (q (q (w 0x1b6249862900c6 0x24b40bdc2d30d75 0x18a40a6813d0c26 0x706030805b00c6) (w 0x2ce40ecc59f0f05 0x2a3c05b87910f16 0xeac0a6813d02f6 0x16c4a2863f0f26)) (q (w 0x10f426c806300c2 0x2df205bc029004a 0x12843c88075175a 0x124c43880b70eee) (w 0x5ee34c8a1280eb 0x10941fb843309be 0x18402d84a11142 0x1e420f8c49300c6)))) (q (q (q (w 0x21c40f8820396ee 0x110c169877b0926 0x13d40bd41f180c2 0x21405d81f112d2) (w 0xb4c438877b00da 0x269c03a80610886 0x1d7a0bdc629000e 0x271c07f808f131e)) (q (w 0x1674026408f80c2 0x1e420f8c3bb0732 0x8b63bb84a10d02 0x214249817b1326) (w 0x18a403a877b00da 0x5ee4388007134e 0x1aa43c884df1439 0x124c37187770942))) (q (q (w 0x21c42508202847b 0x42c050424d8926 0x3400486cd049a 0x91c282813d01ae) (w 0x13b458e82490496 0x16c3b58019149e 0x1dec05d806300c2 0x1094116400990e2)) (q (w 0x8f4004817b0c2a 0x1d43bd806d010a 0x1c4d388710926 0x1be416540098c52) (w 0x19ec48d890b078a 0x643048249048e 0x1d5a036c76b0ee6 0x96c3518275034a))))) (q (w 0x1c7403ac6170c7a 0x1a043c8806d04e2 0x136c04480950176 0x25c3af80030ece) (w 0x137c5098273147e 0x85c6290d52 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(1,5704785945),(2,66498742336049359281397801),(3,1008925074055553145),(4,1008925072847478877),(5,2064508),(10,1148483880039546905),(13,1724197950976484900374946167070729),(14,8523808833),(15,572019280787808280),(16,3763460089245669244944),(21,1148554809278374072),(22,20106642457451568372346858766705262598),(24,2454426607009606120078737112637446),(25,140204712829085),(27,14966800539),(29,8154023897059201384501),(30,171523084569998875114142967040228114767888),(31,414377898519330841),(32,16040943845),(33,499956188252192790),(34,900821091886612632),(35,184661330094096389),(39,8744612477683476152461),(40,53332488216599),(41,11601929385437023334844070187672718191387297873926),(42,14610172621787475607558),(43,8892344074404871348384),(44,9408979025202968830165),(46,314473947989597450677443067924),(47,1121514519010672766),(50,9408384469777471053849),(51,47833118367769),(52,36574359983911165934452774),(54,22433257957879082234923493941382889476),(56,69825498636347),(58,77078134561299266224054311),(59,193138595286318047908881178633),(60,12148170810),(61,75264081839173659937538200),(62,2393579372455478630316069804441604),(63,8670825501388973523100),(64,815244451554738204),(69,50583239565331),(71,626463553346176423299893108757),(76,1148557007495110709),(79,1013428127954018461),(81,17281546136574678291929037214469652484),(85,4464440855001540362265),(88,68009936495060139323367560),(89,37388858012588647214980451020692668441),(91,67707963438707397293564022),(95,8302025742199402602644),(96,10256777031044749778962),(97,9408947495606859382950),(98,626473224125309804613864857632),(99,64382089016960940734840968),(102,66498447125093785481150608),(109,76472675414708785624031269),(110,9076766467046702309459),(119,12349415559),(121,17115818627134337308061783499775016966),(122,1053966022695166087),(125,42374213577184451777488465662691246237),(130,1139531116745236628),(131,1067482316853887130),(132,71637009191886148362190983),(133,41542837364862481735170759718771269657),(134,19608202219157396707361578969215475732),(137,972878684850651271),(138,69827377856604),(139,6862909458232288379020),(144,117657744146517),(145,572017631654559769),(146,47830836387860),(147,1148524020402397354),(148,94567060217909),(149,84024698282155181391151122),(150,563003286044188704),(152,140203236311206),(153,631424986976058851116046663832),(154,8117526747124300193932),(155,9740205152084529643529),(156,9076770979996205891736),(157,139105066533019),(158,837765198806908986),(160,184663529318694929),(161,65289926931163701987565609),(162,8412616125850737549482),(163,76473819477652170175881334),(165,950359039123619925),(166,69826907979835),(169,14966554779),(170,138550008307765),(172,8117526758669373644940),(175,55616823449442165161705504),(176,4686004472810408820758),(177,1148555359906619582),(179,136904701427880),(180,193138594917351635189179219972),(183,572024230268117079),(186,626473225601297095568129237127),(188,3800358068347996520473),(191,14352044320389790793794),(193,631424986975536369779744325673),(194,436896996167753753),(195,140203907399782),(196,117110539198617),(197,815249399290175517),(198,30830781559936236193562640),(202,69826908110907),(205,138547525328949),(206,138551351476359),(208,98531918798011668768522248),(209,4612194982365254492201),(212,140204444393673),(213,136903493427353),(214,9335011870831060361245),(216,1148541614467588283),(217,35665156537706858974199828),(218,68726725288027),(219,1121531561441140889),(223,240183944110055189650914590728),(224,5010299931913618991167353343688787),(225,562997787881611284),(228,8892199939422498898056),(229,869294245496037512),(230,1085493417231097996),(231,139103321940033),(232,50583642480660),(233,131957436235947),(236,139104396091527),(238,1071965574106505318),(240,572010484829167641),(241,1933447),(246,9335106465120504160391),(247,1139531664554565767),(248,9335119974265152184455),(249,1139548156289327239),(252,118781315506010373612421124),(253,10469466165),(257,120958829518972),(258,562997787881611289),(259,12885385269),(260,262474119257666047147497807938),(262,15973015654),(263,139103321940125),(264,9335178536459846762674),(265,8523003817830684475454),(268,1139536614101409918),(269,792724803010224168),(270,1121523315909394600),(272,184665178854596613),(273,1080990363466801257),(274,9335178521064334794887),(275,1130522268021661844),(276,16711614590),(277,567012205141769482291600736276),(279,68010268698585251703890069),(281,9187379368149975875736),(282,563017030879158357),(284,1139548160047816861),(287,18445188629502782599727253331441336326),(309,4161060886),(313,436896998315237401),(332,104466155389082),(360,8892344075504718520480),(368,815249395263643716),(369,12483272769),(377,531472588141281305),(378,139104999973077),(381,436896994557108244),(393,14794640053176776130566),(394,544987237797502998),(397,7121298991500185804953),(398,531476438915366937),(410,1459208065542299652),(413,1053968221517553861),(415,125358017413317),(416,119988322805682997972582406),(419,179226167279687),(420,179227241021511),(432,1139534413266026561),(437,1126035161202991282),(440,136904298913976),(444,9408852906269715513496),(445,628931877675074408737221099578),(448,4169401056556357263389),(449,12483289110),(451,4353895519989184929817),(453,228),(456,9187451444438664528022),(457,140202632503382),(460,128657491853447),(463,53332622811168),(465,46734747738132),(469,139653010940059),(476,6346400623618463793296),(480,1460496911638618596537382763282436),(482,123315045777652445849600045),(483,1080978823225868432),(484,1148547113099509926),(485,1144037465621479582),(486,1080995317913796782),(495,16980476139),(500,463918595274252313),(501,16040427691),(504,572025880072536158),(506,1144037465621446814),(519,50583374045252),(520,136905708183753),(524,572010484828979225),(531,1139548158436941981),(535,2555776748051376657561661292544006),(536,86321931657268),(542,999917878962077846),(545,1008928926708973726),(582,4161183782),(586,4161183766),(590,136904701550793),(595,563003286043729945),(597,9187564039926101622977),(598,9076883580983415718054),(599,1139536614504374429),(608,17114833116),(615,1144036915530088606),(617,1144046262788374702),(619,4169459609948582707241),(628,77078245480485821390389280),(633,9187491964736656031880),(634,8523309078),(637,9334975845334053494932),(639,255045572327589054522597621764),(644,3579091706258489786385),(649,53332152950815),(659,4685981958661636603942),(675,14351918195407746891782),(683,4685981958111478079561),(698,64875145715737),(738,973052910733325468065098907668),(742,8191322758108935512214),(745,14499618272979467206722),(746,3252551),(749,3252501),(750,1121495824964231321),(752,16712130686),(762,119309562454169),(765,1071983719337214118),(768,42208120937321059761590064915854639254),(793,64080448024509075166568596),(826,3350817),(846,140203706269886),(849,1884262),(851,1753174),(852,51682885672985),(855,14794766178158820032578),(856,508960090515644448),(857,15089787958356128956422),(861,135802438246554),(862,1148524020402372762),(863,14462598659850004201478),(865,8117526774615312072845),(867,8191345281055881388189),(868,1085473625820471456),(869,1697253593662491852804),(874,3219739),(875,2089281329887581989890235014782992),(877,950328247362166804),(878,4685981960860659884105),(885,184663529318678545),(886,140204444418232),(894,1071983719337238694),(896,936859236700323909),(899,414377900465627161),(901,1148554808472903833),(903,15369666760),(904,3285319),(908,193138594917351632440735694852),(911,122602056810528),(914,136903627571353),(916,1148554809278111897),(917,53328394526728),(926,9335025395927688126617),(927,64875145846825),(937,1107994371125469286),(951,9408960997608574730390),(955,1736788),(1007,1376296),(1020,118780098020886115820675078),(1022,16711950551),(1023,9335038892430503157908),(1025,136904701427878),(1030,12147122197),(1033,8302007727800892956829),(1037,1474612),(1051,12349513749),(1064,1572928),(1075,1638472),(1080,1835104),(1085,463918596079820825),(1086,118781315506010374686162948),(1087,1121514519011049624),(1089,1966192),(1093,16980344958),(1099,136903694753961),(1104,954858789118541908),(1106,46730989215763),(1108,53332622319625),(1112,127008023036070),(1115,1148557009375518910),(1127,4685936917165657014311),(1131,4169450606599229481008),(1146,10469515317),(1149,51682885484566),(1150,563009333223923732),(1151,47834259308569),(1153,2576106203607872226059147735670804),(1160,2150158270771006118228631549427716),(1161,12148162581),(1162,16980517093),(1163,572024230469492798),(1165,14647012050793696116740),(1169,17114800312),(1172,140204712960173),(1173,56629010014249),(1175,99517144965268),(1177,495453140527923222),(1178,117110136520861),(1180,572024231006289985),(1182,1139548160517644445),(1183,572010485164728352),(1185,436900846606229533),(1186,9076770979996407218326),(1187,16711999672),(1188,17114833132),(1191,16711999704),(1193,2150158270771006118235229424582662),(1197,136903694753973),(1200,1085498366040219817),(1201,869294245227577480),(1202,2576128492272047016320048250077190),(1204,1523770),(1207,12550865077),(1208,8449581680389965529224),(1209,106115422920873),(1213,15369674953),(1214,869289847181066376),(1215,139105000005805),(1216,139103590375597),(1218,7121258459103539544200),(1220,436895897662758932),(1221,127008023060646),(1223,1139515171880214682),(1224,47834460618772),(1225,990912329042010260),(1227,1876102),(1229,1409068),(1234,3557064724),(1235,1245208),(1236,572019281995743291),(1239,140204713017564),(1240,1148553160010981566),(1242,16711868617),(1245,139103590449325),(1247,75263491412734719762284680),(1251,1277980),(1253,65289853292827638014066824),(1254,12080873537),(1257,68010047053911997807755400),(1264,16980590685),(1269,8523395679382683590806),(1270,905332385880088645),(1271,4685981960860727042128),(1273,16980418604),(1278,16980467941),(1282,53332421550100),(1283,121506639347867),(1284,463910896545333256),(1286,56629009989673),(1288,328785314464317460),(1289,2080894),(1290,77078245480485829914345686),(1291,1062962223813861533),(1292,572024230469492830),(1293,869299194036486193),(1294,16980598910),(1295,382851052867067929),(1297,66498963696978244198965396),(1299,328785314934104084),(1301,815249391236620310),(1308,14610298737421724516418),(1309,508960090381426720),(1311,50583374045204),(1312,563017031214604365),(1315,959369537316626589),(1316,1121531561441042585),(1317,1121531561441239193),(1318,1139548160047939757),(1319,47832916967449),(1325,572010485097603098),(1327,136904298799288),(1328,563003285440184340),(1329,52232909922324),(1330,382835107532316680),(1331,14161453204),(1332,16980590797),(1334,1112510068736827588),(1337,12550840468),(1339,106115020169364),(1340,614085967448973804700899147924),(1346,140203907670214),(1347,713079154663467799570886598672),(1348,3252549),(1351,572025880072405054),(1360,105784551419031454325391380),(1362,99516339626008),(1363,118761216090247),(1364,900812293511520361),(1365,8301940138067320078360),(1372,99516339626068),(1373,9150449851205470584980),(1375,1031432075196973148),(1380,15973802119),(1381,17114816570),(1385,1108012515215065199),(1388,16980476091),(1389,16711876734),(1390,9408852908468738850976),(1392,2393517471826589274457704316928004),(1393,144294679113638350865364395617479913684996),(1398,626466878703895658916027277460),(1399,1148553159808393279),(1402,4686022498750031929364),(1403,3837206520499141795848),(1405,117110539198621),(1408,12147916858),(1410,572024230804963375),(1411,1148550411903025342),(1412,116004651442196),(1413,139103321694334),(1414,50583239335955),(1416,102816686710932),(1417,8523309094),(1418,17114833101),(1419,136904701288617),(1422,47832916992025),(1423,572025878663061566),(1424,139102516633757),(1430,56629009915926),(1432,1062975420369567944),(1436,139104060407995),(1439,106115020243097),(1441,9187478466035421749398),(1454,12482682909),(1460,16911966261),(1463,125357748953229),(1464,12885925941),(1467,16980345019),(1469,136904567349460),(1470,1108004270019068039),(1474,129207985799341),(1476,121510330073116),(1481,4169459609948582846505),(1490,12482781213),(1494,16980566236),(1507,81919790997589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1593576 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ee16980750d31 0x254036826f04e2 0x1d7c00187670112 0x1e0a036ca13012e) (w 0x133425c83990b32 0x42c03687911292 0x136426f84db1426 0x9cc51f86a9138e)) (q (w 0x2ec004862910e2 0x1e0a036c007134e 0x264a044c6870432 0xbdc14e80ff140e) (w 0x40c15a813d00f2 0x42e031806100b6 0x1d5a10cca670849 0x90c13881a514ee))) (q (q (w 0xe641e486a304be 0x271c10c84c9096e 0x9c04487910216 0x269c05d86290052) (w 0x18403688a1000e 0x8fa044c05b00c6 0x132429e83990ad2 0x1094138816f090e)) (q (w 0x181c1ff829d138e 0xb4c0a883f70c1e 0x142c219813d00f2 0x58417782ed127e) (w 0x1e4c26f80710832 0x21c43b580190112 0x269c05d80090c52 0x18403688a1000e)))) (q (q (q (w 0x832044c05b00c6 0x181c0b785b10a7a 0x9c426f81610866 0x42e31480bb048a) (w 0xb1c4e384b70849 0x58608284050f22 0x18f40b084430d31 0x1b44508b1d05a6)) (q (w 0x10b402d806300c2 0x2243af810b1426 0x1d9c4388007134e 0x1dc44b8878282c3) (w 0xa401188ff068a 0x35c006891a82df 0xbc40ad86ff01a6 0x1dac3b98019085e))) (q (q (w 0x4bc0a4850c8433 0xabc0b784010432 0x6144e380330f22 0x284c0b086a3034e) (w 0x2c7413881fd0216 0x1d9c044875f048a 0x2ec004862910e2 0x1b44508007134e)) (q (w 0x22602d806300c2 0x271c01e80330f21 0x284c58e818505b2 0x4140ba808e82c3) (w 0x4f403c803d0f22 0x16c16982d505b2 0x1afa01ec06300c2 0x9ac0fc830d03ea))))) (q (q (q (q (w 0x1bc0b0875f007a 0x1434288800d09b6 0x144c49f80d301ae 0x1b4450808902ba) (w 0x1dac3b980190176 0x21c4031806100b6 0x243148007134e 0xf2c2408118801b)) (q (w 0x299c220403d8756 0x4fc030803d0c7e 0x13642868151138e 0x240148025087a) (w 0x1b64388007134e 0x11043bb83f70e0d 0x1be0148025128a 0x1d7c037863f0079))) (q (q (w 0x4fc0a889c700da 0x1dec21e84d90a1a 0x1840148025001a 0x2400389a710e2) (w 0xf2c24080b6801b 0x1e4c085877b087a 0x21c40308029004a 0x1b63148007134e)) (q (w 0x20a037c63f00dd 0x10bc36582930802 0x604035800f02ba 0x9c406a80d303fa) (w 0x1dec05d8125163a 0x2694036868700de 0x643af80ad048a 0x1c4d388710ee6)))) (q (q (q (w 0x1b604280090c52 0xbec51f8ab9138d 0x2c243bb406f810a 0xa401289450272) (w 0x12040e04083810a 0x1e4c1d583cb082a 0x20c4e3863f1572 0x10f426c850d02a2)) (q (w 0x214036806f0ef6 0x21c40308029004a 0x260048007134e 0x19bc3c9807112d1) (w 0x89c1cc406d8cd2 0x1aa409e88a10ce2 0x18402d84df00e2 0x11043bd806d00c6))) (q (q (w 0xa430c80250c26 0xabc12f875e80db 0x2874336879112d2 0x3430d806d1426) (w 0x21c400389a70012 0x260ad8508800f 0x10b423b897b08e5 0x363c18645000e)) (q (w 0x9c40fe81a50041 0x8605d8629149e 0x6c00781810331 0xb2c543803f01aa) (w 0x3dc08a8a5b078a 0x5440ae876b085e 0x1bec37086d90d66 0x7f42a386e50626)))))) (q (q (q (q (q (w 0x5243b9815b0032 0x11a01fc4a1161a 0x1d5c0cf81690ff2 0xacc3af899b130a) (w 0x1284586803f055e 0x1d9c01380230ed6 0x640fe86bf02ba 0xfe0ad87730292)) (q (w 0x25240f985ed0481 0x11e031805b04ea 0x2b414682310771 0xc6418b8037008e) (w 0x287431f81630d32 0x16c14884f51426 0x269400d8136808f 0xc4c3708a8701aa))) (q (q (w 0x1dcc00c85470d6a 0xfc3c88047059a 0x19141aa84490eee 0x4fc006877b000e) (w 0x5444e3815d0ece 0x7f418986fb05a6 0x269c0ad80190292 0x173200dc77310e2)) (q (w 0xee4523825b006e 0x8c012898504ea 0x100c02d8029004e 0xf201bc40b1572) (w 0x1e1c32084450262 0x2ae401b8757034a 0x1840148027004a 0x271c0ae8767027e)))) (q (q (q (w 0x100c205887102a2 0xe40df40378ef6 0x1e1a01fc76b0ee6 0x21c36581a71162) (w 0xa401380d50126 0x1d7c3bd814902b6 0x7f40038479006e 0x9c400d8645001a)) (q (w 0x21c44d3862904de 0x10bc1578790808f 0x1dcc00c86870066 0x266c118831880db) (w 0x184c0ba8791058a 0x76c0cc406f8c2e 0xf2c14c839703ae 0x4f403784450756))) (q (q (w 0x604036879309ea 0x11c068802f134a 0xdc3af803f0eae 0x6c3b884790806) (w 0xb4c0fe85470dca 0x64012826f04e2 0x18402d80290ee6 0x18a4003864500c6)) (q (w 0x56c09f800d0ef6 0x271c0ae87670292 0x6e43889a702a2 0xa6402681e50a65) (w 0x10841c6813d0236 0xf2c3c182e7083e 0x1b43c9803d0756 0xb4c031806100b6))))) (q (q (q (q (w 0xf64be8756806f 0xfe013802312f9 0xfc3ab8aa90379 0xcc3c882c51336) (w 0xdc0fb82ed1426 0x1dec224876704d2 0x1c6201bc007001a 0xfe3b58773032e)) (q (w 0xf5c2b081df0bd1 0x8ec118878b0eb6 0xfc3ab81c50416 0x9c0118037091a) (w 0x1d9c0a4815b027e 0x21c40a889c702ba 0x6c06589a5019e 0x1c2248771134e))) (q (q (w 0x233a01bc00d0ef6 0x5c1b483650a0e 0x1dac3b9848d00fa 0x1bc3ab404782b6) (w 0xbb417386d7027a 0x1e4c2ad804705a6 0x1114320863f0d46 0x100c2248771006e)) (q (w 0xa43b58773004a 0x1c031806100b6 0x56c09f800d0ef6 0x5444e3815d0ece) (w 0x32c4d280cf10e2 0xde31489a70036 0x1c4c1a3822b0f05 0x643c982ed0d66)))) (q (q (q (w 0x1792023c3550ee6 0x16c43c5875b03be 0x58c105823b0462 0x5544b4406d8632) (w 0x1b41188a1d0cda 0x6f2036c6870632 0x1be3ab828d1436 0x11c03ec98b0f0d)) (q (w 0x1914013806f00da 0x2694129800d0ef6 0x88a023c2d30c52 0x1be0e2898b0476) (w 0x20e013855500f9 0xc6418b823b0519 0x9a402380830f16 0x343bd864505a6))) (q (q (w 0x8c037404784a6 0x8ec0e2406f804e 0x14a041c0270046 0x1b43ad879303be) (w 0x71c0e2830f0462 0x1d5c03780830f16 0x11e4023848d007e 0x644d280370eee)) (q (w 0x9c011876b0ee6 0x343bd80070c8a 0x1d9c0a4815b027e 0x33c065887102ba) (w 0x258a01bc9a70036 0x1f201fc023004e 0x1712023c0270aba 0xd1c2a1860b0a46))))))) (q (q (q (q (q (q (w 0x7dc35986bf0e26 0x6450681a5037a 0x11c03e876b0ee6 0x1ddc502803f0eae) (w 0x1c01383550892 0x56c006877b0c52 0x21c40ae87670292 0x269c00d80cf0196)) (q (w 0x29e200dc0370ebe 0x2a42648159076a 0x4645398100807f 0x1e0a029c0a900c2) (w 0x1b602d804d170a 0x10740368afb022d 0x2a4030839900a6 0x271c0038479007e))) (q (q (w 0x4fc4d3887102a2 0x173412f403f8c8a 0x1b608c848b00a7 0x100c054803f096e) (w 0xdc3af801b08f2 0x9409f8151138e 0x1c43886450052 0x6e006877b134e)) (q (w 0xa401280a900d9 0x7344cd40378806 0xf641eb80a30f16 0xe411080d706d2) (w 0xcfc53b87571552 0x1dac3b98a79065e 0x1dc44d388710c8a 0xfe02d804b138e)))) (q (q (q (w 0x9d422480270089 0xfc0428a270eae 0x11243b8801b006e 0xe34006877b000e) (w 0x6340dd4037934e 0xfe01c80ab1412 0x2b8403c85db00a9 0xfc00989350142)) (q (w 0xda41b280b507b2 0xe451380d70e56 0xcbc53b87571552 0x5dc08180a914f2) (w 0x1dac3b98019006e 0x21c4322806100b6 0x102c00d8629134e 0x1dec00384490ee2))) (q (q (w 0x2c02009c253001a 0x4ca01bc30d05aa 0xb545098acb0c7e 0x2aea01fc02905ba) (w 0x21401b820b038a 0x1914013802301b2 0x86a01bc851134e 0xdc01380230072)) (q (w 0x1dec00384490ee2 0x6c186820b001a 0x214401f8851134e 0x4e006877b0026) (w 0x4c20f848100a5 0x1c2018029004a 0x14a009c00d0ef6 0x124c20f850d09b2))))) (q (q (q (q (w 0x100c0148025006f 0x21c4006877b000e 0x1ac4061878a807f 0x190422284d90796) (w 0x1840148027004a 0x60a022c40310e2 0x1d5c2ba873f01e6 0x24d453b861b00f2)) (q (w 0x129c24b89c70152 0xe7c1ec84c10f22 0x13641e5850d0a1e 0x1dcc00c8025088a) (w 0x21c403080290ed6 0x12e02286a30806 0x21413a8a270ead 0x12c30b825f04b2))) (q (q (w 0xfc02286a30ab6 0x1dc400d8629134e 0x343bd80070892 0xb74086403f8026) (w 0x18fc12f8793010a 0x12e3b587730c2e 0x271c0548afb1445 0xf2c2608791094e)) (q (w 0x1a8c025844509b2 0x1840148025008a 0x9401b840310e2 0x18a44d388710052) (w 0x11243b884030036 0x4c006877b000e 0x16c01f817d10a2 0x8dc0f5401380c2)))) (q (q (q (w 0xe643c5859703aa 0x124c25b84c91476 0x7ac0ea8398806f 0x1b1c11b803f942e) (w 0x143451d84d90f16 0x16ec3514045806e 0xbbc2d889530aa6 0xf6454783f1160a)) (q (w 0x10e427b850f0f26 0x1dcc00c86c709b2 0x1dc401480270ed6 0x16c031813d0892) (w 0x235c3c5404b80c2 0x82c11882371552 0x12c01f80538ee2 0x129424b86770cf2))) (q (q (w 0x18c09e8037008a 0x11243b8806100b6 0x18a4006877b000e 0x444083403f90e2) (w 0x13642228a790c2e 0x1e2c0f481450d62 0x942cb81d50b36 0x1dec20188710052)) (q (w 0x1b743c940458ee2 0x1114320863f0d46 0xa401286b109b2 0xe7c33b804a80ab) (w 0xe6436384d90a1a 0x11402a878b0b4e 0xfc2c181b500a6 0xb1409e899b006e)))))) (q (q (q (q (q (w 0x18402d819d055e 0x100c314864500c6 0x1dec00384490ee2 0x1e4416389c7001a) (w 0x111201bc8710ebe 0x4c01b403f8c7e 0x184c30040138036 0xa401289af0d06)) (q (w 0xf7c1cc403780c2 0x100c01b84b5098e 0x1e2a01bc00d0ef6 0xdc2c1805503b2) (w 0x100c00d88710026 0x1dec00384490ee2 0x52c3bb4013801a 0x25cc3ab403784a2))) (q (q (w 0x1a8c08482d3141a 0x2b64534803713d6 0x199c12880250d02 0x343bd850d09b2) (w 0x191400384790036 0x4c3bb80030ece 0x1e1a01bc871134e 0x9c28189ef0dfa)) (q (w 0x199c4f08036808b 0x6944b08756806f 0x1874108404b8f16 0x18fc1c984450d2a) (w 0xa40128a13143a 0xe7427f40538ef6 0x104c30886a3012a 0xfdc30a854b082a)))) (q (q (q (w 0x2c3401387730032 0x1a8c2db804a80ab 0x6542d8805513d6 0x14c26e8b130cbe) (w 0x143428884d9079e 0xc3b3877b004a 0x945d684448097 0x14e435140558052)) (q (w 0xfdc30a854b0c22 0x5342d884d900aa 0x222c589865f032a 0xdc4b4804b0926) (w 0x6c006877b004e 0x1ddc322800708f2 0x21c44d386290026 0x8c3808412806f))) (q (q (w 0xcbc170404b8052 0xfdc222861706ea 0xa401180250096 0x14441e784d90942) (w 0xdc3c884a1025a 0x11e400d800d0ef6 0x4c3bb8645000e 0x1b6c3c8403790e2)) (q (w 0xa40128053088a 0x12e3bd8a130c7e 0x1563c884931115 0x12c26c812d0a1a) (w 0x29343c1404b812e 0x18c0f7813c80db 0x1f63c8806100b6 0x1d6c0c981910781))))) (q (q (q (q (w 0x534454849300fa 0x1dac00c812d0a1a 0x134c0224087801e 0x20c03785690f16) (w 0x64c0c887571222 0x1dac3b9801903be 0xf2022c68700c6 0x1144cd807d1206)) (q (w 0x1dac3b98493093e 0xc3b380270046 0x2d4043800f140a 0x299404b89a501a6) (w 0x106a007c62906aa 0xa4011851113da 0x1284007403d812e 0xdc3af804b007a))) (q (q (w 0x6c009877708f2 0x269c00388710c8a 0x80a007c00d0ef6 0x244c20a8a610926) (w 0x9143af860f0486 0x18c0078247027a 0x4e438806100b6 0x1d7a00dcafb138d)) (q (w 0xde0078245101a 0xd434585bf0d95 0x34c06c8265005e 0xf612582490c12) (w 0xdc01e81510035 0x11143b886410d46 0x4c45084030892 0xa401284d909c6)))) (q (q (q (w 0x18a44d3800710e2 0x9143af800d0ef6 0x18c0078247027a 0x2282009c06100b6) (w 0x443b884170892 0x18402d80d5005e 0x6c450403d80c6 0x1b2c01e8095011a)) (q (w 0x1a3417782650012 0x1c4388013160a 0x343bd8629134e 0x92c124860f0c12) (w 0x91c09e82450ebe 0x18402d8063001e 0x105453080548013 0x4c1b588a08027))) (q (q (w 0x284c31f866d006e 0x183c123813d0012 0x343bd800f0486 0x21c4031806100b6) (w 0x3626f814c8013 0x24053827704c1 0x12dc2648398801f 0xf5c10f85e88027)) (q (w 0x22dc341878b0b06 0xa9c3c88b890cc2 0x18414882a90602 0x2c043c3885100c6) (w 0x643ab8aa90062 0x118c3b8876b0ee6 0x29c003844d0ef6 0x3c43880090002)))))))) (q (q (q (q (q (q (q (w 0x24053892f0c52 0x3c04c875e801f 0x24314800110a2 0xe6200dc00f033a) (w 0x4c08f86c70092 0x136426f8a130792 0xe6201bc029004e 0x47c08c804901fa)) (q (w 0x185c569403d8026 0xdec14d86530d12 0xf2433781d50f26 0xc43c38037007a) (w 0x5ac06382810eae 0x271c09e899b014a 0x6416382af058a 0x9c011876b0ee6))) (q (q (w 0x18c030805b0052 0x1dec231877110e2 0x1d7c0038009089a 0xc600d8629001e) (w 0x4f449e87ff03e1 0x1e4c08c800d0276 0x5ac01984cb026a 0x18c030805b014a)) (q (w 0xab40d6813c8067 0x18402d8033138e 0x11343bd887100c6 0x3c3af80070012) (w 0xc43c8801b0c52 0x8e44fe8398801f 0x4f43ff87830037 0x16c1dc813b0556)))) (q (q (q (w 0x240b5806300c2 0x36a018c75b138e 0x28fc4d28493038e 0x8c018808501c6) (w 0x271c3bb8009004e 0x25a2018c00f000e 0x6c3c98667001a 0x21c43c184af1252)) (q (w 0x360188629138e 0x1d7c218827701cd 0x6e0b58023004a 0x13344cd85ab1661) (w 0x1d5c06d81930f06 0x26940038457001e 0x71c004801b010a 0x9c011802501ce))) (q (q (w 0x1e1a018c00902d6 0x135c0d285b10bf6 0x1d6c0c982170372 0x9c48a878b15da) (w 0x2aa4071816b0052 0xc414087570f06 0x1dc4007801b10e2 0x1dec004800708ae)) (q (w 0x271c004801b001a 0x12e42668224801b 0x167459c40318cc2 0x81c09e87ff0732) (w 0x16c018811f0092 0x18a4000806300c2 0x94073827b0ebe 0x1d7c09480090046))))) (q (q (q (q (w 0x94073885104f6 0x1d4a019c0090046 0x185c03c82d5141a 0x1d5c145825f0486) (w 0x8c01280e70066 0x21440048029004e 0x198406240338c8a 0x2ce40878298806f)) (q (w 0x47201ec59d03aa 0x12e407e8683009e 0x4f4213803d0732 0xdc01ec2d305aa) (w 0x18c030805b0eae 0x18a442880010cc2 0xde0048033027e 0x18c030805b0079))) (q (q (w 0x18a442880010cc2 0xdc0af80090066 0x4fc42880270046 0x1c004803301ca) (w 0x1d7c0408756806f 0xc3415b82a5042a 0x2c4415b875e807b 0x1d6c01e82d5027a)) (q (w 0xcc09f80e5006e 0x1c031806100b6 0x3442889c70012 0x1984018806c8067) (w 0x18a415b899b0002 0xcc42880090862 0x97a006c9c7001a 0x1d7c03c80090862)))) (q (q (q (w 0x1e4442882a916e2 0x1112018c9c7001a 0xd5419a40338e3e 0x67c095842d08de) (w 0xd044d2809d1222 0x5fc51c86d30e0a 0x1dac3b980190d5e 0x91406480070c8a)) (q (w 0x1e4425086290116 0xc400d8871001a 0x3c3bb8009138e 0x195455f8782806f) (w 0x21c400787770942 0xf6197800d0f22 0x1e2c2d881a500d1 0xf2458385810d46))) (q (q (w 0x3f41cc81d50b36 0x18140428a130232 0x23f408a84d90ca2 0xe943c1850b046a) (w 0xa4013839b073a 0x1d5c183803b02d6 0x4f4162899b0636 0x1e442508629055e)) (q (w 0x21c40078777001a 0x18402d80630036 0x1160188009138e 0x12e2c1852b0f05) (w 0xf40228037036a 0x266c18d8757065e 0x21c40068791058a 0xc400489c70036)))))) (q (q (q (q (q (w 0x19ec319804a806f 0x1dec303808508ae 0xdc20784130836 0x1ddc250816b000e) (w 0xb144cd8871001e 0xc400d800d0f22 0x68201bc009138e 0x2594198851100d6)) (q (w 0x1dc42e987110626 0x1b3c36981ff0ad6 0x1dec060868b08ae 0x2c7c329811509ba) (w 0x12343c9837b00a2 0xdc16982f7092a 0x6c04582af027a 0x343c884a10062))) (q (q (w 0x1dac3b98019138e 0x18a4031806100b6 0x24064800710e2 0xca006c00f0eee) (w 0x96c0738617027e 0x26c1fb875f04ee 0x1dec4c48413010a 0xa40118025081e)) (q (w 0x21c400684a30012 0x250a018c00f0eee 0x1dec31f841301ba 0xc44288001081e) (w 0x243148029004a 0x1ddc438800d0946 0xfc3bd4031801e 0xa401283f707f2)))) (q (q (q (w 0x18fc53384448067 0xf60148025006f 0x21401e837508dd 0x13641e78033082a) (w 0x55c3af89430a22 0x8c42880010572 0x1c31486450052 0x21c400684a30012)) (q (w 0xc4197800f0eee 0x459f80088003 0x128c41b8a3e800f 0x2413b800f0eee) (w 0x600688710002 0x252427b83b709a1 0x13640a68a131116 0x260148025088a))) (q (q (w 0x1e4400480010ef5 0x185c30e8079056a 0x3c0068103000e 0x26ec3c140018c52) (w 0xb1c16187911336 0xcbc00680010ebe 0x2ddc1c140018062 0x1e44249888b000f)) (q (w 0x2ec0488205082a 0xc1418b400987f2 0x1e44445868716ee 0x18420a81c30926) (w 0x39c04283f900c6 0x5cc011802504ee 0x26004874f0002 0x59436f8a890669))))) (q (q (q (q (w 0x3541ac806b0022 0x49420b83a301a6 0x10d400083070a02 0x361fc86290176) (w 0x2aa42b182d10f15 0x171c2a6400f8eae 0x158c07a87870f16 0x29dc3ab800f0aba)) (q (w 0xa4013800d010a 0x1aa426c800102e2 0x244e3801b134e 0x1042a6400d84a6) (w 0x9c43d87870f06 0x14541bb400f8052 0xcbc007877106ea 0x8c24980f5081e))) (q (q (w 0x6c4d380010052 0x3e1298009138e 0x72c3ab8a730009 0x8c1ba83e3009a) (w 0x5c4205805b0052 0x10b409087710002 0x271c00d840f065e 0x10b4090811f04a6)) (q (w 0x3c00489c702e2 0x16dc10440058002 0x463b587730b66 0x24cc131853b0c21) (w 0x134c2b485d28063 0x1e1c1a4854d0e1a 0x194c00881230062 0x9c3b587730d0e)))) (q (q (q (w 0x1e2c05d80630052 0x1a8c16980428023 0x178c2d88ac90d3a 0x14741e7836f0096) (w 0x12a40088a130a36 0xb443c580bb07f2 0x1aa423d84d90ee2 0x1e0038b0a8023)) (q (w 0x11d41aa80110009 0x3c00387910a36 0x1aa421a84d9001a 0x5c400d89a70176) (w 0x18a43228009138e 0x10b420582530002 0xebc1e3400587f2 0xaa42fa813c800f))) (q (q (w 0x1d3c031806100b6 0x2a940b680e90006 0x8c01282c1138e 0x2144001874f0002) (w 0xa945804009800a 0xe64042859d0eb6 0x29a424984b1147e 0x450e867f0d02)) (q (w 0x243c8800510a2 0x7c0e78360801b 0xc0048791001a 0x16000800510a2) (w 0x1dec50984f100a5 0xc4c37587568013 0x2a844cd8731130a 0x15d458982b103fe))))))) (q (q (q (q (q (q (w 0x1dcc00c89a70122 0x65428080270046 0xad43c88009029a 0x363148001000a) (w 0x136400684530879 0xad43c88009029a 0x43148029004a 0x3b2004c0050ef6)) (q (w 0x94229817304ee 0x1e40c5400d8046 0x143bd800d0012 0x2bdc50840098002) (w 0x9d43ab8aa90072 0xd5418c83170416 0x143bd800d134e 0x454789c702e2))) (q (q (w 0x17ea007c6290012 0x452008c029004e 0x1b24249875b03be 0x6943c581b900ae) (w 0x11c00886a30286 0xc5c10582750eae 0x3c3b8844f0632 0x18a426c86890b62)) (q (w 0x271c0b880050ef6 0x14043b9876b00ba 0x5e200fc0090002 0x82c11d8757034a) (w 0xf6c2f140318632 0x1cc42e983130b0a 0x4bc1768aa10e5a 0x1e2c48b85b71482)))) (q (q (q (w 0x1dcc00c855b0062 0x298c00085010ed6 0xfac36484d2807b 0x18642a9829b0afa) (w 0xf43c38641088a 0x10f42278771001e 0x1e41078791003e 0xa40138025027a)) (q (w 0x269c031806100b6 0x5c4002877b001a 0x1dac02e8687138e 0x2400085010ee6) (w 0x1cc19881a0801f 0xd42b980d90ba6 0x113c07c8771052a 0x10f42ea86d50626))) (q (q (w 0x7fc397872d0e62 0x2a8405a84d914c6 0x2c4c0a682e7032a 0x94123857509ea) (w 0x1dec31480290032 0x14043b9876b00ba 0x16ec106401f8002 0x1cc0d083310ba6)) (q (w 0x1dac3b9803501b2 0x113c3b885b114c6 0xa401284d9087a 0x175439680010ef6) (w 0xbc43e40358e5e 0x59418980d903fe 0x1cc439a8675006a 0x1a2c00c8aa10e5a))))) (q (q (q (q (w 0x1dcc3b5805d0c52 0x10f422787710a02 0x1dec014802509b2 0x1e445478af50002) (w 0x4f4007820f05a6 0x1dac3b9805d003e 0x18a4031806100b6 0x1dec00689a70a02)) (q (w 0x244e38001000a 0x1c56e400f8ece 0x1864249811b01f6 0x113c20a81010c3a) (w 0x10f40198393088a 0x284c278863f0362 0x16c0148025001e 0x5c4002877b00c2))) (q (q (w 0x1d9c00489c70002 0x284c2788036800f 0x3e3bd8029004a 0x1a8c4d480310f15) (w 0x10f422787710022 0xb9c0ca84d90b62 0x944b48305029a 0x1a1c03180610052)) (q (w 0x1c042800f14e6 0x269c00489c702e2 0x143bd8767001a 0x1e42003c6290002) (w 0x534547813d039e 0x1364278879305ba 0xc3a78453087a 0x94002877b000e)))) (q (q (q (w 0x18c030805b0052 0x4f2002c0010c52 0x194c32f8791131e 0x136418389390606) (w 0xa4012843d02a6 0x2df431f8793013e 0x1445084470806 0x402d806300c2)) (q (w 0x4f41bd86ba800f 0x1d9c17a8791029a 0x13640a98793000e 0x2df421e86130c7e) (w 0x9404f8403088e 0x228400086290052 0x16c0318061000a 0x169c11b85f6800f))) (q (q (w 0x1a8c50c878b07ce 0x19c42a9839903ae 0xa6435d829d0afe 0x260318029004e) (w 0x5c455c86c302b1 0x19bc07f8399097e 0x1844508619091e 0x82006c05b00c6)) (q (w 0x50406b860f0072 0x269c05d8433086e 0x4314813f02e6 0x187c5648642801f) (w 0x3457d80ff080a 0xdec34485b10012 0x534329813d00f2 0x431486450f26)))))) (q (q (q (q (q (w 0x18c03080051142 0x269a004c00700b6 0x5cc00789330172 0x1a8c36481a50aba) (w 0x18f42d881d30eae 0x75c34c869d130a 0x49c35e807f02a6 0x4f403c866d05ee)) (q (w 0x18402d80270046 0x4003877b00c6 0x21405f400d938e 0x2ec03280d30ee2) (w 0x228409f8173134e 0x16c0318061000a 0x3e00080070ef6 0x9d44d383870ead))) (q (q (w 0xb4c527401184ee 0x440588317134e 0x22843148023001e 0x16c0318061000a) (w 0x3e00080070ef6 0x7e0b982770161 0x244e382b50019 0x26c41e4833a801b)) (q (w 0x10a403a878716de 0x2ae40ac845b001e 0x3440984bf02e2 0xfdc0048029004e) (w 0x183c13888fb05a6 0x269c05d86290866 0x18400288a1003e 0x8c000805b00c6)))) (q (q (q (w 0x1502004c0070ef6 0x2cb430680770402 0x49400881a50aba 0x29cc042802d01aa) (w 0x1dac3b9801912de 0x7c4d380bb0c52 0x18c03080051142 0x1c3bd800100b6)) (q (w 0x8c01389850eae 0x18c09e82c91336 0x271c15a806100b6 0x2bec09e400d8ece) (w 0x18400288a1001a 0x5ea007c05b00c6 0x293c1388a130cd6 0xa4412384f50202))) (q (q (w 0x5c455c8119001e 0x2426c800d097e 0x7c4d380bb0c52 0x18400288a10ece) (w 0x8c000805b00c6 0x2872004c0070ef6 0x12f417a8b770706 0x269c05d80090f22)) (q (w 0x40118767003e 0x18c03080051142 0x26003877b00b6 0x364e3814f1455) (w 0x18c03089351141 0x19c03c800d00b6 0x24003877b0176 0x6243a74007800a))))) (q (q (q (q (w 0x18400288a1000e 0x271c5d2805b00c6 0x117c05380e902da 0x228400480070e9e) (w 0x16c0118025000a 0x16000806300c2 0x1e011802513a5 0x131434285ab0f05)) (q (w 0xabc15587911336 0x25a4002875f0002 0x143af896903f6 0x1e4432982128013) (w 0x1e4c3c387831302 0x1d7c16982f71256 0x360048629000a 0xec08f81e70a69))) (q (q (w 0x1d7c18c89810f22 0x102c3198009000a 0xa043ab800d0f06 0x5c4011802501ce) (w 0x455587670e9e 0x13ec066400d8206 0x1d6c1628791098a 0x1d7c02d874f001a)) (q (w 0x43b38171000a 0xeec03e804c801b 0x1e442628685023e 0x3e3b3817100b6) (w 0xdea008c59b0f05 0x2e439782f71542 0x6cc1a083170176 0x7ac1188757051a)))) (q (q (q (w 0x22941cc81d50022 0x266c07880fd0092 0xec1628119023e 0x16c3b58019001e) (w 0xa4412285010c8a 0x43b381710012 0x3404b89a50192 0x3631480050ebe)) (q (w 0xc5a007c49b03a1 0x1a2416984d9045e 0x16ec0ee40118d16 0x1dcc02e80110b62) (w 0x140401480270ed6 0x1d9c0b881030c52 0x102c00680ad010a 0x42b480f5000a))) (q (q (w 0x1e2c2c285e88023 0xf8c1f3807d1552 0xf3c0c983991336 0x146c290875709de) (w 0xc5c10580e30502 0x4450982f70632 0x24148856901ea 0x2b4000876702e2)) (q (w 0x3404289a50816 0x2442008c0050ebe 0x266c05e807d001e 0x13640c9818f062a) (w 0x124c00b851b0eae 0x264407182810746 0x1dec18b83f9147e 0x1dcc00c81b105ee))))))))) (q (q (q (q (q (q (q (w 0x5c400482910ed6 0x102c05680010ece 0x1d7c0068085134a 0x22a00bc011000a) (w 0x290448885e90cf2 0x1e443c5800f0ac6 0x65c4cd8b770d92 0x1d5c1e78193031e)) (q (w 0x82c07182810a42 0x2400c8319062e 0x102c056876702e2 0x1e4c02e8011134a) (w 0x2143b9876b002e 0x1d7c0008501001a 0x2b8a007c103000a 0xfe44c880bd0666))) (q (q (w 0x114c234877b0ee2 0x60426c8a630a36 0xb4c24a848d0d1a 0x1d9c0b88019001e) (w 0x444d2840b015a 0x1dac00b879300ba 0x140400680850ee6 0x18a4002875f0002)) (q (w 0x13143c8400d8206 0x1d7c000800d0076 0x294003400d800a 0x8c4146400788be) (w 0x266c1698319062e 0x2cc3228171058a 0x83c3c88007134e 0x18c030800d1142)))) (q (q (q (w 0x4004876700b6 0x1e002875f048a 0x1e444cd89810f05 0x1c4e382c70586) (w 0x1e00480050ebe 0x14006c8f50ebd 0x83c0ce400f800e 0x24003800f060e)) (q (w 0x2b22000c001000a 0x12d40f640058b96 0xa4012876e800f 0x722004c0010f1a) (w 0x1a8c1f487570506 0x1dc40018767000a 0x11ac2338777134e 0x1e34013802308ba))) (q (q (w 0x2b6c004877b0002 0x16000878d0d0e 0x543a78287038d 0x8c0d7808310a2) (w 0x3e000878d004e 0x4600089230f19 0x228200bcb150339 0xfa4001877b00be)) (q (w 0xfa43bd4019934e 0x1e3401489a710fe 0x2bbc506401f8002 0x11643af8443048a) (w 0x1e3431b806104fe 0x64010c8510002 0x18c030805b15b6 0x1d5c0028687071a))))) (q (q (q (q (w 0x1e340078a850d46 0x4442880290002 0x11b400189a6800b 0x10441f28aa70eee) (w 0x18dc42880050ee2 0x1e1a002c0010f1a 0x9c401400f9006 0x46000878d0052)) (q (w 0xa4013855f001d 0x1dea007c0010f1a 0x21c41e585571686 0xa4011802509e6) (w 0x1e4c000878d00c2 0x10f426c85268033 0x1e4c0d28029004a 0x1e1a016c3e90ef6))) (q (q (w 0x243bd83e9129e 0x271a017c0010f1a 0x25a4157801b056a 0x285450e866d0f22) (w 0x251c32583cd08b2 0x1a1c1c7838d00c6 0x8c27982850c6e 0xc6000878d004a)) (q (w 0x284a019c16b015d 0x2144000801d002e 0x19b41718790802f 0x74509878d028e) (w 0x284a01ac00110a2 0x214400e85e1142a 0xd201bc0010f1a 0x1a8c1e680370042)))) (q (q (q (w 0x11ac3bd863502ce 0x1e34031802908b2 0x284c0d7838f071a 0x860008851003a) (w 0x7450986610335 0x57406b40358002 0x5b405740378176 0xa1c39480ed0226)) (q (w 0x740018a130e9e 0x43c68023004a 0x225c3b3403b8eee 0xf6000878d0076) (w 0x1e3458b887b0d45 0x146201fc7710002 0x192c2678a6d0752 0xe3403082830056))) (q (q (w 0x43c6845d0976 0x1e3414181c68057 0x10601380230002 0x5450940438eae) (w 0x3ba00ac001003a 0x116000878d050e 0x11e42880150e9e 0x1e3200cc0190d45)) (q (w 0x2142024c0011496 0x271c3af80490572 0x10ac53680a5014e 0xedc000878d08ca) (w 0x44a024c1e30766 0x271c00b827f154a 0x143c580210702 0x74509874f0f1a)))))) (q (q (q (q (q (w 0xdca002c00110a2 0x1e34014802308da 0x78c1d683b30002 0x862d08782802f) (w 0x840f1404b8f16 0xc40b380188043 0x1dc400280210f16 0x1d5c0248777002e)) (q (w 0x1e34014874f008a 0x16438838d0002 0x6bc1f481670f0d 0x5e000878d0052) (w 0x8cc3ab800f0345 0x1e443ad82c50ebe 0x1e3401385a90b5a 0xd5406481e30002))) (q (q (w 0x1e0c43883d7000a 0x10a002c1e30096 0x6600886a307d2 0x214400a8039006d) (w 0x1dc2018c0190043 0xa4011800506ea 0x160f183ad0766 0xa4011846706e5)) (q (w 0xeb41d980010f1a 0x2d7201bc00503c6 0x9e4188875f053a 0x2df4325861d0c32) (w 0x1dc401784cf0c76 0x13cc4d38519006e 0x3fc4e380250046 0x43c6852102e2)))) (q (q (q (w 0x140f183ad076e 0x1e32017c061071a 0xf201cc00106e2 0x1d5c14180390056) (w 0x14000878d005e 0x743768a128057 0x43c6802b10a2 0x1ca40b6800c805f)) (q (w 0x284c3c680030e9e 0x360028001003a 0x37c1fb831d134d 0xecc1db842b0846) (w 0x1dda01cc63503c6 0x13640178039001a 0x2429085190ef6 0xac428801d1426))) (q (q (w 0x78c1d683b70002 0x5c3ab4009800a 0xdc00b8770801b 0x11ac4d384510ef6) (w 0x5e00280010f1a 0x16b43c882c50eb5 0xfc3af87830b52 0x1ddc3bd80170eae)) (q (w 0x11ac22e8451134e 0x78c000878d0012 0x1a8a002c037000a 0x18e43514009928e) (w 0xae24e86a2802f 0x1a8a017c4ad0d45 0x443514037843a 0xe6000878c8023))))) (q (q (q (q (w 0x4428801d15b6 0xcbc50f881a807b 0x22841bb827907f2 0x26d403d8a5f0d4e) (w 0x18c030805b0052 0x8c01e84f3134e 0xfe1c58039004a 0xfa435383790059)) (q (w 0xfc433800f006e 0x13cc4d387df0052 0xe40128023007a 0xdc1f486a6801f) (w 0x13cc4d387df0ffa 0x12ac43380250046 0x3c44180290072 0x225c01c400f807a))) (q (q (w 0x1784524402d801e 0x5400e803b134e 0x3c0d7802d10a2 0xe2a007c0390002) (w 0x3c22e84670e1e 0x7842f0400f8072 0x3c43880390c92 0x16c03180611142)) (q (w 0x2c0c989f2802b 0x25c1c58a6104ae 0x5413c881b048a 0x21c43ef803907f2) (w 0x22840018851001e 0xe02d806300c2 0xc3538b7b0071 0x2f1c12d40038716)))) (q (q (q (w 0x128c01c86490c2e 0x21c4129801b138e 0xcc0754015801e 0x6e011802501da) (w 0x38418b82d30919 0x26044cd402d834a 0xab4161800b12d2 0x39c0b589c7058e)) (q (w 0x5440d801b005a 0xe2c00887250d4e 0x1f7c01c8023004a 0x1844508003134e) (w 0x8a200ac05b00c6 0xe40008851003a 0x25fc5b44015802a 0xadc1c5899b006a))) (q (q (w 0x9fc40d828510a2 0xc4d38039002a 0x462ab80108007 0x269c43f80210d4d) (w 0xaa44e380790bba 0xe401482c1033a 0xc1c339800f10e2 0x269c23289ca802b)) (q (w 0x4fc0ab815d138e 0x21c401c8023004a 0x54001401b801e 0x942258390802b) (w 0x2e4a010c0390052 0x178450e84e90b62 0x400e801b1426 0xf5c00187df0072))))))) (q (q (q (q (w 0x269a00dc00f10e2 0xe4509870b0032 0x214400180210d4e 0x15ec14c40198036) (w 0x2ddc5908007140e 0x1c4169896915b2 0x5c52589a70832 0x6c42880190aae)) (q (w 0xe4007887100c2 0x1e00180210d4e 0xc01080110d4d 0x269a008c00f10e2) (w 0x44509870b0062 0x1c005801510a2 0x1a9c01c800f10e2 0x2b6a003c0030042))) (q (q (w 0x61c1f489a708ca 0x1f7c01c80291426 0x220c00180210d4e 0xb1c40d4011800e) (w 0x26fc07589c7014e 0x8c0128465050a 0x400e88510072 0x271c00986c6802b)) (q (w 0x9e41cc881b058e 0x5c004802f12d2 0x544d383e900e2 0x1a1c00e83f510a2) (w 0x18401480270022 0x3c43880050002 0x8435380390fbe 0x2600388830006)))) (q (q (q (w 0xc010800d0d4d 0x340d589a6801b 0xe4000801d10a2 0x1cf44e6400d8006) (w 0x292c23281b710a2 0x1640c3833f003e 0x2c0068a130bc2 0xd5400388830012)) (q (w 0x1f7c01c80050052 0x6a450940058006 0x1443380030072 0x18d417989a6800f) (w 0x69400180210d4e 0xe40d582450fbe 0x1c00e88510006 0x256c40d40098002))) (q (q (w 0x1443384610012 0x7442880030072 0x219c0158001000e 0x601c8003000a) (w 0x10400081af008d 0x1c589970002 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h58 h64 h66 h73 h81 h82 h113 h116 h122 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1593576 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4006,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1149 7),(R u57 Z2080 57),(R u57 Z2921 57)⟩,⟨⟨(R u1 Z389 1),Z4095,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1437,(R u101 Z2304 101),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨(R (R Z651 u69 69) u73 73),(R Z1600 u91 91),Z2435,Z3610⟩,⟨(R u1 Z814 1),(R u37 Z1880 37),(R Z2748 u113 113),(R Z3927 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4025,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1201,Z2158,Z2999⟩,⟨⟨Z465,Z4115,Z465,Z465⟩,(R Z1498 u94 94),Z2341,Z3317⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1666 1) 37),(R Z2487 u128 128),Z3689⟩,⟨Z921,(R u37 Z1908 37),Z2791,Z3947⟩⟩,⟨⟨⟨Z186,Z4057,Z186,Z186⟩,Z1231,Z2220,(R u121 Z3039 121)⟩,⟨⟨Z515,Z4137,Z515,Z515⟩,(R u30 Z1516 30),Z2369,Z3385⟩,⟨Z759,(R Z1763 u66 66),(R Z2616 u179 179),Z3823⟩,⟨(R Z1017 u82 82),(R u37 (R u7 Z1971 7) 37),Z2829,Z3969⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4075,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1340 u82 82) u94 94) u122 122),Z2263,(R u121 Z3132 121)⟩,⟨⟨Z585,(R Z4154 u50 50),Z585,Z585⟩,Z1563,Z2389,Z3472⟩,⟨Z779,(R (R Z1839 u44 44) u164 164),Z2664,Z3907⟩,⟨Z1105,Z2034,Z2875,Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4010,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1175 71),(R Z2112 u73 73),(R u57 Z2925 57)⟩,⟨⟨Z444,Z4100,Z444,Z444⟩,(R Z1441 u91 91),(R u101 Z2313 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u30 Z668 30),(R u30 Z1609 30),Z2450,Z3635⟩,⟨(R u1 Z830 1),(R u101 Z1889 101),Z2762,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4029,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1210,(R Z2168 u122 122),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z485,(R Z4120 u50 50),Z485,Z485⟩,(R u30 Z1504 30),Z2346,Z3321⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1692 65) 101),(R Z2511 u50 50),Z3742⟩,⟨(R u27 Z935 27),(R u101 Z1932 101),Z2796,Z3955⟩⟩,⟨⟨⟨Z293,Z4061,Z293,Z293⟩,(R u57 (R u27 Z1250 27) 57),Z2251,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨Z546,(R Z4141 u50 50),Z546,Z546⟩,(R u30 Z1520 30),Z2373,Z3413⟩,⟨Z765,Z1788,(R (R Z2641 u113 113) u116 116),Z3866⟩,⟨(R Z1021 u116 116),(R u101 (R u71 Z1997 71) 101),Z2834,(R Z3974 u50 50)⟩⟩,⟨⟨⟨Z334,Z4082,Z334,Z334⟩,(R u27 Z1358 27),Z2267,(R u121 Z3142 121)⟩,⟨⟨Z594,Z4159,Z594,Z594⟩,Z1568,Z2404,Z3505⟩,⟨Z794,(R (R Z1844 u44 44) u164 164),Z2700,Z3912⟩,⟨(R (R Z1123 u82 82) u94 94),Z2054,(R (R Z2885 u64 64) u184 184),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4015,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1189,Z2135,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z453,Z4106,Z453,Z453⟩,Z1447,Z2325,(R (R Z3236 u64 64) u191 191)⟩,⟨Z683,Z1638,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3647⟩,⟨Z869,(R u101 Z1895 101),Z2773,Z3936⟩⟩,⟨⟨⟨Z157,Z4033,Z157,Z157⟩,Z1219,(R (R Z2191 u44 44) u171 171),(R u57 Z3013 57)⟩,⟨⟨Z493,Z4124,Z493,Z493⟩,(R u30 Z1508 30),Z2358,Z3327⟩,⟨(R u71 Z739 71),Z1723,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3754⟩,⟨Z971,(R u101 Z1936 101),Z2806,Z3960⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4066,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u121 Z1268 121),Z2255,Z3105⟩,⟨⟨Z557,Z4145,Z557,Z557⟩,(R u30 Z1526 30),Z2377,Z3425⟩,⟨Z771,Z1814,(R Z2645 u116 116),Z3897⟩,⟨(R Z1046 u5 5),Z2022,Z2850,Z3978⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4086,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R u27 Z1365 27) u28 28) u155 155),Z2271,(R u121 Z3150 121)⟩,⟨⟨Z599,Z4164,Z599,Z599⟩,Z1577,Z2414,Z3545⟩,⟨Z800,(R Z1865 u116 116),(R u37 Z2712 37),Z3916⟩,⟨(R (R Z1127 u82 82) u94 94),Z2059,(R (R Z2906 u116 116) u128 128),Z3996⟩⟩⟩,⟨⟨⟨⟨Z88,Z4020,Z88,Z88⟩,Z1197,(R (R Z2142 u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨Z458,Z4111,Z458,Z458⟩,(R Z1494 u94 94),Z2333,(R Z3260 u128 128)⟩,⟨(R Z701 u94 94),(R (R Z1656 u94 94) u128 128),(R Z2482 u128 128),Z3665⟩,⟨(R Z887 u50 50),(R u101 (R Z1904 u69 69) 101),Z2784,Z3942⟩⟩,⟨⟨⟨Z161,Z4053,Z161,Z161⟩,Z1225,Z2202,(R u121 Z3027 121)⟩,⟨⟨(R u27 Z499 27),Z4132,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u30 Z1512 30),Z2365,Z3353⟩,⟨(R u71 Z749 71),Z1752,Z2607,Z3811⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 Z1940 101),Z2815,Z3965⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4071,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1336 u82 82) u94 94) u122 122),Z2259,(R u57 Z3112 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4149,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u27 Z1558 27),Z2382,Z3446⟩,⟨Z775,Z1821,Z2654,Z3901⟩,⟨(R (R Z1075 u69 69) u81 81),Z2029,Z2859,Z3983⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4091 u50 50),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1433,Z2275,(R u30 Z3178 30)⟩,⟨(R Z621 u5 5),Z1588,Z2430,Z3601⟩,⟨Z807,(R Z1869 u116 116),(R u101 Z2729 101),Z3923⟩,⟨(R u7 Z1139 7),(R u57 Z2067 57),(R (R Z2910 u116 116) u128 128),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4007,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1167 71),(R u121 Z2093 121),(R u57 Z2922 57)⟩,⟨⟨(R Z410 u137 137),Z4096,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1438,(R u101 Z2307 101),(R (R Z3209 u94 94) u122 122)⟩,⟨Z652,(R Z1604 u91 91),Z2437,Z3613⟩,⟨(R u1 Z821 1),(R u37 Z1883 37),Z2753,(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4026,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1202,(R Z2164 u122 122),(R u57 Z3000 57)⟩,⟨⟨Z478,Z4116,Z478,Z478⟩,(R u30 Z1501 30),Z2342,Z3318⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1672 1) 37),(R u57 Z2499 57),Z3690⟩,⟨(R u27 Z922 27),(R u37 Z1910 37),Z2792,Z3950⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4058,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1235,Z2221,(R Z3050 u91 91)⟩,⟨⟨Z526,Z4138,Z526,Z526⟩,(R u30 Z1517 30),Z2370,Z3386⟩,⟨Z761,Z1765,(R Z2618 u179 179),Z3824⟩,⟨(R (R Z1018 u82 82) u116 116),(R u37 (R u7 Z1973 7) 37),Z2831,Z3971⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4076,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u27 Z1352 27),Z2264,(R u121 Z3136 121)⟩,⟨⟨Z588,(R Z4156 u50 50),Z588,Z588⟩,(R u27 Z1564 27),Z2392,Z3475⟩,⟨Z780,(R (R Z1840 u44 44) u164 164),Z2665,Z3908⟩,⟨Z1106,Z2048,(R (R Z2880 u64 64) u184 184),Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R Z4011 u50 50),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,Z1182,Z2117,(R u57 Z2926 57)⟩,⟨⟨Z450,Z4102,Z450,Z450⟩,(R Z1442 u91 91),(R u101 Z2317 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u30 Z671 30),(R u30 Z1620 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3641⟩,⟨(R Z833 u145 145),(R u101 Z1890 101),Z2767,Z3932⟩⟩,⟨⟨⟨Z141,Z4030,Z141,Z141⟩,Z1213,(R Z2169 u122 122),(R u57 Z3010 57)⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z4121 u50 50),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u30 Z1505 30),Z2347,Z3322⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3746⟩,⟨Z940,(R u101 Z1933 101),Z2797,Z3956⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4063,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u57 (R u27 Z1251 27) 57),Z2252,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z547,Z4142,Z547,Z547⟩,(R u30 Z1521 30),Z2374,Z3415⟩,⟨Z768,Z1791,(R (R Z2642 u113 113) u116 116),Z3868⟩,⟨(R (R Z1022 u82 82) u116 116),(R u101 (R u71 Z1999 71) 101),Z2837,Z3975⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4083,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R u27 Z1362 27) u28 28) u155 155),Z2268,(R u121 Z3143 121)⟩,⟨⟨Z596,Z4160,Z596,Z596⟩,Z1569,Z2406,Z3519⟩,⟨Z796,Z1845,(R u37 Z2703 37),Z3913⟩,⟨(R (R Z1124 u82 82) u94 94),Z2055,Z2888,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4016,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1191,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨Z454,(R Z4108 u50 50),Z454,Z454⟩,(R u30 Z1450 30),Z2329,Z3257⟩,⟨Z685,(R Z1653 u94 94),Z2462,Z3651⟩,⟨Z875,(R u101 Z1898 101),(R Z2776 u50 50),Z3938⟩⟩,⟨⟨⟨Z158,Z4050,Z158,Z158⟩,Z1221,(R (R Z2193 u44 44) u171 171),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z494,Z4125,Z494,Z494⟩,(R u30 Z1509 30),Z2359,Z3328⟩,⟨(R u71 Z742 71),Z1727,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3756⟩,⟨Z973,(R u101 Z1937 101),Z2808,Z3961⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4067,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1288,Z2256,(R u57 Z3106 57)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4146,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1553,Z2378,Z3427⟩,⟨Z772,Z1817,(R Z2646 u113 113),Z3898⟩,⟨Z1051,Z2025,Z2855,Z3979⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4087,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R u27 Z1366 27) u28 28) u155 155),Z2272,Z3158⟩,⟨⟨Z609,Z4165,Z609,Z609⟩,Z1581,Z2415,Z3550⟩,⟨Z803,Z1866,(R u37 Z2716 37),Z3919⟩,⟨(R (R Z1128 u82 82) u94 94),Z2060,(R (R Z2907 u116 116) u128 128),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4021,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1198,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨⟨Z459,Z4112,Z459,Z459⟩,(R Z1495 u94 94),Z2335,(R Z3261 u128 128)⟩,⟨(R Z702 u94 94),(R Z1657 u128 128),(R Z2484 u128 128),Z3666⟩,⟨(R Z889 u50 50),Z1905,Z2786,Z3944⟩⟩,⟨⟨⟨Z163,Z4054,Z163,Z163⟩,Z1226,Z2217,(R u121 Z3028 121)⟩,⟨⟨(R u27 Z503 27),Z4133,(R u27 Z503 27),(R u27 Z503 27)⟩,(R u30 Z1513 30),Z2366,Z3359⟩,⟨(R u71 Z751 71),Z1755,Z2610,Z3813⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 Z1941 101),Z2817,Z3966⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4072,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1337 u94 94) u122 122),Z2260,(R u57 Z3116 57)⟩,⟨⟨Z575,Z4151,Z575,Z575⟩,(R u27 Z1559 27),Z2383,Z3469⟩,⟨Z776,Z1822,Z2655,Z3902⟩,⟨Z1076,Z2030,Z2862,Z3984⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z4092 u50 50),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1434,(R u37 Z2278 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z628,Z1589,Z2432,Z3602⟩,⟨Z808,(R Z1870 u116 116),(R u101 Z2736 101),Z3924⟩,⟨(R u7 Z1145 7),(R u57 Z2070 57),(R (R Z2911 u116 116) u128 128),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4008,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u71 Z1171 71),(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨⟨Z440,Z4098,Z440,Z440⟩,Z1439,(R u101 Z2310 101),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z653,(R Z1605 u91 91),Z2439,Z3632⟩,⟨(R u1 Z823 1),(R u37 Z1885 37),Z2755,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4027,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1205,(R Z2166 u122 122),(R u57 Z3001 57)⟩,⟨⟨Z479,Z4117,Z479,Z479⟩,(R u30 Z1502 30),Z2343,Z3319⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1677 1) 37),(R u57 Z2503 57),Z3691⟩,⟨(R u27 Z926 27),(R u37 Z1911 37),Z2794,Z3952⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4059 u50 50),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u57 (R u27 Z1239 27) 57),Z2222,Z3052⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z4139,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,(R u30 Z1518 30),Z2371,Z3388⟩,⟨Z762,Z1773,(R Z2619 u179 179),Z3825⟩,⟨(R (R Z1019 u82 82) u116 116),(R u37 (R u7 Z1974 7) 37),Z2832,Z3972⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4077,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u27 Z1353 27),Z2265,(R u121 Z3137 121)⟩,⟨⟨Z591,(R Z4157 u50 50),Z591,Z591⟩,(R u27 Z1565 27),Z2394,Z3488⟩,⟨Z782,(R (R Z1842 u44 44) u164 164),Z2666,Z3909⟩,⟨Z1112,Z2049,(R (R Z2881 u64 64) u184 184),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1183,Z2124,(R u57 Z2927 57)⟩,⟨⟨Z451,Z4103,Z451,Z451⟩,(R Z1444 u91 91),(R u101 Z2320 101),(R (R Z3234 u64 64) u191 191)⟩,⟨Z679,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3644⟩,⟨Z865,(R u101 Z1891 101),Z2768,Z3934⟩⟩,⟨⟨⟨Z155,Z4031,Z155,Z155⟩,Z1215,Z2170,(R u57 Z3011 57)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4122,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u30 Z1506 30),Z2348,Z3323⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3752⟩,⟨(R (R Z964 u81 81) u91 91),(R u101 Z1934 101),Z2798,Z3958⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4064,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u57 Z1253 57),Z2253,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z548,Z4143,Z548,Z548⟩,(R u30 Z1523 30),Z2375,Z3417⟩,⟨Z769,Z1799,(R (R Z2643 u113 113) u116 116),Z3895⟩,⟨Z1041,(R u101 (R u71 Z2000 71) 101),Z2841,Z3976⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4084,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R u27 Z1363 27) u28 28) u155 155),Z2269,(R u121 Z3144 121)⟩,⟨⟨Z597,Z4161,Z597,Z597⟩,(R u27 Z1571 27),Z2408,Z3521⟩,⟨Z797,Z1851,(R u37 Z2706 37),Z3914⟩,⟨(R Z1125 u82 82),Z2056,Z2889,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4018,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1193,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨Z455,Z4109,Z455,Z455⟩,(R Z1473 u157 157),Z2330,(R Z3258 u128 128)⟩,⟨Z696,(R (R Z1654 u94 94) u128 128),Z2472,Z3661⟩,⟨Z876,(R u101 Z1899 101),(R Z2778 u50 50),Z3939⟩⟩,⟨⟨⟨Z159,Z4051,Z159,Z159⟩,Z1222,(R (R Z2194 u44 44) u171 171),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u27 Z496 27),Z4128,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u30 Z1510 30),Z2361,Z3351⟩,⟨(R u71 Z746 71),(R Z1735 u50 50),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3757⟩,⟨Z976,(R u101 Z1938 101),Z2810,Z3962⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4068,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u30 Z1305 30),Z2257,(R u57 Z3110 57)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4147 u50 50),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u27 Z1554 27),Z2380,Z3443⟩,⟨Z773,Z1818,Z2652,Z3899⟩,⟨Z1058,Z2026,Z2856,Z3980⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4088,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1431,Z2273,(R u30 Z3167 30)⟩,⟨⟨Z615,Z4167,Z615,Z615⟩,Z1582,Z2418,Z3598⟩,⟨Z804,(R Z1867 u116 116),(R u37 Z2719 37),Z3920⟩,⟨(R u7 Z1135 7),Z2061,(R Z2908 u116 116),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4022,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1199,Z2154,(R u121 Z2944 121)⟩,⟨⟨Z460,Z4113,Z460,Z460⟩,(R Z1496 u94 94),Z2336,(R Z3262 u128 128)⟩,⟨(R Z703 u94 94),(R (R Z1658 u94 94) u128 128),(R Z2485 u128 128),Z3668⟩,⟨Z917,(R u37 Z1906 37),Z2788,Z3945⟩⟩,⟨⟨⟨Z164,Z4055,Z164,Z164⟩,Z1227,Z2218,(R u121 Z3036 121)⟩,⟨⟨(R u27 Z509 27),Z4135,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u30 Z1514 30),Z2367,Z3382⟩,⟨Z754,(R Z1760 u66 66),Z2613,Z3816⟩,⟨(R (R Z995 u28 28) u148 148),Z1958,Z2821,Z3967⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4073 u50 50),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1338 u82 82) u122 122),Z2261,(R u57 Z3117 57)⟩,⟨⟨Z582,Z4152,Z582,Z582⟩,(R u27 Z1560 27),Z2385,Z3470⟩,⟨Z777,Z1825,Z2656,Z3903⟩,⟨(R u30 Z1087 30),Z2031,Z2863,Z3985⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4093,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1435,(R u37 Z2291 37),(R (R Z3205 u122 122) u128 128)⟩,⟨Z635,Z1594,Z2433,Z3604⟩,⟨Z809,(R u37 Z1875 37),(R u101 Z2742 101),Z3925⟩,⟨(R u7 Z1146 7),(R u57 Z2074 57),(R u57 Z2919 57),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4009,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1174 71),(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨⟨Z443,Z4099,Z443,Z443⟩,Z1440,(R u101 Z2311 101),Z3211⟩,⟨(R u30 Z664 30),Z1606,Z2444,Z3633⟩,⟨(R u1 Z827 1),(R u37 (R Z1888 u5 5) 37),Z2757,Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4028 u50 50),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1206,(R Z2167 u122 122),(R u57 Z3002 57)⟩,⟨⟨Z482,Z4118,Z482,Z482⟩,(R u30 Z1503 30),Z2345,Z3320⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1678 1) 37),(R u57 Z2506 57),Z3696⟩,⟨(R u27 Z932 27),(R u37 Z1913 37),Z2795,(R Z3954 u50 50)⟩⟩,⟨⟨⟨Z287,Z4060,Z287,Z287⟩,(R u57 (R u27 Z1248 27) 57),Z2250,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R (R Z545 u73 73) u91 91),Z4140,(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,(R u30 Z1519 30),Z2372,Z3390⟩,⟨Z764,Z1787,Z2639,Z3854⟩,⟨(R (R Z1020 u82 82) u116 116),(R u101 (R u71 Z1988 71) 101),Z2833,Z3973⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4080,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u27 Z1355 27),Z2266,(R u121 Z3138 121)⟩,⟨⟨Z593,Z4158,Z593,Z593⟩,(R u27 Z1566 27),Z2401,Z3495⟩,⟨Z787,(R (R Z1843 u44 44) u164 164),Z2667,Z3910⟩,⟨Z1118,Z2051,(R (R Z2884 u64 64) u184 184),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4013,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1187,Z2126,(R u57 Z2928 57)⟩,⟨⟨Z452,Z4105,Z452,Z452⟩,(R Z1445 u91 91),(R u101 Z2322 101),(R (R Z3235 u64 64) u191 191)⟩,⟨Z682,Z1637,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩,⟨Z866,(R u101 Z1892 101),Z2769,Z3935⟩⟩,⟨⟨⟨Z156,Z4032,Z156,Z156⟩,Z1217,Z2188,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4123,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R u30 Z1507 30),Z2353,Z3324⟩,⟨(R u7 Z725 7),Z1712,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3753⟩,⟨Z970,(R u101 Z1935 101),Z2799,Z3959⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4065,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u57 Z1254 57),Z2254,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z551,Z4144,Z551,Z551⟩,(R u30 Z1525 30),Z2376,Z3424⟩,⟨Z770,Z1813,(R (R Z2644 u113 113) u116 116),Z3896⟩,⟨(R Z1044 u5 5),Z2011,Z2843,Z3977⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4085,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R u27 Z1364 27) u28 28) u155 155),Z2270,(R u121 Z3149 121)⟩,⟨⟨Z598,Z4163,Z598,Z598⟩,(R u27 Z1572 27),Z2411,Z3524⟩,⟨Z798,Z1855,(R u37 Z2710 37),Z3915⟩,⟨(R Z1126 u94 94),Z2057,Z2895,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4019,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1195,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨Z456,Z4110,Z456,Z456⟩,Z1487,Z2332,(R Z3259 u128 128)⟩,⟨(R Z699 u94 94),(R (R Z1655 u94 94) u128 128),Z2474,Z3663⟩,⟨Z878,(R u101 Z1901 101),Z2783,Z3941⟩⟩,⟨⟨⟨Z160,Z4052,Z160,Z160⟩,Z1223,(R (R Z2195 u44 44) u171 171),(R u121 Z3026 121)⟩,⟨⟨Z497,Z4131,Z497,Z497⟩,(R u30 Z1511 30),Z2362,Z3352⟩,⟨(R u71 Z748 71),Z1749,Z2594,Z3774⟩,⟨Z982,(R u101 Z1939 101),Z2811,Z3964⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4070,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2258,(R u57 Z3111 57)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4148,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1557,Z2381,Z3445⟩,⟨Z774,Z1819,Z2653,Z3900⟩,⟨(R (R Z1072 u69 69) u81 81),Z2028,Z2857,Z3981⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4090,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1432,Z2274,(R u30 Z3168 30)⟩,⟨(R Z620 u5 5),Z1583,Z2420,Z3599⟩,⟨Z806,(R Z1868 u116 116),(R Z2722 u181 181),Z3922⟩,⟨(R u7 Z1137 7),Z2064,(R Z2909 u128 128),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4023,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1200,Z2156,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z461,Z4114,Z461,Z461⟩,(R Z1497 u94 94),Z2340,Z3263⟩,⟨(R Z704 u94 94),Z1659,(R Z2486 u128 128),Z3670⟩,⟨(R u27 Z919 27),(R u37 Z1907 37),Z2790,Z3946⟩⟩,⟨⟨⟨Z185,Z4056,Z185,Z185⟩,Z1228,Z2219,(R u121 Z3037 121)⟩,⟨⟨(R u27 Z512 27),Z4136,(R u27 Z512 27),(R u27 Z512 27)⟩,(R u30 Z1515 30),Z2368,Z3384⟩,⟨Z758,(R Z1761 u66 66),(R Z2615 u179 179),Z3820⟩,⟨(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),Z2824,Z3968⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4074,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),Z2262,(R u57 Z3118 57)⟩,⟨⟨Z584,(R Z4153 u50 50),Z584,Z584⟩,Z1562,Z2388,Z3471⟩,⟨Z778,Z1831,Z2657,Z3904⟩,⟨(R u30 Z1094 30),Z2033,Z2869,Z3986⟩⟩,⟨⟨⟨Z386,Z4094,Z386,Z386⟩,Z1436,(R Z2299 u173 173),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨(R (R Z647 u69 69) u73 73),Z1595,Z2434,Z3609⟩,⟨Z810,(R u37 Z1876 37),(R u101 Z2746 101),Z3926⟩,⟨(R u7 Z1148 7),(R u57 Z2076 57),(R u57 Z2920 57),Z4005⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
