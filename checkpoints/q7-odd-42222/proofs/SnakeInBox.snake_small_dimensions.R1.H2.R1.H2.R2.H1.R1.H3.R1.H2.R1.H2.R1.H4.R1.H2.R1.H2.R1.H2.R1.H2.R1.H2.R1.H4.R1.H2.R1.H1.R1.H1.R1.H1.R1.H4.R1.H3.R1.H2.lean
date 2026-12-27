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
private def s2189392 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131953878499386) (lf 286725) (lf 286725)) (lf 3288703013) (lf 6107603027) (lf 1085498367919390896)) (node (lf 11879456909) (lf 12483723443) (lf 6376104027) (lf 140204578693311)) (node (lf 7969714099905612644488) (lf 11658900732827557789724) (lf 436900847076114464) (lf 3244363)) (node (lf 88521223381137) (lf 468418346611146760) (lf 1925227) (lf 117657945423896))) (node (node (node (lf 581639) (lf 15436636262) (lf 581639) (lf 581639)) (lf 7449600047) (lf 46734747664404) (lf 2056403)) (node (lf 46730922074131) (lf 64875347099670) (lf 53332555767885) (lf 3293443)) (node (lf 121506840682651) (lf 1581121) (lf 1013431976446263456) (lf 3309935)) (node (lf 29139809902627) (lf 1794243) (lf 68726792478765) (lf 138548935098396))) (node (node (node (lf 92919001391241) (lf 2080847) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605713) (lf 9076798002144061571270) (lf 16577781975)) (node (lf 99516339658901) (lf 4228341787) (lf 123709890928797) (lf 3211543)) (node (lf 6375858207) (lf 680003) (lf 61029808365639) (lf 12483354682)) (node (lf 3154452519) (lf 15906611405) (lf 1135039063399416012) (lf 105564659515436))) (node (node (lf 1187975) (lf 132503030833297) (lf 136904298930389) (lf 16980598971)) (node (lf 118208171548823) (lf 8389091373) (lf 53332690001951) (lf 3195197)) (node (lf 35736342732825) (lf 56630687899719) (lf 7047274537) (lf 16107233392)) (node (lf 101166882300070) (lf 53331750363153) (lf 1974385) (lf 12080242740)))) (node (node (node (node (lf 9518817198302440767492) (lf 109964048269376) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130303739125901) (lf 102157552558725185994768402) (lf 974931)) (node (lf 11879587985) (lf 12349513906) (lf 16846135515) (lf 1148555360443678910)) (node (lf 1269787) (lf 4362592287) (lf 53332488618016) (lf 3211601)) (node (lf 123708011454621) (lf 972891882211819716) (lf 7449960491) (lf 17046896664))) (node (node (node (lf 1630343) (lf 16912449603) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 990910679573217476) (lf 2023543)) (node (lf 15944596496389) (lf 101716973658265) (lf 53332555702301) (lf 3211529)) (node (lf 720662262378037388) (lf 106115691389105) (lf 811043) (lf 3244411)) (node (lf 29140078370853) (lf 5436448837) (lf 68727060930637) (lf 102265856147496))) (node (node (node (lf 756688309946753158) (lf 126458199326806) (lf 756688309946753158) (lf 756688309946753158)) (lf 62125695639569) (lf 9076798001593970114710) (lf 136905708208312)) (node (lf 98966516727957) (lf 1126004372998078634) (lf 139103053717709) (lf 3195163)) (node (lf 10671579287) (lf 1728707) (lf 4353900032388126785574) (lf 1597575)) (node (lf 6912598055) (lf 663631) (lf 62129856929895) (lf 11543371820))) (node (node (lf 1433735) (lf 132504104607889) (lf 136903762026649) (lf 16846250171)) (node (lf 18143619768341) (lf 8389140533) (lf 140202833862875) (lf 3326269)) (node (lf 53330676293661) (lf 7896134315035445444742) (lf 66527500754985) (lf 2080903)) (node (lf 101166882300040) (lf 123709085556937) (lf 62129722499121) (lf 126455917625396)))) (node (node (node (node (lf 4630585349) (lf 138551351017536) (lf 4630585349) (lf 4630585349)) (lf 1062946280693907596) (lf 981902380739748034) (lf 1007667)) (node (lf 1543675923) (lf 12349513876) (lf 16846119067) (lf 9408965512754617893054)) (node (lf 119857371906203) (lf 106115691405487) (lf 123710025179297) (lf 3211615)) (node (lf 123708011454609) (lf 972891882211819656) (lf 16846266603) (lf 10469531676))) (node (node (node (lf 40134925950981) (lf 136352864600136) (lf 40134925950981) (lf 40134925950981)) (lf 1450033) (lf 990910679573102740) (lf 7986798679)) (node (lf 46730922074117) (lf 136902151184553) (lf 68725718556701) (lf 3211535)) (node (lf 990879889489035404) (lf 106115624272048) (lf 7315677253) (lf 10470088732)) (node (lf 3557105701) (lf 7315497029) (lf 68726792233005) (lf 109962437656616))) (node (node (node (lf 112161729937549) (lf 136355548954736) (lf 112161729937549) (lf 112161729937549)) (lf 106114751783085) (lf 119311441764505) (lf 8389615723)) (node (lf 17044108140563) (lf 4362559541) (lf 9298167940976811344076) (lf 3211559)) (node (lf 14966841503) (lf 46734143692805) (lf 135255904018598) (lf 14227767303)) (node (lf 1384489) (lf 1712335) (lf 13503516619794991923246) (lf 131952938975276))) (node (node (lf 1187857) (lf 3557187619) (lf 136903761928345) (lf 8389615725)) (node (lf 17593863946260) (lf 3557138461) (lf 140202699579551) (lf 3350935)) (node (lf 53330676293649) (lf 44535120453701) (lf 7584161833) (lf 98966247473176)) (node (lf 58827831861283) (lf 123709085524113) (lf 508967238012370992) (lf 13087752250)))) (node (node (node (node (lf 1105927) (lf 14227767363) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 46734814781461) (lf 549504032302579762)) (node (lf 3025491222364862709779) (lf 34088216215574) (lf 68725987057755) (lf 3227907)) (node (lf 6241394717) (lf 140200686117023) (lf 1013431976714764496) (lf 3342687)) (node (lf 2617548835) (lf 1695949) (lf 7584194667) (lf 116558702215196))) (node (node (node (lf 40134926082057) (lf 15033172047) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446959) (lf 531476438915366982) (lf 16712130791)) (node (lf 46732801187861) (lf 1116998273120764072) (lf 139103053766869) (lf 3326223)) (node (lf 4228128799) (lf 106115221553312) (lf 59380608024612) (lf 11543830572)) (node (lf 3557072901) (lf 15906513101) (lf 139104396091597) (lf 136350717116456))) (node (node (lf 385031) (lf 132504104607919) (lf 136903762043081) (lf 13946297033705294348346)) (node (lf 2080563219) (lf 3959857197) (lf 9298167940976408625308) (lf 3178801)) (node (lf 35736342749209) (lf 117111747322053) (lf 1108016365720617126) (lf 15033171975)) (node (lf 468396903785332744) (lf 1712209) (lf 140203907735727) (lf 105565196386356))) (node (node (lf 3288604689) (lf 417811) (lf 9150562459341049888920) (lf 16980590828)) (node (lf 101715094462613) (lf 11658630516849915559964) (lf 53332690051105) (lf 3211591)) (node (lf 123705863954589) (lf 44535120437257) (lf 66528037642313) (lf 13087473688)) (node (lf 129205167038635) (lf 8855378520966094717072) (lf 132507191877809) (lf 116560715481146))))) (node (node (node (node (node (lf 286727) (lf 138550948364346) (lf 286727) (lf 286727)) (lf 7315267629) (lf 5704933395) (lf 132507124760752)) (node (lf 10805715081) (lf 1482805) (lf 8255168603) (lf 140204310257855)) (node (lf 7969822186296669536392) (lf 1564735) (lf 53332622934048) (lf 3260747)) (node (lf 106113677893785) (lf 119311039013063) (lf 7449976939) (lf 131951596797976))) (node (node (node (lf 1122439) (lf 16107044931) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 414377900465750036) (lf 2056371)) (node (lf 29139004465171) (lf 106115288703145) (lf 68725987057749) (lf 3326211)) (node (lf 86322065875085) (lf 4362592305) (lf 1013430876934635680) (lf 3252619)) (node (lf 2751766563) (lf 1925315) (lf 8389533805) (lf 17046929436))) (node (node (node (lf 110511187435657) (lf 2080975) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446957) (lf 8191327264458147414166) (lf 2039929)) (node (lf 117108525703317) (lf 4501284809600976371738) (lf 139103322218701) (lf 3227927)) (node (lf 10805829787) (lf 811075) (lf 61029808136231) (lf 12886007872)) (node (lf 6912548903) (lf 14832738445) (lf 1080994218401956012) (lf 11543273516))) (node (node (lf 1302673) (lf 106114751733905) (lf 123709622493337) (lf 17114816747)) (node (lf 86871620378758) (lf 8389091357) (lf 12913153249393756454942) (lf 3244349)) (node (lf 53328528777241) (lf 98530627489893313900199942) (lf 66528037642343) (lf 16644104312)) (node (lf 96768366002312) (lf 62128917192721) (lf 62129856946257) (lf 116560312827956)))) (node (node (node (node (lf 1589382) (lf 116561118134336) (lf 1589382) (lf 1589382)) (lf 130304007577741) (lf 14430150867) (lf 974899)) (node (lf 14027071633) (lf 101167217918100) (lf 14832853147) (lf 1148555360443547838)) (node (lf 10404369013426501156891) (lf 4228341807) (lf 123710025212121) (lf 3244369)) (node (lf 106113677861009) (lf 7969930299079227113608) (lf 7181459499) (lf 94568469331996))) (node (node (node (lf 1122313) (lf 16913031292) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 990910679573217428) (lf 8121147495)) (node (lf 29139004497941) (lf 136901614280873) (lf 68725987057693) (lf 3227913)) (node (lf 990879889489084564) (lf 106115691389089) (lf 7181492323) (lf 3277179)) (node (lf 24741763391493) (lf 6241787981) (lf 68727060930605) (lf 105564391079976))) (node (node (node (lf 900803498022609030) (lf 131955757547606) (lf 900803498022609030) (lf 900803498022609030)) (lf 62126769446929) (lf 123709622509781) (lf 136905708208312)) (node (lf 116558702772373) (lf 1126004372998078618) (lf 121510330736797) (lf 3178785)) (node (lf 14966579355) (lf 1613893) (lf 4353927054535982366758) (lf 13422878792)) (node (lf 88859811084653856798556166) (lf 647239) (lf 62129856929839) (lf 13892943916))) (node (node (lf 1433759) (lf 8855234388183685070992) (lf 136904298930377) (lf 16846119099)) (node (lf 13745439023113) (lf 4362444829) (lf 140202833862871) (lf 3211583)) (node (lf 35736342700049) (lf 8486430125394151096454) (lf 57731273269289) (lf 85772107743256)) (node (lf 1400875) (lf 132506252353741) (lf 508967238281003088) (lf 131953475846196)))) (node (node (node (node (lf 2483200005) (lf 13423370312) (lf 2483200005) (lf 2483200005)) (lf 129754184654988) (lf 1744981) (lf 811091)) (node (lf 3422724115) (lf 4228276263) (lf 9224371956933029675162) (lf 3162371)) (node (lf 119859250970779) (lf 106115691405471) (lf 123710025113761) (lf 3244383)) (node (lf 8264866511433774596240) (lf 972891882211803272) (lf 15906726059) (lf 13087506460))) (node (node (node (lf 22541666230281) (lf 138551887888456) (lf 22541666230281) (lf 22541666230281)) (lf 26941189365801) (lf 1761367) (lf 974951)) (node (lf 46732801155093) (lf 136902151184537) (lf 123709890978005) (lf 3244303)) (node (lf 1302559) (lf 106115624272032) (lf 6644342821) (lf 11274616839)) (node (lf 2751766533) (lf 7315628109) (lf 139104396091627) (lf 13892911144))) (node (node (node (lf 139271) (lf 138554572243056) (lf 139271) (lf 139271)) (lf 132503030849709) (lf 123709622509769) (lf 8389615707)) (node (lf 1677910035) (lf 4362559533) (lf 8265136760400524181660) (lf 3309863)) (node (lf 1318945) (lf 5704884293) (lf 130857387475110) (lf 14228185172)) (node (lf 26940786663461) (lf 1695943) (lf 132507192090855) (lf 138550008840236))) (node (node (lf 2214731785) (lf 3557187603) (lf 9150593986187843240136) (lf 8389501021)) (node (lf 13745371906056) (lf 8389042221) (lf 8265145767599913156766) (lf 3178821)) (node (lf 87045020344130017658339344) (lf 57729259987013) (lf 8121032777) (lf 102264782405656)) (node (lf 10994520702001000833058) (lf 132505178546321) (lf 508966138500743216) (lf 109963645616186)))) (node (node (node (node (lf 73735) (lf 14228676692) (lf 73735) (lf 73735)) (lf 7449485359) (lf 51132995510293) (lf 2056439)) (node (lf 1220629) (lf 64875347197990) (lf 53332555816989) (lf 3252619)) (node (lf 6241361941) (lf 140200551866543) (lf 8302034753247350751392) (lf 3211631)) (node (lf 6644097059) (lf 1679555) (lf 68727060930667) (lf 117658213859356))) (node (node (node (lf 79790579942186610048679940) (lf 15435874383) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 35737416605737) (lf 531476438915366934) (lf 16712130775)) (node (lf 46732801122309) (lf 1116994424494424216) (lf 121510733455517) (lf 3178773)) (node (lf 6375612447) (lf 1597507) (lf 57181181870116) (lf 12080021511)) (node (lf 1368103) (lf 14027432077) (lf 139104396091565) (lf 138549740404776))) (node (node (lf 647199) (lf 106114751766697) (lf 119311441666201) (lf 17114833147)) (node (lf 5838659603) (lf 3959857181) (lf 1826911) (lf 3211569)) (node (lf 53328528793625) (lf 112163609419970) (lf 7584161895) (lf 15033491552)) (node (lf 468400752277372936) (lf 53331750395977) (lf 140203773485287) (lf 12080144436))) (node (node (lf 5436088337) (lf 3959840803) (lf 9150593986187843141784) (lf 16980590812)) (node (lf 119309428007061) (lf 11658900736126495391788) (lf 53332689952801) (lf 3227975)) (node (lf 106113677910169) (lf 468418346611163204) (lf 66528037642281) (lf 109961363914776)) (node (lf 128654538801323) (lf 8855446076609906966672) (lf 132507124990160) (lf 117660227125306))))) (node (node (node (node (node (lf 286739) (lf 17047175226) (lf 286739) (lf 286739)) (lf 7315234853) (lf 6107619411) (lf 132506990543024)) (node (lf 11879456905) (lf 3557072917) (lf 14967087323) (lf 140203773386943)) (node (lf 7969822190145161576584) (lf 4362592315) (lf 436900847076114464) (lf 3342667)) (node (lf 123705863938201) (lf 114912455614601) (lf 7449960547) (lf 136349643374616))) (node (node (node (lf 1237127) (lf 16107724912) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 50583239688212) (lf 1728691)) (node (lf 46731190509587) (lf 106115288703129) (lf 53332555767837) (lf 3350935)) (node (lf 121506572230805) (lf 4362592289) (lf 843875) (lf 3187075)) (node (lf 3020202019) (lf 1925339) (lf 7584194637) (lf 94569274638376))) (node (node (node (lf 110512261177481) (lf 136353669906516) (lf 110512261177481) (lf 110512261177481)) (lf 35737416572945) (lf 9076770979996205891734) (lf 16712122584)) (node (lf 117110136316053) (lf 105015911211163) (lf 123709890863261) (lf 3277079)) (node (lf 12819112095) (lf 1614019) (lf 4353927054535982596166) (lf 1597447)) (node (lf 3154436131) (lf 15906480269) (lf 1135037413930401964) (lf 13087637548))) (node (node (lf 1433745) (lf 132504104607913) (lf 136903762026697) (lf 17114816731)) (node (lf 117658348609670) (lf 4362510381) (lf 12913148743045081579550) (lf 3277117)) (node (lf 35736342732817) (lf 98531217785703672605851654) (lf 62129454243881) (lf 16912449543)) (node (lf 101166412513416) (lf 101553310987325458780586000) (lf 62129856946225) (lf 117659824472116)))) (node (node (node (node (lf 1409359877) (lf 117660629778496) (lf 1409359877) (lf 1409359877)) (lf 96768634470540) (lf 14698586323) (lf 1007715)) (node (lf 14027202705) (lf 101167217918100) (lf 14967070875) (lf 1148555359906676926)) (node (lf 102815008792731) (lf 4228341791) (lf 123710025212113) (lf 3342673)) (node (lf 123705863905425) (lf 936859236700815496) (lf 4501501009324950700074) (lf 98966515908636))) (node (node (node (lf 22541666164741) (lf 2080963) (lf 22541666164741) (lf 22541666164741)) (lf 16040452263) (lf 972894631594852500) (lf 8121147479)) (node (lf 46731190542357) (lf 136901614280857) (lf 68725718556749) (lf 3326217)) (node (lf 990879889489084556) (lf 106115288670369) (lf 6913024035) (lf 10201653272)) (node (lf 3020234789) (lf 7315529805) (lf 8389501005) (lf 11274838056))) (node (node (node (lf 95118293082253) (lf 136353804124246) (lf 95118293082253) (lf 95118293082253)) (lf 91880723694654925561987088) (lf 119311441764553) (lf 16711876792)) (node (lf 116560313385109) (lf 1126004372998013082) (lf 139103053717661) (lf 3211553)) (node (lf 12819095703) (lf 46734412161093) (lf 131407143297191) (lf 1105999)) (node (lf 95668787273862) (lf 778319) (lf 62129856897071) (lf 117659287601196))) (node (node (lf 1695903) (lf 1466419) (lf 123709622395033) (lf 2072701)) (node (lf 18143619768329) (lf 8389140525) (lf 140202833862815) (lf 3244351)) (node (lf 53328528744465) (lf 8486466157489704943750) (lf 8121098345) (lf 92369177608216)) (node (lf 32438613270563) (lf 123709085556881) (lf 508967238281003056) (lf 138550545711156)))) (node (node (node (node (lf 4630683653) (lf 1597519) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 51132995625029) (lf 811059)) (node (lf 5570207763) (lf 4228276247) (lf 1810525) (lf 3195139)) (node (lf 1286173) (lf 140200686117051) (lf 123709890961617) (lf 3277151)) (node (lf 8265006124671624773776) (lf 876621) (lf 16040943787) (lf 109961632350236))) (node (node (node (lf 40133852274697) (lf 14228774996) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622125) (lf 52232641470535) (lf 974935)) (node (lf 29139004465157) (lf 136901614182553) (lf 139103322218715) (lf 3260687)) (node (lf 2214846491) (lf 106115624206496) (lf 7315431461) (lf 11275395112)) (node (lf 3557138469) (lf 14027432133) (lf 132507057873069) (lf 116559507521576))) (node (node (node (lf 385041) (lf 138555109113976) (lf 385041) (lf 385041)) (lf 106114751783081) (lf 136904298930391) (lf 8389615675)) (node (lf 2080579607) (lf 4362559517) (lf 9298167940976811344028) (lf 3195179)) (node (lf 18144022470681) (lf 5704818693) (lf 135255433986214) (lf 14362001415)) (node (lf 26940786647049) (lf 1827023) (lf 140203907735787) (lf 17047060524))) (node (node (lf 3288473609) (lf 483379) (lf 8265118743802991411352) (lf 68727664902236)) (node (lf 17593863946248) (lf 8389042205) (lf 9371954918371161129118) (lf 3227973)) (node (lf 87046201075363972919820304) (lf 40136939708425) (lf 8121032745) (lf 105563317338136)) (node (lf 10994736881380318609451) (lf 132506252353681) (lf 132507192107217) (lf 12482895930)))) (node (node (node (node (lf 188423) (lf 14362894422) (lf 188423) (lf 188423)) (lf 4228243495) (lf 50583239802948) (lf 2023635)) (node (lf 15944596496403) (lf 64875347197974) (lf 68725718605909) (lf 3260675)) (node (lf 88521223397525) (lf 140200551866527) (lf 1013431976714764448) (lf 3244399)) (node (lf 3615787041520735256611) (lf 1794253) (lf 8389501035) (lf 126454307012636))) (node (node (node (lf 79791760533807327459983364) (lf 15436734566) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26941055115281) (lf 531472590289027094) (lf 17114783975)) (node (lf 83417800140907063963435012) (lf 1116998273120665752) (lf 139103053766813) (lf 3227925)) (node (lf 4228112407) (lf 565315) (lf 59380607778852) (lf 12080701492)) (node (lf 25841275035683) (lf 15906480325) (lf 132507057627309) (lf 98967589650476))) (node (node (lf 647215) (lf 106114751766673) (lf 136903762043033) (lf 16980599019)) (node (lf 5838725143) (lf 8389091381) (lf 53332690034775) (lf 3309873)) (node (lf 53330676293663) (lf 116561924366530) (lf 8121032807) (lf 15436144742)) (node (lf 468400752277356552) (lf 62128917192781) (lf 140203773452463) (lf 13087703092))) (node (node (lf 5436219409) (lf 3959840787) (lf 9150593986187708924056) (lf 139105000063196)) (node (lf 119309428072601) (lf 11658900736126495391772) (lf 53332555735073) (lf 3342663)) (node (lf 123705863954585) (lf 468414498119122952) (lf 62129453998121) (lf 13892780056)) (node (lf 128655344124075) (lf 1728595) (lf 132507124990128) (lf 123157785346106))))) (node (node (node (node (node (lf 548899) (lf 13087801408) (lf 548899) (lf 548899)) (lf 97318390292621) (lf 5839151123) (lf 974947)) (node (lf 14026940553) (lf 29140413874196) (lf 14832853203) (lf 1148555360443678942)) (node (lf 7969822190145161560200) (lf 4362592303) (lf 53332622835744) (lf 3178833)) (node (lf 106113677893777) (lf 114912455598217) (lf 8255299691) (lf 138548666662936))) (node (node (node (lf 1368199) (lf 16644595832) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 121510599237781) (lf 137455463973042)) (node (lf 46732801122323) (lf 136902151184565) (lf 68725987057741) (lf 3178761)) (node (lf 121506572181645) (lf 35738289045536) (lf 876643) (lf 3219847)) (node (lf 3557072931) (lf 1053962173398220994) (lf 7584194605) (lf 98967321215016))) (node (node (node (lf 110512261243017) (lf 138552693194836) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 9076798002144061472918) (lf 16712122552)) (node (lf 117110136348821) (lf 855786745484361882) (lf 139103322218653) (lf 3326231)) (node (lf 14966595743) (lf 1630403) (lf 4353927054535982596134) (lf 1105987)) (node (lf 6912532515) (lf 1695823) (lf 1957999) (lf 109962706092076))) (node (node (lf 1302663) (lf 132503030800529) (lf 119311307448473) (lf 17114816699)) (node (lf 1253401) (lf 4362510365) (lf 123710025195735) (lf 3309885)) (node (lf 53328528777233) (lf 127008023060679) (lf 66527500755017) (lf 16912539772)) (node (lf 828759099802173576) (lf 101553901283135817486237712) (lf 62129856716849) (lf 123157382692916)))) (node (node (node (node (lf 2483101701) (lf 136352327729216) (lf 2483101701) (lf 2483101701)) (lf 129754184655018) (lf 14698602707) (lf 1007699)) (node (lf 7674638256168252833928) (lf 12148162708) (lf 14698569883) (lf 1148553160883421374)) (node (lf 120409073885339) (lf 11732417495893935505438) (lf 123710025212065) (lf 3227987)) (node (lf 123708011454617) (lf 972888033719779464) (lf 16040960235) (lf 102265050841116))) (node (node (node (lf 40133852209157) (lf 13422420040) (lf 40133852209157) (lf 40133852209157)) (lf 16040583343) (lf 990909030104334484) (lf 991351)) (node (lf 29138736029701) (lf 106115288604825) (lf 51132995575837) (lf 3162383)) (node (lf 990878240020267148) (lf 869299194036617376) (lf 7181459491) (lf 10469212167)) (node (lf 29139809902597) (lf 6241755205) (lf 8389500973) (lf 13087604776))) (node (node (node (lf 112711552966797) (lf 138552827412566) (lf 112711552966797) (lf 112711552966797)) (lf 91882494649641645491191824) (lf 136903762043093) (lf 2056315)) (node (lf 1237015) (lf 1126002723126591642) (lf 139103053652125) (lf 3277089)) (node (lf 14966579351) (lf 5704851525) (lf 135255904018630) (lf 1695879)) (node (lf 126455515504774) (lf 909391) (lf 13503521126143666798638) (lf 123156845821996))) (node (node (lf 927837191354318982) (lf 434227) (lf 136904298930329) (lf 68727732019293)) (node (lf 18143619751945) (lf 8389140509) (lf 140202699612375) (lf 3277119)) (node (lf 53330676293657) (lf 1646665) (lf 7584161865) (lf 94568200896536)) (node (lf 32438747488291) (lf 132506252353737) (lf 4169459615997977296944) (lf 12482797626)))) (node (node (node (node (lf 4630814725) (lf 1695939) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 51132995624981) (lf 679987)) (node (lf 5570224147) (lf 4228177943) (lf 53332555817045) (lf 3219847)) (node (lf 2214830101) (lf 140200686117039) (lf 123709890961569) (lf 3318163)) (node (lf 8265006124671624741008) (lf 12175328519692063703106) (lf 1941613) (lf 10469629980))) (node (node (node (lf 40134926016521) (lf 14362992726) (lf 40134926016521) (lf 40134926016521)) (lf 62125695688745) (lf 52232641372183) (lf 17114800375)) (node (lf 46731190509573) (lf 864792845361676440) (lf 123709890977949) (lf 3293455)) (node (lf 2214846487) (lf 869299194036617376) (lf 59380608024644) (lf 11543085063)) (node (lf 3020201989) (lf 14832771277) (lf 139104127639725) (lf 117659019165736))) (node (node (lf 647185) (lf 132503030849705) (lf 123709622509721) (lf 8255135803)) (node (lf 5838675991) (lf 8389140539) (lf 9298154428528259072156) (lf 3309867)) (node (lf 53328528793629) (lf 97926090784102505085681668) (lf 1108016365720617126) (lf 14362402902)) (node (lf 468400752277372964) (lf 1958095) (lf 140203907735783) (lf 102266661453876))) (node (node (lf 5435957257) (lf 417827) (lf 9150593986187843240088) (lf 139105000063196)) (node (lf 17593863929864) (lf 8388976669) (lf 1843297) (lf 3293509)) (node (lf 106113677910173) (lf 44535120453641) (lf 7047028777) (lf 10201096216)) (node (lf 102816082665643) (lf 8265082710607389065360) (lf 132507192107185) (lf 13893058618)))) (node (node (node (node (lf 319495) (lf 15033983072) (lf 319495) (lf 319495)) (lf 7449468967) (lf 50583239802900) (lf 2023603)) (node (lf 29138736029715) (lf 64874541793302) (lf 51133398294557) (lf 3285391)) (node (lf 88521223397517) (lf 864796144299262110) (lf 1013431976714698912) (lf 3285391)) (node (lf 24741763391523) (lf 1794255) (lf 7315742765) (lf 131951865233436))) (node (node (node (lf 79791760605864921497911300) (lf 16107044943) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62125695672361) (lf 531476438915268630) (lf 17114783959)) (node (lf 83418980840616371454885892) (lf 1531963) (lf 139103322218709) (lf 3277077)) (node (lf 6375596055) (lf 581699) (lf 1892455) (lf 12482723847)) (node (lf 2751782947) (lf 13758931085) (lf 139104127393965) (lf 102266124582956))) (node (node (lf 9961593105864873607174) (lf 132504104607917) (lf 123709622493385) (lf 16980599003)) (node (lf 84023517438318590189256710) (lf 3959791645) (lf 53332690034719) (lf 3326257)) (node (lf 18143888220177) (lf 1630279) (lf 7047274569) (lf 16107044871)) (node (lf 828759099802173576) (lf 62128917192777) (lf 8855513644349823500462) (lf 109963242962996))) (node (node (lf 10805715085) (lf 12550840499) (lf 1794139) (lf 16980476124)) (node (lf 6789122479188201341064) (lf 11658900736126495326236) (lf 53332622934096) (lf 3195211)) (node (lf 123708011454623) (lf 468418346611163144) (lf 66527500509225) (lf 116558433779736)) (node (lf 1417261) (lf 5839167571) (lf 1085498367919390896) (lf 126456320278586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12a61ee84a90a11 0x215e21d86170539 0x216606e84e10612 0x216e0e485cd0a8d) (w 0x217631a80d70879 0x1a5c34a81bf0011 0x107242fc6b10d2f 0x62419a4861869e)) (q (w 0x198c33283a690c7 0x1abc39286d890cb 0x219e06e829c8db3 0x1a8e00486a50d45) (w 0xe5c34c87230e01 0x26c14748698012 0x18c032831e90d7 0x21be207844890db))) (q (q (w 0x1a66004869b0d31 0x17c34a87270d61 0x204c005469b8012 0xaac32348138e96) (w 0x21ce062828c90e3 0x192243ac3f50a3d 0x18dc323487788d2 0x21ee153864690f3)) (q (w 0x78243ec2b10c8d 0x644037487f8376 0x134047488182fe 0x221625585029107) (w 0x1a9602f86a50d71 0x31435cc2a90521 0x22260268212910f 0x18cc2a38615053d)))) (q (q (q (w 0x2236063828e9117 0xfc35787250d4d 0xacc323488f80be 0x224e20584409123) (w 0x225626284b7074d 0x19f244bc5970cf1 0x5240714899899a 0x227633086269137)) (q (w 0x227e25281690a05 0x191a450c40b0889 0x196c33c48a38c72 0x229e266867a914b) (w 0x1912454c4c10855 0x1c9c37f48ab8c72 0x22b602f83970d62 0x4422e6c5cd0b92))) (q (q (w 0xa8c0f248af8296 0xa9415487aa9163 0x11b40c781048f57 0x1fc43a0800a9167) (w 0x1d4c41a806e916b 0xad4157880e906b 0x22de238864c901f 0xa9445cc27f0511)) (q (w 0x22f615188b89177 0x1ebe3d787350015 0x77a45fc2a91171 0x1b52460c2af04b6) (w 0x96c0f146d58e4e 0x96c15181de9187 0x231e159864c918b 0x209e3b188270015))))) (q (q (q (q (w 0x20963b088250015 0x1092364c7270d91 0xd9c2aa48c9894a 0x1d0c403800a9197) (w 0x23361ff8420900f 0xd72467c18f0201 0xed61c8838f076a 0x19e2468c40d0855)) (q (w 0xb7c40148d38b76 0xb2a46bc2f711ab 0x1f1400548d9862a 0x95403748db8e72) (w 0x237e01381e491bb 0xe3a189c31300dd 0x2c470c345068e 0x14942ae853a91c7))) (q (q (w 0x239e137828691cb 0x2a474c6610595 0xb2a475c72d0ef2 0x18ec1b648ed8c36) (w 0x1f7400548ef8c72 0x23c632d86768fbb 0x17fa479c5d70d11 0x16ec33f45ff8b2e)) (q (w 0x23de31b864491eb 0x2a113c22700dd 0xc6403747538ea6 0xb443df48f9862e) (w 0x1cc400548fb85ca 0x23fe263867a91fb 0x23f23eec73d0fb9 0x206c3a947938f26)))) (q (q (q (w 0x1d6c40f800a8ea7 0xa2240fc1851037 0x30c08048fd8556 0x240e15a88b69203) (w 0x89a482c2e70fb9 0x89e16582cf028a 0x89a482c9050f25 0xc4418941438286)) (q (w 0xc4e3f8800a844f 0x1092483c1850201 0x18fc34549098946 0x205c005490b89d6) (w 0xc6c18e806e902f 0x243e1698802921b 0xe5a488c4ed0d15 0x32c14746ff8dfe))) (q (q (w 0x24561b384489227 0x241a115c22b03cd 0x63c19c491788da 0xdf403b837a9233) (w 0x246e1ff843a86fb 0x24760a5848d09e9 0x247e2c185850a6d 0x248612583e30be5)) (q (w 0x1ba491c5250a71 0x1ba044c0890446 0x23ca111c26904b2 0x11c0f448f38cb6) (w 0x249e13282af124b 0x1ba494c3670a9d 0x13ac1b4425784ae 0x24b6206842e9257)))))) (q (q (q (q (q (w 0x24be35a871f0ddd 0x7e40a585df0d19 0x187c31e82c90596 0xabc19b49318cce) (w 0x24d624581109267 0x762496c4b91259 0x75a49bc1c30ad6 0xa7a49cc5610386)) (q (w 0xa6a49dc01d003e 0x232a49ec6330386 0x183429c48cb8c82 0x250601c80f2927f) (w 0x250e41687690015 0x25160e0830b0535 0x1c0a4a3c04f0425 0x77234fc3970d3e))) (q (q (w 0xf1409847038356 0xcba4a4c1830cfe 0x196c4a1494b8462 0x253e0598420929b) (w 0x4aa4a8c04f0261 0xe407b49538226 0x255e235864492ab 0x10924acc16312a9)) (q (w 0xd3c466495b869e 0x257e22c864492bb 0x14ec4b0c6130841 0x2596238864492c7) (w 0x2e44b3c4a512b5 0x192e22e864a92d3 0x5bc078496b856a 0xd3c2b7853c92db)))) (q (q (q (w 0x25c627c80f092df 0xe5a4b9c5250a6d 0xf7c28447018e02 0x25de1ff841e92eb) (w 0x1aba4bcc61b0c8d 0x25ee02f87070e4a 0xa2a4bec14b0225 0x11a4322497f818e)) (q (w 0x260e29285449303 0x17a358c6b100bd 0x1ba126c24d0db2 0x152236cc25d04a2) (w 0x18d414e498586c2 0x136c224498781ae 0xa1c30b841e9313 0x26361ef83809317))) (q (q (w 0x239a4b9c34f12e5 0x34c34d498f8362 0x183c20f499181aa 0x2656235864c9327) (w 0x21a24cbc4a3083d 0xe3a4ccc52b0a5a 0x2cc07b499b808e 0xa34312842c933b)) (q (w 0x267e312828e851b 0x10aa4d0c3e106fd 0x9bc14f49a3899a 0x269e13f828e934b) (w 0xa421cbc705072d 0x102c23d47058546 0xcc24d4c42f0862 0xaac14849ab84b6))))) (q (q (q (q (w 0x19de2dc8676935b 0x26be31e85d70a9d 0x26c633a8285127d 0x1aaa4d9c4a3132e) (w 0x2e40b946ab8e46 0x1c8c37a49b58166 0x1c9434980088deb 0x1340c081308d27)) (q (w 0x101426e8438936f 0x26ee2ca81fa9373 0x13524dec74100dd 0x153a26ac4d9073a) (w 0x17642fe44d98c7a 0x27061ef85f2937f 0x134240ec81d0015 0x10f24e1c39b0742))) (q (q (w 0x11c0f249c587fe 0x2726307841c938f 0x272e1eb83d10c05 0x1a324e6c0b912ed) (w 0x2372347c68f0c36 0xf5434748dd84c6 0x15fc3a549cf87ae 0x13b434749d18e6a)) (q (w 0xe224e9c22311f2 0x24a24eac345068e 0x63c26a49298c82 0x163c1d349d78306) (w 0x276630186050782 0x2a410c8210015 0x106429d49db9386 0x14c430c44198c26)))) (q (q (q (w 0x26cc20e867113bb 0x19d2338c2850832 0x109420f85350c1e 0x9bc33889b391ce) (w 0xffc20e46718c5e 0x2786059841e93bf 0x94419a49e387fe 0xce24f2c8f900de)) (q (w 0x176434749e7855e 0x143c0c8888111f2 0x17542da860093d3 0x27b612f89ca93d7) (w 0x27be3e587c513b1 0x17544f7826913a5 0x1ce43e284b7112a 0x180a4e9c3ef0f96))) (q (q (w 0x245c39649ef8bae 0x245e01280230e62 0x27c63f888950f1d 0x27c44f9c3150669) (w 0x2e4059891713d2 0xfbc12f89eb0136 0x27b424a82dd1366 0x1e2e17a878a93d3)) (q (w 0x274e3ea89e913a6 0x135c1d0c3a10015 0x644022808f009a 0xe4a4f4c3c100c2) (w 0x78a1c9c9d506ba 0xd1c014836d0a9a 0xd141ae436d8c06 0xd741b6838c86bb))))))) (q (q (q (q (q (q (w 0xf04209839308a6 0x97c4f683ef0c0a 0xcd411389f086bb 0xdb628b82f505ba) (w 0xbd416e82cd13e1 0x1484440822f0452 0x2764244848b090a 0xfbc301836d13aa)) (q (w 0x16d44f4835d0046 0x27b412f83ef0c0a 0x135a1aec66d0826 0xdb604783c3009a) (w 0x20121c9c9d513b1 0xe4a28bc769044e 0x275c2368521090a 0x153612f83ef0cda))) (q (q (w 0xce2302c1910671 0x89c3c7488184be 0xb7419889d58e62 0x1814440818905ea) (w 0x97c32182830576 0x274c4f6835d0a9a 0xfcc441435d8826 0xc543a088f88a9b)) (q (w 0xe7c26846058a2e 0x122c16548838732 0x104c4ed44898912 0x181419a49d38cda) (w 0x97c2a6888305ba 0x104c1ae84d513ae 0x9bc49e46058cda 0xb743d487ff13b3)))) (q (q (q (w 0x27ae39c89d293d3 0xf0e09483c300a1 0x18161ae860513d5 0x274a4f5c2dd1009) (w 0xd7430289ed8046 0xa6c0dd81e28c0b 0x27d6181862f04de 0x153612f81870a99)) (q (w 0x27aa4fbc02703c5 0x27e611389eb91f2 0x1cd44fdc0b3131d 0x27d44fc89fd8e5a) (w 0x165c33a49f584be 0x107c307821313ff 0x49e24a809b024e 0xb1e1668623058d))) (q (q (w 0xb3612f89f713a5 0x27d416682bb0661 0x190c141825f0a9a 0x19b4209888309aa) (w 0x26ca166c35d0c0a 0xcba2a6c76f0166 0x61c02289b38576 0x15344f682cc93eb)) (q (w 0xb3624a835d0c0a 0x134424581270251 0x1341aec08f076e 0x13544eb825d0086) (w 0xfea302c66d0826 0xf0410943fb876e 0x27b6094848b09a2 0x17a35ac71f0d69))))) (q (q (q (q (w 0x924497c30f125e 0xa7c0ed813d046e 0x24ec4f487ff0386 0xb743fa87a904de) (w 0x1ffe1a5838c8feb 0x40422d875713be 0x940118029024e 0x13544eb849513a6)) (q (w 0x104c441860507f6 0xbcc40382cd0cda 0x1cd42bd86708c0b 0x274c500c75b0ec2) (w 0xb34302825b092a 0x2a302c80705e6 0x104c4e182f30e72 0xac0804a038cda))) (q (q (w 0x1814501402b819e 0x13409389ec8c0b 0x104c26a818704ba 0x23e440249ed8cda) (w 0x1da2501c2dd0e82 0x280c1138a05862a 0x19b4209888313da 0x1344fa835c93db)) (q (w 0x190c141818704ba 0xd76336841309aa 0x274c4fac02313ed 0x190c141832f0576) (w 0x280400549f793da 0x104c4e189f704b6 0x28024fbc4950cda 0x27d624a89d313ea)))) (q (q (q (w 0x96c1288a0100dd 0xd744fb817713ea 0x220c26a849513da 0x18142a6866d0826) (w 0xbcc40382cd092a 0xdb4242852086bb 0x11b44eb83f10086 0xf541e885208a9b)) (q (w 0x181447c85168c0b 0x104c2a6846d13ae 0x135a4f6c2dd0cda 0x245a1ccc399073e) (w 0xbd407389ed024e 0xe7c1cc89d4873f 0x104c2a682dd05ea 0xbd43c943998cda))) (q (q (w 0x110c30e8446873f 0xe661cc88628887 0x225409281f9058d 0xbd43d14447922e) (w 0xbd416e878e89af 0xe661cc839e8a9b 0xe7e01280231165 0xca41cf860513f1)) (q (w 0x11b4336841313ae 0x22ce2d18674873f 0x111a416c82d0015 0x2442223c1150e92) (w 0x20b4488c6671262 0xe7c073844700de 0xb341cc825104ba 0x70c465883c888f)))))) (q (q (q (q (q (w 0x110c067829f0376 0x17c241ec3d307aa 0x148434683d90b8e 0x1bc402866309da) (w 0x20043d487410af6 0x104c4eb82dd13e2 0xe7c223846d0cda 0x9741288231022a)) (q (w 0x11b41cc825b0c0a 0xb34336841313ae 0x1bc48884d6888f 0x94417a8731073e) (w 0x11b41cc860504ba 0xb34336841313ae 0x236c223854d088e 0xfc4022836c8733))) (q (q (w 0xdb4113886286db 0xe221cfc4b70312 0xffc1a5883708a6 0x1df4059841f084a) (w 0x1fea223c3d107a6 0x27ac43144d7930e 0x19b41b68447073e 0x62425b84950826)) (q (w 0xb16162820c86db 0x20f441b439f8252 0x9bc3be87b313c6 0xdb415d8338888f) (w 0xdb60c486430506 0x107c107860f13fd 0xb743a0860583f2 0x1d3c39688950166)))) (q (q (q (w 0xdb624a836d0e92 0xb1c10380cd0251 0x6240378227021a 0x20da346c25d04a2) (w 0x111c059845312ee 0x27ac19944478efa 0x62420982830d1a 0x125412d844704ba)) (q (w 0xdb412d82bb13fa 0x22ca1b6c6430506 0x2cc223c41f0c1e 0xbd43b5879f0f67) (w 0x1dba1b6c49506da 0x18bc1b687d10f66 0x201c166835d0732 0x276a166c2f3092a))) (q (q (w 0xd76209866d0e86 0xdb635787250d95 0x11220b9c05f02e6 0x121424483998c3e) (w 0xf044a34489890e 0x1da418a848909a2 0x8c014810108e6 0x190c09389d3004a)) (q (w 0x19b420989d709aa 0x13d2244c35d059a 0x110c22284850c7e 0x265c1fe83ff0eae) (w 0x19c3ad872d0166 0x11f44e980250052 0x104c44186430912 0x402244c2cd0cda))))) (q (q (q (q (w 0x1d5c23989770136 0x8c01286430826 0x1ece320855889ab 0x1da4333863f0d21) (w 0x1ecc3ae893d0606 0x17c426d85c709aa 0x1cd413783df09fe 0x1d6c3a5876113a2)) (q (w 0x275c4e980270052 0x8c424a84130cda 0x110a26ac25b04be 0x13fc3d9c75709b6) (w 0x1d8405983df12ee 0xa43ad874b0e5a 0x135423e800b004a 0x1254321848904be))) (q (q (w 0xd7433684131386 0x15cc338435d859a 0x13fc1b884388913 0xdb61b6805e89ab) (w 0xb743f984890ff9 0xd761ae8495059a 0x1a22338c1bb0aa1 0xb1c165861f1376)) (q (w 0xc5412c8223021a 0x12243e342598cce 0xbcc24a835d0f9e 0x106420e435d859a) (w 0x89c026839e8913 0x49c421825f066a 0x275c12f8335062a 0xbd43d1866d0826)))) (q (q (q (w 0x275c12f8335062a 0xc543b4866d0826 0x104c4eb825f066a 0x27cc41641278cda) (w 0xe7e336841313ae 0x3743d1c85f00bd 0xdc1ba81c1087a 0x29c14281dd03ae)) (q (w 0xffc4ef897706a2 0xd46317826f1276 0x273c18a891113c9 0x94412e882d062a) (w 0x19b420989d7073e 0x10044344127824e 0x107c0d781a10806 0x142c345439f9316))) (q (q (w 0xb24092861f0202 0x19a43b48315058e 0x8c398889503f2 0x49c01287490e9e) (w 0xbd4336841313ae 0x1cc616e8805024f 0x176c343892b0ab1 0xa6c4f481bb0c7a)) (q (w 0x1cc443288630606 0x104c4eb8339055e 0x27c43a0826f0cda 0xb743f882f50fee) (w 0x18bc093854d098a 0x17c41bc89de8e63 0x18f42e387fb0fea 0x13b4345868f0c7e)))))))) (q (q (q (q (q (q (q (w 0x15e4402886511f2 0x94412e880100de 0x1cc4118825f04b6 0x1fdc3a087f1098a) (w 0xd7416681270a9a 0x125431782dd100e 0x256a093c2cd1026 0x2c3bc87318166)) (q (w 0x2cc3024741892a 0x1d043a4872d112a 0xd341cf4605892a 0x22540598581084a) (w 0x1d243a687470e5a 0x181412d868d0e6a 0x24ec24a84130506 0x1df21a6c62f04de))) (q (q (w 0x204c24a834d0e62 0xb743988772869b 0xb743f9439f892a 0x1e521a6c34d073e) (w 0xd3417a876b0e62 0x49c166835d100e 0xc544a14127892a 0xe7e08882ca869b)) (q (w 0x1f5412cc25913e5 0x1f443e581890e72 0xbcc09387c106ba 0x181416e87be8c0b) (w 0x1e92302c2f3024e 0x2cc3b782af06a2 0x8c448587cd12ee 0x1f0c18a83350666)))) (q (q (q (w 0x1f5416e87bf0f92 0xb743df86690af2 0x12540c488950c0a 0x1f2c3e287c106ba) (w 0xb3417981270f8e 0x49e17981270f16 0x1dca166c5d70aad 0x6c43b6435185ba)) (q (w 0x155e3fb89bc86bb 0xb1602682c50259 0x1ba302c6690591 0x1a3a129c26104a6) (w 0x17e6276851f0bf2 0x89a346c615050d 0xd3c29e42c5858a 0x19d23a0c5750e63))) (q (q (w 0x136c348476f8946 0x1df62e385468ef3 0x239a189c2dd0625 0xb743d4478b8136) (w 0x49c16283348f7f 0x1a5400442c5900e 0xb1616283128d2b 0xb12189c0d7053d)) (q (w 0x100c30c42c5902e 0x1ad635a805e8f83 0x10ea3e2c3671335 0x1e4a3e3c3ff01ae) (w 0x1472162c2f5058a 0x14942a347cb89d6 0x1f46012889a8f9b 0x26ea3eac3d51239))))) (q (q (q (q (w 0xd1c1b547f18452 0xda61a3836886d7 0xd6a279c3d509e5 0xd24208435b868a) (w 0xf561ea84f48823 0x7320e7c027039d 0xf5c2ef41cd804e 0x38e01280e289eb)) (q (w 0xfda072c02501c9 0xf441fc43f787a2 0x12e011804a87f3 0x23ba024c0230091) (w 0xf5c04445df868e 0xf5e15889788113 0x37a1e8c3d107f5 0xf241f240df803a))) (q (q (w 0xd8e010836287cb 0xea1b2c02106c9 0x6c01e403b8036 0xfe00d803e807b) (w 0x138a1abc33d06ad 0xf3427243fb879a 0x13961e785d089c7 0x173a1f3c3c907cd)) (q (w 0xd0420445cf879e 0x72e00f81ca8813 0x27ca2e8c55d1245 0x18cc42d47f584be) (w 0x201615988b68fef 0x223a416c4cf1291 0x23841da48378036 0x1b60368142876b)))) (q (q (q (w 0x21620a1c3431331 0x744c8483d8c6a 0xe4e4e583929087 0x2212cc7f504b1) (w 0x1a84004469d8d3a 0x1a86359805e8013 0x17a357c6af00bd 0x1c3c204405f8d6e)) (q (w 0x1ace39486588813 0x1aba32cc72b0cb1 0x1c9c37046af8e4a 0x1a5639386948d6f) (w 0x1bea370c7270dfd 0x1c8c35e46fb8e46 0x1b0e39186c28d7b 0x1a72204c7230811))) (q (q (w 0x1c5c37b469d8e3e 0x2638b80088def 0x1ab202fc71700bd 0x1bc436346ad8de2) (w 0x1b7e37886de8d8f 0x2a374c6f10dd1 0xe6c0054345868a 0xd261a4800a8737)) (q (w 0x2a1d1c3a30015 0xd1c005433b8676 0x1bc63a2800a868f 0x2a37fc8150015) (w 0x1d241d3400b9056 0xd8e19f8362874f 0xd8a1b2c33f06c9 0xf2c1b243638796)))))) (q (q (q (q (q (w 0x1c3e3a7881686cb 0xda21b5c3d306d5 0xf4c2ef436987a6 0xcee3a3833a87a7) (w 0x1bc21a3c029068d 0x1d3437f45df8032 0xe9e3a783a68de3 0x207237fc75d1041)) (q (w 0x1d9c00547178eae 0x1c7e31a87c68017 0x1ba036c06700d9 0xd1421747238e1e) (w 0xa6a393c6250e4b 0x9bc14e472984de 0x1d16312842e8e57 0x41c07f845101c9))) (q (q (w 0x1bc08682c68e93 0x14a430c474f844e 0x205630f88ec8feb 0x1d3e128825d0e9d) (w 0xb2240bc66711b1 0x19ac249481d8cce 0x20ae12f83349043 0x1a6a42cc25b1265)) (q (w 0x1c6242dc33b0de2 0x1884215485f8d4a 0x3960a480e490c7 0x5260df819f03b1) (w 0x210a432c1ad1271 0x136c3454883837e 0x223e4c3871f0606 0x220a44ac4db0a05)))) (q (q (q (w 0xb543c948838382 0xb54401489b916a 0xb4c3eb48b38f42 0x15543ae48b78f7a) (w 0x2386089812c91b3 0x19ea476c51f1035 0x91c19348ef929a 0x24761ee88ac9223)) (q (w 0x206c0b789111049 0x24c6477800a9257 0x1912499c2d11169 0x26c148494988aa) (w 0x1ade35b86b092f3 0x19ec4c8c623051d 0x266e201841e9333 0x26ee20180d30131))) (q (q (w 0x3dc07880331085 0xe42be81dc937b 0xcc0b680f69387 0x273e32f867a9397) (w 0x258a4a4c63b1291 0xa1a4e9c577069e 0x14942a449d58166 0x275e31981c30ac2)) (q (w 0x276e35086fb06c9 0x189a4f2c1690a11 0x171c2f649e98692 0x125c250839693d7) (w 0x27c61a7853a93db 0x21a24f9c5a70a79 0x7324fac0a70176 0x206a116c54f045a))))) (q (q (q (q (w 0x129420f49f782de 0x18ec4af49f9815a 0x27f60d6853892bf 0x3ca4ffc6a30e19) (w 0x2092500c01d0036 0x19c40eb4a038b76 0x281e20786268ce3 0x28262008497083d)) (q (w 0x282e2cc85270a71 0x1b82506c5a50e01 0x283e505853d06a6 0x284630c85330841) (w 0x68c29484190c31 0xd0c30c4a1384f6 0xdb40ba4a158682 0x56409f80f086db))) (q (q (w 0xd0419e8420942f 0x46608c841e9433 0xebe20f83af0841 0xf342834a1b8dc2) (w 0x9ec3fa4a1d8792 0x287e1cb86a30feb 0x8840eb85350bd9 0x2872510c237043a)) (q (w 0x1c842724a2382de 0xeac1d48424944b 0xf241e785f0944f 0x28ae15e82909453) (w 0x28b600e801b01e9 0x2852517c52d0a91 0xe40ec4a1584ea 0x1ac42e587009463)))) (q (q (q (w 0x76a519c6950d32 0x142251ac1d7001e 0x4f4078416782ce 0x28e60d18538946f) (w 0x9dc14f80eb03b5 0xc0c3444a3b837e 0x28fe1188334947b 0x246a520c3ef0a3d)) (q (w 0x57c07b4a438c5a 0xfac28f4a458066 0x292611e81dc948f 0xf92525c04d11f1) (w 0x17b42f9821f12f6 0x100c050842092f7 0x166429a83970d46 0x3440784a4d8b4a))) (q (q (w 0x16943704a4f8142 0xa72507ca0b141e 0x6cc0ee4a51861a 0x1344704a53805a) (w 0x238627684e900de 0xa7252ac4eb0a3d 0x75a52bc29b1106 0x88a52cc19f037e)) (q (w 0x1c0a2fcc3350bf2 0x1c0e52c8699005a 0x245252dc5c90a89 0x114c28e49158c82) (w 0x1cdc3e188ac94bb 0x28644564a5f8f92 0x172c3574a619402 0x1c1c34c86e101a2))))))) (q (q (q (q (q (q (w 0x17b41f2870b0e12 0x293c50f40d18be6 0x282c3038613115a 0x34411b81d50a72) (w 0x3c407b802d0066 0x172c37040d192aa 0x172e0ba836d0d9a 0x1a6413e84030131)) (q (w 0x3cc1f2802d0e16 0x172c09b81351282 0x172e2f985ed00f6 0x342366c5291471) (w 0x3463668a2d1432 0x14dc1a1852710d1 0x34405080b10836 0x17aa068c6cd145a))) (q (q (w 0x34451cc3c9079e 0x19d4251849d095a 0x287a068c6550b46 0x185430386130132) (w 0xb40ea85391416 0xdb409b813501e6 0x28642e582370492 0x1a8a2e5c6cd1402)) (q (w 0xa3a50fc3971276 0xcf420e4a6384da 0x4f44564a658682 0xa6c14f82370492) (w 0x1a8c31781bf1476 0xf3427f4a3b872e 0x4d416143cd8792 0x1ec2f941358272)))) (q (q (q (w 0x16a433a42c38492 0x5d2534c4ad14cf 0x162c34981350d96 0x105c30c8a3b0a5e) (w 0x29a433a82c3093a 0x28432a8a1505c6 0x26c531893b0162 0x56c06a80f4826b)) (q (w 0xb0e11885ec82eb 0x107220bc2750c31 0xb5c403452f8802 0x10044ee841c8b17) (w 0x9d450986990e02 0x1b2e532875f0c5e 0x14c02c824f03b5 0x1b7c351801b003e))) (q (q (w 0x1b741274053872e 0x1b2e41f86ca80b3 0x1f6236fc2751279 0x1f723afc2d705ba) (w 0x6cc4b14a6985ba 0xa5c0ed4a6b86aa 0x29762758a5c94db 0x29822c5c58b1261)) (q (w 0x1e444564a6f8de2 0x14a434c4a718e5e 0x2c434c4a738e02 0x6f40f7819c94eb) (w 0x100c29a8699037b 0x109453586170c26 0x6f20f7ca65083e 0x1a6413d81a30a52))))) (q (q (q (q (w 0x29940f780a10162 0x14d403c81dc837b 0x7be019842501ee 0x149c2e5841b0a6d) (w 0x127425182e301a2 0x28e432a8675095a 0x28b4317813494ef 0x19d451c84a30642)) (q (w 0xc8453b41358caa 0x29e6309854894ef 0x128c17185cb01a1 0x195433a84ad093a) (w 0xd0c50f40d19472 0x1b3429b86150c0e 0x287e3178a148b97 0xe5c351827b1475))) (q (q (w 0x2c409a8a1f1472 0xc8453b80d10142 0x195433a84ad093a 0x4d6317841681a3) (w 0x105e2938537082a 0x28e613a80d514a1 0x251251dc30b14ad 0x149c29b494584ea)) (q (w 0x97c1f789ee94ef 0x20be420882f1076 0x298452f8839107e 0x9d402e8a3a9077) (w 0x23e447088749477 0x1e5c420882b062e 0xf1c3a68839107e 0x28e451d8a6114be)))) (q (q (q (w 0x21d6535862f1432 0x9f42018a1103b9 0x1c0407b869900f2 0x18bc43a80570066) (w 0x286450086cd14d6 0x14941bd882e80af 0xf241e5883f0f92 0x106c40d85cb0a6e)) (q (w 0x105c02b80a10162 0x128c24e84ad01a2 0x195433a82e105c6 0x2982068c67300af) (w 0x280438081bd1472 0x100430481ef1432 0x151441d41bd883e 0xf3c02d805d079a))) (q (q (w 0x10041a781bd0796 0x10940f786090c26 0x16742d780d1083e 0x75a02dc0570b5a) (w 0x4d202ec21f0436 0x14c200841d0a62 0x18bc5098a1f0642 0x2c42d680a10b3a)) (q (w 0x195402b85af0ce6 0x292c098405380b6 0x1f2441c88410bf2 0xf1c3a68797079a) (w 0x2c433986cb00a6 0x16b402d809b0142 0x15c32a85af0b3a 0x162c02b85a305c6)))))) (q (q (q (q (q (w 0xb407940539262 0x14e029875280af 0x16e09b813f0a05 0x1f8a029c05311d5) (w 0x14c53440d185ba 0x27f2029c8b51262 0x100c21041358a4e 0x6f612e8888826f)) (q (w 0x14a0f7c0510261 0xd1c4d740538aea 0xc3418586a084fb 0xf1e2d1876e8617) (w 0x17b41f183dd0b99 0x161430c43cd8be6 0x14c631b8956882f 0x15542a785dd0399))) (q (q (w 0x11ac29145858c72 0x184c20e458b87de 0xd3c2bb85cb8a6e 0x18e411685548b9b) (w 0x17e62d789fc845b 0xa6a365c1c303b5 0x70c2a385c7147a 0x183429b482f8c66)) (q (w 0xf1e2d183c7069e 0x269a41dc6210881 0x35c150483f818a 0x9dc13c86949083) (w 0x6b411f893890eb 0x101420388689113 0x4d62cf8134880b 0x2a601680a901ed)))) (q (q (q (w 0x10a2470c61f0a9d 0x6c429d493186b6 0x95a346c1b10d1a 0x6e4143425784ce) (w 0x1a5437c836284cf 0x284615588b89403 0x1f5a509c2d71169 0x10b250fc2e905ae)) (q (w 0x12fc33d4a3b88ce 0x292e0b180f0947b 0x297e31b865b0c4d 0x2552530c40b0c4d) (w 0xf7c4f24a6982de 0x2cc34649e5894a 0xc4e0e183128d1b 0x19e253dc4a512ed))) (q (q (w 0x98c19c4a7d8cba 0x2a06232864494ff 0x12e433d4a838c72 0x169c2f64a858cbe) (w 0xf7c2be85f0950f 0x1a1c26d85069513 0x2a3615a86469517 0x27d624b84a113e9)) (q (w 0x2a3e30b860914ad 0x10ea548c0ab12b1 0x2a4e06b89870c2e 0x10aa48ec3e31239) (w 0x184c2a24a958972 0x77e11881de952f 0x10e2506c5991419 0x6c43eb4a9987fe))))) (q (q (q (q (w 0x53e0a780e29537 0x110254ec4fb0be1 0x141a0a7c445029e 0x3141464a9f87be) (w 0x2a863068674851b 0x2212551c3fd132d 0x2cc4cb488582c6 0xd2c2174aa587fe)) (q (w 0x15c40d881d6954f 0x1a361a7868c9553 0x248a555caa10a6d 0x1922491c5a30362) (w 0x18dc43b4aad8c6e 0x2abe22e864c90ef 0xa7a558c63710e1 0x27434c4ab390ea))) (q (q (w 0x29b653680f4956b 0x1a5255bc0a101e5 0x3cc55cc0a10162 0x18e631c85549577) (w 0x22a255ec09b14c5 0xd844e248a9818e 0x21a255fc63301ae 0x53a560c59d0346)) (q (w 0x2b0e205844f0c76 0x162c29084850725 0xe440248083010a 0x1ac2024c46b07de) (w 0x128c281458b90ea 0x38c0a6868a958b 0x13ac22084430c42 0x10f430b829e958f)))) (q (q (q (w 0x2b2631980d706c2 0x1112565c2a70511 0xa7c2a480cf06be 0x2b3e1538aac959b) (w 0x3d23d1c1c10f45 0x29e421c4ad182da 0x1dc039850695a7 0x1d403b85f295ab)) (q (w 0xf0e1e1812a95af 0x1be0c3817700dd 0x1a6256cc1b10a79 0x18f44794adb834e) (w 0x1a4c379835691e7 0x45c08d85088de7 0x2b7e24a867e95bb 0x2466157825b1231))) (q (q (w 0x14e2539c52714e5 0x10042104ae18c2a 0x14da571c535149a 0xa1a572c4210c26) (w 0x9ce0d88273013e 0x27a24c9c9930ce9 0x21ba140c3a70502 0x1c5c1a380250c7e)) (q (w 0x18fc503486f8742 0x9fc1654a078cca 0x2e4055877e95cf 0x78404281e495d3) (w 0x1a362bb868c95d7 0x1632576c4b112ed 0x14e22c6c91d0bce 0x1a22577c5250ab6))))))))) (q (q (q (q (q (q (q (q (w 0x10a2578c3170bb2 0x125433d4429868a 0x2bd63308ae695e7 0x1ef257bc8b91425) (w 0x1f4a3dec2dd05c2 0x29e421e47d385b2 0x2be61b0854494f3 0xce4198831700dd)) (q (w 0x12e02581e495f7 0x26162af85251309 0x2bf61f081710a11 0x22d2025caeb0095) (w 0x2b44b34aeb84fe 0x6d42d38aee92cf 0xda6014836895ff 0x10f2571c1a715c5))) (q (q (w 0x16dc33f4a97952e 0x16362f4858c9603 0x2b222f4c6371285 0x21ac0784ac98386) (w 0x2c1606b8a4a9607 0xb3a583c5b70cf1 0xb42c54b0983f2 0xd8c52d458b8066)) (q (w 0x100c35186fd072e 0xa41b54a5b8802 0xf4e01483d286d7 0x1d4a585c0c111d5) (w 0xacc43b4b0d818e 0x1b6031806c90ef 0x25ca587ca0311b5 0x9e44dd455f8abe)))) (q (q (q (w 0x26ee17088b492e7 0x10123cbc79714e1 0xcf437944058682 0x15962b289228de7) (w 0x216a491c631152d 0x18d4420485b8bbe 0x29c631a8a929083 0x1e8a547c341151d)) (q (w 0x18d442b47a3803e 0x24761e4891c90af 0x27ca2c5c01b0b15 0x15c451049f38afa) (w 0x28ce1e78a329443 0x25ea1e6ca290799 0xf242c6497b9452 0x9c01485528793))) (q (q (w 0x28a633388b48b1b 0x19124b9c0a112e5 0x15bc1e343d387a6 0x15be0d689f2878f) (w 0x25ea4f9c03315a1 0x17a4322497b803e 0x208608788209527 0x9bc31981c3053d)) (q (w 0x6bc0d08698952f 0x2c4613f888c95a3 0xb2a302c5930c09 0xce2335c66b021e) (w 0x23e2589c2b104ca 0x2c5619c833304d2 0xa3a58bc05f0e41 0xcc07a4b1995d6))))) (q (q (q (q (w 0x1d163a2828e9637 0x15cc58ec34f15c9 0x180c1dc85fc963f 0x15be1a7856e9643) (w 0x23ba591c3fd083d 0xc441634b25898e 0x207618a881c8623 0x29aa593c0a11335)) (q (w 0x2b8c1434b298162 0xa1a571c0b304ce 0x9fc1454b2b95c2 0x268601b89a0965b) (w 0x2cbe33c83c10cf5 0xaac4514b318cb6 0x117423883689667 0x2cde2d1853c966b))) (q (q (w 0x229a59cc26f130d 0x239c3d34b3b8cc2 0x29940538694967b 0x1854303829a967f) (w 0x2d0e093880a9683 0xa625a2c03903b5 0x2cda14cc2a10c16 0xa862b881b306aa)) (q (w 0xda2305c0c10521 0x2a4a5a3c46b08aa 0x34c14f4b4988c2 0x4c43c94b4b84f2) (w 0x2d3e1598aae969b 0x7620e7c53f039d 0x18fc5634b518362 0x2d4e0e18298958f)))) (q (q (q (w 0x1a825aac1710d49 0x1e4a5abc03d0d56 0x14a40ce4b598186 0x2d76305879296b7) (w 0x19f24bfc27f12fd 0x3ec1444b5f8cc2 0x45e08b811896c3 0x2caa08cc1150221)) (q (w 0x1a9c01e4b638362 0x77434983df07c6 0x21ca5b2ca590be6 0xa941444873854a) (w 0x2da63d1829e96cf 0x11225b5c3610871 0x60c42c40e381c6 0x2db635186fc90b3))) (q (q (w 0x20da0b3c3e302cd 0xd3c4a74b6f8022 0x2dce266879296e3 0xeae28183ab0a0d) (w 0x22d25bac5710a71 0x2340f34b7785ba 0xb6c45a4087810e 0x2dee47f879296f3)) (q (w 0x8b25bec3a713d1 0x2dfe31986ff068e 0x1bfa5c0c2e90015 0x18d43cd4b838bb6) (w 0x2e1e31a8716970b 0x6f25c4c6671285 0x13410681fd0b26 0x4c42458112837b)))))) (q (q (q (q (q (w 0x27843a941298252 0x19ec24a8609114e 0x122e31a880c83fb 0x1e62406cb8505ce) (w 0x202a3ccc79516e2 0x1e64173880916e2 0x18a44af8645089e 0x7f60fe880d0c12)) (q (w 0x2c3ccc2e9100d 0x7f65bf82b103fa 0x22d4168875f1021 0x1d7e141865b0cce) (w 0x2dfc158894303fa 0x89e387822683fb 0x94a111c70f0445 0x1c3c28b42538e1e))) (q (q (w 0x96638782588a2f 0x2432404c70f11f1 0x1c3c3a7480b8e1e 0x1b6638786d88e9f) (w 0x1ba12bc70f04ad 0x1c3c58a406f8e1e 0x23e63878afa901b 0x138a387c70f11b9)) (q (w 0x1e9246ec5090902 0x21223d2c1b50362 0x3d2424c6330c6a 0x2534453490d827a) (w 0x2c56346884695f7 0x7f631481fd0c8d 0x2dc601280290889 0x140a0fec1fd104d)))) (q (q (q (w 0x1fea5bfc4db15e6 0xb743fc4b8585ba 0x2e365b9800a9717 0x7ea0fec62f03f9) (w 0x2e2c4234b8f8b7e 0x2e165c2884e9717 0x1a1a2edc5db0ab1 0x13043e54b918cb6)) (q (w 0x27c23e5c44b0312 0x21824f8c6070aee 0x91c54448618c12 0x10e02187229513) (w 0x1a3a5c9c6290c8d 0x2342fe4b9589b6 0x2e4a5ccc5fb172f 0x16125cdc283056e))) (q (q (w 0x2e6c47b8849166a 0x212622e86448b0b 0x2e6c2c2845d11ed 0x116447b445d9286) (w 0x1dec430877e88b3 0x19ec15a844f092a 0x7f4314864711ee 0x16144b587868b0b)) (q (w 0x1d7c1748b8708b2 0x11744a181fd0c52 0x161631a878088b3 0x1dd4407864b0915) (w 0x11740fe862908b2 0xacc3c44459904e 0x161222ec1fd1726 0x27c43bf448b83fa))))) (q (q (q (q (w 0x257c322877b089e 0xd743b6848b0c52 0x117443c81fd0562 0xacc43c845c83fb) (w 0x1c8a0fec45903fa 0x209a1aec18b02f6 0x197c1ea41fd83fa 0x13c439144598892)) (q (w 0x122e173879288bb 0x7f222ec45d0d15 0x103441041fd8c5e 0x192e33086788b0b) (w 0x1aea3afc9330fb9 0x2e043ee46938d26 0xd3c244895a8d77 0x149c29489f48f13))) (q (q (w 0xd3c29d878913a6 0x23ec45b480f8362 0x21862f08b0e9043 0xd6a45bc0c30ea5) (w 0xb543c648fb877e 0x844e287549267 0xf2c4ed4755803a 0xeac24b86e08797)) (q (w 0x42c04c495b8a06 0x274e25289cc92d7 0x4aa4edc2d51169 0x8c02149f1897a) (w 0x27d630d867a8087 0x77259ac2e50fb9 0xffc5b54b8795aa 0xb9c17787ec96d7)))) (q (q (q (w 0x1c961a487249727 0x1bca5cdc07d0a0d 0x15842fc43b18762 0x8f45c346f38a4a) (w 0x10462478410970f 0x268a247c04711c5 0x8c08149a38186 0x2e761a788e48207)) (q (w 0x22d25cfc3550a75 0x36c3d14ba185a6 0x2e6a5d1c29b053a 0x15dc4074b9b80f2) (w 0x227613f889c901f 0x14f24f8c10f13e1 0x2e961a989df0766 0xd925d3c6611169))) (q (q (w 0x198433d4b6d96da 0x7400f82989753 0x9fc5b089a69757 0x2d560ae8b5496c3) (w 0x5961228165064d 0xa6a5d6c1c31309 0x28d401e4baf843e 0x2e7e0d98b9e9763)) (q (w 0x9060b88241064d 0x107430c835314e5 0x263c05380bb0832 0x1f325d9c26f0362) (w 0xab414847cd8386 0x2ede48e85f0976b 0x8b25dccb0f0cf1 0xab41454bbb86d2))))))) (q (q (q (q (q (q (w 0x18ec4244bbd8182 0x38607084429093 0x37a4cdc0a71335 0x19ea5dfc3ff0806) (w 0x2f0e3308bc196e6 0x284a5e2c0c51631 0x3145da4bc7907e 0x2f1616a8bc4976b)) (q (w 0x2b4e2b5836115a5 0x28625e4c2e5100d 0x29c09b4bcb850a 0x2f3606086b8826f) (w 0x14225e7c0bb04cd 0x2f460b8832700fa 0x1e4a5e9cba91169 0x15cc3c44bcd979a))) (q (q (w 0x260e2ae898297ab 0x1f725ebc0c10f25 0x15cc48f4bd99422 0x2a562068a9497b7) (w 0x1e8a0efc1df064d 0x253c3bb4bdd806e 0x253e1a0833d1032 0xfa38cc6a30e31)) (q (w 0x19f25efc6950d52 0x2f8e2678be18b7e 0x2f9625083dd0a11 0x10925f3c24b064d) (w 0x2b5407a4be986a6 0x28ce1ee8a3295ab 0xf9c01f86ad0e19 0x3dc03b8a2706f2)))) (q (q (q (w 0x1e22356c4250a12 0x4941474a278aee 0x2fae47e87ae824b 0x162a065c0cb134d) (w 0x16b433a4bed8382 0x2fc62ce867497df 0x2fce01c857f03b9 0x2fd614d86170839)) (q (w 0xb1a5fbc0170849 0x5ac35842098412 0x14942b089fc97f3 0xe94334839e93fb) (w 0x2fee29588ac873f 0x1f725fec243150d 0x2e043f64bff85d2 0xcf41a185369803))) (q (q (w 0x11ac1e980489807 0x30162638ba88093 0xb445d382e716f5 0x219611d886496f7) (w 0x2e9e147809b0849 0x301e13f8c051225 0x2a604cb0f0cfd 0x5645fc4c0b9426)) (q (w 0x2fe62dd864a82b3 0x25425f7c4ad17dd 0xb5c3b94951898a 0x303e45f87dc981b) (w 0xa725f3c16b17cd 0x15ec0ed4c1190ea 0x7c39982471827 0x25dc38b4c158036))))) (q (q (q (q (w 0x108e3098422982f 0xf4a112c2250399 0x16ec00543d3968e 0x3066152860a968f) (w 0x206a2edc63d0bb5 0x3043ee44bf897e 0x1ca60fe87289837 0x19ea395c1fd0e55)) (q (w 0x18c44c24c1d8cb6 0xf2e01083ca930b 0x26925b5c63116d5 0x6c449c49a583fa) (w 0x1f1622d87c4983f 0x1f325d6c6351759 0x2cec3a945618ac2 0x29ce1a18a728f9b))) (q (q (w 0x256a569c63115a5 0x18d45d1495b943a 0x18263048a5a9677 0x158252dc65b114d) (w 0x15cc39845618c66 0x2cfe05d8b3e8e63 0x2eca304c3ff0c11 0xaf445c4ba383fa)) (q (w 0x15662ac86fe9767 0x308638986ab007d 0x308e20981151225 0x14ea0b5c16b16dd) (w 0x2dbe19e83430ada 0x1522612c5ad0a6d 0x275a613c021003e 0xc45ee4c29886e)))) (q (q (q (w 0xd6c1de821097bb 0x31c3c9421191f6 0x2fae13f8bea9857 0x151231dc63b1141) (w 0xba43d34c2d8a56 0x30c647d842e985f 0x16862d885a1072d 0x124a2d8c4cb085d)) (q (w 0x2b0a249c4490fa2 0xb9c5b947d186d6 0x2b243ce4c338cf6 0x13344cc479b8f36) (w 0x9d44c3479d818e 0x30d616887e69333 0x1f4622788ab0fa1 0x26b2167c593059d))) (q (q (w 0x109c33d4c37961a 0x30ee59c87169873 0x1264ca82ab0091 0xa624cac4bf0cf5) (w 0x71c42145438a86 0x30f614d829d0392 0x1cc461fc28515c9 0x14ba620c34f0ae6)) (q (w 0xb9c3f6452f893a 0x22fe16a8803117e 0x1fa63f483670fc9 0xaa430588b90f1d) (w 0x243e176890e8c17 0x2eca621c2ed11b5 0x2ece321832101ce 0x14da584c6691611)))))) (q (q (q (q (q (w 0x14bc539853b1582 0xb3e33482ce9583 0x2c3a022c045011d 0x29cc29d46699742) (w 0x7d60fa8b5a988b 0x181e303819b053d 0x242c3adc75b13d1 0x250c38b827f0c7e)) (q (w 0x31265648812988f 0x104441385e90c4d 0xc0c20982cb0866 0x194c30c441184fe) (w 0x1a6443a83fb0c0e 0x1ad435086b10e2a 0x1c8c4a883a68c0f 0x26c058860700e2))) (q (q (w 0x1d5421e80f1067e 0x4242088a4312e6 0x10cc165810d0cd6 0x7e431a80d707fe) (w 0xc246238c4303ee 0xc0c1648325060e 0xa3a208c81b04fe 0xc0c1658411023a)) (q (w 0x2e24177879304fe 0x104604d8c16823b 0x1a2c31f8607851e 0xc9413f8ac509b6) (w 0x250c181811d0946 0x1234457411d9712 0x22be3168a988c4f 0x11208ec6f10239)))) (q (q (q (w 0x474509404584ae 0x254618288b4823b 0x1f7254cc455158d 0x4e451b411d823a) (w 0x476174811c946f 0x2b1e0a5848d09e5 0x305e32d86671005 0x28b208ec11d0015)) (q (w 0x20e23acc75902de 0x184c1e448399446 0x20dc00884210c1e 0x28642718507153e) (w 0x1ad438a8a0901ee 0x2a7c000803e8793 0x28241e484e303e6 0x1c5435086ab01ee))) (q (q (w 0x7ce02f86d70d6a 0x107a307c90b1035 0x8a427a46d78802 0x2f8c5be42298b2a) (w 0x288e5bf868a8b2b 0x12f45bfc58f16f9 0x1a2433d8b2f0cf2 0x2cbc5bf8678988f)) (q (w 0x1fc60ff87f096ff 0x311a42fc85f09c5 0xc0c08e894d04fe 0x18fc38b4c47916a) (w 0x244a623c305188e 0x244e623841301ce 0x244c4a8c27f12a1 0x171c3bc49138fba))))) (q (q (q (q (w 0x14223bcc5f10a0e 0x35c5814c4787c6 0x244e4a88913064a 0x1f724a8c0ad14f5) (w 0xd442f49139226 0x2534307485f953e 0x302253dc303023a 0x1ab62f086ad092a)) (q (w 0x20dc1f1856d0ef1 0xc1c181882510be 0x6c400786ad0612 0x209c473899d1412) (w 0x242c31f80b31072 0xc8c181811d129a 0x29ec4898a2d05ca 0x3c2356c3250e2e))) (q (q (w 0x244c05986ad01ae 0x217e2b185468d5b 0x206a356c3250d59 0x2dec33d84950a06) (w 0x1a2c26d8913064a 0x17a4181811d129a 0x8ec41b411d8d5a 0x4744a146ad80ea)) (q (w 0x2df42628a46823b 0x30f22eac6870baa 0x26ba017c035005e 0x26bc37f403587a6) (w 0x9f613e86fe9227 0x1a824d7c145063d 0x69434c886909be 0x156c57787f7036e)))) (q (q (q (w 0xfe2523c5a70a4a 0x13bc24943b98772 0x17d41dc440f881e 0x29744368b910a3e) (w 0xee631f890b09d6 0x5145c8822f063d 0x18fc48584eb0772 0xee62508be8828b)) (q (w 0xbe317802f01ed 0x2d6a249c0d70e2d 0x2b457645f58346 0x27fe4ff83e694bb) (w 0x209a53dc5e90c8d 0x21ac5344ab19562 0x1c5c62487ae94d3 0xf4c01a8a990dfe))) (q (q (w 0x2ac441380e70092 0x206c5348812806b 0x257c3d7804984fe 0x209c16b88b5006a) (w 0x199c3ad43d39562 0x9fc303475b84fe 0x1d6c25182d7116a 0xb5c45a803507a6)) (q (w 0x2ffc00588270bd2 0x1245f540358016 0x2eec37f40499292 0x1ebc38b88131592) (w 0x14c4024827f11fa 0x12616b88b5104e 0x23f43d7811d1255 0xb5c45a882704fe)))))))) (q (q (q (q (q (q (q (w 0xd60058049006a 0xd601a8c0117fe 0x1f72024caa10a71 0xf4e41385e910e2) (w 0x280a3adca0709a5 0x19e440988db12ea 0x253433d82e5092a 0x257c61d487182de)) (q (w 0x2dec08e881b10e2 0xf4e01a882707a6 0x9fc5be8125059d 0x12f433c8b310bd2) (w 0xd4413894d0cf6 0x244458741258fba 0xb4c3d7881b02de 0xf4c08e8125116a))) (q (q (w 0xd44a688ff0cf2 0xade15b8878824b 0xc8407381250506 0x1d6a092c82707a6) (w 0x9fc33d8b311292 0x104c60380348eb7 0x11d447b487181ce 0x104c073875b10e2)) (q (w 0xd44a68827024a 0x134c243889c88eb 0x17a420984750a62 0x2534413867b1662) (w 0x39c15b8125006a 0xd641383d30642 0xd601a81251135 0xfea092cc430ecd)))) (q (q (q (w 0x9e413b80110e32 0xf4e1a7874a856f 0x110c1fe84530842 0x26c1a384eb0892) (w 0xada1fdc025134e 0x233424e80f3142e 0x104406b87c7130e 0x26c31783fb0e2e)) (q (w 0x177c19d800b13d2 0x9fc01a811d134e 0x7240b542b789ee 0x3c40798a17119a) (w 0x35c3e38299157e 0x1c5c37f86f10136 0x18f40e8811d134e 0x5ae15b86290c7e))) (q (q (w 0x5ae0b58bb30069 0x2b1415bc3fd1311 0x5bc251841f0822 0xd1c005809b004a) (w 0x9fc14789e91036 0x2c251841087f7 0xfec31f828f1036 0x5ae3ee827f02d6)) (q (w 0xfee26284b7074d 0x15120b5cb8102d5 0x158c008836312c2 0x1a640e580f7005e) (w 0x34c14d89871572 0xbe37d862f053a 0xba0b5c16b1815 0xf2445681f10b12))))) (q (q (q (q (w 0x1a8435889871412 0x85c51c805f0da6 0x2f9431782750536 0x125c20d8c44805f) (w 0x28a40b541f18942 0x1ab20b5c00b05ae 0x2c3c008834f046a 0x307424a8679084a)) (q (w 0x20e407b80f101aa 0x21ac0b58b25129a 0x8d608e832704fe 0x9e41e4c27714e9) (w 0x1ad406a829d12da 0xc0437186e50c5e 0x1f3c39b87c30f92 0x47412182390496))) (q (q (w 0x19b401a811d064e 0x2c941418115057e 0x1ad211ac23502d6 0xc9c4b6823901aa) (w 0x206c41285df17ce 0x1b944d3809b0de2 0x8d40ff88d30602 0xafc4a6866d023a)) (q (w 0x5ac5928283022a 0x19e459a8b0e846b 0x104611a816b129a 0x293c14e83c912d9) (w 0x1b8c37286b501aa 0x19b43ed87e70602 0x20e4317811d145a 0x664007869a8793)))) (q (q (q (w 0x239c4a780d501a6 0x2cc395899d0e52 0x104c07388390792 0x2c941e4ca2d023a) (w 0xd408a82bf02d6 0x121e007803e88eb 0x2f9c121823908e9 0x8d408e83270822)) (q (w 0x206c592816a846b 0x8d611a816f0487 0x8d420980e70195 0x35406b81f28197) (w 0x24443ac883901e2 0x7ce1258239023a 0x32e06582351209 0x32c4a686690cf1))) (q (q (w 0x195c3fa423582d6 0x10462b68a0f0832 0x28640178ba103e5 0x2f9c488828f0136) (w 0x287408e8327145a 0x11d650c802e83e7 0x7cc4a6861f1445 0x8d40b58b250486)) (q (w 0x1ada121c0350196 0xc04317829d01aa 0x30f434285588603 0xd1c38b833b0892) (w 0x11d406781bb0162 0x18bc4c3829d0536 0x9b430f86250602 0x90c40d81f3143a)))))) (q (q (q (q (q (w 0xc9c5f38a2d0472 0x47411a89111742 0x454065866d006a 0x27dc0b58b250506) (w 0x1ff20f9c16b164a 0x2ce43fd4243986a 0x26643f243018fae 0xc0608e830105a2)) (q (w 0x51626381450cfd 0x2f9c41081ff0791 0xf2608e83270472 0x1ac442181990821) (w 0x28e414e829b0162 0x1f9c017862f04ea 0xf2416887e10fb6 0x28b411c8301028a))) (q (q (w 0x8d4488832717ce 0x253401a811d0642 0x32c0f9811502d6 0xc040a28242805f) (w 0xc840f9802f02de 0x226c065816b129a 0x2b6a017c9430196 0xbc3a940358372)) (q (w 0x47630e842e8197 0x5162f48a810fa1 0x5ae5098bd9104d 0x1fb45088c371165) (w 0x2e04413816b005e 0x7ce230881a82d7 0x192a0b5c16b0f5d 0x30e44d642359406)))) (q (q (q (w 0x24cc32d82ab155a 0x32c5ec88b515f6 0xaae32d8c328487 0x209c0b582430196) (w 0xc144c3416b8f5e 0xd0421e424384ea 0x2c5c2e74301867e 0x4e44864341879e)) (q (w 0xf260d881dc8273 0x18b41b085670a91 0x104609f872a879f 0x41e0628463020d) (w 0x1bfa23ac40d0225 0xc1436f45318aba 0x18a601188de8b13 0x1552081c0250205))) (q (q (w 0x7c43c446698c7a 0x15cc4b180a70176 0x70c01f469b869e 0x101c42e837706ca) (w 0x3443a80bf053e 0x35c07880f50602 0xbc271862d05d2 0x1bec358850905de)) (q (w 0x1c5435086bd0d56 0x50450e8a2d0d6a 0x1862180c16f0a06 0x3405f80950126) (w 0xf2a049c0f101ea 0x25621d843901ba 0x290c21c80db16d9 0x874497437787fe))))) (q (q (q (q (w 0x1ab62f289388873 0x2cda35bc2dd0fa5 0x7dc18846df8ada 0x1724616431180de) (w 0xe341ec85f08e33 0x1d6606381308e6f 0x1c2a3adc3f30c05 0x19445f8470b8dea)) (q (w 0x92411b88ac8f87 0xa7c110858a8f8f 0x1f260e18b530ac2 0x24da2b5c56b1689) (w 0x2aec37c47cf8072 0x5041e583650066 0x261c0df81c30382 0xffc21e871f053e))) (q (q (w 0xec429d47d181ae 0x1f4e0558b048763 0xdc3f0c24903b5 0x1fb4171878c806f) (w 0x1cf417487668f1b 0x18dc54047e78e86 0xa6c09e80de8feb 0x11a446347fd853e)) (q (w 0x20e60c583389043 0x89a438c2b310f1 0x226e19c83310316 0xf6c34a803106fd) (w 0xdfe4d088ad0d62 0xf6e11b82490d69 0x22ce04d898f0f5d 0x111246fc48d12f9)))) (q (q (q (w 0xdfa07cc0fb01f2 0x2d0414f822101b6 0x138430a852d0a56 0x2b4c1e789b90a96) (w 0x15fc31681c306c2 0xc46188812c86ff 0x6f636c81bd0e45 0x6720abc1570a05)) (q (w 0x67629481bf03da 0x2b2a0f6c63f0d11 0x199c48543cf8c3e 0x554078454b862a) (w 0x704559415581aa 0xd961b283cb0df2 0x10f430b840716d1 0x2504079802d06ca))) (q (q (w 0x35c3178a4502aa 0x57e0af8b1a86cb 0x3c451b813b10ad 0x9fc40e413b81aa) (w 0xcd44df806e8c5b 0x194c24c8674903b 0x23fe181829c91fb 0x1e8a40ec25f1039)) (q (w 0x3cc14f80af013e 0x5d413781fd13e6 0x18fc404845c920b 0x242e157889a88bb) (w 0x23a2486c269044d 0x243419c48e9821a 0x974113490d8666 0x55a495c3390666))))))) (q (q (q (q (q (q (w 0xd43804157894a 0x250601a86e29267 0x1a8445680351415 0x253e25184469293) (w 0x258625185a31362 0x16562ca85b71131 0x25b61f182490be5 0x261c3ab87cb0ed1)) (q (w 0x27c069896a8f97 0x1bb437586990d92 0x25ae3a38019061e 0x1ce24bec63f0ed1) (w 0x2e3c1d3498985ca 0x2264164866b0c0a 0x234c46d460580d2 0x22660c187928cd7))) (q (q (w 0x2c0432f85bf074d 0x16fe26688a70cfe 0x19ec58384bd074d 0xb6c3c9465f97c6) (w 0x266630d88d2914f 0x1cd24d0c2d1100d 0x158c3b049ad83c6 0x25f445049b18dfe)) (q (w 0x1d9a4dfc029004a 0x27a616d82f517a6 0x16524fbcb07074d 0x196c46d86250c3a) (w 0x1f9c17289a3152a 0x30c0808183100e 0x165639e8023004a 0x236c26484b913ed)))) (q (q (q (w 0xbc44f48767182e 0x16543c982db05ea 0x230439a45958e7a 0x8c17888db131e) (w 0x16543b448c1804e 0x10ac312888c8b2b 0x155c5758b089347 0x1d9c09283a705ae)) (q (w 0x133426584bb0242 0xa9440381951346 0x165406281030202 0x19c0308023004a) (w 0x234c3b0459580d2 0xc143b389a39222 0xa3c3118aeb05ae 0x40c1548735100e))) (q (q (w 0x23c24f4c2831836 0xb2409081fb0b26 0x155c575830315ea 0x8ec169865b064e) (w 0x1cd44f48739024a 0x65460d81030552 0x1a4033806102a6 0x49640389430506)) (q (w 0x136c4bb84430ead 0x306c3c9889f094a 0x201c09281010136 0x206c0148023004a) (w 0x49614185950ea6 0x944bb87b30a05 0x26c3c984a50052 0x41408181530306))))) (q (q (q (q (w 0x8c0128125054a 0x40e2ca87531036 0x2c7c09b80351419 0x1d1c3a68019069e) (w 0xed61da874a824b 0x236c47a8761024a 0xa401188e705ca 0x16543a981030e7a)) (q (w 0xa1434d83b48f67 0xa4011874d0032 0x60c40387b30ea6 0x128c24b87930ece) (w 0x1d4c40d8495094a 0xed6081873d0b2a 0xd2c1e9c38b07a5 0xf64221875713be))) (q (q (w 0xed4281850909b6 0xa4011802502a6 0xed62ca87531036 0x1d5c1fe897d01f1) (w 0x1d4c0148977083e 0xed4080809b020a 0x3e62ca8023004a 0x22cc15787b3100d)) (q (w 0x3e424a84a30ece 0x404082809b1412 0x1d4c081873d076a 0x206c01180250b2a) (w 0x3540ad80f081f3 0x1c7c06b89708207 0x1656310867a876b 0x239c007819910b5)))) (q (q (q (w 0x8742158b0d0e7a 0xff430b8407053e 0x1cc27c843b10ae 0x3cc0788793106a) (w 0x35c582813b076a 0x18bc034806700c2 0x27d45b843b5892a 0x1d4c25187670b2a)) (q (w 0x165624a881b137e 0x1d9a3d9c68b1285 0xc0c3d948579752 0x25c62ca806709e6) (w 0x1cf24dfc12b0f25 0x1e4c08880ab15ea 0x19ec3b349e980ce 0x280e3a984a313eb))) (q (q (w 0x26c24a897111a2 0x23ac2ca8757076a 0x1d9a4b8c81b01f2 0x218c3a984a3129a) (w 0x128c42b4863892a 0x2fa42bc4951036 0x1a7435f88570236 0x13e42ab80f5001a)) (q (w 0x2ce413b827904ea 0x1d1c00c898714e2 0x35c034806700c2 0x280a05fc81b0eae) (w 0x2fc4b8861d0856 0x1d5c1da809b10c6 0x23ac40d84950b2a 0x1b8c17c40bf81f2)))))) (q (q (q (q (q (w 0x19d434c86a30b42 0x64308827704ea 0x1cd21dac7470e9a 0xa2c37f82a30386) (w 0x223c27cc61f0c7a 0x19ec3b383b5053e 0x137405080b101ae 0x2cc39e802f0e86)) (q (w 0x1c7c4a1895112ee 0x13e434545958c5e 0xa7c2d0c30309f3 0x28405883b5053a) (w 0x2cc39e802f0e86 0xf441e940b19286 0x133c25e83a70b66 0x16540588767114a))) (q (q (w 0x136c26e834b1286 0x25dc38f89df0f26 0x184014802312a2 0x35c05f862f1036) (w 0x291a058c0f911d6 0x140c28484a907c6 0x27439c87610dfe 0x16cc2ed8163160a)) (q (w 0xe9c3c985810b6e 0x229433d84c914b6 0x1d1c3a68019152a 0x234204ec029004e) (w 0xc541658111126a 0x454171855715d6 0x446034806700c2 0x1cd21dac99f0855)))) (q (q (q (w 0x9b414f81c30e0a 0xe9c2ed86ff051e 0x1e4c1da84cb0976 0x9c04e87670222) (w 0x2fc317881b0052 0x20d407c88eb01ae 0x18403480670162 0x12ec215409d8ed2)) (q (w 0x10343b382f50f26 0x13cc3454111952a 0x2ce4181863d0222 0x1a403380b1106a) (w 0x1cf44a1843300c2 0x1d0c07c88eb013a 0x99e05782668223 0x10ec27084dd12d6))) (q (q (w 0xa7c0e38b39043a 0x1a621e8c0d704de 0x1bb407880f5001a 0x64497830f02da) (w 0x140a1e9c7470e9a 0x101c1e9814102b6 0x296c3b382dd07a2 0x1bfc0e387d30f26)) (q (w 0xa7c10e89430222 0x27439e826f1672 0x2fc317881b0e86 0x20d407c88eb01ae) (w 0x18403480670162 0xc0452d8766813b 0x2ce43e983070f26 0x18144f441119286))))) (q (q (q (q (w 0x2bac1808767152a 0xc0c18283070aae 0xc06034806700c2 0x304419382170d61) (w 0x44439e83010532 0x142400684dd00ee 0x20f407880f50a06 0x2c441a809d02de)) (q (w 0x1d1c3a6801901ae 0x206c034806700c2 0x2fc31780f911d6 0xf54242812a813b) (w 0x267c22240b18faa 0x54c03380b10c7e 0x136c28181630f26 0x2fc01480250886))) (q (q (w 0x44640d80f911d6 0x11143a983fd13c1 0xc0601480251142 0x1cf4180863f0161) (w 0x54c0b187930222 0x1d5c22184db0a06 0x19c0148025013a 0x2fc07c88eb1036)) (q (w 0x44631f8300813b 0x216c16084070131 0x1cc007816f125e 0x3cc078821d0332) (w 0x35c09d8b39053e 0x239c3b481110eae 0x1d3400c873d04de 0x18bc07c88eb1036)))) (q (q (q (w 0x1e4a088c09b017e 0x26c5828977161a 0x53c59187528583 0x26c01480251142) (w 0x444160875712fa 0x2fc07c88eb1036 0x3e63318768817f 0x22d416e828f0e79)) (q (w 0x250c4a686670ece 0x27605f809d0c46 0xb8c1ac85b10f25 0x19943b388b5074e) (w 0x1da4310865b0cce 0x19a43ae40bf81f2 0x2b5207cc029004e 0x345ef411182da))) (q (q (w 0x1d1c00c8a370272 0x1cf43828742829f 0x3c447382c182de 0xb02180c00d001e) (w 0xc0407980f5015e 0x1cd4088814f10b6 0xdbc07c81c3038e 0x874203881b1286)) (q (w 0x185c4c380d7053e 0x13e439e41118c5e 0x1e4c52d876705ba 0x5bc0b18743061e) (w 0x1bbc26d83031286 0x1d3410e80190d6a 0x343d1803e829f 0x1a9c0a780f101ea)))))))))) (q (q (q (q (w 0x1d1c3a680190d5e 0x15b42f842c1843a 0xa4013866886b3 0x14dc1d9840487a3) (w 0x248c217834b123e 0x184c1fe874d0032 0x1bfc0e38531092a 0x3403b850907a2)) (q (w 0xb040b680f101ea 0xa7c08884e1086a 0x35c30b8407130e 0x206c05f894306de) (w 0x14fc29841118c5e 0x47608e868a8583 0x165c33788f10ecd 0x125408e834b0a6e))) (q (q (w 0x18640b680770a12 0x1d3410e8293106e 0x476292830306de 0x3c4284811b0125) (w 0xf4c0ac80770d7e 0x21d4110885b0d3a 0x9bc13b827904ea 0x47414f888b0c22)) (q (w 0x1f2429287350602 0x1d1c3a680190582 0x136c05f89430826 0x11dc088843b09c2) (w 0x190c04e843308f6 0x206c31788eb01ae 0x2fb208ec94301f2 0x3e20acc7470e9a)))) (q (q (q (w 0x12ac4fa40f98392 0x1afc2848093092a 0x216c34e816d00ee 0x56439a80f90602) (w 0x184430a827704f2 0x4744c38b390532 0x250c20987470032 0x44421d84e1017e)) (q (w 0x274219847b08ee 0x18bc47580d70c86 0xa8c4bf40939036 0x3e613a873d0aae) (w 0x19c03089871672 0x9bc07c411d80d2 0x3e6034806700c2 0x47407c814f053d))) (q (q (w 0x5b427080d70c5e 0x58c3c9816f0e86 0x8740e183ca81f3 0x35c3178987053e) (w 0x241439e8a63023b 0x3d40b680f90e6a 0x217421d84e10126 0x1d1c3a680bf0222)) (w 0x11ec1b7847701ae 0x23ac321809d0866 0x49c62f1036 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14942159955973048942596),(5,2064508),(21,7969714099905477402633),(23,5704785945),(26,14647012061240331747334),(27,4169432575154531385361),(29,9740061028098951421956),(30,9740205143287027277828),(31,9740205152083120300036),(33,905319193217540233),(34,4888575758291153446160486982844550),(36,563009334029287460),(37,900821091886612632),(41,66498742336049359281397801),(43,184661330094096389),(44,122105640140007374858846224),(45,53332488216599),(46,499956736397221924),(47,14942214005766452543494),(54,1126002723126517919),(55,869290396399935622),(67,941353488532947089),(68,1076457628526428294),(73,8264825973538160582743),(74,292184680348129662029934215184),(78,123159798931577),(84,184665178854596613),(88,76775054691264662911295636),(101,14227611673),(104,954862085438341179),(111,10256777031044749778962),(112,8191327264457341788313),(113,74357129229057803179770008),(114,14362566807),(129,53328394526740),(131,68009936495060139323367560),(139,46734747377693),(140,119857371897885),(142,2454386985371972193389765124628496),(146,2738424912137957770152050474393620),(147,8154023897059201384501),(148,6862909458232288379020),(154,58830851776553),(155,46733808017427),(156,34636696854536),(157,47830836387860),(161,255045572327589054522597621764),(162,136903627808920),(164,468399103009906696),(170,17044376592404),(171,436900846605951005),(175,184663529318694929),(178,292768063391244305),(179,508960090381066257),(181,1148483880039546905),(185,1582186419313723367543556622385158),(186,53328394526728),(206,2176941005420858998819),(222,58337533768922731155529862),(229,10847144907794660253730),(230,11678318759),(231,11678310503),(239,55616823449442165161705504),(246,1148555359906619582),(247,66498447125093785481150608),(248,17281931569218000418382373299574325252),(249,136903762026592),(250,6044420522707795552963828151255075),(254,974901),(260,8744612477683476152461),(264,900828239182012586),(273,1085473624947933318),(274,11476992167),(275,869299743993495686),(276,131957436235947),(277,7047484995257253568648),(278,136904701427880),(282,139100771688560),(288,436884902143959057),(289,47833118367769),(294,1582186420220897410657437207363590),(297,1085464828586475654),(299,1085464828318040198),(300,77077913200373681049804934),(307,29140413784069),(313,29139809804307),(318,17114734694),(320,75566940577960761782386868),(326,7969952814327645249689),(332,4161060886),(336,563012081532870661),(341,1148557007495110709),(347,9076766467046702309459),(353,797199263834407016),(354,3570132465858263811203232050970677),(355,104466155389082),(358,9408947495606859382950),(359,1067482316853887130),(389,14610172621787475607558),(392,544751954856225219438200324230),(393,4353895519989184929817),(413,67),(416,33854018603800831694340102),(418,1613958),(419,199),(420,1728646),(422,12953575611),(424,837753101963665432),(427,11953868503918762827780),(428,544997684701429808),(429,13691846853),(430,869290396399902854),(433,179226167279687),(434,20106642457451568372346858766705262598),(436,14362935495),(437,15436677319),(438,1947304459941199242945950717706246),(443,164716273771710582422527523291590125731844),(446,468414498119122961),(447,2454426607009606120078737112637446),(457,72845935074565467380719792),(459,15053020595190753755202),(460,8191322758108935512214),(461,1679494),(463,8670825501388973523100),(464,1794182),(465,1925254),(467,128657491853447),(469,53332622811168),(471,46734747738132),(472,18112841055829896340678197697017069572),(474,990910679572979860),(476,53332018831380),(481,6346400623618463793296),(483,563012082338537545),(484,468403501526229000),(486,18777536198221792675459945463086825478),(487,136905775128757),(490,1144037465621479582),(491,138005420974249),(493,121198982731834944844447750),(498,12396644407632368042000),(499,12396716465226405969936),(507,1008921229187940496),(508,1080978823225868432),(509,1053966022695166087),(516,14647120165776485146642),(519,631424986976058851116046663832),(520,52230963503135),(523,4501537039771236974642),(524,468421096061042709),(529,445906946349367316),(532,990910679573217414),(540,193137991266184140459339808774),(545,999917878962077846),(547,563012082002993172),(556,42208120937321059761590064915854639254),(558,77078245340849499098185862),(570,959382731590189211),(579,9740205152084529643529),(580,3837337145231112699925),(581,10469515317),(583,972888031773270150),(585,14361501719),(607,139103053717600),(618,292183169190877664491053064261),(619,7896044167167132188697),(620,140203706343622),(625,1576312102422495262),(626,1648378493627318318),(633,1008928926708973726),(634,1080995317913796782),(651,1144020421043159098),(663,68725584339012),(673,499956188252192790),(677,1148541614467588283),(678,102265051390005),(683,837765198806908986),(684,1108016363505762406),(687,59380540809289),(688,7382818857),(690,563012082740928553),(693,3800358068347996520473),(695,508953492036362281),(706,8191345281055881388189),(708,56629211389993),(709,193138595286318047908881178633),(710,15973802119),(720,5172633486053322895301275197890599),(735,1139527815324213383),(741,486445940535369796),(742,486439342995742761),(743,1648379043718709294),(744,66527702081572),(746,42374213577184451777488465662691246237),(749,1148547113099509926),(751,7),(756,2040055),(762,225203073864482851),(764,563007134602993705),(767,1085498366040080493),(771,963869838005731413),(772,10323015092612445390802234088533407480576980598788),(773,815244451554738204),(775,1148555358362910816),(787,14966554779),(788,12349415559),(790,1148524020402397354),(796,136904701427878),(797,9187451444438664528022),(805,16980476091),(812,14757953772948514619450),(815,1139548156289327239),(820,140203236311206),(821,139105000103980),(824,74357719596867471739789348),(827,1139548160853246157),(838,382846104058011673),(839,140203706269886),(841,10219793473103403728900),(842,14499438098204019703812),(843,118779396932024072482635780),(844,14647012050793696116740),(845,299610809094485494720364838918),(846,14794586003383372529668),(847,14794766178158820032578),(848,14610172612439680614406),(849,15089733908562725355524),(850,15089787958356128956422),(853,3252489),(854,4169464120147293052964),(855,14351918195407746891782),(856,14462598659850004201478),(857,14610379820358838206522),(858,14794640053176776130566),(859,138550008307765),(860,99517144965268),(861,16912908353),(862,3252501),(865,3252503),(867,3350807),(868,3219739),(869,468430989316923400),(870,59380607557667),(874,3219755),(875,50583642480660),(876,869292046472691846),(879,563016481458651172),(880,14499618272979467206722),(884,3350845),(888,79),(889,68726389317673),(890,3252549),(891,3318085),(893,3252551),(895,1884262),(896,14610298737421724516418),(897,8052374124126931631161220175904774),(898,106115020169364),(901,2761029),(903,869292046204256390),(907,1753174),(908,4353940566984199299142),(911,51682885672985),(913,95668115996806),(914,120960574455942),(915,990909028023566470),(916,4161183782),(917,4161183766),(920,544994934244581412),(923,497711744852530023226852311088),(928,4464598501331610968100),(930,990909029164687508),(932,64382089016960940734840968),(935,58337570675921678262050950),(937,1736788),(938,117655663714311),(940,8117526758669373644940),(941,1085498365570318481),(943,12483723329),(951,563017030879158357),(956,42374213577169033840686215346713395232),(958,8818075149170713051174),(964,468424944486260772),(965,9999654948),(966,1135006072613330996),(969,1277980),(971,386269332112014665571836854288),(972,12885925941),(973,69521130536906402029600793),(974,139102516584605),(977,193138594917351635189179219972),(978,94569274712101),(981,833265447134036008),(983,1376296),(985,137455464071358),(990,98967590248507),(991,837761898056687656),(992,4501537032622934736915),(993,8389484636),(994,8523364146487770816665),(995,18777495598732707710884511605890203654),(996,2393579372455478535729482513432585),(997,557137400099465954522739130393),(998,139100771557460),(999,463910896545333273),(1000,2393539760490063061416158186119174),(1001,436896996167753753),(1006,1474612),(1008,4169432557562143842312),(1011,138551351476359),(1012,7416487432919978786868),(1016,16040419373),(1018,140204444393673),(1019,508963939410526255),(1022,84024698282155181391151122),(1023,936859236700323909),(1026,136902688120985),(1027,1572928),(1028,1148524020670529670),(1029,1148522920890466438),(1030,9408924951217289035910),(1031,240186060173051458759321526278),(1033,1638472),(1034,135802438246554),(1035,1148524020402372762),(1037,1835104),(1038,631422266523908223590536028294),(1039,88521223381088),(1040,136903493427353),(1042,1966192),(1043,2031736),(1045,1085473625820471456),(1046,9334975845334053494932),(1047,631424986975536369779744325673),(1050,954858789118541908),(1051,193140408490553001469529890820),(1052,869295894964674705),(1053,9261373532570816012486),(1054,53332152950815),(1055,117110539198617),(1056,47832916869145),(1057,193138595101796555179694358532),(1060,16711868569),(1068,7121298991500185804953),(1069,1697253593662491852804),(1071,36574359983911165934452774),(1072,139104396091436),(1074,56629211275305),(1075,531472588946685983),(1076,2150158270771006118228631549427716),(1077,12148162581),(1078,105565935583377),(1079,140202632503382),(1080,140204444229785),(1081,959372835650158745),(1082,1769950940862922756),(1083,1148554808472903833),(1084,17114800312),(1085,136905708019893),(1086,136905708019881),(1087,101166882299943),(1088,1085473625417818272),(1089,193138594917351632440735694852),(1090,563003286043729945),(1091,117110136447129),(1092,62129319551017),(1093,495453140527923222),(1094,117110136520861),(1096,136905708019865),(1097,9076798002144061595846),(1098,122602056810528),(1099,16980590701),(1100,106113677860892),(1101,7121285486749087375494),(1102,1139545959749345461),(1103,436900846606229533),(1105,16711999672),(1106,17114833132),(1107,10469466165),(1108,8302007727800892956829),(1109,16711999704),(1110,2150158270771006118235229424582662),(1111,544987237797503046),(1112,869294245227577480),(1113,11275509813),(1114,1523770),(1115,86321931657300),(1116,12550865077),(1117,106115422920857),(1118,106115422920873),(1119,9297920205607601184797),(1120,7121132337415466491924),(1121,869289847181066376),(1122,7121258459103539544200),(1123,136903694753945),(1124,436895897662758932),(1125,127008023060646),(1126,47834460618772),(1127,68010047216041584393093256),(1129,139105000104109),(1130,1135009369000615965),(1131,138550947717149),(1132,1107994371125469286),(1133,1409068),(1134,105784588312519601408966686),(1135,14966800539),(1136,130857387475123),(1137,118760745795718),(1138,66527366250532),(1139,3557064724),(1140,9334908288042517389469),(1141,1245208),(1142,999920077515260000),(1143,2072796),(1144,140204713017564),(1145,1148557009375518910),(1146,139104395952301),(1147,17114800344),(1148,9408708773486836031622),(1149,13423386765),(1150,68726725288027),(1151,105011279708182),(1152,65289853292827638014066824),(1153,136902687924377),(1155,68010047053911997807755400),(1156,563003285440069652),(1157,7121285482350571102342),(1158,8892199941072772923526),(1159,138550947881005),(1160,508942496181854240),(1161,140203907399782),(1162,8523395679382683590806),(1163,8301940138067320078360),(1164,1013416030641660057),(1165,531476438915391510),(1166,2292174757820739162940200003551238),(1167,61030076842052),(1168,4169450606599229415441),(1170,905324691983769753),(1171,1085478024068276377),(1172,130857387614409),(1173,7121285486748886106246),(1174,1139531116543770772),(1175,193137991266184144307630505990),(1176,8117540287063797629128),(1177,2150158270771006118239078185058310),(1179,463910896545333256),(1180,56628070391844),(1181,7919255559),(1182,56629009989673),(1183,67627213717540),(1184,11695533009446803488774),(1185,254),(1186,64875145846825),(1187,1062962223813861533),(1188,1260133676137016486613792449665718410421600262),(1189,869299194036486193),(1190,2072827),(1191,563012082338537492),(1192,436896998315237401),(1193,66498963696978244198965396),(1194,328785314934104084),(1195,136905708282057),(1196,3578997135614385790996),(1197,118780872923781789446062112),(1198,47834460659732),(1199,16711868617),(1200,4612194982366395670581),(1201,468421095054409748),(1202,136905708085401),(1203,436895897998303257),(1204,436895897998499869),(1206,4169450606599229218833),(1207,508966137225617444),(1209,46730989215763),(1210,508960090381426720),(1211,50583374045204),(1212,12349513749),(1213,18777536198219676280431294076728623120),(1214,16577650823),(1215,959369537316626589),(1216,136905708183705),(1217,545000433480687686),(1218,56630687899686),(1219,47832916967449),(1220,94567060217909),(1221,414377898519330836),(1222,4169432588350818648072),(1223,3557105684),(1224,16845807764),(1225,563009333223923732),(1226,139104999874656),(1227,563003285440184340),(1228,139104798777517),(1229,50583239565331),(1230,382835107532316680),(1231,14161453204),(1232,12885385269),(1233,626473224125309804613864857632),(1234,3557081110),(1235,12550840468),(1236,614085967448973804700899147924),(1237,869299194036592809),(1238,792724803010224168),(1239,864796144299262113),(1240,1080990363466801257),(1241,614076597166918514918500335768),(1242,713079154663467799570886598672),(1243,8117346601489669456017),(1244,531478088451285062),(1245,12483272749),(1246,1582191371074175674986433171587076),(1247,990879889287708700),(1248,4169450606599229481008),(1249,4169292949822187536409),(1250,531472590490353686),(1251,905324691513983129),(1252,67626139820100),(1253,436871705521192977),(1254,414379000178581533),(1255,16980345051),(1256,900812293511520361),(1257,436896998315434013),(1258,382835108740366361),(1259,6912786473),(1260,56629010014249),(1261,12482781213),(1262,4501537038670047518770),(1263,50583374045252),(1265,414379000178581529),(1266,4169401056556357263389),(1267,869291496448458905),(1269,1076422440597127216),(1270,123314344747336099095494722),(1271,1148550411634475184),(1272,9335038892430503157908),(1273,436871705521209361),(1275,9335178521064334794887),(1276,436895898602283033),(1277,46732801286169),(1278,59380540481577),(1279,18610835004355367077211853694760435716),(1280,212947450041573385342862540804),(1282,106115691405447),(1284,53332421550100),(1285,62129588469796),(1286,14610330273065281896514),(1287,973055026870041147377426382884),(1289,12483272769),(1290,67078128689211),(1292,5704802324),(1293,973052910733325468065098907668),(1295,102266662002753),(1296,508944695272267817),(1298,1819515279467397166),(1299,414377899861549092),(1300,17114816570),(1301,9150449851205470584980),(1302,2147688455),(1303,4353900032386247475235),(1304,3837251552646923583513),(1305,1260143205206608170497214324796108801478541316),(1306,468400752277372933),(1307,34636696854548),(1308,64875145715737),(1309,7859258841836089974932),(1310,139104999973077),(1311,106115624075313),(1312,8892344075504718520480),(1313,544987237797502998),(1314,184663529318678545),(1316,3837125451857222836232),(1317,436865108451442708),(1318,153825742405334092676031109087219173867524),(1320,531457194978435094),(1321,468400752277266437),(1322,9408852908468738850976),(1323,2393517471826589274457704316928004),(1324,468400752545832995),(1325,140204712829085),(1326,562997787881611289),(1327,1148557009912217778),(1328,1126035161202991282),(1330,6174711875),(1331,563017031214661709),(1333,468421093242339333),(1334,31434395815928970195705864),(1335,2150158272886626212480041504374800),(1336,51682885484569),(1337,29924234800717893378031620),(1339,59380809400388),(1340,35667149065317487313469462),(1341,2039992),(1342,16980476139),(1343,869295894494970001),(1345,136904701550793),(1346,16980336853),(1347,508967238012108845),(1348,4169459609948582846505),(1349,77078245480485821390389280),(1350,136905707823257),(1351,25088088728324772628398084),(1352,3578997142212260896793),(1353,2040024),(1354,1139531116745236628),(1355,56628405936150),(1357,837768490630062117),(1358,34156213156237184223019041),(1359,508960090515644448),(1361,950328247362166804),(1362,4612122915425703338009),(1363,990909030103941189),(1364,508935898172563494),(1365,563009334029287492),(1367,136903627571353),(1369,118781315505997179472887812),(1370,982944339723124794798035222532),(1371,382819713698390024),(1372,118780098020886115820675078),(1373,973046562987099060803037364230),(1374,12147122197),(1375,463918596079820825),(1376,170158465148612393566655185698163794165764),(1377,1121514519011049624),(1378,563003286044188704),(1379,123160269340827),(1380,463918595274252313),(1382,40878142403238241704746958336320487462),(1383,1148554808674230453),(1384,119988322805682997972582406),(1387,508966138500227081),(1388,486445938924494889),(1390,53331682893845),(1391,16980475997),(1392,59380607639588),(1393,2292182181833754626959051877195782),(1394,486445940065468436),(1395,1126004372998103194),(1396,954846687443263509),(1397,12148170810),(1398,562997787881611284),(1400,9408965512754818982063),(1401,16980590685),(1403,101167217483841),(1404,35667370430758769427931209),(1406,436899746289295377),(1407,62129319616557),(1408,139103993299117),(1409,815249391236620310),(1410,436896994557108244),(1411,139105000054957),(1413,99516339626008),(1414,99516339626068),(1415,139104126631980),(1416,117110539198621),(1417,1121528811319795872),(1418,76170148613695380381835289),(1420,12147916858),(1422,486445940065509396),(1423,544994934244581396),(1424,132507124736176),(1426,16980385949),(1427,50583239335955),(1428,468421093242380293),(1429,486445937917722644),(1430,102816686710932),(1431,16980590797),(1433,136904701288617),(1434,12080128045),(1435,563012082808160292),(1436,47832916992025),(1437,1764762774113387491315339862605828),(1438,810740294588071956),(1439,118780356360881986638880774),(1440,6644285478),(1441,66800973817955370804969525),(1443,132507057365116),(1444,16711950549),(1445,64873736380435),(1446,990879888884989980),(1447,136903627645081),(1448,468403501056442376),(1449,56629009915926),(1450,123616244075262640916799494),(1451,1582206226354241226135316910358532),(1452,117108257234972),(1454,101167217713180),(1455,139104060407995),(1456,119309562454169),(1457,486445937917763604),(1458,10323059695463805380780349652278177498376054030340),(1459,106115020243097),(1461,463922444504834121),(1463,66528037330980),(1464,1108004270019068039),(1465,139103053717532),(1466,508966138097770532),(1467,12483272757),(1468,12482682909),(1470,9224480051020600803506),(1471,9335178536459846762674),(1472,16911966261),(1473,140203773485158),(1474,1135024766324490293),(1475,31435650401693764931584017),(1476,2056379),(1477,1135023666812846133),(1478,121510330073116),(1481,138550545227805),(1482,140203706007647),(1483,1085498367919399057),(1484,132507124990097),(1485,53332622581777),(1486,544992185465511972),(1487,468428243020881925),(1489,20272836534126918031256257510278242310),(1490,468422195707224100),(1491,815249395263643716),(1492,16980345019),(1493,507911),(1494,56630687899689),(1495,531485783086219311),(1496,5354813648654648176182131672875017),(1498,136903493329049),(1499,153825908883399166913718010793817719160838),(1500,139104999047212),(1502,1121495824964231321),(1503,10256772556582583205911),(1504,139104999874588),(1505,139102516633628),(1506,959366236700418077),(1507,959366236700909633),(1508,12885336109),(1509,46733740908581),(1510,99517144965148),(1511,46732801359877),(1512,436899745752399889),(1514,544986138151559204),(1515,99516071190556),(1517,544996584988418116),(1518,193140711459882176623574925321),(1520,1139548159443837101),(1521,1139548158436941981),(1522,508960089911697440),(1527,68727664713805),(1529,4464440855001540362265),(1530,4353845979294980358182),(1531,414377897445457925),(1532,139104395681965),(1533,17115818627134337308061783499775016966),(1534,508967238012248109),(1535,12080619585),(1536,138550545711169),(1537,7248609347),(1538,139103321940125),(1542,837753101963763736),(1543,102815679848500),(1544,118781315506010373612421124),(1545,4464620998986635198472),(1546,756671265435557895),(1548,106115020071065),(1549,86321931657268),(1550,17114833116),(1551,56628405993513),(1552,12949938620908582281220),(1553,815249399290175517),(1554,563007134603255876),(1555,531481937547378695),(1556,463922994260287511),(1557,117110136283164),(1559,810740300292562984),(1560,8117526774614976528525),(1566,2393579372455478630316069804441604),(1567,3984965141016317698085),(1568,544994934244581429),(1571,508960090381090833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2189392,get4 s2189392 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2189392 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9c14f82dd0871 0x1cf452d826f1672 0x1e4c0b6816f161a 0x26c582813b01e2) (w 0x11dc20989430126 0x1d3400c843301ae 0x23ac04e881b0c86 0x5bc49740938c5e)) (q (w 0x1d340b68019043a 0x2ae402b40bf82b6 0x231439a81bf0f46 0xb74170873d11b6) (w 0x1d1c2518b27017e 0x5bc3a180270046 0x56c00c821d0d62 0x9aa02bc16d0e9a))) (q (q (w 0xa8c452865f0bee 0xf0a05fc06900c2 0x2fc06682bb04b6 0x1a2c19a833311be) (w 0x250c4a6863f03da 0x121a05fc061057e 0x26d407988e70362 0x1abc35386b50d9e)) (q (w 0x2fc17e874d0032 0x11343a980570ece 0x1d5c04e864306de 0x5bc3a181530126) (w 0x1b9418181630f26 0x640ad821d0d6a 0x1d3440d88eb02da 0xa2c46f839880af)))) (q (q (q (w 0x231415183c312fe 0xa40138023004a 0x104c586840b00c2 0x112433480b0817f) (w 0x1cd40e1875d0c82 0x9c0128b0d017e 0x1d0c0a980670052 0x206c0b1879302de)) (q (w 0x3e63ab840b0826 0x296c49782dd0ecd 0x1cf43b4874d0032 0x87402b847d01f2) (w 0x274321829d053e 0x56c0b680930c5e 0x23ac0b1879302de 0xd435040579036))) (q (q (w 0x3e63a3874d0032 0x4464c788c30e69 0x53e01380231185 0x53c39a89d103b5) (w 0x296c3b382f311b6 0xa5c07c82191286 0x23ac47380d30e86 0x2740498757089a)) (q (w 0x1d340d7888281f3 0x8142f9414f8e8e 0x1d8439c83df0af2 0x78c118826504b6) (w 0x3e4394814f0e6a 0x56c0b680270046 0x58c3c9816f0e86 0x3a447380ed1036))))) (q (q (q (q (w 0x11343a588eb00ae 0x3e60498757013a 0x1d8439c82050bd9 0x8c4132825b0b8e) (w 0x22d20acc33503da 0x96c4a686670d6e 0x76a0acc33502b2 0x6be39a82bb1296)) (q (w 0x1da2102c8cb0eb9 0x190c0d7815982b2 0x239c14180930eae 0x9944d841af8606) (w 0x81210ec1e31196 0xaea135c0270ac6 0x1d8419a833304ca 0xc0c14b81af04d6))) (q (q (w 0xa0c04987570c86 0x9c011821c835f 0x78c1948158843b 0x53c39a821d03ca) (w 0x3e423e81af0e52 0x190c013802311ce 0x54c0498757013a 0x206c0b7874302da)) (q (w 0x23ac02b80ed01d2 0x8c01388b081f3 0x9c2b48204829f 0x184c2958a1a82b3) (w 0x1ac437e83630a92 0x70c0ed82190d4a 0x1d1c3a68019127a 0x53c39a8159040a)))) (q (q (q (w 0xdbc22687531412 0x1d5c317809d004e 0x1d0c0ad816d0126 0x3b4074881b02de) (w 0x3e439e88eb00ae 0x1d641df89a880af 0x44a074c0c70996 0x31c033812b134e)) (q (w 0x173c2b086fe829f 0x17c2ed85a30e42 0x19544a280b10cea 0x9430f8aeb0892) (w 0xa4013874d0032 0x102c446858100ce 0x1d9c24a80c70eae 0x5b41d3814f099a))) (q (q (w 0x18bc05f873502b6 0x11f407480930eae 0x1d0c0b18793013a 0x54c475881b02de) (w 0xe6414740b18c86 0x12ec095848d017f 0x11f420580c70162 0x1e4c07c873d00ae)) (q (w 0xa4012815302c6 0x23ac04e881b0c86 0x26a202bc0930eae 0x12a058c64306b6) (w 0x1cd4151844d004e 0x15c058809b12aa 0x1d5c04e844d0e96 0x12e475839d0126)))))) (q (q (q (q (q (w 0x2c619383051631 0x250c514863f081d 0x28aa074c029060a 0x26c058823103c6) (w 0x190c013802301ee 0x26b2058c80711d6 0x2c401380230072 0x1d5c04e844d0e96)) (q (w 0x15c19382310126 0x201c074880711d6 0x12e04987570096 0x12c2138485017d) (w 0x2742058029004a 0x2fa025c0930eae 0x1254213850309b6 0x102c01480250163))) (q (q (w 0x206c0498757013a 0x2a7c1668760817f 0x190422484db07aa 0x19c0148027004a) (w 0x20ba074c40b1036 0x1cd451c894517f6 0x2234382862315d6 0x221424c8793018e)) (q (w 0xeac1f08c1d0ece 0x136c1ea85030a0e 0x1d3400c80250892 0x206c03380290e8e) (w 0x3e607486ff0816 0x26c15189550e69 0x3e430f828f0512 0x2fc07486ff0ace)))) (q (q (q (w 0x1d2c02b862f11d6 0x24c3ab809d089a 0x2c444a940bf8096 0x1d9c4428793018e) (w 0x112426d83d5183a 0x19c014802512fa 0x94058840b1036 0x15c475881b0052)) (q (w 0x24c3ab809d0816 0x18405f81970096 0x97c107404b80ce 0xe9c3b085b503f2) (w 0x125425d84cb12ea 0x83c0fc83a68163 0x161412f80bf928e 0x140c4ba84db0ec2))) (q (q (w 0x13bc3b440e98162 0x18403485570b0a 0x27043b040f980ce 0x8c412d825f13a2) (w 0x3e405f814f8e96 0x155c05880e90ce6 0x1d2c033806100d2 0x24c3ab809d089a)) (q (w 0x48c16740bf9036 0x136c22489a90c3e 0x1d841068211153e 0xa401285b503f2) (w 0x1d2c3ab840b1036 0x136c4be844881d3 0x48e0148025153e 0x1d842de80f9074d))))) (q (q (q (q (w 0x165c0a780e90246 0x155c46d80b1017e 0x1843f382dd05e6 0x102c321806900ce) (w 0x1d5c04e844d0e96 0x1d9c17a87930126 0x1122058c81b0e7a 0x12c05840bf8c7e)) (q (w 0x186c22c40b180ae 0xa401288f10cfa 0x29f41d340e980ce 0x102c07484b90992) (w 0x24b2074c0930eae 0xe9c1ad81b50f16 0x16ec2d985b90e72 0x2c407481230ec2))) (q (q (w 0x1d2c20580571036 0x24c3ab809d089a 0x2dfa025c04b0e7a 0x21bc22486870c4a) (w 0x944a1894d0c7e 0x136c058c7570052 0x125447740e98a06 0x15c04980e901f3)) (q (w 0x1ffc20e40e99036 0x2e9a091c0290046 0x112430f838d0696 0x8c012812307fa) (w 0xf6426d84a30052 0x1d9c2518ac50a12 0x15c049875701d2 0x1d4c321809d08fa)))) (q (q (q (w 0x1d9a074c81b0096 0x9405884491546 0x1d5c4a1863f0052 0x53e07c87668247) (w 0x48c26d8ac50a06 0x250417f41238166 0x5663a3801903fe 0x1d4c07481230e79)) (q (w 0x23ac40d80570096 0x2af439e404b8126 0x53a02bc04b04de 0x20d2074c41f132e) (w 0x199c02b80e914c2 0x9d42ab89430c7e 0x1d5c025826d0c2e 0x1a403380610126))) (q (q (w 0xa94148404b9036 0x12c049c0c500af 0x12ec26583a681d3 0xf7c12385f28247) (w 0x23cc33e87610b2e 0xb543b38b8d0cb6 0x19c15f82d7063e 0x2c643ae880700d2)) (q (w 0x6439a89d106fe 0x119c3a587470e9a 0x31404e84510eae 0x3a440d804b1286) (w 0x3a602580c50d72 0x201c07482ab0e79 0x56e07487e71286 0x4ac027810f074d))))))) (q (q (q (q (q (q (w 0x1da2091c1230262 0xdfc3ae81230bb6 0x60c3a482af0e6a 0x1e4c2ab88db0186) (w 0x6417a82dd05e6 0x9c01187470e9a 0x1a403380610052 0x1d5c233874b1036)) (q (w 0x1cf404e804b08a2 0x1da2091c15b01d2 0xf7c11a419794b6 0x236c2ab88c115ba) (w 0x65c3c982f105b6 0x206c034806700c2 0x27402584670e96 0x1d9c0ad80e90e7a))) (q (q (w 0x19645d140e98246 0x1d3400c84dd0d3e 0x8cc0eb41238e8e 0x2e1c06e81730f46) (w 0x7c40918a430a06 0x2ec0538135174a 0x15d416c81a911ce 0x9407f82af0e6a)) (q (w 0x8c3a3874d0032 0x19b43a980e71036 0x1e4c02581830642 0x22ca091c73901d2) (w 0x8c09180fb03ca 0x48e04e804b004e 0x75c0ec80750079 0x643558699037e)))) (q (q (q (w 0x1d40ec415b8e8e 0x253432f419783ae 0x3fa091c1230f26 0x9439e8c1b054a) (w 0x22cc0d7c1830046 0x9407f81e50096 0x12c0c180270046 0xabc407873483c7)) (q (w 0x640d7881b03c6 0x3a43a987470e9a 0x12c04e845b0e96 0x12c0d781230eae) (w 0x196c46941238f26 0x12f426789f683c7 0x16dc5af42058cb6 0x26842ab89f1074e))) (q (q (w 0x1841028131009e 0x1cf44a1806900ce 0x8c01280ff0552 0xaa439e89890096) (w 0x8c01280ff100e 0x24f446c42058096 0x9b430f8aeb060a 0x81439a82b9051e)) (q (w 0x9c011802501fe 0x190c403804b0052 0x84632d89a2840b 0x7e45af8121058d) (w 0x82409741218b6e 0xe9c25e810f0cfa 0xc142ab8be30242 0x1cd410881218606))))) (q (q (q (q (w 0x196c034806700c2 0x8140a988071286 0x19c0308120825f 0x201c4a1865b00d2) (w 0x8c09781df040a 0x3f40a98807004e 0x48604e804b040a 0x8ec39e860b0e69)) (q (w 0x4be19382e505a6 0x155c59682e50e79 0x48439c812f060a 0x184102815301fa) (w 0x12c04e806900ce 0x48609188070f26 0x22cc09289c70e95 0x250c01381e30ec2))) (q (q (w 0x1d4c504809d01f6 0xb9446d88e701d2 0x12c60d881b0136 0x1e4c0918121100e) (w 0x12c60d828e8243 0xb5c3cc873d15d6 0x1e4c0908767100e 0x49644a84488247)) (q (w 0x11cc1b7857502b5 0x21a40df87fd0866 0x1b1456888e70176 0x1d3400c869f0e02) (w 0x39c04e86430e8e 0x128c317899b04de 0x6bc40d81210ece 0x1d4c02587930246)))) (q (q (q (w 0x128c3e1412f81d2 0x1d9c40d80e90ea6 0xd4c3a9415b8242 0x10044ee41df81d2) (w 0x77c097865311fa 0x216439a826f02b6 0x1d9c31782f311b6 0x206c07487530242)) (q (w 0x48c0258793035e 0x116c34d874a825f 0x277c2128757050a 0x2743a68019025e) (w 0x206c07487530946 0x48c0d781210ece 0x155c502804b0f26 0x1d9c09181af05ba))) (q (q (w 0x19c03087930242 0x492090c04b00d2 0xa2c07f861f02a6 0x2e41fe873d054a) (w 0x1d5c464841d0136 0xa4011802513be 0x206c09084a50096 0x227a091c0e90ea6)) (q (w 0x1d5c31f841d056e 0x48c403894313be 0x4842528029004a 0x48e07487531036) (w 0xff41ff80bf0ead 0x112205fc029004a 0x94092c63f133e 0xe34239412f8052)))))) (q (q (q (q (q (w 0x2fc20f809b025e 0x227c28484db07b2 0x250c17381690e7a 0x190c0148023100e) (w 0x206c09084a5013a 0x48c1a580e90ea6 0x48c5b3804a8247 0x12944bc8976825f)) (q (w 0x12c15280e90ea6 0x48e090881b0246 0x229427783c109a5 0x94224894311de) (w 0x48c3ab415b8052 0x2bac171876702b6 0x454097861f0c4a 0x1d2a091c0e90242))) (q (q (w 0x274c3ab845b12d2 0x12c04e81230e7a 0x3a43a9881b0242 0x29740a7841e8097) (w 0x53a04ec3ff015a 0x26c1ff841f15da 0x8c01282a501fe 0x274396804b031e)) (q (w 0x29042b68760813b 0x108424a83730e96 0x12c3c98189083e 0xffc31780d7087a) (w 0x1d82074c71f09b6 0x1cd44e8857b1482 0x1d842e985528243 0x15a42bd83fb0eba)))) (q (q (q (w 0x26c38287350242 0x624014802701d2 0x23ac38f84db0096 0xa0c04e8793035e) (w 0xe3428a838e81d3 0x277c1a5834f0e96 0x12c0148023092a 0x1bfc18185428243)) (q (w 0x17ac2e3858d0d1e 0x250c28f83d90b46 0x1d2c520876101ae 0x11e41b7871f09b6) (w 0x48459287670a3a 0x1c7c21e84db01d2 0x6240d788eb01ae 0x18bc321809d0f26))) (q (q (w 0x10cc20982830096 0xeec1fc409d87fe 0xb5c5b0855681d3 0x1cb4034806700c2) (w 0x2c2c0c28101005e 0x8c01282ef0f26 0x201c017872d0096 0xb4c58c4121813a)) (q (w 0xe9c04d85b70e72 0x2cbc24a84b512ee 0x12c4a686790cf6 0x4843b3809d100e) (w 0x9422b88ce813b 0x13ac05841218046 0xb8c3b387571286 0x412058c09d0096))))) (q (q (q (q (w 0x9422b818f054a 0x2bac61141238046 0x2743ab81230162 0x3a452a40b18096) (w 0x188424a812d0baa 0x114c20f81130c4a 0x110c05f886f0892 0x250c275863f0a96)) (q (w 0x19c0308029004a 0x12c0c4809d0eae 0x2c63a180b10f26 0x944a184eb0249) (w 0x2c404d87570052 0x1da2058c04b013a 0x1cb422b844309d6 0x2743ab80b1005e))) (q (q (w 0x2760258029004a 0x102c225897d16e1 0x19c04e88350096 0x472058c06100d2) (w 0x57c07a86170072 0x23ac06b843b087e 0x12c3178153031e 0x222c06a88ea817f)) (q (w 0x70c2b4818f017e 0x8a439a86ff1056 0x1a3c462863d0b8e 0xe7c31381fb0d16) (w 0x199c18a862d102e 0x9c011855715d6 0x1d5c034806700c2 0x2fe3c9804b0162)))) (q (q (q (w 0xa8c47583130e69 0xc0c4c340e9854a 0x63c1528106823b 0x1e4c17180be820f) (w 0x117c61840bf8ed2 0x13040c48b0d0eb2 0x10ec1fe80bf1152 0x41c47580d70c5e)) (q (w 0x1a4033809d106a 0x1d5c011804b00c2 0x8842a340bf8162 0x15a45a986150b16) (w 0x3cc09d80e90386 0x22e44d3809b06ca 0x18bc3a3874d0032 0x20d408388eb01ae))) (q (q (w 0x1840348067013a 0x1cd405887570096 0x236c0118027118a 0x184034855705ee) (w 0x1d0c3c982e300ce 0x3a4588855681d3 0x1a4033809d106a 0x19942d0412380c2)) (q (w 0x44c4c3829f1286 0x4ac09182bf04ea 0x3a42608189161a 0x35c31780bf09b6) (w 0x20d43a1810711d6 0x1840348067013a 0x2c43ab80230096 0x1d9c4a68a3c817f)))))))) (q (q (q (q (q (q (q (w 0x27441a804b017e 0x2fe030806900ce 0x3a63c981611605 0x1a4033888d1069) (w 0x90c57580e900c2 0x2fc058875701ae 0x20fc39640b1813a 0x19c04e88350162)) (q (w 0x1e4c4ed806100d2 0x118c0628101030a 0x20d405f80b10e5a 0x1840118025013a) (w 0x276025806900ce 0x2c604e82db0e79 0x2fe0118025120d 0xb643b385bf11b5))) (q (q (w 0x1cf4058879305ba 0x1cd2058c8b5013a 0xb6446d8919131e 0x26c06682d10e86) (w 0x22d404e873d0096 0x273c1d340b18162 0x236c02784c71602 0xb7416c81290ece)) (q (w 0x12c0c488b500ce 0x2c6058809d0e7a 0x229a074c09d0ebd 0x22d407487430162) (w 0x233a058c09d0e7a 0x2ac41a872d08c6 0x18401180250172 0x3a604d806900ce)))) (q (q (q (w 0xf243d1807d0701 0x3745ee8bcf069e 0xc0c395872901b6 0x1cf413787470e9a) (w 0x2b7c3b34107813a 0xd3c59b859713be 0x27439e8c410362 0x2744083882b0ec2)) (q (w 0x9407f82af0e6a 0x4843ab81890046 0x245c3a587430e5a 0x7ba07fc1150096) (w 0xbcc3b384c7105a 0x18439680ff0e72 0x1d0c0c4809d0e7a 0x25cc0ac40ff8096))) (q (q (w 0x4c41e2810900a2 0x1d9c263867f0256 0x1d0c0c4811500c2 0x12b424e893280a3) (w 0x1d3400c85971326 0x145a083c5810e8e 0x96c15d8333062a 0xe9c0fc8107041e)) (q (w 0x424087804f12e6 0xbcc095813111b6 0x190c0308051024e 0x1d0c0c480b1057e) (w 0x2cc47380e70096 0x13e04e873d01fe 0x17ca028c49d0dad 0x5644e887610b36))))) (q (q (q (q (w 0x236c06d83e907d6 0xf640d48a43074e 0x148c39a84db09d2 0x8c407d82af0a3a) (w 0xc543ab83350666 0x16041fd89430a96 0x62408a80b1057e 0x104c066804b0e86)) (q (w 0x1cf4027809b11ce 0x14443440ff813a 0x290c46d80db02b2 0x1cd426d81a90342) (w 0xebc24a80170a3a 0x25dc46680fb055e 0xc543ab833307fe 0x1d1c3a680190a96))) (q (q (w 0x62408a80b1057e 0x104c066804b0e86 0x1cf4027809b11ce 0x5e3b480ff013a) (w 0x13e23180c3017d 0xcd4199825b0575 0xbcc46d830300a3 0x23ac3e586430312)) (q (w 0x20d46028767009e 0x1840348067002e 0x9bc02580b10e86 0x236a00bc09d0e7a) (w 0x1e4c07482f10222 0x9c0118743002e 0x5e04e873d0096 0x5c04e848b0e79)))) (q (q (q (w 0xc8460287e6809f 0x2740588017009e 0xbc47540178096 0x18e2025c75308e2) (w 0x5c3b18029004e 0xc5433381ec809f 0x27ec43d873c813b 0x1da400b87630c6e)) (q (w 0x35c0b780f48163 0x2ccc55f86fe817f 0x3363a580170ec6 0x5c3b182b103c9) (w 0x1cd4013c0270046 0x12e232804a81d3 0x3fe00b816b1285 0x5c3b182b50c51))) (q (q (w 0x41e40380ff0e5a 0x744564822d0eb9 0x42600b87630052 0x13c37f8ac901d1) (w 0x3fc01c80be809f 0x3a602780bf900e 0x257207fc1090e69 0x336066873d0166)) (q (w 0xdaa084c8a30dfd 0x175c37f410f8a7e 0x4862a786fe8223 0x1bfa091c5550dfd) (w 0x14fc27a41258aa2 0x4ae32086fe8253 0x1bfa097c63d0dfd 0xd9c37f41318bba)))))) (q (q (q (q (q (w 0x53e45586fe8277 0x1bfa0acc9ef0dfd 0x238437f415b8ce2 0x58654186fe82bf) (w 0x1bfa0b5c9290dfd 0x136437f4185922a 0x6a63e286fe8343 0x8a20d7c53f0f35)) (q (w 0x5c3b141df8a7e 0x1c5a0f1ca93002f 0x11ac4098455019a 0x1a40338461106a) (w 0x78c23788eb00c2 0x204c47580ff002e 0x1154235846f0e2e 0x5a066c01703c6))) (q (q (w 0x2c43d740ff94f6 0x19c41a802f100e 0x203a058c06100d2 0x206c3a3874d0032) (w 0xab43ee87af019a 0x2c4475801701fe 0x1840348067106a 0x644b288128033)) (q (w 0x5c05888eb0bd2 0x2b0c05f87168033 0x1e4c5758bbd11d6 0xa417787e705ae) (w 0x19b4066881b002e 0x11a448040618642 0x5a40b7879311d6 0x5c011802502a6)))) (q (q (q (w 0x62011c0cd1036 0x113c31d406180c2 0x9600b8029004a 0x253454585c71511) (w 0x5c01189430bd2 0x206c1ef80190f5e 0x13c4754023819a 0x1c5c00b894310ee)) (q (w 0x8c4038019004a 0x13e15388788047 0x250c43b80e911d5 0x8c0058061100e) (w 0x1c5c00b80cd1036 0x2a4a011c019004a 0x244c56488eb08d2 0x1ebc00b80291286))) (q (q (w 0x209400c80250e2e 0xbd43ee40238046 0x5c3fa8942804b 0x5e01188130032) (w 0x9c00b81d1020d 0xc5c3474017802e 0xa8c19c40198bb2 0xbc5e187528047)) (q (w 0x1f7440382e7100e 0x2a013c8070ebe 0x2bac446402985c6 0x1d4c177879305ae) (w 0x26c5824061805e 0x227431f828f0e2e 0x2dcc16a88b515d6 0xbc3a98349097e))))) (q (q (q (q (w 0x9c4778943002e 0x1843ee40278642 0x9c005406185d2 0x22dc392402780c2) (w 0x5c2098793171a 0x23ac33682e700c3 0x2f143ee4067804e 0x23ac336806100ce)) (q (w 0x2ac5254067804e 0x2c6226844080d3 0x28ba05fc4650859 0x6b439840cd86c6) (w 0x3fe00b872281d3 0x88a083c017044d 0x5c044416f802e 0x78e00b82528113))) (q (q (w 0x9620f2c0170741 0x5c40441ef802e 0x7ee00b880a83f3 0xe6a102c0170589) (w 0x5c3a74209802e 0x84600b8348841f 0x238a10ec0170745 0x5c1a24223802e)) (q (w 0x8a600b8726844f 0x95a116c0170db1 0x5c0374235802e 0x90e00b842880df) (w 0x23e2129c0171019 0x5c3874257802e 0x9ae00b835c84b3 0x123a144c0170e49)))) (q (q (q (w 0x5c022428b802e 0xa4e00b889a808b 0x6f214bc0170621 0x5c40e41bd802e) (w 0xade00b845c8557 0x243215cc0171215 0x5c49542c1802e 0x76410081da802f)) (q (w 0x86403a8b568403 0x276409e893916a2 0x70c13781fd053e 0x53e238814e80eb) (w 0xb2a162c1bb0245 0x2b7c4c542cd820e 0x8e41838326859f 0xbfe088868685fb))) (q (q (w 0x5ba08bc117064d 0x43414b430182f6 0x81e107822d040e 0x1a22107c5e910f9) (w 0x21e214bc12f0222 0x62c0fc4311856a 0xf92189c2530662 0xca61d483570e16)) (q (w 0x1a821a2c2270859 0xd2638181db0066 0xc4e12f82a50625 0x275a064c1150191) (w 0xd76472893706ea 0x23ac1b2c027100d 0xdae108824286cf 0x206a1b9c46b1035))))))) (q (q (q (q (q (q (w 0x2d2440d437592ae 0xae613282b88703 0x2b1a1c7c24706b1 0x61c16685d9013a) (w 0x643338af10c3e 0x660f7818900de 0x206a037c45f1035 0x11bc40d409d8312)) (q (w 0x7be231881a8313 0x206a166c50b1035 0x130440d4399898e 0xe7e261881a8737) (w 0x206a1d0c4c51035 0x13a440d43a389d6 0xece276881a874f 0x206a1ddc50d1035))) (q (q (w 0xfbc40d43bf8a1e 0xf161f8881a8787 0x206a1e4c5131035 0xfb440d43cb87ea) (w 0xf4e28a881a87a3 0x206a1eac46d1035 0x115c40d43e988a6 0xfb6225881a87d7)) (q (w 0x206a1f7c5111035 0x12cc40d418f831e 0xfd625a881a87e3 0x206a1fdc4b71035) (w 0x5fc40d440589ce 0x5f60be881a82ff 0x206a0bcc1791035 0x63440d41918322)))) (q (q (q (w 0x1036291881a831b 0x206a207c5191035 0x146c40d44218a3a 0x10a6290881a884b) (w 0xfda215c4f709e5 0x13dc26843f789ee 0x10e627b84d2886b 0x64a0cac4f70329)) (q (w 0x18c022419389ee 0xde2be8036808b 0x1a6a031c1a50339 0x18d404a419d8de2) (w 0x10fe1568646812b 0xdda221c6331879 0x18cc3e443778c6a 0x1084045840e8893))) (q (q (w 0x2c609d80b08117 0x103e1e281910851 0x1c62145c3d50515 0x1c4437d86e106c6) (w 0x112e27186f10e26 0x1102226c9791325 0x110631f83a307d6 0x45a227c4910225)) (q (w 0x1bc441b411787fe 0x1156378884288a7 0x26f20a1c6f10285 0x1bc435044578de2) (w 0x1176378870088b3 0x1aba22fc6f11105 0x1bc402f44618de2 0x118e37886b080bf))))) (q (q (q (q (w 0x1a92232c6f10d69 0x1bc41cb44698de2 0x11ae37886e0872f 0x22b2236c6f1141d) (w 0x1bc452b446f8de2 0xdb6378836c88e7 0x2932185c6f10615 0x1bc449744778de2)) (q (w 0x11f63788a8e88f7 0x27b2243c6f10f45 0x1bc4126448b8de2 0x123e378858a849b) (w 0x1822248c6f115c5 0x1bc40b944998de2 0x12a63788b5482e7 0x29ca259c6f11675))) (q (q (w 0x1bc422144b58de2 0x12de37888688887 0x7c225cc6f11581 0x1bc422441f18de2) (w 0x12ee37887c68893 0xf6a260c6f11419 0x1bc41bf43db8de2 0x130e378894886ff)) (q (w 0xd2203ac6f100e9 0x1cc1b643498de2 0xd5c37a845c86db 0x4ac20580b0898b) (w 0x4ae09782fe8163 0x41a17fc3fb0f25 0x5e00b83310322 0x115211ac2350c05)))) (q (q (q (w 0x5240d58233047a 0x70c01c87cf0ad6 0xe461e1839087f7 0x2dd2263c5af0ba1) (w 0x132e2d186750c1a 0x13360bf819101fd 0x1702268c1e30c01 0xca21cec39d074a)) (q (w 0x17cc56b801106f2 0x6b411f81dd0a7a 0x5fc12c43298b4e 0xde615183310666) (w 0xce2194c56d0651 0xc640fc82590322 0xcde12c8336874b 0x13941ab86f70e41))) (q (q (w 0x14f41ef83dd0022 0x17b40ee805d026a 0x15b42d383290be6 0xca6444823f035a) (w 0x10f21eec2ad10f1 0xedc214443d81b6 0x1c422143b78842 0x134e2b38af88887)) (q (w 0xe5a26cc1bb0249 0x1074351849f095e 0x184c2948013014a 0x14dc58e853d14ee) (w 0xd0224fc573069e 0x4fc10f891f0bc6 0x15142af837d06f6 0xd3c5b589c5130a)))))) (q (q (q (q (q (w 0x2b921bdc3610a4a 0xa7a1bec56d0b46 0xae1378b510056 0x6fc22a8ab7090d) (w 0x7740ec82370492 0x40c537424982ea 0x100c05083af1412 0x12be01987e0875f)) (q (w 0x8dc22a8abb08c5 0x5d412481db0346 0x9262b884af1652 0xa642818141091d) (w 0x3ac07781f1053e 0xee408184ba81df 0x282c1d780ef1412 0x12bc594823703aa))) (q (q (w 0x3be31782490ae2 0x11dc2f98a330bd9 0x10745108298875f 0x1004504849701d6) (w 0x9242578459075e 0x75c0d18b4b0d32 0x15c43178b2901de 0xd542118b9e81d7)) (q (w 0x34c34b40b7816e 0x3be43a8c110536 0x116422a86fb0199 0x17ba066c0d701aa) (w 0xdb4079424989ca 0x914365436d81e2 0x76c100824e848b 0x1ee03d84fe8403)))) (q (q (q (w 0xa5630b82950875 0x93c0d581490d29 0x1ec28143af83aa 0x7de0fb88da80f7) (w 0x1db2090c3470241 0xee63d587750546 0x2092211cbf90f49 0x135404a44778ada)) (q (w 0x25603d83ff083a 0x22bc4ef837109fd 0x1ec0b9850286e3 0x101c06d843a87ff) (w 0x31e0638288891f 0x13560c683c50851 0x5f60c6817d01fd 0x4120c6c4850855))) (q (q (w 0x1932082c04707aa 0x136c44f44e78312 0x11c1ea839089d3 0xef61de867c8723) (w 0x1022022c3f30089 0x50a04bc09701ae 0x29e44dc854901b6 0x62446341438c6a)) (q (w 0x1a1c2e3854487e7 0x632204cb6b09b6 0x1f412644eb82a2 0xcc40bf816e80fb) (w 0x15fc518424d8666 0x13be13c87c089db 0x1f62f6807d0bd5 0x36006801303b1))))) (q (q (q (q (w 0x100c009cc250971 0x194c22e44b98c26 0x24406f44f38ca2 0x13f427d8095083e) (w 0xb4405e4095977e 0x107420f80150122 0x116435e86c3177e 0x13d60178bd100b6)) (q (w 0x311a27bcbb11825 0xd40fa44f982e2 0x118c22c86d50d2a 0x9bc4d28729027a) (w 0x13ee184829c83eb 0x2fdc473450b80b6 0x14364cd8695167e 0x5c41f181fb0ef1))) (q (q (w 0xb0a125c0710496 0x1c6425b42c38b8e 0x57418483268a1f 0x144e1838bae8a23) (w 0xf3220bc587082d 0xf2c30143cd8ac6 0x7b40c6868e8a2b 0x10aa0f6c06b062e)) (q (w 0x115a0a5c48d0296 0x65c066442b8152 0x21d411081a3053e 0xd8c37c80ef0d2a) (w 0x70c2b089d71696 0x58c05485750c5e 0x210414a829e81df 0x115e0b18974852b)))) (q (q (q (w 0xe8c307840f03f1 0x129c25a440f87d2 0xa1404f80490a72 0x2a7c24d84e28093) (w 0x27e389816308ae 0x115e24880b3163d 0x22d2246c2d90fb9 0x126e46d82d90f9a)) (q (w 0x1d4c24d879d0fb9 0xb0e16183348937 0x1f7428bc2d91169 0x146e5cb83f68a33) (w 0x10742018401096d 0x147e24b841c8a3b 0x14860ae817108c5 0xf84240c4810a0d))) (q (q (w 0x120428443e195fa 0x148e20b846a8903 0x9621f6c3ed1125 0x14ae19983390632) (w 0x14941a783530931 0xa940c783328933 0xc5c12a83308a63 0x956157852b04d6)) (q (w 0x832295c31b0591 0x132433b453f83c6 0xd8431884088a87 0x236a204c5770a4a) (w 0xc54344425f84be 0x894092454b8cce 0x153e2538a66844b 0x12dc0508a3706d9))))))))) (q (q (q (q (q (q (q (q (w 0x2ca45f784b1093a 0x277c00a80bc8143 0x5f421440bd92ee 0x15462bc89c086db) (w 0x1e4a2a9c5ab0bd9 0x155e00585558732 0x10d610481e50869 0x22d22b3cbb506cd)) (q (w 0x15f645c857385c6 0xfdc0438065039d 0x2b32032c6031642 0x12ec5db40878c66) (w 0xf0c1b645858b36 0x161e315898286db 0x2fba2c5c8f511b5 0xde22c6c3531392))) (q (q (w 0x2ec5354379874a 0x165611f8a86874b 0x28022cdc4690e19 0x272a2d0c56b146a) (w 0x1bf434a8469001a 0x17c02c45ab8df2 0x5ec04481ec80b3 0xa94199833104d6)) (q (w 0x141a0bdc65b183a 0x18fc4a141ed91ba 0x6c400680748b63 0x1d644088da801b) (w 0x250a2d9c18f054a 0x8b419a45b58746 0x2efc36383968b73 0x162440345bb8802)))) (q (q (q (w 0xd0611e83408b7f 0x24f418185310fb9 0x8fc1a0453184ea 0xecc2dc88da8683) (w 0xc0c298868f05b2 0x9d449e8807031e 0x250c2b085c70b12 0xa7c24988ea8a63)) (q (w 0x1a3c1d182750c5e 0x15842e385311286 0x9d449e83030386 0x140c24a8c1c8927) (w 0x1a3c26d88eb02c6 0x24f418185610b8e 0x2c4a1849304ea 0x28d4066453185c6))) (q (q (w 0x12bc2838a9f0bce 0x129c3cb44af8386 0x26ca2dcc7a111fa 0x125402985b9018e) (w 0x17242f385e509fe 0x31e11881d10c86 0x1b740638823075d 0x17c23181db03b2)) (q (w 0x15a40a9816d01da 0x31e40385610386 0x16e60198b9b14d9 0xcfe19f83430a91) (w 0x1c1c1f380390401 0x12bc02f84610dba 0xc3428383ab0b72 0x13fa100c1c3067e))))) (q (q (q (q (w 0x17842f380c701f2 0x76c0ec86dd075e 0x5b4076805f08c6 0x2d2c34784db0402) (w 0x162415f85610b8e 0xc0c49d829f128a 0x124c13a893d061a 0x18bc2b481c3067e)) (q (w 0x1e40ed40c78a62 0x23aa039c17300e6 0x148a063c943018e 0x1c4425384a3012e) (w 0x7b428484810e26 0x195c48e409781ae 0x150421b86190a0e 0x12ec51a40ed8b92))) (q (q (w 0x251407689b90286 0x24f4186893b053e 0x17240e1833f04ea 0x16fc0bd87dc81db) (w 0x24f418182db0052 0x250c063849304ea 0x3e62e4891c8053 0x50e3f282dd109d)) (q (w 0x9d42058525010d 0x211a043c63f0386 0x50c04380d181a2 0x119c01540879832) (w 0x70c60c81830fba 0xb743ef402b8186 0x11440a141739066 0xac0b9837f010e)))) (q (q (q (w 0x24ec3c98c1901a2 0x15a40e1833f04ea 0x250c01485bf0c5e 0xffa015c493018e) (w 0x196c34784db15e6 0x21e07385610b8e 0x178c46d83130f3d 0x15343c682e10a12)) (q (w 0x1e8432a84a30ede 0xaac3f540d1857e 0x1ef428485970bc6 0x1fb432a84a30ede) (w 0x171c5ca83fe8287 0x112a0b9c30d0606 0x11bc28380ed006e 0x25142e480f90b76))) (q (q (w 0x24f4186893b053e 0xde0e1833f04ea 0x128401b882b10a5 0x236c0b984a3092e) (w 0x60c60c814305b2 0x16fc043802b01a2 0x39c4a1802900e6 0xc0c1868493018e)) (q (w 0x16244a2893d1276 0x15840e185690c5e 0x1e4282402984ea 0x236a015c3e30be2) (w 0x344c74037841a 0x9bc0fe893b0386 0x1ce0a08410801b 0x1e610f82210e51)))))) (q (q (q (q (q (w 0xde2043c0ad12ed 0x8bc09440c78546 0x3b61f5842081a3 0x103a07cc3f90851) (w 0xe8c1f4813b1076 0x4e422c4143825e 0x2d4c11e82330d32 0xfec2b581490356)) (q (w 0x4e60e180390f9e 0xd8c38f8141061d 0xbc30a82750a92 0x52611086eb0df2) (w 0x35422a823d0691 0x1a541108149053e 0x67c0e18b4b0356 0x152406b836281ab))) (q (q (w 0x1be406a8b410532 0x2d2c0d5819f0d2a 0x21d40a440d58386 0xb40668b53053e) (w 0x3540ec819700ba 0x15a45a585610272 0x292206ac62f0386 0x122448441398066)) (q (w 0x97446d41498946 0x5ee2de88da82e7 0x236a0cfc21311b5 0x7fc2e141ab84b6) (w 0x8360ff85c48403 0x236a109c5b711b5 0x98446d423384a2 0x82e10588da847b)))) (q (q (q (w 0x236a026c04d11b5 0x78c46d4251936e 0x81610288da83c7 0x236a116c22d11b5) (w 0x26ac46d425b9056 0x9865a388da84bb 0x236a14cc2ab11b5 0x14446d41bd837a)) (q (w 0xaae4cc88da80a3 0x236a186cb0711b5 0x2fe446d4207840e 0x5e00b88da861f) (w 0x236a189cbe111b5 0x7fc24d434989a2 0xde629f88da83ff 0xc321bfc85911b5))) (q (q (w 0x9c475430d8cba 0x1e540d7876a8747 0x250c0278566835f 0x7c4294851c8757) (w 0x14f44b1853b0b4a 0xd5424c43af9416 0x32e06588ea87f3 0x10fa1fdc5970d99)) (q (w 0xbc47583ff8bd2 0xeae40383ab0ea6 0xeac1e7c3cf10f6 0x201c45d88b48757) (w 0x23ba205c2ef05c6 0x8240f280c50872 0x1e4c205800b0182 0x1ae43d740c18182))))) (q (q (q (q (w 0x171c27e83588413 0x20942ac82471222 0xa7433581bb09ea 0x162416a83050536) (w 0x187c3118945100e 0xa3c45a82a504da 0x177c1a389a70522 0xeac413862f0412)) (q (w 0x30451d87530182 0x201a104c211044e 0x269c45a82d700ae 0x204c104800b0182) (w 0x100c052841e80af 0x9d402d8a50814b 0x82618a8b768183 0x1ec2148c04f0fb9))) (q (q (w 0x1d4c059898f12be 0x1a343d7440b828a 0x1f740a287530816 0x2d3c4758879054e) (w 0x18dc43e87ae828b 0x73e0e781e68817 0xadc0e780831625 0xac41eb810915e2)) (q (w 0x5160a2863704ca 0x6bc52d80191709 0x1a3406b80ab0ea6 0x244c4c78a970566) (w 0x514205836f06d2 0x6bc4c28780835f 0x102c48982b30386 0x6be1b7814506d2)))) (q (q (q (w 0x75c18182310661 0x9bc2bb81b1127a 0xda448981af0386 0x5160a2840b06de) (w 0xa420d7c2b10f5d 0x2f044194145828a 0x27ec10482db0ea6 0x1f740a288710ef6)) (q (w 0x1a242a588b5009e 0xc640b7875b0c6e 0x79e31b868903f2 0x1ec415880650211) (w 0x5bc3ad814503ce 0x18dc34481f90632 0x4260a2881280cb 0x7e40b780650a29))) (q (q (w 0x19631b86890632 0x19408885c70ac1 0x19631b8647035e 0x1edc3b68aa50f75) (w 0x6bc4fd88ea835f 0x20144af87f50ea6 0x19432d83d70fba 0x2a4a032c1451026)) (q (w 0x13c032810906e6 0x201a032c367009f 0x12e47b804f0096 0x4263c3802f108d) (w 0xba40a2c3ab0fb9 0x18dc4c08752835f 0xc4403241e780ca 0xa46424884e8413))))))) (q (q (q (q (q (q (w 0x1eea15bc04f1341 0x18dc0d788330812 0x22d4333804f100e 0xda448981e7056e) (w 0x12e104804b0866 0x201c02581af0521 0x19aa025c065009e 0x12c32d81af85ca)) (q (w 0x1f72025c04f100e 0x12e032804b07ba 0x13e19983010525 0x41a025c04b1285) (w 0x13e027829304d2 0x13ea032c2dd0289 0x27ec3a940dd81ba 0x19603288b4828b))) (q (q (w 0x41e08381910581 0x2ea20f3c2f30fb9 0x4fc27142098aae 0x33455986da84d3) (w 0x75c00d802d049e 0xcfc02e81d9032e 0x6e2b481c30c5e 0x10ec5a981410891)) (q (w 0xcfc0ea85a101ae 0x152413b86171696 0x27ca016c1c30c2a 0x16ac02c836301ae) (w 0xb40ba81db0436 0xcfc30a82770a92 0x16e2016c1c31696 0x1a3c23d815309b6)))) (q (q (q (w 0xc0c09e8221066a 0xc84016893d053e 0x275a016c5c70386 0x178401640218042) (w 0x15a42b0825f1286 0xb631780210052 0x180c590807107ed 0x15ac0ba821b00b2)) (q (w 0x70c2f0836f0072 0xb400d40cd8b8e 0x17842b08021019a 0x88a00dc25f0642) (w 0x5640d08383070a 0x54c12d40218222 0x204a016c30314da 0x162066c25f0042))) (q (q (w 0x2e6c10c8153145a 0xc842f0802d04b6 0x1a3c26d830302ea 0x2552016c1110606) (w 0xcc40a982bb10d6 0x12c14b862304b6 0x74412f80cd01ce 0x4bc2a581bc827b)) (q (w 0x9d423941598222 0x4aa0bac78f0f22 0x221417184db1452 0x4ac0d981748257) (w 0x7e418b807102b2 0xe4016813d0632 0x4bc2a5862f019a 0x162016c5750222))))) (q (q (q (q (w 0x1cbc5f98a39128a 0x1c409587950f1e 0x16201cc62f0bc2 0x2fcc51c89451736) (w 0x22143ca878f0e5e 0xe40fc868f09b6 0x152c190862f0bc2 0x97c0108111025e)) (q (w 0x1d4c58687448073 0x140c562835b092a 0xa6426d815302f6 0x336088868f04b6) (w 0x33418c831702b1 0xb401c82570576 0x12c12f801b0042 0x6e0e8894301ce))) (q (q (w 0x2184010c94d0cf1 0xe60258826805b 0x5f200bc1ab002d 0x62432240cd845e) (w 0x158435685d08257 0x56618a8332827b 0x5d617c86e9072d 0x1ca42e4830908dd)) (q (w 0x25ea0bdc7f70a8e 0x6261918309079a 0x65e33685570cf5 0x68611c8a9d05f9) (w 0x36c261839503e9 0x6f639489a5060e 0x262a0eac05f1449 0x3141d141db8ce6)))) (q (q (q (w 0xd2c3a241f9934e 0x93e154828c8447 0x140c1d484dd0989 0x119c12742578a12) (w 0x41e083824c849f 0x1ca2126c4cd04b5 0x1e42f682170432 0xabc3d587a6842f)) (q (w 0x30643c942198642 0x27604e879284b7 0x52420e81b30971 0x2e450441498946) (w 0xa461cd8792851b 0x1e4a149c535042d 0x24820ffc2f103fe 0xec0b883e10982))) (q (q (w 0x69c01a86950d52 0xd3c0ce898d026e 0x122c28e403b8ada 0x1a8c61f85990b4a) (w 0x15b409b83af034e 0x72a09bc26f179e 0x1ca424583630e32 0x1b44184850b107a)) (q (w 0x1a8c34a84590dfa 0x69c13781fd006a 0x5b456b80f682e3 0x5b456b899c852f) (w 0x115422980f28533 0x12440d382170532 0x9bc143826708ae 0xf8c01f40f38206)))))) (q (q (q (q (q (w 0x1c4c04f86a903da 0x40c0d380350d2a 0x3c03480d30fa6 0x9bc143816301ee) (w 0xd60258824801f 0x1612034c1ab0671 0x207c3c9409f8b52 0x250c2388ace8533)) (q (w 0xade4ad8462853f 0x90e1cd81ef0485 0xb063ec8b431021 0x1f744a182551791) (w 0xa4c0b842f984fe 0x1cda0b8c355069e 0xb1211cc5130472 0x142c42d81f5038e))) (q (q (w 0x5c41438a0b0836 0x15b40e881fd068e 0xcec2ef813706aa 0x3740dd81bc8527) (w 0xd1c0d487170246 0x7f42ef833b044e 0x116c22240dd8ada 0xa7406780db0e2e)) (q (w 0x14cc06e817b0312 0x841438a090b2e 0x11c11c8293014e 0xd3c1aa88130496) (w 0x201c2b6813706a6 0xafc3358255104a 0x177c19d8227068e 0xc541bf402183fa)))) (q (q (q (w 0x8400582e9100e 0x1894311861f04da 0x250c17c827f0fba 0xc54179837e8043) (w 0x1844a182e9100e 0x1f7408a80210ea6 0x8dc04f402184fe 0x1a442e385f10bd6)) (q (w 0x13fc26d807309ba 0xc5400c882507be 0x11442bf87171286 0x1842168813092a) (w 0x1d4c45b8a3b0512 0x1894311861f022a 0x1f742ef833b044e 0x11e01087af04fe))) (q (q (w 0x49c17982070409 0x15ec4f5409f8642 0x644128689147e 0x187c44b8943062a) (w 0x2c01087af0c46 0x1f740c18047013e 0xb94187401984fe 0x11e3ee82e90016)) (q (w 0x3763a982e900c1 0x64403827f008d 0x37608a80dc808f 0x2ec0538511090d) (w 0x92c0d8828703ae 0xcec311861f01ba 0x11c412857b048e 0x9fc3ee8019100e))))) (q (q (q (q (w 0x250c01087af04da 0x53c4b788128033 0x209412381b1183e 0x1d4c33c85970096) (w 0x188c08a80610016 0x64413827f0fba 0x8613f87dd05d2 0x250c0c182b302b1)) (q (w 0x8454687ae808f 0x644138047100e 0x187c09540198c3e 0x82400540218032) (w 0x207c04f4047822a 0x1f7431282430ea6 0x209c00c804704fe 0x6402387990042))) (q (q (w 0x1f7200cc27f0fba 0xd1c1c84021939a 0x1d4a023c3a30f5e 0x11c40980670abe) (w 0x9f4430859713fa 0x11e32d8679100e 0x155c3a980210e2d 0xa94010c66d092a)) (q (w 0x11c0c7844104a6 0x1861a38211097e 0x35438b81431025 0x31c3d7808701d2) (w 0x155c24a82f10fba 0xcec25f87530cda 0x209c03088eb0bbe 0x21842cb80470096)))) (q (q (q (w 0x11e32d867b114a 0xb3a030c18f13cd 0x2e44c740678166 0x149c2cf8538813f) (w 0x3560d68b9c818f 0x1f8a023c0471285 0x3b206ec0ad0156 0xac419b40ed880a)) (q (w 0x213c38f87868247 0x424408412b908e 0x7dc26680508287 0x56625e8792829f) (w 0x5ee1f484050851 0x17ea027c2a5009d 0xeb429e41838a36 0x7dc29541898752))) (q (q (w 0x3fc0fd88e88353 0x2dc24384f6837b 0x160c2f941fb8ada 0x13d427e848b0be2) (w 0xc1414d42078952 0x8e6296885e8413 0xd6450583e303e9 0x1c001856d034e)) (q (w 0x1a442e380050002 0x1aca0fac7290606 0x37c30c86c30906 0x15242e484370b76) (w 0x4bc2b1852d0472 0xc8c1838be503ea 0x1cc39489a5064a 0xb4426d81fd005e)))))))) (q (q (q (q (q (q (q (w 0x140038753129a 0x19ac41282e504e2 0x11ba0fac94d05ca 0xd4c27c86190906) (w 0x4dc50581f10832 0x4003800303fa 0x7142b68271000a 0x6640cd828700e6)) (q (w 0xb94335882503ea 0x61388753129a 0x682001c94d035d 0x36c04c400580f2) (w 0x29c24b84e30216 0x1b2428687150806 0x116423184650d32 0x14d4473400784de))) (q (q (w 0x1c27c89210836 0x15b409b8bcf000a 0x1d4c137807305ce 0x6a412881bc800b) (w 0x6404d8495000f 0x1ddc50c8a650fde 0xb94137893b000a 0xbc0008003104a)) (q (w 0xb440fe82e70f26 0x1f744a1894d17fe 0x65ff800b0ea6 0x106c2c581371049) (w 0x252001c753092a 0x7140e384590d86 0x7241b88376800b 0x1434360852101be)))) (q (q (q (w 0xc94394872b000a 0x140c03d84ff0a16 0x9bc0fe802f0006 0xe3a980a70176) (w 0x1ddc002c019000d 0xc53287ef092a 0x9bc473893b0136 0x1e4c01782d105ca)) (q (w 0x253400081fd05ce 0x1d4c3ee86bb1286 0x1e5e587528007 0xc242f6841708dd) (w 0x15140e540798646 0x1bf4369841706c6 0x364234805f08de 0x123c03c87290e56))) (q (q (w 0x1054490821702e2 0xec09b85350a66 0x6c40dc856d1276 0x162c412826f034e) (w 0xbc24a84970942 0xc003875303fa 0xee3ee80010d76 0x2efc0cc850d0d81)) (q (w 0xc9420f87290e56 0x9bc49d802f050a 0xec0fe850302ba 0x1d4c3ee8001000e) (w 0x7c4d240018006 0xb940004003803a 0x643c940018fba 0x2e02003ca1f05de))))) (q (q (q (q (w 0x297c413403b983a 0xec1cc80010422 0x1e4c5c088b50032 0x6614182d105ce) (w 0x645c680c30009 0x1e4c45a866105d2 0x2e0417282d105ce 0xc4a002c3a31286)) (q (w 0xe9c4a140198992 0x17e01c88508077 0x1e624a86070fb9 0x8633d89950041) (w 0x139a03dc0471049 0x35c14a4095856a 0x1eec16b87a88133 0x30e1d588268177))) (q (q (w 0x18a06cc3d509a9 0x100428f406384f6 0x37e1ea836c81b7 0x1312085c5710b29) (w 0x15e44c64137867a 0x66e315885e82e3 0x134a0d0c2750411 0xae421141a98c62)) (q (w 0x6f6256858c835f 0x30420e2c21b0681 0x18d404c41c99756 0x72e318837a8133) (w 0x14720fac6350fa1 0x15ec27b420994ca 0x8e619e82568437 0x250a121c6631285)))) (q (q (q (w 0x1a144a1412f825e 0x44608889428497 0x250a128c5d91285 0x1a0c4a142538d02) (w 0x4c6098894284ab 0x250a12bc4f11285 0xc644a1427b862e 0xa2618e894284fb)) (q (w 0x250a149c31b1285 0xecc4a142959706 0xae634789428537 0x250a15fc6891285) (w 0x1a444a142c58d0e 0x47e08f879285a3 0x1e4a086c10d0f25 0x6043c942e5899e))) (q (q (w 0x61e0c387928303 0x1e4a026c04d0f25 0xe843c9417782ee 0x5e60bc879285cf) (w 0x10e2096c12d0f25 0x4540ca42e9822a 0x45608a8192832b 0x3fa0c9c251057d)) (q (w 0x22e210808b02f2 0x1eca0bcc4a30899 0x23a068c2c501a2 0x171c15c408f809a) (w 0xdc2c9819e85f3 0x2d64148843085fb 0x136c0678184861f 0x6161de835a819f)))))) (q (q (q (q (q (w 0x2ff2188c04d0259 0x226419c43138ada 0xc5e1328315855e 0x482092c1cd0249) (w 0xc6608881cd825e 0xae218dc9bb10a9 0x54411a431d84a2 0x4bc16282bf0776)) (q (w 0x9f413d80fe846b 0xcde04e83388647 0x1ec203ac4cd00e9 0x201a0e5c7b70396) (w 0x16cc023800b15ee 0xd062b08110867f 0xd2e2e3802f0eda 0xcfc128807506cd))) (q (q (w 0xf042c78047041a 0x4442b087ae80eb 0xd9c15485c7067f 0x8441a2435980ea) (w 0xcfa1a2c1ef018a 0x171c03a83590546 0xafa0e6c1cd00eb 0xc74266433f825e)) (q (w 0x30c3ee431d877e 0x16d42d883ec86b3 0x1a64203843c86b7 0x87c2e781b70e3a) (w 0xd840d485d10332 0x18ac1ad884f130a 0x1eec11a810f0a4a 0x17843b288291066)))) (q (q (q (w 0xbdc01c8597008e 0x163c2c885810522 0x43e02383c1041a 0x201c45a82a3020d) (w 0xbd417782e30fba 0xa4408782610f5e 0x1f745d681cc820f 0x204c1ad871705ea)) (q (w 0x41e0838291068e 0xb12087c1ad098d 0x2a0ccc5b50b62 0x1d4a083c047020e) (w 0x6a62cb84950b96 0x41c0d4834f0ea5 0x269c3f941079026 0x41c2ae83188353))) (q (q (w 0xc8c1b341078072 0xb341ea80850572 0x180c1138389071a 0x21608383c3068e) (w 0x736266827b0639 0x83615c829b02dd 0xf543a983a3024d 0x2c1c987dd00de)) (q (w 0x41c1e18039008e 0x8d604280750bee 0x49c3f280870ee1 0x278c3c34261892a) (w 0x1254130884f0fda 0xb040e6817b0ea6 0xe402380750786 0x121406f82ff07e2))))) (q (q (q (q (w 0x2141288107046a 0xe417781088073 0x12141f882ff01be 0x41c0428251046a) (w 0x1d62fe8039808e 0xe4214824b0c01 0x37e47d8b4c810b 0x41e61582910769)) (q (w 0xc3a084c3a9026d 0x7dc164417b81be 0x8d61828802839b 0xc2a125c5b50f65) (w 0x4e42158473156a 0x18e0d6894500c6 0x1a740df81a303b1 0x11944f9803301a6))) (q (q (w 0xfac14d80e08067 0x3860b1850281a7 0x1bf443a86c70ff9 0x13407f41bf8df2) (w 0x43608682ca84c3 0x7320dfc1bf06c5 0x4320e6cb890526 0x4b2086cb890512)) (q (w 0xc8a096c8ed11be 0x64453f42c184c6 0xccc11984cc859b 0x61c07f42338662) (w 0xafc2d8814a85ff 0xcd20a5cb890572 0x43411680ff030e 0x37a182c27f039a)))) (q (q (q (w 0x41c148874500de 0x9fc0e640df9856 0x1ecc0ef812e8617 0xc765c482b90592) (w 0x18021a0c5c70681 0x18021adc3350792 0x5ba1b0c8ed0072 0x2264199833904fa)) (q (w 0x2142064369854a 0xdb60b78838810b 0x3b21b8c3230669 0x55a076c3f5031e) (w 0x8fc5b2407380e6 0xdee1a682be86ef 0x61649684670309 0xcd41bfc29b0459))) (q (q (w 0xe0e2f4834d0f66 0xf441e284751261 0x5ea1c2c2910622 0x5ee14881ef16b2) (w 0x8b21c4c8df0849 0xe46199838d84fa 0x226415983938672 0xb1c08f8036872b)) (q (w 0x2d3208fc0ff03ee 0x47a0fbc04d086a 0xcca08fc18702ee 0x64a1cbc09d069a) (w 0x3fa0c9cb890526 0x662144c22f0512 0x1440342938b8e 0x209c15684e68733))))))) (w 0x5d21ccc3990fba 0x1f0c1a986530caa 0xbacaab0cea 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,954862085170012225),(1,434183),(2,532533),(3,810746349486055489),(4,14942159955973048942596),(5,2064508),(6,3837386677679181602840),(7,2292152465529491680352494111850502),(9,20771297047400030170501874722306834436),(11,7121285486748617146412),(12,1139548158974074924),(13,596745434218580705670624256025),(16,1139548159040979040),(17,869294245697364128),(18,12080619549),(19,532505),(20,66527366176809),(21,34156213156237184156270609),(22,16980516908),(23,5704785945),(25,66629662899498004497699952982851895300),(26,2039920),(27,96768432898092),(28,132507057758304),(29,14967070816),(30,9740205143287027277828),(31,9740205152083120300036),(33,905319193217540233),(34,8892235959972576501900),(35,16980516960),(36,20771378191897352837665161349798346756),(37,2040049),(38,79724055724060),(39,1085473625619210393),(40,74960522115102356704264236),(41,66498742336049359281397801),(43,815235651703734316),(44,277317913421027124641863434246),(45,53332488216599),(46,499956736397221924),(47,16643981424),(48,869291496448401504),(49,1315885535145273626951185398720203324550856708),(50,16711630973),(51,9335115397541893799961),(52,869295894494969900),(54,1126002723126517919),(55,119311307448416),(57,436895896656142365),(58,1085498366912495712),(60,995413177339125812),(61,16979460192),(62,18777576772944821306855459870476582918),(66,72845750562074987968331872),(67,414379000178384921),(68,131403519107230),(69,8191345279403995955228),(71,62870636594530326946349084),(73,117110941851801),(74,136900540309600),(75,170160791824994709794721003409387286634519),(76,51682885287961),(78,106113677393948),(79,46732801286173),(80,6277849672538741010026451036626375585637049036293354735976454),(82,50583239368723),(84,184665178854596613),(88,999917329072070758),(91,3837337145229300703237),(93,1135009371953569832),(94,683370710189497351598304854034),(95,9187437930890198024340),(96,531478088518164511),(97,1482872),(99,58830851776548),(100,98966248267805),(101,14228324417),(102,1076465325107781728),(103,7933045818124619472919),(104,9224480054320209576039),(105,968382782207369312),(106,4464575983333474148393),(108,999909628463685728),(109,53332421550148),(110,954862078995406869),(111,959366237170434076),(112,436900847075696665),(113,74357129229057803179770008),(114,14362566807),(116,4464598501331611000873),(117,20106865588718124946613458233645539334),(118,9335038907825880506464),(119,20106662764622390882837642942825570310),(121,164715443044785463092482039876918622453766),(124,594278322209883427999187075168),(127,11678236816),(129,53328394526740),(130,60755311598650549368701024),(131,972894629647876124),(132,32039855012067844601454596),(133,62129789313065),(134,102816283877404),(135,563016480787374121),(136,16175194214),(138,5940563244048148340765),(139,3210116310532077518877),(140,119857371897885),(142,105009199333401),(143,58337681401423765455601692),(144,16510730342),(145,9187347847900386558110),(146,1108016361895166054),(147,8154023897059201384501),(148,1080995317913337959),(149,9298122900028305408094),(150,66498594762096768799473692),(151,2023526),(152,16040452198),(154,58830851776553),(155,32039855012065095822385156),(156,3837125451857222901777),(157,118210990497894),(158,544997684231348260),(161,1135023667216056444),(162,116551789649945),(164,309516445471706242739127787526),(165,1071961177469444193),(167,5030515483991654746645433923928108),(170,17044376592404),(171,436900846605951005),(172,139103053766684),(173,74357719024909219552108580),(175,130855172726886),(176,136903493492838),(178,292768063391244305),(179,508960090381066257),(181,130856313757798),(183,132504104607902),(184,4464621025926817808392),(185,106114751537196),(186,20771378191895841495981770563947692060),(187,106113677910044),(188,6789217039384394342485),(189,7859213783296941752348),(190,95668317397088),(191,106113677910112),(192,88520954880028),(193,8892402629995381981281),(194,626473225859682133484279898260),(195,106113677795356),(196,57180041093156),(198,1004424227301081185),(199,106113677860960),(200,106113677795424),(201,135256104984751),(202,7084274890715557535773),(203,139104998916124),(204,137454927143008),(205,4464621033075656900646),(206,36573585094538936245846022),(207,129754184384556),(208,64875548598310),(212,900819441209114682),(213,106114751733804),(215,76473450290566365991837733),(222,8389304397),(223,19607857403338249694521900566919036932),(226,33551602424750709527527430),(228,14499672302979781935108),(229,529898789303697928873769762822),(230,102816284008492),(231,6789194548328386330727),(234,33551602663442038795665414),(237,4612176957519572533268),(239,131957435752551),(241,132503030710316),(242,219),(243,12080619565),(246,12913157748044910034974),(247,119311307055200),(248,2109610787258056502537636164976644),(249,136903762026592),(250,215427259165951390382534369286),(251,623985858771895949948428320796),(252,117110539198529),(253,197559307180993142353589651815252442498540585634381840),(254,974901),(255,139093858492461),(256,1080994218401955885),(258,435803255473469442647319289900),(259,84566139571761219205498530447297418169863220261740550),(260,262471096758640558237613604868),(261,130304007315500),(262,8892402606354942271584),(263,16711688361),(264,211),(265,139104127639596),(267,508966138500522031),(268,869296443176157224),(269,5354855751008359005403812940939280),(270,235),(273,990909028157784133),(274,1108016361693839462),(275,197),(276,120960574709908),(277,7047484995257253568648),(278,106114751643692),(281,869299194035961900),(282,1135009369000779839),(284,2150175606163202391658991295135748),(286,132503030603820),(288,436884902143959057),(289,2056427),(290,3837386673830085402632),(292,7423641722030298178875877023416366),(293,1126035161202802784),(294,8892199942721368752172),(295,7859218306689658069145),(296,16175194287),(297,16846151871),(298,16577716415),(299,14967038111),(300,106114751733918),(301,106115020038172),(302,869299194036559916),(303,132504104607788),(304,783713206043770908),(307,29140413784069),(308,1576312102422495255),(309,106114550341785),(313,29139809804307),(317,12953575599),(318,12953575583),(320,75566940577960761782386868),(324,131404458844304),(325,110512261242976),(326,436899197338689565),(328,121510329843740),(329,137453382787168),(330,16040943718),(331,34156139369260884686962705),(332,88520954478620),(333,14966579296),(335,1121506821087338649),(336,563012081532870661),(341,139104798777388),(347,17614238570640109022502269889806467078),(348,15973728446),(351,137455464202430),(352,106115691323561),(353,72240439020958442790420584),(354,137455464202462),(355,104466155389082),(358,869295894494847072),(359,9335115397541893799956),(360,1126035162746568894),(370,139103053651996),(371,121509792972828),(372,8154442781860312129565),(380,14899724399),(382,129204428570668),(383,869290396399943708),(384,1085473624947957913),(386,7121298999197571579932),(389,102816485335084),(390,16980467756),(391,7969952814325564178460),(392,8117288053044708474908),(393,544997684701306925),(394,869291496448401436),(395,1085473624411021340),(396,1974374),(397,1135043458022441005),(398,1080985969111818418),(401,12953575568),(404,544997682956312617),(411,869295894964207644),(413,67),(415,137454926938214),(416,16175194153),(418,117110136316000),(419,199),(420,8892402629995650072620),(421,8892407096208123404353),(422,12953575611),(424,837753101963665432),(427,11953868503918762827780),(428,983092),(429,596759038729687974560709083232),(430,544992184659943460),(432,72846562281873971820626016),(433,179226167279687),(434,1572889),(435,1573016),(436,1085473625216327708),(437,14765719765),(438,8892199939421760594065),(440,106114684551312),(441,136903761928288),(442,136905708085344),(443,1260139122981421555270131933951675306990419972),(444,1085460979288997932),(445,1126035162746331323),(446,4612231016110411513876),(447,1004408831654756396),(448,16711852128),(449,75567051073760573933748268),(450,35893476556953463749773878605767868444),(452,66498890009095434948272224),(454,106115691323436),(455,4464621033074113126441),(456,869295895031840812),(457,106115221422124),(458,1121502420355350556),(459,869297544768520220),(460,105563384905824),(462,138554573168859),(463,139103053652064),(465,1245249),(466,468421094047817733),(469,2039989),(471,18777455051246776282575400833308999684),(472,18112841055829896340678197697017069572),(474,990910679572979860),(475,999917878290677856),(476,833265441161150488),(479,122610378874976),(481,132505178546272),(483,563012082338537545),(485,132505178087520),(487,16711688373),(489,121510599204960),(490,119310501748832),(493,14794797680813739851782),(498,12396644407632368042000),(499,12396716465226405969936),(501,119311441272928),(503,122610110439520),(505,136902150922336),(506,139103053766752),(508,2292169807873786292409156937990150),(509,130299107549219),(511,16711590041),(518,990910679237263456),(528,999920078052130912),(532,999917878492004448),(533,163421989345381918547839754260),(545,43827361287581155373293572),(547,563012082002993172),(550,6789217039384394301525),(551,138001192829083),(554,19948973277232295430979588),(556,1783450743219552262),(558,1783483732595408962),(559,19948788832309556472315908),(561,1765436344710070278),(565,1769972933713297474),(566,118781131209721819748122660),(567,262470491963644309505084358662),(569,292173798834994853920595116036),(571,16107118697),(573,19345137664821423367127046),(574,3062438761954348761092),(579,19948788832312304915841028),(581,15053020599040051159106),(582,12080078893),(591,36573990922908558728339462),(596,15089873537195483340806),(601,215421516399301276877184958468),(602,3652860692343604428804),(603,262470491963644302907209203716),(608,1783487582161289282),(609,153824911637814440555646373703251495354374),(611,563016480787374116),(613,563012082002632740),(614,106114550341728),(619,7896044167167132188697),(620,135255902961703),(625,1576312102422495262),(626,1648378493627318318),(628,1004356048922353693),(629,1004424227301351521),(630,4464440851153048338457),(631,549504032302604307),(633,1783494180170465346),(636,508960090381361169),(646,118780356360889134739636230),(647,1315897791625208285781354537994524862422499332),(648,53330676416543),(649,531485783287545903),(651,12482682925),(652,12483723309),(656,14462684238689358585862),(663,68725584339012),(673,1139548160853188813),(679,563017031214702669),(680,4464621031975742414896),(681,4612194985665400012845),(682,139103052759068),(687,59380540809289),(688,7382818857),(690,563012082740928553),(695,508953492036362281),(697,12483272733),(702,101167217483805),(707,66527836299334),(708,56629211389993),(717,1517738365204692998),(728,2023639),(730,14967038048),(741,486445940535369796),(742,486439342995742761),(744,66527702081572),(751,7),(756,2040055),(762,225203073864482851),(764,563007134602993705),(767,1085498366040080493),(805,16980476091),(841,10219793473103403728900),(842,14499438098204019703812),(844,14647012050793696116740),(853,3252489),(870,59380607557667),(879,563016481458651172),(889,68726389317673),(890,3252549),(898,106115020169364),(907,1753174),(920,544994934244581412),(928,4464598501331610968100),(930,990909029164687508),(937,1736788),(938,117655663714311),(951,563017030879158357),(958,8818075149170713051174),(964,468424944486260772),(983,1376296),(985,137455464071358),(991,837761898056687656),(993,8389484636),(1006,1474612),(1012,7416487432919978786868),(1016,16040419373),(1019,508963939410526255),(1027,1572928),(1033,1638472),(1034,135802438246554),(1040,136903493427353),(1042,1966192),(1043,2031736),(1054,53332152950815),(1055,117110539198617),(1069,1697253593662491852804),(1072,139104396091436),(1074,56629211275305),(1075,531472588946685983),(1078,105565935583377),(1081,959372835650158745),(1082,1769950940862922756),(1085,136905708019893),(1086,136905708019881),(1087,101166882299943),(1091,117110136447129),(1092,62129319551017),(1096,136905708019865),(1098,122602056810528),(1099,16980590701),(1100,106113677860892),(1103,436900846606229533),(1114,1523770),(1118,106115422920873),(1119,9297920205607601184797),(1124,436895897662758932),(1130,1135009369000615965),(1131,138550947717149),(1135,14966800539),(1138,66527366250532),(1139,3557064724),(1141,1245208),(1142,999920077515260000),(1149,13423386765),(1150,68726725288027),(1151,105011279708182),(1153,136902687924377),(1159,138550947881005),(1160,508942496181854240),(1165,531476438915391510),(1168,4169450606599229415441),(1170,905324691983769753),(1171,1085478024068276377),(1180,56628070391844),(1181,7919255559),(1183,67627213717540),(1186,64875145846825),(1190,2072827),(1191,563012082338537492),(1192,436896998315237401),(1196,3578997135614385790996),(1198,47834460659732),(1199,16711868617),(1200,4612194982366395670581),(1203,436895897998303257),(1204,436895897998499869),(1206,4169450606599229218833),(1207,508966137225617444),(1210,508960090381426720),(1211,50583374045204),(1218,56630687899686),(1219,47832916967449),(1221,414377898519330836),(1224,16845807764),(1226,139104999874656),(1229,50583239565331),(1231,14161453204),(1235,12550840468),(1239,864796144299262113),(1245,12483272749),(1247,990879889287708700),(1248,4169450606599229481008),(1249,4169292949822187536409),(1257,436896998315434013),(1258,382835108740366361),(1259,6912786473),(1263,50583374045252),(1265,414379000178581529),(1266,4169401056556357263389),(1276,436895898602283033),(1277,46732801286169),(1278,59380540481577),(1279,18610835004355367077211853694760435716),(1284,53332421550100),(1285,62129588469796),(1289,12483272769),(1290,67078128689211),(1299,414377899861549092),(1301,9150449851205470584980),(1308,64875145715737),(1311,106115624075313),(1314,184663529318678545),(1321,468400752277266437),(1324,468400752545832995),(1330,6174711875),(1336,51682885484569),(1339,59380809400388),(1341,2039992),(1346,16980336853),(1348,4169459609948582846505),(1350,136905707823257),(1352,3578997142212260896793),(1354,1139531116745236628),(1357,837768490630062117),(1363,990909030103941189),(1364,508935898172563494),(1365,563009334029287492),(1367,136903627571353),(1387,508966138500227081),(1388,486445938924494889),(1392,59380607639588),(1395,1126004372998103194),(1396,954846687443263509),(1397,12148170810),(1407,62129319616557),(1415,139104126631980),(1418,76170148613695380381835289),(1420,12147916858),(1423,544994934244581396),(1427,50583239335955),(1428,468421093242380293),(1429,486445937917722644),(1431,16980590797),(1434,12080128045),(1438,810740294588071956),(1446,990879888884989980),(1449,56629009915926),(1452,117108257234972),(1454,101167217713180),(1457,486445937917763604),(1463,66528037330980),(1465,139103053717532),(1467,12483272757),(1468,12482682909),(1470,9224480051020600803506),(1471,9335178536459846762674),(1475,31435650401693764931584017),(1476,2056379),(1477,1135023666812846133),(1481,138550545227805),(1484,132507124990097),(1487,468428243020881925),(1493,507911),(1500,139104999047212),(1504,139104999874588),(1507,959366236700909633),(1510,99517144965148),(1511,46732801359877),(1512,436899745752399889),(1514,544986138151559204),(1515,99516071190556),(1517,544996584988418116),(1530,4353845979294980358182),(1534,508967238012248109),(1536,138550545711169),(1537,7248609347),(1542,837753101963763736),(1543,102815679848500),(1546,756671265435557895),(1551,56628405993513),(1552,12949938620908582281220),(1555,531481937547378695),(1556,463922994260287511),(1557,117110136283164),(1559,810740300292562984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2189392 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x264404888ff057d 0x6cc0978615096a 0x1cc458f855f0a6e 0x246317834f0aea) (w 0x184c2018b9f0025 0x12b433980908027 0xd042978013083a 0x392009c34f0aea)) (q (w 0x24621081010b6a 0x4340e682611699 0x125454d800701cb 0x172c4b782d70136) (w 0x15d43ef834f06fa 0x3fa003c5a3000a 0x482080c30b021a 0x157c2f6812f0b8e))) (q (q (w 0x4862d182470aea 0x2f5c09082d70351 0x143ee4007800e 0x269a0d4c8070243) (w 0x2b5c122426197ae 0x1c2438d83e509ca 0x1844329851308d6 0x2aac3e1867506a6)) (q (w 0x168c2f985ed1806 0xe244df4245848e 0xf641308245092a 0x91c2ba862f0be6) (w 0xf545eb836f0b46 0x209400381a90532 0x1e1cc88070532 0x444097830b0249)))) (q (q (q (w 0x91616b87f2824b 0x4962e881250e82 0xdf613f8b990201 0x18541a1893b0025) (w 0x15d4317834f0a76 0x165c1a0837d048a 0x4960908bd7024a 0x4041e5823d0c05)) (q (w 0x1cfc009424584fe 0x300c16b82450fe6 0x822009c5750682 0x16b42ce87550ce6) (w 0x14d41a081990c5e 0x6cc0d189910026 0x4e0908bd7024a 0x944021808f01fd))) (q (q (w 0xe414d81e30692 0xf541e1840d0852 0xe6414c80070026 0x98405d4007900e) (w 0x201c003866d185e 0x7bc08381a8800f 0x201c17680070ea6 0x4e4a68196800f)) (q (w 0xe3a021c5a50411 0x10a40cc83d90b8e 0x4c005408f8b6a 0x4bc26c4007800e) (w 0x1e00383668027 0x2cc4ea81db15c1 0x11cc22f80a08177 0x29640eb805d026a))))) (q (q (q (q (w 0x2b84594862f0272 0x154c2d784cb127e 0x1eca050c575035a 0x16d40cc8421019a) (w 0x165c5b140cd929a 0x41e0d88575059e 0xf402a80770491 0x1a02ac6a90e36)) (q (w 0x462092c80705de 0xc74573829b0076 0x45c13f8b890606 0xb542f0884f1006) (w 0x19ec5758078822f 0xa0c16a8117129a 0x5f40474079848e 0xfac4018b890616))) (q (q (w 0xfd45758b7e811f 0x23c4a680cd058a 0x16d42d882eb05aa 0x277a03cc07907d6) (w 0x23e1a7895d0236 0xe6403c807b0015 0x1d4c4038007024a 0x1d4c01788eb0352)) (q (w 0x25344ca4079900e 0x201c03c80071726 0x201c1d18079068a 0x1e614d8428800f) (w 0x402003c0070f5d 0xec3d9407b84fe 0xc7c0a681048203 0x6643d9822f135e)))) (q (q (q (w 0x1eca082c5b10b6a 0x16c45c481990512 0x21b407c41178b6a 0x1ecc1cf822f135e) (w 0x16d41f580cd0332 0x11e023894d0b62 0x33608681cd01fd 0x3e61778bcd0241)) (q (w 0x3e445f8bcd1801 0x25604a8826821b 0x1d4c017810d11d5 0x209a086c007100e) (w 0x254475411b806a 0x2f340104095805e 0x25340104125929a 0x23c14588128273))) (q (q (w 0xbc4758717024a 0x1c4038753021a 0x11e6078046811f 0xaa41af85870fd1) (w 0x45c07f810501a6 0x171c219804701b2 0x6642d887b3045e 0x23c00285b5129a)) (q (w 0x1d4c04a802f11d6 0xd14003810d100e 0x201c01388eb0352 0xa6c09787b2800f) (w 0xcd451f822d183e 0x209a017cb89069a 0x23e0038047872a 0x1e1c3c2802f00c9)))))) (q (q (q (q (q (w 0x2743ee808f0eda 0x142017c0c3000e 0x23e5c4834d0706 0x1c04e80e716ee) (w 0x27ec42340958fba 0x1f7404a80d38f76 0xd34182402f805e 0x44c1ce819e812b)) (q (w 0x30c01740d98622 0x8b41c28370805f 0x23c210840d0536 0x37c148839503e6) (w 0x242047c007013a 0xc3c20689bf070e 0x2740f78b5902f6 0xce2048c291000e))) (q (q (w 0x24415d8051071a 0x1c04e80df011e 0x145a017c02f011f 0x1c47582b3072e) (w 0xba048c7dd005e 0x24406987dd05e6 0x20ca048c8270fba 0x22d41b982e112de)) (q (w 0xe5c0d686490b4e 0xa9c2f487af104a 0x24441387530096 0x1eea017c02f000e) (w 0xe04017409185e6 0x23ec3a2402f904e 0x34c03783b481a7 0xba037cc2b169a)))) (q (q (q (w 0xfcc003402f804a 0x2c541ba883281a7 0xbc3dd80d311d6 0x17a443d85e90fba) (w 0xdfc18e402f800e 0xc2c266824d066a 0xcd2069c34d04fe 0xbc41340df899a)) (q (w 0x12ca017c8270702 0x1f5c3f2827510ce 0x18bc60182050542 0x1f8a07fc5a30aea) (w 0xfac04541059716 0x5d407f84950b6a 0xce415d8105040a 0xc8c13d822d00e2))) (q (q (w 0xc84181834d04fa 0x15d4601809d0c86 0xa6c17c40ff8b46 0x416118822d0bda) (w 0x2742d180ff066a 0x237c04540ff8aea 0x1345a6831101f6 0xde41a0822481f7)) (q (w 0x9f4191804d104a 0x97c412410d825e 0x3fc0868113866a 0x3ec19c410d813a) (w 0x9f4191827b045a 0x1efa07dc09d069a 0x8b414d87b31712 0x1db409380fb066a))))) (q (q (q (q (w 0x4bc08687b50f4e 0x2092086c09d0642 0xce415d80fb00ea 0xbc321827d045a) (w 0xae203ac007013a 0x171c03a833506fe 0x27401780ff0ac2 0x72a03ac007011e)) (q (w 0xa6c21083d507d6 0x49c07d8335045a 0x1ccc3da87a70eda 0xc84086855d00ea) (w 0x1c047809d005e 0x14c24a817480eb 0x3ee2ba85a300a7 0xcdc07fc2a511d5))) (q (q (w 0x2092086c27d045a 0xa9412f877701f6 0xc840868233066a 0x34c3a98283013a) (w 0xee41c8833681f7 0x274047807501f6 0x9401780070642 0x1d65bc87d6804b)) (q (w 0x17cc11683d900f1 0x63c0f78a3f066a 0x1d41a682330576 0x15d432185a305c6) (w 0x63c152839280eb 0x96003802511d6 0x4bc1218295057d 0x96012800a80f3)))) (q (q (q (w 0xbcc12d82e10fad 0x1dca07dc007069a 0x1c1a680fb05c2 0x1c12d81e681f7) (w 0x4d41508054821b 0x132c24e846d03ba 0x1560d685750b5e 0x1543c183410419)) (q (w 0x3a419a82311272 0x2740d685af0efe 0x1bc3b840558eee 0x43402a829105e6) (w 0xbc003809d01f6 0x27f418c4055804a 0x15417b802480df 0xcd2012c00b0f5e))) (q (q (w 0xe5c3fc4055813a 0xb7415d80bb011e 0x1c14181b105ea 0x2ee2ba80e70c86) (w 0xc8404780530ea5 0x1c1918191069a 0x14e2d185751806 0x136c2da8a710ff5)) (q (w 0x12c40568446811f 0x39c2b9805281d3 0x94003834d0176 0x41402a4053805e) (w 0xed205dc575000e 0xfbc0e0842b0136 0xcd404c8153077e 0xa6c2da822d0ff6))))))) (q (q (q (q (q (q (w 0x37a04cc0d309b6 0x17b42b082310262 0xb8c04c82b90b8e 0x15d403a8c030d9a) (w 0x2ec07487530b46 0xbc012800700a6 0x285423940538b46 0x28e44a2805914a6)) (q (w 0x2eac04782750caa 0x1d631783030aea 0x23e1a083cb06c1 0x164529882308e5) (w 0x200413a8a39128a 0x18bc03a8bab011e 0xd3418185750642 0x644038827d045a))) (q (q (w 0x10aa02cc0070646 0xd041ad8a6507f6 0x1d4c41284b1015a 0x54c02a836b0aea) (w 0x133410a83ef077e 0x1d614d822d066a 0x23e2e385610261 0xae404784cd0225)) (q (w 0x14c003805900ea 0x14e3d78025005e 0x1fbc39f80a10651 0x8fc190834d00b3) (w 0x2e2402c407585c2 0x42c2e38075057e 0x8fc2e8812f05c2 0x1660d685af0642)))) (q (q (q (w 0x2b8418c89871095 0x6b42ba85af13fa 0x1d62da830300b2 0xf2c088816f06c1) (w 0x64403a89fd104a 0x1642d7827d0646 0x10ec30985f880eb 0x18bc2ba884b01ae)) (q (w 0x16bc26d85b500de 0x2092037c00700b2 0x44202cc00700b2 0x1bc15c805913fa) (w 0x14c00380750b5e 0x2c3d7802f004a 0x209c1a68064804b 0xfbc326402f800e))) (q (q (w 0x14e14d82b10246 0x1660a78119058d 0x940178053104d 0xb34191402f800e) (w 0x2e2403240538562 0x209c2f480530f66 0xbe0038025005e 0xccc198817f0111)) (q (w 0x19646f831080a7 0x19417382fd0501 0x9641a681e7009a 0xec191819104fa) (w 0x94151825304aa 0x1c1a68573000e 0x184432a84d68077 0x9401d82cc80cb))))) (q (q (q (q (w 0x1dc201dc0070646 0x125406c406f86a2 0x168c03780650cea 0x1960268259104a) (w 0x214476829108f1 0x190c03283cb008a 0x18402681910606 0x11616682a304b2)) (q (w 0x19d42f5864f0525 0x22c214849507b2 0xdc2c985c080c3 0x13447682e7033e) (w 0x171c22782c480cb 0xf641e985eb0622 0x15b42d1806100ca 0x16c40c88259104a))) (q (q (w 0xc8c13d803b008a 0x94017834d04fa 0xe40cf4045800e 0x13402283cb11da) (w 0x644012827d04b2 0xe601d80070646 0xe201dc2a303cd 0xe6003834d1376)) (q (w 0xe4003834d0ae5 0x6ac01d83328073 0x16201dc09d00aa 0xb240bf861f0202) (w 0x79c5c4814f00a2 0x22f401d8643055e 0x1140f38016808b 0x1c01d8573117a)))) (q (q (q (w 0x2c01c802f004a 0x962d8824a802f 0x82017c3191049 0xa0201cc94d0b6a) (w 0xfac1db803b861a 0xe409c80ed0b62 0x5c4a6832b069a 0x22d201cc007054a)) (q (w 0x19ec2aa804585be 0x1c00b894d069a 0x84407140398072 0xd1c38b85b10b6a) (w 0x12542aa80ad12ee 0xe4475867b0ea6 0x2534003827d132a 0x2cbc1004039802e))) (q (q (w 0x163c10040558c96 0x2534152802080b3 0x1c5a010c017000e 0x12542aa8753010e) (w 0x8447589950cf6 0x5c4a68039004a 0x19e459780588043 0x1f744f18844804b)) (q (w 0x15540964039909a 0x164022817280b3 0x8419c808d0102 0x5c1a683230322) (w 0xefc33d4045800e 0x253419980530572 0x16610e820080a7 0x5c003804500a5)))))) (q (q (q (q (q (w 0x4c419f40078042 0x860a58ae6802f 0x148428181411221 0x1aac10d821f08de) (w 0x13e42f684f308d6 0x29943e1876f11fa 0x168c06181bd182a 0x91c2b884a3078e)) (q (w 0x2f5c0fb807a808b 0x81c14e40538286 0x14c4018275128a 0x1d94123891102d2) (w 0x1863a9862f1052 0x9fc02984e90639 0x17840308303046a 0x1740ea40538ea6))) (q (q (w 0x6b443280c71242 0x144402985a70626 0x91c022876510aa 0x201c1d587530ae2) (w 0x14e00381a90f5e 0x1ec0fb8bd711d5 0x9e434980bc80bb 0x2eac41e84b304ee)) (q (w 0xf9c10a859a80c3 0x140c27f831f02ba 0xafc16284db02a2 0x275c27781be80cb) (w 0x193c0b585250386 0x1843fd85b100ca 0x5241aa834f0fe6 0x6f43178bab0682)))) (q (q (q (w 0x2f4417782d714ca 0xbbc02e84a30aea 0x1d4c17688250506 0xc9444a82b880c3) (w 0x19618184a30682 0x182037c2ef00b9 0x20943a980c300ca 0x162400981a080c3)) (q (w 0x18bc02e80139006 0x30a45a9405d8682 0xb142d8812f109e 0xb5426d88031712) (w 0x1d4c1a0805d113e 0x8d45c4802080bb 0x861a0805d0606 0x2f5427f818907cd))) (q (q (w 0xc9c254870d0916 0xb1418184db0482 0x200c0e08b89057e 0xb4c09a81d7025e) (w 0x8411d81ad10ca 0x20a442a83410aea 0x20943a980610eca 0xb5c03787a88043)) (q (w 0x14c01087bb05da 0x1c0d488070756 0xd3c0e98bf48043 0xd4c4ff4053944e) (w 0x14c2ff85cb0d9a 0x17840b283270462 0x2940b488290eca 0x14e1ec84a5016e))))) (q (q (q (q (w 0x171c088810b1049 0x16002835880bb 0x652030c2ef0301 0x2e2413f807b00da) (w 0xbb40308a1300cb 0x113411e85fe80c3 0x1dcc15e834b00ca 0xb5c28483d900c2)) (q (w 0x190c0008045104a 0x1c25182ed000a 0x201c01081530ea6 0xc742748180808b) (w 0xc0c11a827f00ca 0x50c0a988251222 0x17d434a40618ea6 0x118c24381eb10ea))) (q (q (w 0xc0c0a083070592 0x227c05b850900a6 0x1c40c084a5014a 0x54c5c4827f00ca) (w 0x18bc2ba88290eca 0x1841a080130682 0x1d4c31781210286 0x2e1c15b401390aa)) (q (w 0xc245c482d109b6 0x243c0978303060e 0x219409a805d064e 0x15d4009823b035a) (w 0x20a409083ab10aa 0x1c40380450eca 0x4e01081530ea6 0x1eba010c1810199)))) (q (q (q (w 0x3f45ae40138026 0x10bc23388fb169a 0x116062899f076a 0x6a44038bc70025) (w 0x14c0fc8c0c80a7 0x2c0d488070026 0x1f0c0848aaa8027 0x4a029c8fd0a12)) (q (w 0x84072401386ca 0x2e4252898a8043 0x121c26f815680bb 0x12dc354803d03b2) (w 0x289c0b386cd0d2a 0x2941d783531416 0xf62ba84a5016e 0x18625280c105f5))) (q (q (w 0x18422c823703f5 0x59c052862f093e 0x36c2604061894a 0x1b9c35480610a6a) (w 0x68c00486950d32 0x165c4e080568013 0x10a030c2470aea 0x5c45ed80310346)) (q (w 0xd3c3c485cd1512 0x19f424a80570aea 0x20944038c1500c2 0x25340d480c3005a) (w 0x201c1d180070026 0x1a5411084628063 0x28aa021c6cd0bda 0xeac5b98c2b008a)))))))) (q (q (q (q (q (q (q (w 0x12544ba8056808b 0x1c4a681690cf6 0x1d4c0d4804511d6 0x18600988070062) (w 0x1e0c16a883f1001 0x6a4016804500c2 0x201c00980310ea6 0xb1455784ea8063)) (q (w 0x1162f482ad057e 0x63409d815f051d 0x4bc03c82c502a2 0x2f5c02288311112) (w 0x804475894d0cf6 0x1c5978679004a 0x1d4c2b785e1129a 0x2f0400981a90062))) (q (q (w 0x11608d8013129a 0x14442898a0b03a9 0x8ec570862f1276 0x24840d685d117fa) (w 0x56a030c5750b4e 0x165c2e8812f0222 0x15d44a688250cf2 0x8ec003804500c2)) (q (w 0x4c01881ad100e 0x11653d88268027 0xc440382eb0025 0x2cc083401386ca) (w 0x4e00987ae8063 0x201a024c0491655 0x3e44754005800a 0x82030c8070026)))) (q (q (q (w 0x18400540218452 0x246a013c807004e 0x239202dc05b09c2 0x3ca030c3550372) (w 0x3a032c0b30ada 0x25345dc400f8156 0x4bc546882680db 0x1be40380cb0026)) (q (w 0x1bc0008bcd06cd 0x1be4038013000e 0x2a52010cb590041 0x2d640108281030a) (w 0x19f41098019179a 0xe8c010c94d16e6 0x201c009812f00de 0x4a415f406f804e))) (q (q (w 0x2abc0c6806b02a2 0x17a415a80d10cf6 0x410e8827129a 0x9c40380070bc2) (w 0x2a9a035c013179a 0x165c01085370c3a 0x1ac5b98b590cfa 0x1494013894d0026)) (q (w 0x201c03783a30ab6 0x44f280568043 0x221c09040018ea6 0x4c00283670002) (w 0x1b440380070042 0x2f3459a8001804e 0x161b388070026 0x4e2e8859700cd))))) (q (q (q (q (w 0x600282eb0001 0x201a002c22b039d 0x1dc28040018002 0x1aa4388803f09c6) (w 0xccc16083148043 0x2013c899055e 0x240c413403f924e 0x209457f87dc80af)) (q (w 0x96443f4067807e 0x1ecc2e382570336 0x41578525057e 0x162035c5b1104a) (w 0x19e433d806f8782 0xd8c2874071929a 0x118c0ab805b09be 0xd4c0b386950df2))) (q (q (w 0x20a42e587f7014a 0xbdc0d281b70eca 0x169c29284a50ba2 0xdbc3a9862b0ab6) (w 0x9c01f882500e2 0xfe02b80070002 0x19c01f8227049d 0x253444b85d0807f)) (q (w 0x1f7402dc1b500af 0x80c49c87ba80cf 0x1d60da85d10b5e 0x1d43d3810f0fd9) (w 0x19e01f811b00ce 0x169c57f89fd0f4d 0x1eba033c03f00ce 0xdb4191403f807e)))) (q (q (q (w 0xa7c02f407784fa 0x2a02fc0670002 0x6b402b89fd0b5e 0xfa02bc05f007e) (w 0xfe02b85a713fa 0xcba02bc5e91121 0x2bfc08d405f869a 0x15c00040678fba)) (q (w 0x206179885480af 0x21602582f310a5 0x1e9c0da819d03fd 0xbc401387b10e66) (w 0x1c000803f00ce 0x150c0c1408b8fba 0x27f41a087e30b2e 0x16c3ef87eb01aa))) (q (q (w 0x19c01f80070116 0x1ac3f2405b929a 0x6ec02089850646 0x17cc11881e103d2) (w 0xf7c44487a70432 0x17842d38aff0fbe 0x4003894d00b6 0x106033855d007e)) (q (w 0xc5a02dc2f1062d 0x16e02d87ed05ee 0x209402d80910f4d 0xbcc1ae883280b7) (w 0x1fb2035c05b035a 0x16c0d6806b098e 0x86444c805e80b7 0x222417b82310fae)))))) (q (q (q (q (q (w 0x1f7c3f6855105c2 0x10402d85a715fe 0xfc000800700ce 0xcc41808332807f) (w 0xa94038804180ee 0xce202dc03f0002 0xa9444c83330582 0xfc02d88bd11ae)) (q (w 0x2a02fc7af0002 0x1bcc42a406b85ee 0xda402788d480e3 0x1c444484c710a6) (w 0x16c02f81ad07fe 0xbfa01fc001007e 0x64c19a87b3028e 0x209a027cb89069a))) (q (q (w 0x51c044405b841e 0xdec3d983330662 0x202fcb89069a 0xdec28c405b80b6) (w 0x4025894d004a 0x24402d87b90bd2 0x7fa025c7dd00b6 0x1f740da88eb0026)) (q (w 0x52a009c03f00ce 0x187c40a82c90fe2 0x16e1a68b89009e 0x214c02d826500e9) (w 0xbcc16c880305e2 0x724231407195fe 0x1c43ee407588f6 0x400380670026)))) (q (q (q (w 0xc8c04180048027 0xa8c13280230662 0x8e0c38322800b 0x165c4fe80050f5d) (w 0x19e402c894d0cf2 0x25340008013165e 0xcc40118338800b 0xc8c0bb83328047)) (q (w 0x8c131825900b3 0xa8c02240678546 0xf3c42a40458f5e 0x4c00280450de6) (w 0x19c3d740458002 0x4c002806b00e3 0x28e440140778002 0x167c11881c500b6))) (q (q (w 0x1d943c389fd03ae 0x15840d6862b0aba 0x16e0d684c70386 0x131c044c88910a5) (w 0x18a02dc1ad00b6 0x18ac054855d04ea 0xd040a5406382c6 0x2e241a6827f0596)) (q (w 0x1e1c41480631006 0xbdc044805b0eca 0x14022807700b6 0x4003803f0026) (w 0xabc15987b8800b 0x415888268027 0x941bd8516807f 0xc644a687dd025e))))) (q (q (q (q (w 0x152012c0050002 0xc62022c34d00f2 0x17c28c4055800a 0x4bc00088270566) (w 0x257c095405b800a 0x270c419406382c2 0xbcc11f878700c6 0xd343d984db010a)) (q (w 0x20424688b51712 0x4bc000802500b6 0x12c3ee81b5000a 0xc644a68044804b) (w 0xdea022c0050002 0xb643d4834d0586 0x2002025c8250b4e 0x1418c82d9008a))) (q (q (w 0x29c5b7837680b7 0x239c1948003179e 0x12c02d85a704de 0x1c0738899004e) (w 0x11dc4a681b5025e 0x401280050632 0x275402287728097 0x14e430a82d903fe)) (q (w 0xc6423b88250b4e 0x9402581b5000a 0x154412402585e2 0x94179800a808b) (w 0x12e5c4837a804b 0xca2012c0250fb9 0x1560d684cb0946 0x19e433d831900dd)))) (q (q (q (w 0x9202dc005129a 0x1aa031c00100ce 0x18e3d7806300b6 0x2152033c76f0ea5) (w 0x4bc000805b10f6 0xc6a035c025000a 0x21ec08585c70096 0x14000866d025e)) (q (w 0x1140358063004a 0x15402d800a800b 0x18c0028007008a 0x209c1588022800b) (w 0x400287af0356 0x140238000804b 0x1140a288ea808b 0x1eba012c0250fba))) (q (q (w 0x1f72013c001004e 0x225c60188eb00ca 0x1494613894d008f 0x1d4c036855d0c56) (w 0x1560038027000a 0xc6441285df008d 0xc6423b8753129a 0x9e003802700aa)) (q (w 0x218412f83410bf9 0x2052023c001000a 0x2a6c1a6837b0296 0x1584014813d0b8e) (w 0x11c41280070002 0x11e0138029929a 0x1564a680051771 0x2d34026820b06e1))))))) (q (q (q (q (q (q (w 0x4cc243404d8cfe 0x8c4116802b1552 0x1ecc19a85c709b6 0xd3401d402b857e) (w 0xb940ac894d0077 0xac0008005009a 0x2dbc04d80a703e2 0xc0d883a5020e)) (q (w 0x15d44a68001000a 0x22643ee8007025e 0x11c02a87530002 0x1641164047804e) (w 0x1d4a026c02302e6 0x11c47587dd0062 0x110c1914027804e 0x9c00540318606))) (q (q (w 0x62c1914025804a 0x1ebc013c06904ba 0x4e00280010026 0x4c04f80571089) (w 0x11e1a68b788027 0x4e01280130fb9 0x22d41fc81af1049 0xb6c001841f034e)) (q (w 0x1574464833d1316 0x9a02ac4a50172 0x1cc2614027855e 0xa344cd8167042e) (w 0x23241a98b3d0a6a 0x15418c8477104a 0x1ccc3da80b9094a 0x9c00387a70f5a)))) (q (q (q (w 0x1d4a02ac001000a 0x15400381b100ba 0x39c44b803c80af 0x1fac3f187db0e76) (w 0xc643f580090632 0x129405b80a50052 0x15c39d87db0fc6 0x39c00980550aea)) (q (w 0x25340128321000e 0x452004c0050002 0x77c0a3803700fe 0xe42d882bf0f66) (w 0x97419a82b10f0a 0x12943ee894d008e 0x1ebc08d85e10356 0x21f441340138ea6))) (q (q (w 0x4e00987af025e 0x12940d88ae91315 0x1f740098753000e 0x140008025000e) (w 0x171c1bd40138012 0x20941b182ab0b0e 0x1a5445a83f90df2 0x232420f82db034e)) (q (w 0x274c4c5896900c2 0x1494613894d15d2 0x18bc2ae80a514ca 0x71c3be4037894a) (w 0x16c40188695057e 0x1f9400886170042 0x27e40aa88c91412 0x58c04380f712ce))))) (q (q (q (q (w 0x29401b877101ba 0x14942ae8c2714ca 0x4631784a5129a 0x1443d981531129) (w 0x1f7c1fe80ce8063 0x27e407080f10fca 0x3740b1808712ce 0xd3445a82db0ee2)) (q (w 0x2534008812f0062 0x129432180050002 0x3c5dc4011800e 0x1f8c3bf88190ea2) (w 0x1c002894d0022 0xc657481068023 0x29140aa848701d5 0x1cec3b887eb01ba))) (q (q (w 0x2dc01483190062 0x442ba8a65014a 0x940048007094a 0x9c41d840298026) (w 0xa1c0548a910c2a 0x6c40b1827316c6 0x1f8c3bf875115d2 0x4c00885750052)) (q (w 0x2601280070012 0x23241a789251065 0x6ac15787bb0172 0x172008c7ed0f76) (w 0x1fb400880138362 0x55414680208023 0xd3c0d3850d01ee 0x58c05c88c913aa)))) (q (q (q (w 0x12941378bcf13c6 0x4c00388290eca 0x1fb442380110f0e 0x400380250012) (w 0x9ac0154009800a 0x2d4051812f002e 0x2de447385d1069a 0x209c3d784770362)) (q (w 0x2f040038821004e 0x21842cb867b092a 0xcec3ee8679161e 0x460028001129a) (w 0x2534158803b04b9 0x25643d740138bd2 0x84405f88130026 0x643ee80ab044e))) (q (q (w 0x4e4a68bc1150a 0x209c23b8b63001d 0x23ac06480ab0026 0x2c3c2ef833b0022) (w 0x19e43ee859710c2 0x4003894d1782 0x26004800b000a 0x1eba007c1e505d1)) (q (w 0x9a2008c8eb004e 0x3c407b83551842 0x2b44a885cb1412 0x20c1c5401382c6) (w 0x1c141138323084e 0x204c151806904ba 0x4c3a987af068e 0x59c4ba850907b2)))))) (q (q (q (q (q (w 0x125433c859701c2 0xb4412894d0cf6 0x11dc008807102c6 0x401680070186) (w 0x3fc0264011800a 0x19ec597800e8027 0x23aa007c013129a 0x1c00780010126)) (q (w 0x7b2007c0050002 0x7d438a816d07c6 0x1734366803310b6 0x2ca44a28a39164e) (w 0x9d431785df0676 0x2545dc8753116a 0x125433c859716e6 0x11f2009c94d0cf6))) (q (q (w 0x2c9c4fc8a650086 0x4fc38a83db052e 0x3c40548269003a 0x2b44a8847f01c2) (w 0x165c3a982e9104a 0x8e200bc163092a 0x158407785370b92 0x58c05489750a4a)) (q (w 0x1c5c136811c8033 0x4bc0588b7d0f66 0xcec40984db0032 0x209407089750bbe) (w 0x58c00b8413150a 0x30c23b800f0026 0x2cbc2cb84950022 0x19e4016830d0cf6)))) (q (q (q (w 0x40028007129a 0xe42004c0090016 0x7da005c0231132 0x6ac3b6400f830e) (w 0x12a005c00b0046 0x17b406685c70c3e 0xd3419a823102e6 0x415787ae8023)) (q (w 0x187c0c380cc8027 0x5e1a6804f00a2 0x23aa00cc34d023d 0x14000800b0026) (w 0x4e17a80088017 0x209a005c00b0fba 0x7647580010566 0x4e3ee80130089))) (q (q (w 0x1e142f4805f16ed 0x43ee801d0026 0xd7400640138012 0x4c01781b10aea) (w 0x13942f5400d8016 0xd5c2a883df046e 0xa1c38d86f5002a 0x129c30a846b08ba)) (q (w 0x282c5b7853911fa 0x168c36f84cb0aca 0x1c0d8800d12c2 0x2400580130aea) (w 0xfc3d7400b8fba 0x5dc1168330801b 0xb7445a834d0666 0x140008009001a))))) (q (q (q (q (w 0x39c01a82ba801b 0x4e00681d10016 0x22d4008832d0031 0x4c2b885a305ba) (w 0x3400480050002 0x360028001009a 0x190c07380171169 0x4641282dd04be)) (q (w 0x3d2009c45500e9 0x5b41f18ad7012e 0x40a009c07d0026 0x1240d38013050a) (w 0xb74137821704ce 0x168c47e856d1806 0x2bc024401383fa 0x168c47e856d1656))) (q (q (w 0xc1908012802b 0x3400080050022 0xe00380090016 0x129c09b801f09d9) (w 0x132c5058015015e 0xc0d88ad916c6 0x15b42d1896111fa 0x3400280010022)) (q (w 0xbd400380090016 0x5d2001c7dd0012 0x96c475400b9806 0x1d4a006c0030002) (w 0x5e41718aeb10e6 0xa9402088250b46 0x24003800d11d6 0xa006c0010006)))) (q (q (q (w 0xa8c3d740118186 0x403880028027 0xc00480130afa 0x3c03d40138002) (w 0x5600d8824801f 0x4c0048001000a 0x5e00680070022 0x26c615894f0ea5)) (q (w 0x168c32a80668033 0x2e251800a8037 0x19b400d800f0ff1 0xa0c2ba85a30016) (w 0x29da005c0190642 0x24ec23784950446 0x251451c854f0cea 0x23f4601865504ea))) (q (q (w 0x25b43178b190b46 0x6400585750b46 0x40028003002e 0x1c00880130012) (w 0x25d40294003801a 0x2a400a85a301d2 0x15d400184ab02c6 0x2400680130022)) (w 0x38001000a 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h30 h44 h50 h58 h63 h64 h66 h73 h81 h82 h113 h116 h122 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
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
  have u114 := (R u50 Z2541 50)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2189392 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4061,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u30 Z1087 30),(R u57 Z2070 57),(R Z2909 u128 128)⟩,⟨(R u71 Z363 71),(R (R (R Z1282 u73 73) u81 81) u91 91),(R u37 Z2278 37),Z3253⟩,⟨Z594,(R u30 Z1525 30),(R (R Z2457 u44 44) u176 176),Z3665⟩,⟨Z795,(R (R Z1844 u44 44) u164 164),Z2700,Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4094,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1149 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨Z444,(R (R (R u27 Z1366 27) u28 28) u155 155),Z2340,Z3325⟩,⟨Z682,Z1606,(R Z2486 u128 128),Z3824⟩,⟨Z866,(R u101 Z1898 101),Z2762,Z3978⟩⟩,⟨⟨⟨Z184,(R Z4130 u63 63),Z184,Z184⟩,Z1196,Z2217,(R u121 Z3039 121)⟩,⟨Z478,(R u30 Z1450 30),Z2368,Z3424⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1677 1) 37),Z2606,Z3908⟩,⟨(R u27 Z922 27),(R u101 Z1939 101),(R Z2800 u114 114),Z4002⟩⟩,⟨⟨(R u71 Z319 71),Z1224,Z2261,(R u121 Z3138 121)⟩,⟨Z526,(R u30 Z1509 30),Z2389,Z3599⟩,⟨Z770,Z1773,(R u50 Z2651 50),Z3932⟩,⟨(R (R Z1018 u82 82) u116 116),Z2029,Z2859,Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4067,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1112,Z2086,(R u57 Z2921 57)⟩,⟨(R u71 Z368 71),(R (R (R Z1336 u82 82) u94 94) u122 122),(R u101 Z2310 101),(R Z3259 u128 128)⟩,⟨Z599,(R u27 Z1559 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3690⟩,⟨Z800,(R Z1865 u116 116),(R u37 Z2716 37),(R Z3959 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4099,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1171 71),(R Z2164 u122 122),Z2999⟩,⟨Z451,Z1434,Z2344,Z3352⟩,⟨(R Z699 u94 94),Z1637,(R u57 (R u50 Z2497 50) 57),Z3869⟩,⟨Z875,(R u37 Z1906 37),Z2767,Z3983⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4142,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1201,Z2222,(R (R Z3101 u122 122) u128 128)⟩,⟨(R (R Z487 u66 66) u73 73),(R Z1495 u94 94),Z2372,Z3443⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1703 65) 101),(R Z2618 u179 179),Z3914⟩,⟨(R u27 Z935 27),(R u37 (R u7 Z1962 7) 37),Z2807,Z4006⟩⟩,⟨⟨(R u71 Z328 71),Z1228,Z2265,(R u121 Z3149 121)⟩,⟨Z547,(R u30 Z1513 30),Z2411,Z3604⟩,⟨Z774,Z1813,Z2656,(R Z3938 u63 63)⟩,⟨(R (R Z1022 u82 82) u116 116),Z2048,Z2875,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4077,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1125 u82 82),(R Z2112 u73 73),(R u57 Z2925 57)⟩,⟨(R u1 Z389 1),(R (R (R Z1340 u82 82) u94 94) u122 122),(R u101 Z2322 101),Z3263⟩,⟨(R (R Z647 u69 69) u73 73),Z1581,Z2468,Z3752⟩,⟨Z804,(R Z1869 u116 116),(R u101 Z2734 101),Z3966⟩⟩,⟨⟨⟨Z157,Z4111,Z157,Z157⟩,Z1182,(R Z2169 u122 122),(R u57 Z3013 57)⟩,⟨Z455,Z1438,Z2348,Z3384⟩,⟨(R Z704 u94 94),(R (R Z1654 u94 94) u128 128),(R u50 Z2547 50),Z3898⟩,⟨(R u50 Z879 50),(R u37 Z1911 37),Z2773,Z3987⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4162,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1210,Z2253,(R u57 Z3110 57)⟩,⟨Z494,(R u30 Z1501 30),Z2376,Z3500⟩,⟨(R u71 Z751 71),Z1727,(R (R Z2642 u113 113) u116 116),Z3921⟩,⟨Z970,(R u101 (R u71 Z1988 71) 101),(R Z2832 u63 63),Z4013⟩⟩,⟨⟨Z334,(R u57 Z1244 57),Z2269,(R u30 Z3167 30)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u30 Z1517 30),Z2427,Z3613⟩,⟨Z778,Z1819,(R u50 Z2660 50),Z3942⟩,⟨Z1041,Z2055,(R (R Z2884 u64 64) u184 184),Z4052⟩⟩⟩,⟨⟨⟨⟨Z88,Z4085,Z88,Z88⟩,(R u7 Z1137 7),Z2126,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z410 u137 137),(R (R (R u27 Z1362 27) u28 28) u155 155),Z2332,Z3321⟩,⟨(R u30 Z668 30),Z1589,(R Z2482 u128 128),Z3757⟩,⟨(R u1 Z814 1),(R u101 Z1889 101),(R u50 Z2754 50),Z3971⟩⟩,⟨⟨⟨Z161,Z4118,Z161,Z161⟩,Z1191,(R (R Z2191 u44 44) u171 171),(R u121 Z3027 121)⟩,⟨Z459,(R Z1442 u91 91),Z2361,Z3390⟩,⟨(R u7 Z713 7),(R (R Z1658 u94 94) u128 128),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3902⟩,⟨(R u50 Z884 50),(R u101 Z1934 101),Z2793,Z3996⟩⟩,⟨⟨(R u7 Z312 7),Z1217,Z2257,(R Z3129 u63 63)⟩,⟨(R u27 Z505 27),(R u30 Z1505 30),Z2381,Z3545⟩,⟨Z764,Z1749,(R Z2646 u113 113),Z3925⟩,⟨(R (R Z994 u28 28) u148 148),Z2011,Z2841,Z4019⟩⟩,⟨⟨(R u7 Z342 7),(R u57 (R u27 Z1251 27) 57),Z2273,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨Z575,(R u30 Z1521 30),Z2439,Z3644⟩,⟨Z788,Z1831,Z2664,Z3947⟩,⟨Z1058,Z2060,Z2895,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4063,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u30 Z1091 30),(R u57 Z2074 57),(R (R Z2910 u116 116) u128 128)⟩,⟨(R u71 Z365 71),Z1288,(R u37 Z2290 37),Z3256⟩,⟨Z596,Z1553,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3666⟩,⟨Z796,Z1849,(R u37 Z2703 37),Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4095,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1165 71),(R (R Z2142 u58 58) u170 170),(R u121 Z2941 121)⟩,⟨Z446,Z1431,Z2341,Z3327⟩,⟨Z683,(R u30 Z1608 30),(R Z2487 u128 128),Z3854⟩,⟨(R u50 Z868 50),(R u101 Z1899 101),(R u50 Z2764 50),(R Z3979 u63 63)⟩⟩,⟨⟨⟨Z185,(R Z4131 u63 63),Z185,Z185⟩,Z1197,Z2218,Z3052⟩,⟨Z479,(R Z1473 u157 157),Z2369,Z3425⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1678 1) 37),Z2613,Z3910⟩,⟨(R u27 Z926 27),(R u101 Z1940 101),(R Z2802 u114 114),Z4003⟩⟩,⟨⟨(R u71 Z320 71),Z1225,Z2262,(R u121 Z3142 121)⟩,⟨(R (R Z540 u73 73) u91 91),(R u30 Z1510 30),(R Z2406 u63 63),Z3601⟩,⟨Z771,Z1787,Z2652,Z3934⟩,⟨(R (R Z1019 u82 82) u116 116),Z2031,Z2862,Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z4070,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,Z1118,(R u121 Z2093 121),(R u57 Z2922 57)⟩,⟨(R u71 Z369 71),(R (R Z1337 u94 94) u122 122),(R u101 Z2311 101),(R Z3260 u128 128)⟩,⟨(R Z623 u5 5),(R u27 Z1564 27),Z2462,Z3691⟩,⟨Z801,Z1866,(R u37 Z2719 37),Z3961⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,(R u71 Z1172 71),(R Z2166 u122 122),(R u57 Z3001 57)⟩,⟨Z452,Z1435,Z2345,Z3353⟩,⟨(R Z701 u94 94),Z1638,(R u57 Z2499 57),Z3870⟩,⟨Z876,(R u37 Z1907 37),Z2768,Z3984⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4143,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1202,Z2250,(R (R Z3102 u116 116) u122 122)⟩,⟨(R (R Z488 u66 66) u73 73),(R Z1496 u94 94),Z2373,Z3469⟩,⟨(R u71 Z746 71),Z1712,(R Z2619 u179 179),Z3916⟩,⟨Z940,(R u37 (R u7 Z1971 7) 37),Z2810,Z4007⟩⟩,⟨⟨(R u71 Z330 71),Z1231,Z2266,(R u121 Z3150 121)⟩,⟨Z548,(R u30 Z1514 30),Z2414,Z3608⟩,⟨Z775,Z1814,Z2657,Z3939⟩,⟨Z1023,Z2051,(R (R Z2880 u64 64) u184 184),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4080,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1128 u82 82) u94 94),Z2117,(R u57 Z2926 57)⟩,⟨(R u1 Z395 1),(R u27 Z1352 27),Z2325,Z3317⟩,⟨(R (R Z651 u69 69) u73 73),Z1582,Z2470,Z3753⟩,⟨Z806,(R Z1870 u116 116),(R u101 Z2736 101),Z3967⟩⟩,⟨⟨⟨Z158,Z4112,Z158,Z158⟩,Z1183,Z2170,(R u57 (R u27 Z3014 27) 57)⟩,⟨Z456,Z1439,Z2356,Z3385⟩,⟨Z705,(R (R Z1655 u94 94) u128 128),(R u50 Z2551 50),Z3899⟩,⟨(R u50 Z880 50),(R u37 Z1913 37),Z2781,Z3989⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4163,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1212,Z2254,(R u57 Z3111 57)⟩,⟨(R u27 Z496 27),(R u30 Z1502 30),Z2377,Z3505⟩,⟨Z758,(R u50 Z1729 50),(R (R Z2643 u113 113) u116 116),Z3922⟩,⟨Z971,(R u101 (R u71 Z1997 71) 101),Z2833,Z4015⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1245 57),Z2270,(R u30 Z3178 30)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u30 Z1518 30),Z2430,Z3632⟩,⟨Z779,Z1821,(R u50 Z2661 50),Z3944⟩,⟨(R Z1044 u5 5),Z2056,(R (R Z2885 u64 64) u184 184),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4086,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1139 7),Z2135,(R u121 Z2935 121)⟩,⟨Z440,(R (R (R u27 Z1363 27) u28 28) u155 155),Z2333,Z3322⟩,⟨(R u30 Z671 30),Z1594,Z2483,Z3820⟩,⟨(R u1 Z827 1),(R u101 Z1890 101),Z2755,Z3972⟩⟩,⟨⟨⟨Z162,Z4122,Z162,Z162⟩,Z1193,(R (R Z2193 u44 44) u171 171),(R u121 Z3028 121)⟩,⟨Z460,(R Z1444 u91 91),Z2362,Z3412⟩,⟨(R u7 Z714 7),Z1659,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3903⟩,⟨Z917,(R u101 Z1935 101),Z2794,Z3997⟩⟩,⟨⟨(R u7 Z315 7),Z1219,Z2258,(R u121 Z3132 121)⟩,⟨(R u27 Z509 27),(R u30 Z1506 30),Z2382,Z3546⟩,⟨Z765,(R (R Z1761 u66 66) u114 114),(R u50 Z2648 50),Z3926⟩,⟨(R (R Z995 u28 28) u148 148),Z2022,Z2843,Z4020⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z1253 57),Z2274,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨Z588,(R u30 Z1522 30),Z2444,Z3645⟩,⟨Z790,(R (R Z1839 u44 44) u164 164),Z2665,Z3948⟩,⟨(R (R Z1072 u69 69) u81 81),Z2061,(R (R Z2906 u116 116) u128 128),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4064 u63 63),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u30 Z1094 30),(R u57 Z2076 57),(R (R Z2911 u116 116) u128 128)⟩,⟨(R u71 Z366 71),(R u30 Z1305 30),(R u101 Z2304 101),Z3257⟩,⟨Z597,(R u27 Z1554 27),(R (R Z2459 u64 64) u176 176),Z3670⟩,⟨Z797,Z1851,(R u37 Z2712 37),Z3957⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4096,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1167 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨Z447,Z1432,Z2342,Z3328⟩,⟨Z685,(R u30 Z1609 30),(R u57 (R u50 Z2490 50) 57),Z3866⟩,⟨(R u50 Z871 50),(R u101 Z1901 101),(R u50 Z2765 50),Z3980⟩⟩,⟨⟨⟨Z186,Z4137,Z186,Z186⟩,Z1199,Z2220,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨Z482,Z1487,Z2370,Z3427⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1692 65) 101),(R Z2615 u179 179),Z3912⟩,⟨(R u27 Z928 27),(R u101 Z1941 101),(R Z2804 u114 114),Z4004⟩⟩,⟨⟨(R u71 Z321 71),Z1226,Z2263,(R u121 Z3143 121)⟩,⟨(R (R Z545 u73 73) u91 91),(R u30 Z1511 30),(R Z2408 u63 63),Z3602⟩,⟨Z772,Z1788,Z2654,Z3935⟩,⟨(R (R Z1020 u82 82) u116 116),Z2033,Z2863,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4071,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1123 u82 82) u94 94),(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨(R u71 Z370 71),(R (R Z1338 u82 82) u122 122),(R u101 Z2317 101),(R Z3261 u128 128)⟩,⟨Z628,(R u27 Z1565 27),Z2463,Z3696⟩,⟨Z802,(R Z1867 u116 116),(R Z2722 u181 181),Z3962⟩⟩,⟨⟨⟨Z155,(R Z4102 u63 63),Z155,Z155⟩,(R u71 Z1174 71),(R Z2167 u122 122),(R u57 Z3002 57)⟩,⟨Z453,Z1436,Z2346,Z3359⟩,⟨(R Z702 u94 94),Z1649,(R u57 Z2503 57),Z3896⟩,⟨(R u50 Z877 50),(R u37 Z1908 37),(R u50 Z2770 50),Z3985⟩⟩,⟨⟨⟨Z287,Z4144,Z287,Z287⟩,Z1203,Z2251,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨(R (R Z490 u66 66) u73 73),(R Z1497 u94 94),Z2374,Z3470⟩,⟨(R u71 Z748 71),Z1723,Z2639,Z3919⟩,⟨(R (R Z964 u81 81) u91 91),(R u37 (R u7 Z1973 7) 37),Z2813,Z4009⟩⟩,⟨⟨(R u71 Z331 71),Z1235,Z2267,Z3158⟩,⟨Z551,(R u30 Z1515 30),Z2418,Z3609⟩,⟨Z776,Z1817,(R u50 Z2658 50),Z3940⟩,⟨Z1028,Z2052,(R (R Z2881 u64 64) u184 184),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4083,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,Z2122,(R u57 Z2927 57)⟩,⟨(R u1 Z396 1),(R u27 Z1353 27),Z2329,Z3319⟩,⟨Z652,Z1583,Z2472,Z3754⟩,⟨Z808,(R u37 Z1876 37),(R u101 Z2742 101),Z3968⟩⟩,⟨⟨⟨Z159,Z4115,Z159,Z159⟩,Z1184,Z2181,(R u57 (R u27 Z3015 27) 57)⟩,⟨Z457,Z1440,Z2358,Z3386⟩,⟨(R u7 Z707 7),(R (R Z1656 u94 94) u128 128),(R u50 Z2560 50),Z3900⟩,⟨(R u50 Z882 50),(R u101 Z1932 101),Z2783,Z3990⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4165,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1213,Z2255,(R u57 Z3112 57)⟩,⟨(R u27 Z499 27),(R u30 Z1503 30),Z2378,Z3519⟩,⟨Z759,(R u50 Z1732 50),(R (R Z2644 u113 113) u116 116),Z3923⟩,⟨Z982,(R u101 (R u71 Z1999 71) 101),Z2834,(R Z4016 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),(R u57 (R u27 Z1248 27) 57),Z2271,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u30 Z1519 30),Z2432,Z3635⟩,⟨Z782,Z1822,(R u50 Z2662 50),Z3945⟩,⟨(R Z1047 u5 5),Z2057,Z2888,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4088,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1146 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨Z441,(R (R (R u27 Z1364 27) u28 28) u155 155),Z2335,Z3323⟩,⟨Z679,Z1595,(R Z2484 u128 128),Z3821⟩,⟨(R Z833 u145 145),(R u101 Z1891 101),(R u50 Z2758 50),Z3975⟩⟩,⟨⟨⟨Z163,Z4123,Z163,Z163⟩,Z1194,(R (R Z2194 u44 44) u171 171),(R u121 Z3036 121)⟩,⟨Z461,(R Z1445 u91 91),Z2365,Z3415⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1666 1) 37),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3904⟩,⟨Z918,(R u101 Z1937 101),Z2795,Z3999⟩⟩,⟨⟨(R u7 Z316 7),Z1222,Z2259,(R u121 Z3136 121)⟩,⟨(R u27 Z512 27),(R u30 Z1507 30),Z2383,Z3550⟩,⟨Z768,(R (R Z1763 u66 66) u114 114),(R u50 Z2649 50),Z3930⟩,⟨(R (R Z996 u28 28) u148 148),Z2025,Z2850,Z4021⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z1254 57),Z2275,(R (R Z3209 u94 94) u122 122)⟩,⟨Z591,(R u30 Z1523 30),Z2450,Z3651⟩,⟨Z791,(R (R Z1842 u44 44) u164 164),Z2666,Z3950⟩,⟨(R (R Z1075 u69 69) u81 81),Z2064,(R (R Z2907 u116 116) u128 128),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4066,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1105,(R u57 Z2080 57),(R u57 Z2920 57)⟩,⟨(R u71 Z367 71),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2307 101),(R Z3258 u128 128)⟩,⟨Z598,(R u27 Z1558 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3689⟩,⟨Z798,Z1857,(R u37 Z2714 37),Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4098,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1169 71),Z2156,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨Z450,Z1433,Z2343,Z3351⟩,⟨Z696,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 (R u50 Z2493 50) 57),Z3868⟩,⟨(R u50 Z873 50),(R u101 (R Z1904 u69 69) 101),(R u50 Z2766 50),Z3981⟩⟩,⟨⟨⟨Z187,Z4138,Z187,Z187⟩,Z1200,Z2221,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨Z485,(R Z1494 u94 94),Z2371,Z3430⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1698 65) 101),(R Z2616 u179 179),Z3913⟩,⟨(R u27 Z932 27),Z1958,Z2806,Z4005⟩⟩,⟨⟨(R u71 Z327 71),Z1227,Z2264,(R u121 Z3144 121)⟩,⟨Z546,(R u30 Z1512 30),Z2409,Z3603⟩,⟨Z773,Z1799,Z2655,Z3936⟩,⟨(R Z1021 u116 116),Z2034,Z2869,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4076,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1124 u82 82) u94 94),(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨Z386,(R (R (R Z1339 u82 82) u94 94) u122 122),(R u101 Z2320 101),(R Z3262 u128 128)⟩,⟨Z635,(R Z1577 u63 63),Z2465,Z3701⟩,⟨Z803,(R Z1868 u116 116),(R u101 Z2729 101),Z3964⟩⟩,⟨⟨⟨Z156,Z4103,Z156,Z156⟩,(R u71 Z1175 71),(R Z2168 u122 122),(R u57 (R u27 Z3003 27) 57)⟩,⟨Z454,Z1437,Z2347,Z3382⟩,⟨(R Z703 u94 94),(R Z1653 u94 94),(R u57 Z2506 57),Z3897⟩,⟨Z878,(R u37 Z1910 37),(R u50 Z2771 50),Z3986⟩⟩,⟨⟨⟨Z293,Z4145,Z293,Z293⟩,Z1206,Z2252,Z3105⟩,⟨Z493,(R Z1498 u94 94),Z2375,Z3472⟩,⟨(R u71 Z749 71),(R u50 Z1726 50),(R (R Z2641 u113 113) u116 116),Z3920⟩,⟨(R (R Z969 u81 81) u91 91),(R u37 (R u7 Z1974 7) 37),(R Z2830 u63 63),Z4010⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 (R u27 Z1239 27) 57),Z2268,Z3166⟩,⟨Z557,(R u30 Z1516 30),Z2420,Z3610⟩,⟨Z777,Z1818,(R u50 Z2659 50),Z3941⟩,⟨Z1034,Z2054,(R Z2882 u184 184),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4084,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1135 7),Z2124,(R u57 Z2928 57)⟩,⟨(R u1 Z402 1),(R u27 Z1358 27),Z2330,Z3320⟩,⟨(R u30 Z664 30),Z1588,Z2474,Z3756⟩,⟨Z809,(R u37 (R Z1888 u5 5) 37),Z2753,Z3969⟩⟩,⟨⟨⟨Z160,Z4117,Z160,Z160⟩,Z1189,Z2188,(R u121 Z3026 121)⟩,⟨Z458,(R Z1441 u91 91),Z2359,Z3388⟩,⟨(R u7 Z710 7),(R Z1657 u128 128),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3901⟩,⟨(R u50 Z883 50),(R u101 Z1933 101),Z2788,Z3991⟩⟩,⟨⟨(R u7 Z306 7),Z1215,Z2256,(R u57 Z3124 57)⟩,⟨(R u27 Z503 27),(R u30 Z1504 30),Z2380,Z3524⟩,⟨Z762,Z1734,(R Z2645 u116 116),Z3924⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),Z2837,Z4018⟩⟩,⟨⟨(R u7 Z341 7),(R u57 (R u27 Z1250 27) 57),Z2272,(R (R Z3205 u122 122) u128 128)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u30 Z1520 30),Z2435,Z3639⟩,⟨Z787,Z1825,(R u50 Z2663 50),Z3946⟩,⟨Z1051,Z2059,Z2889,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4090,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1148 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨Z443,(R (R (R u27 Z1365 27) u28 28) u155 155),Z2336,Z3324⟩,⟨Z680,(R Z1600 u91 91),(R Z2485 u128 128),Z3823⟩,⟨Z865,(R u101 Z1895 101),(R u50 Z2760 50),Z3976⟩⟩,⟨⟨⟨Z164,Z4124,Z164,Z164⟩,Z1195,(R (R Z2195 u44 44) u171 171),(R u121 Z3037 121)⟩,⟨Z465,Z1447,Z2367,Z3417⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1672 1) 37),Z2594,Z3907⟩,⟨(R u27 Z919 27),(R u101 Z1938 101),Z2799,Z4001⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1223,Z2260,(R u121 Z3137 121)⟩,⟨Z515,(R u30 Z1508 30),Z2386,Z3551⟩,⟨Z769,Z1765,(R u50 Z2650 50),Z3931⟩,⟨(R Z1017 u82 82),Z2028,Z2855,Z4022⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z1268 121),Z2276,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z593,(R u30 Z1524 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨Z794,(R (R Z1843 u44 44) u164 164),Z2667,Z3951⟩,⟨Z1076,(R u57 Z2067 57),(R Z2908 u116 116),Z4060⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
