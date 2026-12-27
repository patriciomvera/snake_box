import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15302516836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827026571307) (lf 122060220711062) (lf 3522861)) (node (lf 14026940557) (lf 104465954168998) (lf 140202699612375) (lf 3457381)) (node (lf 7969822186296669536392) (lf 1564857) (lf 68726792478821) (lf 15301640199)) (node (lf 1368227) (lf 100344827939109294114897932) (lf 8255135803) (lf 117659287601196))) (node (node (node (lf 1237127) (lf 138552827412566) (lf 1237127) (lf 1237127)) (lf 1062944631225090188) (lf 6376087635) (lf 3440955)) (node (lf 46731190542357) (lf 1531963) (lf 1013431976714764448) (lf 3482023)) (node (lf 10478164982626875818004) (lf 97926090784102505085681668) (lf 16980484301) (lf 10201194520)) (node (lf 55528357404677) (lf 1827023) (lf 1040509) (lf 126455917625396))) (node (node (lf 110511187435657) (lf 26941189365801) (lf 68725718556749) (lf 3195211)) (node (lf 1237015) (lf 16980074653) (lf 195719848296484) (lf 3391869)) (node (lf 6375596055) (lf 40136939708425) (lf 140203773452463) (lf 10469629980)) (node (lf 56628003282983) (lf 5839167571) (lf 3522821) (lf 109963645616186))) (node (node (lf 647215) (lf 1387137825643986964) (lf 8265136760400524181660) (lf 3539285)) (node (lf 963870386419851398) (lf 11732696719070832476190) (lf 15638257865) (lf 12080021511)) (node (lf 10805813401) (lf 876623) (lf 1040503) (lf 13892911144)) (node (lf 8486322024707295297670) (lf 120960776315076) (lf 3408153) (lf 16912449603)))) (node (node (node (node (lf 2483101701) (lf 16913129596) (lf 2483101701) (lf 2483101701)) (lf 1053944579064422562) (lf 123709622509769) (lf 3391797)) (node (lf 1543675923) (lf 104465886920854) (lf 1843297) (lf 3408231)) (node (lf 32437539397651) (lf 12752191648) (lf 68726792429613) (lf 16912449543)) (node (lf 55528088969251) (lf 14832738501) (lf 16980484317) (lf 138550008840236))) (node (node (node (lf 40133315338245) (lf 138553498501216) (lf 40133315338245) (lf 40133315338245)) (lf 7449485359) (lf 14832853147) (lf 3277119)) (node (lf 29139004465157) (lf 11585104751532957843482) (lf 1892581) (lf 3506547)) (node (lf 10805813397) (lf 125358017413317) (lf 9298226494919463764140) (lf 123155503644696)) (node (lf 95119098552483) (lf 44535388905489) (lf 3195139) (lf 12214362166))) (node (node (lf 900812294115631238) (lf 3959857203) (lf 105180088500219139439820828) (lf 3342667)) (node (lf 47830836387863) (lf 1417373) (lf 130307766132901) (lf 3539325)) (node (lf 10671579287) (lf 1477224663142154248) (lf 15906709713) (lf 123155772080156)) (node (lf 88858040197222780681601030) (lf 5839151123) (lf 3227913) (lf 117660227125306))) (node (node (lf 1433745) (lf 101167217803412) (lf 1826911) (lf 3490135)) (node (lf 1261021641035644936) (lf 17114325179) (lf 15638241449) (lf 12482723847)) (node (lf 10805780625) (lf 1695949) (lf 8523800679) (lf 125355600674856)) (node (lf 1333088032240467976) (lf 120960574849172) (lf 3244315) (lf 117661166649416)))) (node (node (node (node (lf 4630814725) (lf 123159530176596) (lf 4630814725) (lf 4630814725)) (lf 59926403964965) (lf 119311307448473) (lf 3522869)) (node (lf 15944596496403) (lf 12416639145) (lf 123710025212065) (lf 3359083)) (node (lf 119859250970779) (lf 1613893) (lf 13429788191944845393964) (lf 85772107743256)) (node (lf 29140078370853) (lf 15906480269) (lf 69826438225983) (lf 12080144436))) (node (node (node (lf 22541666230281) (lf 139653278580836) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 53332555817045) (lf 3227975)) (node (lf 83418980732527781374738436) (lf 1532077) (lf 1892515) (lf 3424633)) (node (lf 14832345229) (lf 98530627489893313900199942) (lf 16040943847) (lf 139648178307096)) (node (lf 99517413531813) (lf 14027432137) (lf 3285391) (lf 116560447045686))) (node (node (lf 42334217805837) (lf 3691405347) (lf 139103053766869) (lf 3178833)) (node (lf 84023517438318590189256710) (lf 16980025517) (lf 1892455) (lf 10200743943)) (node (lf 1318945) (lf 128106595131529) (lf 15973810384) (lf 139648446742556)) (node (lf 100617059377319) (lf 51132995624981) (lf 3260687) (lf 138550948364346))) (node (node (lf 927837191354318982) (lf 11437260579116744491030) (lf 105785658228184424664121374) (lf 3211615)) (node (lf 84122774184073) (lf 17114325167) (lf 7449976939) (lf 1105999)) (node (lf 8264866511433774596240) (lf 1925327) (lf 7986798647) (lf 98967589650476)) (node (lf 128105521160329) (lf 12618104422856248672278) (lf 3391779) (lf 138551887888456)))) (node (node (node (node (lf 188423) (lf 139652204838996) (lf 188423) (lf 188423)) (lf 11068532859376786243596) (lf 1794139) (lf 3473719)) (node (lf 46731190509587) (lf 12416622745) (lf 123709890961617) (lf 3211631)) (node (lf 51129237069837) (lf 46734143692805) (lf 139104127639781) (lf 100065759117336)) (node (lf 55528894308389) (lf 778319) (lf 17114710206) (lf 116560312827956))) (node (node (lf 79790579942186610048679940) (lf 12819226791) (lf 68725718605853) (lf 3408201)) (node (lf 98966516727957) (lf 12550840477) (lf 59930162274341) (lf 3539321)) (node (lf 6375612447) (lf 963883583378350214) (lf 16040911023) (lf 100066027552796)) (node (lf 1368103) (lf 123709085524113) (lf 3449251) (lf 126456051843126))) (node (node (lf 112161729937549) (lf 1482805) (lf 139103322218701) (lf 3391829)) (node (lf 118209782161559) (lf 34638576148527) (lf 13208400242012120989734) (lf 11274616839)) (node (lf 10625756950164884652048) (lf 8560262142083443753096) (lf 1007699) (lf 102265856147496)) (node (lf 127005875298467) (lf 1531274456545771540) (lf 3522835) (lf 14362001475))) (node (node (lf 5435957257) (lf 11437512784544503480342) (lf 123710025195679) (lf 3514795)) (node (lf 119307817394313) (lf 140200551866543) (lf 16040960235) (lf 14362001415)) (node (lf 10699336765825203077155) (lf 5436448837) (lf 8389615707) (lf 109962706092076)) (node (lf 1044936279962468488) (lf 122060287959238) (lf 3309863) (lf 14362001487))))) (node (node (node (node (node (lf 1335431) (lf 15435874383) (lf 1335431) (lf 1335431)) (lf 32438613270563) (lf 123709622509781) (lf 3211569)) (node (lf 10805715081) (lf 104465954168982) (lf 140202699612319) (lf 3506533)) (node (lf 7969822190145161576584) (lf 1564833) (lf 59930565189677) (lf 15301927012)) (node (lf 1351717) (lf 14027432133) (lf 2072701) (lf 123156845821996))) (node (node (node (lf 1368199) (lf 139652339056726) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 6107586587) (lf 3522875)) (node (lf 29138736029701) (lf 11584834533905444192282) (lf 1013431976714698912) (lf 3359091)) (node (lf 10478164982626875817996) (lf 117111747322053) (lf 16980484269) (lf 13892780056)) (node (lf 55528894275589) (lf 1958095) (lf 1040481) (lf 138550545711156))) (node (node (lf 110512261177481) (lf 26941055115281) (lf 51132995575837) (lf 3244363)) (node (lf 30238247673875) (lf 1482925) (lf 1603340847750348836) (lf 3416479)) (node (lf 6375858207) (lf 44535120437257) (lf 9372022478413690945710) (lf 13892812828)) (node (lf 56628540153895) (lf 6107603027) (lf 3547567) (lf 12482895930))) (node (node (lf 9961593105864873607174) (lf 1387137825643986964) (lf 9298167940976811344028) (lf 3359063)) (node (lf 1253401) (lf 12819325111) (lf 15638257833) (lf 12080701492)) (node (lf 123705863938201) (lf 876611) (lf 974951) (lf 116559507521576)) (node (lf 1384489) (lf 990910679573102740) (lf 3473689) (lf 17046683715)))) (node (node (node (node (lf 4630585349) (lf 17046683727) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 123709622509721) (lf 3424565)) (node (lf 1812111379) (lf 12416639157) (lf 12986944728738600452128) (lf 3457383)) (node (lf 50031738724379) (lf 565315) (lf 59930162339885) (lf 16912539772)) (node (lf 29140078338083) (lf 15906480325) (lf 16980476124) (lf 139649520484396))) (node (node (node (lf 22541666164741) (lf 139653010145376) (lf 22541666164741) (lf 22541666164741)) (lf 3154468903) (lf 14967070875) (lf 3547567)) (node (lf 46731190509573) (lf 11585104749883086422042) (lf 1925349) (lf 3252619)) (node (lf 10537312397) (lf 125358554316997) (lf 1957999) (lf 125354526933016)) (node (lf 99517145063587) (lf 53331750363153) (lf 3227907) (lf 109963377180726))) (node (node (lf 900812294652502150) (lf 3557187619) (lf 123709890978005) (lf 3391821)) (node (lf 47832447000599) (lf 2072749) (lf 128108474179749) (lf 3359103)) (node (lf 14966579355) (lf 1477224663142137864) (lf 130857723298000) (lf 125354795368476)) (node (lf 88859811084653856798556166) (lf 102157552558725185994768402) (lf 3162383) (lf 123157785346106))) (node (node (lf 1302663) (lf 1499191) (lf 53332690034775) (lf 3539287)) (node (lf 1261025489527685128) (lf 12819292335) (lf 15638012073) (lf 12483354682)) (node (lf 123705863905425) (lf 1794253) (lf 8523800663) (lf 126455112319016)) (node (lf 1333091880732508168) (lf 990910679573102740) (lf 3522845) (lf 123158724870216)))) (node (node (node (node (lf 78582687194285503361908741) (lf 125358553464916) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 59926403915789) (lf 123709622395033) (lf 3359031)) (node (lf 29138736029715) (lf 12416639129) (lf 123710025179345) (lf 3441003)) (node (lf 1286173) (lf 46734412161093) (lf 15906726117) (lf 92369177608216)) (node (lf 24741763391493) (lf 8707854109071898083468) (lf 115457101795695841518534718) (lf 109963242962996))) (node (node (node (lf 40133852274697) (lf 138553901154406) (lf 40133852274697) (lf 40133852274697)) (lf 11745452199) (lf 53332555816989) (lf 3260743)) (node (lf 99516339658901) (lf 1532061) (lf 1925283) (lf 3449251)) (node (lf 8117288054694580748428) (lf 98531217785703672605851654) (lf 17114718443) (lf 92369446043676)) (node (lf 125906229469349) (lf 15101206733) (lf 3326211) (lf 117659958689846))) (node (node (lf 112710479126669) (lf 3691405331) (lf 123709890928845) (lf 3211601)) (node (lf 84023517546408279781031942) (lf 16980025501) (lf 1612353545167495238) (lf 10201653272)) (node (lf 18144022470681) (lf 119311039013001) (lf 15839592656) (lf 94569274638376)) (node (lf 127005338443943) (lf 46734814781461) (lf 3293455) (lf 139650460008506))) (node (node (lf 1187857) (lf 11437512784544503578662) (lf 105785658223678075989245982) (lf 3277151)) (node (lf 88520954929289) (lf 17114325151) (lf 7315742763) (lf 1695879)) (node (lf 1335331) (lf 1925339) (lf 7986667575) (lf 100067101294636)) (node (lf 828755251310133384) (lf 12618104419007622332438) (lf 3457315) (lf 139651399532616)))) (node (node (node (node (lf 319495) (lf 123159664394326) (lf 319495) (lf 319495)) (lf 15906218155) (lf 6376104027) (lf 3522871)) (node (lf 46732801122323) (lf 101716973658265) (lf 123709890896033) (lf 3244399)) (node (lf 18143888187405) (lf 55530236715013) (lf 16980484325) (lf 102264782405656)) (node (lf 55528088969221) (lf 909391) (lf 17114579134) (lf 117659824472116))) (node (node (lf 79791760533807327459983364) (lf 16040452263) (lf 53332555767837) (lf 3424585)) (node (lf 116558702772373) (lf 16980074677) (lf 195720318328900) (lf 3187075)) (node (lf 2080595991) (lf 1035941177416278150) (lf 17114718383) (lf 102265050841116)) (node (lf 30239321546787) (lf 14027399313) (lf 3482023) (lf 138550679928886))) (node (node (lf 112161730035853) (lf 1387137825643986964) (lf 123709890863261) (lf 3424597)) (node (lf 118209782210711) (lf 34638576148511) (lf 1071984270166769830) (lf 11275395112)) (node (lf 10805829785) (lf 647245) (lf 1007667) (lf 11274838056)) (node (lf 127005875364007) (lf 1531270608053633044) (lf 3178773) (lf 15033172035))) (node (node (lf 3288604689) (lf 93696104730988573316399126) (lf 140202833862871) (lf 3375461)) (node (lf 6789122479188201341064) (lf 140200551833775) (lf 1941739) (lf 14362402902)) (node (lf 11208532131) (lf 7315529805) (lf 8389615675) (lf 11543371820)) (node (lf 1044936279962452104) (lf 999917878962077846) (lf 3457321) (lf 15033172047))))) (node (node (node (node (node (lf 1327238) (lf 15436734566) (lf 1327238) (lf 1327238)) (lf 58827831877675) (lf 119311441764553) (lf 3309873)) (node (lf 14026940553) (lf 101167352037526) (lf 8265145767599913156766) (lf 3539301)) (node (lf 7969822190145161560200) (lf 12819308705) (lf 68726792478765) (lf 15435874311)) (node (lf 24741763391523) (lf 14832771277) (lf 8389501021) (lf 125355869110316))) (node (node (node (lf 1630343) (lf 125359358771296) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 104576584825608357357961242) (lf 3211583)) (node (lf 46730922074117) (lf 11585104751532957909034) (lf 1013431976446263456) (lf 3391859)) (node (lf 10478164980977407000588) (lf 125908377215173) (lf 15906480301) (lf 116558433779736)) (node (lf 88255274378863047984037892) (lf 1712209) (lf 1024097) (lf 139650057355316))) (node (node (lf 110512261243017) (lf 1369121227842879504) (lf 68725718556701) (lf 3260747)) (node (lf 47830433718291) (lf 1482909) (lf 15906709733) (lf 3441021)) (node (lf 10805829783) (lf 1477224663142154308) (lf 16040960233) (lf 116558702215196)) (node (lf 56628540137507) (lf 5704933395) (lf 3178761) (lf 13893058618))) (node (node (lf 1187975) (lf 169328347742228) (lf 9298154428528259072156) (lf 3408215)) (node (lf 10330320810210796666888) (lf 12819325103) (lf 128108608430249) (lf 12214255623)) (node (lf 123705863938193) (lf 876635) (lf 974935) (lf 117659019165736)) (node (lf 22542605918217) (lf 120960776315028) (lf 3490073) (lf 13422420040)))) (node (node (node (node (lf 2483200005) (lf 17047347326) (lf 2483200005) (lf 2483200005)) (lf 59926672416811) (lf 123709622493385) (lf 3473717)) (node (lf 82814444134824463330082835) (lf 101717107974313) (lf 123710025212121) (lf 3506535)) (node (lf 10404368998033204142098) (lf 581699) (lf 68726792233005) (lf 17046683655)) (node (lf 55528357404707) (lf 15906611405) (lf 2089087) (lf 100067638165556))) (node (node (node (lf 40133852209157) (lf 126459138850916) (lf 40133852209157) (lf 40133852209157)) (lf 4228243495) (lf 122060556427418) (lf 3178821)) (node (lf 46732801187861) (lf 104466155389082) (lf 1876131) (lf 3375481)) (node (lf 121506572181645) (lf 1630279) (lf 61030076833839) (lf 126454038577176)) (node (lf 125905424130211) (lf 12396644407632502292496) (lf 3252619) (lf 12214460470))) (node (node (lf 24740957921293) (lf 3557187603) (lf 139103322218715) (lf 3440973)) (node (lf 47832446984211) (lf 2072733) (lf 130307497435301) (lf 3383707)) (node (lf 12819095703) (lf 128107668906183) (lf 15973843176) (lf 126454307012636)) (node (lf 100616656707747) (lf 1744981) (lf 3211535) (lf 125356808634426))) (node (node (lf 1433735) (lf 34638307680279) (lf 69825364451415) (lf 3359067)) (node (lf 1261025489527668744) (lf 12819292319) (lf 1049465172316979368) (lf 13422362631)) (node (lf 15100813465) (lf 1925325) (lf 8523800631) (lf 138549740404776)) (node (lf 1333091880732491784) (lf 1761367) (lf 3178785) (lf 125357748158536)))) (node (node (node (node (lf 1105927) (lf 126458065109076) (lf 1105927) (lf 1105927)) (lf 11068532859376786292748) (lf 977398781112287384) (lf 3408183)) (node (lf 46730922074131) (lf 101717107875993) (lf 123710025179297) (lf 3244397)) (node (lf 15944730714125) (lf 55530505183301) (lf 16980484331) (lf 94568200896536)) (node (lf 55528357437477) (lf 663631) (lf 140203773386943) (lf 12080242740))) (node (node (node (lf 40134926016521) (lf 139653412798566) (lf 40134926016521) (lf 40134926016521)) (lf 12819226795) (lf 68725718605909) (lf 3342663)) (node (lf 117108525703317) (lf 2072763) (lf 128658297356450) (lf 3473785)) (node (lf 2214846487) (lf 98531217821735768159698950) (lf 16040943791) (lf 94568469331996)) (node (lf 1026915284316102818) (lf 14027432081) (lf 3350935) (lf 123157516910646))) (node (node (lf 112711552868493) (lf 3959840803) (lf 139103322218709) (lf 3342675)) (node (lf 100615985504407) (lf 1135009372759752860) (lf 1612353545167495206) (lf 10469212167)) (node (lf 18143888220177) (lf 8560262142083443769540) (lf 974931) (lf 98967321215016)) (node (lf 127005875314855) (lf 51132995510293) (lf 3326223) (lf 13422362691))) (node (node (lf 2214731785) (lf 11437512784544503578646) (lf 123710025195735) (lf 3318163)) (node (lf 119307817394327) (lf 105015911309487) (lf 7449960491) (lf 14227767303)) (node (lf 2617548835) (lf 128657491869900) (lf 3080310) (lf 102266124582956)) (node (lf 1044936279962468516) (lf 12618104422856248573974) (lf 3178789) (lf 14227767375)))) (node (node (node (node (lf 581639) (lf 125358687682646) (lf 581639) (lf 581639)) (lf 11611185293) (lf 6241869907) (lf 3359035)) (node (lf 15944596496389) (lf 12416524441) (lf 123709622460577) (lf 3285391)) (node (lf 51129505521685) (lf 55531042086981) (lf 15906676941) (lf 10201096216)) (node (lf 29140078338053) (lf 1712335) (lf 140203706269886) (lf 123157382692916))) (node (node (lf 79791760605864921497911300) (lf 16040583343) (lf 53332555702301) (lf 3457353)) (node (lf 116560313385109) (lf 12550774941) (lf 195720318328868) (lf 3219847)) (node (lf 4228112411) (lf 1035945575865442438) (lf 140203773485287) (lf 10469531676)) (node (lf 56627600613411) (lf 15101206673) (lf 3490053) (lf 139650191573046))) (node (node (lf 647185) (lf 169328347856932) (lf 139103322218653) (lf 3473749)) (node (lf 819742003801809030) (lf 69823216705591) (lf 15638257893) (lf 11543085063)) (node (lf 123705863954585) (lf 876621) (lf 679987) (lf 109962437656616)) (node (lf 6715398561535624495238) (lf 1531274456545656852) (lf 3211543) (lf 15301640259))) (node (node (lf 5436088337) (lf 105015642742935) (lf 123710025162911) (lf 3391845)) (node (lf 7969714099905612644488) (lf 140200551833759) (lf 1958123) (lf 15033171975)) (node (lf 1351843) (lf 6241755205) (lf 8523833403) (lf 13892943916)) (node (lf 1400875) (lf 122060287959190) (lf 3522857) (lf 15034081376))))) (node (node (node (node (node (lf 1409359877) (lf 16912449615) (lf 1409359877) (lf 1409359877)) (lf 10994736874783114616866) (lf 119311441764505) (lf 3375413)) (node (lf 936836693155217544) (lf 855785096552431766) (lf 9371950412022486253726) (lf 3359079)) (node (lf 32437673631771) (lf 1515681) (lf 68726792429645) (lf 15436144742)) (node (lf 29139809902627) (lf 15906513101) (lf 1711436586065690716) (lf 126455380754476))) (node (node (node (lf 1122313) (lf 126458870415456) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 14967087323) (lf 3244351)) (node (lf 46732801155093) (lf 11585104751532957909018) (lf 1013430876934635680) (lf 3424627)) (node (lf 10478164982626875768844) (lf 125908377247941) (lf 139104127590605) (lf 117657945423896)) (node (lf 88255274414894044026257412) (lf 53331750395977) (lf 3162371) (lf 102266795671606))) (node (node (lf 900803498022609030) (lf 3691421747) (lf 68725718491165) (lf 3293515)) (node (lf 30238650343447) (lf 2072757) (lf 130307766132933) (lf 3473789)) (node (lf 12819112095) (lf 1477220814650114056) (lf 16040960209) (lf 117658213859356)) (node (lf 56628540203047) (lf 6107619411) (lf 3211529) (lf 116560715481146))) (node (node (lf 1302673) (lf 12148056213) (lf 9298167940976408625308) (lf 3473751)) (node (lf 1261025489527685140) (lf 12819325087) (lf 15638241481) (lf 12214919222)) (node (lf 15100813469) (lf 12175328519692063703106) (lf 974903) (lf 123156577386536)) (node (lf 1333091880732508196) (lf 118761551593620) (lf 3522841) (lf 116561655005256)))) (node (node (node (node (lf 4630683653) (lf 117661971955796) (lf 4630683653) (lf 4630683653)) (lf 24741897609229) (lf 123709622493337) (lf 3506485)) (node (lf 1220629) (lf 101717107974297) (lf 123710025212113) (lf 3539303)) (node (lf 102265185861787) (lf 680003) (lf 13429720636300764741676) (lf 17046757502)) (node (lf 55528894275619) (lf 14832738445) (lf 8523735103) (lf 102266661453876))) (node (node (node (lf 40134925950981) (lf 138553766936676) (lf 40134925950981) (lf 40134925950981)) (lf 7449468967) (lf 1810525) (lf 3211591)) (node (lf 46732801122309) (lf 1532085) (lf 1925351) (lf 3408249)) (node (lf 14832345237) (lf 56630687899719) (lf 13503584176538449985582) (lf 138548666662936)) (node (lf 125906229436579) (lf 123709085556937) (lf 3260675) (lf 13893025846))) (node (node (lf 24740957888517) (lf 3959873587) (lf 123709890977949) (lf 3457357)) (node (lf 47832447049751) (lf 12148121757) (lf 1062977070777794724) (lf 3408255)) (node (lf 14966841503) (lf 114912455598217) (lf 15973843152) (lf 138548935098396)) (node (lf 127004935774371) (lf 51132995625029) (lf 3244303) (lf 126456320278586))) (node (node (lf 1433759) (lf 34638307581975) (lf 69825364418591) (lf 3277149)) (node (lf 88520954929301) (lf 17114325175) (lf 1925227) (lf 13422878792)) (node (lf 15100813457) (lf 1794255) (lf 7986798679) (lf 139649252048936)) (node (lf 128104447385737) (lf 12618104422856248672326) (lf 3359011) (lf 126457259802696)))) (node (node (node (node (lf 73735) (lf 138552693194836) (lf 73735) (lf 73735)) (lf 11068532857727317475340) (lf 1008925627905540248) (lf 3424567)) (node (lf 29139004465171) (lf 12416622761) (lf 123710025113761) (lf 3309933)) (node (lf 51129237069845) (lf 55531042054213) (lf 15906726061) (lf 98966247473176)) (node (lf 29139809902597) (lf 647239) (lf 17114710238) (lf 13893009460))) (node (node (node (lf 40134926082057) (lf 139654889193596) (lf 40134926082057) (lf 40134926082057)) (lf 16040452267) (lf 51133398294557) (lf 3375433)) (node (lf 117110136316053) (lf 12550840493) (lf 1876069) (lf 3506553)) (node (lf 4228128799) (lf 127008023060679) (lf 17114718439) (lf 98966515908636)) (node (lf 1026919682631049378) (lf 15101206729) (lf 3416479) (lf 125356540198966))) (node (node (lf 112160656195725) (lf 3959840787) (lf 123709890928797) (lf 3375445)) (node (lf 118208171548823) (lf 1564735) (lf 1612353544697462822) (lf 10470088732)) (node (lf 53328528777241) (lf 8560226109437932765320) (lf 974899) (lf 100066832859176)) (node (lf 100617059360931) (lf 1531274456545771588) (lf 3358995) (lf 14227767363))) (node (node (lf 3288473609) (lf 11437512780695877238806) (lf 140202833862875) (lf 3490145)) (node (lf 88520954912905) (lf 140200551866551) (lf 13355992209000642732074) (lf 14228185172)) (node (lf 2886000675) (lf 1679437) (lf 8389615723) (lf 11543273516)) (node (lf 1044928033423917192) (lf 103367511432038389123694614) (lf 3211559) (lf 14228774996)))) (node (node (node (node (lf 1122439) (lf 126458199326806) (lf 1122439) (lf 1122439)) (lf 15906218125) (lf 6241869851) (lf 3391803)) (node (lf 29139004497941) (lf 833265998702641304) (lf 1013431976714764496) (lf 3309935)) (node (lf 10477894764999764770828) (lf 55531042021381) (lf 15906676909) (lf 109961363914776)) (node (lf 55528894341157) (lf 1695943) (lf 140203706269886) (lf 125356405981236))) (node (node (lf 92919001391241) (lf 1071961176664260774) (lf 68725987057693) (lf 3490121)) (node (lf 116560313417877) (lf 16980074669) (lf 1603340847750348836) (lf 3375485)) (node (lf 4228112407) (lf 1646665) (lf 140203773485231) (lf 109961632350236)) (node (lf 30239724216359) (lf 8265082710607389065360) (lf 3514795) (lf 12482797626))) (node (node (lf 647199) (lf 169328347856916) (lf 139103053717709) (lf 3490133)) (node (lf 963857191877664902) (lf 69823216672815) (lf 128108608659625) (lf 11543830572)) (node (lf 15100813471) (lf 745551) (lf 1666398940255895602) (lf 11274936360)) (node (lf 8486285992611741450374) (lf 121510599237781) (lf 3277079) (lf 15435874371))) (node (node (lf 5436219409) (lf 855785096552431766) (lf 140202833862815) (lf 3424613)) (node (lf 7969822190145161576596) (lf 9371806279240076607646) (lf 1941613) (lf 15033491552)) (node (lf 11476983971) (lf 7315497029) (lf 8255266875) (lf 116559775957036)) (node (lf 32438747504683) (lf 118761685827734) (lf 3309867) (lf 15301640271))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b3435986130d8a25d42c388270a1227b24f8c583079a118c0b087fd0dfe10bc14e89f10f6a159c12389f505ae0ba417882f30f9601c42bd803f025e03ec06082750c2e184c35986cd0c421b1430382a50b0e08444e149f5853a27ce2c183cd08c6119e0b0830888c7119c1b5846293e30a74177862913df0a040e8807101aa0a0a4f6c4a9104927ae2ab855513b127a6053865f885e279c30786790cbe0f6430486c30d5e15542ba49e7885e097c2ab855d13412796148830893c71bac03849e1895212ac2a149df808607e2235c3c708d60fba2d3c6bb0b4e00024eec0c301d1172635585c891a323441eb49db8a42162a47cc29111f103de04180f7008d276612f88a507b1275e04f89d48c9319241b349d581da229c12f49d3848e09da4e8c4510859051e14282830472051a4e7c1d10501273627488309397029c07649c98ab6161c4e3c5e7097927162ac83d89387091c12e49c1818e030c43549bf833224124dec317097526ee30486591373098447ac55d07b117ee47a85fa936f161c49a83d8936b066441848bd839a22f24d9c0cb0ae609d24d8c32f09ad1b1e2f384ba8d0314ac2a745e78d8e1a022e1c5c30bcd26be2e68062935b09240cc825b84b6229c07649ab865e134a4d4c2d7061125964b28574934f222412f490f921e17ea2ddc5bb0bf5269643c857492df075414045b78b6e25ba4d1c565078226862ba88d107b119f633e85b70d5e15d42aa84c111f60f6a4cfc5670f79190e32183668cfb19f4260499d878215bc1ed88810cae1b34351499b81b20ffa4ccc43b1325265e234848a932b0c5c4754993862e0f724c8c0d90505263e0ab898d806e03b24c5c5631069262605383da930f158c2ba4985833e20c24c1c0f303e5260627585528cdf07341404645832607b22d8c66f06ce16c4322497f837e0b641394209846605fc10445e58cf217924bec40b12f7169441549798492224a4bbc0d9050925d62b881c304e525ce2b3857492e3006400d827692df19f425e496d8386079a4b5c1c303d125a62d2874902da0b8c4b3c29306112596424825c92c711441f44961814e0992331c6cd0cc518a60b4829d0611176e2e8869d0c5102c600080b10b4e1aec2ed4327864e0f824afc5370aa1215e42b85150a62152a4aec15f02de24524adc5150a95256623a83f892af03540384955896200124a9c5750ac2158c2b387510e9a254639c894f85de24424a6c47b129714dc2cb494985e216624a3c3bb00e125162908374928713c425d494187820fc249fc34700f20d1249ec0a704be15741ed493b8afa0a92432c86504b924e629d8550926f08ec0fc49358d8a196e359865a926715b416e82749263091c3ab492f82ce0c22320c64106cd24b627f858a925711ec2cd48fd85ca23f2494c9170655249e1db8413094d249617882f300e1248e0fc817b03f524861718282923f2294131491d885e162a48dc5230aa524662c584ab10ad245e1c583890b15245629d80709227146c2c549118a6e1662319c69d0c65243e2dd86b4921b0cdc1ff490b8d6a218c26041b1836207ea484c2ef05051b1e35086c6920f22ac1304905848e0982481c2ef0b31240613088ff90ca130247ec2e700e123ee34086a10cb923e60e888f8828f051c03848f985d609fa47bc1d103f123d62dd860c8bd7170c2f5484b909619f2479c6c30cf923c647188e691df07ec0fc817b036d23b60b680fc91d70f041ed48e98a3e0edc2a948e788760f72472c38b0aa5238e468857491c306c446fc29703e52376371800491b71abc2ba48d9885e0f8246bc6df0009235614e81f291a70f6c468c8590d5d233e0d88784919b1bdc3fb807091970edc253467f8d6619fa464c6eb0009231e0b6882487d702dc1f548c582da1d9a461c8251062207423d859691830e2419448bf80c60d9c2e686bd0c8122f61408285029a037a45dc2d7117311a42cd48b788aa0f9233bc6790ced186e2e1861a8d971b3436548b58d661ac2459c68709a922c643986ac8293052406e48af8d66185a456c45b089e0dd2455c5c30c21151e2a384a2915303a4453c6090d861782452c5bf0c1d228e177884e91430e3c02d489f8d46157a44ac299112a0c2244ec15b0611226e0a8802701d51716031803d0b961aec2e248998ae2135244bc1b909a9175631a85b580c616d42ea489582b605a4038489383220972448c19f04b9223e0bf81e0911b057c0b78070911713fc2c348898c2215d42e186b8909f0a741798071007e213a443c03f03f12216177859a9107066412e48818782157a2dcc2490b0e097c2dc86c48b7f16fc32f487f8492097a43ec44b08a60dd2360c6c30d8121ee1de84a290f321c43564877821e10b243ac571032a070c25e84d50cf621ce366868690e31b34309486f895a0012436c1270242013c084810710d7000403185a90d7a17322d6c0010b5716b42d5486984ba219e25e88658c1a218e350868090c3091c12f485f88a2117c1ba485d8802216e060827490b31b0c32c4857889a11641ba485580020d9c2d586ab0c85214e22a858a90a30dcc232484f83f207ec0bd81e08b7316e430545b3800216d42d9484d8d82212e36186ae90931abc423c6c30c11211629d85989087138c0ea81f890831f043e687c7107f0c5c1eb483d8386135241dc3f10aba09d241cc32507c1) (q (ReplayFast.packedGroup 6 0x10bc4f589a68b9b0ac412385cd0e7e02b450446098c121b0c35789728b9b287c2e68a190dad17362c183cd10a2289451e8567140e210450583090aea091c2b386ad0d721adc366862b0cf2184c2fe86110c7e25c412e825f015e02b404d80a70e7a1d04388829d0e6628140c3874b000212a42d4874d0d7a25d40e185cd0bba0b6416d827700c6034401a832f03d601fc1a44a3d943227f251dc7cf14731abc4c34a0b940e091c2b382d7124a0c041de854f0a6e15d435686b90d9a18ac309861104ea097c060808f015a029c3a6871112ea03ec01f8a0a908310bc1e684ff0a3e1ac62ba86b10d5e1acc36186c50cb2161c2ac857b108128de27f884d8aea21342c34a3585d21672237c46f08da22fa519c60b07ad118e09884630b4a1e0a518c32d07fd118e1e68462945f222443f44638b06118a516c5370a9917b603185cb0d7617b2515c52b0a9928a6174892a944f14f42cc46c98dd61b243e44a2586d20dbc23245db85c2176c03145d18d3a17424cfc561133d288e0cc87849443091c4ba4a1b8aca159c3d948818a4a153a351c6cd0d4622024fec8ad0e7522ce098842f0b4a168445987730f7a1b9c3d787b5140e0edc50a86c9115a1ecc39c897d8aca0f0405689a091d313844af48b38b421694098842f0ace091c459878b0dbe1df43c18a070d921e041e088e914361cd2474c3b70efa113c45685330efa262c2a784eb09ce13fc2ba87530f0a1abc0cc85b691670f342c1846311d2159c2d083cd0b0627f44be8831116616842278a1f94321d42459c3b7048e160c4c584eb09c21dbc41a819903860b24232852504ba153c303852b0d9a22ca4fec36906de27f450ec11308c925f61db8a1511d2091c217897d0e06200450386c9103a0f04456874b143702b44ec497d876e285450c89fd12fa22b436b49fd85921d0a4bec3b7142a281c2178a19076e1b244be89fd014e286c213844f094a104c3884a1b876e262c2758a051415285629985170a9d25f61db8a1512fa1d1a50cc0ad141d28562758a050ec91b2620486c8941f091c504c567134d281e248816f111a249429d859c940b091c2b3819912c927f61e0824713b123a61e6858311d127a6060827691d3139c47484638592118a42dc2d710b5182e1e984c0826327a4305813093770f041ec498589521ee24bec44f131522861d1839f09b5133e3838004893313a42674131841610bc2c182590b4a1684415880d0e1e1cc40b6897d0ede0a7418481310f7a159c123849909d226144b244998b062034387816d053a0c24098849905aa23f41de86179142280a24cc7bd02da0c2416b880d085e113c159812f13161f4c24c857b01fe03040a6827505fe185c11e86b30a9a1b14445413182da0b8c17582ed05aa01c409883bd140525f62d0819112fa25942ba82490d5e1f4c36189bb015a0acc3a8497d8b421694415816d0aca159c4f588230f7a023c4be829301b203fa4c5c5510aa60e3427c8374926305840b68462912715844c5438987120e141aa428781820a1a391c2ed05d601c2364c47b13fa1292305c60b0e461b244f4842f11260edc5028931048e092438c87a702da104c252847b0f66268c0568a0c940b0edc244819113ce1d8438988c509ce104c25285510aa6109c50249318b06082c30589e90d921c8c449893104b2097430386090d9a1b0c30986af1412139c50389871059282650983b70aa214ec50487130da60a7c38c872d111a283c1844a1387460e843d78761100a1674507c2d712e924c627084a91261224e21788930952279c4f987b70a1227244344a078a12219a4f3c19f03221da2498c53713ce24c41b4839d06e214a42a549e78046009426d49318a6e281c4af48939262283c35886b90d6618ac362861113ce02b450984ed1126091c50a489391261d842558a0a942f123c2a74a158eae1ce44bc82b30f4d284e2178a130ab6091c12485870f4e13fc174854b091e1672509c89311221d8436d8a0b0ed2144c2a58a07877a123c5034a11848e224a498c3a30a6624c430486c30d5e283e4c385750ace1ee2498ca0f015a099412f81911261283e505819112f2270c3d38a0d85661ce2505c8ad0e65282629983a302da0edc20984a50aa6109c1c68374940f24942ce47238c161c8c177829302da0c22391c60b13d20bbc2cd8723085e11ec21387270b3214cc1ba845b134602b438846c98c161b2417782910b362806248830885fb0bbc18442fb85f60bf403849fd877227fa427c6630d591b2630589e90416160c12c8a010d9205b414e830905d20b5422d8131140627f41d183710a9e213c2944a03807e021a364c20b140210bc39187190ace091c503859b05d21c6c2bd8a030aa6154427f838d0a66161c1ba86c9089e18ac3888611015a279a503c723084e280c2a98551140b0e342998374940713a44b2819f0e5528062c18259073a0ef424d848f13fa1b4c4ffc9250b3527f614e830905d20bc417982d500e204bc4fe485186da2142305c5a50c15213e14e812f109e27f6010801f01f5213e27489fb053a0c2417782f10952213a4fdc3a3073a15424fcc2e9061127de1e083f293e30084002460b93d21ca44f887670c160a4c3da89f5832227ce2b3824712c9182e21789f10ece182c4f949ed8952209a305c2d705d20bbc3e587b5049e15ec4bc86070c16) (ReplayFast.packedGroup 6 0x14fe29f859895d715c40e184d50a562a4c1394ae98a56134a573c50914852b9639b82c90ee12b8e16d82d90b792b8628e851306e92b7e1db8409094d2b762548adb895a133a56cc5350a9d2b5e117822903cd2b5612a85f095a704d4074497f849e25fa555c24f018e2aaa568c5330b2d2b3e4798acd863e066c2604acb849e25d2564c063158f18141224ac58a1e0d9c34b4ac38b622092560c3c307ad2afe256866c8b6312b435244498b62112255ec2c505861cd255dc4a911252ae6187830b07ad25c64b886e4956f1ffc3ee8701117d2ad6177892a8c8b2ad42d6802b0c892ad60c281bb03cd2ace1398a4504e92ac623d84a28c6318c419884d6955f00ac0cd81ec955b093c1534aab85b609d2554c28b05de0a02553c4b30d412a9640483748fef1fdc1ba49458a362512551c24303d92a86018815501d925164008944953f146c3cf4a9d8aca250254dc3b709452a6628d8784952f146c3a54a9584922922549c2d70b312a460cc84bc951f062425e4a8d82f60a02545c257078a17c2544c24f08c52a1e01b81e8950b2a1412787a8884b0dfc1ee441b8786042c21b841b084917b6187830b07b5106e1e1841b07b105662f68158950b0c3c2314a838ec20dd2540c4630cad29fe0d184c094fb23cc52a4431878610c41ec4a7b85ae29e62958598931313043428683115616fc130855d131129de08482aa94eb06e406082889447064451140178032005c0744a73914a298a538c6470c192986530834694df1a142604a6b8bfa170c5354a6d8f2e0dd2535c1ed03d6060c0dc8269050a023c534c0c101d1299e1408285029a037a532c7af06e9298e050843b07b1298631c88f30981297e49684bc94bb12a44194a5b8b7a18c41994a598102088252bc5710386135a52ac3170981294e07680e700622702528c20302f1172e1e280c30b95293e3be8944949b0f141ec4a4b813e097a524c0a704bd178e31e85e2948b06fc52248bb936622ec3534a4783fe21aa522c1bb1381290e0ca84bc86330c641ee45d5837606140f44335872e175419a4931832a07b22b6c56d04e5228e1de84a6911f0ef42a9470f848e1aec12f86f7908e1852379c2f705591b5e02083bb010d0ebe19183af08a60e4a366c24b049a16b2364c38d07160fa2361c5611126076433646bd820a03ec20380e08d77091c13a46b3848e09ca355c2f111451aa63e286c88d4f15cc49846a58dfe0012350c70b00091a7636980048d271b9c00246918dee0012345c6fb000919e636b80048ceb1c0c002466d8e1e0012334c6db0009195637983748c9f1bc4002464d804a00121cfc023111d0cf61cf833c86730e7c19c433b873e0cea320c6f300090cd61cb833486670e5c1994331872e0cc219ac30d06690cce186833286630c3419843678cea0d9a031c67500c5000634e80008c631aac318462b8d7a19022d4c6bd0b51170635d85c0811b18ac04640138c56004a2fec62b0bf9180631586008be71acc2f9463b8d6618ea2f8c6c30be1175e36185d68b9f1b0c2e7461f8d86187a2d7c6790b5d192e33c86688c7f19e431f45d98d4217622e9c6a10ba5191e350868a8c7b1a8431e45ef8d9a17ba212c6cd084905e636681788b971b342e5455f8d52157a2f9c6a70abd17c6352855e89ef1a4c27b45ef8d2213da212c66d08490f2e32a83ca870319341c045d98c9e0e022ebc64b07010d9e323836682f317bc0bc45d38be605e22e7c5f102f102362ec808c8b97175c04640638ba6018a2e0c5cb00c516f62e780628027170400945af8b7a004a000c5af0001262e4fd898a938300644e045c5802e171244ec29d1139290627589de947f05b449349fd8f8a27f2499c24f126523de14888f68393006c0e441cb8036072a1e5c30f079514be1cd852e88e70e642394471873211c2190c30b064100f600b803c8077005c01d4039802e00e219ac01d06690cce00e83328663007419843ad872a0eb2069c01901a5034600c80d093c30e8c4f04049803e0122023c01f008d0efe1ce83be81bf008406f40e18042038206ec02101b9223e119888e83bf008c0ef41dd804607720f0c02303c1121e1d08486890b0e8424245438746150a025c01f009503de00f80f6829300840a44a3d88f61282498c3c101960fc22e8c5d100c5167e177859e8b5316a400048ad8a56135244fc3170689130e35a88630985188e31586228c3b1b3430e465f88ee166a2f4c4630d5916ae23d83b70812127a231c6cd113d043608680010b5617a2098c13108c624c44568735015a197a456ca3d0efa16842d2878b0f0621044564a3d85de184a498c463059224c206dc0db0505282e1498282926324c4158842f1416029c4f5c9eb0cb315d4308c6b90d5e18ac36186110cb2289647a825e94171c44505871a943f008401182889263160c1e6893105260c2421782ef05c616843e98751141702b443f89eb111127be14a89ee8d0f1b3434384d287f703641fd4a098042008c13f49e38b421c3a459c7c513c521460228104908314cc2cc46b18a6e136a2e6c84500e10e161c2838d0a9d118e09885cd0ee6118c50c873488c7118c09885cd0efa22b445987730ace1b7c21783cd056616843c585330d62285c2ce89250e830ef42a746b189fe144c35846138b421e2a2e6c4631166168416485cd0e7202b415887a70492))) (q (ReplayFast.packedGroup 6 0x29f42a787cd038212ec25e877506220c6c0ba819f0b521e3c2fb81c907d209bc1fb80b70e352c8606487c70b421f4c2d287cb0f8a1bac2ce82d705de0bc449287a7111a0ef443d84a5085e103c2c3871b0ab626ca58fc0c90f8e257435688730dd61f142d287cb0b421f4c26885cd0f921f041978ae98ac62ba24ffc6ad10e61bac3e285a50f9616843e984d10b9a1f243e0832f0ac62ba437587c50b4a1f2c2d087d309a217343e487c1065e27fc3e68a7d15c30ef4492859894fb1f14375886b0a9e1f14570486b88ee112c2ce886b094527fe0f186b70c7e1abc47986ad10e613443e08563096e12f427684d703ca0d241d2855092bb1bac3e285a50f9616843e980c90f8e158c20683b712ba127c2538477111a14ec2a8854f09d6139c0e087590f9a1dd44fec19513931f0c25e495d8b4a1f2c1db80c90f8e103437587c50b421f4c21784530896281c1ba84a50a66285c28981c113161f343ba84eb0eb2065457389c90cf621c42cc890305ae25d43d345cd88f6100c1fc833b076e1294503849e819f02844d140c9819216843e985a50f961f1437580cf08fe11dc23d87c90aca17341db88e90aa2154c19e85330a7607041ba80710eea0e2c28e83570f9a010c51c87588b9b11ec3e483c10aca11fc23487c10b9a257c3e78895865e0fbc33186a98d5a261a2e6c7c50dd60ef449285cc819f03242d087d30b4a1f2c3e286eb019e1aa41de89fe8d531f041e685a10fa616943e587c50dd6257c2a887cf067614ac299853b0ac6223425184a5085e04c44fe878f0d520b5c17787a7112a1aac20587590f92070c19788bb930e22c426c48958ac60f3438d8415014210044c380c10d5a1abc438885911ea09d2354c89512561052067c0c90b421f4c2d287cb0f8a1bac1db85510a6614ec4468a9b094a10bc35489fd08260f0438d80a1137626dc32b855b10e2198c4ae82ef11761e9a064c5a10fa616943e587c50dd6033c3e084eb076e23a427387590f9e1f342b180c905ae0bbc17887a7111a070c53e84a50d52104c2ba871b0d5a032c438827894fb16843e985a50f9611dc2ca8a7c95d71abc558c8f315cd03262d287cb0b421f4c06787c109ce1f341db88e90f9e158c275875912ba11a423f847708f61f240648a7d8a9e07043ba8a3995ce1f0e47988da83831f1450a8b2e8193158c37587c50dd21efc3e1852b0a762234038830900e628e42ba871b0d5a1abc331887311e62a7426a8a8f097a07040cd80c892bb0edc3e286eb0b3a14cc29d888d1536129421786a913fa104c4d180a10e35033e2d287cb12ba1c6c51c816d0b421f4c18482fd05ae1e9c2b380cf0f1e0b1439d84450aea1ab435788710d8228ec2c383170ab61f3426e84e90f9e25d43ac40cf8b4a1f2c0b685a10fa60bf43d385670dd61f141848925077a01cc16b86e90f7e1f0c09882470aea21ec55886ad0d7211a43e488710cc622ac54e86b304be03040678089011e02bc07d81bf007e1d6251cc29305320a743d3878f0eb2159c123857512ca1ae40c888ab0eea097c05682c90e75257651c895d0b421f4c14582970f4e1d642b385750d5a1abc438887311e61b044de87cd09ba1f3c53e85870ab62baa53ec445163d28ee360885907ae15642c34a398f1e28e43e68989062e1d6449e84e3147528e63c780a709ba13a43e78759130e1ae430888ab088a258439d819105921dd24aec5a10fa628e43ac895d0f1e029c4c487cd09ba1f3c4c386b91156170c524898d048e054417e87a692bb16843e98a390eb2257425485370f9a16843e985a50f9629f4497859d0e7611ec22280a113461f2253ec2ef0f4e159c16185750eea1abc0ca8a7c92bb16943e585a10fa628e43ac80370f8a1bac3e789870d5a1ae435788710cc6170c3608b210f4e2cd43e4847b12ba0b5c178892512ea22342ad887b085e161a4aec30912ba1672590c2ef16420c240a880ec947313a427187cd0f9e26f44798a38967b14243ba4343868612ea59dc2d702a20c22454c0cb048e029c4548a4890d70bc444641bf837e06ec4354b2983ca03a2518c87110e609dc26b80c114612bf62b880cb065e2ca41f9855d04ee2bf426b4b298ae22ca433343f7819626cc2ae83f6967315741f94b378a02062442a4b358ae2032c19789f6966723cc25d4b31812216b2597c52506e92cb625681e0965715c40e1896b0682135a594c64709ad2c9e323865c964b2b5c2974b2381be0a0a4c4c3171311225e1778903050214ac44b4b21814e02843c78b1f858a1cea46cc31111b12c7604783e4963702dc1344b19862212ea58bc08f07cd2c5605b83e48c6f0f041f74345868a134c43986369627009c1a44b118a66217c2c5498f813e263a587c9130b161f3427f8a909107091c4414b0d814e1c3a585c4bb11f723ec1eb4b09833e09924c4c0a71311217e3e2885e960f055c07348c191820f9248bc91706512c1643984d6960717cc362400184ee09cc000813f0bbe03421d8c55507820f1426b85a90c5e0cc21c9c3b107252c060d18260927b211c42c893c931306644c44aff816a0f9257ec6470c312bee19483e095f3114c1d984a695ef112c23b84a095eb00ac04e80ec92af0a4c39182810506076c4ab4af38a06290a578c3c707922152064c0c9018a21aa577c25104a616a2576c0cb134a09e2440c3b51101) (q (ReplayFast.packedGroup 6 0x148c5bd876105861e5c1b4894587420e8c2d0859f10190da61d1894503720dbc1b883a106d21ebc12389a50d660b5c2ce880d0ada0ac45b749458ac6159c4a24641896219025d2c08904ed251640281d50f5d1df63be894506e20da429484ad0c812e8e27481b30dd125161b78371128a0ad43e284ff058e1e5c1248869833e21a2450c4e3114128d61d083a314692a4612980c304ed21960cc886515212e862568830973f04fc0734b9d9026029c3954279905a06643d0427184f2155c13848a7914e039a2b5c56b0f352e6e55c809b0b512e6612389b28adb0b742b64b9781521b325cac7bf04c12e4e05383d89723025452643878aa20e1c2a64b8f8b421eea5c3cb8714c9257e26e895e920f241c35c4b8d8a6616725c5c03101d51a7e031869e96ab14245aa4b898d721abc45589b990b226e25c3c4b30d252e162d287ba81a717442ef80d28a83065c0c385ac83bb136c25889030a8207725c1c51d0a262a925c0c47b081612825bfc53b0a992df62b881c3137e29c426b4b7b8a4a145c5524b79878227625bbc4510b150ec614e803f01f50c3e18783b08b9702542e54b6d8ade2db25abc30b16ad20ee2b9883a837f006c0df4b758ae220f2576c57315d911be1cc846e8837160420d46878ade1a1a190c30b06412bc61878af0828f2d3c0a348bd800622f2525c24914952dce12a8a508b97094c2e54335803a0cd2527c523149d1b0e361899e95cb2af45724a998a462a625b8c77d06e92dbe3e28374867b009419e433b804a0cea0bfc17f03bd2c9e21384868bf717ec12e43db87820cbc18b84d7164e0f6a5b6c32f07820c5c260867b0d06198c31f85bf07e60d1c1ed80c1004e023c08045e38692178c0754b6b81962c1a2f3c5e70b0d2bf60e18afc96d3019c01f80e1020529fe18d8a7e96cf20341ba4b65865e1a1a5b1c31707b50d36200834d07f90ce6012833896c301a402388f681b71c8c06d807096bf06b426742f583a20bd41404b5d814226622f7c2050bdd2d6e337869c96b30eac1a54b57862a0c6c42a4b55862e1b1a5a9c317088a1b1a2e7c24f0ae20714101818d09ae173c344455f8c96157a5a8c3c1088a02844db46c78d8e161a460c8c107cd2d3e010802305092d360c18268828b051406f4b4b811e09a25a4c1ab0d392d1e0d5866c968b06ac3494b4196820a021c5c38b06552d0e0d586a0908b0bc44224b41839a1a8259fc4f90a852cf61958354966b01140fd4b2f808607ea45bc403116d2ca60248102964311144dd4b11815a027c39247438e860dd2587c913085e276247fc0050d1619340108400919710344654857965209da3dfc557139118b642b87cb0c5a1f3c2b185750d5e1efc3e380ad087618423dfc8ff0fa2215c3e582cb0eea067c2d187d3108e23cc3df84bd0f4e13fc58889028f7f091c47f87d10f7e0972316c62d10ae1f2c2d187d311fe1f442718537145a240c29187a70eea21ae2b3824710d527fe0dc81f292af13fc25d48ff90ae16943e5485790ae15d44d586af11e61ae445582cb0eea067c13280ad097a1f1c27f88528f7f067c16587748c5b1d640cc862d0e36027c3df87cb15c2215e2b285670ac21f243d38ab50fa51efe42b85750ac61efc3e74857813e1bae35c88ab04c918b63ac88570f9e18b43e986eb140a1e9a375c2ef05261f14375895702d20c2244bc1e7121e15d2316c62d0f82225c3e387c50dd6168c2d087cb0fa205b42078455094e0ef450289570f4d215e3ac862d0f82225c3e3819910ae1f4c2d185a10f961f4420789fe912f0664056885f862e19f242bc5630c5a1f040cc85750d5a1ae435788730bfa23cc2608b2b0f4e0a4c44b462d83321f1437588570f96168c2d287d30fa223fc1d787cf0ac615d4357862d11e61f1c5878a0510be1e9c58fc533120525263568574875f0ebc48848ff90ae1f2c0cc842f08761f1c20888fe8c5b1abc42c86b9115602b44dc43218b4e18b419048578f8a03243e88b1f0f9e13841db8857147d15062a08948963f03243e8841303322c7c4ff87c6963f158c0cc80ad15c322241324a7d852a210a4ffc45511ff0f941f0808f062223fc13249ab81921f424aec52310a5251e114822509a9245604b825e90d7067c4b247bf8aea168c2b387d3129e1e9a374c29703e90fde20283f8838323a40e08946875f23a41dd8924838314dc2cb814f0b3103262d287cb0b421f4c0648585038213fc3e286eb0b3611fc23b847b0f920ebc44789150a990ebe37587c509fe0fdc37487c1076e139c2a787cd0a6614ec284837500e21dd4164805505861cec1d786d70f1e1f1c38d809f13451ba62b285750d5a21cc2cc85650a5614dc4d587ce87ef223429d854f092e16720e0c4ff0f8a1bac17782f1124a1e9c44683bd111e159c2a7852b0a6614dc2ca87cf10f607043e381310f1e15d43568873107a1d6427487cd05862cf20e0c7c510f903262d087d30b4a1f2c3e286eb01921f1c1fb87cf0a6e244417789250f4e0ef44af886b14fa153c27187cd03821d643ba85cd832a159c4e443f78dd61f142d287cb0b421f4c06487c709a217343e4895d0f820cbc2b185750d5a1abc43886630d8227fc58f8b2108d211dc1f785590b0e10bc57086eb0f8a13442e687c90ac615d43568873065e198c1f784d309ae08bc1e483f50d5e23cc43886e90f7e) (ReplayFast.packedGroup 6 0x8cc0bf4a5b8afa09242314a3d974219b251ac32f0e7d28ce00c801d07e9282e2908a6c93f718b43e649ef8af6118a2b6c5410ad927b61cb8a5a93271f4c15e878a8adb15b412e45e3816a1a422b5c31711e62164519899281bb01ec2b587a480f703742f185630ace1ee403d872d01b227b444948a185de1a4e31488a081bb159c06e869281e307cc07883fe93db0bbc50540dd929e03724ecc19f0f05275e2d2872e936b1e24164874e935b12bc1ba46c381b21b0c1424989877623a24bdc2ef01b2282a4acc16902b601c24a8c3a50695248606c8920921b12042cb40d781fe041406b803f00e1228614a8b4f05f627ba404c2d70a5611a42ce47fd924a1672358c40302ce115c51e455789c61ac206ec56113f501ee03d80dd0ac6159c2ab87b905de0a4433784ce8bf7243441345e38ac6159440f45578ace0374349807b03aa0bbc3fe453d95b620b2262c45f06e90c8e1aa825b86460dd2094c1d100e103762b089fb112501ee5d4825b025201ec06e85630ace04c426282ef14361ee43d8847b06d214f42cb40dd84b601ec06e82ef05e2159c50d86e708f6223443d892481bb096c262807b81ba04a412d85610aae1c344058893106215940cc88230bf6178c22b844b0ea2027c130860f0c1a219c5d385e50b7614243f9803700f517ee2b085651046037441881991126228412d45e38ac215944118893080617ec404847512b20ff4196833701821fcc01b84a1093e05441d285e2901315842b2882308062d9c404808f013e0f8c3a8838302ce129a404c5610aca208c20181991126155c130860f15f22e9c2f28151131a1fca2fdc4af112503762b3825b157604a40718809026217ec49582ef01b917ee2b285fb08a6203a404c56704b62aec40482ef05e60bc450d86e708f6223443d80709013096c2628aba81bb03743d844c58aca158c495895081bb100c23d83fd12560bbc17980dc84f304cc15981108253096c26288090aca159c13c856701c609644bd847b025224ac17782f305e21edc3d886e71312223403887ab0772261620484a492f715942b1895193da207a404c25b098a15844498837106215940cc88231012228640c8b0d014e19f419b840906222282404c4550806275a262cabb0ace159413c85670ac613142fd892b05de26122fdc5650ac6286c40f82ef1206197c29e8374898b11645d742798f762ad4410425b8aaa155c12d80a7098a09e42d28749088a276213cc5670ac620244d6856304b613142fd82791012159c4da895084f3029c12c85550aae09e44bd874c936b28d4404497b94e60982404c4c504b6029c2b085550aae20ac3a88a630cc222ac55d89b504c1131626288090ace158c2d289ac901315844bd44c584b617ec40483cd098a0b345b748098ac60b3441944c5946a13122fdc25b0952029c2b18b0f106513162b082cd106d01ee2fd81e9044a01ea12dc8090ace158c12d8815129e1ec212dc8090ace158c4d685a51012159c2b184c504b61eec4a7883284b7159c2b1825b135b209c4a787b484b70b342b3856304b2155c52e89510fde09e43a68037013e055c12d495192a2027c0ab85371222240c17487b70f561e9c01b89ac94bb159c2b2856304b228d43dc882d04f2207c1778903080a166c4eb848108be14cc1ba4a3583ba27b64a78a1a898b29742b189ed146a158c25487ef0e9a00dc2624bb188be2ebe293858a975b027c39a4a358aca158c0718259064a12a440f8405146929762b182cd14b920262b088190ac220ac4048bab8b4a20da404c5610aca208c415889310121fcc01b84c5059a1d420eec3370a6e13840ee494d929a0cea094c47b0806115445b84a1025202e21cec47b0739246628d89189753158c3b584b10cd12c3e2aa8557161d2e9e2048337095e22841918b66972f14ec0384b9586760fe25b7c76d16de1fc2586cb0d0fe52dbe4178989102d13162ab84c4961b1dbc418898910312b2609f80ea946b02e41f349d588a2245a429c03713a9131e22a8853098e0f8243ec9e714461d4a1b4c36910f9036e1b480da83830da40e043af86d20eba1bac36906e91c8e1b4872285f70da417d492586d22492503c369140d27be1b489ee828f0da40a3491986d22462446c369111923f61b488fc8d570da4355407186d201c2509c787095e2dc24fdc4b10cd927c618883e2922f245c1f0469389621a4a03dc0e901da04d403d8ac893af155c1f083e5011e0c44480494581822482486c4b10d49228627083b706a917ee2ab85fb03d920362578832901312c420289f11219201619786868c6b16cc31a4801829210023fec29105011f1602288c08f5f032c586477d808e07ca2e6c32f07dd17260df82768b3f06645ca456d972e0992262c15713ad0e8e0c8826487430f54260403b807617242de439d88060fe21b8c1c304e10dbe127856c86d30e741b483a30a9d0da64fd84c510020da427f836f06e2167c52785cd074220342b089fc8b9b20042e687ae8c83179435b857489870c5c26185748b3f20244a287af0ace15d41b48809128a1904356887103c6167c2d0880c8b3f1ebc51a8a13049e1f121d0c3a10746167a3b0c19903d10da63be836f0a462dec3b084ff06d222844028563073a0e841d185a10b4a20343fe82b10b3a1f14181857b094610bc42647979112292a1b4c77d06de)))) (q (q (ReplayFast.packedGroup 6 0x2ac438861d174e041c1534adb8e0e0b1416183350e5a28044138bfd02da21ec18489250b2a0ef445186170aa22b6c2764bfd82da104c51f887b061224942ca86d7070a016a5aac44516a9281e5aa882c94030b1c1924335858e20cc2d28827066a14f243dc4a5077a249418444718e0e0c0c4928c0710f614742898bfc866b133c3dc8567058e20cc16187870e0e0cd42d0883508e226164c28a070b5511c6284833b0fde168441a839d17e6205219ac2c30f0e0b1c41984cf0f72159c15787cf049e0b143a6881f01960cd42ba86ad0d7221c42e189b31676039a19ac57b103e14245a888150ace093c40187070e0a023c19a87ef081a0edc60e842f0b0e168435f883510e2281c4d984a505ae280219ac0910a1215ec2ba86ad0d5e187447986c10b0e10e408b82ab08e212ea112c225066929460dd8a508d931b242944c358b4220d2267c4cf186620d41778181182930ce1638b98977b168c41a4b9f88aa2e662d0883290af009c1a542bd857a1f3a31ac3f107de031431a48098ac60cbc4044261866a070c00c424d81260932004c0cb014e091c03d86570cc221c433188ab0b862e6413b89f704c203a40738b9f045a215c00480750b8a018c19785f91779296e03d8a5a97c30bbc5f045e78bce2b9a523c57d054e24ec0838109148d179e28485e686a30d441f34af187920f1c5788b5717a9034613b8273027e0342603c925180e1d0246eca6d09662372618cbf904b92f7e0658bde985f01ec2b2879a977b07945de45c9830607ea18cc24f15561722052c0a50631252e03a81589013032c331894b0d0e20241fa4c2d85ae1aca615c9bf0c1a218c2dd819916fa25ac1a084c096072c0c2c340b981720f92614c71305960b1c38a8717184f0924612c19112c9308e1248890984302845b54c1f86d60dcc294484f87ea15ae4278574874301ec18b85750cfa1abc47983a10ad5307620683e49217242c2ba4669899e19d4350866911ae306e2848bc6983306cc27481fa982f0bf40b782fa982b0a2c1404ac9826e2b22609c563182322c44d8469f87361a7c297494d89520cf4080436988f60e7456883690b56253231dc63b0691303e255879e914f229c4304c0d813e2182605c0c108d20fd22abc1d50aad30260d681f4980f165443d4471840a080c5ab442187e60fd4210847097db2fb44304c058aea21e44d94c0388021bea527c515149d24f603d83170aea24f435748b1916215d23d7c7af103d300642c8bff81422c824c0c3bb13010d36200834d06752ff623b837497f715d4356887316e92fe612382490f4d2ce627d8374929715cc59c45d388ee252a27ac4d509ea174a5cbc04306ad1706241859a868f0d1c1a483130b8126161db847b13090bee17d8b968f5f1e843d787b897ef0bdc14041ef83de021a5fac50915852fce2ba884b13792fc60cf8bef8f7e25920bcc1790cf51bce1e183d8890b06140de8b7288571d3c22d882882971bcc0a5842b09092e7e09b8b9e97d71fe45f54bed8196229a5cbc59b0b3211fc5cb4beb8fb21be445f4be98b6a14325f3c255040624ea5f2c28d165d2cde56084c1166e12ea2cfc4ff0b3e2a62366c5ad0d9a062c12e41b1853613ac0d8480d901a2a92560c43515812f8e0ca8a54836301140d84be1851e26420e3c27304ea071c0e289c08573096c1f042b7856e1cdc15e8770856f0ae415b87348a1b143428286488b83170432883ac9673032c438866316712f7e04f870e96732ce44d94bdd86360d1a5edc455122500d605688a4805f00bc01a46f791061bdc51049f1811e27c25ecc54104b92f5e00e801b09ad2f5628384ba97370b0415f87348027027400940af815e2e6a5e3c56313f92e9e2b98ba680270c6c0094b0d8ade2c32387c07b0e1d259603d8964976b15cc5da47af8ae61eba1edc56f07b52dee2b78bc693db00744f649b18ade26c2490c29312410ec60b483b08d7701ec35d46b380f61aca291c52316f52e0e28d8b82922b00fc0f942bb85762452126c24d04bd29d65778274932b29d407548a590c222944ca44b589f612d25e9c9bd0f252f461238a48979f0ecc1ba430b861612ea537c03703d500b62a885530a2a150a009c04f034200b40098a6e965f13ac59781d103e92cbe2758b2f00e12f3601f81049797110c18e83d697930c342694bc7878217320d7c1b3035d034e140817b0d49004600883dc803300640694bc5806e07b25e1c22d09a926e642389b89327264c3a84bc18c7e0d2201ac035037d0cce3178332817f02fc07f4bbf8b660f2a596c4d116592ef60ba81ca960302bc18f8b01114a0f72580c0af16012eee2558b70977314541ba4bb787820f140684a4d813629325cac4d117290dbe0e1836e898b11442624bb5838626c25d9c0ad10c12ebe00c801b04e118d631a8332975316943b64ba784e609d406681be96df0c7c2604b0f8f0a0c5c3bc4abb930e0c5c48541af835e19a2125c26504ba130425e824b049a003c55d463d8c7a1ad2586c94107ea0cbc3f348c1816e230248ac2bf0ee115b601a834a864b169441941478ada093448a4101864a139c1aa408381b2040407f8083028d2aee1bf8320956b0f2404483f294e7248c3524a638b5217dc0e44a0983662d2a094ca09025209fa52ec4ad104928960d786a491f70c5c47d84c08467211c42c8a2482ff) (q (ReplayFast.packedGroup 6 0x1d34192882700961c1c2d08835036e0a7427486ab125d06de13087a10696131c40a80ad0e9a0acc3e78249036d197e13087a1105a067c32f854784c21e841a584c7102a02b4166874c898f131c41987af0a8d131e26385468cbf20cc2d5c50917dd151e4168547064a209c22a804b081e28fc48b454780960c94413840f04c21e840cf816d106614242d0883515ee2be41ba853312061ee443389c2898f131c0258325104e103c0b685a1106a2bdc57c83750a2614cc2a644c780960c94413840f02da09843d084c71066168441a8af715f213a41ba876b0a66064448189f30f71131e0258325104e103c263434b869609843d085470f9e092403d89a68a8f012c14e8325104e05b441f434b84c21e8403d876b0633064457042c191122eca15ec47f094106de612876a809706dc02583070581012e0258835057a20541928b9f104d0b060258835036e09843d0872d00f60c6440f82c105221ee4065834b06d31ae42ba434b84c21e8439688ab0c362184499809f0b550b0615e8815009620d41608b9886331cb41928827057a205446587ef0676012c41a81b70806129c1d288a90d721adc18c85c30c7e1ee4148876b07fe00dc06080e913e20d2a18cc2bd102a09843d08325104e1ae44558861011e22dc5cc42fb847a150a025c325104e0af440a82610f421cb403d804b05ae0ba41778bf90f720da4602881e80970c9441382610f421cb403d87070632012c0a8888d02de059c29d874d0b3a027c23d881f0aea1ae42e180e701960bec3dc4319864a209c15e881504c21e84229844b06ea14cc5c68a1709fe151a025c325104e09843d0804b09fe0c6423b865f06ea151e28985170a8d197e27f82610f4214742928547905a2fc43c343198a8e1672025c919064a209c32f893708fe0c641928827057a205446581b704c21e8439687070766154c2a7853b00e2012c02980550e9a1e1c04f886112360992025c08703e2012a49bc325104e2e345e784a28cbf0c9432f8826857b09843d0807b0aea1ae44558937057a1e1a49bc72d036e09843d08bd112c2246e3dc819105221daa2d5c74d05661f3a15ec72d04c21e8405385ab10661abc119874d0d7222ac43f82bc8b57246439682610b561e82401c07b111108ce2228232836f22a435c88ab04c21e840db876b0e5a200c3a6809f149609943e7819105621e1a401c1b70ed609843d082b30f9e25e440142c18ed609843d0807b11120b023d7c32517b6209a160c325104e0b044ae8786858309843d0872d032225e413287cf013e0b043a641b78f5e1f3c39682610f420c9441381b702ce1d345258919908e1abc454c2610f4211c603d8574836f09843d087af0f9e09240db872d064a209c38388a91066168441a8c1706d20c243dc881f05ae2f7c4d9874d0c2a115c164884708e21e1c611882c91531ebc3e782610f421cb403d82cd13091ebe3d7883f907e0ad4419483f8b4227e441a47af84c21e84396870705661d3404f8325104e054415a88330b4220d460b8a290f722fb440f41b7902a06dc5af81b7064a209c48c84e9106607d40fd81b9004e30d439682610f420c944138707182e1ee45e888a90c0e207c4388c2d125516ae54a883e836f20b42d588330e5a0c9441382610f421c1c49e87ef076e13ac2a98a371236154429085150c1e0dd42f2844d036e24dc1848adf05ae1eba49bc151111a272c0138936836f0c9441382610e0e305c34985430e4601bc33781b7165d16ae39682610f4224f43f7872d04c21e840988325104e1c1c1db84eb0b4220d42d58c1712721ebc44689a8946f1cb4192882704c21e843838bd1152a1ee43e782e305ea22341844a019632258a07ac95901ea23e2339c24904b914f61248964864b19cc3b5853d04c21e8419287cf13db09240cc8964864b0ad4192467384c21e8433987b9048e14f42d2883305961c143c349858f2e1d32420c88910c1200e16487868ce714f4401874d0ce61cb413087a100f616942ba88330d7222ac525883f856a1f3a401c2610f420acc16487cf0f0e1f7e1248705833e2592349c3bb00d213ac2a88b3f130119ce33982ef177919ce3498bbc8b97073460444cf880e0f92210c24905550cd61e0883e84c309845008826863321041ba417180d201bc0b842db8212172a130c261058e20ca130c5a104c20abc3e74261899e1ee419a82990e5a098440f80cb0912159c14b876b10061f7c382887b05b20b6c2ba86ad0d7221c433185c30ce6108401b80eb01d20564048809d063119ce26787b9066a0a5c14c872d04c2207c065876b140e0b143a644218ba227b4339842082030edc080487b849e0d1e2b38c0482031034080426184c228a461a4261899e1ee43e7826105ae0b7443d4261899e1ee43e7824f07da0cd42448567052e1dac14c872d10061c1c38285a1106a261419d87ef073a00dc2ba88150d5a1adc438863f155625fc13a8273018624ac492807304c20d1a503c1551715223e063815301cd21ee4958834866b0b1c4198707066a1cb4500882702da223c40f840b186a11ec43d488f9402209c19a872d055e1f3c163883305861e1c162874d099e1ee43838c33106a2ff456d840f102a11143f7816d0af61c1c18482d7124a01cc4478ba7140d223e38389250ace28dc4474ba78ace093c40187df09d21dac2ba89a30d5a) (ReplayFast.packedGroup 6 0x1a4e34988288d570a4c17e469380f615d44088693059a1d22349c6b9115602b41d182cb0f05089e16589d9120103d606589328077070c123807b04ee288409f896d0ec2089c03b803a8007000c07a467980062f92334c003165d137e00184de8cbf000c4ac40d78006035a06dc00301b5070600181c0875f000c1d7465580061c8a2e9c0031249155e00188fc8a87000c437432580060c92038c00300e114e6056844516f1130e0ca84c28a6f027c583453189d60eec5cb451d88d2164a002c003000913b629d82f10b3913464e2858685f7134417d44e589a21a4a025c9ad00950d36268834c89c7155c02544e194fa012a016c4d1005912d626884b489bf255402544dd92de012a26dc9890095133626888928993289c02541dd83ba012a258c94f009505fe268817e895f257c02541c18382012a254c91100950ebe1d7804a873f28b4025439d91d2012a0edc1db0095074e0e9804a839f073c02541d983b2012a19bc33700950d5e29c804a867b14c4025433b8962012a0eac1d500950c9626886aa857b138c025427989be012a130c4e50095078626884ec83bf138402541b789a20e7a0dac4d103bd06be26881e08267136c02541018a6e012a035c4af00950196268833c80b313442a1402389a20cea010c8430095007e26e804a802b0ba42cc400384c2000c2b380590e1616842d2866d0dfe008c217801f004219542298691002a268c37d847b0e0e2682010c02300b21c2c2d286ff0006168433685330042153c2478ad08043145c13c86de803f008c21780590e16169437f80030896109c34888ff1346005602c870b004604c437185a50dfe000c00a8679003e008404780a10da605b437340258bd215d2011c0590e16169437f80030b4219b40328023095e14dc2e9854f07661952011c01f0046000c01288d700b21c2c13085670aea1ae4455806b0dc6238436d86ad10e621c403285a50dfe012c0e181af0df613544d8852b0dde0edc2a7406b80b21c2c2d286ff0006005433c8261048e1cb412f402580b21c2c00185a10cda0094011806b095214dc38184db0a12138c0da86da80d7012c00180150cf2016438585a50dfe09842b3802500d615d435686af10e221cc42c81330db606bc37d81b70dde28fc080869d17fe1a420dbcbb504c106be02580590e16169437f80030b4219b41308a291256232416b8aca82670984011801f174613a40fb86e300db060c4f9406b80b21c2c13085670e0614242ba884b036d019603280590e16169437f80030b4219b400a867904c2159c011801f0a2e149432a84770ba623fc025806b0dc6238436d81c318261bbc51f83b70d3a127c2ba840d0d5e3004348406580ca1b8c035c26100b21c2c00180150cf2169437f872d141d019636f827909fe016438585a50dfe000c2d0866d002a19e4130856700da01ac032802502660a5c14c86db0d3a06d402585750cd21abc28e88590caa11dc47f8afd17fe1bbc08088cc8267008c00f8133035e07cc36d41af8dbe13fc0da81af009506d61308567095227f438141af83c61b7c13c8059000613440d786550a3a19a20d7c0590e16169437f80030b4219b400a806b08ee0abc43b41338dbe09e402c870b0b4a1bfc00185a10cda09842b3813303c606d4254851d099a1324025865506ae070c23b86ef182223fa099c18309fe06bc3818133097909e627f85130e0604cc0dbc26102221b8c011801f097a290c0c188df0db504ce13085670f8504461238868817b14542c5405980b2098416582c70dbe1b8c255874080b3000c02c80bd0d22000c00a867904c2159c2ba86b9115609841638bb30dc502f622882bc80b3098416386e3048e244c38182cb0dbe22443068863033e297a00ac003002a1a942d28132802b005422e870b0006115c3488131058a1b8a00ac2b302ce01640478489022609842b380250006232412782cd0e16168433682c50dc62184303860f108e21c42f286af02221a7405e8aab073a06dc37d82d901960052088c26102ce016404780030bc62e0449386fb0dde22944c3832480b304441b9836d00d60194164805904f10446164811102670b34385411180060acc36f82610ace168433681110caa11dc47f8a9b058a1bbc37185d3009615d44f986ad03062024369865f13ea1b6a088c26100d60dac1d9811102660b141c886e30de21d0643587028de309844fa86db09d2154a00ac6f1002a039c4a580e88de710d4379472d811e01b40358065003e0084056809f119a1b4c20788ec86af009400f83b706ad1c1e01280210782300a373c29901f51ac644b807703d1197e011801f11a9151e01b896a844b00dc5e2896b044a07a2192c70709521c0a15ec45f0ca90a26483857484c31b9c0118021050a0a24371807b057a098437382910db60b2c36f888912f10af637380030e16168433682ef143d0a26373828b169d0986373806d00d60194011802111660b8c14441b790e226cc37d86b113c5012e0db878700960b2c419404b836e1e1c192882704c21e8438385a1106a012c09888150896114c1ba85330a2e285c3a087fc80970af440a8325104e168441a804b02da2e0440f81b70f0e09843d082c90e9a131e056834b888a268a15ec5a1106a0c94413804b02da1c1c20782bd1146211403841b784c21e842a388330cbe0d2c2638815015a))) (q (ReplayFast.packedGroup 6 0x113622680028897112c001416d82da000a24ac4950005100e20180028817102c00144098812000a209c4130005124e24980028937126c001449d893a000a1dec3bd0005125e24b800287730ee400143b7876e000a248c4910005123e247800288fb11f4001447f88fe000a23cc479000511de23b800288f711ec00143b38766000a229c4530005116e22d800288b31164001445788ae000a0b1c163000505960b2800288bb1174001448d891a000a207c40f0005115622a800282cf059c001440d881a000a37fc33d12b5193e19d864e8c7b00dc1a4863d0ae91bf64418a7116e90d161cd8397072a0c5c1a240398b8e00e237dc07b11621912377c5d306111ba62d088068d4b21cc322c3970736134a2d8c4b3000902062ba8b650d59000e2d8882500060b0c3ce86a50f9602044f68766844f11140fbc0ad13d504a632f81d1130623e2040c003044e1a943e586450e92020414b829d0f3a1b2439440818252020435287cb0c8a1d24001814b0e5207dc364c07b0f2d052e0b4803f043e07ec2a480868253052c00180810a2e14941ba86a50f9619143a485d309520b0c3ce86c9053a03dc44e821b0fd601c4276853b090204a411f46c98ba612a42b187970e510206001808103ef0b0c3ce40818d9207dc15e85630006052c35287cb0c8a1d243cb8729053a2284314803f0f6a0b5c0f981b9036e1acc11086190102191c456854e8d93052c2e981f7057a158c35287cb0c8a1d2400182c30f3a1e5c394889d0df507de0a586a50f9619143a48003073e2dfc2a685530ac614cc0fb85d300e22274394857505861ae43ce82099156292a0fbc081010a088410481f68d4b0ac400146458592000a258c61d10e2093c13982a5037207f411f41298372304c40d40f789d62cd205dc28d04d102ce0dc86e8800703dc094879d058a02cc05d800288731b0442c81eb888a13420b8c64503d600c42de400382521e74059843900060b142d0882b0d4a0a2c17784db151a0a040b881b5096105c60b882fc8d4b000c07b881102521e741628749088a02cc39480a1055e1f2c3b387830ff61f6c37e87b50ace15d435686b90d5e21c42e188590d822aac4bf8aa10de62fa426844db851609a221cc1290f3a0a5c162874904d2000c094879d01ee20442228783030606cc4128509138e1b2207bc1290f3a03dc162874881ef03dc0018bf50f0503de00284ad01ee052a0eec1ab039e0af437440f7904a00140b98783000604a43ce83cd01661ca43ed86fd03ba06ac0bf82af0f9615ec19d856301ee06e40e687b5049e15d435686af10e2118c47986c104ee12f42c380c30196068421c8bbe81ef04a43ce8563052e02cc39487830ff61f6c0f986e909d61fac02380f7002601cc17e83090f6a0b5c127857510f2071a0eec825000a1e0c3b38bc7067505fe0d5829704d1034e1fc859d00460402059c6a514ba136c00187830a1204a43ce817f016e20440598749088a1a94047814b01a61ed437f8767032a268c2db881b0c2a077443a86ef14f11bfe14d804509d6248a26dc0030f061424094879d02fe02dc40880b30e92111404787eb062e0f7449a86c882ff1e0c001817f104a1424094879d09b61b2406987b50ace1f0c37f470b849e27ba383c1691799136e362867f02521e7426d829b169a12f237fc42f00060b143a4844510222c641f446c98006161c2bd82af0f95136e00187830ece05fc4128509032a136c2db861489b7000c3c1817f104a1424094879d0532034c3da87670296159c2c186ff02021c1c16b82e90ba61f2c0b484db049e1fac13a84c30182204407d808500d61b242a74707829612a437fc7830ece05fc4128c1b00051bbe16b82e912ea093c3e545fb8612211432f417f82521e7414c8a2504d1052e377800281df00fc0fd40d382521e7414780ef04d20a3c00185a110560bbc06940ef8006052c094879d051e03bc2d082fd1055052e00181290f3a0a3c48486ee8253000c37785fb02521bfc3da897b0dfe1ed4094878305260bbc450876702961f2c124817f10ca2b0a0bfcbf50005052e5fb859b02fe052a094c72900f61e0c0948767111206444bc82650f96027c15987488253000c3c18129104a1c0e2848bf089bb07541488a410caa1372094c4e90dfe1ed414881288a5f08c42974467853a119a37fc5430f06209437880028df7211403846f18a120442377c5a110551a4e06a8b28800720a400182c70f3913164698574850b04042cb4133857a04ca001c82900061a4c14284c50f0517062e985c100e11316228858b122613fc5f888248573131415c46d383020a02142c82900060a1436946e7857a145419e854c8dc72f9c5234285850a131236dc03f02051b4e4ed8bb90b151a4e16588288b9703b407481551381138604f8852850b12cc352422783521a92001c00300f620a41668749056a1e5c3e541298b961a92010c1d500420a140138a68800720a4394869300061d9a079c29d00f60b5c13981b90ba600fc0f9818312c9000e14e88110da61b6c3da82270c52227418484dd025201c400180d901e6074440d88f703e613a42758183104a2db43f54227856a1f2c12482cd0e9202b432a803f09c213943f586e309d2209418b82268dc7195401f829d14e51b7e32a83088db70b343a48a1910211b4e40882cd0e9201ec45082c10f69) (q (ReplayFast.packedGroup 6 0x142425e81c1030624540fe45ff8386304a2e4c2d7095109ee16b830302060414060826713fe09ea2dcc1090216199a2c7c53b00e114fe2d283b689e70b5c2e98975077a04042a7449d82ce11ec25142bf8812127a115c15f02de01c2103c19f138507f62e983f683db11ec1fc4015802a1aa2017c3bd0005005643988710386158c017827711320dc4127852b0f8e00542c78818805f21c401787990fce1f5c4c386b90bfa07b439280f305861dfa0f6c2af0f8e093c4ba82d703830a6418481ed02770b1c40b40f3838600dc2a38a6f0baa064c1208243073100be4388563005e1dfc4448a10805f070440c82cb102e0ac43e382c90e8a169409d80f3005d07b62d2816c83830dbc3e382bf036f168440b4177877a127436f414b8af621320a3c57b0b7104ee2e9813b00e211fc2cd413b8a7613b423b81170a9e0ecc29f87f6822f149428b87f681e7159c2ba86b9022e22ac03986f50fae192407987630586051c3cc41178d5e1b0435c88ab0d5a1874438820b0af6093c2b386f504ea09cc15382a5027607f41158177029601cc03185ff040e13cc2c3811710fe0b0c3cc414b8372174c0798763038604042ce823f08fe01c2079c2c3053a1e645258724805f159c017872505861e5c3cc402f82da0c242e983bd005e159c29581010b2a000c209840b0aea1f9c40788050d5900be15887c70596205c2bd82c30f320b243a2820b05ae174c178807301e61d8c01781991026147c2a785a5077900be3e3824f0ace09ac37a87d71862181c30688710c3a16ec51086bb0d6625fc15381c1027604243f38063005e181412281ec81e70ac43e3824f05861e64135814b1862181c43880f28297174c01f81830b92052c0f982bd0a9e06dc52c47e5865e1c1c60986b7037218fc58981f28297174c14e814a8e9b13ac3a6469188f6166a256c4ad0d211a4e0338692851f0cdc398828f0ae91f2e06c829302da040c020865513211eb605b829901fd179e2bd85e68d87267c2ba44cd894e0ecc57d428f8aca208c03d87a5133e0a3c36143378b4a1684266857500f615944cf87a510460a2c19b83bd0f96036a19bc5a1066e1f942ba85651046100c00184a708ea114c3d68b668fcb13340b7815f00e215d403d87a50f97267c32a87e4866f168426688190fd620c42ba807b0aca16943d2882306561fcc18b82c50ea2028433e819505861e2a195c3b703be102419b87410f96129c1c4832a8fd7133456e47e583b630523a0c16f02be1d023dcc44b10710fde2d0881886470cdc1fb81df06451eb603584cd899a15d23cac109012204823b0cc270fa50ae62c5849f0a2a11d415c475f858e1e92390c5b70bc11bee229844b14c905c623b83748097012c0b846e380961b8a2e5c04b0b9500ee025803a8dd3012c578400980960022351c04b166d1436025850c8ccf012c42a41c78096071a017c04b005d006602580188c9f012c5ab41bf809606fa2edc04b0bb519260258ae282b3012c0ac464780962aca322c04b117d190e0258ac48893012c224436780960d9a315c04b0c5518f602586488b6b012c2da45d1809617422e2c04b135d018e02580628b7b012c52244d98096190a1fdc04b0b790e6e0258a528733012c4e0439780961712144c04b10d906d6053828882f705ec0da43958766129a1afc25d04ca09241af43618476153a1afc7c7015a1cea1adc74514921c421a2c5670d4501860d982f105de0a5c59681f480bb06cc467404b8ec2201c2d2864f0ac60e5c1cc804b0fea01743fc86370cce191c322405f82be01c202ec761100e1ee432785630dd21f94011805d0ebe18f43f587210f5a102c1fd405d86c20174030835b06be017c02587f50c9e158c1a28ab70df61e541cd8397072a0a5c5d181b918321364013879d97821a32374c4090ec2201c3ed86e90ba61e723f5c64f0ac60e6c1cb81c311751ba6374859b10151f6e1dc816f00051f3e179847f0b391f2e19b840906a909e613c81b30d4b07540fa404b80961d842d2880686470edc2068475066e01ac191404b80961d8440386a50f7311ec3ce46a58ff21a9426f47b582da03fa3d7c105061201042e947a1876e05b4253844b13151dee14d8b1a8dd31d84374463d872e0e5431e404b8a86012a271c44b06e9012e02584e306c20d7c1ad806100be01743bd86a500460fe45f5477b8ec2012c2b187ff0c8a1ba4405868911e6138c3c38807076e127c22583750a6628542a8877b09d62b9c3af404b89c61e1c3d083b70096127a3d0c4e30f0e2bec27187870ec2201c225837515a21e762d0880a8f0f0ecc229849e8f070ef42e944e38ec20e641cb83950806103c20687f90e421f9419c85650d4a1e0c35686b70cc618fc1fa86e90692032c40580370f5a138c3af47838aca15d2025c44b00951dae23d8ad0817b02f415c476788b21d223b0c4df0df60b1c3ca474d876e154a352c6a50d5a1c1a352c56f0d491d2622683748e8301c41ab85508e5b104c0b684a6838f15c40e347298ade2252391c18d14a1006e00d8a6282530a7409442b9881a0ae2383c56f0ae9129614e8706891305a450144618912118220bc489082d0efe24483be8007129400144a38946000a250c4a10005127e24f8002894f129c001416b82d6000a0b7c16f000505760ae800282bf057c001447588ea000a227c44f0005) (ReplayFast.packedGroup 6 0xa5436f81030b46102a095c7f7039a228433640fb825209f414a86df01f6023c3fb81b91142137c3fd87fd03f6178c09587f307b62732095c12b0bc61b7c14a812909be22843fb827d01f6040c3fd87fd050619541f6808f037205dc50186230c1e0f6c02d82cb0fff16843f846238c4604ae094829504fa1b7c07d81030ff60a0c32a812b02ee1222311c6df052a04a4450827d02061fec14181fb0caa0fb40bb84e90b42280c41782cb00b6183e1c7860e8bc71b7c14a812909be22843fb827d01f6040c3fd87fd081e0a0c0fd865500e60b8c16b81cd03721f9c40c80150fae1bd42f187c709d21e643a28813049216844d888170d1e1a24165862311e61dfc53f86e28dbf04a414a86de8ffb011420981028ff71fec3fb427d8fee074413e47fb839a1fea13ec0d504fa18a403847fb9142168c33647f7852a07cc09486df807e1b7a0f6c40303d91fd6207845715fd05760b5815d00e10ee61dc80708d1b128c25083b7082919be2068631876e129a307c36b0766128c0a784868bcb168439745e18e82128a2edc41310a104ee09d81f48b9716843a745bd876e152a066c3c9019a0fc229fc29d057a074c0fa44fd85320a5c389426d8aba09b41f843e5855e0ac439b8a110e690d0e0b6830885f715242c5407584de08b404f88610c1e179444780e9114e01d42ed41ad835a07d2169c0cb018e18c41fd41538376172c2de809101d6054c0df42cf8cbe0412146c07b13a509e61db81630826129a133c4f1010106c61978ab5016102ce16282c7106e0abc3a887d30b4a15ec059828d05860b3c41181b101b605bc1de83090aa6153c15e84fd05f5036e32a89cf01b506c613380b3051a06c413c83bd0a922d8406d427984ce02cc14681b105a613a4255827916c201642a842d381661fcc3c58583051a20c45aa8819080619b43378303094e114c2598528859f0fb4059828d036222f4336426781660a3427584dd076e1d342a884f905f6273c02c40b3859e0b0c3c580b309fe14244188ba309d204ea059c99f016615d20f5c3b7131502ce4cf87bd03621cc40598819055e1f4c0f585a50af6093c35686af10e223cc3608587085e0fa41f283110806208c065827703722e8c25d883083d702cc40c899f0f7a06c4398866d052e099c04782c30f1607740f58ba10a1216942ba840d08061ae435787f31046170c47987e501960d0c07441eb816620644cf82af0fa615ec161878b0a8620c428485750d5e23cc36084bb11b2161a059c7bd016606c43988831058a1d4405082d310b21b0427482c7174620dc09d84ff03d50b4e2f0861503621cc414b82af0fa6093c1628751014213a41638ba3106e06e409d8c19088a15ec27f8027136e15540768b3b04e502ce4cf88db05a60c5c4cf82c7106e1fcc29f80b30ae914fe42c84b703621cc41e682c50ea22ffc41185a5065502ce16983170fe60b1c41b84eb016613fc2d2874c816702cc295853f0aa10b4e16986af0d850b4e0d8873110b20b143a880a107ba1114167c2c7106d0a6e19783170d5a1abc35b866310e623cc31f8b7b13ee26c4269893f028208bc4a1869e83631fd43f9829b0cba218c16982cf03621e2c0228abf10621a343fd831109761424494883685371fd43f9804505360c443fb82cf0ff713ac1db83588ff30f1433347f78fea1fcc169c413059f0b1c5d5429b8fea1fcc1678abf106212ec14d87c2859f0a6c16787510f861fda167cabf10620b3c3c5850905a620da3fbcabf10621a3440c87e30e1a1fdc1eb83dd07860f1430580ab0dfa06c43c546fd8a16140c37e47f789fe1a3440c842f088a162c41b47f58d1a206455f88310fc61c3418b87f50d5e23cc3fb883705a20b4c3c58751137a13fc2858503123a1dea3fbc6af11e61a3440c8abf10620b0c3c5850913791fd614d85748fd7084c0c685b902450a6e14d85630aca267c0ea897710451dee42c88f307ae0f741e183c50156182c37ec18d0ccd1a365a3877a835b06b433644c988aa162a256c4ff17dd0fde00a87990f62206437e8a7b0ded0ed6204868c80c313a4030830883fb10bc251413b8a9a08ec4f04015895a0052077c0ef00e1005609d83f70276005416181010b06204c3bf85a5070e132423d890d15a216743fb81fd076a0e140b784a2870f0e1c1cf44c9901e159415e857515d61d8a1c3c101070e154429483bd0ba61322354c15f08fa000a346c3b708f61f6c276805f0005005600a881305861dfc5e385090275005600a87e70d521a341db46a9802a1f9c3b184eb1026158c2a9855109fe14ac2ba80b38ac61ab4357887311e6135425e81830165192e2758938838313ac4c54015867e0704407864b0f6200543b182970d5204ec346840b02da0c243f58003077a07f23f5c47b07ed1aa6392868d0276192c3d88563102615d435788f30d72170c3568871067e070440780150ec60a5c01182c30efe142425e85a103062064157847b0f8e093c20080c104ee09d40dc82d703e6226c184468d8b4a04ea325c28b0382203c3f582fd058e205c2d2847b02de13b406d41c1867e070435488190516242417780c1182a06e44d8868d0c9622e458647ef8a4211642c541c183821fae40c86a98b4204ea0e0c7b10bfe1d8c60981b90e0e1ab4357880911e60704392460583420c6c26041c18536204c161877f0276))))) (q (q (q (ReplayFast.packedGroup 6 0x3041d8424593621e0204dc05d048a0f4422081a70ee2075c3b9805d0136091c3bb86dd04ce1ae412888ab17b20ada133c1d712e61dca128c1d70ee6091c2b385e8848b069c3b881d70ee628143c2805d015a1cd42b385a10f160acc3ba857b048a15d400f86af073e1b0444542458eee075c3b981a70ee21b742b3824700ba02b439a80a70e2a169409882790ef2281404d81c30aea259435686af030e150443888590d8202bc34a8a21051a17742c3813f176e0344133850f06fe0f5a0d3c2450f0a069c56e424583ae1dcc02e85670aea1abc360824505360f5425c8250856f15dc2bc84d885370174122800d03ae1dcc2b3829b0ea615d435788f310b21ddc36e835d056e0f5a1aec3c509e109160eb87730ace15d435788f30982075c3b985670aea1abc47984bd034e12dc58781df09fe0e7c30941a783ae1dcc14d875300ba159c3bb86dd038615d435686b90d5e21c443985fd10b223cc1298007034e2dd427883d3063a0d744b684bd0d622b5c28082450c0618ac577857908c513c65ea86a286bb075c3b9856700ba0a6c3a981c30aea1ab443882530eee1ae42fe80070dba069c0c485ad0c4e21cc5ba82b70d5e1b041e984b90b420d744ba827708c604fc118857b05c10d762ad8586800f001c00681e884a7094c5d241a7856e075c3b9856705361d4c2ba86b70c7e1abc36088590d5a21cc43881c300ba1b7427881a712ea09dc09f835d07ae0f0424c84d70462176c06885df0c66174419883a90ad90d761bf8251855e161c2bd8774834f13c41ae81d70ee6159c14d87530aea1ae42fe82590eee1b741288aef0932169c34c85f50b42069c59244f183ae1dcc2b385750d5a017427883d30b09190e23d878a8b0b075c3b98567055e1612278c2b703ae1dcc2b3829b0ea615d435788590d5a21c40e1805d0eee2b041eb855d078212642ed80d10bba18ac2788a3a8bb7028455e42b783ae1dcc2b385750d5a096402e83d1088a0adc2c2c70b0ee90a6e2c2829704b201742d285a1055e1dd42bd8abd01421c543c5878500ba023c0eb87730ace1b740b683430bb62b942e98779161e11141de84a50d8e102c27f87810aa60af414d87068b0b0a5c504805d80ba075c3b985670b0a1cd42ba84390d5d163e1db85508b0b044c57282b30eea075c3b98567145d0c961928629113a163c2a644998ace2fea241c3b70826000a02ec1d70ee6159c02e848311c61bca02ec4ef00ba0c442d0878b0b4a075c3b9856711c623ac1ee8781085e20a2241c5a10906075c3b985670eee1e2c32184b70aea1abc42c85a50b0a26ec1ee8781076a2c3a241c1d70ee6159c471842480bb14043c284f103ae1dcc27f856709061dc42ba86ad10e601743a9883d15b9017602e8498890715dc27781d70ee6159c12381310906181c23183c10b4216943c0878b105311ec41384ed077a0ecc2e08b708907075c4308772884b110421241d789060a2c3b8807b0aea075c241828b0ee20a4c38a80a70d7218444558a950eea0ad41598789088a1cd23fbc2ef0685120e3fb82ef05c61e2c3ba88290ac2075c1248261059a1cd405689a683af120c3b8882d182a120c3b882c70f12169441684830ee20a2c02f81d7000920b624188298ee20bbc2f1c78b0b4212b6163878889071dfc24184ad08e21e2c17187750caa0bac35c82611156168c22a822b077a129c20787150b3f292c270c2cd0e6909862d0878883ab075413085e2895b120c3c582590efe20a43c484e1095a03ec16685a308aa103405c44ad8efe20a43c488150efe120c3c588290f121e1443e85a308aa12b42c544e180f61de4416875309c20a4c38a85750d7222ac2e182cd0e6a027c4c7859f099113863bc882d0ea60ad4184877502a20b34124873509c21c542d1816c905b01ec07d82b5059a1c543ba87970e6920ae0b384570cdd20a62418612904b103c58e42f585de0a4417a805e900f01ec1f4808f134d120e3bf84830f12201c58f8b710b4a2092413c4ed0456128a412c2ef00f62114481852b09521a4411584530cde1e040408778900f1dfc177859b08ee120c28dc5a50f11120e177807b110a12a448182b50a5614cc3ba851b04921e1440f8b770902120c27f878110ca02043a98bef0ef20a44403481f949e2dc440dc45f0b152056489845f08a22eea408c1b909aa0752405c40307c1072626984d7045e072228dc51b17622ddc5b8427d982609f40404807830619a2402c8f312ad1fee1db840d12991fde140818111ad1fce22f845114251ed612787748dbf070c14646bf88a20f821a6c0c106991a2e20787b482c7058c2078457094104662bd84bd0cf61a1433f861d0c021b1415582170232161a1aac40d06a9188e027804d0c2f093c371441f8c2e0a9c20f84231605185e310861d0be61afc20e858689cb139432a43f988060ffa13fc40307f1017e13f805f061109fe0b78308828b0a4413f81450611183e184816705a90d5627583b70e9a15441aa8c1f09f2096a2f1c29113be19521f6c4eb11dd04b641b8aeb051d04ae0b5803f010e0414095812d094d0aa62d087a28547042c0838644852b0a8c2ad82a8820700fc0b5810284fb08bc00d417d890e109c32a83bd094d03ee002817d01f507360b68343005e1952095c617094d04a60b6840f020903ee07d87f7039a1a2c095812904fa) (q (ReplayFast.packedGroup 6 0xedc39643af8c3e1b3c2c9439f860e021a1cec57114610e6e49181ae870f0e1c22c842a870f2a9422e874282730a741a14135827204d441d436582ba000a1aec24f05ba24ea15cc3b705710d56422805e86a3145450542bb859a1cda158c45f13b50a6e158800c84f30b2c0064267949627ea130c09f161108be15882cb0fa1075e3d181cb856a1e3a03ec6b70c7e1ae42e18033069201f407541b18a06142c31541418ac60cbc269822f17ae072400d85f90792018c1f981410b99069e1188bc2834b142c2818859062e2ae43bd41638afa0a9c5f385b8827b0f0c21b83d682530c5c1ee86610cba17ac4318a55137a06840c6850b042616e4092410d978e1d52051c24906ca08142bf8421054a04f4086405d8862199a006c05d0f12075c3b980a30ee200343bf89730d7222ac5d984e081a710ec05ec0ad0cb10176006805d0efd028e006877f058e01743c4400d857602f43bc800d0ee2075c3b982c70f12028c1de80d3036209e438a85a104ce1e2c35685d302c5034e05183bd001a1dc405e82c70f12034c13c87150c261de40eb87730ed6174c3c084a9056e099a069c0a3077a00343b882c70f12123c2d0878b0ba62e32051c00d0ee20b1c3c481a50146000c11584ed0c25028e05e8779001a1dc4094871508061e04163878904ce1ab443885a10f16028c06941a583ae1dcc0068771017a04a438a8779034a100c24687810196069c3568266834f1e0423481d70ee6159c438866310760fd416b832f05361e242d084a90f1506960eb8773001a1dc405e81290e2a1de42b385750d5a21c40d284a708aa1e242d0878b034e1e0440480d381a612a20d2c1d70ee604a438a85670ef215d4356816f09220a6c3c485a103961e2c3c085d3101212a2094c299016e09e4207845308962dc41f388c104d2144c2658552817b00343b881a5057602f438a8299016e04a41a887a0817b0aec1db81a5001a1dc40eb87730ace02f43c080cb06aa1154229844b03821e245b887530b4215d43c586ad0a6621c433180d3095216740e1837108d209821aac781076e19bc24f822b08d2178c0eb877301960edc2b3864b073a1d4c2ba81c30d5a09b657688710cc609861368276817b0aec1db81a5034e1e2c1aa849f08ea02f41304355834a0aec1db81a70f16115413042cf95ea0e6a15dc00d0ee20b1c28d41a5801a1dc425685a50819034e0eb877305ae0ba43da89b281370a6405b8041059d024e11584a1094e11fc1dc400d86ba1e2c04d800d01261e140eb8773075e034c5bb881f0a6606943a98a930ded0696275854c81a70d743c5800d01261e1404d81d70ee6091c2b384ff0b12201c18887c30975026e1ae878b001a024c3c485a50136077c1c3409b801a1e242d2835d0f160aec049878503ae1dcc0328a0506aa1d4a049c8150f12169420682bb076e2532006c35d0f160034080839f0f12075c3b985a50952174c1de84af0aa21e1415e8a050ea500360eb87730ace15d435c88ab10c20e7c3c4835d0f16003413c8093175a1c52006c35d0f16075c3b982470ef225942b385750d7222ac430800d0d5a0e7c3c483d10136114c225873516e2025c277876b0a661e040eb87730ace15d435788f30d5a21cc43887770dba034c2cb85990b4e11a416b85f50e52288437481a487a3146c1cfc77906ba1e2c0eb8773048e159c16687350aea259435686b910e2198c43988ab10c2027c05480970e2a09e4228845508be2dc427787f3004614cc1cf8781080e0ffc42d8598873f060c0eb87730ace1ddc36e8bb513620cbc3a9817508d60a7433383a70fc90d762d0878906ba168c22a435d8b420a6c3c442bb880a0edc0d3c47b0ed61e1c0d3849e82c71a440b184a8815f10343dc4011949a16a405780111209054e1db8002813b1ae42e180eb01d21ab4438824f155625fc13b8159013a054a14dc1d70ee609e438a85670aea1ae445582bb05361dd215dc2bb058e1dc215dc1d70ee609e438a85670aea1ae4455859e856f2024356429b857630345cd427985361dc41638278853709e40eb87730ace244c3c285750d721abc45588f310c2023c2c584ff1402293a13cc7890b4a075c3b9856704f215d435c88ab104a218213cc7710f122c54122c5a5081d08b60b48086839716942d08643093d06c622981a788962dc2069c1d70ee6159c0ba86b314f6135204dc00d10e2044c0eb877300ba1dfc3bb86dd013620ac3bc802301a60b5c35986bb02ea030404483f90162058e404878081a7003443980d302ea1a4412240d38cc6075c3b985670eee1b743488781101206c2051c1d70ee6100c207878110121c5204dc58315ba21f415e83868127075c3b98567129201743bf85a510561de404781d70ee621c4439809b012612a40e28023051a03041fc82448137115c0eb877305ae174c18086bb077a030424e868b0f02032c38a409390e201743bf85a510561de404781d70ee61ddc36e809b03c609e438a80a3012616a42fb81630f0211ec20180d282c721c412380cb13662024146822d0395026e33182b300ba16940eb8773048e09642c18965001a026c14f860e81371dfc22b808f0226075c3b985670eee1b740718163099e02c423480cd0f01017602e81a70ee202b439a80a70e2a023c04d87530b421e2c13386ad10e209e60eb877308ce094616b85d30d76) (ReplayFast.packedGroup 6 0x254c35c88ab00c200342d08750801b003404982b50091024e39d85a50a861d2c4a986b9115601861b3874e80931d3c2d2800d92a61ab443880610e8a0ed439c8567001a1ccc02482d705d20bc42e9873b0456093c13a80c10126133c1064093881e0a7436d4049801a1ccc1da87390ace254c356866300c21d1409c804908d211dc23d8747041a0fd40498a350951024e20683b70c960704049404992a61ab443980610e8a13b42ce822b0a5604041ea81ed0e8e28d42068152801b0124006873a80930ed439c89530d7222ac1f2400d876a1ce42b389530d5a21c4030873d049e0f3c1aa84a90932070c2958049001a09da1aac3cf076a1ce44a986ad10e20b5c279897502b606141aa43cf879e1d3c2a1874b15d6254a1e7c3b50a861d2c4a986b9115609e415a8195058e30c439b43b5908a221423d87470aca01843a28b1f08ee1d0c22982ef045619bc39f84590951026e034809a86ff12f425d81a1031a0c821adc5010c890d561ad8284864b1704232425183ba001209dc50b0ccd018626f813b0e9e168409d874f0ea216941288ae502761d3c12887370e7a1b54192871112a60dfc39c802b0e660a5c157873b0af6093c17a874b00c20c0c1aa437f84a21cdc14582ef06a90d6e23b8742864b094439b82af0e760a643fb8739049e04ec3a7857b02da254c356887105ea1d2c030873312ea0b5c1a142f58d5e1b0447986ad0ac6142425d8463079e161a128c13b0e9e254c35c88ab04a21cec19285a50b421d4417482f512d21ce450881390e650bd61e689530d7222ac388835b12c20b840c882f50e650c96128829b0e7509464a986b911561ab4439887102761d3c09883cd0e7a1b54124887f06b629242d2808f02da16843a886ab0e7209441dc873300021cfa128c251027100062b181c31362000209dc2c70e6e0ad439d837f04f2092425b83cd12a61ae4455835b04ba25e40c18733053a2a5c274832502750dfe15a837e86cf09e4611836686ff1d2c39d82c70e6e254c35c88ab184609e21b3c2c70e6d03ce35788f30d5a21cc35a8ad5151e09540de8189078613041bf8b7309ea14441b38696812b00dc04a80f2866f056c1ba4331803a295a104c331106e2afc41882090ede0cdc35c86af115623cc1da87a5033212f413286730a12027c4c943b5866220dc55f82090ede0cdc35788311562132a104c331106e02cc3d28abf106201ec381857500960a6c35c875104121f4a1cdc4031016129c188895080430a440104399894e128c23a8414868b0d143d2438b818a0dc604880e686631d7c51e807b096e15d435c88ab068a0cc402587508663027c19843458fbe1c0c3e982b5106d092e45588f304950cc6418826716120a6a170c247141a2fe216ac5b50a190b4e0bb8552839b056c541417d82da1a4c1a1817d03990b260e281bd0ead0b0e0c28374856f0b2c39741f9873607e2146c981071614c2138c3c501320f62129c45306e90036161800c8417082c1f642318416183a095c20b025508be117800c822f045c00642218416307a10fc523001908761058a2280b7082c02d421b843e00320d4c21b0019065e105852883270884006405580aa00320c3c20b05a9061628b800c82b71494006414383520032084c21d0019012e164800c806300c4551402b8ace070c2ba86ad10e22a4435c85fd0b8621cc331849901e6012c0f486b115ae00ac169837104ee2bbc084404b83862a440c981850b5218bc025827109ae032c198404b830a070c54881930b5208c40848277018e0e64121804a821308c4312862f049e135c19886a70b22050c17040f3838600dc2a380f314de17540c98371048609042d68ac907f5025604a89dc81fb16941da407580ea181c438828c816b2ffc1a2865681630adc383408b84ba062c0ce825f0af60a9415382050422022c2c380b10d9a10d422084d8811b095c08480910792023433583f2810b0a74037815b01ad0126071824f0d5a21c413b80c103c6061c25c816d081e01243d687368093103c22b80b5094e0f8c07e834f010a01220c3c24f04d61ab443889710d7222ac43f8673032e061c12944e184861a7a267c40308f60ff2161c59d08f60b24106c71101961d1a0f3c47b081605b416184a1001a10bc267857b049e070c4ba86150c32187c36085bb054a161c108820d03cd133e16b86908003091c000818704b9132e161800c8003091c12e8861032e0002003c1c316ea066434788ab0c3617f400389be897300543cc4007800e00ea031c063158d0ae622a82b883db07b41da802284a7094c058400184a600021f7c55f07dd127624e84b90e62168c16544b985de12e2140c811050112e61488b5a895f11d4250410f88ea10b4250815f021d11761db81df0e810b2e22e82c70e2e0b2c00689130e5612b60cf82b50a7a1c6a0eac4e503a905160e8814488bb117424ec2b518521c6a22ec7670a2a1d3438f876709de1154392845d0e2210bc368871d056a0b2c163871b001a1c5c588812909561caa246c7670b150d661ac840900c911ae308898688bf1fbc1ba445985de1664295808088a32204006443788f61672168c2d1001910ae28f800c8843104c3ed43ff8b4a1e8a1fccb7714d90f9e2258a6c87ab158c2694365876e0d92100c52d040213da1e9c445058a1d2a1e8c40b11810e1e22783868773))) (q (ReplayFast.packedGroup 6 0xb1c25c87910dc21e3c3c9879f01422474094406b81fa022c165806b04f20ad42b082cd001a145426482c709de160c05f875509721e44370878f0aea15f435686af10b20a1406c819501a903661638c0e81ab15d435788f3178e2dbc0798a8b027502fe07e808b059615845888319048901fe0ca8aba80d709e415a80fd01161584166800d0a2a132416386e705aa2b742ba86b90d5e22ac47982670eaa12e43c98be30f3d00a622f806b02da117c1668279056a1454264836d01fa022c06a840b00520edc354854f0a6a01c402d86d68053003416380bf01b200a43c68bf9058e0d9c3c640298ac20b1c01482c10f2500a60be86e10f2213bc2c181d70956093c16e879f062e081c33d86850d0619fc30e860106ba188c16980290342185c0b183a906a900a612782dd06ba188c16983170afa0864014861702c601fc1aac443070100a618b80ab0b5e04a4014844303fd0b4e18b857d0422142c0b181ff015600a42d74207862e093c2be856114aa18144de818d0422142c1ae86210cb617cc09e87f882fb02b44308849130d036616384ef0f321bd43eb87c70fce09243d882dd0956204c0888c230a16181c306861d10c629fc0b140bf8526036405f40d588be14541aa80fb0526035407e817d068605dc16982eb0a9e27840f040d5852605b41668515058e132407e83b70826081c06a80be86ab09e415a82c706aa1e345fc836789561c143db435581fa022c16382cd001a0ad413c85610b060d541b381d70f3615f41278025878200921b3c0ad17f2269a1aac515058e13243cc84ab10d6204a1a5c0a113750bf6115849b15b10b561db81df0dfd0a8e30e835c850b028420d40a78aea029c37541ff854a0a9c0ff82a2843b08740edcbf912c905c6024834281fb03f40ed852102e20a1441387830b350a160ed852101fa1d22122c6c90eb1076e07e848c82f7158c4e440fd8a66165c28a85330a9e1454247858a8163044c1c3404180820abc3ac82c70eda15ec26582c501fa1d8c36c85a10b4a022c0bd876501621d743fd876903b607b628485650aea1ae435785c311e61b042c3842f088e19bc0a8838b06fd076e38984fd016e23143d740b181fa1d8c163876d0b4a1684045817b0eca1594058857482f711ec0f6828481631ab4163876d0b42022c2d280b10eae0a2c1778aa90372076c1978b0481631ab433182c70eda168404585a5008203f43b184df065e202438984fd016e231434583671816000a020c2c70eda0abc3ac80fd0ec609143898355080610343b2875d00821d5c12785a1011602c42e48346808303f43b18355058e1db41228041068a0a2c0bd84ed092a0bf20bdc28b12122aa4201822b02f60d9c06f84db08fe0f7c413404186aa0a2c13582c70eda168402082ef1552076e0ed805e858b0b1400640fd858e132c16282af0eda00343ac82d501420d2c3b2834501fa16941a2876508f60ed43ae87570ace093c050857b088a1b643ad8b550aea1da435686af10e20b6c42c843915ba1bcc05284250a0a008c1e5c667080207144f443b588f60a2c1778aa90b3a08ec02f42d5858e1db42d284fd0e260b1c3b688c5068a0b1c3b682af0eb20b1400684cb079a1fdc3ab832506121d941e0824f0ace15ec22286d90eb60b5c2e980730be6042e2bd86210d8a0a94153858703fe042c08382d486cf0ef4377432588f6102c00184a109da0ef41d9832486ab1694163876c834b06944de43458b42022a19dc44b15050ace254808a851f2124584425d815a2c22106c2b30019081e2538b27000506b65d9813980960032045c08b027102ce22684ae811702cc3d2808b0ede010413586c30d7222ac4418a3c811708340b680b30f4a0a3c41b820d01c6010412387e30e1a06b4207840b1032208c29c800d0566119c3e982d7009621ac4188add130e1ab435c86af0c3a22ac360808a835b010405987a5053a0c2416b8207106213a412e860710e21acc0dc81ac84bb0a7405987a50082091c135825d10c2060c04781f501fe129411c814d0aae0bfa103c29d06120b5c05987a5051e20dc020824704d601ec3f1870d0676081c12e886100960a6c0c181a3031e023c00687d301fe2ecc04b857b018205342d986bb05fe1854438853f0c3e1ab438382a70be2042c1e5433b8166200c3d2428f808202cc3d28abf106221ac13c420d947a169441b827901660d12105c0450415082622b800c808301043b787bd01f604e2020c7bd00820d543e9404186ce02cc3d2833b041a078c13c8837051e082435c873111560a4c0b6887f0686023c32a80ff020a0364020817c86cf02cc3d2833b041a0d543e98279106e0a3c10486b90e6222ac207804b10fe2064056800c86ab083414d433b841a169413c883685c70b34006420d841a003405987a505661d82106c11304121cc41aa820d06762062106c16d052602cc106818705c60c22106c40f08aa083415883b915f50d5605987a50322169441b82b50a7a1f4a19dc0b30f4a01ec0568318841b02cc3d2845509920ad429385190cda1f4c1ba8979021e211c19d88230d5e1c1a0e0c7f5001904b6056843081672afc059876f1062132c163812c82cf103422e863082a7059c006413984121cc2049c62d0eb20a5c3c740618c5a06643394049853a0a643aa400d80921cec0068751056a172a024c5430e96) (q (ReplayFast.packedGroup 6 0x314046422984521382040c56f010109b62b384c282ab10ec0aa425786460caa06bc57f01ad094e209836483ab0bbc0ea424584aa1c8a119c0ad046503362b980cc8433104c3e541e784f226d20d6c0cb04d9064620783ea82ef027c420412788ee022a054c0a9012e199a090c121024e013c2dc4175876623920aac0a102ae049a03bc07716b10526060808f0e1d02be1bc837b097d01f6057840d095601f41ba414588f6022a0a0c07b0ac215942b3879f011620745f087b6826704cc01f8769058e309c3cf41338b46022c2e985fa8223027c171404b813e0e8a000c5a502620d141e684710d7222ac0008861118e2e72000c0011026091c2b3857512ca1ae40c888ab0359000612385670e021f7433787ed0aea309435686b900960a6c438887311560034133872b0002103c08084a7108a1f3c1de8070821f168c2d0800b105d03f61fd86450b5a081412b8a7681b70c5c4ce40d78a0617ba06ac655077a154a059c40908ea000a058c0b1001900ae00587f0802f044c1e6800b0fe202cc04580d50f82005c3c986c9015a1c7c015816d0649005e06a87c103c6159c06b871f014215d435686af10e2005a06bc00b0fe203543e0857b049e159c08983cd02da0c9401287e881ab002c3f8844505d21a443f4897d055e1e4a059c00b0ffd00ae22289a30fd1005e3ae80170fda0b1c3f885a50faa1bb442c80b3164216843f4808b15ba00ac0f3871e802f159c12787d50dda005c005843b11e20b442ba831f063a1ab4357872310b223cc20d827115e6199a00bc56702260f343ea86ed0fe215ec2d284450b42268c04587e908f613b411583250e3e15d435686b90d5e21c42e188590d8225fc5558aa10836134400b835a8167093c56e827906de12644ba87f10b4a022c29582d7164210dc3f440a78522036a03ec453064d00a6225825280431ec43d98bff0e31005e22085070b0d002e15a8017004203f404580b30596002c014844d058e0b34006856104f2244c20c80d900f9005e00582cd001a03f4045856101660b2c014844d058e00844898475085a029c1d2801702920ad4200832d01a9005e15a80a701ae13fc014844d004203f404580b30596002c166800d0ac20b1c13c8913021e05dc148801681ab03742ba86b90d6e22ac31f826702221e7c44f8792814f00a4226892d014e002c014844d004202cc1cc815108ea0b3400680fd0116158416582c704f2244c00b82bd058e03742ba86b90b860d3407340a7801600a4226802101660e641158475085a03f404582cb058e0b34006856104f2244c2a9874109fe008c00b8b611001005e06e85750d721abc45588f3002e1e641d18762802f005c4f38960802f2f4c3cf400b805211341db800b08ea0afa005c029089a0b1c01080fd011602cc16582cd001a03742b082791226160c005874d056a00b42ba86b91156170c13380170f221e7c25c87550f1e06542be80d4805b0edc0ef8552801713fc053800b076e02cc07e84eb09ba07540a2802c801703f404585610c82002a088c79910c21ec2005c029089a0b1c01082791226002c3cc881302221ec2005c14103c60edc19f8029089a0b1c01080fd011602cc16582cd001a037413c891302ea04cc00b85610196223c073815102aa128c23486a70cd6199430d88590bda23ac005803d072e171c16f8a7482eb00a422682c704f2244c0ba414180521134163802101660b2c166800d01ba09e448980e9028205d63cd87b310d620720a0c0cb02671e345f887b681eb203c06587b081bb028404f8798814f13fc07e808b0ac202cc1658021005211341638279122604cc06e868d08ba04344f380a681bb03f404580b3059600a4226891304f20b1c01084ff02660cfc166800d0ac211a415a80dd01ea007418685750d5a1ae43578663115623cc12e84bb0f361d54086831f07822a3c31a41338f322fc440940f581ea1e6c2b5863681eb067c3df81b481bb2a7c3e682490173279c4b240b3859a0034014844d058e03f4059840b01ba0ee401082791226106404580b9056a01f205cc2790172067c15a853d0c5902e6014844d01fa02cc20580211226022c409881d01720ad43e640b9878202b4124825f14b6181a059c029089a244c13c82c7004205b41dc80b3094211e425383bd059a00340388469067203f406e841901160ad403e80b910261fb43e6881d04920f0461287290ed20d5c0e981328173067c444835e80fb1e44370879f09721e3c3cd87930afa0f0418b8575098a1abc055809910b223cc56a85b3179626f4281863c804300a4226891300420ee420789d480430084014844d12260dac20182b915f50086014844d12260b1c07e808b0ac20b2c15a84c909fe09e405c840d04321e443cf878f0f261e6c2ba86ad0d721abc43888730b8623cc07a878d09760c4418d8963011e290c3aa8021136212f40ba832f0aea1ab443989b10cc609f40a080c500f90866014844d122603f40458561040f0ad416680d90019080e3e6881d01ea1eda05cc029089a0b1c16680b8821b04343cf41a5840a193a0b1c44d0b15057610182050ccd04ee47981a481af16c424640d58aea05ec35686af0a06216414280d4817f068437e406b82ba102c06b402981fa022c22f84ef0a2a0b340068561056a09e401482cb00d612ac05f80d99112099a05fc4c90e9a) (ReplayFast.packedGroup 6 0x9743d180bd0a560f5419680f501ba13ac1da828b06fd03d620984090e5e0d2c41040dd87122cf205ec049076e153a054c0b1076e00b400580490e9a158c2ba86b9115609743d1854f0a5601641da823b047a3052016c00b0e12012421780a9102e02f4080833d0ac202c4067802d0fe1033e09d88da817b002c0548817096e1f843848049085e02f42b083450fe20c9c18b85750d5e216447983d707ba0f0c1e280bf0c1502f600580a9102e012421783450fe20c5c161821f104102a600584530896203203ac293068501261b5800f0b42012422584270016205c03a816d090502562d0800e80eb003c2d082ff0016003c2b0842f003202f43d140498896003c27f842f001601d42d08019064e012456e40758896003c00581b7001e002c2f283b705fe003c27f842f014201d41c585510b42002c3b68709076e0cfc2b081df09ce15d441783670d5a1ae4357817b016621cc2e18859159e06240a880ed07b207941874075801e168417f84290ac2002c1d187a300ea08f411b83691156292c15687d080eb003c21785a100160bfc05083b7045602cc1b2400f812a0b0400780a9084e094c17f844b00160e8c1db84ff085e02241b780b3019e203c25c86f5102e1ec43928b11181a03d45ef814700e9033e21780cf0e1220843dd87a30e5e00261e080091725033e21781310f36033c38b40a9812a15140f5800e812b06cc1b5408984560b4c107400f871a0224289837503660224289838d001614ac1d181010092003c04a83e709710256289838d06ea158c213844b05fe0dbc3d884990ec615d435c88ab10c22c4414e83a9068501265c181d10f45003e08082c1074614ac04481170a260e3427f83750ac6261c356887317921abc3608859079a10bc20c82ff046609c421c86e11476161c047800f01ba0c4c2bd85770e2e020426a878f0cce1e6c49081bd059201240354089871a13fc217800b079e0c9c0448813012a13e41d1810106ea1e7c4c382ff04661aba04ac089079e204c3f6800b085e13fc193821f103a15942ba86ad0cc602545bd84690115025609881d90f3d022600583cf012a061427780a90616087c3f485650aea1abc36086ad085e1f9c16189a309fe0c9c2db8663063a003c10f87e907821bb43ea818d011611a41f880890cce15e42c34095871a0254185c3cf01521f9c005842f09fe0c9c1d1811782621e4a054c00b085e13fc1e7832709fe10bc1bd85750d721abc45588f30d820c2c4028317062a12e437a84bd033e063c08b8419084e0bfc1b787b10b0e21842bb80a886f7155403d84b906f30c5c58543278fe220bc40b831716661abc2ba855516150b0e2b283c111a215d2139c14504fd087e0a2808a841f12441bd822a83a310bc22582ff102e02b4235409583660dd2010c5630aea1ab4357887110b200840e188f504e5011e27f804680fb01f4225838d07da0b0a00cc095003104965e3882e812b132c1c6800b058a0de450e83970a26138a00cc5a10016076412c80190972112c10480950ad20e3427f872f0e121f845c1882f0fe22a943b6821f02f615d400984ef031a1ab435c86af055e18742f588f30fa212ec2be83150b7204945c782dd1559049614b8183085e02ec0e8808f05ae04941078294812b13fc2d08b83008f20bc5e3821e803307641d1800b07f610ac0238569085e15d42d086ad0d721abc39787090fc22e0c3f8887110e6170c2fe885905fe2e4405089a30eda00dc04a8327154203a43dd80190516251c5354047852e011a1fdc1d90ad213fc00585a107e720bc5f987f087db002c1f5c4fb032d07661e7838d00160b1450e837303b2132a1f2c29906850f3e27d838d09c50e8e1c684f900160e8c26543b58eda12643dd43a980160b341cc8165077a086c24443a38a86065a0d7c181035d06ce213808a808f13a40d98046872f002c1628397081e28721ccc2d505a601c21cbc2c5118228721c5c4eb0b1d011e2a881fb077a011a1c3c2bd0d490746184805f02de057c0e886690ef90dfe165830900be12441bdc2c105dd076656e8196810705b400582cb0caa0bb41de8003084e0bdc041812f143a103c0b682cb0caa0bb41de800305ee08644cd89770046076432643798016150c110436f85960bca1b5c38d16710d9e2d08365934620821b1c5a1105d0d7e3d5878d0f621edc49e871886bb142c21e8051062a17621adc19f015a247c4cc4359857a154a1aac403028a0ff21a6c101068b077c2de424b8d72092c357427d84fa0bc219cc52b05dd0c9e01b8ad31319074e0a683fc81df060c0fa81d301dd003600682ff094505d627583b700e20c9c021817506b10c9e27581750a610c960c2854e86470b04178431b8a5602040804319858201c20c3c1010a95044e089846082cb044c0c3405b8226016a02bc11300ad00360b2800c861b116c00642ff889e0032097c12f001905860b0800c80a7014c00642f98b1a0bfa02cc58d00b10bde2c684868117165c04542f38b36022a178c59901150bbe2ce808a85d311fc04542df85f2022a16ac2f301150b4e178808a85a3120404542cd85d2022a165c2ef01150b0629d808a857f14cc04541018202022a15cc595011509f617b808a84f70c0413d403b833200ea0d6ca330c69028e1b180a2826f15e420f41198a12046209ac5730359031609b8134811b)))) (q (q (ReplayFast.packedGroup 6 0x1c040a98133041202e433787ed041a1f342ba89f30d5a1ae40ce818b0c3a22ac12686cd014602d434d802302820536139881c82830d1c197852f0d0d02d615e80b48173010c3cf8247017104ce021879f0e56091c03d881311122922069c0850382034a095c39905e1034e40987b701a60214021879f007220bc09c808f10c2211c357867500021da414e8987041a08c415e81cf110e0e62069c81300861e7c3db8039105e04e42d280010ed20a74106823105aa0e6416983b100d60382042c0390b4a20ba01cc0430f3e01ec01c82070e5500e6021808500721e7c07d829d056a2fe413c858901a6204c290820b0652201a069c04305c61e7c005807b01a5044e0e28b72810b010c3cf808513ce0ad429e87cc810b2a6401cc0430f3e0ad413c87cd049200e461287688073010c3cf82b505c601ec01c80d90e5500e6021879f02260ad43e6824902560b8c13c84c906da03ec14e87b709be00e440e8407041625cc4b286b9030622ac430808f010a04cc25281f300e20efc1b0403981c6078c021836d0f3e01ec3ee87010b4615d44b282bf0d721adc0c1819d0316153c455863f01ee0e9443087ed077e025c19780730b5200e41a4411382560dcc1b6858b05c6044c005412b82560dd40a0881b10250506021879f05c602b403d858b085e1962095c16305c62ddc409843b008607dc3cf404380860b1c41740b18162129a04dc4110135010e2d080430e560abc3e682990fba1c040c387b7049e05043b4814d05ae0e64039816909960b142d283bd140604ac207881307a6016c0858391116a261c1ac414d80861cac14c814c830f010c3958299059605362d283428283010c39582af0f9a0a640a087dd0e02093c04e85a5099605b4162834305ae0e6403983bd0a9e0124253840f0aea204c45a83d30215010e2d08042812b128c024854e80871694021814d060a0b5c14b876905161edc16683990f9a093c1a3881d028a02741de84a3012a153a0a6c04305161edc14b87690b420296178809d8a561264080404389960abc16285a503a6010c0a684ff013a061c05285a10202087a0c3c3b704ae1a0424c409d8f9a159c04e89a5103a032c3e6824f04d6080c13b81c30699027640e80cb0ace1f7438087ed0aea00dc35c809d0b86281a0a6c7cd0ace15ec3ee8701029a1fb42d080370aea1ae435785c30d82161c21784451026061c40e80cb140e02720c3c403028a1e1c57d414d849e053424c81c30b4214ac4618567019615d443c8276829b0edc2bd825708ba077c40e8b51102616843378049030d010e3b485a500860af42d080b5820215441de814c8087074c2d282c5055e132c052838b09d61d3400284f9124606ac02181f50476017c02c8398814b1f34127856704d61fb401189870d5a21c433180a5102602d440e8203019626cc19782d707ea1a1c2348338816b168413940a58fda261c35786c110b21ab443880230f9a093c2b3857b0b061f743808363088a028405a80a505b60a142c38425103a14140a283ca83a71edc2d081d283b30544181828701d5074e16582830b4a038c1b7814505d2037a0e8c78d0e2e032c42741bf85ae0e6416682cb077a1e3c3c684a3094e093c0a2840f0f360d1c38b41b385e20e641dd854e83131c6c29e8716829b0e6415940c7806e030c06380cb03d208945ee81be828f0e9c1ae412f8cce16e42c082a6822f0b643248b31051100c635c85fd0b861ab4438819512fe091401882cf0c8e2cc432440ff828a0bca07ac2bf05e1037601b8575121e24c2068c2cb05e1033e1658308817b26c4068408381f60a443978a4b0a6e25143e8406d806e2654543401f8a8601b4423801e80ff215c13d406d80161abc07d89730f75007e005882f00921d343f8842f10b2007c207840b102e0cd4410401f801620bc07d87bb02da0a7418480490e9a007c03682e7029a01fc3e880ff0996093c047825f0f45007e0b6829d0612007c0a781d2803f03ec0b6829d061201243a6801f091e0ef4038823d0a9a2e5415e401f868605b400580490006154c2a781450a5608f403882f9053604ac1da802d003e20ba036c16d0612002c05883b300da020c3dd40b18092000c2a7842705ee0ae2036c26b02da0ef403680e1165101b6024816d06120ef4038823d0a9a002c11a83b3104210bc27480b103ce132c02b87a300da064a058c82f0fe21594384886b0f46230416280cf102d01fe0b6802d053a0c2400580fb0f7601243a687f1096e053c16a82e7029a1f4407f824f0afa023c09781651182001440b83fd03ba036c410402d80fe12dc024802d0162078405e829301aa0d0a05ec4b703c2002c0248a2b076902c619f80dc80ff002c058800b0e5e00b42b1876d096e01243f881e100fe15d440b86b908a6112c10480bd11562a9402587a305160bf406a8308817b002c397802d0ac61db40ca87bb076a14ac05e87f10aea243c2a340dd80161fc4058c0a9102e114c2258aa500162a9a054c00b005a158c21783cd01520db41b98a1d0162104c20485750e5e208435783c110b22e4c16287a28163002c1e680a906da0dcc50e83b7005a12dc02480f501ba0cb43a680b10c0e21cc574854e81eb13ac2b188890163002c3b682c50f4625e410687d081530f341db802d0016158c25b842f016202a42ba86ad0d721abc43988ab10b2) (q (ReplayFast.packedGroup 6 0x14e1cc816f00e6005c16582cd05ae00042348145024e0ae450d830100a602140b280b5077a0e2c2a781010216026c064887b0f562d141978013011a1ea437281e3096a12cc0c0817314ca07cc2d385a906ee009c32885f7075a1e740e4409b8f661f6437c87c90fd2093c009809b038d042e28480730e3a1b4438c871b0e4e1c7c2bd824f065e2d2409b85cf07de0f2434e84b303020dd40f98377004e042c0d086670b52081432982a5075a18ec310410b82320694530410194060e4402d40cd82de0332042c2b9024e0212067c16f082a0ef405840cd881e0082042c399077a0212029c399002e051415c82d500020b1409c8053019a0824284839902de02d40df819f02f50336071816f077a0e2c20a80b080a70e6400b813905aa0b1415c814502de0b2c00083bd0716153c058800f00a6103c0df86f10e31014e09c84151406014c1f5409b8af61854457861f02160a9422381308097203c5a987e8805f0b041c54021853a2da200bc001002e0084025836f0eda00bc3dd404b8136005c010876d00021f8438480e308d20ba40a288210aca15d435c88ab014a1eec165804b0fa225e43d1828b1645012e01080010136005c3b687e108d20514410802d0e1202943dd82cb0aca15d435c88ab024e0ba40ca827d055e00e415982bf06361e8c038812512162a943f8804b00a613fc1888392814b15942ba86af11e62bcc3568663032a032c066813507ea0fc40dd81c3078e290c26081b10c9e0cca04dc02109961e8c03d8017027215d435c88ab149608ba017c2f30ace1f8416b82cd07321f44039824f0aea0d1c35686af104221c4479864704ea066c5b780c106aa205a010c00100421424017804117e21d52017c021000200bc2848bc7056500be284839902de00bc5e383bd02020252017c2cb028a286c51c4021802e038c010809b014a0bbc160822b06de00ba052c2d7059a0b2c1cc87590eae05bc1de824f0946000c04a80490202154c0f0834708121d9204dc001028a1d942b2809b02720294184829b0996024c3cb8754814b049c11584970582153c19281cc8137049c1cc82b9077a11441928a8280c310243ed4021802e00841b78017004200040b48139099605146178127053615d435c86af11562164030879b17fe12e406882bf063629b43c9840d01c1008601082f301c6049c017822b092e0294160854f064a056c5324063864a0cda017c30909960a7a010c00101c60b5c1cc816f013604e401783bd00c6025400184a3020210bc024814d0aa612e40f080a108120082031c3bd024e0ae4228832514c900be1cc816f00e60b34017809d077a0252017c56705ae15d435686b910e2198c2fe8baf005e093c2bd8aab12fe018c5578a850c8d026e166819903b500be23481450f92032c41d4017802e026c0678017000200bc38c82cb021e1c5c14581690611043e0878712805f005c0b6802f0eae01d61658966805f033c00b8001005e043c03a83e50f19043e0ca85aa805f000406781950a12005c165814104b20b14017840f082612e408787aa82830b2c5f7878c819f005c067814081370adc04d87ba82831d5c04d8712819f005c067814082d308ac0b1c2c101a1050600084cb0e2e066414d8188819f000426580cf028201d43c64141833205020a6c2bf0df505060b6830905360a4c0ed40cf859a0b2c3d389ed0f19005e0008017019e0adc0a08343053221ac3d14141819e0adc3b6801700020e64016809d005e0ef41dc840f0a9e1fc440b84ff04d904c610281fe819f005c00080cf00821bc43aa40cf8002005c2b38a38802f000400b80cf0ed903d607f8820819f132c50287a2802f132c00b80cf0e2605b4207802f01c203d417784a1057e0cea07ac0e1024e03d454140e188a60e52017c16d05aa00bc1cc40cf8002050405240178272005c3b182270ea9005e09c8001029a005c0b6822b0e4a1c5c16084c705de0514393401784d6159c184829b053e005c44480e0802f159c00b878f049e15ec04e82ef028a00943cd40178262028c0678016829b00040a0c39902de28140a0402f877a00bc0a280b0828302741de8451064a02540938a6c81c3220c3cc409b859601d2033c16d081e1eb4033809b07a2038201dcacd007504ce07087fc805f05ac017410f888a2d542ac810e8257002c3d1410f8a120de2042c3250109034e15f848f0649033e2098630816715940bd8a8f0359028e0cc83a0810b11441ba403985be0c8a000c085021e000401c80438522033c1658291139e08aa01cc00100721edc0518043016a1d341c583b7009213e41608197045605d417484a281470004021874d07160edc024818502b60b0439683750456049c059866f0d19010e00080b500861e7c05180d310c2211c357802302fa1c1c0a6881281a7000405180430f3e023c04f80ad0e56204c14e88c7081e0c2425283988003028c021879f00f61da400082cb01a601d439588890095034e00082cb00ea1cac05180430f3e01ec05cc57501171ae4455829b04cd00063db80430f3e028c04580010e55022e03d817680031edc3b48039105e010c3cf80011026231c207809d0116129c1de812a811701242a7848f0115028e0878085014602e40a982cb13c902e609c80430f3e1da4613820d0f99028e08787b701a60214021879f0e56091c09c807b0fba) (ReplayFast.packedGroup 6 0xe42758793002601340c6811280a3055c21d8b5d18420284473828501da0c7c0d8803c8053000400382e30086072c0008003000e0b8c02186e10f221c5c2b185750d5e23cc25d84bd031a068435688710f1a2aac025879905620c4435c85c30d6a1d540ab80510f26051c026858900520d42026c24f0d7217ac356861d0f221b845bb858b14da10bc27787950b7204bc091804d022d014627580390b120d441f486bf011e10145b5879a807315345bb803880971abc42c86b90bd61ab430e88b502ae10ec0aa80a1063a0a1409089c5009a080407e40438ac612b404f828f0ae900e615f8a6c804315d435c88ab02220992003c0010006001c010803900a2158c02185a50e121f8416282af0fa2018c02281c30bfe012c127857510420fdc35684070739014601c8003175203ec00080390042001c00182c5055e010c2d287090fc21eec3e8804b002a02dc0bf85a50d41010e2d287f080730b1c010c0070006000401083ff008606542b185a50fe211c448586ad0d7221cc45585fd165625e43dd87d100720832021cba907fe03ec4358b848043001c000802103c6078402180630f1a2f1c04e84ff0a99010e0318041856a0872010c5830002001c00182e3008601043aa829d0dc21e440eb80fb0f1a012c3cc805100c20ac402d805301f60e641698303007e008411681f907be0bea028c2b1000e101c4ea88dc8097093c2b1843b062e04ec02886890c72012c28585030252026405580bf0cce057452a81c502f10106000886b0082018c3ab40418002000c00382e30086010443580fb0f620ac403284ff16ee2e1a032c0fb056a2fe40008003000e0b8c021804110d61ec40cf84bd0d0a22ac131808f00c30a7407d805305aa0e64181803f0d79014e44e862906320bc2021c75d0f2621ac0214041833e10ec1ad855d11f5001e003800300020b1402082c7055e012403180458f76014c3d34041808a01040034053887e179a003c05301c6019403180068073018401c8164800f000419f80070f1a012604e819502f613fc0d94007800206542b18003002e001c3728048800f000444180070c0e21cc1984065808a018c3aa800110d61d5a031c16300c30a4c165865f0611001e0cf82471106001c37b86070c1a219443885bb0a061b7c4b6813f0451014e0b080750006000417183ff05c21c12022c045053a03ec27581f912460b0425a854c80a30f0c09e85811501012e18b843b137a2c2c33d86850d0619fc2ac83c3078a187430085bf133202ac028815d05560a940258115020e069c0c6821500ee03f2028c051074e0e02025c217022a0aaa01ec5c70ce200f42398079091501261258574808703ec3d540298006008c01482d110022742014c41715f5005e056843b171211c2007c037018e03aa001c00b002e010c00187bb0052003c1a1872f01ea159c065804905de0c24160822a809311a41848151092212542ba86ad0d72198c2e1894101ce2c7440b400f8002005c00187bb0ace0b5c16683990fa2093c00780490996012c0a280530e5e15d435686af10e2216413a80c101860d5440b828500c20156397881701421f8438480010fe20fcc05f885e80a7132c0b787bb0ace1c24000803f0816108413d84a100ce1fc430a842f0276205a025c3990996003c3dd82cd0fa2093c0b782d710420d1c15b802100960ef40b7848909460e3c02d404b89960e640b782b9092604042a740498002005c0018029001e0e6416a82d3059a0b5c3dd85670f4600bc01a80d90e5d00d6205806b0292040a017c16f0f7620845ef82b7026603343f88035102d003e3dd82c5001d00a600187bb0002005c14b87a310d6000400b80030f760a5c14e872f001e1e8c2b380b8801f1e8c4358138801b1f7c3e84003802e010c0018017000202d4006800f00be0d0c18482c1005e054c04482ef028a125424b854f09fe00a411882ef08d200042b185750d5a1abc42c88f309760c44024804b17fe0f8400a404b8d5e23cc25d83110f9215ec1f0804a80931c6c2bd80488053153c177812700c5003e00080170006003c2848297001a02d42b181650aea05ec35686af033e23cc36087910f1e1e3425d857b049e1c2c2c382f506fa107422482f10a56035a007c3070272000400681e3012615ec07f80b50ac615d435c88ab02720a7414b802905de014c3a683b7001e128a014c0b50ac600042ba86b911561ab414b829d03c604e4049846900520b04017804904ce1e4c3cd832f03a1012643986630e4e1c6438f84b1065e26c413783f480530ba405a8065053a0a5c03883bd00520124029840d0519014e02982670f260c6c3cd40538e4e0c6c38f40498a9e154410d81f1010d00a61de8127094e0124069855303e20e7c02a8374801b02d4157820d00520a6c02f8343058200341774029841a0abc14e829b016a0bcc006c50902f6067c38b878d0dc2158c2ba86ad0cc611a40a2879b01962a740e883f109720cbc2ac81ed0f25000e0008017059a0e640b780530006142405a83bd0ac6128c217814b1355000e0068053073205bc00b82d505a60b2c16682d7000202d41de80950ac6000c25182bf00921d340118301099600a4042840b06be15d435688710136093c42e409b8c5a1e3a042c0cf02de00fc5018109035e07ca006c053073205bc1de80950946003415f830d06e9))) (q (ReplayFast.packedGroup 6 0x1eec06084ff051603541414013800e002c006876d0002004400185610aea1abc4798af3159e216435681950fc21c24004817b0a160abc16287d10afa03cc1428a8b0ccd00360048251000e002c00180090036005401087f100220abc16287d101c61f8438480010046004c00687bb004a00640af822b01be23e200cc009000e0a5c162800b00060c2432a82ed05d60ef4058802705ee128c00c845307be035402d81ef0175009e0018373044201642a740258016100c13f80a708ea05bc35080e109662a92006c57d0ac2093c16e8575068e1ab4438861d001a24cc5f382a70846030c5df4021800e002c00183b707161d3403e840d044213e4337849f04b6057c40582f68037001c0048003052e0abc00582c50fa2004400d8021004a1eec5a18386804b00043f883170142000c2b085750cfa0fcc35682110545008614b82af076e11741c5874d09ba0c241d183570946053c17c401b800e000c0048297058a0044050800b055e1f442be81e30fc21c242b0800100421eec01287f10026009c05386551042017c19780db07b6088c04682550035009e000831700e601a40b783bd00be0b5c01484bb004e140c23481fd025100a600180010cf61a0c30e85bf0dc615745b140278002000c2be85610976130427f850b0a060634108854f0b7214ac1d78294804b0a5c16280a10e9a13ac0ea84ff00be0c2403788f911ee054433c80c1004e060c39080e4804300041e680030afa038c0058561049e0b742ba83470d5a208436582db08c60f0c02a83b7071602a4204852b0a3a127a008c0070012000415b816d0532004400a840f016e03840828021005a0ee41948190804302dc3e24011800e002c00482b70002004401683b900021fc418b876d032a000c2b0890a8023000c00582af0fa215f42b080010022002c15787d101f61eec1278021004a2082010c01f0772008c00587f1062e0abc3e880fb0f76093c12c81e302e20a640b6840b094e12841d283bd08fa01c4010867b0d0621c431f807e804308e418b84c1030603c413440178b42000a008c1dd0d4100362be8a888013000c003800900160aa2004c0030b4200340048007056e00044018260801b000c2d08007001200040068001005a05b4005876d07721fc40518817081e1332006c0fb053a002c3dd816506860b5c173855705ca00d401740098006168400482bb0f45002600185a10002001c005820d0019001e2d18003800616940048007099500260038001006200243d18199053614f43e84009806200a43d180070012022c01884710f4500260038009006200a400080030e5e00443b6872f002e0a7415e802101dd005e3d1876d0e5e0a740c781a3030603ec3dd824700f61f8438480f70fe225cc35686b910e221cc4558861011e025c2d485dd002e06e405e4017853a07cc01f83990612197c07c82c1047e06a42a783bf07060e141f1401180621e8c003876d01f61eec14d87d10c1219ca004c003000200a401887a3102e00cc3978017000601ec000876d00121eec1b488ab0b86020a004c7e10e1210ec1238b010012055c056807b0aea23c40da86b90d5e1adc18b818f1156170c42c8677002203b4447812d007900ce3d18033002f066400b40338f461db414e876d087602b403d857511e21abc18b89b90fe2060c07b4031800e09e200ec0ad137e30ac5be86070c1a007443885bb10c600ea014c0070271008616a82b2800f137c0018001000e008401480330b4a0b14384872f0fc2010c0ab85630aea1ae42e18af50d5e21642fe8bc70a06142c356819512160a84242804100620114165828b050601b40608371064100c61278030806700040148021000e000c2d2876d00721eec0198043855e1f4201cc2970b4a0172019c2c50ac6275c2d2876d052e1f84384815704d615d435c86af0b8617ac479804b002a00cc27f850b0a0600e43f88013008610bc21980490982063410980bf0b72024408f40498e120c441f4808f01ce1a8406181730c9d010e00985030a16158c2ba86b90bd6055c3f580130ac615d435b86770d7217ac2e186ad1216044c02140338ac615d435b86770d5e23cc35c85eb0b861ab443886b5052e16943f0870902ae05ec25d8183031a0684188804f0fe2051c021842f07d2023c07380ed018600cc029404390e2055c3ca80430b5a14ac024807307560e64026404f89d607ec0138b4b01d9012e2b185750d5a21c455586b70cee1abc42c86b90bd6170c21d80a102aa01441ee804f02f60634025405d85962d02029c5ad009101364cb82ee8093093c32481c6808721cc30e824f0ae2035c26a84d3025e0d0413780ea807313ac2a68553058207e40138353069e2c5c0764029858e00860038003000200841ff85630b4a1cbc2ba86b91156308c3e88261041900862b18001000e000c01481e3032a008437087910e2e15d4086890b0d5a1ae435784ff0a16140c43985c30bfa216415d815715ea00e43c680d10a560afc26a81bd00821e6415883f8808310ec050827100b900e60ca8b2b00921e4a010c0070002008424e8040804306542b180208053000400382e300861d542b185750d5a21cc01482cb0522034429582808053000c003800105c6010c38b878d0052072c28584ff0ac615d435b86770d5e216435c85c30d5a21c43aa81570f222aac02887990562) (q (ReplayFast.packedGroup 4 0x2b4420800e80270ee4015401181f609e43b6400f84f21eea004c0030b42002400284cb0019002600185a10012000423886b9115606640028673045d003613c87a28013000c2d0800b000a1db4004840f02da0a7400f813901c2128418484a7029e0ef40388239046a015c350814303ea15240c9400980161cbc005800509961e8c00185610536036409c4005802e000c2b08001000e0024005801101c60034016876d032a004c00a800502ce1fc42ba80370d721adc2e185fd0c7e07a40dc800f0f760a2c0ec839b14cd003e00080030ac215d435788f315e61adc31f86b90bfa170c356866310e203741218241006e06543f08709001e031c0a880e90736208406280a50b8a0564236846f023604740d88315015e175a002c009000e000c00980150002002c006876d032a00b42b080050fe207840bd890b09fe0c442a6880b0a56020441040058012001c009801500220034005876d000200b41db840d0cde127c11580190f760a2c17586d300090066234800100161f843848499014a14ac410854f08ea011a009c001000e002c006876d032a000c2b085750d5e23cc0098a550fe1004e00980110002001c005800d0eda000c2b085750d5e2b3c47986ad0cc6065401687e10e12002419f83b704ae077c2f0882108d20f040528a9d0166) (ReplayFast.packedGroup 2 0x150c0038001000a04e2000c0030002002400581b68003000400284ca8003005c0028001056e04ac364822e8003001426580030b420004006812b015a0664007885f085e00ac4be801100161eec10c88208023038c0048001003a002c1958820801f0004056819910be004a006c0030ac200142d0800d0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  intro h28 h44 h52 h58 h60 h64 h66 h73 h88 h94 h96 h113 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4121,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1027,(R (R Z2222 u105 105) u123 123),Z3534⟩,⟨(R u71 Z364 71),(R (R Z1389 u89 89) u123 123),Z2420,Z3780⟩,⟨Z596,(R u96 (R u94 Z1633 94) 96),Z2758,Z3927⟩,⟨(R u113 (R u65 Z853 65) 113),Z1931,(R u57 Z3124 57),Z4009⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4145,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1125 u88 88),(R u37 Z2287 37),Z3593⟩,⟨Z453,Z1447,(R Z2484 u128 128),Z3830⟩,⟨(R Z675 u30 30),Z1734,(R u120 Z2793 120),Z3949⟩,⟨Z883,(R u101 (R u71 Z1999 71) 101),(R u64 (R u60 Z3265 60) 64),Z4029⟩⟩,⟨⟨Z185,Z1183,Z2346,Z3663⟩,⟨Z493,(R u94 Z1536 94),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3874⟩,⟨(R u7 Z723 7),Z1822,Z2850,Z3969⟩,⟨Z924,(R u57 Z2067 57),Z3338,Z4053⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1312 u28 28) u58 58),Z2377,Z3715⟩,⟨(R Z545 u73 73),(R Z1577 u32 32),(R u120 Z2679 120),Z3903⟩,⟨(R u96 Z796 96),(R u37 Z1880 37),(R u60 (R u57 Z3000 57) 60),Z3989⟩,⟨Z969,(R (R Z2164 u105 105) u122 122),Z3433,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4129,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1075 u69 69),Z2254,Z3564⟩,⟨(R u1 Z389 1),(R (R Z1393 u89 89) u123 123),Z2435,Z3786⟩,⟨Z605,(R (R u96 (R Z1657 u88 88) 96) u128 128),Z2771,Z3935⟩,⟨Z868,(R u101 Z1936 101),(R u94 Z3204 94),Z4015⟩⟩,⟨⟨⟨Z154,Z4151,Z154,Z154⟩,(R u7 Z1139 7),(R u101 Z2311 101),Z3610⟩,⟨Z457,(R Z1471 u30 30),(R u121 (R u113 Z2516 113) 121),Z3840⟩,⟨(R u94 Z690 94),(R (R Z1761 u66 66) u97 97),Z2804,Z3953⟩,⟨Z891,Z2024,Z3319,Z4036⟩⟩,⟨⟨(R Z190 u66 66),(R u57 Z1242 57),Z2351,Z3670⟩,⟨Z500,(R u96 (R u94 Z1540 94) 96),Z2580,Z3879⟩,⟨(R u71 Z742 71),(R (R Z1843 u44 44) u52 52),(R u120 Z2897 120),Z3973⟩,⟨Z938,(R u57 Z2080 57),Z3353,Z4057⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1338 u89 89) u122 122),Z2382,Z3722⟩,⟨(R (R Z570 u28 28) u44 44),(R u96 Z1583 96),(R u120 Z2686 120),Z3907⟩,⟨(R u96 Z801 96),(R u101 Z1889 101),(R u57 Z3010 57),Z3993⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z2168 u105 105) u122 122),Z3445,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4133,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1083,Z2264,Z3570⟩,⟨Z441,(R u96 Z1425 96),Z2465,Z3801⟩,⟨(R (R Z651 u69 69) u73 73),Z1712,(R Z2777 u56 56),Z3939⟩,⟨Z875,(R u101 Z1941 101),Z3231,Z4020⟩⟩,⟨⟨⟨Z158,Z4157,Z158,Z158⟩,(R u7 Z1149 7),Z2330,Z3645⟩,⟨Z462,(R u96 (R u94 Z1528 94) 96),(R u121 (R u113 Z2529 113) 121),Z3860⟩,⟨(R u94 Z698 94),Z1787,(R u120 Z2833 120),Z3959⟩,⟨Z901,(R u120 Z2049 120),Z3324,Z4041⟩⟩,⟨⟨Z267,(R u57 Z1250 57),Z2361,Z3689⟩,⟨Z515,(R u94 Z1544 94),Z2594,Z3895⟩,⟨Z758,Z1860,(R (R u120 (R Z2910 u88 88) 120) u128 128),Z3979⟩,⟨Z948,Z2124,Z3386,Z4063⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1362 u28 28),Z2406,Z3752⟩,⟨Z574,(R u96 Z1588 96),(R u37 Z2703 37),Z3919⟩,⟨Z806,(R u101 Z1896 101),(R u57 Z3014 57),Z3999⟩,⟨Z1016,(R Z2193 u44 44),Z3479,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4139,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1102 u30 30),Z2276,Z3577⟩,⟨Z447,(R u96 Z1432 96),Z2472,Z3820⟩,⟨Z661,Z1727,Z2784,Z3943⟩,⟨Z879,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4025⟩⟩,⟨⟨Z162,(R u71 Z1172 71),Z2339,Z3653⟩,⟨(R (R Z487 u66 66) u73 73),(R u94 Z1532 94),Z2560,Z3864⟩,⟨(R u7 Z714 7),(R Z1813 u97 97),(R u120 Z2839 120),Z3963⟩,⟨Z917,Z2055,Z3333,Z4045⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1288,Z2369,Z3708⟩,⟨Z529,Z1564,(R Z2619 u52 52),Z3899⟩,⟨(R Z782 u32 32),Z1870,(R u57 Z2924 57),Z3983⟩,⟨Z958,(R (R Z2140 u44 44) u58 58),Z3410,Z4087⟩⟩,⟨⟨(R u7 Z341 7),(R Z1366 u28 28),Z2412,Z3763⟩,⟨Z590,Z1594,(R u101 Z2729 101),Z3923⟩,⟨(R Z833 u49 49),(R u37 Z1906 37),(R u57 Z3111 57),Z4005⟩,⟨(R Z1021 u88 88),(R (R Z2217 u105 105) u123 123),Z3505,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1028,Z2250,Z3546⟩,⟨(R u71 Z365 71),(R (R Z1390 u89 89) u123 123),Z2424,Z3782⟩,⟨Z597,(R u96 (R u94 Z1635 94) 96),Z2760,Z3928⟩,⟨Z864,(R u101 Z1932 101),Z3158,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4146,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1129,(R u37 Z2294 37),Z3596⟩,⟨Z454,(R Z1468 u30 30),(R Z2485 u128 128),Z3833⟩,⟨(R Z676 u30 30),Z1749,(R u120 Z2794 120),Z3950⟩,⟨Z884,(R u101 (R u71 Z2000 71) 101),(R u64 (R u60 Z3270 60) 64),Z4032⟩⟩,⟨⟨Z186,Z1194,Z2347,Z3665⟩,⟨Z496,(R u96 (R u94 Z1537 94) 96),(R (R Z2567 u52 52) u58 58),Z3875⟩,⟨(R u7 Z725 7),Z1831,Z2858,Z3970⟩,⟨Z926,(R u57 Z2070 57),Z3339,Z4054⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1313 u30 30) u58 58),Z2378,Z3716⟩,⟨Z546,(R u96 Z1580 96),(R u120 Z2680 120),Z3904⟩,⟨Z797,(R u37 Z1883 37),(R u60 (R u57 Z3001 57) 60),Z3990⟩,⟨Z970,(R Z2165 u105 105),Z3436,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4130,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,Z2256,Z3566⟩,⟨(R u1 Z392 1),(R u96 Z1421 96),(R Z2457 u44 44),Z3789⟩,⟨Z609,(R u37 (R u1 Z1666 1) 37),Z2772,Z3936⟩,⟨Z869,(R u101 Z1937 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4016⟩⟩,⟨⟨⟨Z155,Z4152,Z155,Z155⟩,(R u7 Z1141 7),(R u101 Z2317 101),Z3620⟩,⟨Z458,(R Z1472 u30 30),(R u121 (R u113 Z2519 113) 121),Z3854⟩,⟨(R u94 Z695 94),(R (R Z1763 u66 66) u97 97),Z2806,Z3954⟩,⟨Z892,Z2029,Z3321,Z4038⟩⟩,⟨⟨(R Z191 u66 66),(R u57 Z1244 57),Z2356,Z3672⟩,⟨Z503,(R u96 (R u94 Z1541 94) 96),Z2583,Z3880⟩,⟨(R u71 Z746 71),(R (R Z1844 u44 44) u52 52),(R (R u120 Z2906 120) u128 128),Z3974⟩,⟨Z940,Z2086,Z3382,Z4058⟩⟩,⟨⟨(R u71 Z327 71),Z1341,Z2383,Z3724⟩,⟨(R (R Z571 u28 28) u44 44),(R u96 Z1584 96),(R u120 Z2692 120),Z3908⟩,⟨Z802,(R u101 Z1891 101),(R u57 Z3011 57),Z3994⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2169 u122 122),Z3458,Z4107⟩⟩⟩,⟨⟨⟨⟨Z61,Z4134,Z61,Z61⟩,Z1095,Z2267,Z3572⟩,⟨Z443,(R u96 Z1426 96),Z2466,Z3805⟩,⟨Z652,Z1723,(R u120 Z2780 120),Z3940⟩,⟨Z876,Z1957,Z3237,Z4022⟩⟩,⟨⟨⟨Z159,Z4160,Z159,Z159⟩,(R u71 Z1167 71),Z2333,Z3647⟩,⟨Z478,(R u96 (R u94 Z1529 94) 96),(R u121 (R u113 Z2532 113) 121),Z3861⟩,⟨Z700,Z1788,(R u120 Z2834 120),Z3960⟩,⟨Z905,(R u120 Z2051 120),Z3327,Z4042⟩⟩,⟨⟨Z288,(R u57 Z1251 57),Z2366,Z3690⟩,⟨Z519,(R u94 Z1545 94),(R (R Z2615 u49 49) u52 52),Z3896⟩,⟨Z759,Z1862,(R (R u120 (R Z2911 u88 88) 120) u128 128),Z3980⟩,⟨Z950,Z2126,Z3388,Z4064⟩⟩,⟨⟨Z334,(R Z1363 u28 28),Z2408,Z3754⟩,⟨Z577,(R u96 Z1589 96),(R u37 Z2710 37),Z3920⟩,⟨Z811,(R u101 Z1901 101),(R u57 Z3015 57),Z4000⟩,⟨(R Z1017 u88 88),(R Z2194 u44 44),Z3483,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4140,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u94 Z1111 94),(R u37 Z2278 37),Z3579⟩,⟨Z450,Z1434,Z2476,Z3821⟩,⟨Z663,Z1728,(R u120 Z2790 120),Z3944⟩,⟨Z880,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4026⟩⟩,⟨⟨Z163,(R u71 Z1174 71),Z2342,Z3654⟩,⟨(R (R Z488 u66 66) u73 73),(R u94 Z1533 94),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3866⟩,⟨(R u7 Z716 7),(R Z1814 u97 97),(R u120 Z2841 120),Z3964⟩,⟨Z919,(R u120 Z2056 120),Z3335,Z4048⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1309 u28 28) u30 30),Z2370,Z3710⟩,⟨Z538,Z1565,(R Z2645 u123 123),Z3900⟩,⟨(R u96 Z790 96),(R u37 Z1873 37),(R u57 Z2925 57),Z3985⟩,⟨Z961,(R (R Z2141 u44 44) u58 58),Z3412,Z4089⟩⟩,⟨⟨(R u7 Z342 7),Z1367,Z2414,Z3775⟩,⟨Z593,Z1597,(R u113 (R u101 Z2732 101) 113),Z3924⟩,⟨(R u65 Z840 65),(R u37 Z1908 37),(R u57 Z3112 57),Z4006⟩,⟨(R Z1022 u88 88),(R Z2218 u105 105),Z3512,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4123,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1032,Z2251,Z3550⟩,⟨(R u71 Z367 71),(R (R Z1391 u89 89) u123 123),Z2430,Z3783⟩,⟨Z598,(R u96 Z1638 96),Z2762,Z3929⟩,⟨Z865,(R u101 Z1933 101),(R u64 Z3172 64),Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4147,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1135 7),Z2299,Z3608⟩,⟨Z455,(R Z1469 u30 30),(R Z2486 u128 128),Z3835⟩,⟨(R Z677 u30 30),Z1752,(R u120 Z2795 120),Z3951⟩,⟨Z887,Z2011,(R u64 (R u60 Z3276 60) 64),Z4033⟩⟩,⟨⟨Z187,(R (R Z1206 u32 32) u56 56),Z2348,Z3666⟩,⟨Z497,(R u96 (R u94 Z1538 94) 96),(R u113 Z2568 113),Z3876⟩,⟨(R u71 Z736 71),(R (R Z1839 u44 44) u52 52),(R u120 Z2886 120),Z3971⟩,⟨Z932,(R u57 Z2074 57),Z3351,Z4055⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2380,Z3718⟩,⟨(R Z568 u44 44),(R u96 Z1581 96),Z2683,Z3905⟩,⟨Z799,(R u37 Z1885 37),(R u60 (R u57 Z3002 57) 60),Z3991⟩,⟨Z973,(R (R Z2166 u105 105) u122 122),Z3437,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4131,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1080,Z2260,Z3568⟩,⟨Z410,Z1422,Z2462,Z3791⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1672 1) 37),Z2773,Z3937⟩,⟨Z871,(R u101 Z1939 101),Z3211,Z4017⟩⟩,⟨⟨⟨Z156,Z4153,Z156,Z156⟩,(R u7 Z1146 7),(R (R Z2325 u105 105) u125 125),Z3632⟩,⟨Z459,(R (R Z1499 u89 89) u125 125),(R u121 (R u113 Z2523 113) 121),Z3858⟩,⟨Z696,Z1765,Z2819,Z3955⟩,⟨Z894,(R Z2035 u56 56),Z3322,Z4039⟩⟩,⟨⟨Z261,(R u57 Z1245 57),Z2358,Z3674⟩,⟨Z509,(R u96 (R u94 Z1542 94) 96),Z2586,Z3881⟩,⟨(R u71 Z748 71),Z1852,(R (R u120 (R Z2907 u88 88) 120) u128 128),Z3975⟩,⟨Z945,Z2117,Z3384,Z4059⟩⟩,⟨⟨(R u71 Z328 71),Z1353,Z2394,Z3733⟩,⟨(R (R Z572 u28 28) u44 44),(R u96 Z1585 96),(R Z2697 u124 124),Z3915⟩,⟨(R u96 Z803 96),(R u101 Z1892 101),(R u57 Z3012 57),Z3997⟩,⟨(R (R Z996 u28 28) u52 52),Z2170,Z3469,Z4108⟩⟩⟩,⟨⟨⟨⟨Z88,Z4135,Z88,Z88⟩,(R Z1100 u30 30),(R Z2273 u124 124),Z3574⟩,⟨Z444,Z1428,Z2468,Z3813⟩,⟨Z657,Z1724,(R u120 Z2781 120),Z3941⟩,⟨Z877,(R u37 (R u7 Z1962 7) 37),Z3257,Z4023⟩⟩,⟨⟨⟨Z160,Z4161,Z160,Z160⟩,(R u71 Z1169 71),Z2335,Z3651⟩,⟨Z479,(R u96 (R u94 Z1530 94) 96),(R u113 (R Z2537 u97 97) 113),Z3862⟩,⟨(R u7 Z710 7),Z1791,(R u120 Z2836 120),Z3961⟩,⟨(R Z913 u66 66),(R u120 Z2053 120),Z3328,Z4043⟩⟩,⟨⟨Z289,(R u57 Z1253 57),Z2367,Z3706⟩,⟨Z525,(R u94 Z1551 94),(R (R Z2616 u49 49) u52 52),Z3897⟩,⟨Z769,Z1865,(R u57 Z2921 57),Z3981⟩,⟨Z952,Z2135,Z3390,Z4079⟩⟩,⟨⟨(R u7 Z339 7),(R Z1364 u28 28),Z2409,Z3756⟩,⟨Z579,Z1590,(R u37 Z2716 37),Z3921⟩,⟨(R u1 Z814 1),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u60 (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) 60),Z4001⟩,⟨(R Z1018 u88 88),(R Z2195 u44 44),Z3488,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4141,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u94 Z1119 94),(R u37 Z2281 37),Z3589⟩,⟨Z451,(R u96 Z1437 96),Z2479,Z3823⟩,⟨Z665,Z1729,(R u120 Z2791 120),Z3946⟩,⟨Z881,(R u101 (R u71 Z1988 71) 101),(R (R Z3262 u123 123) u128 128),Z4027⟩⟩,⟨⟨Z164,(R u71 Z1175 71),Z2344,Z3656⟩,⟨(R (R Z490 u66 66) u73 73),(R u94 Z1534 94),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3868⟩,⟨(R u7 Z719 7),(R Z1817 u97 97),Z2843,Z3966⟩,⟨Z921,(R u120 Z2057 120),Z3336,Z4049⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2371,Z3712⟩,⟨(R Z540 u73 73),Z1566,(R u120 Z2674 120),Z3901⟩,⟨Z791,(R u37 Z1876 37),(R u57 Z2928 57),Z3987⟩,⟨Z964,(R (R Z2143 u44 44) u58 58),Z3424,Z4091⟩⟩,⟨⟨(R u7 Z343 7),Z1384,Z2415,Z3776⟩,⟨Z594,Z1598,(R u113 (R u101 Z2738 101) 113),Z3925⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1910 37),(R u57 Z3118 57),Z4007⟩,⟨Z1023,(R (R Z2219 u105 105) u123 123),Z3515,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4128,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1046 u5 5),Z2253,Z3563⟩,⟨(R Z386 u88 88),(R Z1392 u123 123),Z2434,Z3784⟩,⟨Z602,(R u96 (R u94 Z1644 94) 96),Z2770,Z3930⟩,⟨Z866,(R u101 Z1934 101),(R (R Z3183 u30 30) u58 58),Z4012⟩⟩,⟨⟨⟨Z141,Z4148,Z141,Z141⟩,(R u7 Z1137 7),(R u101 Z2304 101),Z3609⟩,⟨Z456,(R Z1470 u30 30),(R Z2487 u128 128),Z3837⟩,⟨(R Z678 u30 30),Z1755,Z2796,Z3952⟩,⟨Z889,Z2022,Z3317,Z4034⟩⟩,⟨⟨(R Z189 u66 66),(R u57 Z1239 57),Z2349,Z3668⟩,⟨Z499,(R u96 (R u94 Z1539 94) 96),Z2579,Z3877⟩,⟨(R u71 Z739 71),(R (R Z1842 u44 44) u52 52),(R u120 Z2888 120),Z3972⟩,⟨Z935,(R u57 Z2076 57),Z3352,Z4056⟩⟩,⟨⟨(R u71 Z320 71),(R u94 Z1331 94),Z2381,Z3721⟩,⟨(R (R Z569 u28 28) u44 44),(R u96 Z1582 96),(R u120 Z2685 120),Z3906⟩,⟨(R u96 Z800 96),(R u37 (R Z1888 u5 5) 37),(R u60 (R u57 Z3003 57) 60),Z3992⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z2167 u105 105) u122 122),Z3439,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4132,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1082,Z2262,Z3569⟩,⟨Z440,Z1423,Z2463,Z3792⟩,⟨(R (R Z646 u69 69) u73 73),(R u37 (R u1 Z1677 1) 37),(R Z2776 u56 56),Z3938⟩,⟨Z873,(R u101 Z1940 101),(R u64 Z3220 64),Z4018⟩⟩,⟨⟨⟨Z157,Z4156,Z157,Z157⟩,(R u7 Z1148 7),Z2329,Z3644⟩,⟨Z460,(R u96 (R u94 Z1527 94) 96),(R u121 (R u113 Z2525 113) 121),Z3859⟩,⟨(R u94 Z697 94),Z1773,(R Z2830 u56 56),Z3958⟩,⟨Z899,Z2048,Z3323,Z4040⟩⟩,⟨⟨Z264,(R u57 Z1248 57),Z2359,Z3675⟩,⟨Z512,(R u94 Z1543 94),(R Z2593 u122 122),Z3882⟩,⟨(R u71 Z751 71),Z1857,(R (R u120 (R Z2909 u88 88) 120) u128 128),Z3978⟩,⟨Z947,Z2122,Z3385,Z4060⟩⟩,⟨⟨(R u71 Z330 71),Z1358,Z2401,Z3746⟩,⟨Z573,(R u96 Z1586 96),Z2700,Z3916⟩,⟨(R u96 Z804 96),(R u101 Z1895 101),(R u57 Z3013 57),Z3998⟩,⟨Z1012,(R Z2191 u44 44),Z3477,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4138,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1101 u30 30),(R Z2274 u124 124),Z3575⟩,⟨Z446,(R u96 Z1431 96),Z2470,Z3816⟩,⟨Z659,Z1726,(R u120 Z2783 120),Z3942⟩,⟨Z878,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4024⟩⟩,⟨⟨⟨Z161,Z4167,Z161,Z161⟩,(R u71 Z1171 71),Z2336,Z3652⟩,⟨Z482,(R u94 Z1531 94),Z2541,Z3863⟩,⟨(R u7 Z713 7),Z1799,(R u120 Z2837 120),Z3962⟩,⟨(R Z915 u66 66),(R u120 Z2054 120),Z3331,Z4044⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u57 Z1254 57),Z2368,Z3707⟩,⟨Z526,Z1553,(R (R Z2618 u49 49) u52 52),Z3898⟩,⟨Z771,Z1867,(R u57 Z2922 57),Z3982⟩,⟨Z954,(R (R Z2138 u44 44) u58 58),Z3401,Z4085⟩⟩,⟨⟨(R u7 Z340 7),(R Z1365 u28 28),Z2411,Z3762⟩,⟨Z583,Z1592,(R Z2722 u49 49),Z3922⟩,⟨(R u1 Z823 1),Z1905,(R u57 Z3110 57),Z4003⟩,⟨(R Z1019 u88 88),Z2196,Z3500,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4142,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u94 Z1122 94),(R u37 Z2285 37),Z3591⟩,⟨Z452,(R Z1444 u124 124),(R Z2482 u128 128),Z3824⟩,⟨(R Z673 u30 30),Z1732,(R u120 Z2792 120),Z3948⟩,⟨Z882,(R u101 (R u71 Z1997 71) 101),(R (R Z3263 u123 123) u125 125),Z4028⟩⟩,⟨⟨Z184,(R Z1177 u88 88),Z2345,Z3658⟩,⟨(R (R Z491 u66 66) u73 73),(R u94 Z1535 94),(R (R Z2564 u49 49) u52 52),Z3873⟩,⟨(R u7 Z722 7),Z1818,Z2847,Z3968⟩,⟨Z922,Z2059,Z3337,Z4051⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2372,Z3713⟩,⟨(R Z541 u73 73),Z1571,Z2677,Z3902⟩,⟨(R u96 Z794 96),(R u37 Z1879 37),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3988⟩,⟨Z966,Z2156,Z3427,Z4093⟩⟩,⟨⟨(R u7 Z344 7),(R Z1388 u89 89),Z2418,Z3778⟩,⟨Z595,Z1605,Z2753,Z3926⟩,⟨(R u65 Z849 65),(R u37 Z1911 37),(R u57 Z3123 57),Z4008⟩,⟨Z1025,(R (R Z2220 u105 105) u123 123),Z3524,Z4120⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
