import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (lf 548869) (lf 125908377182341) (lf 909393) (lf 136349911810076)) (node (lf 10537345157) (lf 14698586323) (lf 1711436586065690716) (lf 15302418532)) (node (lf 11208532131) (lf 51133398294557) (lf 3408201) (lf 11208532131)) (node (lf 3959873587) (lf 1062975421309026468) (lf 3506559) (lf 3959873587))) (node (node (lf 4630814725) (lf 12101532530700077006856) (lf 2023635) (lf 16912810108)) (node (lf 100615582834835) (lf 990910679573217476) (lf 17249042680) (lf 14227767375)) (node (lf 15369314469) (lf 139103322218653) (lf 3539287) (lf 15369314469)) (node (lf 1107986675685179542) (lf 9076870067985174806694) (lf 13422878792) (lf 1107986675685179542))) (node (node (lf 1188989884648439812) (lf 1794243) (lf 16712130791) (lf 13087719478)) (node (lf 119307280507017) (lf 119311441764505) (lf 3162383) (lf 126458065109076)) (node (lf 127005875298467) (lf 123710025195679) (lf 3408231) (lf 127005875298467)) (node (lf 137451705688218) (lf 136904835915945) (lf 16912539772) (lf 137451705688218))) (node (node (lf 1433735) (lf 647239) (lf 1153058410315186392) (lf 117660227125306)) (node (lf 2080595991) (lf 9150593986187843240136) (lf 3309867) (lf 138553901154406)) (node (lf 102816082649251) (lf 7181459491) (lf 3375481) (lf 102816082649251)) (node (lf 1630403) (lf 130307900350637) (lf 136349643374616) (lf 1630403)))) (node (node (node (lf 1204357) (lf 1630279) (lf 1007735) (lf 12483625018)) (node (lf 1286277) (lf 14698569875) (lf 1153060609606910172) (lf 16644595832)) (node (lf 1017906985415508131) (lf 53332555702301) (lf 3195211) (lf 1017906985415508131)) (node (lf 1515685) (lf 108203214782563847118798918) (lf 10469212167) (lf 1515685))) (node (node (lf 1613957) (lf 8560262142083443769480) (lf 137455464104146) (lf 1597612)) (node (lf 118209782145171) (lf 12618104422856248672278) (lf 3227907) (lf 15033172047)) (node (lf 125905692565637) (lf 139103053652125) (lf 3277151) (lf 125905692565637)) (node (lf 101717107875993) (lf 57731273498697) (lf 14227767303) (lf 101717107875993))) (node (node (lf 110512261243017) (lf 1679437) (lf 16577781943) (lf 117659958689846)) (node (lf 102815008792731) (lf 136903762043081) (lf 3293455) (lf 125358687682646)) (node (lf 828755251310133384) (lf 193520556818524) (lf 3391851) (lf 828755251310133384)) (node (lf 1024029) (lf 128108474212521) (lf 100065759117336) (lf 1024029))) (node (node (lf 927837191354318982) (lf 1695943) (lf 1153058409375531192) (lf 136351925076026)) (node (lf 12819112095) (lf 6376104027) (lf 3506487) (lf 12819112095)) (node (lf 130303739125901) (lf 15772475619) (lf 3473785) (lf 130303739125901)) (node (lf 46734412161093) (lf 130307497500845) (lf 100066027552796) (lf 46734412161093)))) (node (node (node (lf 1335431) (lf 98531217821735768159698950) (lf 1007699) (lf 1376335)) (node (lf 1237015) (lf 186923151433810) (lf 140754468831452) (lf 13893173320)) (node (lf 11342749859) (lf 105181121531399715726917660) (lf 3244369) (lf 11342749859)) (node (lf 1396180759362289702) (lf 128108608643239) (lf 1409031) (lf 1396180759362289702))) (node (node (lf 319495) (lf 876623) (lf 8121147479) (lf 14228488276)) (node (lf 1253401) (lf 8191327264458147414166) (lf 3350935) (lf 15436734566)) (node (lf 56628540137507) (lf 6510338135) (lf 3408225) (lf 56628540137507)) (node (lf 16711622825) (lf 8121032805) (lf 15033171975) (lf 16711622825))) (node (node (lf 918820095555379332) (lf 7315628109) (lf 206716307161192) (lf 136351656640566)) (node (lf 120409073868947) (lf 136904298930389) (lf 3490073) (lf 125359358771296)) (node (lf 1044936279962468488) (lf 141302345474265) (lf 3408241) (lf 1044936279962468488)) (node (lf 105015844126878) (lf 15906726059) (lf 109961363914776) (lf 105015844126878))) (node (node (lf 1237139) (lf 6510223437) (lf 1007707) (lf 1597519)) (node (lf 12819095703) (lf 16846135515) (lf 3350935) (lf 12819095703)) (node (lf 1062944631225090188) (lf 13134568226422340206628) (lf 3219847) (lf 1062944631225090188)) (node (lf 55530236715013) (lf 1135037413930401964) (lf 109961632350236) (lf 55530236715013)))) (node (node (node (lf 873787397950718084) (lf 8486466157489704943750) (lf 679987) (lf 15033761888)) (node (lf 47830836387863) (lf 14295916741) (lf 210014909153374) (lf 125357748158536)) (node (lf 11611218085) (lf 121510733455517) (lf 3359063) (lf 11611218085)) (node (lf 135802505339063) (lf 9076870068535266394278) (lf 12483354682) (lf 135802505339063))) (node (node (lf 1368199) (lf 1794253) (lf 974903) (lf 15436447846)) (node (lf 153933305790472) (lf 9076798001593970114710) (lf 3547567) (lf 16913129596)) (node (lf 100616656707747) (lf 6376087583) (lf 3539297) (lf 100616656707747)) (node (lf 1531963) (lf 136904835916005) (lf 15436144742) (lf 1531963))) (node (node (lf 1302673) (lf 14832738445) (lf 25233924200) (lf 109963645616186)) (node (lf 10537361549) (lf 136903762026649) (lf 3309861) (lf 126459138850916)) (node (lf 102816082665643) (lf 7181475939) (lf 3359091) (lf 102816082665643)) (node (lf 581699) (lf 7315742821) (lf 117657945423896) (lf 581699))) (node (node (lf 10537345171) (lf 5839167571) (lf 16980598971) (lf 14362001475)) (node (lf 1335331) (lf 9224371956933029675162) (lf 3211591) (lf 1335331)) (node (lf 16040452267) (lf 130307497681093) (lf 3383707) (lf 16040452267)) (node (lf 117111747322053) (lf 909415) (lf 117658213859356) (lf 117111747322053))))) (node (node (node (node (lf 286739) (lf 7822338331541218279556) (lf 893009) (lf 138548935098396)) (node (lf 1286297) (lf 14295916691) (lf 141304224768237) (lf 15435874371)) (node (lf 11476967587) (lf 53332555767885) (lf 3424585) (lf 11476967587)) (node (lf 3691405347) (lf 1892455) (lf 3539327) (lf 3691405347))) (node (node (lf 1122437) (lf 128106595147913) (lf 2056419) (lf 12215222326)) (node (lf 118207768879251) (lf 1761367) (lf 17249042656) (lf 14228774996)) (node (lf 125905424130181) (lf 139103053717709) (lf 3178845) (lf 125905424130181)) (node (lf 12416639145) (lf 1908841) (lf 1695751) (lf 12416639145))) (node (node (lf 92918464454789) (lf 1925315) (lf 16712130775) (lf 109963377180726)) (node (lf 14564139161) (lf 123709622509769) (lf 3211535) (lf 136353669906516)) (node (lf 6715398561535624495238) (lf 1008928926708908190) (lf 3424615) (lf 6715398561535624495238)) (node (lf 137451504222362) (lf 128108608430249) (lf 85772107743256) (lf 137451504222362))) (node (node (lf 1433759) (lf 778319) (lf 1153058410315186360) (lf 123157785346106)) (node (lf 6375596059) (lf 8265118743802991411352) (lf 3359031) (lf 138555109113976)) (node (lf 129205167022243) (lf 15504023779) (lf 3408249) (lf 129205167022243)) (node (lf 1728707) (lf 139104127639725) (lf 138548666662936) (lf 1728707)))) (node (node (node (lf 1335429) (lf 56630687899719) (lf 974931) (lf 1376323)) (node (lf 1745053) (lf 8043744303020015894674) (lf 140754468946156) (lf 16912449603)) (node (lf 1351717) (lf 68725987057693) (lf 3244363) (lf 1351717)) (node (lf 1507492) (lf 108203214782563847118798886) (lf 10470088732) (lf 1507492))) (node (node (lf 1105927) (lf 647245) (lf 2023543) (lf 13423181896)) (node (lf 118209782210711) (lf 12618104419007622332438) (lf 3285391) (lf 15034081376)) (node (lf 15369281669) (lf 8265136760400524181660) (lf 3318163) (lf 15369281669)) (node (lf 136901614297257) (lf 8121032807) (lf 14228185172) (lf 136901614297257))) (node (node (lf 6198790635083801870468) (lf 5436448837) (lf 16577650871) (lf 123157516910646)) (node (lf 102814874558611) (lf 119311441666201) (lf 3326223) (lf 126458199326806)) (node (lf 1044936279962468516) (lf 193520556818512) (lf 3457387) (lf 1044936279962468516)) (node (lf 173731159162908) (lf 136904835670185) (lf 102264782405656) (lf 173731159162908))) (node (node (lf 14026940553) (lf 1827023) (lf 2056315) (lf 138550948364346)) (node (lf 10671579287) (lf 6376087635) (lf 3522871) (lf 10671579287)) (node (lf 130303739076749) (lf 15504007331) (lf 3506553) (lf 130303739076749)) (node (lf 55530505183301) (lf 139104127393965) (lf 102265050841116) (lf 55530505183301)))) (node (node (node (lf 1335443) (lf 127008023060679) (lf 1007667) (lf 1695912)) (node (lf 30238247673875) (lf 186922681647172) (lf 8255299679) (lf 116561655005256)) (node (lf 125905424130211) (lf 123709890978005) (lf 3375445) (lf 125905424130211)) (node (lf 1396180759362289686) (lf 128108608413863) (lf 1409159) (lf 1396180759362289686))) (node (node (lf 581639) (lf 12175328519692063703106) (lf 8121147447) (lf 14362706006)) (node (lf 153933305790472) (lf 9076798002144061571222) (lf 3416479) (lf 16643981391)) (node (lf 1324087979878400006) (lf 53332690001951) (lf 3440993) (lf 1324087979878400006)) (node (lf 16711622809) (lf 7047258185) (lf 15033491552) (lf 16711622809))) (node (node (lf 647199) (lf 14027432133) (lf 206716307161192) (lf 138550679928886)) (node (lf 981871590655615122) (lf 123709622493337) (lf 3522841) (lf 126458870415456)) (node (lf 1044936279962452104) (lf 9445746397716005191888) (lf 3457393) (lf 1044936279962452104)) (node (lf 105015575691422) (lf 15772442795) (lf 10201194520) (lf 105015575691422))) (node (node (lf 1269907) (lf 6510223433) (lf 1007675) (lf 1695939)) (node (lf 14966579351) (lf 14832853147) (lf 3547567) (lf 14966579351)) (node (lf 129753983254668) (lf 13134550210374361710628) (lf 3391869) (lf 129753983254668)) (node (lf 55531042086981) (lf 1957999) (lf 10469629980) (lf 55531042086981)))) (node (node (node (lf 1089541) (lf 1646665) (lf 13651140118577370775602) (lf 15302197348)) (node (lf 47832447000599) (lf 14832836821) (lf 210014909087838) (lf 126457259802696)) (node (lf 95119098552453) (lf 139103053766813) (lf 3424599) (lf 95119098552453)) (node (lf 855785096552431766) (lf 8781695141208057757862) (lf 1597447) (lf 855785096552431766))) (node (node (lf 1630343) (lf 1925325) (lf 7986798679) (lf 16644407416)) (node (lf 18790686728) (lf 123709622509781) (lf 3178761) (lf 117661971955796)) (node (lf 127004935774371) (lf 6376054815) (lf 3391845) (lf 127004935774371)) (node (lf 11585104749883086422042) (lf 128108608659657) (lf 16643981319) (lf 11585104749883086422042))) (node (node (lf 1433745) (lf 15906480269) (lf 141303956299961) (lf 12482895930)) (node (lf 14832345243) (lf 136904298930377) (lf 3211559) (lf 136354743648356)) (node (lf 102815948431523) (lf 6778806307) (lf 3391859) (lf 102815948431523)) (node (lf 680003) (lf 7315693645) (lf 123155503644696) (lf 680003))) (node (node (lf 1253523) (lf 6107603027) (lf 16846250171) (lf 14362894422)) (node (lf 2617548835) (lf 1810525) (lf 3227975) (lf 2617548835)) (node (lf 12819226791) (lf 130307497435301) (lf 3408255) (lf 12819226791)) (node (lf 125908377215173) (lf 131407344681134) (lf 123155772080156) (lf 125908377215173))))) (node (node (node (node (lf 9518817198302440767492) (lf 8412634141899923931268) (lf 860241) (lf 1409192)) (node (lf 1253509) (lf 14698602707) (lf 141304224768221) (lf 15436636262)) (node (lf 15235063971) (lf 68725987057749) (lf 3457353) (lf 15235063971)) (node (lf 3691405331) (lf 61029942616103) (lf 10200743943) (lf 3691405331))) (node (node (lf 1155205) (lf 8560262142083443769540) (lf 2056403) (lf 12483657786)) (node (lf 100615985504407) (lf 52232641372183) (lf 17249009888) (lf 14362001487)) (node (lf 11611185285) (lf 121510330736797) (lf 3195229) (lf 11611185285)) (node (lf 12416639129) (lf 7047274597) (lf 1105999) (lf 12416639129))) (node (node (lf 92919001325701) (lf 1925339) (lf 16712130743) (lf 13893025846)) (node (lf 7969822190145161576584) (lf 136904298930391) (lf 3244303) (lf 138552693194836)) (node (lf 8486285992611741450374) (lf 1843297) (lf 3457383) (lf 8486285992611741450374)) (node (lf 483357) (lf 136904835899593) (lf 11275534360) (lf 483357))) (node (node (lf 1695903) (lf 909391) (lf 1153058410315055288) (lf 125356808634426)) (node (lf 6375596055) (lf 9150593986187708924056) (lf 3424567) (lf 6375596055)) (node (lf 1053937981860438178) (lf 15772459235) (lf 3424633) (lf 1053937981860438178)) (node (lf 1859779) (lf 139104127590605) (lf 11275567132) (lf 1859779)))) (node (node (node (lf 1597573) (lf 98530627489893313900199942) (lf 974899) (lf 1597608)) (node (lf 1745029) (lf 1744981) (lf 140754468946140) (lf 16913031292)) (node (lf 160531180961796) (lf 68725718556749) (lf 3260747) (lf 160531180961796)) (node (lf 1499191) (lf 108203214755541699262988326) (lf 1376263) (lf 1499191))) (node (node (lf 73735) (lf 876621) (lf 991351) (lf 1409103)) (node (lf 6715326495144419672198) (lf 119311441649815) (lf 3293443) (lf 15301640271)) (node (lf 8412490009117514285188) (lf 1826911) (lf 3342687) (lf 8412490009117514285188)) (node (lf 136901614297241) (lf 7047274569) (lf 14362001415) (lf 136901614297241))) (node (node (lf 95118293082253) (lf 6241787981) (lf 1117028512710705334) (lf 125356540198966)) (node (lf 120409073885339) (lf 136903762043033) (lf 3277079) (lf 136353804124246)) (node (lf 1044928033423917192) (lf 193520556802128) (lf 3285391) (lf 1044928033423917192)) (node (lf 105015911309487) (lf 109412288176133265261609002) (lf 10201096216) (lf 105015911309487))) (node (node (lf 14027071633) (lf 1958095) (lf 1024123) (lf 13423370312)) (node (lf 12819095707) (lf 14967087323) (lf 3359035) (lf 12819095707)) (node (lf 95119165653132) (lf 15772442787) (lf 3539321) (lf 95119165653132)) (node (lf 42336097181701) (lf 1135037413930598604) (lf 10469531676) (lf 42336097181701)))) (node (node (node (lf 1597587) (lf 7896134315035445444742) (lf 811091) (lf 14228455508)) (node (lf 47830433718291) (lf 186923151433796) (lf 1720442135784570974) (lf 117661166649416)) (node (lf 11611185315) (lf 139103322218715) (lf 3391829) (lf 11611185315)) (node (lf 1396180759362191382) (lf 127008828350631) (lf 12214255623) (lf 1396180759362191382))) (node (node (lf 1122439) (lf 1695949) (lf 974951) (lf 15033794656)) (node (lf 18790686742) (lf 9076770979996205891734) (lf 3449251) (lf 16644694136)) (node (lf 1324114368157466630) (lf 6510338079) (lf 3490145) (lf 1324114368157466630)) (node (lf 136901614182553) (lf 66527500738633) (lf 15301640199) (lf 136901614182553))) (node (node (lf 148439304486918) (lf 15906480325) (lf 25233924214) (lf 12482797626)) (node (lf 1286173) (lf 136903762026697) (lf 3277083) (lf 136354475212896)) (node (lf 58827831861283) (lf 1859683) (lf 3482023) (lf 58827831861283)) (node (lf 1597507) (lf 9224444023324234498218) (lf 13892780056) (lf 1597507))) (node (node (lf 1728659) (lf 12396644407632502292552) (lf 16980599019) (lf 14227767363)) (node (lf 14966841503) (lf 14967070875) (lf 3195205) (lf 14966841503)) (node (lf 11745452199) (lf 13134568224772871192612) (lf 3416479) (lf 11745452199)) (node (lf 55531042021381) (lf 7449960551) (lf 13892812828) (lf 55531042021381)))) (node (node (node (lf 2483101701) (lf 12101532530700077023300) (lf 2056439) (lf 15436415078)) (node (lf 47832447049751) (lf 14564368581) (lf 210014640652382) (lf 136352864600136)) (node (lf 125905692598437) (lf 139103322218709) (lf 3473751) (lf 125905692598437)) (node (lf 1107989974287311014) (lf 9076843046387410583718) (lf 1105987) (lf 1107989974287311014))) (node (node (lf 1122313) (lf 1794255) (lf 7986798647) (lf 16912842876)) (node (lf 10268893321) (lf 119311441764553) (lf 3211529) (lf 123159530176596)) (node (lf 100617059377319) (lf 105784551419033653416149022) (lf 3457381) (lf 100617059377319)) (node (lf 104466155389082) (lf 128108608659625) (lf 16644104312) (lf 104466155389082))) (node (node (lf 1695889) (lf 1695823) (lf 141303956185273) (lf 13893058618)) (node (lf 990879889489084556) (lf 136904298930329) (lf 3227943) (lf 138553766936676)) (node (lf 129204227498147) (lf 7181492323) (lf 3424627) (lf 129204227498147)) (node (lf 811075) (lf 8389501005) (lf 125354526933016) (lf 811075))) (node (node (lf 1286291) (lf 5704933395) (lf 16846119099) (lf 15033983072)) (node (lf 2886000675) (lf 53332555817045) (lf 3342663) (lf 2886000675)) (node (lf 16040452263) (lf 1062977070778040484) (lf 3441023) (lf 16040452263)) (node (lf 125907571875973) (lf 7449976913) (lf 125354795368476) (lf 125907571875973))))) (node (node (node (node (lf 1106053) (lf 8412670172895966150788) (lf 1657385143260479568) (lf 12215189558)) (node (lf 1745049) (lf 14430134419) (lf 141304224653533) (lf 16643981379)) (node (lf 11476983971) (lf 53332555767837) (lf 3490121) (lf 11476983971)) (node (lf 3959840803) (lf 61029808136231) (lf 10201653272) (lf 3959840803))) (node (node (lf 1351813) (lf 8560262138234951729288) (lf 1859795) (lf 1409091)) (node (lf 118209782161559) (lf 12618104422856248672326) (lf 3195139) (lf 14362992726)) (node (lf 15369347237) (lf 139103053717661) (lf 3277149) (lf 15369347237)) (node (lf 16711622839) (lf 66527500755045) (lf 1695879) (lf 16711622839))) (node (node (lf 92919001391241) (lf 1053962173398220994) (lf 16577781975) (lf 116560447045686)) (node (lf 10404368998033204142098) (lf 123709622509721) (lf 3260687) (lf 123159664394326)) (node (lf 128105521160359) (lf 1585320401457348688) (lf 3506535) (lf 128105521160359)) (node (lf 1024059) (lf 136904835899561) (lf 11543969816) (lf 1024059))) (node (node (lf 1695919) (lf 1712335) (lf 1121531562716496056) (lf 126456320278586)) (node (lf 1288081172555055126) (lf 1794139) (lf 3473719) (lf 1288081172555055126)) (node (lf 130303739125925) (lf 15369789603) (lf 3449251) (lf 130303739125925)) (node (lf 1613893) (lf 139104127590573) (lf 11544002588) (lf 1613893)))) (node (node (node (lf 1204359) (lf 98531217785703672605851654) (lf 1007715) (lf 13423149128)) (node (lf 954848893111255172) (lf 1531274456545771588) (lf 139105000063196) (lf 13422420040)) (node (lf 95119098552483) (lf 51132995575837) (lf 3342667) (lf 95119098552483)) (node (lf 1396146124410372118) (lf 128108608643271) (lf 1376391) (lf 1396146124410372118))) (node (node (lf 188423) (lf 745551) (lf 8121147495) (lf 1695916)) (node (lf 7895918115861830975622) (lf 9076798002144061571270) (lf 3326211) (lf 15302516836)) (node (lf 1368103) (lf 6510338139) (lf 3375457) (lf 1368103)) (node (lf 12416524441) (lf 66527500755017) (lf 14362402902) (lf 12416524441))) (node (node (lf 112711552966797) (lf 6241755205) (lf 2039929) (lf 126456051843126)) (node (lf 120409073901723) (lf 123709622493385) (lf 3375385) (lf 138552827412566)) (node (lf 8560118005452542083208) (lf 141302345490653) (lf 3375473) (lf 8560118005452542083208)) (node (lf 105015911309471) (lf 16040960235) (lf 13087473688) (lf 105015911309471))) (node (node (lf 1204243) (lf 5436448841) (lf 1007723) (lf 1695811)) (node (lf 14966579355) (lf 14832853203) (lf 3326269) (lf 14966579355)) (node (lf 129753983303844) (lf 13134568226422340206660) (lf 3187075) (lf 129753983303844)) (node (lf 55531042054213) (lf 1067481769849749676) (lf 13087506460) (lf 55531042054213)))) (node (node (node (lf 1597603) (lf 8486430125394151096454) (lf 811059) (lf 14362673238)) (node (lf 30238650343447) (lf 14832804051) (lf 210014909153390) (lf 123158724870216)) (node (lf 15369281699) (lf 139103053766869) (lf 3473749) (lf 15369281699)) (node (lf 11437512780695877238806) (lf 9076870068535266394310) (lf 12214919222) (lf 11437512780695877238806))) (node (node (lf 1237127) (lf 1679555) (lf 974935) (lf 15302230116)) (node (lf 153933305790472) (lf 9076798002144061472918) (lf 3482023) (lf 16912449615)) (node (lf 96218610196643) (lf 6376087639) (lf 3514795) (lf 96218610196643)) (node (lf 1116994424628641944) (lf 8121032777) (lf 15301927012) (lf 1116994424628641944))) (node (node (lf 1187975) (lf 15906611405) (lf 206716307161192) (lf 13087752250)) (node (lf 10805813403) (lf 119311307448473) (lf 3522847) (lf 138553498501216)) (node (lf 163834346430498) (lf 6913040483) (lf 3506545) (lf 163834346430498)) (node (lf 565315) (lf 1941613) (lf 116558433779736) (lf 565315))) (node (node (lf 10403111059) (lf 1728595) (lf 16980599003) (lf 14228676692)) (node (lf 1008894837821505680) (lf 14698569883) (lf 3227973) (lf 1008894837821505680)) (node (lf 12819226795) (lf 13134568226422339960868) (lf 3359103) (lf 12819226795)) (node (lf 97926090784102505085681668) (lf 909419) (lf 116558702215196) (lf 97926090784102505085681668)))) (node (node (node (lf 4630585349) (lf 12101532526851584983048) (lf 2023651) (lf 16644374648)) (node (lf 84023517438318590189256710) (lf 14832804037) (lf 141304224751841) (lf 138551887888456)) (node (lf 11342749829) (lf 139103322218701) (lf 3490135) (lf 11342749829)) (node (lf 1107989974287310998) (lf 9076870068535266164902) (lf 1597575) (lf 1107989974287310998))) (node (node (lf 40133852209157) (lf 1925327) (lf 7986667575) (lf 102266795671606)) (node (lf 14563877015) (lf 136903762043093) (lf 3227913) (lf 125358553464916)) (node (lf 127005875314855) (lf 123710025195735) (lf 3359079) (lf 127005875314855)) (node (lf 137451705688234) (lf 136904835915977) (lf 16912449543) (lf 137451705688234))) (node (node (lf 1302663) (lf 663631) (lf 141303956054201) (lf 116560715481146)) (node (lf 1302559) (lf 136903761928345) (lf 3309863) (lf 136354877866086)) (node (lf 129205167038635) (lf 6913024035) (lf 3252619) (lf 129205167038635)) (node (lf 1614019) (lf 139104127639781) (lf 126454038577176) (lf 1614019))) (node (node (lf 1745043) (lf 14430150867) (lf 2072701) (lf 15301640259)) (node (lf 6644097059) (lf 53332555816989) (lf 3375433) (lf 6644097059)) (node (lf 16040583343) (lf 1044961022799544484) (lf 3473791) (lf 16040583343)) (node (lf 125908377247941) (lf 909421) (lf 126454307012636) (lf 125908377247941))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x78400c41d583aa00620f1c1e3003108de11b801883bf077c00c41e583ca0062257c4f1095d13be27884ee80ab14ac02a40058a56001226ec55f09b913ee2af84fa8a1315c428444a78ae2129a27ac5710a4913ce2b884f4898315bc26040e789e6039a20dc5670835140e2b38502899315d426444c58aea131228fc5370a3d141e29b8506879b15541e645458aaa154a282c5550a89135e2aa85048837157420d44c98ab6106a1e6c54b079913162a483cc81cf135c073405589920152260c4c100a912b62628054800b12b400244af895e0012383c1a30e0d02960d480a48eb300bc3e44333887e0cca1afc1dd06bd15961db856482f309b40bc42078eb2081a37fc02d0dfd12260f284888e6f10bc39b475385021d4a24ec3a709390f3e0f083ce8f1706043c5472b80921caa099c031026504d60188134867b098c19e41f783ae07da020c02d008108460198210841f00cc107420d8066083213ac25f04e9027e017809e87f711143e6420383be080a025c035009502be01b80ae815b00dc0564145807205120a1c03902850a2e0f1828a840b077c10243bb84da0fea10cc1e1043108560f08214842f078410b40db81b60eea03bc03700ed1fce1fc835707151fc633383af0cb11fbe2238213072d15e613c809b0551131e2638054894f129c00244b3860a12ca276c57909d91fb61b38108896712cc24045598af215623f5c15b037d1fa623d81be8fcf15dc2b040ab889602ac0cf47e5814e0ac20cdc0370072066a2ccc65d0b311f8e21787308fc30ed422b46f187e60e8215bc5790de10ac61588421056d15362238213056d131e2a684c685e30bc417981c08a3709e428d84548fbf028c15947dd84f20a423b8c26d04d20e7a052c19f033a02943b8470d87e61c323edc27905551f661b183968b33166403447d781220cb415947d582b604223e9c46d093113de2af84f68e8f10c439cc3b108a112fe2af84be8a371ce4147450f8e8e146a1a1c2b5056e0a141a142338a1e08ca3e8c1b108cd1f3e25184648f9b069c0cf4753862e0be22b9c1a1033e05ec3a944b3896615ca3a4c4270741159613984590e9215923abc27903de0a4c3ab836e86bf0d741af84a888d30b6c23447cb88220a423e4c09701261bda3e3c1ef0f5d1f1616284648f8704e439147c1813610fc0c947bf84160e32269c09b0f3d12e625c84d28987130c02a47bd84161eee1ab83888f730efc23047b7827e06723dac42306fa11740c547b384e60d323d8c0a90341142e28582328f5f0d5c1b747ad814e0ad23d5c2df08cd1e9618387a48f53105414947a783de1d123d2c1ef052914361e28460895708cc255850c8f47013c0b947a1884a07e415e82a08f3f116405a86f38ad6134629b84d08913108c1b286f309111e5e1b183bd0f2d1e7605381a08a3315e428c43bb80e60bcc069437f86c607ec1dd837e8f37048c100837e8f330a04150479782260df23cac1f905411e4e21684528f230fe41988408893b0d5c1b843cf84320f0c10a4179879e0fec0bf8179037d126e13c82a888131274204849a8f1f103420984988f1b10b422a478b8872064a3c1c277056503263c180690192073c0e0478382b21e0a3c4c3f9080d1e1e211848e8f0b084c15c45098a1208ca3c1c1cd037d1e06252848c8eff056c0e1477d83a607023bdc33109311de609e81cd03351b9604185e48cef19dc2d586e48eef16f434486e48eeb10c422a477382a204040a94771827a01a23b7c44508cd1db60ad816e829f044c0a7476b824e1da61f3837c8ddf161c2e786ee896712cc2b184548ecf04fc0a747658242062a29ec2dd0e6512de29e8453096e15a23b1c213088e0ad23b0c1fb06fd1d7e09c81a08ebb11e40e0475b80321d660ef81e1044d096e0b6816f04b601423abc53d0aaa145a3aac13903351d4e07480688ea3099c13482288e9f154429dc5750a751b960d786e48e9b04440c544b5822a062a129c4b50aca1152103c229044e094c103474b8392188238ec3070e391d261a68747896a14ca3a2c27905251d0e0d787418232062a39fc4b50aca114a38ec34d0a2b1c7428a473d88f21cee1f3848a86830d0417c47398dea158a39bc3a708a51cd633b80188e67127c23447318756114a397c5ab0d4601a232bc6570b320062396c2df05961b32395c3c9035e04840a74729834e111423247278aee14ba077c0ef01a5138e2718579099d1c9602a8233098615c42844723833a068407880ae8e430c9c24645358a6e14d238fc2d908cd1c762ba85308e3709fc15a47198aee153a2a1c5670a8513ae25c84ea8e2f17c438ac307069115de2bc85768ddf062c03f86ee8e27150c2b3857c8e2311e421440eb8ace159203bc0eb00ee02b2387c33106911c3619684948e1709fc15947098afa13962b384e48e0f04fc0ce839d073e0da40bf83fa8e0b0aa4381c57d0ace146a380c27f055d15662ac841a8dff015402084c10ade12ea265c4fd0963015425884ca8dfb15d42b946fb8df2158229fc5790a7d1be62bc84e28def001402a84a70ae2130a37ac5750a291bce18a831f048d12a600282330952157c28546f189c6064a377c111023e0062121c24300311bb61c5841703210cce04e83330dd70aa420c8192861309c4184834c8dd30ec41d586d88dcf0ec432646e5831601ec04281110031) (q (ReplayFast.packedGroup 6 0x2ea0bec3890a8e150c28f857d054e10440be468d8d1a1892433c1b10c11118624f846090cb147c2a34843863a127c24647d786c60e723e8c091065a17ba3abc1c710851c061e587d08a2f110c15f870082eb06c43a0410782ea041a289c0cb0381041e08381648a1706c420d43fd83de0d5c21d820b0eae1d1428985170a7e135c1c483fd043913ee27d850a89a3134429a80b50fae0d22431c2a100520812430c413092d217e0d281a089e7060c0c284a6897b07dc27984bc8e331c642034843839218942f5818b022a210a0bec437066212520a1c17d0285118622182c508c121761b78415051d11a61e2846890b70f1416d880890b304ac2a448578bce01f42a448518bfe022442848558bd202242af4809888a2022429c7090f811ea63d4836e90a317fc03e855a909f1f9c24c47e981121fa20c3c18706b61322426c181012e064a425c5890bda1c923b5c09701691ab61fb8496890317ec03e808900310c3618683dd0901076e0ed81d7051d16d640f88390e491176356867f0b6a1c92025c6090096188422e83a307620eac30d861d06c61dac3024849904611dc1f2845a906b11dc22d445d906a11743104835906a18523c2c4470f0920d62e284590ac61bd42b085770b1a1844227842d08e620d40e284a509320d1429143f587ea0e2241ac56d097215842bb842d106915661ac855907b61422423c6b9002e003400a85708b3f1a8c2cf46f788ee11d42ea800d0ded2116218849a908701f404486568def175423a84770ded0b9615c82b304260b923d1c1150f46005a255c24f0955210603e80890add20fe17e8348907b0d1422784a48a4f078c0f284288527097c131834a849f0a441278292895712ac29383108a470ba426084c70a4614a419e82790e8a0a44127831090770ba419e483983b6075c149483787ce123a41ac7b5016920be07280b485d309ec17482908f8b0d1425247b588e6039424c478784ca098c24a46f188e60cd424c455986b20ddc0f9850889c31e1c1c0404b8c121854310861f106a181c025845d8922123423a847708b60fac302445b8c2620ba20dc4430f89012e24f8619038a20c422d845f08ba181420d861b0b8a07142f284730872206411286170122012c307827303de0ecc2ac8277056a0acc104832d043a138424c455988e610e40c082930a261be42bb85590322201424b8355025e18741f98398809710e40258277082a0ad43b182090c3a0e9440283f90afe14141c4441b824e0f9c3da848e844b1e2c27180b4809711cc21c8181009618741ab880500d7106c2be404b8872084c02581e70526144c37c85770ab2064424b8355025e1bc2025c227044a01ac044804a9063179430284b50316049441848198872026c1988818906b1824419c1a7038a200c30285e5004e01f425a854a906301f42a5482f801a005c00a854a905b0cb4415c3f9086a12521ecc34b080210221acc3d906b20dc2414c0910169209e13d82fd0521209621b86cc904711d41ef848e8b3f00342cf4821855a0682342c00d0d09207e017802d016d140629d8500903b06740d080f1015f01c405747f58c561fd42f8481b8c8a005c00680150abd206613c8817816a0aa428c84ce902b05ec0a2c1010289204e1838290902305ec0a2480f88e61dea406c36307720df2405c071034120260d38466900f004c005808e900b11cc3444803834e062a400c12703150eee1cb839d02fa0eea3ffc4950e060a9a3fec2fd060608ca3bdc4370ef51fee085818a8f930c1c1a6473585920efc2334689886a0fe424b450d895a13ec107450385921432270c5030af913560068688899703b407a82f88377003426541578d6a1f2439a40c780aa131c27084d502ae031c0dd47f9865e0cd439247498e920ae23a9c00d0ea51fde044807d0acd1a3632e87c90d191fd625a807d0a6d1fa603e85748f9b09c439247c9891a124423a847707d600323dcc4410f711d4e00a80170a911cd6246849108ea11dc1f584ca8e0f07142e146f7802e00542b7468d891a124423a847707d61a2600b80150cad1a1600b80150aa9167e00b859e8d0307142f244cb802e00542b3421184c2132c108467d8bce19ee0e286248ce710e40c846718c22182c37b466d896214b2278c1d509e21bda320c15b0fd2005a314c47d05f1183623e80d1067e0be22f7c2b10566111c10b434188fa16ac0e04313850211f406783130681173e179847d03850e6e1cd841f073d16ae06882408b3f00542ba459b82b2056c29580688b1711243834579887e15e200cc5b3003115c62e085708adf161c2b745678b7a159a2afc5970abd15d62d587348abb16bc2ae455b8b72156a2aac58b0aa9154e2db85528a97163c2a545498b26152229bc5a10a6d149623b8752879f09a41e742478b4e091a278c5a50a4900ae01584f083c300ec0f041d58b3a075210cc269043108561348214842f09a410b452b8b4e14aa108c2610421083e130820e841b0984106421183b20842107c1d9041d08360ec820c848f167c1234017802e091a006c00d048d005600a8246803319f400c45718d1a00622b7c5cf0031159e34480188abf190400c455d8cf600622adc685003115562f780188aa71a0400c454b8c1a00622a4c629003114de33680188a5719cc00c45258ce20062278c59b00310906120801883c3) (ReplayFast.packedGroup 6 0x68c3a080d90cba19a424780dd831604841f740d98c26068c2b085770372036206dc0db0c5d036632e806700ca20140e886b10892036206dc61301b6197406e86a305f6158c37a85610aee1be43a081a30c8a1f740c086a703260644048812f0a5622aa06dc62f00ba08d4334861300ce01943a081a301b61df206ec05d0d720c9c2fa80dd038a197206ec62f0c26019406e80db02b606f20b8c4a50915043641482b0803b007437f40d98f6e184a002c00509b2043202ec8db047e08d423f83ed038e072432e862f0bea184c08c85a700ca017403e80890b3606f406c817091b7071c32e86130b4e019402e81c90c5e17d4090807d0112166c0de80d902d923661d887c69157201435847498c2604fc1e088aa8a5709a4135826d0e91144e198849a8187030c0c540818a26020429548d784ee0aa23f2c26904d60b343f248d584f20cc44564145877e0512143c2af04d2019413582868fab0ee43ea428785620a1c05640798b4e019402e808100f2036c2cd81c291a3019406d81c09187046c0128172894f04c42534673830219ca448c31d06a506f60338065037a074c3ecc1a30e811d46024875087ab0e9c1ea47d584d209b422087d881bb01fc046852a8197037406580890a551d2622387488f87127c190848c8f3b18cc0be862a8e431b643e186d0827b22e409e8068881b0b6c16281cc832b06c43a6418f836e062a066c195081a063a026c15b009a0332320c445035a1e72066c11502d9013e13f8428809b0334027804d0c8112de09d87d487ab12dc448436d88f21c820b5c46d0ef503261f088d0809b056c00880cd009e013400b836d118611ec07680c903a622a40bf816b07a9234e1f583e3002d23461f48016919f1864307861702fa1872466c61b074a1872465c1b110dd232624582570919231e18b832310351dfe1f38477091d0336066847d0efd058e0b188c2918b07bc3d448c388f6070a460c15902d91f7e14387de833b07242f4417791720674084817703a1138e2718192917f045409285708fab0dac08787d4917b02e4271819491770334314434384be0d0a28dc4310a3512a61e084a88013003c00442ad88920ab2455c26904da0e6a291c2630a4504ce22381328e0b10dc382406b886e01aa0f5c1d703d5225621b88ba90e7099444a47cd84be1f32375c43f0dd5212e21f887289e300ac27847f984c61fe21fec3ad07f917ce2f9884a8ce31634338457390ca15ca254c1ab09511dc61de87708f5700443d547bd874a1ef23e3c43308a5002623e800887530ea43e34849835610520cbc439032d0ab60d582ac8f5b112c3d6439f88820e7a108c03304211836143860c8f63112c3d840a9889602a23f4c08b0fd1210604188408a07110c28147538c5e1d4a26ac65d09a906ee35a81ba8fe31fc4257466988f622aa1e7c03b079d086601d8218842f00ec10b44af90ce19a21fac27b04fa12bc27e8233041a0fd23ebc3e309151f0e34c817d0d910d06361827f0d9905961ab83a906e103461f18490801303440098009048a0d040b281c28f7f04fc22487be8e331c6420447bf877a1f5a391c4911092123210ac8650e45073601d8214827b04f40e6819c8e1b11e4247437386ae15fc1b985050e1905f61d683f902f91eae00987c281530a1c05482b8895311143d5846683e30ea41ab87be83d707ac0f884a891770cc43bd8411054d22e60d080f1033922de088811f03c5219601b803903410aae43282aa916b04fc0d0470d825e2082099c2130fde1c3415740fd81fa04ca456c30711591cce16d873291671d3c1b8406b88e6203c0c0806a887709e421d833111660fe4097870491670fe421b88210a8615f43c848b1854201fc0ef48af87a605960bb816491230d5c44848ad911a0d2243fc3070e4d065e0c0819690430d5c1d2838a901705040d047ab827e20841cf477186c6048c08981e107390ab61e08467027e1dc40d0880b0f560ab42c547ab827e068401b83c108ce1c8c3d580c1042a1d9c1ce811f0222108c293480b827e202a342c5f50d091ffe43f8346882b11041e0846682fb082c21b833102fa103c20a87fe909f10b4427878c90c709fc15d831d10c522ae23c847d108d22a60bb817b02110a26144807305f10bfe17f832f06911d9e0d487668e6b110439a48a78972160a452c41905551c9e24c87270691228e13f82bf088603ca450c43d0136082c3ed489f8af614ec1b7488b8886222a280c36f0a02087244ec3c708cd15062a086f5051d226e22083b908cd22661e38462912f0f2c16a8466912b0fdc392489384e60eb43c44891874a0dc2447c5770d110e7e1e0839e911b21a4298488b85920f2c23347bb874a10d41fc87ba8fe70e943f947bd886e0fe43de47ab83661eaa444c1250cad221e139834a81e70ad415780f300e202b2272c689081e0e221a1c4010f9a11bc24b40f589d2139428f857d10e102ae158834301ea02aa382c1a101221c14204488583a2067a441c411093122062bb879090ff1454147487788de21da43ec279054d21ee13f82a090f30fe4344840908de1fe243bc4710e4921d604882b086e715ec2c0853b0a0e0dcc110810b007a05221b4c369085121ce04d87c108320aa2438c2a908221dea433c60910ce1d04312486f88820f04231486d88ee21ae18b848c90d31bd414845478972))) (q (ReplayFast.packedGroup 6 0xe2a358c5771009067e0cf86af834a01ec0428019096a18d2353c73f0af9067e2fa86a7088a06940c580bf033d1a9e35381a50d5701ec04280870aea12d431846a78bea020c355860111aa1a9a355c4550d4e09e41988083115a05a42ff4699834a062c05f86988d4f06940c5807b010a02fc351844b033f217c40a819e8d47157425a86328d33217c08085a28d230684408819e8cdf05f4349465d8ad614d41a446578bfe191610585f08c8311e43c0462f849e21da0bfc1e502fe0b422fac0bf0be9144e28981c90bee17e419888448a271b3c28986c48beb020c2fa81a50c2714f403d80850aaa07242b845f5817e169e0d284490a7a168c2d345d583921b5a2d3c07b010a15540e286568b470694432859b88f201ec2c5c0850a4d15e60e386628ae715ac29a87b28aaf15842284551866221f2286c2610a1913ee2bb851903b2225433c43478ad614d42b085770a320cc43bd88950a360d1c2378471041e092c27d454184e6087229ec4491015050622481a108f221940a085268a571294248452180f602142b3451788f2122a274c331101e1c0c24d44e791aa179226cc279115912a623a817187c605c20bbc1a3027e0dac0888176879f1d341e7818a86d30dac1b44489886e1aea10ac0130429117e21b85f8883701fc046852686e7003400b8372879f009c2b34129840204a41c043cd87d61bda1d4c4350dc10e8621b86c6873f10dc3674393823a1da21b9c0150add0da60a0839c829f04e40a740f780b603da1aec4350872193a1a9c439086e1922192c64107261eb218cc435086e1b2a16ec4350bbd0b461d083cf07310ad618d832903750aa61ef838084db0c8c1364287876e0ec434c406b851a019c035426d802a003400b801884d708040ff8269848e005400b81de84cf005400b800d0ab509761b38428842b050410a424d806e00ec15a413d891a0f8c18d859e80bb017409e404d80ba013211fc05d11a5032602e80c881570174055423d80ba1e8a006c05d0019005602e8014802f017400b40a580ba029211ac05d0ae508b602e8488842301742c5406980ba01a20e0c36306f9065e196888681fb0ef407e402980520a820a5c317064606ea07ec7710295037623a8368819711d423b81ba8173055c18f83150376028e23a87d6810311e441b4079869209341a5406b8d8a180c1928319108d019e193831706461a1202ec05d00ce1ad421a84390d621d243224067885a017602e86b501961152032c3b708b1017602e86b904ce09ac03286ab093e019c35182d11121019e02e86b900ca1aac24f8613047e21bc358807900ca1aac03583f900ce175402e86b9093e118c39984450d22191410583ad1142148428e84eb0a0a1f0420b838880d7184c1e383cb0d5e0ff4348406780ba1ae424f861304ce09ac0da82dd014614f443783530d220f1c35882fb063a082c35786a30f7607bc13c854080cb01e4309826900ce0194136833101721ac43ea8749073e11041e083970d5e19140e9813b06aa108c06e85d5014603f434886a304e607bc13c87ff00d60c1c32e80810be9037605c86b10e92191403c809b01b903f61e08441036a1c7a06ec0b90d621d24322861304d209b41cf812f00f203d406e81970cb903d619880f4817301e4309826904ce05f434883cb0146175407e86a305aa08a40e0803d0c8a026c05c88a70f2103f603c817d0d22028c2ea83f9066219bc2d1825d04f208443c8822d0b0215fc1eb851f0a6a1414154834b0692101404c82fd095a1f3426e846f06ba0f3407e838a845b01e40be8691014617541088645088a184c0d582790662017435c806700ca1e442c0851f0a6a0aa41a4809105f6123c23c888484230cc42bc87030f2107060d5876e8147184c1e582df0ea101e602e86b90c2609a411e806700ca09ac353851708861a8c10881b50fca0b3444581d308ca227423382b1055e1a4424f86af07460f0405184250d5607bc358827307f20dcc402865d045a0f5c31781c1091e01e4069422d87521d3c203421184d209ac35385170d46017435c861304da08d410884a903561ac44458691045a1aac24f841a845b0eb41fc83d700ba1ae413984070aa214ec1d486af07ce18ba108c23507ae09a413586a70a2e1a8c221866f0b46097414382c90d220b14355827304220fe41d684070e32153c2ab83350aee14d42588879069a08b43fe428784d209ac14342358d4e110c309826904d608d426c81ab08be0a1a26cc62f0e82184a108c27304d209ac35385170d46110c309826d0d621f543a4839f07821abc322812f072e07bc1d984270572024406684e709d2135c29a821d110e0cd410842358c261364355823f046a21bc35844d98886184c134826b08360b140d58286846b184c11f888b046a1a4211fc1b10c2508d613983ad04d209ac28b86a307f2110c02e86b90c2608d444c86af03de0dcc402865d0cd2122a06ec05d046a19a435c861300ce01940e981b101ba234424741699102158206dc49f08c9036617d848e81af0f6c3fc40cb81b6036432280cb0cba18bc2b086f9030206440978193012215dc30988050d6214ac35387c10e861752065c0d900ba1ae411e806700ca08d4334848f0c5e074c0df81c10fd605a403980d301ae032a0dec01f0dfd0376309823f046a1d0406e40d980ba1ae4309823f046a) (q (ReplayFast.packedGroup 6 0xe609581170a9500d605480e9035200d422287011092085c1e38741035a18d201ac0e9035202a401c8035008a011c043806d08920b7c09f80a510be22e402e80a100d205dc0bf406d81d200e4036807b0896012404180bd01561b5436982e10fc61ac433140ab81560cc40be83be81571b3436586bb0d2a17e43f183070ae501b603d80a901d206a401c8049042e02ac01e846500da1b5436986bd0d2e1b1c36883a7041607bc228821f09ae15a2036c049008e011401a81a900da031436f81f10ace04e402e40c58662031436082030d2503160d480c50ab604e43af805d012213a433340c584f20cc4101843a80db01140d4855d017a1d7a01cc0e9015201ec043803900da0f0c10887670222047c0f0406d80f608d416f808700da1b5435e86970d8e1b443a385630dea1e9a036c449027e0b7c0e682110746217c048807b046a021c0b5806d0696155a036c6bb0d2a0f143644039815203a40d4807b01ee01b4225808500721d3400c40398432021401c83c90e3e0eba01cc07b044e081c0d4872b029e07f401c81de80db03dc05480e9035201ec4328153043201b406286d10daa1b4c37b83ab07f211442b0853f104204bc0a440c5843206a403d83af0662031436f82230d8208a43a340c586620e2c06281690d850e2e0d486db0d7e1ba413c83f90fc61c142b0812f0a7e15dc1c5840f10550ebe10d807b0d9a1a942d686790d961aec3648357074e020c22885f9010a15842b1856b060e157429f86f50a6a0a5407c8291069a092c0fa83f482a706a405380ab0ebe054a07bc0e9035201ec07b871708960ebc198817d0dbe1b0434d83b708a208a62b585350e2a126a0bec17d0d3a0eac114443b810622b42f843af8d9a1b2c35d86950fc609cc041856b0bf214d43e4422986621a7434984510ac215ac29a8715010608a207bc217015203a40d4807b015603dc36a86d30d7a1a5c36383af041611442b085190fb602443af85b281ef02a407481a9042e02ac232872108760cc407b86c10d3609e40f782730ffe0c1c24dc0830bfd10ee36686cb074e10ea232c1a90ec910ee36686bb0d2a0f1622885630dea020c3d285f8877f1b0426c85fe86970cc428c857710e108d609f8449077a1dc43b342298cae0b5a111c6d90792089c0a781fd0ab505a61d3816908a103160d4843a80db01240d483c9029e08a411381fd0eb60284062806d0469080e3c6820b05ae15820f8c69d0d861d3c25741ad8f3a18e20a0c00d040503a60748141088a06b405487ce81d303a40a080a90106021c2fd815103a3071433140e9828211140d680a908ca128c0438141088a06b405480831012054443381f1077e0f1407481d1038a17dc24d85fe81d320240d680a7078e0fec11180e9018907c60a080a902a2219c23981ad010607c444d82df0c2e0cc43bd857b0b021bd429a834b010617dc2fe87a70be107c62398217078e0744198877b0b02147c29a81f106971c541a582730d2507c62fb86570aa107460e285f882a311140d681d10b4611e40a880131006041408181f084ef09dc153449b887617f21e3c445035a02ae05380aa8283050435742f7839217ea16fc1a50892029c055853d051701ec0a9c08503c105060a980a902821b7c043816b85161b3419886c30106180418383490a5e15dc40784af03a205ac371428b834a029c29e852083a3069422485a308f2062c009800b06d6040c0e881f18852070c17b828a833f235430b414182a602a40d2807b0106021404381410e9207443c685610a32144c0488612828305043c681a50ac214642bb819f03a21a8c2d38331101e024424d865e83a3112405380ab0a7a07820cfc5ff038a199a0a0c78d08f206942b0856b0a3214d40cf84490282168c04880a706d61a8c214833111ad067e2ff86c102a21c5419886ca82a718640d286ab070606940a8808309ce185a0a8c44b014e1a440d081010315048e25781c70dc5019e03385f681831e0c14840bf865e20fa054c19f035217d40548445017e1b4c060875f0cb9030616686c705be1a5c10582d90d7a06a404880a101821f6c28e850503a21dcc0a88153003204bc09181f10da107461e387bd0da102fe054819f03a20cc40d4844510ca0b6403d8083010a02fc3af85750a4e1554235887e83a3111416681a900f6021405f875f0ab903de21d866e81d303a407b81d08e9f203c10585810a3e1542054c0a9033e06a4396c07b0e2f062c37bc111023e006232ec07b0b67021400c42e183521de42d98045008e006403481cf0ea90b5e2bb86f6815302fc0cf80a905c20b5c38f872c85c30b840d4844b0ebe1482054c19f0bea02a432e82d70e2e1b2c38fc33101061c7a3a4c5ff03921b8238bc19f01521c5c19887488d631ac42b0474983521d3439fc07b010a157238bc2d70fc615ac29a80830e2e1c7e0d4874d00f602142aa84d90ae91c5e35d87150bf1197605482e1810e0b82054c19f035217d422582c105961d7c43282170106197419682b9015202140f1465d8e2e1b0434985f7075e11442b0865d0aee0c2c24c86c508e61a6432f47178e2e17fc183872708da11cc37086990ccd1c5e38f85810afa14d40758451075e1c5a38fc49908e61cfc34c85eb0fe21c7a39fc7d30d3e180c1d7871f860e197422846f78a32220c15346b987f2102235ac40f0926) (ReplayFast.packedGroup 6 0x41c016c47308fe05540258195036207c401681b505b2160c25c84eb017619cc01e812f0292009c08c8856836b17b403e808903a9012e0dc804a82ab05f4419410790ce0c1c0178195036205d40aa818a805f1794302804d00fa02242a5402b805e219c0e281070b2200b42c48595034e12d403e80890055041e017886708e61c9c19a832f04c6041c29785390a6215dc25c86f5092e02ec14a84ad097e067e0eb801f10e607a40204107805e219c0e284730e4e0cc4196834d020e06c40be81f1044a024413981b1032a06d4044807d03c21fd42ae82c9056105f60ca88030fb205560138856820f00bc433883308e61c9c19786070c1603dc11285830af6024c25c86f5020e02ec00f8294820f0d342398727066a0cbc13182e10802100c25886710c1603dc11983610af60554262402f80e200bc2c881750b1901c619a821f02fa1c9a017c479005e01c40ca81b102ea062c311802710321524319807300ea110c3ae81c3115e1c42038c19f052602fc1a6860b0f660d0c2c1857b09721bd405d81bd052900be23c8445034e200c4328027005e06543a0852700e201cc03a81a103861c441e98106805f00bc0cfc52f0a7214c42bb84b90dea080c05d82950f96075c00f8727065e0e2c37f402f90060a4c05f834d0c0a182c093861b05c20d62016c02f005a00c445e4157866a087c04b87270a5e104c15b40f18406067a06bc48d08f21a32055c0ab056a180418381a90d66035c2c1857b0b0212e437a853501760a5410f87b30379035e15a84a50c7602ac01a81570c0216ec34386b3038a12bc30f84790e821cec46481a30db60cac46a80d705da0bc417982ef0d9a1b7c0e1844702b2074c07882e4856b02ac0d4845506ca15842b585770a6a0abc05f8203060e0c0c2f682de855f11540e5c56b0a6a02fc2b085770406158c37a81db069a09c416f40ab83521294055863b0147055c05182b48157129422a83650ac2158c2b585770a7614d405f80ab05f60c0c24883d704060b7c0ee8627055e0dd2055c0d508fe11542b58535069a158c37a85610aee080c0558401092d02ae0ed84110156072a1bac1d706ea19fa0e5c47308de11c40e584ef04650d962dd881f0de611521acc40505be1c942bd853b06b10d2e3a68840835300d42ed834b03520c1c2e183650b8906a61a580350bb616142e685d30b8a06c41b285c303520cbc19a83310bb2222c2e887b30a5e14c42bb86f5052a0e2e0f4819e86cb0654420416788f2122c24688c902ce0f8c2e78014869700d42ed85850b9a12942f084550ac215dc1a582fb06060bf4246846b05b10d2e2f084550ac61bd42b085770b0a17344138291052a104413c84970d120b642ec83f30bbe07cc0f485dd0ba20d8c2e283c30fdd0d1e1ee8872866711e424642d9892e0b6424c42ff807a053206bc3f9074a1a2443c827108de103c20480d71166101a170c30304e20d3216fc19f066a0f6216cc33510e50b2e19482c187d6123a07bc21f01ed0abe1f3852a855311c41978498808b0fe429f857709c900d601a8045035e1cb2147c365055109f60e285fa84db0f8c0af816e806b021c01a42519116192211ac1950e7d08a6042807b0ae1089e3f581c3044722a407681d28433020c301419d8ca6020c0ce42078f1a081c2b1841910d1083e0418600806b00d433b8044836b17c444585f8806b00d402281b5032a01ec04281e1010615540d4832d06621574166844305620abc0c58037116d00d60228677006a01140d780b104321e342b186f5041e081c18381af00f61d340418555023e062a103c78d0ac215dc37c80e90ad614d42b186f5040d083e041820e840f087c1038192843f0cd41a442198e9a1482107c1af010a10643a6807b05220c1c2aa420784060a440b584c70999080e1328263081107f608d814c81ef0d0c1a64035806a01140d7874d01ed07c62f4818b00fa044408f855e808b011430c41d18fa21262069c1bf01a6070a022c087008906b61b5871082d3071c3044153838a12ba052c3b906c6110405283bb07be20320a1c1530026166a022c143008a1b943a581b301aa06b419683310c2e110c3ef816902a60214008854a835b18540d4c3070e4e1044456419f90e621dc24b417f88121264238887282fb1044446417790ee13220b5c27904fa027a0b4c1c510cd054e23c859b031604140818429037e070c14280d381da034a06cc0d90bcd053e104887482871b94305858d0c2a187c18384550ac215ac2bb85350e2a0bfc1a68335068504e61f3812b00f602142a5412b822a1db207bc07b010a157a03cc2530af90116041804505b201e42fd85d50c6a12a4061878108f20742061c31704d901e602282d9058200d4308860b0b1a181c30f86170662213c22a85610ad61be428c8535066601e443b40458c32020c01a86150bca0114166819e808b185430f878d008a158c30786f50c0a030c3d2861a8187049c06140e9805e00c406640d9810a12d42aa405d838e12ba022c61f0c2a086c1658617008a0172062c2090a8102f60e3865e8157092c14740a983e6146c1288376814b0e741cb8101028501b61f9812f07350176151878d0ac214642bb84fb0aa21dec130820f08de11c41a384f906061422023c0d90691011619886070c2a187c3c6884f0ac2104c37c85190aee06442a883870811)))) (q (q (ReplayFast.packedGroup 6 0x22437184550ada12e42b085770a7e1adc2df83f9075605cc20484710d6a04bc05080950d9d02860d1844b1052068204ac27908aa158c37a856d0972158429f87450f3e02ec1278095054a007c1af8388809305a40ab85e301121b8c01580490ca602843708219038a067c33540a187f20eac22985610df215dc02284970812104c1968193054a1b3c163814e809305a40ab85e3035e0224371802b02aa1b3c05087750ac215dc24b84730cd601240cf86e0809306bc0aa80a10aee102424b853f0dc61b3c1d5811f0d6a082c097869f0e560122114c409008a104c2388193054a0cf20cfc63d096e08a2050c5c107e60fe4370813f0892217c16880a1033d07061de81c082af11b4119815708aa15842b685630aee12e437a86fd0f0e1f4c24b830d07ee20bc17485b4855f1a241ab889e84af072415a423382d208940d783468397072c0c541698c420724017816882af02240e381c905b103661d581570f8d03460e48233010601ec06c4089811203440d887648113022406881b10e8218da044c08904ae00ac068849f119605d431c4257811200ac24f80d10a160344015825703620abc3a0862a855f0f2c399425781a20ff40d8825685170f2c0d8873284b31f642e342578e8218ca0a7c6f9008a053c0c942078a12136c09a41dd83de140410e8417056e13fa044c0d102ea07740d880d501120d0a0eec5e70283072431e40d180560774068828d093e081c2e2825710ce050416d87b90a06216c30e86170c0e20140c0885284af11e4391848b11920c541ef845a840f127c0d984690281034601581dd093e081c43381c50bca181419087c304ae034441a422d8d121c4c3de420788f2081c108848b091a232418a8072842311e428b825707c6123418a845a80e70fbc1e881c300e6034a0a0c49f0282084433e83210f86208c2488477042b0f943a9421188f208420a0c3e7024e095c39d822d070211d423b814080eb085403a83911039095e18f83eb0921087e18a83728423122c24688c907be0c543a9420786420cca0f4c4ad0df213743e080cd030604d20eec3610c4101be085802d06e20ddc037835b03ea19c20edc1c91006214408a86388207040c31e41d9868e18820e5c07b0059047e207853f023e0b5a0d4c3ad0dbd067e211836b0b1505ce34487e70fc505660c5848f02160f5c24e40498dba1a7c1d384510ac214fc3f9812f009201ec0428571022205220aac44b014e05543af828a82af223c2b04155858e112c05387ad10ca1d7c092c08500f6078a08fc4930711041e0ec81dd0711040e401807b117d02fe1e08849081a084203ac711031601d401381e28073048401c402d805a046408880a3823e1522016c605024a04542a5402b803a186401a85db0c6a00b436a84550ac2158c37c85770dea00ac36b87d903d2041a015c01d0af20074015402d803a06a2015c2f701aa040c31a401d805a05541b2801d08aa15842b185770dea080c41c80be803b0074172802d02aa087c300802b0c7501c623786ac80571294051401d82aa00b41b28307055e05541838071006a00ac172802d038a0354146821f06ca042c34386b3095e187c31d847904da1e0402c82570376067c173801c80b31f64461817302de023c12c805102b201cc02c81d30eb902fe2b58535017e15842bb81570395055601a802d0bc217140aa85c308aa15ac29a85630dea15842bb85d30b9a16141a5882703461724103815786060b7a0aac03508aa158c37a8585060e1f2c0ed402d82aa06c4182815710ce07140d3860705da11cc308860b0b1a0b94310802b006a0a34016819e82af055418281a70362181c015802f0c22182c2c6830702ae067c238801d8f96145400e419f898212ec393832f003a14bc29c85310aee12e437a84970176067c14a401d8f660b8416f85830972007405d4305806a055417ec1b10b8900b617d82fd060600b2179c65303461882172c30508da055419582f306ca0b921b0c1c9038e00bc433435983920d3631185e900fa013442a432b806a08962e381c9038e170c11285ca856b0ad431d41558ff600ae146802b065618840aa81750c790d1e0e483470ead0cae0e4828d02aa113c0e384af06560d1e0c58027005e0d0e3a0874d10ad0cae146815505e7113c0e384af03920bc60d8802e85df1c0c3c742ed909a1c2437842338392170c119875682ab00d4015815506ca087c236830505cb07240e381db0f1a0b6616c863a83b71c9c19785610ac615ac2bb86f50a6a076c07b421f86ca1a2c35b86e3055e1e3418182fd0ac2087c2b542d9895e0ad6300804d0fed0a462e182338b8e08960268840843f15dc29a82de82ab17342c285e30bc211b41828455096615842b585770a6a0aa424b821f068d00ae0158155035318640ba8634809711e43ae804b037d055601581a902aa18d40f4c6d50f1a15b40e2866308f212e405a85630dea16c4354878105f60a443e587dd04f618643ec864b012e213c0ebc66d067907560dc81bd8a4612620dcc4110c5d05f6208846f08e212ac3e5415580561b540d4878d0ac61bd42b085770df211fc31a8155020f192c083866308e6213424c85b10a45055601586350fb21862083c5fb0207013424040ab906205f40f8404b80e611140d3880310ca009c0818526805700d40d480ab00560bf4181830705f6) (q (ReplayFast.packedGroup 6 0x14ec2b08577007a01f4101802300ba193a011c7d9004618e417d87cb02e501f6001801b085a11542b684b90ac61bd441c881f0ac215dc308861d00bb0fe40b98409105e06e2011c4790fb2068c31c818b02b2048431b401b807a000c058805d014e19442dd86b30c3e10e401580ab0036111c011860106420ad425784730c7605fc05c807d0db60f5c24183e307d606ec173833f050a0be403b878505721a7410483b3017e125c2bd86f50a76231205fc1ef076611cc0c0843907ee100428081dd043a0d6c04b809309fe13b4063407d891e11d423b823d0fed008e0a9800301aa006c055805d014e194421c802b0c3e00f4058828d0c76046405c80bf023209b425b8479088e16f424783eb0376183419f828505f20904388807700460ae41ca838f0299007e17d834f06a2030200dc03d00ba029c06886010ca210e401583210dbe0d1400186b30d0e16ec23f801f095e060423988050b0615ec27586f50c761e2c426867300fa04c43ac84c3003613d42b380db0db60e941ab81f509920abc14a827b07b60c4206dc82307ce06f411e40d182a6007e02e80a701560a8c328803d08f2007a05fc48700b1007e00186df07f21acc2dd803d0c7602fc2c1857b0afe12e427586f50a0a02d405d80970126130c25884fd01a21bfc106801f0f760a540aa86da81a31b7c34385bb035200fc253821e817f0fe421c802b068a000c3448409082611c405f809703ad02fe27180b48157017405386510d6616ec36680ab0706000c04d8279087202d440b84cf067607a2055c05d014e1b3402e80a70ca2000c04d86df07f202a426780b4815310e437c857710c21f02053c03d0112102c21b843906ba0d4c30383c1036207c412884610c86029c325405d80ba020e30f87d90c7501760c6803d088a02240d3840b086a10dc02e80830152035405540a9834e027c39a82ad0c1e18642f280a784e61c74409409f8c3a1f6431c40838c2e0ab418c405d893e02a4231861707820c6201ec083007a10e4216865300ba00f421c808306b2194a041c03d085a020c371805d010600f4216808584ae1b8a041c1a7010601bc0ec4083807a10d40ed83a8800702fc001842d0872020c1ae83530ca20b340d984150c0d020e04280bf000610b421581a510ca020c04f8825041e050c0a7409f800602fc0d28085085a10dc21a809e810b02fc001842d087210d40428651034a029a042c0bf000610e40ce80bf0366000c21a8084817f000c21684390b920b7405f85e0813f10ac1468865013e020c06881430469027e257842b10ca020c0e2809e81a31a6406d8150817f0ab42e240a9858a036a053c08501a21b8a042c42b10ca020c042809f8856117c2ff80a7059a14f42338125043102160e4810280df02fc25188ca800701bc04f8083007a02242f085c50b8e000c1d583b10bbe05fc2ee4003810a172c0ab85c9030202242f0803d00560d142e385c50f2615842b186f90aee19cc3c588050f6a177c0bf80030bb9027e2e1807b80f61792042c0850106027a042c06f0bca027c03dc1af010a01ec3a68554813f01bc14840038a7615dc1d885cd0ba6161402a84b1098e137c29684cd045205ac09a800301f603fc04f80a902ed01be03781c50b9618243a18624815b15dc37c80e301c21e3c0c9409d86020c3c078406f82ae00f4127806f0afa03ac22983ab076202b42ef85dd0b8e05fc2e2406f849e055c04e803d027202b43c985630a76158437c806f01ca0c3c06f413984b204e2072c03d015a1e4c2b1853b0dea158437c81f301bf11e412c86070c16181406f84990812103c1fc83ff0c3a0dc4085822681bf080c19c80e5032603342098183092e1a241fb8206815b0eac1d8847904b2181430e861b024e089a04ec03d0b8e055c2e4824f08f200ac2e2819f0232037c1368149106e123c2ee83d707d623641d883730ac2158c28c86f50a7623142e880ad0bb20cec04e8844815b183419f8285058602b43b182b10bbe082402242a5819e074a127c089049d07ce0f983db10b904e630281390c3501be0378259835e02143a0807b0e9a1522037c203007a11e401583450c0e16343058605098612c409c852d0c3623641d885610ac614ec114861d044e042c037855907fe11c424b422780f602142a5815b06d6089a114c6f907f208a4344419f811200f4127847902ae00ac2e485850b9a17142e3811904da052441b848f0bba0f5c1f588d907620dcc2b0856305ce15dc37a853b033e03c2127c61f0eee17820bfc3bd02fd053e06a81c50cfa06940a742338896013a0bec46d02f901d62248074843f10f43764045886a011210cc2cd0649075621783d4839700cc28641bd86361dfa061c31d01850686224836882ff0d8c1c9415782fe055a0cfc30f03e621720bfc1a50395055e12c85c482ab0bec41b414f896a062c03d888882930c7c10f404982fa126441781bc807b02240ab86e3009211542b186f50ada12e42b085770d6e1a2c2df803d0ca602dc050411f89e6064a05bc02b068a02d404d8097098e14a441d849902fe0c3c3e540a188aa15b425c802b068a1dac22a85630dea15842bb81d4812b11542b186f50ac21be40b984130822064c04b862e807b05a40ab804901121b8c22a856d0972068c04a86e1027e11240d080910c7a04640a4803d016d02560b481570092) (ReplayFast.packedGroup 6 0x20c00e40ef848e005c006801503be078c15040eb88e6125a063c47b018d03a627b8510809f111c02740e58006175a00fc44f003d0386193849081bf12442468477047d036e15d887a8197111c0d6841a819300fc0f68220817306043e040b7859604f424540af8c4a1f6430440ab8bca1f642f340a58392071c2f540a388ae1bec3e0408981920e02041c185000901f621f80b880eb00fc00e406390ca01260d1858e807b1a9401e404585ea03ba01ec6790b5a1c92018c137021100be00180310bad00ae00780070add002e00f806f005e002c191814b063a032c0b8863a803b06440c981310eb1002e037802f003e007401580490ca210e400586d5010a1b3415e887b03f2032c3c0400b80de00bc00e801f008a123c1678049011618040e2863b095e0f8c1f581bb007a0c4c005811502b61fac02ec1d300b6096a024c01f01050116167831d084a1e54065403d8b7a029c2108425083500be024801f803a00bc00f844305921c0200fc01f00ea00ba00fc03d06a6022401586470d76026c00f804500ba0cc40704045803a0a2c017401f816e007a01ec02f055a007401784450356225c18c80890fb218c2017c01d005602c4017806300fa0b5401e84430146228c10482130c32011413f824d011617940e284af08f21c441b3841a808b1874305858d0c22186c46687bb008a150c2a7857d10f209c41ed8788814701f401e801d005e110c16a8729100601fc051808d0a95028e13f8105085211d423b84850f42005a01ec01d00fa0b54031802b016200f41a986190c2e181c042c33101c900f622281a71006202440e803d0289018e017801d00fa0b6c18e8843084a11d423b802980520a840fc826880b3109c1b580a6805f18840e381c9005e12ba01ec1a7088a2074031817b015e0fea00fc6c5073e022200ec01f014600f405180a5003a01bc00f84790c7604643c0826d029500f604284ae803b01bc00e82a3003e16f401580b100061b0c1a0831d0576029c1508059104600f41b3826b04660cfc29280770bdd016600f801d054601bc00183410d860aec0458601063a0a844318255091e11e40a9401d81be12bc00f882500b21b5400e81c501b61b0a02cc06f00b2007c05586c3063a18ec1f38127106e138414e803c81bf016400f882500de11e406f86d5003a1b0c3c0814b0c76049c13640df803e01bc02c80ab0d860c74040863a80b3029400f86cd104a016436a801d0d860cc401580df0ca2039604d80e181ea1f04177884a80b3028c02c84af003e02160e280da80b301bc052801f0db61a7401586cd104a11e405586c3063a021424781a30ca2026c02c86df0c7616f425b83e307d606ec046807f04810166116841100b1029600f861e8147007c024405984160aac3de401f803e016403ac1b102ea06540c5807f0145016600f81750097000c318401f805601bc025858f0162000c30a801f01c212ba00fc27f088611e402c801f0e21016615f844304fe093423c88031146106c0d68216809701bc015804b00ea016201ec42508ea11dc01e40758162185c21b80890c2a11e40e6884300ea0294467404b80de00ac025805980b212ba071c51904ed016602c80e181161a0202ec3a101121af202cc05900b9012e30784790096210c05880750c0e0d4c30c861701360cc407a884b0a1e221a03ac445034e200c432881d0202106a025c0b100960d4c02e404b88f2111402581a71006073c432881d004e02bc08085270d2204b403a81671012127c17140df8346021603f83ce80df01bc042812281b7022c300408580de0212068c08d00fe0062063c47d04d502e604d80b88183022c2f340b98df2146405c40bf8aee1be423981d10f1501be05b806f0c42065403f808d0ae102e645287c0816f071c25781c905e20d1a053c0291161027603f808d0aa901be03e809d086a10e400186c100de191a04ec09d00f9028600186c0813b02240d887410c6101b604d86f9015201b406640998bee025602687e880fb000c30a405d8112185202cc0030911012600186c2807b09ac150402b800600ac01e86c3010e178201ec1b305f900ce11f848e805700ac0438003005600c633b86148057000c2eb86ef0b89008e046807f0add007e082841a803700cc018838c8007000c011801a8007007c00d842d000611542b186f50ada12e42b08577038a207c41c86090cb619ec3ec80b70c7d007e00d801f004710b400184550ac61bd42b684b9103e20e4001842d08aa15b42b085770406158c37a84b900560d1401e847f0091007e011803d08f2006c216800308aa158c29d86f50ada12e42b08577005602c414680d5016a207c41c8091040602dc04a801f00ba188c324817f02321934373826d00fa0164247407d87ae0fac462881b0c860cfc03e405d8346112445a401f88f2181c30284490422185c00f848f07c6017204ac099013a1f7203ec2c30a990176247883707ae0fac30d845b07621ea40f7833f050a1e143074023807a006c216800308aa158c37a85610aee1be4015834508fe008c101802f00ba068c1a680e900fa1a0c050407d885a11542b086f901d215dc101853f07f202541d5810680bb1d3442881b502fa05ca011c01b085a000c22a85630dea15b425c85610aee207c41c8023040602da011c01b085a000c22a85630dea20e42b684b9103e))) (q (q (ReplayFast.packedGroup 6 0x27625a809c820f021c2e14039802200e2082c3c90ec102f63e28138816f009c24640998c62026405e86c4813302dc245849108ea11dc2cf8329013102de05e86c507d60f8c2cf8477016e02662fb8099038a197a05ec099017903de11c824507d902662d486750016045404c86c5020a11dc39d848d05ce1afc17d81430e7215842b585770a6a03da04cc1c90131041636284790d8a122c46483e30b3d0136026868880bb050c09e8052808312f4020404b82ba0f8c0b7403d80b2013a013c05d004e049c025401d807a007207fc03d03d503ce01e872481c700f42584079807a130a02ac03d00a901d601e875880df00f437f4063821601843d881cc80bb002c001806307ca108c1be83a3004e11e432f861500ba1ac422c406388ee11d4029402788ee11d4211826b00c601bc013811700fe036a037c47508ee009c00a80170069018e1c083e500a7005400b800d006900f601e842d00e900f6037800b007a0eac0318231045e08ac029826304ca097c00186a10272022c2f9871907ae0714386865a80c7002c031856b0a6a0a4a031c7e3007b018c347807900160ed4216803d0d4e049201ec07900c61a3c00583b5085a114c2b0856b0a3215dc2838787082211cc32d807900c61a3c00583b5085a08c4117822b00a6098c130825f043a0a9c0f7803d0d42017c13f8107026101e6118822b045e014c22e8611021218b2031c07900c601243084079801610ac03ac0790405018e03a86a500061a84005842d04c60984046807f006a018c07f878d00521584071842880eb002c00186a1028a01d413f80870ba6023403f80f3020a011a0a2c2bd026e1a9421880fe815b10e405640eb887203aa080c439020100a609b802881070cfc0414143862a020a09fc2bb010504f618f808282770c840414139863a020a09bc2cf01050496131826508d6125207fc29304a614ca014c42508ea11dc01440f380be01d407940838106000c04586bc81070bdc04140e9849607dc074827481a3012407f40c386ce0492041c00b0186198c041808b04f9030e04186d70c6a113c23c80d100260c5c32040a1857a0282014c0c3005104ce03180d3808a10a2041c0030d7901363f387308063058401840138026056c02680d2800f001c04140bf800e02fa065c0070195016600380588263001c20d412d800e16aa092c00703c90436003824081df001c0f140db800e08da053c0070bdd01a60038068813f021401d4035800e011c2b782370482090c08a803501de027a023c00b0f1a113c02380a705f60432053c007000615d42b684b90ac214fc0f181e5046e077c1208243014e1fa42aa81c5016a13542a487110c82020406d82cf0aa6157429b87bd013601142af410d800e000c2ba856b0a6a15b425c824303c2030c1a4870f065a157414d810c808f15c400185750392011a077c34505a6030c0774123868a1902064c26f01910456216800a80bb070402e404f809e0172065c0cb00b9016602c805c80db01b402e410b8f7e0172084c17f00b9041e0d6805c81bb037402e41058342017207ec0fd00b9040e25b805c81ff04cc02e40f58f2e0172076c37f00b902863b1805c810b04ec02e407584260172031c36b00b9018609f805c80bf111c02e4057877a0172024c3c300b90116224805c80770e6c02e40398732017201bc3830dd100ae1c7805c80330e5402e401186c60172007c3830899001e005806100be015c008872f000e021c2c34007807210cc22a856d0972001c2d7809b0169001e003805700c2017c008872f0576003c045803b006e0ac4022832d0072063442781d308da11cc2e0875d0b31004614680a0800f012401c8075082610cc22a85610aee126402f805700c200e403a80850b5e10cc008802b08aa15b425c8063000e003c00c833500061cbc15e85a1007206140c18011000e003c05d803f09e101d60088007001e027c008800f000e00e4015843308aa02142d78063057a168413f856b0a6a158437c801901da00e401d859d0b4a00dc03a85b9088e065c15c40ed802200e4219802b08aa151c2b64085807210cc008802b000e003c042801881130754010836e80c700e42198011009200ac22a80630022001c00780190b5e0216042803880c70044003800f013e00ec01b82b1065a15842bb80890e350126083803980c200e402f8011001e001c02b8003038a1cbc023c08b0aa900e62cb80630b2e017c02b80610b321124222844b0092066401c85c10022001c00780470392155201cc41d0071011e04580a0807316f4008800f000e16bc02e803900320cc40c5810b01da16dc39b81d50ad60f5c29a804681db20042c940398b7a017400780a1063a062c386810b07ae075401c85b68093165c024819a81430044003800f013f000c2ba4089888e1ae402e4043808607f202ec10502061b8423c80a100ba0c5c191832704ce18e40af807f01a5017608186e1020a017423c801f0f01017631c80f5020a040c3708479013e000c36080ff063a023403f81890e1a02042ad83eb01121fac0ad80ed00b9040e0e48102820f10cc01a41058cce0714081c0f50bfd0406239849881ff01fc25a808d0ab5020e1408299010503d6001808b0d810226334870d0386058c0ad83ee8107109c141808903c500761d383570866075422985610ac61be429d836f0042) (ReplayFast.packedGroup 6 0x172026c099107a002a01fc02f00160714002844f013211cc362842d0b52185406c8647007e1afc3e2804d11b215842b186f90aee213405c86730932038c02a852d09be0cf409a82eb030d01ae1d3861a80d302dc07340678116001201fc7c5007d011e0db80ef0045001e09e80f4800b0014003860280830a0403d4005803e18043c685610aee0104002806a803b10940444007800617dc08380ab014a000c2fb8023018203e400f8601013a062400385fd008217b42c485e9003a0f5c05e4005808e11e400185f70ac614ec2b0853f003e180400385fd00820d5c1d387c5000a1eec09f8137014d001e00380a90c06000c2fb80bf018a1a14140809700460d9c0e385eb08fa0384060825d019a070c0cc8222800f000c2fb801f0c02010403380f1012e021c011838106fa001c3c685610aee01a4035c8050bd501a604b80e1018e01cc2144067800617dc1b38022808f000c28b80670665010600f8601008e1e342b086f9000617dc2f281af0346170c2f4843300d201e42f581c7030202e430181930bf2024413f80a10046037403580df0f8a010203cc0eb0045011e001809d0bed008e043807f011a011c0114069803e180402f80790bf1010e067812d008601a200bc0030d89003600b800c814710cc05140fd812e02a41c0408985020a5c019407b884a0234009807a801b005400680470add019e0648066800b0224002407380e6001201fc03f0009025604a800481eb0b04002409d813a0012025c04b000903c609480048027004c002404380860012003c007000903be25a800481d7040c00240338066001206fc0df0009039e46080048103020400240e58e7a0012070c8010009036e136800481b31f6400240cd8fd60012065c15f000903261f18004818b0f8400240c182b6001205fc3e9000902f60b78004816f046c002409b821e001203ec119000901b604d80b50f3e133c1d1807d041201b2059c12b000902b60b68004814f19142fc4097824e0012027c2250bc6013c005844f01ca001404b85cb038a170c19387c501c20f342464097800a08942f1804f0016113c0728479012e004c18b87c501bd025e01180e4809f013c11285e2809f013c23c8096809f013c2ee80a701530f9c00240a780ca0392027c04f012f172c072808b0e0d013e002804f01ca17140818022809f002c072828d022a0d5c1d384510ac2158c29f853b000a022409b804f0f7a1742044c13900ca0b041eb83e300a60dbc0f380a880eb0364005407382b61fac3f68199028e06da032c139091d018e08e800480c3018c03080fc808309fc0204057885e1f842b0853f0f79013e2eb813f0bb1010609f80be807f009c09d88368077044c082403988f2009c3324005800618c404585e70282000c0024009812e02b419a80e6800b18c401c862508f2002c22780cd0076021c01f848f104603240028009011a18ac0858549031604140db403f80160bec18b813906461d4c2b2862b03f60a3c03f810a807700e43128631007600fc2438057000a0fbc12483d7019a188c005863711b2158c29d856d0972158437c83b108f2189c30282590b8e013c1b8836f0042010406d80b301f201d2027c0cd0c460d5420b83570f82013c3194057807e00e43128479047609140458072807f002c01d80390c4a113c05e870c807700e43128479091600e4312836d08f200ec06488c900e500ee01c862508f221aa01cc1c501de179a007c03f00e9001608b800b019a188c0438433001e18dc3f0862508f2123c2b080050c66033431185c7013615dc28c86f9001610cc313859107de09243758337067603c2002c1170c4a003c31b827f0016033431180870b8e10cc3f08479091e0f5c2b1853b076a189c2c8808d00fe152406580f906ae05943cf808901260012007c11f001e03040a0800b010e171c0668623089e009c24780b700ca05e43e2856100760494319400f819a188c00580870b8e09ac02b863d0f1a15ac29a85610aee11b401c8281040207fc10d844f07e2031400783f9105603ac19686250c5222ec03b85e7014e04fc18587b2818b017c31980cd0c46002c3c685610df2026c3c586250012152407a860480af00e420e808704360334005844f00ca15a42a280c50c4a123c00483d706f605e4080805f039a015c0c741018502086c0078893027e020c2928077014d031604385c700ca15842bb80cd0c460604239812f0c661a2402f4039850200e431e802708520de4247403983ce0804140800b0f1a11b42b0857700721894063842900220d9c096882d0c5100e606686230016021c2e3878d0ad6141c2b085770df20604339878b01d604040978091065a18cc15982b90072031409f406580ca002a097c0cd0c46002c3e086f90ac20192092c13f10f5047e3128117838a0302086c27f0842068c04387ab026103360018631019a1812085c11710b104161b38104819b068c3a680cc81df000c0458630819b01fc046854881930f7c10a40a9862e1e6204fc0b1010e00ba03dc28301dd00e609783a307e60e1402f80388077026c37c807d01520334104812f070e00ec1d1879e80f301ec2e1809b0f1a158437c856b0a0e14642c485ed086601f405480cd0dd608241c3833b066e01b41d1807910e6072c064811e80af004402b879b013e0432084c7c50919036e03f808d01b5)) (q (ReplayFast.packedGroup 5 0x18841d886dd0756005c09080ec80030014000800900160a1c00c8087009e11642b684b9038a196432a80af001e18fa004c00100260064005844f08f202340208021040a002400687c502720194092807f019200d401680530182132c056804300b6074c06c81330c1e186c02b8616801b11e4010851710da0324029400988f21d740df80cd019600d40968014800b019c00c40018032001400081a300a100060098005003a003410d8019001610b4012873706ae0e9c2b0856d0ad614fc29a801b00ce002c02881af009e12e40e28577085a0aa42278023017600ac014800900de01c4184800101e500a631f88c70245009600680190016113c02580390cca01f401080db00a61f14436401d8032007402781af00a10076005878d0ada12e402480510046062405d808505fd003600c800b026e04e4014800d003a00dc02c802f004a034a017c019026e00a409c803d0d92002c326808700da013a00ec01900ce003401481390016021c011804f02221d340d1864d003a00cc01784d30d9100be00c808305f201dc0e2803f0cca107c066803105490036033800b085a0ec422985630a7615842bb8029027204dc06c8065010e008c00e83d7009e0a840e281e706de0d5420b840f06ae034403c8661014618fa002c013001610b430d80050e720064014806507ae04e409b800b0c36027c2b1853b00460074150802f03ce04cc03587ae800b002c009844f0f1a15842b585770a6a0014407870f05f6042423c8608800b027c00c800508f211d423b800d06461e840238660800b002c00c844f00ba0714002810880bb027c00c861700161e342b582bd04fe013c005844f005e112c26882fb0f8a035a009c0130c41015606c8652801f008c05d80b501f2003a009c01900a20bcc0118067038a19ac03c80b300ea03dc235801280a31d34011404d810e178a025c003000e011e0e28066808703540284005864e001201fc2bd0e1500be00f80468057026c0254025884a0432010c32301e9006600180078016113c003847f09420262003c00b0d8a013400c8615007e197c21685a9000e19dc06c807d009e191c02a80db0d7e167c1d888d905ce100420185610ac61be42bb853b092e01c4209840f0322064c1b8836f012603ec01080ff01d1001e01f865f0d8a013423c800680330264005844f0f8a018c017803f0cbe185404a80b1100e1b1406c864700fa036c35f84790016001c02e83b111b2167c386856907ae151420383f900da1aec02f8083050a1c4414482f9011e01dc01282b900d200ac00c804280c71854362803f0cbe002c22780e50102018c06d87c500b90156090808101b6) (ReplayFast.packedGroup 3 0x18007010e0064002800102d10016002804f0392002400c80010d16002c1d58459004615b400d84b90d3e003c02a4001802601fc046800080130064004800d00221a2a009c015004d00260048011804200440128013002b009400b829f091d002600f8009001a005431080450346007200ac021002900060618000804f03f4000402581520002010c097000100760308000803700ec0004017804e0002008c01100010056076800080270e040004009801200340264009801a00043718653012e03b4004869f08b215b425c800e80030064000800d8392019a004c3b70d3e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  intro h24 h28 h30 h32 h44 h56 h58 h63 h74 h89 h90 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u31 := (R u32 (R u30 (R u24 Z1608 24) 30) 32)
  have u16 := (R u32 (R u30 (R u24 Z1620 24) 30) 32)
  have u64 := (R u32 (R u30 (R u24 Z1621 24) 30) 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1758,(R u56 (R u24 Z2869 24) 56),Z3977⟩,⟨(R u74 Z477 74),(R u121 Z2096 121),(R (R Z3179 u58 58) u64 64),Z4092⟩,⟨(R u65 Z840 65),Z2336,Z3653,(R u65 Z840 65)⟩,⟨(R u57 Z1248 57),(R Z2592 u122 122),Z3885,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1844 u44 44),(R u121 Z2937 121),(R Z3997 u20 20)⟩,⟨Z522,(R Z2164 u122 122),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4114⟩,⟨(R u90 Z905 90),Z2371,Z3724,(R u90 Z905 90)⟩,⟨(R Z1391 u89 89),Z2646,Z3916,(R Z1391 u89 89)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R u101 Z1898 101),(R u121 Z3027 121),Z4037⟩,⟨Z581,Z2253,Z3382,Z4135⟩,⟨Z958,Z2412,Z3786,Z958⟩,⟨(R (R Z1496 u89 89) u94 94),Z2682,Z3936,(R (R Z1496 u89 89) u94 94)⟩⟩,⟨⟨(R u71 Z328 71),(R u37 (R u7 Z1971 7) 37),(R Z3099 u122 122),Z4057⟩,⟨(R u7 Z716 7),Z2270,Z3524,Z4160⟩,⟨Z1060,(R u57 Z2506 57),Z3858,Z1060⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2786,Z3957,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1765,(R u57 Z2919 57),(R Z3983 u20 20)⟩,⟨(R u90 (R u74 Z483 74) 90),(R u121 Z2109 121),(R Z3205 u122 122),Z4098⟩,⟨(R Z859 u89 89),Z2344,Z3663,(R Z859 u89 89)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z2615,Z3897,(R u90 (R u74 Z1328 74) 90)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1869,(R (R u121 (R Z2945 u89 89) 121) u122 122),(R Z4004 u22 22)⟩,⟨Z535,(R Z2193 u44 44),Z3321,Z4118⟩,⟨Z909,Z2375,Z3754,Z909⟩,⟨Z1428,Z2650,Z3921,Z1428⟩⟩,⟨⟨Z187,Z1905,(R u121 Z3040 121),Z4042⟩,⟨Z628,Z2257,Z3388,Z4141⟩,⟨(R Z1017 u88 88),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3803,(R Z1017 u88 88)⟩,⟨(R u32 (R u30 Z1516 30) 32),Z2689,Z3943,(R u32 (R u30 Z1516 30) 32)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u71 Z1997 71) 101),(R Z3104 u122 122),Z4062⟩,⟨(R u71 Z739 71),(R u37 Z2278 37),Z3578,(R u71 Z739 71)⟩,⟨Z1112,(R u121 Z2525 121),Z3862,Z1112⟩,⟨Z1723,Z2798,Z3963,Z1723⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1791,(R u57 Z2924 57),(R Z3988 u20 20)⟩,⟨Z493,(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R Z3210 u94 94) u122 122),Z4104⟩,⟨(R u90 Z892 90),Z2353,Z3691,(R u90 Z892 90)⟩,⟨(R (R Z1363 u28 28) u31 31),Z2624,(R Z3901 u22 22),(R (R Z1363 u28 28) u31 31)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 Z1880 37),(R u57 Z3002 57),(R Z4008 u22 22)⟩,⟨Z546,Z2218,Z3328,Z4123⟩,⟨Z932,(R u63 Z2388 63),Z3759,Z932⟩,⟨(R u90 Z1435 90),(R u56 Z2658 56),Z3925,(R u90 Z1435 90)⟩⟩,⟨⟨(R Z295 u69 69),(R u37 Z1913 37),(R (R (R Z3073 u44 44) u58 58) u64 64),Z4047⟩,⟨Z644,Z2261,Z3437,Z4147⟩,⟨(R Z1021 u88 88),Z2473,Z3827,(R Z1021 u88 88)⟩,⟨(R (R Z1603 u96 96) u127 127),(R u101 Z2736 101),Z3948,(R (R Z1603 u96 96) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u56 Z2025 56),(R u63 (R u57 Z3117 57) 63),Z4083⟩,⟨(R u71 Z748 71),(R u101 Z2310 101),Z3613,(R u71 Z748 71)⟩,⟨(R Z1127 u94 94),(R Z2563 u58 58),Z3868,(R Z1127 u94 94)⟩,⟨Z1728,(R Z2803 u120 120),Z3968,Z1728⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1817,(R u57 Z2928 57),(R Z3992 u20 20)⟩,⟨Z500,(R u74 Z2152 74),(R (R u63 (R Z3234 u31 31) 63) u64 64),Z4108⟩,⟨(R u90 Z901 90),Z2362,Z3716,(R u90 Z901 90)⟩,⟨Z1374,Z2642,Z3908,Z1374⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 Z1891 101),(R u63 (R u57 Z3012 57) 63),(R Z4012 u22 22)⟩,⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z2222,Z3339,Z4129⟩,⟨Z945,(R u63 Z2398 63),Z3764,Z945⟩,⟨Z1447,Z2675,Z3930,Z1447⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1940 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4053⟩,⟨(R u74 Z683 74),Z2265,Z3495,Z4153⟩,⟨Z1051,(R u57 Z2493 57),Z3833,Z1051⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u56 Z2754 56),Z3952,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u74 Z467 74),(R u57 Z2067 57),(R u121 Z3138 121),Z4087⟩,⟨Z811,Z2325,Z3644,Z811⟩,⟨(R u71 Z1171 71),Z2573,Z3881,(R u71 Z1171 71)⟩,⟨Z1749,(R u63 (R u56 Z2811 56) 63),Z3972,Z1749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1760,(R u56 (R u24 Z2875 24) 56),Z3978⟩,⟨(R u90 (R u74 Z478 74) 90),(R u121 Z2100 121),Z3186,Z4093⟩,⟨(R u65 Z843 65),Z2340,Z3654,(R u65 Z843 65)⟩,⟨(R u57 Z1250 57),Z2594,Z3886,(R u57 Z1250 57)⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),Z1854,(R u121 Z2939 121),(R Z4000 u22 22)⟩,⟨Z523,Z2170,(R (R (R Z3314 u96 96) u120 120) u127 127),Z4115⟩,⟨Z906,Z2372,Z3742,Z906⟩,⟨(R u90 Z1422 90),Z2647,Z3918,(R u90 Z1422 90)⟩⟩,⟨⟨Z179,(R u101 Z1899 101),(R u121 Z3028 121),Z4038⟩,⟨(R u74 Z588 74),Z2254,Z3384,Z4137⟩,⟨Z964,(R Z2432 u127 127),Z3787,Z964⟩,⟨(R (R Z1498 u89 89) u94 94),Z2683,Z3939,(R (R Z1498 u89 89) u94 94)⟩⟩,⟨⟨(R u71 Z330 71),(R u37 (R u7 Z1973 7) 37),(R Z3100 u122 122),Z4058⟩,⟨(R u7 Z720 7),Z2271,Z3572,Z4165⟩,⟨Z1067,(R u121 Z2516 121),Z3859,Z1067⟩,⟨(R u101 (R u65 Z1703 65) 101),Z2788,Z3958,(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1773,(R u57 Z2921 57),(R Z3985 u20 20)⟩,⟨(R u90 (R u74 Z485 74) 90),Z2112,(R (R Z3206 u94 94) u122 122),Z4099⟩,⟨Z864,Z2345,Z3665,Z864⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2616,Z3898,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩⟩,⟨⟨Z88,(R u37 Z1873 37),Z2999,(R Z4005 u22 22)⟩,⟨Z538,(R Z2194 u44 44),Z3324,Z4119⟩,⟨(R u90 Z910 90),Z2377,Z3756,(R u90 Z910 90)⟩,⟨Z1429,(R u56 Z2652 56),Z3922,Z1429⟩⟩,⟨⟨Z188,(R u37 Z1906 37),(R u121 Z3041 121),Z4043⟩,⟨Z631,Z2258,Z3390,Z4142⟩,⟨(R Z1018 u88 88),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3806,(R Z1018 u88 88)⟩,⟨(R u30 (R (R Z1525 u22 22) u26 26) 30),Z2693,Z3944,(R u30 (R (R Z1525 u22 22) u26 26) 30)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 (R u71 Z1999 71) 101),Z3105,Z4063⟩,⟨(R u71 Z742 71),(R u37 Z2287 37),Z3579,(R u71 Z742 71)⟩,⟨Z1121,(R u121 Z2529 121),Z3863,Z1121⟩,⟨Z1724,Z2799,Z3964,Z1724⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1799,(R u57 Z2925 57),(R Z3989 u20 20)⟩,⟨Z496,(R (R (R Z2141 u10 10) u44 44) u58 58),(R u63 Z3225 63),Z4105⟩,⟨Z894,Z2356,Z3707,Z894⟩,⟨(R (R Z1364 u28 28) u31 31),Z2630,(R Z3902 u22 22),(R (R Z1364 u28 28) u31 31)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R Z1888 u5 5) 37),(R u57 Z3003 57),(R Z4009 u22 22)⟩,⟨(R (R (R Z567 u10 10) u16 16) u28 28),Z2219,Z3331,Z4126⟩,⟨(R (R Z938 u20 20) u23 23),Z2389,Z3760,(R (R Z938 u20 20) u23 23)⟩,⟨(R u90 Z1436 90),(R u56 Z2659 56),Z3926,(R u90 Z1436 90)⟩⟩,⟨⟨(R u7 Z315 7),(R u101 Z1932 101),(R (R (R Z3074 u28 28) u58 58) u64 64),Z4048⟩,⟨(R Z647 u69 69),Z2262,Z3439,Z4148⟩,⟨(R Z1022 u88 88),Z2482,Z3829,(R Z1022 u88 88)⟩,⟨(R (R Z1604 u96 96) u127 127),(R u101 Z2745 101),Z3949,(R (R Z1604 u96 96) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u56 Z2028 56),(R u63 (R u57 Z3118 57) 63),Z4084⟩,⟨(R u71 Z749 71),(R u101 Z2311 101),Z3620,(R u71 Z749 71)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z2565 u58 58),Z3874,(R (R Z1128 u88 88) u94 94)⟩,⟨Z1729,Z2806,Z3969,Z1729⟩⟩⟩,⟨⟨⟨Z35,Z1818,(R (R u57 Z2929 57) u58 58),(R Z3993 u20 20)⟩,⟨Z503,(R u74 Z2156 74),(R (R u63 (R Z3235 u31 31) 63) u64 64),Z4109⟩,⟨Z902,Z2365,Z3719,Z902⟩,⟨(R Z1388 u89 89),Z2643,Z3912,(R Z1388 u89 89)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 Z1892 101),(R u57 Z3013 57),(R Z4014 u22 22)⟩,⟨(R (R (R (R Z572 u10 10) u16 16) u28 28) u44 44),Z2250,Z3351,Z4132⟩,⟨Z947,(R u63 Z2401 63),Z3776,Z947⟩,⟨(R Z1473 u31 31),Z2676,Z3933,(R Z1473 u31 31)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1941 101),Z3085,Z4054⟩,⟨(R u74 Z685 74),Z2266,Z3500,Z4155⟩,⟨Z1054,(R u57 Z2497 57),Z3835,Z1054⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u56 Z2765 56),Z3953,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R u57 Z2070 57),(R u121 Z3149 121),Z4088⟩,⟨(R u1 Z814 1),Z2329,Z3645,(R u1 Z814 1)⟩,⟨(R u71 Z1172 71),Z2586,Z3882,(R u71 Z1172 71)⟩,⟨Z1752,(R (R Z2856 u120 120) u127 127),Z3973,Z1752⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1761,(R u56 (R u24 Z2878 24) 56),(R (R Z3980 u20 20) u22 22)⟩,⟨(R u90 (R u74 Z480 74) 90),(R u121 Z2102 121),Z3187,Z4094⟩,⟨(R u65 Z847 65),Z2341,Z3656,(R u65 Z847 65)⟩,⟨(R u57 Z1251 57),Z2601,Z3895,(R u57 Z1251 57)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),Z1865,(R u121 Z2940 121),(R Z4001 u22 22)⟩,⟨Z525,Z2188,(R (R (R Z3315 u96 96) u120 120) u127 127),Z4116⟩,⟨(R u90 Z907 90),Z2373,Z3743,(R u90 Z907 90)⟩,⟨(R u90 Z1423 90),(R u56 Z2648 56),Z3919,(R u90 Z1423 90)⟩⟩,⟨⟨Z181,(R u101 Z1901 101),(R u121 Z3029 121),Z4040⟩,⟨Z597,Z2255,Z3385,Z4138⟩,⟨Z966,Z2435,Z3789,Z966⟩,⟨(R u32 (R u30 Z1503 30) 32),Z2687,(R Z3940 u20 20),(R u32 (R u30 Z1503 30) 32)⟩⟩,⟨⟨(R u71 Z331 71),(R u37 (R u7 Z1974 7) 37),(R Z3101 u122 122),Z4059⟩,⟨(R u7 Z723 7),Z2275,Z3575,(R u7 Z723 7)⟩,⟨(R Z1072 u69 69),(R u121 Z2519 121),Z3860,(R Z1072 u69 69)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z2796,(R Z3960 u20 20),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1787,(R u57 Z2922 57),(R Z3986 u20 20)⟩,⟨(R u90 (R u74 Z486 74) 90),Z2117,(R (R Z3207 u94 94) u122 122),Z4100⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z2346,Z3666,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1341,Z2618,(R Z3899 u20 20),Z1341⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 Z1876 37),(R u63 (R u57 Z3000 57) 63),(R Z4006 u22 22)⟩,⟨Z540,Z2205,Z3325,Z4120⟩,⟨Z913,Z2382,Z3757,Z913⟩,⟨Z1430,(R u56 Z2653 56),Z3923,Z1430⟩⟩,⟨⟨Z287,(R u37 Z1907 37),(R Z3050 u127 127),Z4044⟩,⟨Z635,Z2259,Z3427,Z4144⟩,⟨(R Z1019 u88 88),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3823,(R Z1019 u88 88)⟩,⟨Z1590,Z2722,Z3946,Z1590⟩⟩,⟨⟨(R u71 Z369 71),(R u101 (R u71 Z2000 71) 101),(R u63 (R u57 Z3106 57) 63),Z4080⟩,⟨(R u71 Z745 71),(R u101 Z2304 101),Z3589,(R u71 Z745 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R u121 Z2532 121),Z3864,(R (R Z1123 u88 88) u94 94)⟩,⟨Z1725,(R Z2800 u120 120),Z3966,Z1725⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1813,(R u57 Z2926 57),(R Z3990 u20 20)⟩,⟨Z497,(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R u63 Z3232 63) u64 64),Z4106⟩,⟨(R u90 Z895 90),Z2358,Z3708,(R u90 Z895 90)⟩,⟨(R (R Z1366 u28 28) u31 31),Z2636,Z3905,(R (R Z1366 u28 28) u31 31)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u101 Z1889 101),(R u63 (R u57 Z3010 57) 63),(R Z4010 u22 22)⟩,⟨(R (R (R (R Z569 u10 10) u16 16) u28 28) u44 44),Z2220,Z3333,Z4127⟩,⟨(R (R Z940 u20 20) u23 23),(R u63 Z2392 63),Z3762,(R (R Z940 u20 20) u23 23)⟩,⟨Z1440,Z2661,Z3927,Z1440⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u8 8) u23 23),(R u101 Z1937 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4051⟩,⟨Z652,Z2263,Z3446,Z4150⟩,⟨Z1041,Z2488,Z3830,Z1041⟩,⟨Z1659,Z2748,Z3950,Z1659⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z2033 u8 8),(R u121 Z3136 121),Z4085⟩,⟨(R u71 Z751 71),(R u101 Z2317 101),Z3633,(R u71 Z751 71)⟩,⟨(R u71 Z1167 71),(R Z2566 u58 58),Z3875,(R u71 Z1167 71)⟩,⟨Z1732,(R u56 Z2807 56),Z3970,Z1732⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1839 u44 44),(R u121 Z2935 121),(R Z3994 u20 20)⟩,⟨Z512,(R u74 Z2158 74),(R (R u63 (R Z3236 u31 31) 63) u64 64),Z4111⟩,⟨Z903,Z2367,Z3721,Z903⟩,⟨(R Z1389 u89 89),Z2644,Z3913,(R Z1389 u89 89)⟩⟩,⟨⟨Z141,(R u101 Z1895 101),(R u57 Z3014 57),(R Z4015 u22 22)⟩,⟨(R u74 Z574 74),Z2251,Z3352,Z4133⟩,⟨Z948,Z2404,Z3780,Z948⟩,⟨(R (R Z1494 u89 89) u94 94),Z2677,Z3934,(R (R Z1494 u89 89) u94 94)⟩⟩,⟨⟨(R u71 Z322 71),Z1958,Z3096,Z4055⟩,⟨(R Z702 u94 94),Z2268,Z3501,Z4156⟩,⟨Z1056,(R u57 Z2499 57),Z3837,Z1056⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u56 Z2767 56),Z3954,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R u57 Z2074 57),(R u121 Z3150 121),Z4090⟩,⟨(R u1 Z823 1),Z2330,Z3651,(R u1 Z823 1)⟩,⟨(R u71 Z1174 71),(R Z2589 u122 122),Z3883,(R u71 Z1174 71)⟩,⟨Z1754,(R u56 Z2862 56),Z3974,Z1754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1763,(R (R u56 Z2880 56) u64 64),(R Z3982 u20 20)⟩,⟨(R u90 (R u74 Z482 74) 90),(R u121 Z2106 121),Z3198,Z4097⟩,⟨(R u65 Z849 65),Z2342,Z3658,(R u65 Z849 65)⟩,⟨(R u57 Z1253 57),Z2613,Z3896,(R u57 Z1253 57)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1868,(R u121 Z2942 121),(R Z4003 u22 22)⟩,⟨Z529,(R Z2191 u44 44),Z3319,Z4117⟩,⟨(R u90 Z908 90),Z2374,Z3746,(R u90 Z908 90)⟩,⟨(R u90 Z1424 90),Z2649,Z3920,(R u90 Z1424 90)⟩⟩,⟨⟨Z184,(R u101 (R Z1904 u69 69) 101),(R u121 Z3039 121),Z4041⟩,⟨(R Z621 u5 5),Z2256,Z3386,Z4140⟩,⟨Z1005,(R (R Z2456 u44 44) u64 64),Z3791,Z1005⟩,⟨(R u32 (R u30 Z1504 30) 32),Z2688,(R Z3941 u22 22),(R u32 (R u30 Z1504 30) 32)⟩⟩,⟨⟨(R u71 Z332 71),(R u101 (R u71 Z1988 71) 101),(R Z3102 u122 122),Z4060⟩,⟨(R (R Z728 u16 16) u31 31),Z2276,Z3577,(R (R Z728 u16 16) u31 31)⟩,⟨Z1109,(R u121 Z2523 121),Z3861,Z1109⟩,⟨Z1712,Z2797,(R Z3961 u22 22),Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1788,(R u57 Z2923 57),(R Z3987 u20 20)⟩,⟨(R u74 Z488 74),(R (R Z2138 u44 44) u58 58),(R (R Z3209 u94 94) u122 122),Z4103⟩,⟨Z891,Z2347,Z3670,Z891⟩,⟨(R (R Z1362 u28 28) u31 31),Z2623,(R Z3900 u20 20),(R (R Z1362 u28 28) u31 31)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 Z1879 37),(R u57 Z3001 57),(R Z4007 u22 22)⟩,⟨Z541,Z2217,Z3327,Z4121⟩,⟨Z917,(R u63 Z2385 63),Z3758,Z917⟩,⟨(R u90 Z1434 90),Z2655,Z3924,(R u90 Z1434 90)⟩⟩,⟨⟨Z293,(R u37 Z1910 37),Z3052,Z4045⟩,⟨Z641,Z2260,Z3432,Z4145⟩,⟨Z1020,Z2464,Z3826,Z1020⟩,⟨Z1591,(R u101 Z2729 101),Z3947,Z1591⟩⟩,⟨⟨Z387,(R u56 Z2023 56),(R u63 (R u57 Z3116 57) 63),Z4082⟩,⟨(R u71 Z746 71),(R u101 Z2307 101),Z3604,(R u71 Z746 71)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z2562 u58 58),Z3866,(R (R Z1124 u88 88) u94 94)⟩,⟨Z1726,(R Z2802 u120 120),Z3967,Z1726⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1814,(R u57 Z2927 57),(R Z3991 u20 20)⟩,⟨Z499,(R u74 Z2150 74),(R (R u63 (R Z3233 u31 31) 63) u64 64),Z4107⟩,⟨(R u90 Z899 90),Z2361,Z3712,(R u90 Z899 90)⟩,⟨(R Z1367 u31 31),Z2641,Z3906,(R Z1367 u31 31)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 Z1890 101),(R u63 (R u57 Z3011 57) 63),(R Z4011 u22 22)⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z2221,Z3335,Z4128⟩,⟨Z944,(R u63 Z2394 63),Z3763,Z944⟩,⟨(R Z1445 u96 96),(R u56 Z2664 56),Z3928,(R Z1445 u96 96)⟩⟩,⟨⟨(R u71 Z319 71),(R u101 Z1939 101),(R (R (R Z3076 u28 28) u44 44) u58 58),Z4052⟩,⟨(R u74 Z679 74),Z2264,Z3467,Z4151⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),(R u57 Z2490 57),Z3831,(R (R (R Z1046 u5 5) u22 22) u23 23)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2753,Z3951,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u65 Z424 65),Z2064,(R u121 Z3137 121),Z4086⟩,⟨(R Z808 u96 96),(R u101 Z2320 101),Z3635,(R Z808 u96 96)⟩,⟨(R u71 Z1169 71),(R Z2567 u58 58),Z3880,(R u71 Z1169 71)⟩,⟨Z1734,(R u63 (R u56 Z2808 56) 63),Z3971,Z1734⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1842 u44 44),(R u121 Z2936 121),(R Z3996 u20 20)⟩,⟨Z515,(R u74 Z2161 74),Z3302,Z4112⟩,⟨(R u90 Z904 90),Z2369,Z3722,(R u90 Z904 90)⟩,⟨(R Z1390 u89 89),Z2645,Z3914,(R Z1390 u89 89)⟩⟩,⟨⟨Z156,(R u101 Z1896 101),(R u57 Z3015 57),Z4034⟩,⟨(R u74 Z576 74),Z2252,Z3353,Z4134⟩,⟨Z952,Z2409,Z3784,Z952⟩,⟨(R (R Z1495 u89 89) u94 94),Z2681,Z3935,(R (R Z1495 u89 89) u94 94)⟩⟩,⟨⟨(R u71 Z327 71),(R u37 (R u7 Z1962 7) 37),Z3097,Z4056⟩,⟨Z705,Z2269,Z3505,Z4159⟩,⟨Z1058,(R u57 Z2503 57),Z3854,Z1058⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2784,Z3955,(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R u121 Z2093 121),Z3158,Z4091⟩,⟨(R u1 Z827 1),Z2333,Z3652,(R u1 Z827 1)⟩,⟨(R u71 Z1175 71),(R Z2591 u122 122),Z3884,(R u71 Z1175 71)⟩,⟨Z1755,(R u56 (R u24 Z2863 24) 56),Z3975,Z1755⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
