import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s1565726 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 89464347826477860678582280) (lf 1531274456747098132) (lf 141304358887647)) (node (lf 11879456905) (lf 132503030849709) (lf 69825498701915) (lf 3522857)) (node (lf 119307280507029) (lf 69823350956079) (lf 1071984270166769830) (lf 3408225)) (node (lf 106113677910169) (lf 48933703852101) (lf 1144045712696983726) (lf 117658213859356))) (node (node (lf 13221601413) (lf 1053937981860438178) (lf 122060287959190) (lf 17248952513)) (node (lf 1946329107) (lf 3691405331) (lf 1144037465621479582) (lf 3359035)) (node (lf 120409073885339) (lf 140200686117039) (lf 15638257865) (lf 3539303)) (node (lf 3422871587) (lf 1925325) (lf 9445818464107210014896) (lf 1753174))) (node (node (lf 110512261111941) (lf 4228259887) (lf 15101272279) (lf 3547567)) (node (lf 47832447049751) (lf 12282282134) (lf 123710025113761) (lf 3408201)) (node (lf 2214846487) (lf 35737953509409) (lf 893035) (lf 3449251)) (node (lf 56627600613411) (lf 13758931085) (lf 8523800679) (lf 131954818023496))) (node (node (lf 385041) (lf 8781505959783715651750) (lf 1810525) (lf 3326231)) (node (lf 1253401) (lf 103366643761306) (lf 1603340847951921188) (lf 3473749)) (node (lf 14966841503) (lf 630853) (lf 69826572574823) (lf 3539327)) (node (lf 127005875364007) (lf 132506252353741) (lf 8523833435) (lf 127005875364007)))) (node (node (node (lf 10872832132) (lf 1044931881915957412) (lf 1761367) (lf 140754603065566)) (node (lf 14027202705) (lf 97318390276241) (lf 69825364451415) (lf 3457325)) (node (lf 88520954912905) (lf 69823216705567) (lf 7047274569) (lf 3539297)) (node (lf 123705863938201) (lf 99135754527527676485877768) (lf 62129856913457) (lf 1376296))) (node (node (lf 7231862348606289805445) (lf 11068532859376786292748) (lf 1777753) (lf 3187075)) (node (lf 10182728842672787832836) (lf 34638441930791) (lf 53332690018337) (lf 3375425)) (node (lf 10478164982626875768844) (lf 140200551866551) (lf 132506789159081) (lf 3375473)) (node (lf 93469629776035) (lf 5436448837) (lf 9445818463007429755056) (lf 2080894))) (node (node (lf 110512261243017) (lf 4228243495) (lf 15101272265) (lf 3195149)) (node (lf 100615582834835) (lf 31339772715033) (lf 9445746397716005191888) (lf 3539273)) (node (lf 6375596059) (lf 11806208975238511067168) (lf 7584194637) (lf 3391869)) (node (lf 56628003266595) (lf 1712209) (lf 7986798647) (lf 131955757547606))) (node (node (lf 1433759) (lf 62126769446959) (lf 6241869853) (lf 3490073)) (node (lf 18143619751945) (lf 103916399599773) (lf 1892455) (lf 3408215)) (node (lf 53330676293663) (lf 1630279) (lf 13503584176538450182190) (lf 100065759117336)) (node (lf 1035927981531652258) (lf 123709085524113) (lf 25502367836) (lf 1035927981531652258)))) (node (node (node (lf 2483134469) (lf 32438747504683) (lf 103366625961301253300994070) (lf 140203706269886)) (node (lf 1812111379) (lf 132503030833297) (lf 123710025195735) (lf 3359031)) (node (lf 972865490711134344) (lf 96114251522628260181950494) (lf 57731273269289) (lf 3457381)) (node (lf 106113677861009) (lf 8560262142083443769540) (lf 13577312605488510992432) (lf 131952670539816))) (node (node (lf 40134926082057) (lf 130304812884133) (lf 53332287348809) (lf 3260675)) (node (lf 85771907383428) (lf 93696104730989123407855638) (lf 12986944728738600517712) (lf 3506497)) (node (lf 121506572181645) (lf 140200551833759) (lf 7449960491) (lf 3482023)) (node (lf 3020234789) (lf 6241755205) (lf 974899) (lf 126456051843126))) (node (node (lf 900812294652502148) (lf 12819243183) (lf 1008925627905540248) (lf 3244303)) (node (lf 118209782161559) (lf 11585104751532957909034) (lf 9445746397715736690848) (lf 3260747)) (node (lf 10805829783) (lf 869299194305052832) (lf 7315497005) (lf 3506557)) (node (lf 100616656707747) (lf 62128917192777) (lf 1908953) (lf 139653412798566))) (node (node (lf 2214731785) (lf 62126769446957) (lf 761933) (lf 3522845)) (node (lf 48930482233353) (lf 1564735) (lf 108203214782563297027211302) (lf 3539287)) (node (lf 53330676293661) (lf 179227241136199) (lf 132507192058031) (lf 123155503644696)) (node (lf 22542605918217) (lf 712787) (lf 69827243663455) (lf 22542605918217)))) (node (node (node (lf 10000343173) (lf 10994736874783114616866) (lf 122610110881943) (lf 141304358904033)) (node (lf 10403111059) (lf 132504104607889) (lf 140202833862815) (lf 3506487)) (node (lf 50031738724379) (lf 140200686117051) (lf 62129453998121) (lf 3408231)) (node (lf 8265006124671624773776) (lf 8560262142083443769480) (lf 132507192107217) (lf 1490998))) (node (node (lf 92918464454789) (lf 8707709976289488486540) (lf 6510288921) (lf 3350935)) (node (lf 30238650343447) (lf 105015642742935) (lf 123710025212121) (lf 3227975)) (node (lf 8117414157133615939732) (lf 1581121) (lf 16040943787) (lf 3473779)) (node (lf 95119098552453) (lf 14027432133) (lf 811091) (lf 123158187999296))) (node (node (lf 112710479126669) (lf 16040452267) (lf 14967087323) (lf 3195157)) (node (lf 118209782210711) (lf 855787295844155546) (lf 811043) (lf 3342673)) (node (lf 12819095707) (lf 1153027620096835744) (lf 130307833036972) (lf 3408255)) (node (lf 127005875314855) (lf 12396644407632368042000) (lf 1007723) (lf 127005875314855))) (node (node (lf 5436219409) (lf 91880723694654925561987088) (lf 123160135155916) (lf 3375401)) (node (lf 84628054252200188107210760) (lf 69823350956091) (lf 131407143297191) (lf 3277151)) (node (lf 53330676293649) (lf 15436792007) (lf 1144046262788374758) (lf 92369446043676)) (node (lf 31338833158153) (lf 5839151123) (lf 14093884496544902529086) (lf 31338833158153))))) (node (node (node (node (lf 1204357) (lf 89464347826477860678565896) (lf 1531272257321074708) (lf 141304358887615)) (node (lf 14026940553) (lf 106114751783081) (lf 69825498701911) (lf 3195179)) (node (lf 88520954929289) (lf 69823350956063) (lf 130857387475110) (lf 3440993)) (node (lf 123705863954585) (lf 57729796874309) (lf 1974385) (lf 126454307012636))) (node (node (lf 11074183301) (lf 1053944579064422562) (lf 118761685827734) (lf 17248821441)) (node (lf 1946361877) (lf 3959840803) (lf 1144036915530088606) (lf 3391803)) (node (lf 981871590655615122) (lf 140200686117023) (lf 15638257833) (lf 3359083)) (node (lf 6644129827) (lf 1925339) (lf 8892402629997261095088) (lf 1835104))) (node (node (lf 92919001391241) (lf 7449485359) (lf 14564384969) (lf 3178761)) (node (lf 10256632915856673923090) (lf 104465886920854) (lf 123709890961617) (lf 3424585)) (node (lf 4228128799) (lf 1441187619047669808) (lf 7315742765) (lf 3187075)) (node (lf 30239724216359) (lf 15906611405) (lf 8523800663) (lf 139651399532616))) (node (node (lf 148437157003280) (lf 1450033) (lf 6510321755) (lf 3375385)) (node (lf 18143619768341) (lf 104466155389082) (lf 1603338648525766692) (lf 3490133)) (node (lf 1318945) (lf 565253) (lf 69826572574767) (lf 92369177608216)) (node (lf 819750800968704162) (lf 123709085556881) (lf 8523833403) (lf 819750800968704162)))) (node (node (node (lf 1089541) (lf 1044928033423917192) (lf 52232641372183) (lf 140754603065534)) (node (lf 7674638256168252833928) (lf 132503030833321) (lf 69825364418591) (lf 3522861)) (node (lf 720660063086346376) (lf 69823216672815) (lf 7047274537) (lf 3375461)) (node (lf 106113677893777) (lf 99135754527527676485861384) (lf 62129856716849) (lf 109962437656616))) (node (node (lf 1122313) (lf 11068532859376786243596) (lf 6510288983) (lf 3195139)) (node (lf 86321931657363) (lf 31339772698647) (lf 53332689952801) (lf 3408193)) (node (lf 103914654638235) (lf 140200551866543) (lf 15638012073) (lf 3408241)) (node (lf 1351717) (lf 6241787981) (lf 1007735) (lf 105565330604086))) (node (node (lf 756688309946753156) (lf 7449468967) (lf 123709622395033) (lf 3326221)) (node (lf 118207768879251) (lf 35737953443865) (lf 8302034753247350751392) (lf 3162443)) (node (lf 4228112407) (lf 1441187618644951072) (lf 7584194605) (lf 3416479)) (node (lf 56628540203047) (lf 53331750395977) (lf 7986667575) (lf 139652339056726))) (node (node (lf 11678236816) (lf 35737416605737) (lf 794717) (lf 3522841)) (node (lf 31338296188949) (lf 106115557073053) (lf 108203214782563847118798918) (lf 3424599)) (node (lf 35736342732825) (lf 56630687899719) (lf 132507192090855) (lf 105563317338136)) (node (lf 1384489) (lf 132505178546321) (lf 208915397443676) (lf 1384489)))) (node (node (node (lf 4630618117) (lf 32438613270563) (lf 103367511432038939215151126) (lf 17249067249)) (node (lf 3422724115) (lf 106114751733905) (lf 140202833862875) (lf 3408183)) (node (lf 972865490711117960) (lf 106115691405495) (lf 7584161865) (lf 3506533)) (node (lf 123705863905425) (lf 7969930299079227113608) (lf 13577312605488510795824) (lf 139649252048936))) (node (node (lf 9740205143287027277828) (lf 130303739076749) (lf 53332287348761) (lf 3285391)) (node (lf 1237015) (lf 93696104703966975552176150) (lf 12986944728738600517664) (lf 3522881)) (node (lf 121508719730837) (lf 9371810785588751483038) (lf 7181459499) (lf 3359091)) (node (lf 2751766533) (lf 7315497029) (lf 1007715) (lf 131953610063926))) (node (node (lf 9887797112474236461060) (lf 16040468655) (lf 6376104027) (lf 3260687)) (node (lf 100615985488019) (lf 11585104751532957909018) (lf 9445746396616225063072) (lf 3342667)) (node (lf 12819112095) (lf 1153027620231151792) (lf 132507057873069) (lf 3539325)) (node (lf 127004935774371) (lf 53331750363153) (lf 17248887001) (lf 127004935774371))) (node (node (lf 3288473609) (lf 35737416572945) (lf 761885) (lf 3178785)) (node (lf 84628054144109948558278664) (lf 35738356244535) (lf 131407277777095) (lf 3359067)) (node (lf 35736342700049) (lf 127008023060679) (lf 140203907735727) (lf 126454038577176)) (node (lf 31339370061863) (lf 745555) (lf 69826975096895) (lf 31339370061863)))) (node (node (node (lf 11074084997) (lf 102816082665643) (lf 119311441649815) (lf 141304358904001)) (node (lf 84672462880915) (lf 8855301943827497287824) (lf 140202699612375) (lf 3522871)) (node (lf 10404368998033204142098) (lf 106115691372719) (lf 16175145191) (lf 3424615)) (node (lf 1335331) (lf 8560262142083443753096) (lf 141303419363537) (lf 1523770))) (node (node (lf 110510650499205) (lf 8707709974640019669132) (lf 5973286937) (lf 3416479)) (node (lf 47830836387863) (lf 104465886920854) (lf 123710025179345) (lf 3260743)) (node (lf 8117414157133615939724) (lf 35738356228145) (lf 130857723322538) (lf 3506547)) (node (lf 94569074278532) (lf 15906513101) (lf 811059) (lf 131954281152576))) (node (node (lf 95118293049477) (lf 12819226791) (lf 14832853147) (lf 3277077)) (node (lf 819742003801809042) (lf 104466222637226) (lf 7181492323) (lf 3375445)) (node (lf 14966579355) (lf 1613893) (lf 1957999) (lf 3441023)) (node (lf 100617059360931) (lf 12396716465226405969936) (lf 1007707) (lf 100617059360931))) (node (node (lf 9731940489) (lf 91882494582086001678942224) (lf 121510666272924) (lf 3408169)) (node (lf 84628054252200188107194376) (lf 35738356211759) (lf 130857454854342) (lf 3318163)) (node (lf 87046200935750735069642768) (lf 1646665) (lf 1080995317913796782) (lf 1277980)) (node (lf 89464347826477860678582308) (lf 5570600981) (lf 14093884496544902398014) (lf 89464347826477860678582308))))) (node (node (node (node (lf 1335429) (lf 92919941079177) (lf 1531274456344330260) (lf 141304358756543)) (node (lf 11879587985) (lf 132503030849705) (lf 53332690001951) (lf 3375405)) (node (lf 119307817394327) (lf 69823216705591) (lf 1908841) (lf 3490145)) (node (lf 123708011454623) (lf 99135754527527676485877828) (lf 62129856946257) (lf 131951865233436))) (node (node (lf 13221666949) (lf 1417261) (lf 999917878962077846) (lf 141303419248833)) (node (lf 1677893637) (lf 3959840787) (lf 1843297) (lf 3277119)) (node (lf 1286173) (lf 105015911309487) (lf 16175145161) (lf 3211631)) (node (lf 11208532131) (lf 15705260236) (lf 9445818464107209818288) (lf 1884262))) (node (node (lf 110511187435657) (lf 4228243499) (lf 119311441666201) (lf 3227913)) (node (lf 10256777031044749778962) (lf 35737953558569) (lf 123709622460577) (lf 3457353)) (node (lf 6375612447) (lf 1441187619047669792) (lf 925805) (lf 3219847)) (node (lf 56628003282983) (lf 14832738445) (lf 8523800631) (lf 123159664394326))) (node (node (lf 1302673) (lf 35737416622125) (lf 6510321755) (lf 3408153)) (node (lf 31337759301653) (lf 106115557187757) (lf 1603340847549022244) (lf 3539285)) (node (lf 35736342749213) (lf 13423386756) (lf 69826438324327) (lf 94568200896536)) (node (lf 1035923583082487970) (lf 132505178579089) (lf 208915397443676) (lf 1035923583082487970)))) (node (node (node (lf 872488965) (lf 1044931881915957384) (lf 65427317907479) (lf 140754602934462)) (node (lf 1204243) (lf 106114751766673) (lf 12913288357932669026334) (lf 3178801)) (node (lf 972865490711134356) (lf 69823216672799) (lf 62129454243913) (lf 3391845)) (node (lf 123705863938193) (lf 119310502125705) (lf 62129722499121) (lf 117659019165736))) (node (node (lf 40134925950981) (lf 103915728511147) (lf 5973401673) (lf 3227907)) (node (lf 86321931657349) (lf 93694038668630720082395158) (lf 53332555800657) (lf 3440961)) (node (lf 103914386186389) (lf 140200551866527) (lf 1080992019110232232) (lf 3441009)) (node (lf 2751766563) (lf 7315529805) (lf 974947) (lf 117659958689846))) (node (node (lf 900803498022609028) (lf 7449600047) (lf 15101272217) (lf 3162383)) (node (lf 100615985504407) (lf 1405158271937331240) (lf 9445746397716005191840) (lf 3195211)) (node (lf 6375596055) (lf 106115691421873) (lf 893005) (lf 3441021)) (node (lf 10846928735012546469922) (lf 62127843418185) (lf 2105577) (lf 131956428636256))) (node (node (lf 1187857) (lf 62125695672361) (lf 6510321693) (lf 3195163)) (node (lf 31337759285257) (lf 103916332482716) (lf 108203214782563847118798886) (lf 3473751)) (node (lf 53328528777241) (lf 179226167279687) (lf 140203907735787) (lf 109961363914776)) (node (lf 26940786663461) (lf 132506252353681) (lf 25502253148) (lf 26940786663461)))) (node (node (node (lf 2483200005) (lf 58827831877675) (lf 103367511405016791359471638) (lf 17249067233)) (node (lf 10134659219) (lf 132504104607913) (lf 140202833862871) (lf 3424567)) (node (lf 32437673631771) (lf 106115691405487) (lf 7584161833) (lf 3539301)) (node (lf 123708011454617) (lf 8560226109437932765320) (lf 13577312604388730732592) (lf 1409068))) (node (node (lf 9740205152083120300036) (lf 6936768500368374268044) (lf 48934106505241) (lf 3293443)) (node (lf 30238247673875) (lf 93696104730989123407757334) (lf 12986944728738332016672) (lf 3547567)) (node (lf 6936696433977169445004) (lf 9371810785588483047582) (lf 109412288176133265261609002) (lf 3391859)) (node (lf 10773096719422698307588) (lf 5167947789) (lf 1007699) (lf 139650191573046))) (node (node (lf 9887797121270329483268) (lf 11745452199) (lf 6376087579) (lf 3293455)) (node (lf 118208171532435) (lf 11585104751532957843482) (lf 843875) (lf 3178833)) (node (lf 14966595743) (lf 1153027620231151776) (lf 132507057627309) (lf 3359103)) (node (lf 100617059377319) (lf 62127843385361) (lf 17181769944) (lf 100617059377319))) (node (node (lf 3288604689) (lf 62126769446953) (lf 123709890977949) (lf 3309861)) (node (lf 84628054252200188107210772) (lf 35738356244527) (lf 131407277777063) (lf 3162463)) (node (lf 53328528744465) (lf 14362935495) (lf 140203773485287) (lf 131951596797976)) (node (lf 26940786663433) (lf 679955) (lf 69826438225983) (lf 26940786663433)))) (node (node (node (lf 13221568645) (lf 102815948431523) (lf 122609976533143) (lf 141304358772929)) (node (lf 1220629) (lf 3959873587) (lf 140202699579551) (lf 3227961)) (node (lf 102815008792731) (lf 106115691372703) (lf 132506789404873) (lf 3457383)) (node (lf 2617548835) (lf 181426532859980) (lf 141303419363505) (lf 1572928))) (node (node (lf 92919001325701) (lf 8707709976289488437388) (lf 53332287234073) (lf 3449251)) (node (lf 47832447000599) (lf 12752183462) (lf 123710025179297) (lf 3342663)) (node (lf 8117414157133615890572) (lf 35738356228129) (lf 1941613) (lf 3539315)) (node (lf 1368103) (lf 14832738501) (lf 679987) (lf 117661166649416))) (node (node (lf 112711552966797) (lf 16040452263) (lf 14967070875) (lf 3211543)) (node (lf 963857191877664914) (lf 104466222637210) (lf 6913024035) (lf 3391829)) (node (lf 12819095703) (lf 5167980613) (lf 62129856929895) (lf 3473791)) (node (lf 127005338427555) (lf 12396716473473078755344) (lf 1007675) (lf 127005338427555))) (node (node (lf 14026940557) (lf 97318524526761) (lf 1826911) (lf 3424553)) (node (lf 88520954929301) (lf 35738356211743) (lf 130857454854310) (lf 3342687)) (node (lf 106113677910173) (lf 44535120453701) (lf 1144046262788374702) (lf 100066027552796)) (node (lf 89464347790445215167578120) (lf 6241689621) (lf 14093884496544365527102) (lf 89464347790445215167578120))))) (node (node (node (node (lf 1335443) (lf 792726454291169416) (lf 1531274456746983444) (lf 140203773386943)) (node (lf 14027071633) (lf 132504104607919) (lf 69825498701855) (lf 3391789)) (node (lf 119307280507017) (lf 69823216705583) (lf 7584161895) (lf 3514795)) (node (lf 88521223381137) (lf 99135754527523827993837576) (lf 62129856946225) (lf 139648446742556))) (node (node (lf 13221798021) (lf 11068532859376786292772) (lf 122060220711062) (lf 1157564758318907584)) (node (lf 1946329093) (lf 1499191) (lf 53332690018385) (lf 3350935)) (node (lf 10478164982626875818004) (lf 105015911309471) (lf 16175145129) (lf 3285391)) (node (lf 11476983971) (lf 1679437) (lf 9445818464106941382832) (lf 1966192))) (node (node (lf 110512261177481) (lf 7449468971) (lf 14564384921) (lf 3178765)) (node (lf 10256777044239291965458) (lf 35737953558553) (lf 141302345375905) (lf 3490121)) (node (lf 4228112411) (lf 1441187619047604256) (lf 7584194605) (lf 3375485)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 7986798679) (lf 126458199326806))) (node (node (lf 1433745) (lf 35737416622121) (lf 761947) (lf 3424537)) (node (lf 31338296188951) (lf 106115557187741) (lf 1603340847951675428) (lf 3359063)) (node (lf 35736342749209) (lf 13691822212) (lf 69826438291503) (lf 1245208)) (node (lf 1035927981531660455) (lf 132506252353737) (lf 25502367852) (lf 1035927981531660455)))) (node (node (node (lf 2483101701) (lf 1044931881915941000) (lf 103367511432038939215151174) (lf 1153061708313116862)) (node (lf 1543675923) (lf 132504104607917) (lf 12913288357382577635358) (lf 3309873)) (node (lf 972861642219094152) (lf 96111964126363120197550110) (lf 62129454243881) (lf 3424613)) (node (lf 123708011454621) (lf 119311039013001) (lf 13577312605488510992464) (lf 126455112319016))) (node (node (lf 22541666230281) (lf 130304007577765) (lf 5973401625) (lf 3252619)) (node (lf 83572884127876) (lf 93696104730989123407855654) (lf 53332287299617) (lf 3473729)) (node (lf 121506572230805) (lf 140200551833775) (lf 7449976939) (lf 3457393)) (node (lf 3020202019) (lf 5436448781) (lf 974931) (lf 123157516910646))) (node (node (lf 900812294115631236) (lf 11879702695) (lf 14564270233) (lf 3211535)) (node (lf 118208171548823) (lf 1531963) (lf 9445746397716005126304) (lf 3244363)) (node (lf 6375858207) (lf 141300197744817) (lf 892973) (lf 3473789)) (node (lf 10847144912193109418018) (lf 62128917192781) (lf 2105561) (lf 131956831289446))) (node (node (lf 5435957261) (lf 35737416605713) (lf 6510321693) (lf 3391773)) (node (lf 31338296188937) (lf 105565801250972) (lf 108203214755541699262988326) (lf 3490135)) (node (lf 35736342732817) (lf 179227241021511) (lf 140203907735783) (lf 117657945423896)) (node (lf 31338833174565) (lf 1008921229187940496) (lf 2089087) (lf 31338833174565)))) (node (node (node (lf 4630683653) (lf 58827831861283) (lf 122610110881991) (lf 17249067201)) (node (lf 10403094675) (lf 132503030800529) (lf 123710025162911) (lf 3473719)) (node (lf 32437539397651) (lf 106115691405471) (lf 7047028777) (lf 3359079)) (node (lf 123708011454609) (lf 8560262138234951729288) (lf 141303419363565) (lf 117659287601196))) (node (node (lf 84122371432581) (lf 8707655931444491223180) (lf 6510288969) (lf 3326211)) (node (lf 47830433718291) (lf 93696104730988573316399126) (lf 12986944727638820388896) (lf 3211591)) (node (lf 8117288054694580748428) (lf 9371806279240076607646) (lf 16040960235) (lf 3424627)) (node (lf 95119098552483) (lf 7315496973) (lf 1007667) (lf 117660629778496))) (node (node (lf 95118293082253) (lf 12819226795) (lf 104576584825608357357961242) (lf 3326223)) (node (lf 118209782145171) (lf 105015911211163) (lf 876643) (lf 3211601)) (node (lf 10671579287) (lf 1153027620231053472) (lf 131957302051020) (lf 3383707)) (node (lf 127005338443943) (lf 62128917192721) (lf 1040507) (lf 127005338443943))) (node (node (lf 5436088337) (lf 62126769446929) (lf 123709890863261) (lf 3227943)) (node (lf 84628054252196339615170568) (lf 35738356244511) (lf 128108608413863) (lf 3211615)) (node (lf 53330676293657) (lf 15436677319) (lf 140203773452463) (lf 139648178307096)) (node (lf 26940786647049) (lf 6107619411) (lf 14093884496544902529118) (lf 26940786647049)))) (node (node (node (lf 10000375941) (lf 129205167038635) (lf 122060287959238) (lf 17248952545)) (node (lf 1677893651) (lf 3691405347) (lf 1008928926708973726) (lf 3277113)) (node (lf 102814874558611) (lf 140200686117047) (lf 132506789404841) (lf 3506535)) (node (lf 2885984291) (lf 1794253) (lf 141303419117745) (lf 1638472))) (node (node (lf 110511187370117) (lf 3288719399) (lf 123709622509769) (lf 3514795)) (node (lf 47832446984211) (lf 12752183446) (lf 141302345490641) (lf 3375433)) (node (lf 2214846491) (lf 35738356162593) (lf 7584194667) (lf 3252619)) (node (lf 30239321546787) (lf 15906480325) (lf 13651140118577370775602) (lf 126457259802696))) (node (node (lf 918828892453707908) (lf 16040583343) (lf 122060556427418) (lf 3277079)) (node (lf 963870386419851410) (lf 855787295844155546) (lf 1603340847951921220) (lf 3424597)) (node (lf 14966579351) (lf 598085) (lf 69826572574827) (lf 3506559)) (node (lf 127005875298467) (lf 123709085556937) (lf 8523833451) (lf 127005875298467))) (node (node (lf 10805715081) (lf 106114751783085) (lf 53332690034775) (lf 3506473)) (node (lf 84122774184073) (lf 69823350956087) (lf 127558852591782) (lf 3375457)) (node (lf 123705863954589) (lf 57729796874311) (lf 1144046262788341934) (lf 109961632350236)) (node (lf 89464347826474012186542088) (lf 1531274456747098180) (lf 14093884494345342271550) (lf 89464347826474012186542088))))))
set_option maxRecDepth 524288 in
private def p1565726 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x103a339c64d0e8619ca4a6c5d70bd1252e1b984248d4b1a9403146538e4e194a4a4c0570269251e0328197066e0b941ac494586ce0e6a28ec51d0ade169a4a1c56d0aa616924a0c373083d24fe2da85e487f716e41fd84e2927b032c210493b87e2100249cc2bf057a033442f493783aa0af249ac5a70b520f0c29b83a49267008c058431785ce0c5a498c0b3082524be2ad8814925b0c7418d806a9257125420f4929852620fa493c32f066201aa492c0d10221248e021808a88f70e8423d49218bd2247e2da83fe923b0fc420a491b83ae15dc27e4919836e087411a4917836e074c10e81a88ae3075c2b884fc922b0a5c023820c87ef0fdc23f840e92271d342f249118bae17ea487c1d909fa180c15e490d83b208341c684fe8dbb1d2c1ad86dd07fd242e05984148c8b1cfc3224909889e14ac024839a8dc71b8c38387510bd91bae2b784fa8c7b12cc31e86ea920f110421049058fd61d1a481c6270ba91b4e23785e8873b1b4c1ce48af89aa142c45788d309c1054e16082bf04b6054a480c421071a109a441c8f9110617a247fc71109c123f61f8842d06be100c42384de91f7113c2958049072d23e623584008fd31fa447448f78a4a11242ea48f58b6a100205ac0b9016a18ba479c6dd070e1d2c36048d186be2342478c5eb11df220c20048ed8bce23ae40f859491d302f42e582b0862f0c5c16cc11d05b1239e1b584ee8d1b0a3413f806a84f309e4346806291cb1c4426f484f89d6156c2d248438bca1c4642787108cd3210c334466b8a8a179a333c7410ccd1906320866a8c9f193c03148e386d6238626a84ea91bf1ab434a87fe91bb018c36a87430c99236e0ec82bc8cfb1d0433e48bf814622fa3f3c7e70cf923661e884b691af06f41b484fe91ab035c16046cf8d9e0e72405c80b0db9234e386867a91a3135426f48cf81a2108a466c35f0a26139a465c43902ee03d2464c46d1185231e27185b90805230e21b88c2918b0d7c41c48c386be101a45fc16d117d230621d88bf806203ea45ec0d1057d040e08182068da3074415e4633873a18cc36848bb8fce199a402c183100922e606882c08fff17240e382ae866f019c146833706ad0c8e175835306b20c8c3ff48b78fea0d0a45ac5c30bae120c23588b38bf622c643385e8915f142c0e381fa915b071c28881fe8dcf1d5c3734097812e116c09148ab83220a4c1ab462980ee07ec101824900c6193431486730daa05ec01883d88623018c18886a58ca61c9c35248a982aa021403548a78922107a452c0cd00d5228e17f834291431a443a3489f850a01aa44ec1d909fd226e14c828700d522661f5806a912f0214129806a8d9718a4365839c912b034442b48938ac2120c2fe48918bae179a447c5370afa097c12c82da8fab171417f85610a1e1f522ffc3f1082517f62ff85ab0bf922362f182d0911716c42db85fa9113015c43f488784ba094c10648858bd21fd41a348838e9a1b7e3a086de833305440cc48818b8a0c14158487f90ee01ac08e832705b921de10d887690fb0fcc233840490f715842c7487986e6109a366c6cd073921de19282da8c7718ec36e840290eb0cac196806a90e712543064871843a0b82424c315109121be24185fa84fb09f4035486d86520afa435c32500d50aee0ea8325057521a6295885c87bf0f7c26948678eaa1d1a432c321064601aa431c20d034a083a417c46b096d1c5e417871690c30c4c15f485f83aa01aa42ec44f0ba919be3a5866e90b70a2c107485986620afa35dc7270d75215e1b9842290ab175c2a785e690a71fb427748518bba17a2263c5b50bd1066626381988d1308ac34485e6909f1cc43a7484d83a20b02425c31f0c15212618b806a908f1c4439886e0908b075418d82c290871c1c3a8484184a2054e0a9806a8ce3190433846898e9e1cc4344483f850601aa41ec72b0e1b1d2c386483b841e08340d281ba87730e641cb83b906cd18f631e870290730fc4201483786e613fa336c7450cd91a1e3a586868d071d14341470f8e821c3a41ac5f710671d5437f48318d2219e2417c7570e5120b618285fa9057018c1ce864f0e8a1b32414c15f0c19209e15e82c102ba0372412c7f50695208e35887058e0e1c12410c4b30e931d243a58700903f1fcc395481d8eaa1ca238dc7410e351a6e320869a903711b40b884b28eab1d5c3aa48198e361d043ad481782d60d2a40ac47d0bed204e3ad86958e821a52408c413101f1d6c406c7410dd5202e3a586648e6716fc2f487330eae1d1a404c4730bd1201e0d5820e900b064c03547df863e1f7a35ec7330b7d190e03180350c9a1d0c32146578d7a18e603186390cad200e23784b29003069c0f447ff831601aa3fec185032e01aa3efc323052a01ac02187de8ff7111c3de463f8c7e1b8a3fbc1770fed1fe63fa83448fef0d142f487f58d561fce3a587488fe30fb426747ef8b9213540d881c709c213b43f6c70b0fd71d5c38b47e98d521a463ab86908fcf1d04356462f8002018c31587450c9d18b6000862f0c591f9639887108d67190435947e38e961b723f0c001073a18b439f86ce88f70e8c23d47df841a083c0d281e88fbb0fb414b85a68d1b19343a1868c8fb706340bf806a8fb3181c2d247d78a3e076410647d5838e0b1427685bb055d1f4e2e580bd08661052163c2c70ecd) (ReplayFast.packedGroup 6 0xafc0f088a48177150c50540b7817602dc3174a45853e0a843154a43887218f43524825904a17b2186c2c90b92071c276855b061a0aba520c891147f207c2c84a3d8ab613aa51dca370a9e28e63f2874f0bcd272e2e184830bed27062f3881f0b1d26de2e186e70eaa103c4db85f68c6f10dc20389c106ba20aa1fdc43708d617a43a6870f0dbe1d1c1af8517118628cc51683ff0a9a15042de85af07ea0fec1ce89cb036618da507c0a308e6283c5034731853a1b9c21c83f10d4a24ec2e5847f0d7a0ffc04f80a509ae0d843984a378a9e26c20f1c4ff09f609740f14a358806202c07b4a3386be145c518c4df0b720ffa517c61f07ce112426948c18596028c0b588c0945b0fcc2338a0d0bd125be30a844112dd28ae2a5826d11d91a663778698906b20d42584a1f885e11ac2f287470e9a1d4437386df0e0a287c3d44a298ef60bac3ca4a2781ae215a41cc42f1071289621c846b141e1792511c6c50dc1205e13a88169443281c3a48a20927710bc49d417588720f5c0ba882e944310ec1e8816d105d284e165846b142526ae1b984fb09fe26ac12e83a30af9287e23583f10b86120c47c841301c612ca50ec46b07a217941c586c30e99286e496835494331e7c50bc5210f49285621c88f88fef11ac3fb4a138bba05dc13a88250bd128463f985e8941f1d3436f8406941b1d3436f83fe9417135c4d84a09854a0fd43284a078bba2022502c4d709bd280e2dc84ee940315b430449ff8d9e136431649fd84ce0c041a146838d06193a4fdc1df09f9231e38687e306c606cc46349f9860a17e24fbc66d023527d61f983fe93e709cc4f8c173069527be018838693db0c7c15f49eb88e215242f249d989b227624f4c6e708291f7e15787df0561279e0b9863493cb080c0ce820093c7027c20148dd91ba0f624f0c5910ab614ea4efc0b3057d277623e87a30f3212544edc6a50f410c36178860a86170c34185864e93b306b427049d7805e05cc07d41cf833a073a0fdc1fb001e0802231c463096527561d583a9080d1cc61ce863705461cc24e9c6cd076310041d8840293a30ea425b49cf82ce0bdc1a249cd87e6114c20049bf8bc6121c4df49cb835a13641fd86bc860f178c18385630bf1272620183630c55271e17c89a2938b19dc0e749c38ac217042fb49c187e6118c20049bf861217ea034c06900ca0a6a40ec81d0b2126f6115822700a60854365864693770d641aa831d0d1926e620d82c0935726ac21149b786d2156c27d49b386020c0c31a48bf814611b44d988be936b1c3436049b38cca1f8c46149b1836213824d7c2bd058205744d6c09501b90ff6165827502ee0ff41a446638dce198a41ec83d0b2126ae06c84a1083d26a621c80a308da10024d3c25b03c926962f1886e9347178c4cb43fd8d621c1435686c30cce0b2c1fe49a189f613fc12e857c933f156c2e185f8933b17dc407840e93370d7c271499987a60f2c4c3486f8b8621ba4cbc5c10ac217e24cac6350d720dba4c9c6c30e5926460e3898f89aa13ba4c6c55b09f9262e361875a9313148427e49878902121c4154519806214641014971888225c24c2c3f50801260e1b9852109f5204e40985f89303151c466497f879e20aa4b4c51712d10ff60bb8439006214641e888c107160ff425b497d8eaa17e24bdc37307251f7e0e187de92f323a435282f110ff11f43064211842218ba3efc1bf01691d5e13685948caf19f439643718cae0dc23a5c5c5055d1d160ab809901bd1d0e174805704691d06134853f10551cfe1f686190b511cf62ba853a8e77134c30284ca84fb0a2413e473986520b8a39bc11d064e0b7a39ac32905b509fe172827f051a0b62398c4d90d791c9e2a2879085b3212416c806a8e0f18b42a686ce8df708e42a983a48c53050c31446f586421f7a353c2e910fd1a962e586a48b2f097c2cb46378d4e18da330c6a70cc1192e353864a80c71bec03140018df60002318c7270c611a7639f869c8cef1cfc33b46b98e7e1ae2366c7450d9918ae3a2862a8cb31d1432c46498e8a1922326c7430c991ad63a186f48d031ad4340468b8d6a1a2a32ac7410ca91b0e3a086c28ca31d2c32846a38e961a8a377c7070ddd1b1e38386c68e5f1cc4397471d8e621c72362c7310d8914d63ab853488af1d5c22b45bf8e7216fa391c73b0b7d1bce39e85be8cab1cdc2df46518e6a16fa29ac7230a69115e379845680c71954031464d8c9a018a31ac65100c5000631a80008c6318c400046378c6e00022cbc6030a6e165c2be437d88620df219bc065066d251e1468946917f10dc45f488985d222223f7c50b0fdd1a9621786a4922b14a448a4199810e0662440c29d110115c628f85709003187c47b412f84aa200204bc12f012d25de18f861b06ad25d62b0897389aa13b24b8c61d12df1254266496d86e613ea352c3f1017a104a329c65300c50c3e352830e8c5718ac000496b8072081a4b4c35f070d259e0e381fe8d431d5c3504841810a21024b2c0d7057d1af63ab86bc85030a44140806a92c7087416d43c586b60ffa02fc0431246044c1e2801f00bd258623e841e92bf036415f495d857a07543fe495b87860f1411c495991de17a24abc0d108492556174821f843e0b6a4a9c06d1055254609182dc8917122c244882a929f0fec1ff46738ce6018a1bec4b106fa)) (q (ReplayFast.packedGroup 6 0x74457a885882ab01ac432835702aa1832512c5a90b4e097450dc5370b01217e2b087470fd61dd23e2c4830ac21dd438f871b0dde1d6c50d8412894f098c2958209041e21ec51284a68f570a7418282b68eeb135428384ec894f14ac42f87ab085217543e28af90f3a185c568862115ee1ddc3b887750b8a175c23585450bca129c3b9837310ae057c20f47c588521f14568876b085e1eda3e2cafb087210bc3e24afb8ee210ac3b74af98a56217c3d584290baa01ac0eb879d0c2e2b443108af70eee1dcc3b887750b8a175c2a2846b094e179257bc4390f45217e02081d110be2bdc004876b01a610e421782bf0f721edc0b0890695ef24b415f8af581a60022579c0d3057d1eae21487690f562b4421c87ae858f0b1c3cc4a2584c621ec2958209041e28942178766944b01043d082c70ece1e6421c81d103aa002403580d70f46125c4804a218a560124107487b8a56011c10745f782ae0372249c4930c19129e3a7872f0e8e1d54283856110f6129c2fb493383be0b0244ec04f022112fe086801902210e462eb85c10ac222445208747067625f21c6c37312da107c27f89a104ba125c25f83a100d60e641c8803b06cd0b3e1f4839a841711cc49d41238a46076444e84fd05820af412f815d00d6082c09180c901a2010c1ba820d089e2104499811284170824040820a8247148c0ec889d057a13f412f82c102ba01ac1c685d5121e0b3c3cd831302460a2448b8209041a006c023800901ae0dd2091c2ef024615f430f89150ef61e8c3d487950ece1e7c2a7835f0146175c5124123874614e4170809902450e36160841b071a209c105820d0006001c14481ba859f0b3c0ec82bd0a4613f412f82c102ba01ac54686230c420d3c10680470ef61e8c3b3879f14421e9a530c46f10411b4e2eb86d2871b0e341ba499d8bae170c2a28513103a157c2b185e715161d1c1e683d50eaa122c2fd443186d6170c218848314c216cc2dc899c84af095c12d81a895e323d42f24aef8c360c7c1a94aed8bb215042f34aeb880627fe2dc84de89af135c4ff4ae985260a0c496806b15cf033416148ff91fe2152572c5770642182a571c0cd02212a8e0898151021d226612084b7096601e40a7863482fb062c0be806a8a3b147456f8898912f0c7c1aa83531546225a570c4950c32182256fc56f0c1205843054add8ffe071c2dd84ec95b71fcc3f1893f927e0ffa56cc17706952b5e37c848e95ab058c1ab48a985260a0c30b886506aa22a43064abd8a0e2af2569c01b0099131e3f987e308d6131c50a474184ee15243a04ad18c461752317c3210ff906fe0e181bf0c5d2b3e0af80da948f172405e843506d62b3c20a85bd0b720acc52384ee959f172437886ed0d361c7415985bb09dd2b3628d86ea9597187c2ea4ac982ee2b0e21c846b096524d62248ac28097112430f83e707220e6400e804b00fe020451784d108b224d2419c5fb106612ca563c541035a1f82562c5c9017a0dac48e481d903a17e2418c20110620ad2561c6150ba903de07b8ac1813e029431549938b2a264c1c54abf8aa615541d241ff85fa0bec164869b0d0207fc10081b3035a09cc05a864f148a0aca55ec9970ac220724dac4df136a0e1255dc5ed0b72239255cc5270c42175255bc46b0bd12ad63f98ab38a8a2242558c5490bd92abe38c8aad8fc60ffa555c16108412aa6139817906952a9e242847f10552a9638e86e0947b1fac23e8a3c950f2a1c2774aa382a20afa53dc18b02fa24b453d48eb91d617b2550c52311392a7e2d985e4953b0c7c3068419057d29fe387874d14fd2a6e387874d11212a6604e8112952b14fc54a4a9784d21d044158a958bb2179a549c5630abe20aa441c3f108d6220a410c8210bd12a461a288bb01f12a3e00c80230415200e0b68802951b180c12f83329447288c1c54a1d8a8a0d7c2898a2501da2872531ca630e012a2e2a2851311d91d263a485ec951315141e888d1105e1c143894a87920a2242542c70506fa0ffa541c5e50e9212c2470c5070b82158447049758a0e25d2471c5c30ac2238a540c561148129fe23585ec94fb1d643f9889094f71a341a944b587a212d22efc58b12fe177c2fc4811857a0b0417880b3102217f253cc37908860dda53bc64d0c8e014a53ac41b09fd17862ef85e094e70fc42074a71870a13ac537c7eb0d7d29b605981108bc31784415497f87ae25fa535c089041d29a62dc84e494cf1fac27541f18a1213540f84a6588fa1822531c7e3080107c637486ed0e1a1b1438e84e3070e07c42774a6189d61c7c38d86ef0eb6103c50dc5b5139520fe52f8a1b125a05f441f835294bf062c149835894bb0fc4200840f14b71f8c3744a59908e0ffa405c16b0802202c07a46638826198c07a4a5782da03d228cc2cb04ea146251eca3d0c11295617182db05ce048a32ac6550e99294e088810f030e02c2503c72f0d5d23be051847311de281a528c2710a960d1c3fa85e6949f096c12e860a949b16bc1f883f509de18ac35b836c94970d7c28b88c3108e139a495c2551255257608f82dc8d3323a434c86a49257069c110489f852e227a2c2c95d06ad051e220892a824f0d7c26a843b0b8e0dac47e88390db61b843f586c509d616141c24055824e04a40a380550c92193a524c36d0d721b3a523c71d0d2d282e4968543857a) (q (ReplayFast.packedGroup 6 0x20de3b382cf0d3b10e43e242bb8a5612942f784390d3a1e6c3e286270f42110c15d8041041e083401381d507360fac035832712bd0aee15d80d701b2002443181d1008e21ac15e42bb8576108415f832700d6128402383eb073e251234ec46b0bd21d4c359879d05f205dc1a342cd957a0b3c3b389310c420ce429587a7087211ac2f487510e0a1d1c3aa87c5054e07ac0ba88370b8226fc18382cd0d3a18d241bc7a50f42076441b4af38a962242498c79b157a1884069893106260af4568c1d90f492af616787670a561754546c42908862a3204cc0990bed2a363e287a0933f0a4c49642cf8f6e17bc295899f0f4620042248ad10baa1e941c681d9143e13f415e82c1064a15f40ae8827074201ac0018367008e0b3a50fc1d909fa0af4160815d15191ede29587a30f6e2be24cfc0d30f462004498c7a7125f17042b085450a0e20442c882f10e520af43f581bd0ee9207e2a2846b0b22207c2f2490d86e625b4497841e92030dcc55048b58b820c042b385f8905314ac48685d4852f0a5c44f89271051224e493806b105320a415f487b8a56184c2ea844315ee0a540aa851d008e0fac43d8379072a16a4013836c907f05c423689009023175c2a28abc8f8b170c24180e68f6f112456846e38a8a29022c3c0a308e61b8c20043bf814611cc4ac40e787e20efc07580e70b0e23e22c6c33d10410efe219846b09661bfc38086e70fc617fc072893a86db0efc1b3415187e2171c24187b70ac206f440840d38b1a05443b3836d01a51eee2a28a9b14c51ede2b085c30eea1f1438d80b30eb60afc17888928d771c743ba469f8c3e188c3dd458794b617fa272c7b70c421f221b6c1ab04c614ac1b687a71002184c31087a30f521e7421c846b0bae0cec1a08af30bd220843d087470e9a1d4423e8481090e110c3aa870f0e0a12dc20f83c900f20dcc27287a486db06ac295836d0f5218543d1846b0a8a17b43a6870f14c6243c3d2436d8b0614ac2f785d706da0ce419d86270892151444887470eaa265c3d281d9071a13f44cf87a086db175c2f78583054e14ac1bd81eb0f3a0b34311869f0f461aec21c846b0b0e1e841b684430a8a26ac2f287a50e8e1fac470458d82a21d9c06982630a562be430b86210c461e9c3d4858d004e010410681bd107e1e8422187af06e60e5a41fc5d70812217a2c6c15115f2185c3d486210f4e188c3d1883f0852110c2c687a0907f1d9c0a88af90c421e9c31187a30c2e034c0d5852b087211ac3d485d70b0e1e842a285e50e9a1c3c53187a506e613fc10283b884c30d44130817c8e631d643f985e482a314ac13187670baa1124221893102a220fc3cd8af90e62297c13183530f421e8c43288b48e6304943d087a30bba11ac3cc8a290a9e17ac3a3874d0dbe1cc245ac7990f520c1445a483f95f20b9c52f884906a5054629585d508861124214876701a6098c41f879b02a21e843ce833b0f462bcc3d48329057a0afc30681d9016611f43d28ac90b8e1bfc37385fe907f14ac2ea8443089210a43b382630bba20fc19d83410f421e8c1f88af308d61ea42f488210e9a1d4423e86df0e0a18341ff84b7124e0d6c1e48047041a0e544d4c1d914f120fe29585d51262110c224876704c6177409287a10f461e7457e883f1452153c50f49318a561754224876716021e8c2ea844312620fc43d0415186260af415f835706a606940a880dd05ca000c0dd49318ef611ac2ea842913521b6c36f86e70e9a1c0c4a68ab70b5617743cd87a10f5224c4194879d0c1a2c0e23e8ac896031e6429585d508861124214876704c62be43d087a30ef60fc405e85cb014605b44d486db0dca1a4437386410d4a03cc23e848300561ea410681bd0c1a0bc418c82b715ff0a743cd4afd863e0af41ab81d502f92bde1908af58ae6182a498c31f0c1a0afc23e89309507249c15e4a638a8a168a185c5c50616193c24385fa8b47135428384e089cb170426a85f90ab6090c2b285a3105614f41d484e49203298c25945878bae120c2c3458d8bae120c23585878b1a272c2c58587150516363ac875f0fe61c142f2858d09611f3623584a78a8a175c57e438f8b8225d2069c0d30ecd03564db874681a7129c2958263041e0104104887b01aa034c2ea844908860e3c3e687a70f421e8c2d485a70a7a09740aa87a90bae287a3e6caf715f2076451287a681a701043e68af903a20754004806b01a60afc0b08159064e240404d879b0f4202742ee87a71002220c3d147cd8c421e9a3dcc7b90c421f32579c5c30bae120c235886f10661d6407587e31275035629580d504c6082457a8af903b21e74482c7a5106b1514283839081ab2bd425385ef0a56175c06a85d50892110c42f40d58c4614ac131820f041221ec41a80d490bf1e8c3d08545143d20d60de81d103a61ebe2eb87af0b8a1e8c3d2846b10691ebe2eb87af0f6211ac2e088358ac215143ba89050bc9035602080090bae188c2f78af30f461e6423585c501aa1e842418a1f0b0e163441a40d58f3217142eb81bd088603540eb85450f4a217c2f24afd8bca2bee2e0885e81ab07a403580d510ad2bce0ea892d15e52bd62958263041e0104104887b15ea1ea42958263041e0104104887b0c2e2bde57b8af9858e1e7257bc1d103aa249c0048af395e601aa57ac7a9149e01ac0aa879d058e) (ReplayFast.packedGroup 6 0x23220ddc5a10b4e0eec04383ee809b034c06d80ed0a4e0a5431085d508a20dd402684fb0ae215ac3fe8357037601ac424816102b21e6c11883e10986117c1d242318c420d642ea84290b52133c29e84610786156411287670f521e842f183f111e2028c51441bb80ca251c1f685a90ab20e7c1e184a3099d013614a81bb0412083400d804d00ce1f741f685810a6e16a20ddc295144a13141f6835704b607a4002804d10c503b629382950c42175407684410b0a0dd44968aa104620fb451282c081db149c14a86210baa114407681bb083608c406c8aa106ae0af451281d5010e01aa118c295063624b415c820d09fe020c2d48a1b0b4d06ee16089a9084d03b629382950c42175420c8417108a0afc1608aa1063a24b451284a101060f9404383a3041e0d642c085a10462156206dc0ed0f4e0aa406d84b501a6149c2ea8af90f3e1e8c21486eb059e224c14b87a508d60d7c28484d5037614f42d085a90ab6020c107820d035606f4271870b0e261fac31f84ed0b5e0ffa0ddc2a901a6149c2ea86eb0f4a13543cf850906be12d43d1846b0852137c389870f0c7e1d3449f40db896a0aa406986dd0a4e0a5457b85d502aa1bac228862f06ee1c8c2d485a7153a036c0f48209041a08c400d81ba81b70194003886301b601fc213860706ad1c8e14a8083010e0834431897703d11b7607687a6896b1b74076876705521e9c293829515ee17543fe81550852110425a83570fba0fb439f87a10632181c2b684cf0a7a0fc43cd846107861774478855901460bac3bd46dd81da0aa40698af90f3e1e9c29385d50dd6110416782970f4a1e84449873f0a1213542e3836b0fba14f42ad88d10fda13aa2fbc3290c1513c620a86ef0e4512ee1ac8353064205f21e7c3f108e6028c4784341897a12ec04541278dde1c4a076c0d30f3e0aa43b3843b06be03b409388a906a60d64190831902fa1e6c507877a824f03b41af87670876144c2a282a901a62be43ce84f10ef60d0450e87a3024e11040a385d50a460dda093c43b0a261e841ba83f115421e9446881270b8e0dac38580e513d10d0628985450b66177426f879b06820ca416e895d0f4621cc2fb82be81db0d7c3b3843b0a26151415480d3079e2be4076877b09e311cc2c385b5105d03b61e7879d0a8a144c27887a3059e0d7c21d87db01da20bc2f384610e9a25bc387837511a22a843d240ed879e1e742a2851309e21e8c16787db06be10ec2d985b50bb6177426f879b0e260ca4174863f10e61e541ff84030f420dd4230847101d90f3e21d85450f5e0f4450e83cf0bba1b743bd47af8a8a10ec1af87af0a261e8c414877b031e0b9c3cd85dd105e1184238846712e21e841ba80ed1072049c47e86db0f4a16ec2d686910dce148c55084ff0f3227740de80bd056e0bc430640ed8f460d7c21d851301da027c05288370e161c4c37386c707160e1c1e4836b099e1e9455089dc906f0d7c28988cd140a06bc3f0482f8bd61d3436f870f146120a621d835f0f5e089409280a308e60bb456d840706321ba4370860d0fca277446887b782461e923d7c79514520b9405184730f36101c2ee87498dbe244a38bc5d506ee13cc30446eb8dd615bc1ba84170c111b76173879a8d9f16ac2f3462f8a4e22a45778af706b20554043807f0b4e0834431856f03d112d645483530c5e0d621a0c3d10e261c3c382872d0b2a163c1a0855b14ca12d2278c3d1086e13c229ac7e30fe62482278c46b11d617b41a087510e0a20ba154c5cd05510f3e0b6846f0e9212da167c1d5065e0af2154c6150c26185c0698af90f46243c3d2879f0f4e1514283829394fe234210bc289007207260dc820e81cf280c20a40d385260aa43b380d30a561ea449a87a308d610e40e4861310f617543ce8443052e05dc3d08829059e1e9430685c701cd07263d3829305521ea43b380d30a5611ac0e487a10886175430b8545121e1e743d2817709aa141c167895f057a0afc0de81d500d6011c10b85e5103e1d442ad87051606184210bc5ab0b6a085c20f861106d2156c27882cd8e2e164210bc43908d611f420e8ac9072e1b7438041c98f4e1d9c149843908d60aa43d480d308120b343ce8177059e07241e785ab042e039e23e80e6879f15142f242178bba184429a879a8393034c149846b0ece05dc16783f108720dec3a387530e9a1d4437387eb0d661b7c3828a15159205d441780e5013e029423e848508fe0f3c10b85ab0bb2247430886cd0d9e25fc2ad86b70c5a0dbc0e48774842f0a4c23e876702ee102406986110ab6085c29ac2bd057e07640ea80990af614e41714217890a1e6c1a382f5154e18d429f862d09b2085c29a42cf85e20ca43cd85dd11090b3621c8617063e183415e847d03b2039c2e387a485270aa43b3852b15f21ea43db86170baa10a422187a1059e011c149887b041a1e9c0de8799059a11ac2a285cb017a1a7623e860d05e20c643cd829d0bba0adc45085e4859f1d9c15487a90a562be430b85d508861e8421487b7059a219443f42cd8f32172c07342a98bae0aa215dc5070ac21b8a154c767059e0aa434e87a085530aec3cc85c515f20b3c25280d30a56110c2ea862108d61e9c2a285e50e8e1d5448687a50f5e0aa440842bb859e12942f7876701a614ac55e82cd057620dc3d084431206227c4af80d91555)))) (q (q (ReplayFast.packedGroup 6 0xa6c04484e10a4213f427f855b06e620742b4c5c30f4113862a280050f3e275c46683a50e1e1cb44f043a7928e0e9c3d343df843a08cc174823902420e944b1873d12410e9e28a8545043a08cc174823904fe26fc13184e9000a04840d58799138a17bc39e82db074a0bc44208875074e02241ef85b70b5616cc2ed85d909c21b34385870f0e4a1a4439682af0b22070c2b443df93ae148427e855b0c06207c3d1847708920f7a4ebc54506ca1e7c1e388cd08c2210a4e2c21d04660ba411c827f036e251c034892112c526fe3ce82c50f3126e621789b882770f0c09d49b987e202f420a49ab85e2258a470c7eb0eaa23844e1836912c126a610e82e905b60014003892113460e841b3839b089e209a4d1c2530af90ff63b3879f07fa1e8a4bdc44312f5266e4e289b284670ba41198962933309f448c498f847208d429e81ab09c126363d4845f8bae265c22f8758930b0e6c1c9852106f125c62eb899692d71e9c13a878882b30564420825100d602040894947843a0ba416d82e102b208cc09082810df521be2eb886e928b0dd42814233843a0484174805d00ae0e94424887505c20564353833504ae097c119853a8df708e42aa86fa927f15143e449318f4e265c3d2492184a224823c7c78f0a1614543e7478f8f22141c3c7492184fe0cd23a1c5150a2e1f0216cc54509cd07760d281a703ba1d0c16c4871888e113c1ba474b860a1d2a090c2e9024221c2463c0a5118d243e04f898491e30c6416d483d8ac220f2344c54f03621a22473c05b04791eb61be87ac91c7153c1af882e91a31f8c3f98af09163048416e40c78ca6197c06341bb83761752339c47307e210b44ac417b8ce605ea445c4d50b8a071c28584ef0e421c6c34d875b03ff222c3ff40b5838e172401881ff038e1724018869b0d021ffc15a88ad04020a7c0d9827304ce02d2454c1bd13192286226862e8edf010c085456b80ce15aa0a8c42b02a11ae6051876e86fb11ac2eb85e90e8e1d544e5842b0dce0fc42e18483081e1d3436f83ff0ea21c141be886f049a17fc0a584b3096201dc31a86b906de0ea432686d50ac20f6a44ac277152d0e3621f838c912716e452647df85921f7a286c50d15111d962e3876485271424149488585d629ea441c5c915b921ee215888285b30b9c16c486b888a2252433c50711c5217e2168ac48097149402548378bb628b2414c2cb13e5205e16589d68b3b0b242ce456585121592405c50911a11eae2e287aa8ffb186c57b47b981c22be234fc69f0f711f160d381e48f5f23a43b8c69b0de51dbe239880a8edb0254088476b89aa0fc41b5842d06be13bc55284028ecb10b41b583f109aa14241af84e30e161c4c37386c70c7e10541c38403016600ac04e810e81df06f40774723955a1b0238fc5270ba91b7655180de886702f42198a568c5f149c565459d838e144452345998f3e0fbc3d045858596205a2b5c57b06ee0fa426884c9031a11ea0abc2e302ae2952189c313057915960dc896a896b120c2408a4881e702cc079445f8e1a298a21ec92d12be01aa20bc1d5064a0af20f9c41703e510c651183fe83e71e7c546843d08621e2422f8a19125e11ac0f984a688bf10c421e879f0f1212942c185ef0bae11ac42f89ab0f4a129c0f9892e887b0384069879e807300e4107443181c2106406984170f3d106e1a98355050605f220cc79905921e2220bc43d0bae28721f7c50d0ac210c219ec0a3119103b643389a281cb074c27e404d809a2be43b380e50c3e036c06980ed0f461e843d4879f087a1f12077c509131d03b606d87a90a4e1d9c072861f01b6034c07782f10da20afc07680d7001103b63d1879f087a0bc415e895f03b2075403582170f2a153c07640ef81a61e7c072861f0f46175c23588b10a4e11ac1f7855b067a1d9c2eb80e501a61e942e085670aca17ec30f843b133203ba1f7c7670bae039429385f90b820fbc19e87a487df17042ce87a50b5e149c0ec87d70412006c46a843b001206dc3ca835f141a21521e9c50909aa266a19ec1d909f90aae1e98179096d0a5e28484d511cd03ae15584ee81cb013457c80eb0516149c2ea842901b6034c0dd889f052e0aa40de80e50eda1ddc3b787730eca142426a85c306d6153c54340e58f4a1e843d4879f06be142426a85c106d6039427742a98582057415e40e58e321c7c3f186ef1072039448e429786ee227c06c895f02c2109a075c5270baa013406980eb15f206ee55081d913720dd2075c52701b6034c07583c9037503ae2d480eb0b4d06ee29385d50376110421480db01a60a5c2ad85a10a7a1e843cf87a506be0dac28484d513690a5e3d087a90f3e1e941af85c306d6142426a8a708377149c2ea8429009a036c06981bb0b4216a42ad83c9052e03be3cf87a30f4a0d7c23585090a6a1b04380838b01de12da14bc76d0eee1dc43b9876b0bae0d7c23585c10a6a1c043ac84b7067a17e20ddc0d30a4e175406d84290a7a03b63d4879f0f461e942eb835f08d6142441740eb8a6e16642c08a2500ce221c5698208809b149c31085d508520a5406d80d301da013422087670f521e8c2eb846b0f3e1e641af85c5037617a429a874d0e021d6436f88c301d6028c25b877b07920b9c2d3879b0ab627e20ddc79f06b20d4c0dd82f104be156c0be85f90ef61d6405182318fc6) (ReplayFast.packedGroup 6 0xef423c48118322060403547d78a8a28e23e8c0cb021d1d262a287488f9f043408980cf008601aa3dac2fb04d20d0a300c601083d1ece22385d48f6316bc2d684df108e10123c9c89f0fad1e3e49389388eef051c400837689ef111c27b4543924e150a3b9c04500d51d2e51f85e68e93144c472459b8a46111c2ea83730092260c2cd83988e7b16ac55b473b807a12fc08788410046081a39bc1d911711cd61d0836712111c96291852b06ed1c860ec85231542240c2b883750552245403544f7917213dc46746cf81a2108c1bb88b9057e108412d816103ca01ac0038005008a294a28cc5190b82170c3e346758eee17043b9451f8a3e15bc2804657879216922bac5751095173e2b78ae08b2f077c413441b88d6106a2bfc9270c1a182c24e85798ae601aa2a9c377083d14ee44289ba8a43225c42545198fa2171c3e544e184e22b6225ccacf083d117e0b0815d0841114e3f284de88371d2450a43fd8a362b2a1efc083011208321e1c5230a421e2a1ddc5250ba90eae53a82c0874f16b42a3851513610db646984e286a3149c3e743358cee26ca0dac17904ee0d2a000c0010cea06d218ac36b081d0c4e3f9866a85c31514367429b84ea0d0a13fc3ab105509862a585e684af071c4ba425386be15143a483fe84a30324160423b838e0ab211cc1b911cd08d614e874a846702cc156422f89aa0dac429880a843b11ac421880a83cf09cc1a341dd91461fd444841a985ce297c424841a82b30aa420b806a80e31124220837480d301a448b878900d207740d482e9062615543d380710f3904ee4df87888243052c07a4081907a168a034c2e9043a08cc0d480690e6e025c4d58080812f0a042aa823881030ba4119821d00d21cd404b8080815f15143d3409785d206ac3d3823504c60cd2040c3150f4d01a60d483a105d20874119806904fe23c411c82350a7a15540d5857901020bc404b82570f65025e3d387a50f5215842d185c90bae25f43854081843a0ba4119827f046a0694130406983520ba410e823300d2020404b8841015e06dc4cc823b023a04ea057c0690f11025e48c878881030ba44b1406980d2251c3d34069843a08cc0f382530f4a09d43cc80690f520bfc408406985d20014090821d0466079c3d282530f3217240e384d5035206ac11d83bb07860db429e81eb0b0608d40348275137e1e3c00382db05c20bc44208875027a020404e80af012e1e8c23581590f3e113c1c9836909de1c8438c87eb0d6623443948349095e16520f3c9bf0f3a09d414d41a985d2048410e8233074a258c170811d035208ec11c853b0356098c13f828104a2079c117857f0e6a26fc3d3829b8f4a1e642a288ae845f06a410e82e905c2047411783de83cf087417482e1023a08cc4cc8788835308cc10e81a903ce094e17481ab046a09fc3ce41e783521e740f3853d05d208744b182f111e2077412942578f62117c3da425384a6168c3d242538e161d543d289710f51079e09083a50aa61e9a0d4c121074a154c3d382e904660874170811d13321e241748233043a0b8408e899912c60bc413a8253053606a412b81e70e6a0cd63d288110f510c564c687a485370ba410e825304ea0ce429e896305e206ac3d2898d0e6a26fc457879884a704841d2855305d201c64b182f10536087417482db10ea08cc090831500e208d40d482e1065a06f40448081010a00141b684e906a205643cf8a1912f6094c1ca839b093e13e42e7860882b3151413a851502b21e8c21b83d10b2a1cac3f1870d146505661628615012e04f41e183a50a6e182425c84950f4205642e58767006202f44184097800a001c04b833486a30014003846108d604f43d18335815e113439d42b58a2a06cc1b182d8855b0ad42d882ac862b08bc3cc429b83ba245c119821d05d20c5403882350352093c14d431585d208bc0ee806700ca0cd44b1431384660874174823b034a0e9a129c4490a420e6a038c1a500e108be0ee891705d2087439a873703be0c4c140822f1312148412984ff05360dcc0408089135108be174821d0e6e0c4c14081df035208bc0d58735122e0e9c393831486270874174812104661bec18943158f221e4c3c58a9b11990c4e10e82e90472077c0d481ab122e1e9c189878880e30774038420383be0af20eec203043a0ba4119827f047207741ac83510b2e173427e420385d205f418a896280e30ba409083a7045e14f4038852109fa14dc1d283bb12c608741748121074a256c2ad82330df6097c2be82030fb6112439d42038a2a1e7413a87a30b221cac40f870d0b66263a038c233035606dc1748005024208741d3822f0df60c4c29e800700e20b6c17082f1065621d42298203015e04f43ed83fd0f39080e4df85150356061c09e809d040625bc3cf87a308d6292a101c1ab0e8a0dd428184ff0ba2156c088802b0f3a09d410186570b21114e4ad8479074a185429b86090a0612541ba4071937e14543ce896b0f321ea43cf85d70b8a0bfc466881d0e161c5438785630abe1d5435986810e9a24441a482030bca27ac0a2845300e220aa189c53d043a0ba439a831309c214543ce896b0f3e233438a870f0d021cb428c85910ece156c45c894489c3148444784fc874f0ba4090821d046606dc0d5823904c609fc4a383a70e6a1e9c2a285150f52175c15e82f104a2)) (q (ReplayFast.packedGroup 6 0x1e7c43480490a56288441d8023004e108408981991211023e0d687a10ef6023c048879e811f1e842eb82ff0f2a25343a387530d221d5435989110bf211f424384a914a20d1c3d38263048609bc3cf85270c9e0124106883b084206f400580b3148a0ada031c085035a0abc2ef82ff03d6175c235808f02e2239c3698481090e1d1c3a9874d0ea21d5435987050bf20d1c25b826300f2090c1e4858b0f4e149c054822500c502a6054804914420e6c013883a815311ac36f85d70f2a1e7c18588c906be153c05080a7080206bc315408f835a11ac2eb8085055e177c17f808f0f42120c1f8845310de20cc3ac81630fc61e7c47c80491531023e0d6877b010a0abc054808f012321a4024852b0c4e0a2c1048863037212d4004408f810a06b4157877b0152102423585d70bbe0bfc07080c50f3e1e6c1af829d129a023c29a88370e8e1d342c687010eb21a8436f84870bf2223416982470a621e7c1558637061602444fb40c58a0201a43cf8009007a02b40dc80290412058c0bc87a70a1a1e92054c1ad081211ac2ef82ff01c2253404787470e9a163434886df08fa02a443480490c4e108405980cf10b206f415b82a102d102a63ca846b01c225343a6846b0dbe1e7c1af88c30a9e0ffc20083f5002a06bc22d408f88d625343a88705018a1d3436f82ff0bae1d1c3aa85f90ea61acc34888a30152090c047864f0b7a291447c801707fd12d605587d088031c3c36f8a6907fd0abe227844708521eb417f85670f41092e034800882f3148c481408f855e023c15841698b7a0a7c20083ff06c6116a062c48702d102a60bc834900f212da047c08f080216d425a85f90cbe092c329408f811e031432e865f0cb2194c054824b002e167a0d6c1ad0f45070e16282ff038617f22f8c681029906b63ce81ad0f111786289835f0e460e122ccca930bc217e22a9c163068d12d61f883f5018906b60d6865b0bbd109621b88d8838717c439085b70ffd06b62ef868f09061e842cc842508fa03843d281ad12821e7a0d6c46b0bae0b1417f8437035a1a4c38082ab038617943a686df0e1e28ca0e1c483090e12042a0854d130e0e740e18661055e0ab415080c4884b121c23e82c505fe03842eb846b0aa60dec28584250d261a5c3f9871d0bca26442a0854d0969154e274847d0aa51c862b0850f132e17c440c88828d1f177c17f846b0d1d06b621b8517035917c634a875b0d2e1c740e3850f0be2265a377c4370f3d17f617f85610bfa1d843ae869b0e3a1f522c6c5d70b1a1a3e2eb88b28bbf02143cc427b838e25ca031c07900c6177c347827a884b135428581c708121ffc11d82a101660314212865d06d2291427787ed0509140e1dc8027072d0a160d9828483f71d543488502806708040fd80328a070dcc4a580b3055a0ac40de85b70bf2156c281450181561402367c1c7052d196e17f82c502e211b431ec7f91299167e48f85f88b3325243d1456788a61e7a280c0cb013506b61af87e3119a230c1ff81ad03660fd422dc6310cb602a210ec361091505363f5869105fe071c3ff81ff0476220c14f82a1029a159c062865d0cbe08743154453890611ac377886e87a31b842d98452877b156c0de8500850b0d8c271402980b604f409a802908b60ef20ffc6910eaa07fa10ec65304e607ea042c0850f5106de1b58921123902163ce88970d9e06dc04287a28413149c42d41b7907a1c82042c6cf112e1e94042802b007a010c02483770f3e233c21b81b70c7902163678897010a0de410488690a5623ec48183b90732009c2cf8a2084131e8421587a50f3e166431e87650a4e23540d580cd128d054e01283b8810b034446781110e4a0ddc0a9842100ca021404384a1041e24241cf802706cd06de44b86cf0f06263405980c9019a01ac20b879b05f206dc4818505101e1f1c3de87c906be0f444e3898b071506de20b879b05f2178c0ea8527050a082440787c70f7a00240db821d0a9e1e5a4c6c84d110a054c08648598a4e216246ac10f109a221241ec1d901a2235441e884d0e760022429c85302211e0e4b880ab0f05216644f820c8f0b14a44c6478381a225c442688588b3316643d246cf8d9e1e8a3bfc5d707f51d7e3c1878507de1dfa367c88f112e1b3c06888cf06e625c415f842105e211f404e879f08d62444461863f0ebd1b3e44b86cf111d26361f5839892fb09d4497497b89aa142c51b497181a2043c086807f02a5118e240846292df0a5c537838692c70fe4047841492b706dc13e82068c770d7c31d45bf8e3a16fa4a7c0ef058118f63d0879f0ef6120c31e45998b321e9a4a4c37d088e1e824a3c89f041d25160218187021517c62d985f109d9234626a835f14b2138a31ec36b02e211b431e88d092430d7c0f849198582269c15f491785b60af43e2c2550f8924561a1834504e605ea061c65f018523c608f894900d5239e0b88a6091cb05940b7863491a3120c53948cd86be1c343f1894f118505a60b484b2901f120c4d2880f0bfd1c4638884e6912f111c44b48af8bae19ca44bc7a90f46223e1be87a08ddf0fc43ac875f0fc61bbc542488581562166056800890a7061c0a945f382ee16ac21c846b0fee17cc4104597800e165a2b4c5690f51026e08f809a904f209c306483d83b20b0a418c0cd10b1209e24e806a88f30764574820c877b) (q (ReplayFast.packedGroup 6 0x164c1b380df8792242204ac44d0a46175c19c81bd03ae074c4028113022222140598745012a1dec00480df1012008c0ae874701fe1a443d5879a82df175c2a2803911221d1c3a9874d0eaa1acc36f89110bf2156c2af856309fa075c4028113013a06dc0b780ad0ef9095601c844d0a460ff43d3854506f60d7c28982470ab613ec27e837503ae074c40287cf013a22143bd889108e61d3436f870f13fe1012123c5d7048729f42fc421787e210b410b4235846a04ec01c88a1120a1e9a11ec8550a9e1d34387880a846b0594163413b82ca0ce409d421d8086044a0b2c1650ece00e42f78339043a02260ec844d11421cdc55081230a460dd40c4885d009226240898a1f041a268c547815901121cd2119c7eb129d08b6238848a843b1e9401c876702ca22840f3c8350f4d05963b380fd007211342eb822d07fa05940f3878b0e4e0f0c3c888910e8e1d4c3a6886b0eaa1acc36f878d0bf224442ad855f0ac626244fd81e1043a02740b788850ef105be1f88473080a0d84245816f04ee0d1a0f3c165007211341fe84e90bae1e7c3d3896b143214542a2881d0ab6157c2b1896d131227ec3d081e107e2087404e888503ce1dea0b2c78906f600e422683fd0bae1d0c3d3896b0a8a20742b182330f420344499897106be175c04e88850ef620243a387530e9a2a2c3aa86b30dbe0f341ea834710fa05942cc42338f4e25ac4ce422d8f4a00e4116879f106a20043d3422d8ece0dec1bb8039089a233c3c485110f420d7c216836b0eca07e40f7896e843b112c402810d022603343b941e788e620243a387530e9a1d5435986df1222079c10e8404844b21542a781b10e21085e2398a0d101108261af854514720b620f3c16f03cd080e1f8842d062907de23385e883e714243b540fd85fe03f43cc41b783ae074c402876d001106962a2880a81ff083c16e82e3045a0bba07ec76705f21e6c178833b0072113407e82bf057a02cc06880c9019a06940048023003607cc08980ff044a06da096c77b115e1e7a07ec2f105f200e43cd844d057e0af405980d10192033409680fd03e6082407fc80504aa0b6a07ec2f90f360bc415f80cd01920af419d80ff01fa07dc15f80c9040503f607e80ad003e0b6c12a806b0f12228410b892b051208f449183e30aad03fe15f80c903d603fc101c0090406245a07fc2bf01fe027406680c901a20af422680ad003e009416d82331256085e1d18950825b0be43cd82f1057e033406480d101660af401c844d0676089409681f3036f1e240de8039089a175c0db87a10f2a044c17488050ef6078423987a50bd21d1c3f5892f052e1e9c0f4c8010f3d04b617882f90f360af40de82bf019a03240688039089a175c19d8339013a03f407f812d05de02c400f802504661e24450893903b209f410b8a21124614141e481e9046a0d4454587be846b1dac49787c083d324fc0f442338bae1e843bd86730f3e20044c287a707d201ac127821b03c208dc3d2853d0a1e2a02112c2f1057e033406480d101660af401c844d067208941778189025a07cc104c1130f1206de3d081a70012077c0ed87a50ee61e7c21681b6834f00fc01b879f00d610b40f081b70f4904b617c879b05e20afc06482bd015a04b40d341f78da200220d3c009034e0b8a040c1b10a8e02020f9c9390086064c08941e98f920e443e3403980721e8a042c1730c9d018e3488755010a08d201cc3390bde009c3b385d703321fdc19c85ef004e06643b3846b00c606ac17882f905fe1e6c3cc82bd057e06f40f48789082e1b440ec87a5094e1e9c293888f12be035c44f806b007200220f4c2ff06060c040f4419983321d9a0f4c43902ee11ac1be894d0ea61d3435986410dbe20a456c890f03ee031c07c40638bde0ce403141b98bae169c2d4855b0a7a1cc42fc4063804e1d9c031819983e60b2c3d3804d0f11018e23585d7004e1d9c0cc82f105fe0be418183010f321e6c0dc82bd082e06f40ec87a5094e1e9c0f4806283731d9c3c481b908d6175c0f4ca110e0106e60dc87a712d606b2031c58302ee10e456484830f42257c035806d00c506e63c4858306020c0c2358177087225343a986b31552018a0ccc5d7004e1fdc3b340638c721b6423585d708c612dc0cc882b07b615041af80630bc906662a68199122506b623585d70a8a14542f2881f0ea217d43828ac883330ea41d6840082d30dcc48084ff10f21e640de8232825f028c16586650cce19bc3f186ad0252101c1a5834513fa20a400983b504d60152095c24909d903ae239863c819f148c0dd40278f52009c3d140c5877a17e2054c36b0a12135432884f10e3203aa048c4d50b7d023e3af8780804f009c3ce4085915217e2013c1ad004e021404788690c4e11ac1be894d0e8e1a443aa879905fe244423e87a1089e14ac024893d0b36108405980cf113e21645108863037a04bc00481e90f56008c0dc825b0f36044c177812b05c5023e2ef82ff111e06b422385d708d625343a3874d0d221d5436f89110bf211f42ad80910dde023a048c5230a4e24c2047c421083e1e7c059837706be13f41ff81bd0b7a0ada013c0270f39018e200874c804f06b404282af0bbe0bfc031842b086e1e84235808f024a05c436987470ea61d543598911068e11f4131893d004e1e7c024852b1442218c0dc8008804f) (ReplayFast.packedGroup 6 0x234209ec5c7027904e62e481388153171c05441658b961eba08fc2e9023d053617488f0827b142411741398a1609ea09ac5cb0d9d03fe2e0825681fb171c0f940d58b8e080a062c0470f0902d62e38296812b06443b740898b72101203ac17304ee0d2202ec271116e2bca027c1d90f8d00d6052803501f100e61f888c501d61b6a00cc08901aa006401c805d00ea1e643d2804f088218ba027c03901fa0bfc00c85710bae149c3d08095009e0dd204ac0bd09f602d42ad881301fd01d604a87a480bb022402e803900321e6406a862f00721124220879f00ea1e8202ec0d50bae006429380391142187c400862f0f3e11041af823d0f42085c3ca877b05160174284835f08521e841b583f101d61afc1c386a901fa0314074834481d70dac373890b046503163d085d706be085c3bd823d0f2a142421484d501fa00e42f7833903e6231447e81bd0dca14f415e82a9135e1acc2d0825f018a0cca06ac019007222843b340958a4e187c40081ba81131e9c2a280eb011200643d2809501a903fe1f8842f017a0ab446b8414812b148c2eb81d9057a13f4178855b0485022607587a5067217bc01c80190ece02243cc82ff0a4615142eb81eb01fa12942f381dd0e8e04f413486910eaa03fc2fc89110f3e156c23e81690092025427e408582ce021206ac0eb0a8a175c07e803911221d1c3a9874d0eaa1acc36181350bf224441a183450ac616242c5847d04ee059c06a87a50dce1e643cf8995089207ec4dc87a0826b0bfc3cc40eb803207ac075412d813a047621688c481d715842a285d711221eec15d874704ee09a43f5875512ea17e40ce82ff02dd035621d835f027603a41c540ad806e022a00cc0190f1101d617f85d701fa217c37886e9101a1acc3f9875b06860d14448894d122217e445a80750a5e08b200cc039015a200400c404f885e0fc41f384490a36175c30f83bf0ef61f6c51784d108c211f406a85e8803302b40278019007203ac07bc44107f903ae3cf812d0ef610ec28d85d701fa00e41ba84fb0ab6145c1af8225106e1e5402e85f90ec21d6435987f30a6a20a41a289fd15da11c40b3882a818b0ba41a1834504c6058c08f8461098606e202ec61f05e20be43cd82e912aa22c41d2855507c211dc02e85a9078e0a041b2811d02fe009409c40b58de2203434d875b018a0ab200cc039015a187c47b8018812f1acc32086811052279432780b701ed00661bb804f007203f400c87a50f3e1e6428580b505fe16743b087a1122211044b0401986ee013c056814d0f3e1e9411e879501fa03ac3bd80390c3e05943d08441114e04d43cd82e900d2025c48c8325064e035c3ed806b0502222400483ed003104d621d835f106e142c07e813500621aa435f87471052273c4fe838b129a2bb413f41358eaa258448840198116006437d82d7026905961af80310876142c26a85d707e20dac4908387123a1afc36486c10fd61d5435e86b3118e0a5c45a81a1105202da0a6c3770072187c17882f90f361e943cf843b006208f43ca814d0f4211044538097025a1dea04bc95505d20e941f0847700ba132426984970fb6086c04b412d887604b20a6c35f0a1613541b58921070e080c35f85f514cd05060b580a303ae2022027c0ad0072069c05681650072187c07e804f0f4a1e64285814d06860d140a0826302c61e7c517852507ce11840dc414181fa142c0a685d7007212941a289fd02f6077c40481e7028224520bdc35f0bae05ea0a0c91102821d8434d823a83bf1d1c2f8875282f70dac1a1834513fa085c4458273028a05ea027c5d70072187c3d28767089a20041bb879f119e0d7c3d0821707e20dac216877b1242062420a840f016611f442984bf09a20fb4027416585fe00e43cc8165034f1d9c22683fc82cb00e440082f90f360bc42eb803906ee1e943b3879f089a233c11e835f122e1e843ca82e9042e1dea097c16713cd02b605687a6825b05ac239812f118102b60568788805f1d4c3a6874f0d021b7c3978201005e1652056c12d015a059401c84a501fa13a4078c54504ea175c2f387530d660d2c414874d0e1e1b7c340830306020bfc28a89d911da00bc4cd8200805f03c407489d5005d02b60568788827b175c3a387530eaa1acc2fc891106860d142b1814504ee05ea056c0fd015a069a08fc069027a04e402d811f001104b613a80fd0259069e13a812d86862ad435540ad85fe1e6417882750bae059401c82bf057a02cc0f081df0ece113406680d1019220143d080090a8a14540d388ed02260f2404e80ad004a261409641c387b2164a017c02f006223720b2c78902ca1e9c3d281c30f31079e4fe8345028a24520a6c2ff0d521ab434887eb03fe19f411d8991081605320ebc66901e903ae0b580ea8103143c04041b78b0a1fd4404416582ca1e220b7c335039905963d2897d0f4d00ce322803281fb0ce407e80e105961e2402687a70f72059429181d909fa0af42ad82f10a8a091a0b2c0fd0f4a03841658789009a079a09dc54506be179c3a686df0e1e2baa07fc5130a8a0d7c40484730e9a082436f870f09be16e426c8405014e0284000862d11ca294207ec03901fa059411a82c70bde11341fe813b0a4617543d385450bae09543cf8049071a1e840b78095041a13f4131855b110e15f42fc880507421d74089872f151e))))) (q (q (q (ReplayFast.packedGroup 6 0x11f430580f50b5617743cd800d06961aa437380e90bfd00363d382f1048209c400681c281eb00743d382f103721854020860b0ab603d40978241037503d617881b90f420fc421783bf0ef600743d380410c2a183423e860b05ee052c3cd81c306961aa435586ad0dce1fcc33385ff0bd2179c07a85c708c2152c3d281990aee1f6a0e1c7a704e225ac3ca817b11b621dc10f857a825f1e9c09781bb869606de18986aa825f1e9c3d0827712d606ec3a387eb00e7236c15e87a5037a171c3ba401d85e206e43d0842f0c2a183423e860b092615b42b783a50f4a00740b1816b0ef611dc02cca2f0f3e035437486ed0e1a1b1402c853d1015016630a860b0ade1e940dc87a106d604a4249856d074a1dec02c847707da04bc1e3878906b614444f7401d85e206e43d086150082182c2b787a50b8e124c2b683a502520fb4306801d0bba1e6c03980e9816621b2039c42f08fa05042ff877b0de2063423b80590d661904269834b01f2098c0158340803b1854305856f0f4a124c2b683a502520fb40dc87a1085e0fc4306847d01c20efc3bd818d08ee016451784d30f3e035437886e90d661fcc1a585e704c614f41a0812f078e0074028404180820bcc3cc404181d21e6417e82fb0672038457c82f10082176c2ec81b70f4e176c2ec87a302ee10e4235897f096e1c2438086b30fe6068403941b78c261834305857308fa1e8c0bb843908d62b2452187010f421fcc29a849d0bda01ac1d98952808306dc2c180e90f320bec3cd833901c22be417887a302ee10e423585e90ea61d44359870515b21384212826312d61e54006879f0ef605ec295806912ba002402081c8836f03a417887a70f4610e43d1861302ee11ac43f882081d303a40e187990bb617642d5833901c22be417882fb05fa06da039c5db0bb201ca0dbc1b90c2a1e84306842f017a11f42ff80970de2068444a86b30d9a06da0e1c0e90672038457c879905e20bec17e861510e6183423e8097152a06840ce85e70f421a9437886b30d9a1d040dbc085069506b644f85270b5103a607482fb0f3103a607482fd0f3103a63d382f1003203a4094806d037504be30c860d093204a444f85270e7d03a6178861910e6183423e8097062201b409440978e8e1b9c4ed40618fb611dc3f8402f85ea04bc33b833f085e0fc447782f305ee1d4c0178061014a03a404b402f8ea61a0429f874b11da00bc2ae81cf0c5104a630c860d0c1612642bc4073905622544f84061835a056441540558bba08541098ac1036d014e122824d073a1b2c319864b0daa1be4039848d0d0a1a1c373872b081e164c2c8837f00c10046122824d085e0fc42a587470ea61d343a786e70d161b7c3978229044e164c2c88011075e014c32386490d6a1b5c02a8061106e20e41bf848d01c61042039c229044e0044029406180c209340e1405580c209342c9859107060f62006c473014600341a586ab0fc61fcc47a8808801b11cc05181d70ea61d3432086710dbe03ec094840700e600341da805483af11cc05188090bda23d437286410ce203ec0948073001a0edc02a4141828216d435c41c1898e1c0456141bb833a2bb441584710a9a17b20dcc61510e506de0ac83b1105506b640b88bb1051069e3f9819d0bd217b429a85d9076618ca0d0c471156106762ed81f6833302743bd811f0f2905fe02784d709c62b1c26f41798f4a0dcc3d0404f88ce27d2012c9590e660a8c5604019804a013c0bc87a30be600620bdc77b05d21e520bcc0e103321e8a0acc46707e62562091c64d0daa0f72031c5c500c503de2ce879881e3070405b40c38a9e23fa012c0250bde00642e0856901ee1e92012c0250f4d026e31880c2804f111c2268569004d017626a87710ffd013e00c85c50b8216bc01285ef0ece1e9c3cc85690f4a034422381a71266233c3d1837312e210843cf809d110a11f421b883f0ef500ee2a684de80530b2c3c44025809e17bc19c80190b5616bc2e085c50f321e942b480250f12148c014803b06f6287c067403b92021e7a014c1d90246148c2c18417058205641ef83ab09fe05e41b9841d0fb61e7c265843b08c2094a012c019009e09d416580250f360be41a186ab0fe60b82012c019009e16ac0db877b059603c402e879505d201a42f785690b821e942e287990a8a026c50c879f08860dcc51380090d4e00ec1cc8503072e0fa404380250051026e28a804f059609d42e185c10b5a10ec018809a81e3006402782cb04ea17040d680f081370d7c26f89930e2a1c4c38783d50d661b1c3968349070e16440b3856306e101de06b809a809f1d9c02780190b8a17042d585ef0f321e942b4807701a2111c13a8933117a25c417888850ef622dc404413f88da05c41a388230849013e00c85c50b8217bc3b3804f00ef1e643c487a50e6e15a2027c767009e00642e285c10b5a16ac2d885ef04ea05ec3cd85450a2a19ac51d86e311da1d1c3a9874d0abe158c35086b30e1e0b4c446834713b204fc10c80770d0505ee13a85af0b561e643d28569117a03442238327064a24cc4b8809d110a151428a877b08e6256447687b107920d6c1c0879f06e61dcc1c9404f80320bc42e285c30b8217bc0bd817f0f3222f415e804f0f1905fe3b4867511b61d8a0bdc01905e20ce43b389bf0b8605be45e87a0810309b404041698a12) (ReplayFast.packedGroup 6 0xc2416981490bf5012e051843280830e7c1d18558806b211c08e40258826103c0608994803b07444ad401b8dba043a008c1d90a3d003600c87a8800300643d480110001002e2a2851311fa16cc09d40018082002c091800d094a1e843d386150a8a006c3cc80010f4a03143c4896b0a2a0a6c35586af0fe61cbc2f385910bba156c2fb879a8003048c25287a100161e9c00d8799085e0fc42a2858701ea185400685c709aa141c2d184df06c600043cd83290c16156c0e18591140e0d0a00dc00d017a172c078834500ea059c01a40018b0e00342ee80770cd61af43a982a505461acc012829b0001002e020861900162b3428d80710ba9002e09187a1085e186400e8583001a006407083790f4a015405180a50ef601843cc80af06620cbc194805700da0fb40c6805300961e243cf800b00620d0c00d8a910fce0212029c5c707e218640d680530a7a1e7c40580eb0e15018625280e102361e6c030804b0f1216743cf406190ea06341f6832b065a186429381ad0fba14dc3038061016d01563d2812306f21e8421780e100aa1e6402b812f00961e243cf836b023a0d7c01888f2825f171c02980390f3d015e28481e880ab048c3d0842f0c320074252800d0032015c08d80550ef61e6c23e887506562804030818d016f04bc1d2408593ca08040e280b680ab172c05e842f07e2003435286990cc61bc437482a1053e1a6c3f18055055a072c042412980d621d457a41238082048c24a81b9028e1854220890702ba182412f806b0ad613cc2ea412382460102028c42114f2109a020c0510081048e2e7877681eb003438a870f0d661d3407a40f18d521aac34887f3056216dc33540418f3201043d140e38cca1f8c063c0a3041501fe420807f041902e603589270aee182a057c9270251015e1f880bd0d71011e023839480a300343d1817708d61fdc1a285dd0d561ac43cd87f30e0a0ca42f68ac908fa183430980ae80370dac28880310876129400c816700361f8c02881c5040219e433f86e70d8e0502028c5c706d60fc421d80b90c721afc37e86e701aa105424680e31399006e288867b0d8208040e280b8801701b42e3879f06d60fc421d878901c2098c133826b0f2a015c4a1808b00a2006c002800b044608dc29e8921027a03c420a40b9870e0e241ae8122812f11f406a4035801a00643da83430c7200d437e8097091a176c05c4041818e01020a0c16307e2171c1b580d5082a0e2423e80e3079224ec23084ce8237172c08d404188720102090c3290579046e2ee842f07e202f414e82b10d32059434986a30fc60b4409082d280ab2b044e440258bba00342f387470ea61d3435086b30dbe0d141a189cf02e60994042866d00aa0b4416a85b10b76046c2338024825f11d43f8412188aa052429981a3091a1bdc56089d281eb0d141a18167006902e6063800d0ea602e43598074818f00340bb87f7068a16dc3f440b9817a10bc00680190e8e1d4c34886b311d20ab41a28343053e059c11f80850c722b0437e8159091901de00686a90e8e0d0c4e780348083003400c817708d61fdc1a285b70b56176c35486ab0d621a440d3870505621be456480b9091d00d60d0819d112900be07e87c0805314e412c857a801b006400687a880230384017400d801a10bc1f8801105e203843d1817708d600a42ee82f505ee21ec41085e9013e029423e87530ea2183432087050c261e9c509842502ea1e2432186350c9e036c07c862d081a1364012402980221e8c006842f08120104178879b006a1e9c235817700ee00a44b58545104901de07080db057e02cc04c814105ba05ec138854b104900d602080110f46003421782f10c261834305847d0ade2b243d286ff0b8e1b9c4ef85fe801b038401780110f4611ac21c81770f42010415380f50f4e00342ee82f505ee284c2f487530e9a1d4435986410dbe1c1456c81b5121e226421280c70c8a00d4465400d8f3600443d080f50f4e1e8c235843902ee0104178801900ee11f40a78611001a0d2c35587f3034e067456b407788d605dc56481c10e121c0404e80a30d661fcc3bd8ad909c217b403b826312d61e540bd853d0472092a07ac0110f4611ac21c817700820bc4309860d0c1615fc23e849b093a15b41d280f50bba208207ac3e505e20104309860b0ade1e94036855b0c1a11f400887a3054e2b2438087f30e12190435986ff0fd611ac21c817700322b64410873d0bda098c12085b30a7a0c440d685a902961e2428280f903ea13b2074c739013221b2062c61500a6033a039c1430241016608e8a5b01a9014e295893480230384008802f81b600a200ec49301c206e4306860b02521e8423e856f0ada10bc3d28379074a171c00e877b014611cc52e836b0f3e012c22480c4803b06e43d0842f0252049423b818d00b100462528041054e0bc400c80e103721e841f8842f003a1e9c074816b02ce05cc19f802f0b5617642ed85dd0f360c4403980110a960684029402f81d20cfc0b9816702d600743d382f10c2a0104305855b03721e84252801901c200bc17a879b00e6004413040738c2a183424c877b037205ec4ae80dd10d900be0b9816700820a9c00c8311005e067454a81a1105500be19f84a500820bc43a3874f0fd61cbc03987890a2a16442a4802e81d3007417881b90f4210bc02086150c1a)) (q (ReplayFast.packedGroup 6 0xb040de809d109a078404780fd0f95023e0f0837b110a023c236822b013a1e841b5848314b9023e0478786805f07840868103030606f40e8819904da0444085809d005e02540838207110a1e0413b823f04621c62103c199020609b40bac4470221041e22787fa812b09b414a8527041d00be081819904da044413b810710d205d40cc8183037a041c081814103c2081c496834d00860254107809d0a4e00ba103c2bf0333060c0ea81070331060e08381030282060c494834d15cd066606682b9115601aa0bac10d020e0784434815103421f0a081c199020505761208356821b041c3c7831f1155041e30b87a904e607840838207037a07440ea810d1022087411e85c70bae088c04e833908560fc40ae81750db5088e0838207037a07440ea810d1022087411e848303c2160c1f789c30eba1c741118049144209065718928847b078419c88850c2e139413987810f9611bc253421d81a2090408b410d90220874452810c840f08f4103826d808609864968938820f041c496834f00860982083c2bf019a041c49482618ba6083a11fc7c9071e1f2a111c7c1071e1f0a0fac45905a107860f0804303e907860e582228307081c0818043047d05360c9818300d502ae17480ab12ba21d4195832d030e05320e9c1d303c1093e1fc80bf082506661418810826b24b4139819504ee0d5c09a806b049e0af20c2c27b032a0d5a03ec2c9036225ec469819880f701f403d83948113029c1b180890509015e02b89d90bca16cc26f828506c21f8208bc92d126e10f208ac27b0519031613e826b083d02ee2b089c30b1e11f41e482aa80df061414082ca80a714ac13385d480271d5435085d70a8e06c41368515145628ec34483a70176276406284e7148216ec2dc806f060e004c0298a9314ee045408b84690bea115a08cc1d904c1045e08b81190fc10b1614e82f305370b1446f829a85ef06140cb806a85eb0a2c165428d85160a3411f42ef85d614ea170c27d0c190b76133826b06e904d60328134835b06b42d24287850e0e4a16dc287032e0b2a043c2af010e0aaa16cc5e10b7226d2075c5c701d500e62e38038804b172c01240778b9201da02ec5c900b9014e2f18052833314440cc42d78b8e0c520a3c5c5028d08d630d823485ab129422842d3894a1282168c4a5093d0b2e26887a2858f133c3d142af899a1e8a155c4c90f450aa626987a28327064c3d14197832e1e8a0c1c1830f4506160c287a2854312443d14195832a1e8a14bc4bd0f450a4621f87a2851b13143d1428b87da1e8a144c4c10f450a1e1f487a28503125c3d1427f89321e8a13ec4950f4506260c487a284f718943d14277889a1e8a139c6230f4509be30e87a284d711043d1418f831e1e8a134c6150f4507860f081c084cf11243d142658346184c0fd88710ba909860ef82bc84b31c34097412385ca048a031c30500c5095e0d1820b0ba9078e0f18007046d095630b831f06ad040e40881d502062112125c6e10b661f94097422d95f62aca10ec1910439082644d820880230044116804906e904d6066811a81230fc40488134848f0b1414d424588e6038a121c1b1130106e60dc86088483010c088423f925a0d5a11ec34f15ce24a211cca3d0db508663aa844311c2285c10c418186d6171c48e81271015039e37387eb01cd057647c869e8247057409181810d19011e29483eb008d08de25c8422846b15cc190860e834311ac289835f0a8a2aec0d0402989d200a202ac4e900a901462748050817302e43d2401180221e92031c0630f49039607287a4811f13a404742338b2e1e92117c5430f4908b63c987a4845713a428c42298aea1e92112c4f70f49088e23c87a4843f260c3d2421b89d21f12067c0cf0f49086648687a4842f21ac3d2421195ca1e92105c6eb0f49082628e87a4840725b43d2420193421e920ffcadf0f4907ee56687a483ef26dc3d241e383c61e920faca0b0f4907ce2b887a483d3246c3d241e790ae1e920f2c4f90f49074e0e987a483c30dcc3d241df89ea1e920eec5770f490766274852c83af13cc3d241cf89d21bd20e5c5230f49072627481e4838b13a42bd41c389fa1e920e0c4ff0f4906ee27d87a4837315bc3d241b589d20de20d6c4e90b01069e27483768347146c3d241a186be10dc235825307a20ffa0cec3190c150666018896680170274216800a831b1774130417b809203440b38845102105de21b882e82eb120c3738755082621bc05982f1057d05ce235885082d712b42578824820b2044082884482cf1114492415d86b20d54146884882870b9c0ae818b02fa21240a1415d86aa0d6414c884882b32194413414f88d612c429a8700815b0a44056414b8bb611942f241498a961d5a0a3c5e3105900d601a898082870a1c1a9414186b2267c1aa413b8c2e1832097c5450a26137a010c02107820d9a065c0cb0845038e071897a82470d641a98191109104562f182d3111a045408b8210823712fc44e40f58c42175415f8105019a226c1ab40f18a4a2172071c54f108503162a8822b076a139a060c0d110d901de26a81c700ed02de23985e50ea2028c31f8406815f13541af851706da22b2042c5dd11c501de379869b056501d643a81290c1a056c16e4071885623e2030c53d105d012e071804a80af17642a085e480ab0b6c014860a80a7) (q (ReplayFast.packedGroup 6 0xbc418c802b0f36177414e805d0ffe1a4c3f1870d011202d2050c1a10f4e18841bd82950e3e149c01b820b0ffa073c455815480e706843d3862106f603840398789052a1c7c293803715fa0b54105807d0f3101ce0d087a70c42050c3cd85dd07f5018e01588be806f1ea42eb81a10f4e188421b846b06be0dec19c82950e3e00dc0318767009a0b5415380cf022e135428485c100da029c177877b02da028c19e8a0f0db61b9405087eb0c8203b4039830e814f238c3ca406383421e9c310871f06f600dc16a804d0ece1ea42eb8527086e11ac1af8799129a14d43a3874d0d261d6436f833d0ef6050c3cd814700c6220423e80b300a102862eb86db0dbe1d543a687030bf2179425b855b0a7a195a01bc7a903421e9c29386210f66223a015c02b005b1dfc3d4402b83d606843d3843708d60d7c050876704ca00ac2e884470f4200b43cc831f01e900ae1bd81a10f4e07ac050876704ca069c31087fd1022145c21b846b06be02ec04e80a7022600ac05886e107fe16d41f881770f4215042a680cb02b203bc01b819b001102c61bd81a709aa145c1af86c50fca25a41c5880b146e0dac1e4853d0f2a1e8414780b0817706843d387fd0c2e1c7c3c480a10ece204421b846b06f6069c1af850909aa101c37086c50fca202c1e98a370a7a07bc0fc879501fa0e2c14787a1079202c61ab87d9083d028621b8031117e05b4051833d08321b944f6864101e501f630b8767085209ac221846b0f3e14240d087a70ffa056414c807d01b602143bd816d01460cf437286e10c821f9407d83d30056201a042c617024a050c25d879b010a28a203ec2a70f12106403e88bf0f2a0c8c3bd40278a8a177419c81eb0a0e009c33587470e9e1d5439787a90ac217042fc83070612028203cc2730161009e28384d50a8a17743d48561004e030c15d822d138209241828309035e01e405d81cc81df0ffc1fa83f30fc103b6126812a81cf033c3cc40e5837e0aca05fc29104fa0b8416d8864817719dc31a40b58b720fd401dc03b02fd02862c880a10b1d02c60c78358814301e413c409b863e055c430403d925200f204ac7bb03da129a047c273063e25dc44d827f0c19022e0b588ea80ff071c2a285150bae03fc25387eb0e361184394875b0175016618f813a805b14441b581c70b960fc41ff86db0dc21b9c3f580e70d8a0fdc27780bf070a0e1c26e84db079600b43f0405387e210ac24181f6808f02a402e401395661d1c3a9874d0d161c3c009403d84de00f2021c27b007b0bdc1ab402781da0632011c041094500861ab8353031e0bb200fc5dd079d00761d182d08023075c304400b8046005c01e80270086064c00580110162044c00e809d037a2b4402980fd0f3d004600b82768017005c01381930086019401e80190f52008c1f8840900161e9c008889f051606d42e384d501160084023879f085a14241b58059003e042c059841503021bb429e871d109d007e011809d0202007c07e884d001206f412840598326010c045811300b204c4154400b8046005c0138193008600f413b80530226002c3cf403d80321ea400b8268803b033406480430aca00740044017802e033400c87a9012a00f404782b9124e21643d381a10f3e113c2958a8f00fe044a047c095007a005c06680b301362b443db81cb151e023a04dc023085610240da85c701361e7c1b5891d03421bb43d3871d01de216204dc44f0a5624e41cc850314d5025600b80c90012074406680190f521e3c02188590f4e008c368840903421e7c22788690a560ee430181b501c9023e00b80c90da2002404781871271023e00b80cd007a044c047803d10b2113c3d381a10f3d023e01e8113002e02cc0de8ad10046171c215844f0f3e0dac48e86ed0e3a02d200bc017057d009e3c7800c802f009c56881d10046003443689270f36023c04a85b309ba136c236842b07e205c40b9810310f6239c3a88017014211fc38289d10fc1025601381d1001a249c047846d004610ac1f8804310da1e6c56885c7081206d407082a7012a1e7c1b585dd02e6040c399887b11ce1d1c00b82a30dce247415284850135040e5068172812b113c47d852b02a6043a013c027109a094400440278e7600f400282f1004e249c1988565011e1e5442c844f0f4e1e7c138813e804f1cec017802680471e8422387a1119e1e8401180d1109a002449e88b915a2069c0b78095003221a430287a880471e84467816f020621043d089710212008c392820e820705bc3d080d10222012402188b903aa2b440358161034e255a058c0430326044204ac02f0f39023e3bd88851289017e28384d50a8a17743eb84de80b3017c154402f805e01643cf402f805e0784024817b0a56113c0da850280b301640688845012a20440ba4059811e033402c810503c224a412a822b085202cc01781ab0f420dac48e812707a5016613680590322098202cc059157200bc089809d011e033449481ab03c2095405887650f9502c63dd810709061f2202cc113011e03344948103063e0ae41068527005e008c04e808f019206ac0f08273028202c409982af08fa041c02c87ca820f1eec02c87c8820709cc0ae408f908a204404a8111085202540478276812b00bc1028043125a0b0a047c84510220784085809d011e0a54293820d037a03f43d0408f93da) (ReplayFast.packedGroup 6 0x1354002837b034e14141af879b0bba0a7402287a1018a108c3d480b3060a1eac34986970d461c343288a090e3a223426f83d3050a0fcc09c8531033e1c1a022c5c901210096002835f06f600643d48017004a01143cd85dd053a0bcc02487a704ae069c06287a107e210b4023871f0f11012617985dd00be19ac3a986b3048e1e240e585d4808b009400280190f52005c1af80330f4e01243d0803f008a1184239847d055e06243bd404980321ea4002837b04fa1c5c0624045807e11cc3bd8189007e11cc3bd847108ce118421685450a260d7c15483c9001e047404e811f0f2a09c42ca88ed0e5616cc12c400f8b96151428986db0dc21b9c36287e5049e0e2c09784e7001e135a01fc42d07e20d7c1ff824b04a500ce002837b006611f413e827f0f420dd409483f1085a07ec145819305ae0aa43748461155900ce306832b10ea053417a4025800a00643d4801706be0dec0d0846b086e1e9c00d800908fa06e43048509034e13542e4855b083e1e841b583f1155e13aa00dc1a10f4e10dc23580190f52005c1af879b0bba040c1fd83f10f121e8429387b2801300643d4801b079206843d3843708d6005c1af85350e02206c259877b02c600243ca854f05260992004c06905d202ac004807500b602b200dc43706be053a00bc00704d200360d087a6800f1884309800d0f390016002879d00321ea43cf80010ece001c2828a190a5614942e6878912d61e9c2a280170f36006c3cc80570ab6182c178829b048e16dc0db401b824203042fb81bd0f42156c2e382cd0ee9005e00380050f3a0064000876714321e7c29285cd0a561e244b58017008a1e9c2a285050f52177402f82c50cd61d2c476835b0f321d4c2ad83c90d66182c4c282f10aa6059a00bc7a700321ea400b806b00361e6c16288310f31006e43a860d0c16056c01482e2802f151400c87a9149e2a0c3cc82c500d9001e002879d00021d9c00c87a90f3e001c3cc8017008a00fc49382bd057e0324066800903b61dca00bc0050f3a00643d485d504d21e7c0008767000e1e6400d87a108560fc430987a7002e1e2428a896b0a8a11ac2f688eb0e9a0f2436f83c50735006e10b80d1117a18140284007800a1e7400c87a90baa184c3d3854504d211ac00087670f3e0a9c0128789009217b4019874d0ea21b7c382800700e6006c3d081790c02087a00dc3f108560ffc25b835b01bd001e024800703a6006c3d0809d07e201c2039c16302e2044c442877a8067141c26a80490a8a17b43a6870f14c6137c0d5835b041e242413183c911d5009615380050f3a00643d485d50c261e9c2a2826908d600044df851504ea17b403988eb004a1d4c17d82fd07ae071c34080330c69009613a85150a8a11ac3cf85ed011601cc47588250e8e1d343a782fb05fa0f5c25586e70e1e1cbc31a82b513b21644316855b07ea080c01287a080db01b43cd40738bda1fd4123406d8a2a0cac305855b03ba015e1668138800b1e7c036800480ab151428a83f1085e015434986e90fa625e41b785b7053e1adc560841a80ab11ac3f1870d0fe6243c0a5805680a7027c3f04005800a1e643d3879f00aa185c13987a90bae17140398a1908d615142f287470432014c3d0407380aa185c3d485d704e61e9c2b0846b0a8a17943a3875511c2272c3d04055800a1e643cf85d5143201f43d085d50a561e2428287a70a8a01cc1f887a900fe01543cd407f89aa071c2e485dd053a194434987190eea0c342ad87670c160bc443282b703220114536407d8baa28643cf84d5000a1e642958789038e172428287a70a8a01cc3d480bf08d601543cd85dd053a17943a3874d0fd61af438789d9056a224a02ac31900aa0674172855b0fde1e52039c1c70f9a01fa002c7a70f3e01cc2828a190a561e242a285cd000a01f43d485d7010223843ca874705de02162f284730ef501f626a87a70a8a0c7c425852105c204ec45e8965005211ac23e849b0ece026c2f684390f361d442ee87051476200c51440058f4e01cc29587890b9a06d403e87a9063e212c4f6813b057a09740af806b03920714003800507420e8c06e836705a21dcc143407d810224bc3ca82ef0ef611cc04a40738f4e175430b82730f5211ac2a285d70bca1d1c03980530f4205e40f3841f040203641d182d280e7054447087a080db18841dd402180021e741bd843b0056069c13980c5083e108c2ea87a905020a8406b81d90bae226c01b8357057a010c144821b04ba29542d28abf004100de139835f063624b417b828b05521184053882f05de14f423d81ac805b0bc43b380310876145c1af837b054e0b242e2802d09aa069c2ce80af0f4206cc031823708460234059823b0d261f8c386803a805b0bc43b381a3006e018c016825f04b6070a031c02b04d500de16480310876145c1af837b0f420dd41f880bd038228d40de80a5013e0ab434987e30e1a0ffc238817e805b0a9c17880310876145c0f5835f03c60da44b4802d00da117c035402d8d7e1b0434887e30e1a231c05a87df080616ec049803a805706843d3862106f600ac3c4871f0a4e00dc05082d5041601f454e8798805700b4015876700c601cc3bd402b81421e240d087a7086e11ac3fe8265102200ac14787950362038c2da81688057145c0d087a70c4210dc235835f04aa02141ab87990ef6)))) (q (q (ReplayFast.packedGroup 6 0x1f8c38688c7016a278c0bf4009816a0ffa003c0010f520064015879c800700043d480190f3a0024015800a8003000c3b3800700061d9c004800104ed00263cf844f00090006000800c8007003c0018005005600243d08003000a003c30b80010f4e09f421d860d10ca065c04382cb08c20f2406283690a260d7c2a282d88013000c0078617002e00443cc8005086a00043d385d50056072c00a878908321a4c004401780221e640018005086a00043d3885f002a1ba2008c003000a003c30b80010f4e0c7c2ea82bd109615140de813d03bd000e00780110f320c7c30b860d001e00443cc80e1000609ac133879f0f4200043d38429002a1b0430b831f0dd2005c3c4803112d20dac119822906be144c1c583cd07aa151414b827f04aa02e4131868d00ce1e541108243036200d407487150e260294051879b0d1618fc02789bc802f033c04b860c8023000c13587a104ce1e7c21480e100021e9c15380150d26004406d8418802b0d7c1f887e30e1a04741ff804f025e004e052809f08e2135a008c00304d61e84133879f00021e9c008885f0dd21c340d24011801e000c13587a1017a172c00982670f3e10a430b80010f4e004400487888023185c0e5860d03d209fc01e400986be144c2e580bd07e200c451a80a5013e028c3bd818f00121b6c37286e10dce190436287e5082603e41c5812f028a0f542dd80e480130d7c1f883ff08c211c40bf870b0e261b9c3638413071611f41e482c6800710a4008879f08861e841f880091432000c3cc801706d21f4c37487f30036172c07080010f4e034c2a2801508d62a7a00dc799001e185c00087a70f12106402a40178f32286400087a70a8a11ac2e580bd001e185c0e081bd0d3a11ac35286e90fe617b2001c7a107e2003c30b80e100021e9c18f82bf0c1a02640af82bd0422212c2a280b905a207d406e89ad03ca0e7c001858706ce1dec03d817d026d0026008879f08861e84007861701c200042e3800901a6135400a8799059e0c7c02c884b057e07140af801c802b003c1f8861700961dec0d4879b02e6177414e865480131e842e3800f0c2e00043c480090ab600a400a8799083202f40e3804b0ef6005c3cd831905ce0c5c16f860d08ba0b4200bc0010f4e0a7415986bb0d2d005630b831f00b2005416883a3038a293c15e401582be27b2004c7890f420fc40078617033a1e6c00482c9017a0a742ee807680270bc418c8aff0561002642587988003184c004871f0012001c3b3800506f6184c3c485d5034600040d3879d00561ff406282f70f42023c07b40118056003a004c0130f3e00243ce80170036005400980090f3a102416a80110f120a543fe80428023006c009840905aa1e7c004879d00220dac2e3835f0ece10a42ce81f10f320354047847d046a0bda00dc0130f3e002400d879c802b004c3cf80090f3a00543b3801b805609da00ac0090f3a0c7c3cc83190f360a742ee82f100261e7c0088429002a005e03187a0802b13541f880a902c9004e30980090f3a004426a8429088603c429282670f421d9c1f887fd002605541f585a90b4e005430682f1063e0c643cc879b0bba0a7400b816501a61e2200bc1eb0832017200ac53d00ca1e8430382d106ae0d4c020818b05ca1dec00f879a8027184c004879d00220a3c14c889b052a1e5443287890a9e1834305815f0ab60afc3f787988023184c0d187fd03fe082410540098c26004c008800906ea07ea004c61300221e7c00987a10852171c26a836b0a1200043b383f106be09dc00d846b001208e41ff401181e20042009c447002300043b3400f80021e72005c277000f00140058007002e1e9c3d481a1003209cc3ce400b801e0014008879d00321ea4005801b065221fc004400b801e00443ce800b0f121754282800506be0dec00981a709aa233c3d085c707e210b41b5876501d600e44908963002a1b6c385803a802700643d4800b0baa141400281a3044a08bc3d3896b0f42064c2a283f1085a00fc23082a90792020c2ca81130e56027431d4011801e1754002837b005e00ac0ca8011063e212c04781188023003c002837b005600bc09a85d50a0a1ea42eb8011034e076446782990f42061421680368023175c0178789000a00ac2ea85050346089402487a70f421e6c01f801308e61e54177877a801f00141bd879906be00943ce802b04e606542ea850500661e9c2a2804503961e2402380490f36003c34a870f09ce090c3ca80110f520cdc08d80b30f5607bc440401184e61754282800506be0844028882f085a1e84062827d002101462308473055e1dec13f868d0645003e2a2819506be1d3402887a9042217ac230846708e20abc154847d04fa09fc1e487a100d610b4041800f025a044a028c75b0e9a171418289110bca11f423082ae80931e243d38545032a048c3ca82430e1e1d3439685e5029211841e482a8808f15141af85b30bae177409787a90f361c3c18c872d0c160d5c2ad82630b2101163d38545032a09cc1bd81a703b2202c385870f0e9a01142eb85dd0f521e6c18c860d06ae09fc49440458b9213542a28273008a1e6c14e86bd07e21e840628026808b06a404240338f3200943ce8005005609cc2ea835f0e3e068c3c480450066048c0a187a90f2a1dec2eb8244808b1e6413985d503461c7c3c481c70b92) (ReplayFast.packedGroup 4 0x2b6c009811c801700243c480010f5200643ce800704e6000c3b3843b06be0dec2eb8545016e1dec0d4879b004e039c0e585d500c60b743d081c1002a02f40de86930f55002600087a900321e74003827300061d9c21d835f0bae145c018800b0ba2018c16e87a10ad2002423084730ef6063c00687a7002a1c64360875910ce0e2c0dd83c90ab62054163400d800e00043d480190f3a0024239877b031e119c23884610016018c3d085d104e6000c3b381430f3600341ac835705d600b43cc831d022a0b1c01185a8801b145c1af8263051e1e542a781b109ce1c54389868b0c7e089c08e821504260294029400980021ea400c879d0016018c3d0800705ba174400187670062145c139843b06be175c006800900220f2433d86c10f4e25a41b581c1037a003c131828f03fa06c43ca400f80c216a2005c0030ece00c428b81eb00021ea400c879d000e09cc21d85d50016003400483c90cca1b044b48369001e1e840378423016600443d3889b034600843cc8419005a2b5407c401186be175c2a282530bca16e43a4400f80061d9c21d80010f52175c1f8836b0346094c3d340098a2e10ec1af87e30e1a231c004400d8062145c21d835f08620e2c36087e30e1a231c05a400b8062145c21d835f08c211c4239877b031e0aa41e4838b0d82)) (q (ReplayFast.packedGroup 2 0x3c07381f3038202f402181bd05e20ab2007c6e707e210ec42f80eb0f31003600087a900321e740048789000e09cc00587a70e3e018c3d083f10006013414a876708760dec09281a9031e01e43cd835714520bc42a7800d0f32039c075870b101500361f8843b06be175c14e88e902ca1a6434984890fc6) (q (ReplayFast.packedGroup 1 0xc3cf80050886223c133400380061d9c00087a900321e741bd800704e600243c4800b0f4e1c7c2938295009a018c16e87a1001a1dec06386db0d22) (ReplayFast.packedGroup 0 0x10f52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1565726 : (runProg 6 (evenMask 217) (s1565726,get4 s1565726 0) p1565726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h30 h42 h50 h58 h62 h64 h90 h92 h122 h123 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s1565726 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z995,(R (R u42 Z2140 42) u58 58),Z3245⟩,⟨(R u71 Z366 71),Z1212,Z2385,Z3515⟩,⟨Z576,Z1562,(R Z2645 u123 123),Z3759⟩,⟨Z790,Z1829,(R Z2858 u103 103),Z3972⟩⟩,⟨⟨(R u65 Z68 65),(R Z1072 u69 69),(R (R Z2219 u105 105) u123 123),(R u124 Z3308 124)⟩,⟨(R u42 Z447 42),(R u57 Z1251 57),(R Z2432 u103 103),Z3589⟩,⟨Z635,Z1588,(R u124 Z2681 124),Z3792⟩,⟨(R u1 Z825 1),(R u101 Z1892 101),Z2907,(R (R Z4026 u26 26) u90 90)⟩⟩,⟨⟨Z183,(R u7 Z1137 7),(R u124 Z2255 124),Z3339⟩,⟨Z512,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2470,Z3653⟩,⟨(R u7 Z710 7),Z1623,(R u62 (R u50 Z2758 50) 62),Z3861⟩,⟨Z921,(R u101 Z1938 101),(R u57 Z3010 57),Z4110⟩⟩,⟨⟨(R u7 Z305 7),Z1177,Z2329,Z3430⟩,⟨Z546,(R (R Z1498 u89 89) u125 125),(R (R u50 Z2563 50) u58 58),Z3712⟩,⟨(R u71 Z751 71),(R u50 (R u42 Z1729 42) 50),Z2811,Z3886⟩,⟨Z961,Z2051,(R u57 Z3117 57),Z961⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1018 u92 92),Z2170,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z370 71),Z1220,Z2394,Z3531⟩,⟨Z583,Z1569,(R u50 Z2650 50),Z3764⟩,⟨Z797,Z1843,Z2866,(R (R Z3981 u26 26) u90 90)⟩⟩,⟨⟨Z87,(R Z1100 u30 30),Z2223,Z3318⟩,⟨(R Z461 u26 26),Z1346,Z2442,Z3614⟩,⟨(R Z678 u30 30),Z1592,Z2692,Z3826⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1906 37),Z2911,(R (R Z4033 u26 26) u90 90)⟩⟩,⟨⟨Z187,(R u7 Z1146 7),(R u124 Z2266 124),Z3373⟩,⟨Z522,Z1402,Z2482,Z3660⟩,⟨(R u7 Z720 7),(R Z1631 u64 64),(R u62 Z2767 62),Z3874⟩,⟨Z930,Z2011,(R u57 Z3014 57),Z4143⟩⟩,⟨⟨(R u71 Z330 71),Z1191,(R u62 Z2339 62),Z3437⟩,⟨Z557,Z1534,Z2594,Z3718⟩,⟨Z768,Z1765,(R Z2832 u39 39),Z3943⟩,⟨(R Z969 u67 67),Z2055,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),(R Z969 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1025,Z2192,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u1 Z392 1),Z1224,Z2409,Z3572⟩,⟨(R Z597 u92 92),Z1579,Z2657,Z3780⟩,⟨Z801,Z1865,(R Z2881 u64 64),Z3995⟩⟩,⟨⟨Z161,Z1120,Z2228,Z3323⟩,⟨(R (R Z491 u90 90) u106 106),Z1364,(R Z2456 u64 64),Z3618⟩,⟨Z696,Z1598,(R u37 Z2716 37),Z3830⟩,⟨(R u50 Z877 50),(R u37 Z1910 37),(R u57 Z2922 57),Z4045⟩⟩,⟨⟨(R Z191 u67 67),(R u71 Z1163 71),(R Z2271 u106 106),Z3385⟩,⟨Z529,(R Z1469 u30 30),Z2486,Z3666⟩,⟨(R u71 Z736 71),(R Z1653 u92 92),(R u50 Z2772 50),Z3878⟩,⟨Z945,Z2028,(R u124 (R u122 Z3092 122) 124),Z4161⟩⟩,⟨⟨(R u7 Z339 7),Z1197,(R u62 (R u42 Z2346 42) 62),Z3458⟩,⟨Z564,Z1553,Z2620,Z3724⟩,⟨Z774,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2839,Z3953⟩,⟨Z973,(R u57 (R u42 Z2067 42) 57),Z3225,Z973⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1046 u5 5),Z2203,Z3298⟩,⟨(R u65 Z424 65),Z1228,Z2418,Z3578⟩,⟨Z609,Z1583,Z2666,Z3786⟩,⟨Z808,Z1869,Z2888,(R (R Z4017 u26 26) u90 90)⟩⟩,⟨⟨Z179,Z1126,(R u42 Z2236 42),Z3328⟩,⟨Z499,Z1384,Z2462,Z3645⟩,⟨Z701,Z1606,(R u101 Z2742 101),Z3839⟩,⟨Z902,(R u101 Z1932 101),(R u57 Z2926 57),Z4072⟩⟩,⟨⟨Z288,(R u71 Z1171 71),(R u101 Z2304 101),Z3413⟩,⟨Z538,(R Z1494 u89 89),(R u57 (R u50 Z2497 50) 57),Z3696⟩,⟨(R u71 Z745 71),(R Z1658 u92 92),(R (R Z2804 u114 114) u126 126),Z3882⟩,⟨Z952,(R Z2033 u39 39),(R u62 (R u57 Z3110 57) 62),Z952⟩⟩,⟨⟨(R u7 Z344 7),Z1203,(R (R Z2376 u106 106) u126 126),Z3508⟩,⟨Z571,Z1557,Z2639,Z3754⟩,⟨Z778,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2853 u103 103),Z3960⟩,⟨Z984,(R u57 Z2080 57),(R Z3233 u64 64),Z984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z996,(R (R u42 Z2141 42) u58 58),Z3246⟩,⟨(R u71 Z367 71),Z1213,Z2388,Z3519⟩,⟨Z577,Z1563,(R (R Z2646 u113 113) u123 123),Z3760⟩,⟨Z791,Z1830,Z2859,Z3975⟩⟩,⟨⟨(R u65 Z69 65),(R Z1075 u69 69),(R (R Z2220 u105 105) u123 123),(R u124 Z3309 124)⟩,⟨(R u42 Z453 42),(R u57 Z1253 57),(R Z2434 u103 103),Z3591⟩,⟨(R Z647 u69 69),Z1589,(R u124 Z2682 124),Z3801⟩,⟨(R u1 Z830 1),(R u101 Z1901 101),Z2908,(R (R Z4027 u26 26) u90 90)⟩⟩,⟨⟨Z184,(R u7 Z1139 7),(R u124 Z2257 124),Z3351⟩,⟨(R Z514 u3 3),(R (R Z1392 u92 92) u123 123),Z2472,Z3654⟩,⟨(R u7 Z713 7),(R (R Z1628 u30 30) u64 64),(R u50 Z2760 50),Z3866⟩,⟨Z922,(R u101 Z1939 101),(R u57 Z3011 57),Z4113⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1182,(R u42 Z2330 42),Z3432⟩,⟨Z547,(R (R Z1499 u89 89) u125 125),(R (R u50 Z2565 50) u58 58),Z3713⟩,⟨Z758,(R u50 (R u42 Z1732 42) 50),Z2815,Z3940⟩,⟨(R Z964 u67 67),Z2052,(R u57 Z3118 57),(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨Z35,(R Z1020 u92 92),Z2188,(R (R Z3259 u123 123) u125 125)⟩,⟨Z386,Z1221,Z2401,Z3534⟩,⟨(R Z593 u92 92),Z1571,(R u50 Z2651 50),Z3775⟩,⟨Z798,Z1844,Z2869,Z3987⟩⟩,⟨⟨Z141,(R Z1102 u30 30),(R u42 Z2224 42),Z3319⟩,⟨Z467,Z1349,Z2444,Z3615⟩,⟨Z681,Z1594,(R u124 Z2693 124),Z3827⟩,⟨Z864,(R u37 Z1907 37),(R u57 Z2919 57),Z4035⟩⟩,⟨⟨(R Z188 u67 67),(R u7 Z1148 7),Z2267,Z3380⟩,⟨Z523,Z1411,Z2483,Z3661⟩,⟨(R u7 Z722 7),(R (R Z1632 u30 30) u64 64),(R u62 Z2768 62),Z3875⟩,⟨Z935,Z2022,(R u57 Z3015 57),Z4146⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1193,(R u62 (R u42 Z2341 42) 62),Z3439⟩,⟨Z558,Z1540,Z2615,Z3719⟩,⟨Z770,Z1773,Z2833,Z3945⟩,⟨Z970,Z2056,(R u62 (R (R Z3183 u30 30) u58 58) 62),Z970⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1028,Z2193,(R u124 Z3295 124)⟩,⟨(R u1 Z395 1),Z1225,Z2411,Z3574⟩,⟨(R Z598 u92 92),Z1580,(R u50 Z2659 50),Z3782⟩,⟨Z802,Z1866,(R Z2883 u64 64),Z3998⟩⟩,⟨⟨(R Z163 u3 3),Z1121,Z2230,Z3324⟩,⟨Z493,Z1365,(R Z2458 u64 64),Z3619⟩,⟨Z697,Z1603,(R u37 Z2719 37),Z3833⟩,⟨(R u50 Z880 50),(R u37 Z1911 37),(R u57 Z2923 57),Z4046⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1165 71),(R u37 Z2278 37),Z3386⟩,⟨Z531,(R Z1470 u30 30),Z2487,Z3670⟩,⟨(R u71 Z739 71),(R Z1654 u92 92),Z2783,Z3879⟩,⟨Z947,Z2029,(R u124 Z3095 124),Z947⟩⟩,⟨⟨(R u7 Z340 7),Z1199,(R u62 (R u42 Z2348 42) 62),Z3469⟩,⟨Z568,Z1554,Z2626,Z3733⟩,⟨Z775,Z1799,Z2841,Z3955⟩,⟨Z975,(R u57 (R u42 Z2070 42) 57),Z3230,Z975⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1051,Z2205,Z3299⟩,⟨(R (R Z436 u89 89) u105 105),Z1233,Z2420,Z3579⟩,⟨(R Z621 u5 5),Z1584,(R u124 Z2678 124),Z3787⟩,⟨Z811,Z1870,Z2893,(R (R Z4018 u26 26) u90 90)⟩⟩,⟨⟨Z180,Z1127,(R u42 Z2238 42),Z3331⟩,⟨Z500,(R (R Z1388 u89 89) u92 92),Z2466,Z3647⟩,⟨Z702,Z1611,(R (R Z2748 u113 113) u125 125),Z3840⟩,⟨(R (R Z915 u90 90) u114 114),(R u101 Z1934 101),(R u57 Z2927 57),Z4075⟩⟩,⟨⟨Z290,(R u71 Z1172 71),(R u101 Z2311 101),Z3417⟩,⟨(R Z540 u67 67),(R (R Z1495 u89 89) u125 125),(R u57 Z2499 57),Z3707⟩,⟨(R u71 Z746 71),Z1712,Z2806,Z3883⟩,⟨Z954,(R Z2034 u39 39),(R u62 (R u57 Z3111 57) 62),Z954⟩⟩,⟨⟨(R u71 Z361 71),Z1205,(R (R Z2380 u106 106) u126 126),Z3509⟩,⟨Z572,Z1558,(R (R Z2641 u113 113) u123 123),Z3756⟩,⟨Z780,Z1818,(R Z2855 u103 103),(R (R Z3962 u26 26) u90 90)⟩,⟨Z992,(R u42 Z2126 42),(R Z3234 u64 64),Z992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z999,(R (R u42 Z2142 42) u58 58),Z3247⟩,⟨(R u71 Z368 71),Z1215,Z2389,Z3527⟩,⟨Z579,Z1566,Z2647,Z3762⟩,⟨Z794,Z1839,Z2862,Z3976⟩⟩,⟨⟨(R u65 Z70 65),Z1076,(R Z2221 u123 123),Z3310⟩,⟨(R u42 Z455 42),(R u57 Z1254 57),Z2435,Z3610⟩,⟨Z652,Z1590,(R u124 Z2690 124),Z3820⟩,⟨(R u65 Z840 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2909,(R (R Z4029 u26 26) u90 90)⟩⟩,⟨⟨Z185,(R u7 Z1143 7),Z2258,Z3353⟩,⟨(R Z515 u3 3),Z1399,Z2479,Z3656⟩,⟨(R u7 Z714 7),(R (R Z1629 u30 30) u64 64),(R u62 (R u50 Z2764 50) 62),Z3868⟩,⟨Z924,(R u101 Z1940 101),(R u57 Z3012 57),Z4140⟩⟩,⟨⟨(R u71 Z320 71),Z1184,(R u62 Z2332 62),Z3433⟩,⟨Z549,Z1528,(R (R u50 Z2566 50) u58 58),Z3715⟩,⟨Z761,(R (R (R Z1762 u97 97) u106 106) u114 114),Z2817,Z3941⟩,⟨(R Z966 u67 67),Z2053,(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1021 u92 92),Z2189,(R (R Z3260 u123 123) u125 125)⟩,⟨Z387,Z1222,(R Z2406 u39 39),Z3545⟩,⟨(R Z595 u92 92),Z1572,Z2653,Z3776⟩,⟨Z799,Z1853,Z2875,Z3991⟩⟩,⟨⟨Z157,Z1104,(R u42 Z2225 42),Z3321⟩,⟨Z477,Z1362,Z2446,Z3616⟩,⟨Z684,Z1595,(R Z2696 u114 114),Z3828⟩,⟨(R u50 Z868 50),(R u37 Z1908 37),(R u57 Z2920 57),Z4042⟩⟩,⟨⟨(R Z189 u67 67),(R u7 Z1149 7),(R u124 Z2268 124),Z3382⟩,⟨Z525,(R (R Z1416 u26 26) u60 60),Z2484,Z3663⟩,⟨(R u7 Z723 7),Z1634,(R u62 (R u50 Z2770 50) 62),Z3876⟩,⟨(R Z938 u3 3),Z2023,(R u124 (R u122 Z3089 122) 124),Z4149⟩⟩,⟨⟨Z334,Z1195,(R u42 Z2342 42),Z3443⟩,⟨Z560,(R (R Z1551 u90 90) u126 126),Z2616,Z3721⟩,⟨Z771,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2834,Z3948⟩,⟨Z971,Z2057,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z971⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1032,Z2194,(R u124 Z3296 124)⟩,⟨(R u65 Z415 65),Z1226,Z2414,Z3575⟩,⟨Z602,Z1581,(R u50 Z2660 50),Z3783⟩,⟨Z803,Z1867,(R Z2885 u64 64),(R (R Z3999 u26 26) u90 90)⟩⟩,⟨⟨(R Z164 u3 3),Z1123,Z2232,Z3325⟩,⟨Z496,Z1366,(R Z2460 u64 64),Z3620⟩,⟨Z699,Z1604,Z2722,Z3835⟩,⟨(R Z885 u26 26),(R u37 Z1912 37),(R u57 Z2924 57),Z4049⟩⟩,⟨⟨(R Z270 u5 5),(R u71 Z1167 71),(R u37 Z2291 37),Z3388⟩,⟨Z532,(R Z1471 u30 30),(R u57 (R u50 Z2490 50) 57),Z3689⟩,⟨(R u71 Z740 71),(R Z1655 u92 92),Z2795,Z3880⟩,⟨Z948,Z2030,(R u124 (R (R Z3103 u92 92) u123 123) 124),Z948⟩⟩,⟨⟨(R u7 Z342 7),Z1200,Z2359,Z3495⟩,⟨Z569,Z1555,Z2627,Z3750⟩,⟨Z776,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2843,Z3956⟩,⟨Z976,(R u57 (R u42 Z2074 42) 57),Z3231,Z976⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1054,Z2214,Z3300⟩,⟨Z440,(R u57 Z1248 57),Z2427,Z3583⟩,⟨Z628,Z1585,Z2679,Z3789⟩,⟨(R u1 Z814 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2894,(R (R Z4019 u26 26) u90 90)⟩⟩,⟨⟨Z181,Z1128,Z2241,Z3333⟩,⟨Z503,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2468,Z3651⟩,⟨Z704,Z1612,Z2753,Z3841⟩,⟨Z917,(R u101 Z1936 101),(R u57 Z2928 57),Z4106⟩⟩,⟨⟨Z293,(R u71 Z1174 71),(R u101 Z2317 101),Z3424⟩,⟨(R Z541 u67 67),(R (R Z1496 u89 89) u125 125),(R u57 Z2503 57),Z3708⟩,⟨(R u71 Z748 71),(R u42 Z1723 42),Z2807,Z3884⟩,⟨Z956,(R Z2035 u39 39),(R u62 (R u57 Z3112 57) 62),Z956⟩⟩,⟨⟨(R u71 Z364 71),Z1209,Z2382,Z3510⟩,⟨Z573,Z1559,(R (R Z2642 u113 113) u123 123),Z3757⟩,⟨Z787,Z1819,(R Z2856 u103 103),Z3963⟩,⟨Z993,(R u42 Z2135 42),(R Z3235 u64 64),Z993⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1017 u92 92),(R (R u42 Z2143 42) u58 58),Z3257⟩,⟨(R u71 Z369 71),Z1217,Z2392,Z3528⟩,⟨Z581,Z1568,(R u50 Z2648 50),Z3763⟩,⟨Z795,Z1842,Z2863,Z3979⟩⟩,⟨⟨(R u65 Z71 65),(R Z1098 u30 30),(R (R Z2222 u105 105) u123 123),(R Z3314 u126 126)⟩,⟨(R u42 Z458 42),Z1341,Z2440,Z3613⟩,⟨(R Z675 u30 30),Z1591,(R u124 Z2691 124),Z3823⟩,⟨(R u65 Z849 65),Z1905,Z2910,(R (R Z4030 u26 26) u90 90)⟩⟩,⟨⟨Z186,(R u7 Z1145 7),(R u124 Z2259 124),Z3372⟩,⟨(R Z519 u3 3),Z1400,Z2481,Z3658⟩,⟨(R u7 Z719 7),(R (R Z1630 u30 30) u64 64),(R u50 Z2766 50),Z3873⟩,⟨Z926,Z1957,(R u57 Z3013 57),Z4142⟩⟩,⟨⟨(R u71 Z321 71),Z1187,(R u62 (R u42 Z2335 42) 62),Z3434⟩,⟨Z552,Z1529,(R (R u50 Z2567 50) u58 58),Z3716⟩,⟨Z764,(R (R (R Z1763 u97 97) u106 106) u114 114),Z2824,(R (R Z3942 u26 26) u90 90)⟩,⟨(R Z968 u67 67),Z2054,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),(R Z968 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1022 u92 92),Z2191,(R Z3262 u123 123)⟩,⟨(R u1 Z389 1),Z1223,(R Z2408 u39 39),Z3550⟩,⟨(R Z596 u92 92),Z1574,Z2654,Z3778⟩,⟨Z800,Z1862,(R Z2880 u64 64),Z3994⟩⟩,⟨⟨Z158,Z1115,(R u42 Z2227 42),Z3322⟩,⟨(R (R Z490 u90 90) u106 106),Z1363,Z2453,Z3617⟩,⟨Z685,Z1597,(R u37 Z2703 37),Z3829⟩,⟨(R u50 Z871 50),(R u37 Z1909 37),(R u57 Z2921 57),Z4043⟩⟩,⟨⟨(R Z190 u67 67),(R u71 Z1161 71),(R u124 Z2269 124),Z3384⟩,⟨Z526,Z1447,Z2485,Z3665⟩,⟨(R u7 Z725 7),Z1641,(R u62 (R u50 Z2771 50) 62),Z3877⟩,⟨(R Z943 u3 3),Z2025,(R u124 (R u122 Z3090 122) 124),Z4158⟩⟩,⟨⟨(R u7 Z338 7),Z1196,(R u62 Z2345 62),Z3452⟩,⟨Z563,(R (R Z1552 u90 90) u126 126),Z2618,Z3722⟩,⟨Z772,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2837,Z3952⟩,⟨Z972,(R Z2059 u103 103),Z3211,Z972⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1041,Z2201,(R u124 Z3297 124)⟩,⟨(R u65 Z418 65),Z1227,Z2415,Z3577⟩,⟨Z605,Z1582,(R u50 Z2663 50),Z3784⟩,⟨Z804,Z1868,Z2887,Z4009⟩⟩,⟨⟨Z178,Z1125,(R u42 Z2234 42),Z3327⟩,⟨Z497,Z1367,(R Z2461 u64 64),Z3644⟩,⟨Z700,Z1605,(R u101 Z2729 101),Z3837⟩,⟨Z891,(R u37 Z1915 37),(R u57 Z2925 57),Z4071⟩⟩,⟨⟨Z287,(R u71 Z1169 71),Z2299,Z3390⟩,⟨Z535,Z1487,(R u57 (R u50 Z2493 50) 57),Z3690⟩,⟨(R u71 Z742 71),(R Z1657 u92 92),(R (R Z2800 u114 114) u126 126),Z3881⟩,⟨Z950,Z2031,(R u62 (R u57 Z3106 57) 62),Z950⟩⟩,⟨⟨(R u7 Z343 7),Z1202,Z2370,Z3501⟩,⟨Z570,Z1556,Z2630,Z3752⟩,⟨Z777,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2850,Z3959⟩,⟨Z982,(R u57 Z2076 57),(R Z3232 u64 64),Z982⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1058,(R (R Z2217 u105 105) u123 123),(R u124 Z3307 124)⟩,⟨(R u42 Z444 42),(R u57 Z1250 57),(R Z2430 u103 103),Z3585⟩,⟨Z631,Z1586,Z2680,Z3791⟩,⟨(R u1 Z817 1),(R u101 Z1891 101),Z2905,(R (R Z4022 u26 26) u90 90)⟩⟩,⟨⟨Z182,(R u7 Z1135 7),Z2254,Z3337⟩,⟨Z509,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2469,Z3652⟩,⟨(R u7 Z707 7),Z1614,(R u62 Z2755 62),Z3854⟩,⟨Z919,(R u101 Z1937 101),(R (R u57 Z2929 57) u58 58),Z4109⟩⟩,⟨⟨(R Z298 u69 69),(R u71 Z1175 71),(R (R Z2325 u105 105) u125 125),Z3427⟩,⟨(R Z545 u67 67),(R Z1497 u125 125),(R (R u50 Z2562 50) u58 58),Z3710⟩,⟨(R u71 Z749 71),(R u50 (R u42 Z1726 42) 50),Z2808,Z3885⟩,⟨Z958,Z2048,(R u57 Z3116 57),Z958⟩⟩,⟨⟨(R u71 Z365 71),Z1210,Z2383,Z3514⟩,⟨Z574,Z1560,(R (R Z2644 u113 113) u123 123),Z3758⟩,⟨Z788,Z1824,(R Z2857 u103 103),Z3968⟩,⟨Z994,(R (R u42 Z2138 42) u58 58),(R Z3236 u64 64),Z994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1565726 ok1565726)
