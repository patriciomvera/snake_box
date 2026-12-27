import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (lf 286725) (lf 125905692565637) (lf 132506252353741) (lf 2089087)) (node (lf 1433745) (lf 1433767) (lf 8389369885) (lf 3178821)) (node (lf 118208171532435) (lf 139100906021021) (lf 495453140528414758) (lf 102265050841116)) (node (lf 10805829783) (lf 468418346611163144) (lf 69826572574827) (lf 1695939))) (node (node (lf 4630683653) (lf 8486322024707295297670) (lf 6241804309) (lf 141304224686273)) (node (lf 11879456905) (lf 12953460911) (lf 69825498701915) (lf 3244383)) (node (lf 119307280490633) (lf 12550856863) (lf 15638257893) (lf 13087637548)) (node (lf 53328528777241) (lf 647245) (lf 9372022478413690945710) (lf 14362001487))) (node (node (lf 40133852209157) (lf 102815948431523) (lf 118761685827734) (lf 3178761)) (node (lf 1677893651) (lf 417811) (lf 9371954918371161129118) (lf 11543830572)) (node (lf 87421711769747) (lf 17248559293) (lf 130857723322538) (lf 13893025846)) (node (lf 123705863954585) (lf 6241755205) (lf 8892402629997261095088) (lf 126458199326806))) (node (node (lf 95117487743109) (lf 8707655931444491223180) (lf 14832853147) (lf 3277089)) (node (lf 1237015) (lf 106115288719513) (lf 8302034753247350751392) (lf 100065759117336)) (node (lf 121506572230797) (lf 1630279) (lf 139104127639725) (lf 126456320278586)) (node (lf 6644080675) (lf 778319) (lf 8389615675) (lf 138554572243056)))) (node (node (node (lf 1335429) (lf 56628540137507) (lf 123709085524113) (lf 8523825246)) (node (lf 2214731789) (lf 35737416622125) (lf 123709890977949) (lf 3227975)) (node (lf 1253401) (lf 139100905906333) (lf 130857454854310) (lf 10469629980)) (node (lf 14966579355) (lf 128107668906183) (lf 69826438324327) (lf 15436636262))) (node (node (lf 10000375941) (lf 828759099600830600) (lf 5503483924) (lf 1157564759124345024)) (node (lf 14027202705) (lf 11879686289) (lf 69825364451415) (lf 3178861)) (node (lf 6789122479188201341064) (lf 17114259631) (lf 16175145189) (lf 117659287601196)) (node (lf 35736342700049) (lf 1695949) (lf 62129856716849) (lf 1867855))) (node (node (lf 84122371432581) (lf 1053944579064422562) (lf 119311441666201) (lf 3211535)) (node (lf 1946361877) (lf 409620) (lf 53332690051105) (lf 1597575)) (node (lf 120407060603027) (lf 17248559265) (lf 68726792478765) (lf 126456051843126)) (node (lf 123705863938201) (lf 14832771277) (lf 1007715) (lf 15302656096))) (node (node (lf 112711552966797) (lf 1433647) (lf 6510321755) (lf 3211559)) (node (lf 47832446984211) (lf 1531963) (lf 9445746396616225063072) (lf 109961363914776)) (node (lf 121508719730837) (lf 1468229559387799623) (lf 139104396091597) (lf 13087801408)) (node (lf 11476983971) (lf 1827023) (lf 8255266875) (lf 11476983971)))) (node (node (node (lf 1335443) (lf 11745419427) (lf 8265082710607389065360) (lf 140754603065566)) (node (lf 5435957257) (lf 62126769446957) (lf 139103322218653) (lf 3260747)) (node (lf 17593863946248) (lf 12953542815) (lf 130857387475110) (lf 15302098972)) (node (lf 1318945) (lf 128107668971721) (lf 140203907735787) (lf 13422420040))) (node (node (lf 13221666949) (lf 1044936280432230536) (lf 51682885648454) (lf 3195139)) (node (lf 1812111379) (lf 132503030833297) (lf 105785658223678075989245982) (lf 3285391)) (node (lf 7969822190145161576584) (lf 1144019870683611294) (lf 1925227) (lf 131952938975276)) (node (lf 87045020344130017658339344) (lf 1794255) (lf 508966138500743216) (lf 16107044943))) (node (node (lf 13490004101) (lf 59926672416805) (lf 123159866572952) (lf 3326223)) (node (lf 1946329093) (lf 1499191) (lf 53332622934048) (lf 15033491552)) (node (lf 981871590655615122) (lf 1613893) (lf 68726792233005) (lf 105565599039546)) (node (lf 106113677861009) (lf 13758931085) (lf 811059) (lf 139653010145376))) (node (node (lf 253969) (lf 3154468903) (lf 68725718605853) (lf 3195179)) (node (lf 10256777044239291965458) (lf 549471593488007194) (lf 130307497435301) (lf 123155503644696)) (node (lf 8117414155484147122316) (lf 8486466157489704943750) (lf 139104127590573) (lf 117660629778496)) (node (lf 3020201989) (lf 62128917192781) (lf 68727664902236) (lf 3020201989)))) (node (node (node (lf 1089541) (lf 15503581351) (lf 745555) (lf 141304358904033)) (node (lf 9731940489) (lf 11216124826914795126800) (lf 1135028616763637916) (lf 3178845)) (node (lf 101715094462601) (lf 17114341559) (lf 7047274569) (lf 139648446742556)) (node (lf 35736342749209) (lf 8560226109437932765320) (lf 140203907735727) (lf 15302459464))) (node (node (lf 1237127) (lf 10994736874783114616866) (lf 122609976533143) (lf 3285391)) (node (lf 10403094675) (lf 132504104607889) (lf 140202833862871) (lf 3187075)) (node (lf 32437539397651) (lf 532512) (lf 7449960491) (lf 105565330604086)) (node (lf 88521357631641) (lf 1925339) (lf 141303419347153) (lf 17046683727))) (node (node (lf 13490135177) (lf 103915460010125) (lf 8255168603) (lf 3195163)) (node (lf 86321931657363) (lf 3691298838) (lf 123709890961617) (lf 16912539772)) (node (lf 144131132739452940) (lf 125907840344261) (lf 139104396091627) (lf 13893058618)) (node (lf 1335331) (lf 8707854109071898083468) (lf 2064612) (lf 17047519358))) (node (node (lf 647215) (lf 1450159) (lf 68725987057741) (lf 3326251)) (node (lf 100615985504407) (lf 106115557187741) (lf 61029808365607) (lf 138548666662936)) (node (lf 2214846487) (lf 44535120437257) (lf 9298240007368015970476) (lf 131954281152576)) (node (lf 125905692565667) (lf 62127843385361) (lf 8389492828) (lf 125905692565667))))) (node (node (node (node (lf 141839281831940) (lf 1026915284114751620) (lf 123709085556881) (lf 69827243663455)) (node (lf 1433759) (lf 16040452263) (lf 68725718491165) (lf 3227973)) (node (lf 118209782145171) (lf 106115557073053) (lf 468430992672604198) (lf 105563585773596)) (node (lf 1319071) (lf 468418346611146760) (lf 69826572574823) (lf 14362894422))) (node (node (lf 4630814725) (lf 11879637157) (lf 6241689621) (lf 141304224555201)) (node (lf 14026940553) (lf 16174686383) (lf 69825498701911) (lf 3277151)) (node (lf 119309428007061) (lf 17114292407) (lf 16175145191) (lf 109962706092076)) (node (lf 35736342732817) (lf 745551) (lf 1974385) (lf 14362992726))) (node (node (lf 40133852274697) (lf 129204227498147) (lf 122060220711062) (lf 3227913)) (node (lf 1946329107) (lf 3959873587) (lf 9371950412022486253726) (lf 12214919222)) (node (lf 102815008792731) (lf 12953526433) (lf 1941613) (lf 117659958689846)) (node (lf 123708011454623) (lf 7315497029) (lf 9445818464107209818288) (lf 131955757547606))) (node (node (lf 95118293082253) (lf 8707709976289488486540) (lf 14967070875) (lf 3178789)) (node (lf 30238247673875) (lf 12416639129) (lf 9445746397716005191840) (lf 102264782405656)) (node (lf 121506840682637) (lf 56630687899719) (lf 139104396091621) (lf 131953878499386)) (node (lf 2886000675) (lf 909391) (lf 8523833451) (lf 139654083887216)))) (node (node (node (lf 1597573) (lf 56628540203047) (lf 132505178546321) (lf 8523726942)) (node (lf 3288473613) (lf 62125695688749) (lf 139103053766813) (lf 3162443)) (node (lf 18143619768341) (lf 1135011022429847708) (lf 1071984270166769830) (lf 13892812828)) (node (lf 1302679) (lf 119311039013061) (lf 69826438291503) (lf 16107724912))) (node (node (lf 11074117765) (lf 1044936280432230564) (lf 6174572564) (lf 1157564759124213952)) (node (lf 7674638256168252833928) (lf 16174686381) (lf 69825364418591) (lf 3309933)) (node (lf 7969714099905612644488) (lf 17114259615) (lf 15638241481) (lf 123156845821996)) (node (lf 53328528744465) (lf 1679555) (lf 508967238281003088) (lf 1867983))) (node (node (lf 9731907717) (lf 1417261) (lf 123709622395033) (lf 3244303)) (node (lf 1946361877) (lf 3355738132) (lf 53332689952801) (lf 13422878792)) (node (lf 120409073885339) (lf 9445602263833815416992) (lf 68727060930637) (lf 131953610063926)) (node (lf 106113677893777) (lf 15906513101) (lf 1007699) (lf 126458870415456))) (node (node (lf 918820095555379332) (lf 3288719403) (lf 68725987057755) (lf 3227943)) (node (lf 47832447049751) (lf 67074169126954) (lf 7181492323) (lf 10201194520)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 139104396091565) (lf 109964048269376)) (node (lf 93469629776035) (lf 1958095) (lf 8255135803) (lf 93469629776035)))) (node (node (node (lf 1597587) (lf 12282290339) (lf 8855378520966094717072) (lf 141304359002353)) (node (lf 3288604689) (lf 62125695672337) (lf 139103053652125) (lf 3293515)) (node (lf 17593863929864) (lf 17114341563) (lf 1908841) (lf 126454307012636)) (node (lf 18144022470681) (lf 119311039013001) (lf 132507192090799) (lf 13893173320))) (node (node (lf 13221798021) (lf 1044936280432214152) (lf 51682885648406) (lf 3227907)) (node (lf 1812127763) (lf 12953460881) (lf 123710025195735) (lf 3309935)) (node (lf 7969822190145161560200) (lf 1144016572148727966) (lf 7449976939) (lf 138550008840236)) (node (lf 87046200935750735069642768) (lf 1925327) (lf 132507192107241) (lf 16107823216))) (node (node (lf 10268844169) (lf 216197523944275980) (lf 1794139) (lf 3211543)) (node (lf 1946329093) (lf 3691397158) (lf 53332622835744) (lf 1867911)) (node (lf 981886983952629915) (lf 5167980613) (lf 13429734148749316948012) (lf 13087752250)) (node (lf 123705863905425) (lf 15906611405) (lf 679987) (lf 15436906598))) (node (node (lf 647185) (lf 7449468971) (lf 6510321741) (lf 3244331)) (node (lf 87421443301523) (lf 12550758555) (lf 15369543845) (lf 15302066200)) (node (lf 8117414157133615890572) (lf 1646665) (lf 130307497500845) (lf 123158187999296)) (node (lf 1315075282931302404) (lf 53331750395921) (lf 8389607532) (lf 1315075282931302404)))) (node (node (node (lf 1409359877) (lf 15503646887) (lf 679955) (lf 141304358904001)) (node (lf 10805715085) (lf 11879702701) (lf 1135030266232406172) (lf 3244381)) (node (lf 119307280507017) (lf 17114341551) (lf 7584161865) (lf 100067101294636)) (node (lf 53328528793625) (lf 8560262138234951729288) (lf 140203773485287) (lf 131954818023496))) (node (node (lf 1368199) (lf 96218878664867) (lf 122060287959238) (lf 3293443)) (node (lf 10403111059) (lf 450611) (lf 123710025162911) (lf 3219847)) (node (lf 50031738724379) (lf 4362469408) (lf 16040960235) (lf 13087719478)) (node (lf 106113677910173) (lf 1053962173398220994) (lf 132507057660081) (lf 17047347326))) (node (node (lf 7379382255801213173892) (lf 130303739076749) (lf 6376087579) (lf 3244315)) (node (lf 86321931657349) (lf 12282290327) (lf 141302345474265) (lf 17046757502)) (node (lf 414348759850500116) (lf 125907571875973) (lf 132507057873069) (lf 117660227125306)) (node (lf 2617548835) (lf 1695823) (lf 8523849851) (lf 131956831289446))) (node (node (lf 1216014783430770704) (lf 11745452199) (lf 68725987057693) (lf 3178801)) (node (lf 118208171548823) (lf 139101174472891) (lf 56631493189671) (lf 139648178307096)) (node (lf 6375612447) (lf 468418346611163204) (lf 9298226494919463764140) (lf 138551351017536)) (node (lf 11611185285) (lf 62128917192721) (lf 16980484285) (lf 11611185285))))) (node (node (node (node (lf 1106053) (lf 1368103) (lf 132505178579089) (lf 69827176546398)) (node (lf 927837191354318982) (lf 1958063) (lf 105181121531399715726917660) (lf 3342661)) (node (lf 118209782210711) (lf 139101174472877) (lf 495453140528185382) (lf 13087506460)) (node (lf 10671579287) (lf 110514274869385) (lf 62129856897071) (lf 15033983072))) (node (node (lf 10000343173) (lf 15637733541) (lf 6174687300) (lf 141303419248833)) (node (lf 11879587985) (lf 132504104607919) (lf 53332690001951) (lf 3318163)) (node (lf 119309428072601) (lf 17114292399) (lf 15638257865) (lf 11543371820)) (node (lf 53328528777233) (lf 876623) (lf 62129856946257) (lf 15033172047))) (node (node (lf 1188963496839159812) (lf 129205167038635) (lf 123709622509769) (lf 3326217)) (node (lf 1946329107) (lf 3959840803) (lf 1843297) (lf 12483354682)) (node (lf 120407194837147) (lf 17248559289) (lf 68727060930667) (lf 123157516910646)) (node (lf 88521223381137) (lf 7315628109) (lf 9445818464106941382832) (lf 138552827412566))) (node (node (lf 112710479126669) (lf 8707709974640019669132) (lf 122060556427418) (lf 3227941)) (node (lf 30238650343447) (lf 12953526425) (lf 9445746397716005126304) (lf 105563317338136)) (node (lf 103914386137229) (lf 1468220762757857351) (lf 132507057823949) (lf 138550948364346)) (node (lf 11208532131) (lf 1712335) (lf 8523833435) (lf 139654889193596)))) (node (node (node (lf 1204359) (lf 1324087980348203042) (lf 132506252353681) (lf 17249067247)) (node (lf 2214731785) (lf 62126769446959) (lf 139103322218701) (lf 3195211)) (node (lf 17593863946260) (lf 12953542839) (lf 127558852591782) (lf 117658213859356)) (node (lf 14966579351) (lf 114912455598217) (lf 110620845065368920025317422) (lf 16913031292))) (node (node (lf 13221601413) (lf 1044931881714614408) (lf 1761367) (lf 3162371)) (node (lf 1204243) (lf 106114751766673) (lf 105784551419033653416149022) (lf 3211631)) (node (lf 7969822190145161576596) (lf 864793395251757214) (lf 16175145161) (lf 15302230060)) (node (lf 53330676293657) (lf 1794253) (lf 508967238281003056) (lf 15435874383))) (node (node (lf 10268778629) (lf 59926672416811) (lf 123159866687688) (lf 3260687)) (node (lf 1677893637) (lf 3355738132) (lf 53332555735073) (lf 1105999)) (node (lf 102815008776339) (lf 1614019) (lf 68727060930605) (lf 138550679928886)) (node (lf 123705863938193) (lf 14027432077) (lf 1007667) (lf 131956428636256))) (node (node (lf 918828891648401540) (lf 3288719399) (lf 8389369947) (lf 3309863)) (node (lf 10256632915856673923090) (lf 67074169126938) (lf 6913024035) (lf 13892780056)) (node (lf 8117414157133615939732) (lf 7896134315035445444742) (lf 132507057627309) (lf 12885549120)) (node (lf 1351717) (lf 1712209) (lf 2072701) (lf 1351717)))) (node (node (node (lf 1597603) (lf 15503515811) (lf 8855446076609906966672) (lf 141304359002337)) (node (lf 5436088337) (lf 62126769446929) (lf 1135030266232520908) (lf 3342667)) (node (lf 119307280507029) (lf 12953510063) (lf 7584161895) (lf 131951865233436)) (node (lf 35736342749213) (lf 8560262142083443769540) (lf 140203907735783) (lf 117661166649416))) (node (node (lf 7231862348606289805445) (lf 1400875) (lf 47834259308566) (lf 3252619)) (node (lf 3422740499) (lf 16174817457) (lf 140202833862875) (lf 3342703)) (node (lf 1269787) (lf 1581121) (lf 7315742819) (lf 139649520484396)) (node (lf 87046201075363972919820304) (lf 1794243) (lf 141303419363565) (lf 16912449615))) (node (node (lf 110511187435657) (lf 97318390292621) (lf 6376104027) (lf 3227927)) (node (lf 237589) (lf 3691397142) (lf 53332488618016) (lf 15436144742)) (node (lf 981886983952621714) (lf 4899512325) (lf 13429788191944845393964) (lf 109963645616186)) (node (lf 123708011454617) (lf 14832738445) (lf 67076786634802) (lf 16107995248))) (node (node (lf 385055) (lf 7449468967) (lf 8389402717) (lf 3260715)) (node (lf 100615582834835) (lf 103366643761306) (lf 1062977070777794724) (lf 126454038577176)) (node (lf 1302559) (lf 44535120453701) (lf 139104127393965) (lf 15302393920)) (node (lf 11611185315) (lf 62128917192777) (lf 8389607516) (lf 11611185315)))) (node (node (node (lf 2483101701) (lf 127005875298467) (lf 6107619411) (lf 141304358772929)) (node (lf 14026940557) (lf 106114751783085) (lf 1826911) (lf 3277149)) (node (lf 119307817394325) (lf 17114341535) (lf 132506789404901) (lf 102266124582956)) (node (lf 53330676293663) (lf 8560262142083443769480) (lf 140203773452463) (lf 138551887888456))) (node (node (lf 1630343) (lf 102816082665643) (lf 999917878962077846) (lf 3326211)) (node (lf 84672462880915) (lf 483379) (lf 140202833862815) (lf 10201653272)) (node (lf 10404368998033204142098) (lf 4362469408) (lf 15906726059) (lf 109963377180726)) (node (lf 123705863954589) (lf 5436448837) (lf 9445818464107210014928) (lf 123159664394326))) (node (node (lf 24740957888517) (lf 6936768500368374268044) (lf 4501428942933745877018) (lf 3277083)) (node (lf 83572884127876) (lf 101167352037526) (lf 141302345441489) (lf 85772107743256)) (node (lf 414348759850450956) (lf 1026932878649893058) (lf 139104127639781) (lf 123157785346106)) (node (lf 2885984291) (lf 663631) (lf 8389615723) (lf 138553901154406))) (node (node (lf 1187975) (lf 1433771) (lf 8389369933) (lf 3260721)) (node (lf 118209782161559) (lf 103916399599773) (lf 61029808136231) (lf 94568469331996)) (node (lf 2080595991) (lf 360328107062231048) (lf 1957999) (lf 139650862661696)) (node (lf 15369347237) (lf 101553901283135817486237712) (lf 139104127525053) (lf 15369347237))))) (node (node (node (node (lf 1204357) (lf 30239724199971) (lf 132506252353737) (lf 8523825262)) (node (lf 1187857) (lf 1450033) (lf 139103322218715) (lf 3211591)) (node (lf 6715326495144419672198) (lf 139101174472861) (lf 130857454854342) (lf 109961632350236)) (node (lf 1302683) (lf 114912455614601) (lf 69826572574767) (lf 1867971))) (node (node (lf 11074084997) (lf 12416508041) (lf 6174687252) (lf 1157564759124345056)) (node (lf 14027071633) (lf 12953460909) (lf 69825498701855) (lf 3342687)) (node (lf 119309428007049) (lf 17114292383) (lf 132506789388489) (lf 13892943916)) (node (lf 53330676293661) (lf 1486246157188972620) (lf 62129856946225) (lf 15034081376))) (node (node (lf 1188989885118226436) (lf 1053937981860438178) (lf 123709622509721) (lf 3162383)) (node (lf 172051) (lf 409636) (lf 53332690051153) (lf 12886007872)) (node (lf 102814874558611) (lf 17248559281) (lf 62129722712109) (lf 15302311990)) (node (lf 106113677893785) (lf 14027432133) (lf 9445818463007429755056) (lf 139652339056726))) (node (node (lf 95118293049477) (lf 8707709976289488437388) (lf 1810525) (lf 3309861)) (node (lf 47832447000599) (lf 105565532897432) (lf 9445746397715736690848) (lf 13087473688)) (node (lf 121506572181645) (lf 1468229558850879559) (lf 132507057823917) (lf 139650460008506)) (node (lf 11476967587) (lf 1695943) (lf 8523833403) (lf 11476967587)))) (node (node (node (lf 1335431) (lf 1324114368627269666) (lf 8855446076609906966728) (lf 17114718431)) (node (lf 3288473609) (lf 35737416605713) (lf 123709890863261) (lf 3244363)) (node (lf 13745371906056) (lf 12953542831) (lf 1071984270166769830) (lf 123155772080156)) (node (lf 1826975) (lf 119310502109321) (lf 132507192090855) (lf 17047249022))) (node (node (lf 11074183301) (lf 1044936279761125512) (lf 52232641372183) (lf 3187075)) (node (lf 1543675923) (lf 132504104607917) (lf 105785658228184424664121374) (lf 3244399)) (node (lf 7969822186296669536392) (lf 1144019870952046750) (lf 1080992019110461640) (lf 126455380754476)) (node (lf 53330676293649) (lf 1925325) (lf 508967238012370992) (lf 15436734566))) (node (node (lf 110511187370117) (lf 59926403964965) (lf 119311374549144) (lf 3293455)) (node (lf 204821) (lf 294932) (lf 53332622934096) (lf 14362402902)) (node (lf 120409073868947) (lf 1630403) (lf 62129722466349) (lf 139650191573046)) (node (lf 123708011454621) (lf 14832738501) (lf 811091) (lf 138553498501216))) (node (node (lf 918828892453707908) (lf 7449485359) (lf 6241869853) (lf 3326247)) (node (lf 10256777031044749778962) (lf 549471593488007194) (lf 7181459491) (lf 117657945423896)) (node (lf 8117414157133615939724) (lf 8486430125394151096454) (lf 139104127590605) (lf 13893107776)) (node (lf 3020202019) (lf 53331750395977) (lf 68727732019293) (lf 3020202019)))) (node (node (node (lf 873787397950718084) (lf 12282355879) (lf 712787) (lf 141304359002305)) (node (lf 5436219409) (lf 11215908654132681342992) (lf 1135030266232520860) (lf 3342673)) (node (lf 119307817394327) (lf 12953510047) (lf 62129454243913) (lf 138548935098396)) (node (lf 53328528793629) (lf 7969930299079227113608) (lf 132507192058031) (lf 123158724870216))) (node (node (lf 1122439) (lf 32438613270563) (lf 51682885550102) (lf 3260675)) (node (lf 10134659219) (lf 16174686353) (lf 123710025195679) (lf 3252619)) (node (lf 32437673631771) (lf 532528) (lf 7315742763) (lf 102266795671606)) (node (lf 87046201075363972919787536) (lf 1925315) (lf 132507192107185) (lf 16913129596))) (node (node (lf 13490069641) (lf 130304007577741) (lf 6241869851) (lf 3277079)) (node (lf 172037) (lf 30239925518358) (lf 123710025212113) (lf 16107233392)) (node (lf 1286173) (lf 1459208065542299652) (lf 132507057873125) (lf 12482895930)) (node (lf 123708011454609) (lf 15906480269) (lf 2072805) (lf 16913301628))) (node (node (lf 647199) (lf 11879702695) (lf 6510321693) (lf 3309867)) (node (lf 118207768879251) (lf 106115557187757) (lf 1892455) (lf 131951596797976)) (node (lf 2214846491) (lf 40136939708425) (lf 9298240007368016167116) (lf 126456722931776)) (node (lf 15369281699) (lf 53331750363153) (lf 68727664902236) (lf 15369281699)))) (node (node (node (lf 2483200005) (lf 127005875364007) (lf 5839151123) (lf 141304224686305)) (node (lf 10805715081) (lf 132503030849709) (lf 53332690034775) (lf 3211615)) (node (lf 101715094446217) (lf 12550856879) (lf 128108608659657) (lf 105564659515436)) (node (lf 35736342732825) (lf 8560262142083443753096) (lf 9372026984762365821102) (lf 139651399532616))) (node (node (lf 1122313) (lf 129204361732267) (lf 122060287959190) (lf 3350935)) (node (lf 1220629) (lf 417827) (lf 122610245099679) (lf 10470088732)) (node (lf 10404369013426501148690) (lf 12953559217) (lf 16040943787) (lf 12214460470)) (node (lf 106113677910169) (lf 6241787981) (lf 9445818464107210014896) (lf 15302574166))) (node (node (lf 86321394720901) (lf 8707709976289488486564) (lf 14967087323) (lf 3178785)) (node (lf 85771907383428) (lf 12953526455) (lf 9445746397716005191888) (lf 94568200896536)) (node (lf 86322065875085) (lf 918844288368394372) (lf 130307900350637) (lf 15302344762)) (node (lf 3422855203) (lf 647239) (lf 8389615707) (lf 139653412798566))) (node (node (lf 1302673) (lf 16040452267) (lf 6241755165) (lf 3350935)) (node (lf 100615985488019) (lf 139100906021037) (lf 495453140528414790) (lf 100066027552796)) (node (lf 6375596055) (lf 468414498119122952) (lf 62129856929895) (lf 13423370312)) (node (lf 15369281669) (lf 132505178579145) (lf 1153060608667254972) (lf 15369281669))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14b44bd49918b22156c2e1498f81aa20124c6c1d710f92626172834a930f261c2958774930f1ce44c38805019e1b9402c89889317058417a4989857602fc06a87031006220a4c3c46710d61d44410890b0e3e17b43ba81fd09ea261c1a886e5019e10aa4c3c49705fa119c0fe84f5079e1254230845f0d8e1da40fe84f506a20d6c212841705ea1dc41208449002e261607b843e92ff081416948218a8620824b9c1fd09e9242e485897312fe119c4a5877c92ff25fc4c1c467129526061e783d309e9143e1f583e70a1d25fe233897f0e9e119c435830d0ecd25fe15d895706a21f642fc82c70a8607b429484f492fb03f4096497b8b8a171c1e9853b077525e60e381d5092d25ce485846712e6252c3f149778afa181a4bac0e1086525ce233894e92e30164099496f862e0c54042496d85f21bfa4b5c34d069e0e5242cc2b310b125a607e843e92cf0b6c114496586520cac042496381fa04c24b0c12912bf02fc402495d80a602aa4aac5430bed244e06a88e49217119c48589550a52126c4ab81ed06a2244c27a495b806e04a24acc3eb07ca17124aac77508ce21ac189875e9217119c4aa81ef03e217d42fc89450aa2153406387b11215255e2fa85cb08492556233849a92a7105c21a495187560ed424a449b912e0b1a24bc49b075a125a4a7c54d0bf1253610d82dc9297176c2fa49498d8a02124a3c0cf11e1251644b82c89287038424e843e8807018c4a08017009607ec055825d080609141dd494183ea090412e493f83ea085412081ea927b07b40fa81fb10ca005c05f814702d924ee10c85970a1124e615b893780ae08c249ac41d093e10c2499c5db0c1124be031892e9263225444e892f838a05ca496c6b90c5a000a341c6b70d0524ae23a85f8925309b42d649278b9a0b22492c21b12470164118492181ce2442321c6b70c85247e2ca8506923b0354164483b907601ea48dc0d511e323c416449198bc2245e23d85f4922b1a541d349138a8617e2488c2bb05ad243e06482c8921b0fdc1c0485d90ba085c16e490b8bbe17743ff49098a521f62483c0cf02250b2e08982cb007e07b4114490581b6036400b49038a2e0d54480850309fe08242bf87fe920313ac27687fe91ff11d421348fd86d6141a47dc5cb084d23e615d82c691ef0394071880c91eb0fd41c148f3859623c62e9842691df127422148ed81ce0b5214ec2ad053a0212217c42f070119ee14b867b00f523ae2be85c28c93192403d48e9817e0b22473c1a70679239620b842691c70fd426a48e182060b7246fc68f074d23760cf833891b7105c21248d981fa1102469c4c9021902ee05d88d28d23033c2144639874e18e434848d780d2099a46ac27b03d20922469c18502a9234617f824504c9209e0e08826919f03f416e48cd86d6147c28648cb8a9a1ff2464c5210455231e06782ce918b0f4c29e83ba83f308040fc8016918703ec21f48c1863a22da45fc191067122f60f682c691770a8c04248b98a5a171a45bc2b9054a0212345c3570d161ae4340462f8c5e1a2c1d348b58b06128c30548b38d7618c2458c3fb0b6122be1b8852506d922b62ed85f291570af416641898312118c26048a9882e10ca453c37f01220dea452c2c91147174c21448a18bce0baa44fc5cd0c11227603188949137166415185c49133071c0e48772910b0a9c44248838896220a44bc5cd0be9225618f83210109224e14082309123160c2d5488f847a0212446c1470179222e34683a691130b0c1764887864a0c9c042488583ea08a2441c1c9025518fe31f869490c30c3c43048818946182243bc2f5030621da43fc52d03c921f618d831d0109079611881e5046521ee23a84d490f30aac0fe823290ef09f4042487583ee08ba439c21b045d21c623283ba90df112c22488570f7921b61b5844090d717842fa48698b9617d2108c2110459219e10982dc90cb0aec1654863802e0d341a7839a90c30c44042485f84f221760c1808490b70a8410b823090b30a840424203846608c40f2820290af105c21448558ace0abc429c4070c4a171a428c6530cb31aec32c484f909e0a9c1558778909f1c7c15a8730909b07f4295822c909711dc21546718d7619c2424c4070739211e3a986c5002d19d63ba81d50f91197632e86b10ce9211622581d50261210e15a85be907320e43cc4841856a171241fc5850afe20f603d83a71077192435d868c907314a43cd483788ee069c2684835826a0bb2419c5210a1120c60c280bb020d20be0c38464905b159c1588267013a171a415c48f09120eea414c4810be9209e0e98084904b105c2408426904700fc088482188ce17e240fc06304cd207603d863f0ca1206e19380630109206603180aa902f03cc05e481583d20882409c3510851204615b80530461203e15e82c882bb099c13181e70491056e0d6833882731034272405d82ba056c02e8139026e2036001807b0c621aec324480b857a0aec3aa83230e79202600186358c6a18ca403c2bd058d201615d82c89007038416a480180fe020419647ff80060e9c31986b70d1d1ff62f085f28c7b000c31f863c8ff70aac2df47f981261fde03d82990cf7191c35c867a8feb0bf417982628fe707340de80848fe30edc00b47ef8416161428047ed81d612943f5c4330ba60b523f4c7d30a2a1f523f3c291066d) (ReplayFast.packedGroup 6 0x1cc428d83f50b5e15f42c1872f05a60814419483b9216119c2f6871f12f2125c435871d05f21cb415d86c113420b941a5862710c214a41698053040a08c2188c61b0b2a16fa0b1c163054e0c44233807d10d61d7c2f6849702c60c0c4d0895110761b8c06788f3084e07b42e585f10a86235c24a845f10d61b8c067842b06a223cc0f684270b9617c42a184f5082e1d6c22886c50a420dbc21d483b82c60c44233886b0e6e1d7c362883a911f223c03d483b8bda25e415d84970606268417281fd0696193443e82d30c4e0814294822a8623058c1538310902f02fc095431180fa058c1888451102e00e401e86d10d7a033c47f841708821b3a188c163102e1b0c17283109037235c1af84f4902f17b44d0864d10c10c462f684970606059c15d897913420c44187864d05aa0214070895a82c701f448584670d8e1ce43b5877310d61d440b186e5019e219447f842b0eea07b42e585cf082e10641a883530be21dc42a184f5102e144c3b6884f0a42238c2a28777033606ac1d387ef1075205e2f6849705fa26844a8816704ce097c031816100ce08f41208101802e021408080bc82c71dcc233886b0ea20aec2f689a102c61de428d83f511c606443ba8817050e206c2d749a580f606c4447c6470d72197a40dc57d0d8e0a6c1548085064e1df41698583040a20cc3bb48178bda125c233886b0ea20bf436381671036205c0f688f8903717b424b82fd0d8e2684233854307a617c424a85db08c21df40b583251035205e24b82fd13422544133825f00c60584033823d0482005c40b808482c7242c2d1884f0bda125c233886b0ea20bf40b3838702c6172c21283510eea126e2b3897282c717b424b82fd0d8e268423385f10a86126c0b181c50372223c131449b892e268417e86c709360c9c1928085130f018c345c7f502d5126e3be862b072b181c2be85be870f14a43ba407d9216119c1b98987093601f41c383950e4a1c8439387310dbe033c4d2882b0a6223cc213842b0b961064011868b0be10e562338395134b246c36e80cf11e6109c21581ed0b960d442f88543134a1c421cac467072a266e4ca86e0872b0a9c1ca42ad855a21821cac467072a1af44cac0cf128925564798245084e07b412f85cb12a92116040807f0665200e06786fa872b073c24484670bda200c1ca8845132a266a4d8c86b0dc61d9c06785db11e610ac2f881ed06a2150c3af89a58a5613d24cdc87d05760b5443580e10dc61d8c3b388ed0bb61d6c303886d0b061d824cac2bb08ce111443586e311da1d6a1cac3e507ce1bb406784270856105c1a887a3088a1eac2958394908b12240e788611007102402b8994870f0e1c38d82bb05ca01644018844870f0a9c1c34999923621ac380451f88ce21ac4a58766870f126c2f689a508ce21ac48d8387093226621c3c46712360424181838702ce266a24cc3a9076212621c3c46710d617b44d2844b12f20c0c0b389a910fa21844bd87630e6e1d9c24e82bb05a60b542ed8607040a03842be8583110604b43b083450ebe147c27383870a1526a61f483e50e82139c15d82d5068a269e070812c934b112c4bc840900aa02ac4ca806300c2117c2738345108a04cc05b80de80fb242c4c3849b06e6119c03e89a50e4a1c6c39886df019e2194213842b0b96106401185f10a8a1a2e2a5868b074d26962f689a108ce19344d3886106261b3436886d70d861af436d82bb05a60b5406789a4934f21ac36286e30ec61cdc3ae875710fa033c15d82d305aa1d9c4d2c8f30856176c303802303b617c42d2858710f606ac47b464d8bda125c181808103960ab4031816702d6118424a83af07a61fd40ae407d9216261c24d846700fa1c6c3958731057621ac38e89a506260b4c3948735040a176c30385830e5e2334396407d9216261c24d807c87931ac4326407d854e01f42f6849706060f2401b807d0bda125c18189791342119c1e480390da2059c09584490d9e21ac36283130db6128c4bd43c98bda25e44d0887d0c4e262203ec5ed092e0c0c4bc895100fa0204156805500c602ac1e4849508c205ac06c80db002e215617281f503ca221412e85251029126e2338855093626a44d38037007e17b44d089b110c221f443587370dc61d743ab876705760b4c16a80cf120e176c3038865085606ac13a89b383b6008c47b49b188ce126c4d48057134d26a638d86df019e21940f684270856172c1a885f10a861cb429384f4934f215424d85ed1342125c23389a9134d26be0f688f282cf119c05f816711e6109c0f685cb135b255413349a7855e14b44d3803b0d861af411680cf135707b443249a9855e072c40c49a790c221ac3718737019e0aec1698865040a07b4116449b80b2126a4d2c3130e6a268e251893293430ea41d88494933f1d743b384a30eb5206620588188937119c15a852d05ca08cc0f6849a9327018c0b5485590aa264a4ccc6bf10c21c024bdc9330db621843b3496b92d625ea4cac0ab07aa018c24c48558bda14b442a85d89327264c4c187349327189423389951326246c37e49958c4a26544cc82bb08ce21ac1648625080e0abc4c880d5062626763a9882b0e01266e01c80370d7e220c35e49998c4a101c1578991132a119c39d882b132f246c37f4993880e1c9c360848911821c9c3908992932b0abc29689589327)) (q (ReplayFast.packedGroup 6 0x1ce43b6824b08da11f427d87510576100a27dc73908ea22643b9812305761b1c3b7807d0bda0b4c16a842f01c2221c3be86290bb624cc30384f9893a13ec27c451f874e163434686bb0d5913ee225840709c113e6326857d040a1b1c3b787690ee20db420b85d509f21ddc291850a8807100c169442f85fa0e1e031892f052e06c605f89aa824701f428f81b1070e13140918162870f147c363876f0ee621ac3a88387032207140c184d5110e02141f6877d050a176c30385f10a8616942e18778870f0aec3b982d3040a147c435875105fa06c4363876f0ed201f449e829700d2018c03383870ef2221c3be85db1266181c25185f10b061dc42a187770eea1484466881a870f0aec16982050d8e1dbc03e8387045a047c02c816d0822050c2e2828501090a5e17e816f05e609720d8c51f036210bc0b141b182ae0aec3638769049621ac3a882d305aa03840d881ed03ea07ec4328017017e22320d8c205021208a4115803f00b2144c1c3876b0ef21dd41fa88e31192133c1c0817b0eee13ec3f784fd0b5e024c14b81b10a6f19f435886608a3f0aec3b6824b00fa11d4236847d05a6100c3a88123085d100e2f082eb058e17cc0ee82710a6e08e41d3863f0cf1048e17e88990ee61b1c3b78769127a048c24e818f12661df419284b5010a100c06c892e82470bf427184e50896048c497816d02e6052c179806904be0eec2ad8412885f01f417e88990ee60aec363876f0ed20b4c16a893d040a08a4115803f00a60164289876b085e24cc443877c885f127427184e5088e0fb4217877081770134098407d921601f405d871f08ce0c34435871c817701f428f80ba8c9b111c21f451f861a0c6428f46338b32170a05dc0bb0e061266233891a817701f424c8633054e02ea26dc0fd0879059e3ac89488177119c435830d0606122423387590d8a1d4c4b7806301761b8c06788f303da099c462825c81770c343ac86c512de018c18181cf09120b841a584db02ce05ac05d812c8c6718cc13c82a90d8e1dbc03e8467010a0c840b14633893201f4233863305fa058a319c76f0ed21b1c24484670c66150c46285f70efa0c8c4b2875100c60af445e825c8bef176c2fb46338ede1da423389b502c5126624c807d08ce18cc4a583190db518ce24c807d0bda2684326896e8a63033c479449989321d44233886a893317b403e86c706461df42ed84990ee61db44d084670be2152c2a285db063e0c844998607010a129c2508587010e20f224cc46702c6242c427846709321df42ed85f10a860bf403e85ed0c561de436389a102ce0bf418f83210c0e02142be80630b86029c345449980fa119c191816390d61d42087c56709e901f6485807d0e360aec087891d0df9043e485807d0e361c9c390871f02c6119c415810f10d61c7429887270d821c9424c87350bb617c42a585db0576218432882d505a6181c04380cf04ea23cc4d9842a893321ac189871c821f058c485807d0e4e1c8441586c10e3e119c39886250932252c39a8591021e21f415c840d0b85043e2a18557021d1266485807d0e3e058c39887270d82119c18987350bb617c42a1884f0c4a2184303840d11d50dde0298128821f17dc2f0875e820314a42e3407d88ce12644cd8467093201f40b189510202246c36e8707019e23cc213842b03da172c1a885f10e22150c27a810f02c314a438a410f88ce033c47981ed08560d44388854309ea0d4c21384190836008c38482bb0a8a0e9c34785210d6e1c4c319800304120b4a080c10f0606055c233886b0eb21b143a986e3133a033c479842703da172c20b85f10eb6150c153816704be099c11f824300c605840338100821f0c0c233810f0f261ba4365877f019e0ab44158245107626bc12e410f88ce1b241f483e70dda033c4798427085607b42e58417083610641a885f10f461eac2a184f5021e0384221410f8f560d4c1ed810f06ee14a429087b312061eba364c2a70606119c4bc86c90d7a20ac067895492f30c0c0b381cf08ce25e437380cf084e172c2f88543130d25e618189b50626262a4a8c49908ce2654372449982c6119c4a8849912f2265e435873692f3119c4bc8996933303544a2497985ee1d0436182ad0e821cec41589b50abe1d1a24cc95102c60a9c233849913320c0c15d85ed12f2059c172834b09b6269c16a449989320a9c233891b0d7e00dc01c82f70bda25e40b3895b85ca04a224cc95b08ce246c4d4871509321a5618987188933119c08485ed0932246c38485db0be215142a586518bb60aec43082d50c0e24cc043858702fe01ec328864b0cfe1adc34a8655074e10642548427018e03ba4d4c2a706260bdc0b385ed12f226dc172834b09b626a24dbc2f702ce17b44bc898b130d26d641582451076098a4c3c2f7130e21824c5c4670a8617c42ed878f1056157c3ec495b8bda25e415782f70c4a26224a8c16308ce1da43b7891b0e0620ac0e4886b0ea20bf4122883b12a209942af877492a30bf4363876903da23cc05f816b028e07e43ba483b85fa262a0b1c07d1216119c2f689511342058c38d872b0e5a20ec22886df019e219447f842b03da172c20b83510be21ca42a184f50e461b0429485210e620dbc1fa843b093a133a41dc83b1216119c435871d06261c7a41dc90b0e561c8c39682bb0e3e1cd441d8287056a) (q (ReplayFast.packedGroup 6 0xc6438c41b1824206c412a870a8363048c186812104aa1bfc12a812103621b7427dc2bb05950f2620b80e7086506c6091830d0242048c12a86ff05760b9443082d305aa014c10280e1045206c40944393879201ea131c0031166194a090c12304c604841ed84fb0eb219e418c87ba8243098c090812300fa13ec1818315062e0e4c4b744fb84c60c34091426384c61d0415d81210dda048c03e8303019e055c1ed83870eb2219427d87a707d20f94272861d0f761604312862b0f6513ee0f683e70f020fa447f85cb082e096c3d1854304be099c1208067002e051c0b680b70885098e09084fb04c61b8439b8297819e203a131c4fb052e0484091807d04c518ae06785db05760b4c16a8607126623b40ed80e304ea160c107862b0cd210ac35d80230aef18c400142638606098c43e831d06360e4e031816f02e602e40aa80dd077200240fd868e84c70c0c0ab85ed0aee0d1433e826300d2018c15d82d30d160814499849d09c613942098391072622f4116467d85760b4c34585db0c0e24cc24e84e309ca101c227842d070e0f8c2be82bb0b02131437180cf10ca18ac2fb85430cf915de262830302ae17b41a5862504c6018c033868b070e176c30383e30576160449982d3040a1b8c06788ed10ca18ac0f689b100b608a227dc121024601f42bb42978242048c181807d0aee13ec3a986e30eba033c23a865111fe10ac0f685cb082e0d4412d875b0a86235c133825f0ebe018c033829709ea05b4290852b01ba11441b780b7088113ee27c886b0f4a13ea347c24904b919f633e85be8c9b012c11445778606193443043b78a86097a0fcc0bf02d90486091807d02420f6c0fc874106320c343dd86790eb107e60ab81f9070e1d620fcc3e907ca07e427286250f6618743dd85db05761e0418182e5127a0b4c30382050b0608ac3d785210f5507e618185ed03f20b941a583130c4d07e615d878106060b9449e82d3040a08ac0aec5290f550486091830300fa17b409082e106960c3418a831712de018c497816f01b2036c0aa83ad07720ed40ae8017076e18942bb81f904ba07a42dc468d8b06181a2dcc05311090ede091812106060b844b78063062a0c3403e816f062e24bc06c81550772057418c834b0bda189c2dc895c852f0edc14b80848d170e1c3b3458185aa05fc49943b7828a05041dd801703f2090c12f4297847e08ec1dd8149002d096e23a85f08243048c03e83b710fa0a5c18182e506961a2c346862504b6048405f816d026a061c199827d04be07f4362875e82430c0c14b83b710fa0b941a5868b0d1a189412d85ed04c6019c0348581010a063c0c3816d01b2048440787530d1e005c10288848b0309f412f81ed101e219439b425b8bda098c034854304b6160405f816d026a1ab4362c2bd0bc20bb2356c8ad0ecd16062c08085031e061c0b6812104520814407868f8e6e18fe15d82d282430164090841309c11606134880f0e6e1d9c3ab87630576219416985db0c0e17dc0ed85810b0611b423e820f074e18fc337426382de05cc131818701720ccc0aa827d075a0ee41da825d03f215da346c7a50fa219e43ae468b86060b941a585ed098a11d4313886b0e6e1d9c15d85db0bee150c16982d512f6181c10280e1133e15f413180690d1602fc0968449082219f42e0468b8ca207b4115867d8a521d7a131c16f04c6061c13e8332876f0a5c181808100fe018c497833302de036406d8155075a0ee41da815d002e0204172895d00a621541a585b90c3a103a14bc3030bda2184031892f052e05bc06c80db076e1fd2328c47511e50ede172895d128207f41a585b90796005c1db8576814b029442f42cb819e0b22091c6510596048c363876f0cfa0aa44b2467d8ea21db43be867989f6252a328c2cb04f2048c363876f0642100a165c2cb0dca033c330865103060b2c37286790e06048c363876f06460c7c17e877d010a1fcc2ed809b0ee611d429881ed1359194616586e50cf219443814679819e12044a2465185961b9406781230d8e1dbc03e86510cc3203c3a84651863e0c8417e80850c9b018c14b817302de00bc0a380dc8c6b008c316c00303e618b435c866285970b2c3a8886b0eda13ee23e846d057a0b2406b80c70842178415e85d50be60b1c0f085350ffd0b2e16581230d8e1dbc3b4807d05fa2254031892f12822412165c70304ab12044cc41238e72048c4c7870282471ce40ab812305ce13ec363876f00fa0b2c13c825485971b9431a8191019e0aec1698205059518d637282fd019e0aec363876f0eda1da403e88ed05a60b5443280e503da0a5c0348063110e1df42ed86071266127431a84750c5518d62f8854304be0bcc12288708c5709d40ed846d08fa12b4350869f0d6e1aec335868d074e1624107429f85620a7c04245a581c2081416b442f80aa2062091c12302ae1ce403e842f09f71d441c3c86b08da0e1a27cc47510d510be13c86c70ede095612a84038552021212ac2fd0306061c0b7825505e90e1e2f082bb05aa0bac176880f058e0774059817d01ae058e09e80030c6a196a091c40302c61ce409186c70ede17b41c381c9038a221c315438785fa1ce409186c70ede01f421784f9070e221a27cc7390bda18a43be85db057601f416982d51266181c07084f8885f1b1c3b7807d0bda18ac21788868807) (ReplayFast.packedGroup 6 0x14323c9c70b0f2528ce13e828103d528c60098015069e1adc25c84430876111c08345f191f617c2517c205045128b607a82dc94570acc4b749f588f603244a2447188e227d2514c477123521ce1718872944f0b8c07c8130944b16542844181826606040974a2381aa0b3a510c26f04da140250fc21b05c6233a061c0c3059128760e58a1c91af0aac46b40f381e604a250ec1bb0109286e0b6816b07aa01b250cc56703fa1a2c1338a17805a0f441af4a158bae1d7a509c08f012216c2508c1c71311283e28e891e941b12e430c86109417024404684d2941314b42e24a0780ae0e622a4c5dd0a9217ca47fc475132921a623a886911fd281623c883c8f130a542a5878894071a7c25743c7878e0d7a500c0e706c610d42e982d693ff11d426849fd8ba610d24fdc36312a527e6102863e93ef11ac4fac5df0be927ce23c89f18a9617e24f7c5f50be60f1423588de93db06bc19e49b9893a26e24f5c6490c7615dc39d80c10591279e2a289e693d30a343c4883d13cf17742f949e5804a00bc117489187ea145c44849e38a2e27862c285ae93bf02bc07649dd8a2e0d8c1c049db8caa03b24ecc4410876063405b810693af1a342e484fe93ab0fd426949cf8bc6273a4e9c4170861274644f82d2909f160c346860b0bc6213a4e7c5e5107927362e784fe90570fec41549cb86c613fa342c3570c7a1a124e4c1a1021926e64dc8610938f1cdc2f0874c938b067419c49c3817e064409948bb856e22ea4e0c5e70ec90d961b289bf8c9e237a4dec407073d26ee2e68606937315f427f49b788da17d24dac0cf084d20fe2d885ad07f60fc441f49b38902252a4d8c4750be926be0bc817f09a105de0bb833890531784414417782ee0bb24d6c26f0a3d26ae16180e505a91aae2c886108aa7154c1d386aa935306a419e49a783c217524d0c3dd07c2133a4cfc3dd07c616aa409c0bf102526760d4863a8bd3172c2f485eb0d3224524cdc06700690f6603483d893331edc00a800b00261b024c5c49d0c1125e62b78978930f1004272456f8ac615bc4bdc7b3002a002c009801692f31f5441dc7ab0ad20054005883a92e7101c272496b8e76237a4aac1a509a9254615e82ec9293069c19c46398d3218e24a0c6150c261f32351c3dd07c616ba1dfc3bf077a10aa34ec3f108e6133a34cc427078210a231cc6390d3a1212256c9390c8e0e4c34c86a3095a105c42b84270782121222ec419027611bc49c845c927b175c3ec493b833205fc08649398832115421340f184c603c2498c17b0c1106d644781b492170f8c1f08604920b179c253c4a70c11240e2f385870c0d23ce2be850891170c1444548eb80120372468c5830c09231605c80dc916710642348426915f16bc265860a91170d2c18b829c90631dbc418479380161e4a0d6c1ad033e1c3a442c741002a002c00986ba90f3179c44048718bce1a3242fc46908e624521f7c3f707de213a42dc63b0c9e0d9a3d1c00b0f45215618288518ad617fa427c4a1094e20f241dc0130d2520d620d842690630054009800b0d71197609e865d047107e609a81f88d6701ec359858c90570fc441e481f893a0d8421e481b8a72000e001867704712066059813d10a203ba40ac83502d91e8e00a8013108d1e4e00a80130d491e3e17e806304b9047e116811f04551e363d2880c8f17103430c84e88f130a342a2883c8f0f103430c85c68f0b081416b80e10256089c096478385fa207a3c0c5db12660ce419b85f502f6115425680930eff20743534769848207d410981ea8ea7015420580aa8e770afc16088088097012c055472185760b52382c02d00d51bb63b7824500161dbc120824500261ae200bc6d7002d1b9e36887208d831b6438246bf8d7a1b9a35dc6c30dd91ae636386ba8d6f1b3c35c46b18daa1ada352c6bf0d611a4e36986a48d131b6c349467f8d821a22334c6cb0cfd16d61f38668869f00f41a74581850a16d21ddc03b0b010dc61f3837086db0f9c1b641b187ce06c21b4c3df06d10d9e1ef836686cb0f7c1b24015802a0eea005c00b0775004e00983ba802f1e2c00b47218f0a005a382c78d002d1b9e37380168ddb1cec00b46bb8ed2005a35cc783002d1ade3c480168d631c1400b46a58f0e005a349c78f002d1a2639080168cff1dfc00b43b5876a005a1a7c34f002d0eae1d58016869b0d3400b466f8cfe19ba322c67f0c890e9e35283a680f71a9403d40038d4a000a31bc6b10c6d19ae35b866a8ccb1adc33246558d6e1952327c6b70d11192e35d888a8aef1aec2bb46478d72191a1d3c693074d01ee327807a8c8f191c03d463b8c9601ea001c63b000518de31b80028b6b183429d85b509851b261a989028d8b0bf449846ad92b225aa28fc3e30a3d16e617285b88d1f14b449c468b8a4225ca33ec759133919e62b088d08cd30d3c457463185860b52315c52910f1168616f885a87fb0f741fe458d87c61632258c3e1096112b61f084ac895f0f84257459f8a4624ea1afc34d06bd016e01b805a88270f94209441187ca104220ac3e50829103e1f2840e820f00e4083458184f62052110c03b044113061f484c086bb0d341ae44c387d6167a1c3c3e909850dc61a7837086db0d3c1b6436f87d616820d8c34f06dd06261f48188824700e44184121824604840d882550e121c041c386790dfe)))) (q (q (ReplayFast.packedGroup 6 0x574518496582ba287245dc15d1175222e0ae888a80170574005401382ba004a14ec15d05390ab60ae82ac802b057400a495582ba25ba052c15d014922de0ae8964910f057444348af82ba263214fc15d053d21760ae885c8d8b0574362489d82ba22da44ac15d1139209e0ae882690ef057443b487d82ba21f2430c15d112920360ae8860810b057404247f382ba1fca0aac16b02e611840aa47bb946a23223dbc0a3015208c23d9c48914e91ebe1ad834c8f5700f443147a7809a00d23b7c0090491145e1b185168eb30354407470b8596231c2e981df0852008c4f583e9852a26a20aec7ab02ba175c3db43e7835e0a5419e43e587f625521d4c0d5084d048e091844282bb0f9c3dd815d0ede0ea4414870b10d60f9c3dd815d0ede0f941f4846708ea1e9c30e88ae8e830a9c090450f8bb61a32241c2ed066e05dc2fa8457107d057624187590bc217cc0ae85f487b70d8c218415d89061d6415e85e102ba05dc1ed82ed066e115c3c4448389061eec1f3c5db02ba1a343d783e70e8218fc102850f0f550f9e1f3821b00b61eaa287c5210a1d120e0ae83230e820cdc146829511f2201400f83db06721c8431f80af02f20ece0ed880c82e3019c0b843b18a96120c2fc43a987660ec41d483130e09156e25188a88133026416743eb80ce036c0b9415d87d60f942ad87b302ba170446082b50edd26d624883010bfd260e15e8905100e203c2f382ed003e0cdc19c80b114751286250860892b30a3c4f647278bb60cdc3048607115a252c19c853304de0f1422a8931012620f20aec15d0f65156e3d9855b0ace1eaa2bdc28f1079156e3d989590e4e0ecc1d4855b0af5230614383368ab71edc2ad876f0a8623024acc3b1076625e24a1c6010661230629483db07ca0fac19b828705120a3c2e288ad0bf217cc2a487bb0bbe18643d389c51409156e2ad8529056a2562457c1cf09c9156e2a1861b0c4a1eec3d384038bb6096a1e5c2c305a50ede249848b00290d2623389b48687299c18f808484f7033c37942638dee23fc3e6424f9286182211ac0c70aed089e496864083d722bc19d41e981ae031c13189de81a3003c068827903d2061c20141e984820bf417a4135857623b2068c241001e0bf40fa878f05ea28cc0c380848133034439d40258e8200940e586c310fa1d3c430873706860d240e78745038e06ec45b8a1d13060264542874c8173150c2f940998bce1b8439f82bd0592033406082c7115a07b42a1809904be1c6c2a481ef101227ba04cc1ed04f608ac294874680cb17141e585be804b019401282af13061b0c3a0886100c605bc3fa814b0ada156c442406593062a1c0b68135004a1cdc3d1874d057a271c15782ef058e17cc11a81ed076d0096032874f130600940b683130e6e29ec3a689c7026a026438d40659502260c012817300ca05b430080b90e9a188453088850296211205cca81130602e40f54099857a0bbc163824f0be5009654082b90e361b0c3a08a890e9a0094460834b0e9e18943a285db017e1cfc04c40b98c4a04e424e8932804b2a243a680bf0e361cfc545874f0bb60094312874501330b24167854903d10096544874d15161d3c5408983108a02640b780b905e6009420681eb93d21d120f4c9ef03cf07c439d4025857202ac01287470d7607dc11381ea81332a2c54082b9108a019402f815f013202743a381010aae22140a786bb03ce0bd40f4852904592a2e05f8313101e1cda544c9830c422a162ff85630e8d2a065408a85150f2a0c39b4a858d861d044304a83817e203a540c98302da04d4361874110fa21843a7873712a3179c4a84a7f846e2022530c5590bfd230630d8a61118206ec45b48c191820d2a4c1ca7d08ce260c1898996930729f44c1874e94fb1d3453dc5d70e8d14c60f684670a6129e611e825c94ef15942ab8998911f223c0d948f3840a23ca53ac14b08c90dde172837694330aac50c49e988ea252a41fc29513d112b61f084ac90571a8c41f43ef87c20fba2f5c3dd105511762f5845c882b07fc20a42a187c20a8252cc7b9107929463d8883c90bb297442e4a358a4228d2013c2df004d235e2b688d6936f177c4db490f857a243a1c4c2a9071121562958a588adf14ac528455d8aba15ba3d1c62110a91c163ac87a287a30f4438245b5807a16d21b8c03d06e106c601e81b094e70bf40b9816d00ce051c3444a71889626f2537c45f070d291612282f48a2f0fd428b837a83cf0c3c17a81e7048d053e0a780110772291417a49cd939a10d220ac52b06b6296420a84f48c9b086c02d45a1856628f21c4c1fb0c990d962218389087d0a8625184a106c9016e290850c804f168410b82a100b6009c115436d807a0db202dc08100b61682536c98b088529ae081844294d3128c44085cb0861299e0c582dc94cb063c2214a638bb61812530c34b0636287252fc48908c9297601c803b05b9296e0fd82328733102c1cc4a5980a20d6c1cc4a5783de202252ac54d11590b3615e80cf0599294e2c5860694a30144527c1ff046510561e58414949b11dc2684a4b8a8622b2524c77105221ca2523c77705221cba522c27d048d290e2538648948314ec1b74a3f80b208ca51ec057046528ee0d782eb03ba09ac4064a39819a0104089421d843a0b72050c22b014208ba51bc5db122d28d60ff81f7069e) (q (ReplayFast.packedGroup 6 0x1341af468f810e218232dc143157d162651b870c895304bc096831f013e0212237c0fd025e04b404f885c88d7176c251894b08f211ac5298a63138a162441e81af067a0ea604b84d2831327a43bd4115883e02bc21a410383b6140a045c08b0efa1f4450f810306e20b8c514844d0e32062408a80db01b2219c344432f83ea08a414d82a9010906263be805902b203e407a82e303121a2419787350fce0cdc3f1828710fd0cbe10982e303ea1da4114829b065d062607c80590db60b8c02f87d882b30b8c5624103889206c43e880fd05c628a438c8acd05c603f44338103158e1a2209fc1410179046e2f38606811706243b987a5143e1f2c17183a901c203f407a80f902361ef423788a9095212ac347870f01aa030c40782c9059e21bc2e682bf0046294c404878d0cb62aac09f833d01160562347c7730f4a04240ab868f0eba179c19c8a53137d1a3e0ab87730f4a0b8c084868f0dce1da4395841586720cdc0498289111d017e1ad805f082a22ec2b7468f866e0a1c2b787c888df1ef436887970a320d8c21a89cd0ba6173c2c185030f9a081445d88bd04510ea61d487bd08de02fc407875d089a0dcc43784170d32162c217870f01860b2416782bf0d0b008c342442f81b610ba2c5c2e3063e1b44109876906421cac04287e70d1e1f32237c2e3089a0164562442987322a021d4c6d10f4a1f2c171844910ce06c43cb8519075202fc407875d063e0c84042808714da109c214869906aa162c38780c308de0ce419b82c91202065451082bf0f19162e2c5842f81b21b9a1d4c2e310ce040c56386e68313287c0c483a9093a128c3b880fd089206c422143a983120ea407080fd11521dc21d4c189085e1c0c1d48a9a94cb0d8c532843095372abc3b8442f8312287c3bb83a90ee2113402c86c705c621e430588b512661d442be87790ef60c7c2968753064222ec042842f0406102c2b185c08ea7013406d8752950306e404243a9943e11240d8860914da179c3a88a810e0611dc1d44a8185c6297418f8321010a219c1cc858b15012a3e0f8880894cb172c304483786c60dfa1ccc053038a04a20f5c9e90fb906260f5839908922a9c3e084a3156206223e0c9e90f89062602c81888ea704a4384c1b9151d06261718867031204a4301c9e915390e6650f81b1089a03f447783988b17036c532439985c6113407e886703d6287c0d883990b16040c564439981fa0e640c88a9b12662b04268458b81fa0b8c05f8a9f05010e6607e82e3063e0b741908a5d010a084c029893302522a745534281926620dc38b41eb95720a0401c80f501f2287c22480e10732045c0f543998ab61f020f5c58b07c2128c0f589830eb507ae251805905c60c7c04283990f8614542c184a305c61a340f58603050e292410282290ed207ec35b458b85c6162c04288a9063e2b0c3ad458b91520e643e185830c150e6602c852d11761d4c0f2823300561ada140cab9143e11241b8805905c6042452e82dd04260a045658abb159e128c2c58129017e20dc5518321010a22d442b871506a214b41cc458b8946105c168819109a211dc25187090b1610ca565c1890252036406d85d70d252ae650f8acb157202fc22680fd036229b4213847715a3175c3884a6d8b9629b2301c5c90c06140255cc2e3089a03f416e8213143e06c40818acb158e2ae2567ca290e252b2e22680fd03620b8c5658acd817e2a7e06c80db14ba0b7410983b5153e110c19084c0959711340d88a6495932b24561884695930b8c563c04d158b22fc0944ac38bce1822532c0fd05c6297416e8189050204a40298a6501092b0623b8716957f06e40b54abd86c61c1a55dca290e19162e4e280b50cae271430583390b1606bc1c94a87806e2a1a4c9c00d028e264c0424ab994521a9255bc55b0f892ad619c81a715492abe23b891292eb1dc4251821b12e9287e55787730efa287c3b88ab389460b8c10d82dd156303844544aa9857a179c19c8903155125d644085cb12ea0b72557caad143e1132556c2e30436016429288c104612aae0ca81a30c75030e16080c2955305dc4dfc3370126223a05ac9df01da02d4164485b87be216a1dec4a3110229a446d84cf0bc617941b383bd137d2a9e5148aa593d21c5a04cc099058d2a8e38688790e012a862608442953f203c4234189822e062254ec0d901b61b02249c0d901b61ada1aec173006a124c1ae4a9b824a06260e2885c8207040c05e818914d5223607b888c914f0dfc4538044952b002c00a8a949533036c02481c5025505560318154952f07444aa43cf879e12524cdc1d1037e02123fdc5230ff5233606d899a8f5f1484224836b00b22334436839b042a03dc3d74a9580261afa549c12d026603ec029808495230a3419b4a8f838a0212546c00b00260054349496f801625ba544c2e3151110be0e2842e951716f405485be9513297445b4875842621d202fc1ff00be00d2543c05501092536171894c950b013405d812f014a00bc11449ad8a6626b2540c0d90d7116d628885b50a1129d62458493110928ee2eb8774903f038440f4a338faa146c3cc4a31888a139a515c00b0026005435b4a1d8026005400586b0940b165450649ed8b3202124d4c5d70f390ede26a8455096105760ae83b6868705741a1485982ba2162068c15d01a126360ae8a2a92df) (ReplayFast.packedGroup 6 0x214630386090b0e12b21e7c5cb079d212606d86928ba706642e947ed891a15d42ff47d18aea22123e0c4870f25012602480aa8f570bcc0b546b582f6223a359c19913391a6e2d383368953051c254816c8d2f008c39d44a98912123c254448582f2060209fc9e7090903fe07f813e8d2314b445d8a3d0109195e02981328c8b04c410b88268c7b14b44244639882e0f6a2f5c2890af5174e0d486488117022c1e541ad8c020cd40d64589804610aa1fec5670b8d0f3e31c88fa877f299c45d822886fb0df41c1851906d10de613787f6835b06b4048c773079e017c4a386e4808f10ac26a811301220efc1bc83fd008e191434b43cf879e1dd22bdc5490af512862a48484891721841588782890b2514164846d12d5106e20c841b027911ce16581e7118d11862b0824504bd0fc623983f109a906b60d6805f08c21bc43d287cf019e0b244ca85d3057e0b04236847d059e1a44011873b125a237c331854903e511860ad89e90df108061608200835b017c23086f1019e0b2416788f10ba61a6434880230e7612140d68338890b1a6c2f68157090a115444f446182b6017c1dec5d70de50ece4c9817300ce1afa03ac5e50941017e03a877d00be1d3c3e887b907270aec16489c511f2060600f8721015e0602103c1ef0d69060619b83390c7e024c13683b2824b24c444741178b06275a03ac05f00ea1d1415d87730f4a0424390863f066e0ce4164826d012605e4077c0d5111d022e479860680eb022c03a8189154e122c17e8460811701d402f8189022e022c09280ef0f810496045848b156a27a423087210db20e4c070804d01b6019c0fd8a99024a060208bc117129228dc3bd41178312022c552848b077a11841c98005009a036c03381fb022e081a1dec44d06e60ef43e04207954a122c2308207072511864f48460891727a43da86b30e6511863da89830ec90e4e23080d113d21b02103c1fb030105c60a5848b02e104960c881b9067602141438a7880eb28ec092810900ea11cc19c819d035e1324304863f0852182c13a89ce80eb03bc15d82c901ae01d2077c4a301de2742100c0c7059103be21484a30bd60ef43f68a690c1606bc1b182750b12080203ac4290c7e1c8426389af01de01d432b8207072606bc19d809709a90ef625183bd14d2182c44f863789fa0b4a03ac63d0c6e15dc32b80ef00ea01c44d78a430bc6217a33cc1db0c5910a61f183e10c15049602f87390d861cfc51487ab0dfe1c6c4c183090e6e034419886bb03f6036c033867914ea05cc49781b9106a021208bc117024a10a441ac29b14f11eae39c873f0d651ad62bb89590c911ace4e2833706720a24147863b0c921acc23984c9139e1822359c8f101ae08d434ec73b03de0b1a0a8c15105e9180e2eb872c8bd7128c30485cd0b96178c2f282d30fda10c430584d304ea13f41f9c5eb0b1a147c35a83f31039162e1ad84f4816b160c05a45898c1618242c3869d139d131e0638834844f089c022443d861221420a8c18702a103ee07d843c86630c0406c814705ea091411e833102d605b4034848b002512a60a38a4500250f3e23a83ce88d709b413789bb05a505c606d817083d7013c0f5446181b222321fbc14302d90f3e2eb877a8663060c19843a981260ea21deca6911020f7c1b385e30bca0ef434384730c950d76033835c8403182430585e307c61aca0c0c06702e605ac01a8461079d022e4f4874c80bf017c36d808b0302086c254820100b20db402d87d88303017c3e88a290e320b8c36d87b901160b4408487df03021f1c20b8201007e01643cf851906c610c44a98381094a038426383f7084e02fc4ef812d0cae10a413483928403017c04587d114521c640c087c705c6080423a8375927a1f92140c1ed100d080620b88db084e02fc1a8812f026603840c8843509aa0d841ba83ed072e1e7a0f5c35b0402233205ac5010b92234202fc08b03d6017c36884a904361dcc556836d00b61f2202fc1eb08d61f3c2ed87cb0ee6294c4a586d10f4a0b8c04584810e1e06043de8281016a017c3cb40b589560b44084851906c616244a9803f016a0e0432b8339012a0e4a2c4c36310de038421a85d30592270c19c405f80be1f22235c1eb0643175c3e4428185c62994454879701c2016409780bf085e203c2c5875c83d70c840c4832105c6022c0f58a5d09522acc3e041eb86421eac0f5846b09460a02235c5890f8907ae19087ab01161f0425181eb14ca21fc02c860301c22adc21b83df08d5180e17188670c0521fe4f4879c8c07180c09747ab81160604553432185c6022c19086c70f5612a44ba47ab81161ddc43f87710f562abc38147ab894629943b5805915620b8c3d58867025e036c35c487f85c6022c07e88d9030206c438180590262064421f849d149921ce10d8521146a21ca254c21b05c603f446c88e110ce2a141a743218bae0c8451487108643175c04581810f7e128c1718a5d0bae1ea44c1875f11520c7c070832110ce1d4c25480d90d250606171846f01b20602254c4a9006e04ba437c8bf02611e361b18a6887370164171852b10ea0e741cd835b10c603d409880a710b9060617180fd08de236443380db069d017e17180590f5614ac43a88630f1a036c1b8818100bd1eae07a80d9025d1e3623788d901b603643d5476983fa14a431588d7021e))) (q (ReplayFast.packedGroup 6 0x123c4c3463d8b2225ba2f5c1f9136e20fa298c337095b0bfc4db85ea89431454280443d8c2610f2245c3df07c2274a242c4fb0e990fee1fd84d484c71c5c24787ce827f23fc36887a5019e042416489450b9a0af423e84810eba1c3c46388a50be607b40118543094204fc395848b04c50cc61f0833088e726dc3ff437989f623fc3a2433d8f4220f2198c3df13a61e8217fc47d0aa217e20fcc47d13e1067e0fc82c5035a131407783370672024c0cf819905fe033c14483cf06610bfe0fc82c5019e231c16588a5057e008c17f89eb0d660cf404789068603094446342ff8d2e231a162c90b0bb61ed20fcc1f9052e285211bc2c5046e22820fcc5ed035a13140fc88dd08520cdc19c809303320c0417f8289019e0de2180c0ef0e6211cc144863a85ff21242eb830083f306b4077824b05fe23740fc84618bae1f521bcc3cf095a1822198c6070c1224ec1bc43018e5a07e630f856b055617fc298846081771a7405d41b381a21c6a092c0d10d6102ee05d872701de05ec0d6812503661ed439981f9066e0ce404983010eca179c303893106f10c0629481fd021e0d443da821d114a1d3406a82e30ed21c5a0fcc2ab00b20c0442689f90e9906ce09281ad098a176c07789b30365049609287b5090a04943da8727035a0b8c19b8339051e0a240fc8851155507e619c87b5098a223c35a8179126222a41e787c5017e07e2092c5db121606b426285db13660cdc19c828f05120492180c2e30a52112c18080590c7a0cc443a803d1176218c11880f50c891da617e87688e4f1eac34ec5d702f514de0d1829981ae079e0f882ce83471a74404417b835a1314077817b0e8e1f540d1871103ce1f5c30f8491087a0a643964415931e1d1a14cc42906720cec20a41e7898a176c21489330c0e0a6419b417b81de06b426285370de61ea43ea861f05c6068c38881c9092210f43968415067205ec0bc893111520f3c43f87be834703bc3d480d514460b2419b83390b9a068c0ca860704de2aac0f387f688c321243f684610bfe26d43e045378fae1ea4393429984de1ad20d9c607066e0ce4137809312620a6429b81b28f571bac39386f88f1f003400286be8f030b4c16a820b041223da333c4a3079116a606488048a7b14f417a456d81de1e6a22ac8ad12960f1422a89ac883b018c3d5878e87d713ac27f43e981ce0fa2127c5e7049e18c21f4c9fd11d90f6622a841d08610d76200856d07b10cc60e08a26806700cc1a643018a4e013c1ad8a7083f3111c23740ef81de0c0406781f88603237407741f981de0fa421481ad098a07e42f68780852b11140d841f98b460fda077c5a307ee0c042eb80ef12061d7a077c1ad01de13140fc8429066e0ce414a833b111d03be0d684c501de07e4180873f15521cda180c5a307ee16a40d683eb0602180407783350fce1c840708603066203442eb86930392013406d81fb11060d722d4c5a307ee07e456843eb8b460ef41fb43018c0206b42d183f701de07e419a86ff0dc2072424883010fce1c6c19880d107d50cee0bc89310b9a0b520fcc0d501de168c1fb880514f503be2d181ad098a16a40778337052a0a3419c81910fce0cec17183f70fd2199c2488309111a179c15e880f03f20bb2446c429035a131419c81910d6a223c44f817911520b243ad887f817e111c4be46678852199c38047e988521c74333c5e70fd103be2d183f70b521f9c42481ad0676131421480ef0cce0cdc146829506720b8c19a872f04361ad444782dd02f203f44548a4881df10a4077484986020bfc37e45a98b4616a219dc1ad098a0cec44686e30bce1bac48187e98c121ad619c833701261ad219dc5a307ee16a436e8301035a1244262833b05221b7c18f80d10fd1081e0f88206846b035c11a43cf8bb60f3a1aec30906b90fce1f183f2877f29741df475385fa264a347c00515090d0e52e83428b0f034453944a985fa12a20b8c2fd02e114460028752865f003c197446185fe11821bbc1d106ed0ece2b18a7686771b742f687e70dbe0344180831f035a124437584c5067606441d980bf10921bd410d83cf0c0e24c42be85870a22223c01e868e909313141e7868c8fd31f9c36f86dd0dd60cdc19c8295051a064444783b3126202fc493466795a2124406885d70cce218449780d91091199e006887e8b5316a41fb83bd066e0a1c2eb82e30a261fa44928a328b530fdc4468429066e035416485cd0d1a181c2d486668ff3014c114466781aa0b2415f82cf0672065419b828d052a0a4403d8aab0cce07cc00e85d70fa61fe455683830f312236375833706720a54146819510a218ea1f5c3eb0d7521fe002869290df0b04164485181aa0b243fc88a2820b00e408280848ff3026434b82c887ef06b426283f70f6a1f8405d80cf07d223743c0c3cf0c1224ec428470b819e1c2a2bdc19f0196043205dc3f70fc21ed405d84858e9a08763908339100a121447c40bb8f6a03bc3ee86f9035a0b8c10d8339155a064405d836d0c9a1f5a05dc44701fa238410e80bb0d8103be0d684c50b06181c3058337067217340bd8295051a03bc16443f787ee1ec42ed8607035a13142bd833704de1e022bdc94b08da11f42ed89330c0e0cdc19c84ab04de15ec3fc485f912a099a34dc0e112a50fde2ed86070d3617ca1d9c3f707650f3e2f185e5079d) (q (ReplayFast.packedGroup 6 0xe4a01ec005001a003c352803d05ca00f401d81c7006e00e44b0403d80760aec09a800f000a00343738455007a12744ff86d90bae1b4a01ec03900791156007878f0aca042c22a456585aa00ea09ac00f026a1e3a298c0cf11c904d609a803a81cb03940cd810c88ab201401d42dd85ca04c201dc03b0d860b7c52e403b8d8600ec01c82dd001e001400686b90d86038c22a40bb81c602ea254c0e30d39115617186bc8303005412440c381861aca09ec2e505f602c4159880c818719f40c087cb0e0a030c3bb81d50f5a1b5409287410e5d049610086da8187030c3b086970fba178415e87ad059217cc2fa82c701ae10844d385a6820b0b2406b80c70db5030e33e8109018602ec3ef40c3820a06043e580c30daa1f4c294813d064e049209ec1810f96155c2b2813d1439049630c88bb0f0e27b42df41058fb614c406181810f9619f40e482fd024a034425486b100ce042405d87df0cb61b54192810481871a5c3ee80c30e920c8c22a87de8187263c389409981862aac54780988deb0a141b7467d8dea038c3bb84fb052e19f43a4477f80b22a5c36840af8bce02ba001c2c70bce000a3b4c08d07011cc60298a888e17071c1728059089204ca382c0d7114a008c16746db83460bfa36bc05905ca08ca368c44912c51b3e156834a824b036406d81248d970c1c508467d861a1d8232ec40b010214b42e28a410cb9079e0268a4e8333084c0cc41818fa606043bb85d70fba27a43ef831309f21d82066c0cd03cd06060c084c5066a180402f867c83031f7c0c0874906461d8427c86b38fba1a5e2eb87d28cfb056c37a4181938a0aec3d68180832703940c9810c8c8b22bc1384635931a0d2a2f5c2e304261fe454445d385c603d41cc8a8882ef0b0c0bb818191f2060416445a7901e0af42fa83c508e61084256458b8ba20b222bfc5570aca002a2bdc2bd0bc217cc2a5826a8a630cd45238336895b14d42ea40c1818221ba239c20108e5120e21085d487970164292822e85ff152417f89b711bd0ec6295858a81ef03dc22041dd88f6253a058c34b03a22032001c273003e228417686070a7207740588002815f09cc00f86310796228430380af03b6206a0cac3b1032911e631e82c688e317842ea4111808606ac08844558bb624cc3038337115a169c22a44338a9217e423c88de87d715fc1f5419588e20cdc19c8195107d0bae187896484e70bac1398606883b10cc21880eb10b5106e109832e87fb14a41fe426b8bc2120a126c5e10be60bac0bb833704d609343fb437982fe1c821aec1d31336017a190c3630a32140a0d4c5650b8d04160fd8104833f23bc4ea419983ee08aa09fc0e10e4104f625a87b2807b00f422186ce820b02143f982a90839038e0cf80e3127a067c07187b90fca041409e87e2820b038c0cf87e511ba1c6436d85d9132a0b2c19b81050672119c15d82bd050e1cd40c8874f0ece159c44a82fd0fea05ba082c19f01c61ee419c81990a61038e08280e3027e12b419082cb11ba0cdc19c85cd057a0a1c0cc81a90d2e0cc446385f30bd61cc40f685430dae1c543b182fd10bd04fe071813f0bae0c8c14ac2970ebd04fe09f80e3064604e209fc295019e038c08281090bda04fc4a283790bb20ce430c8467089e0db40c884e3141e1e2c24e88b713a61b541b186ca852b04141ae80e3852a04d40718a7c852b041420d426d84da0cda071c5ed11ba038a082c295020a0c84256c5d70f5212b43ea43218f6a174a14ac15b052a0414160c3210f9d0a5608284b9140a0a5407087210972281414a80e10c321aac53e83230272175c2bd864482730a5c3b24105820a033c165833706720afc160819903521a5c4638635114904162f688dd01c604fc25c8105140a0a52082c619064628342cc84b90d56041446e8339032204e4233886b0cf9191650685990972186438886d30fe622dc322813909122a32342c0cb1049197620588b8852b0a54221436588860d940d84295852a10fa32cc8050e8918f615d82bd0e6d17a6402874a8abb15744bc85590fa9060e0c1832c8ba71f84256c337051a0ce40cc870a86f3033c1b9899508fa0b2c15f82c1118e1a14452435d85960d2615e83230eb509c630c8407097228c2071c37904e20d24071427186720664138434988ae101c30c8339066e06440cc828709f61cfc0678995114a12b423383510e3625cc1ae8991096a2212138c33709f61cfc3a5828d0e15038e262819f0c32038c1b6841b0692283c19c8337136e06640d482710e8d038e071845789f61bfa1a4c109089e106c19c819108ae0d2409a873c8693105c1b189d3093a0d242714457826a1d2220dc4fb0e85038e30c842d09720ce40c8864501c612e421687b3141a0c9c31e42d982fe12ba0b3c5650a4e16f2071c61909720cd40b38a0d01c616442cc86c3065a1fcc0c3864514be2212138c0e707d20f2416c83df095e09b43bf413d86720cdc0cc85ea81c7178416182d505a626ac17682eb027a0cdc4db85f301c609c40f183a50cb904f616182d505a626ac19c833701c6042c13681a90ba6207432c85e905da04f420d8457084d1976126865c82cf0cd43b2875b0eae056c3ae8339066e06440cc85eb0ec6186450686b3050a061c40081668d6712e430887010b22191433e84650e091a5e4db829105fe15241448a508c8b) (ReplayFast.packedGroup 6 0x100400842c5891e0042160c48d00210a6e30c80108393072400841cd839a0042148c491002109c631280108483187c00842278c2a00420e7c61d002106fe0e78010835b188c008405f8c26187c02f417786d60dc209fc13f02ee1ed209fc1ad0eda049c00882270dd6075409f81bf0e8215343924227835a1db40678177058a203c3dc83130ead06fe09f851b133d06b609f851b0226267c351854305221c941ef83dd06f60d4429787a8827f049c008837302261ec428384290f7219f41b685248227044c008812787c20f740bb87b508ea133a089c1130f5204fc3d881ad0ba20b2c09386ea835b044c27685d100e60f7c1ee87910a320b1c16482cb04020e0400f8226827f044c27685d107c60f7428a813f0eda16bc14882c70592007c0f98663018e24b209fc13f0dd6044c2e882ca83432014163801f03e504fe0d0873f027e10a43dc81130ba21b644748376834310a418c87b882ef175c3d441138f5205dc3d88515022505de08985190f2205dc2eb82c482ef1ee40bb81270dd6038c19886450ed905de00889a10bae11d43da415b856a1fa2093c5290896016420389bd073a040409387b901761db415a885309e21b5a093c4070c32226c37a827082270f7c1f184fe81e3154c3fe409181821b0c06481a10592044c16788050b9a0afc00e84a7110203c202fc05f0122049c0d686fa824f00440ad8090824b0bdc0df411985520a6c042401182321c3c00887590eb900460088773061a04940088773024e1eac008830f0ee5049e08c81270e1d049616080110249049e32c86f0823300443b981190eba0bac1608125824a1d043b9411982320a5c3784119824a00443b98157054e22643ef875d15060af416085e1024a0c0c43584671029004619a80e30de2017c16080110f9a05dc3d289e7136e07e446f86650232090424081270e1d090616080110f9a08043d289e7136e07e419a80e30de2017c0bb8945112e035c16387ff03b60b4c3e74127824a034421782c10496119c2f786c50e8a0aec40288f901ae10844d381f28233049416085f90d8e119c38780d105fa1eea008c1250f9207f407186f105561e9400882410fed004608c81250f92159c29481fd021e0cd407186f100be0aac0bb8127000e00441e383230776088412f826101020bf41e843c78ace14a40fe810f055606c41e385c0824f04943e481fd0a52043c2b380e30de20aac0bb87a5024e18ac120c2e3043a1d12093c125009a014c37380d104820f441304119824a1f240fe8529021e0d4419a80e30de2017c155822b0d6608b401f8059024e046401c84410f2e146441b87bc82ef0b043ae85e101c61bc43d2857b05c605dc3a2457b8fe21f34160875d0f4a15ea3f8c2c10eba178407186f10be6150c3f8812505561fd43fb87c90c5614a4026810f04560d7c1d780690fe51fde2968a3e8feb0b043ae88290e1d1fce46a82608fe30a043ae42e785ce08ca132c2450abe09923bfc2c308e1195e0e886568e57074436c42e185c21dfa092c72b05821e9438281248fdb10b41b6864c8fd30b9449146b3806e1aca3efc70f05821b4c0e5833502411f760d886108cb3032432c47db8f5604c23e9c9290c7d0cb62d1894106591f3e1918744865b06c428386110b7e2a2c0c7872f04f21d2419647cb80a61d823e0c13f02511eee217892f0e5d1ece28886cf81f202120aac5d306522a24384807f02a9010e021890c837f1b3c05881bf05391ebe159895c82a3004412080d102a118d623385f6800b001431a413d800a04f23bfc0050efd1eb60028a968d9f00143674645800a19121aec00506b90bae00282ea8e1300143844033800a00ca058c00501611d0600287408d230014348439b800a0e6a34ec0050d391b1600286c48f5700144cd47a1800a2a4a3c7c00511751e2e002888a853b001414e434d800a0d321dac00507691e1e00288628eef00143f842ad800a0ab21d5c0050755048600281208ec300144aa40a5800a02923a4c005116d1cbe0028886853f001414f4713800a227237ac005104d1b6e00288768db3001443e46d5800a2182369c0051019021600280848d9b001442c46c7890217e20d9c73703661bfa012c7390dfe00943a546c38192272235ec8d901fa111c550440b8a5a102c503465d86c6146408b44f789ee1bd21e5c4f70cb9030e1e580c28d672894061436589ee0d92045c08b0185193632680c28d6321cc061469d8f5e030a34bc83301851a2e3fd80c28cfb281406145b5929a030a2cfc5b5018516763dd80c28b3724fc061405b80b6030a2cbca350185165650c80c28b1f23f406143118622030a2b2c59f018514be34580c28a4b247c06145239192030a290c86d0185087e10f80c2843308640614215842a030a1b5c36b018514762cb80c28a1b1674061450b8b36030a284c58f0185086e10d80c28a0f148c06144558a42030a209c52501850eee27b83ba844313dc11043cd8a16030a1c9c50901850dc628680c286df141c06141b18b2a030a080c4f706e100f627b836e807713dc297403989ee06c201bc51d0185003e2ab85bc801b0ad40804005800a00ec366821c800b1b1c01d82bb007a00dc00780050072003416480bf01aa1a940e784fb12b61af21bec35306f904d61e68412807b00f44c7803a807b00f401d800f000a003437386b90d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d41bb434780e21eb419f8004816b145433384a3016901c60388347042e1eac17184ef0f9604c2277c2db068d0ffe3d582e307fe1b3c096434785c60d1c277440180a628ba038c7ad0a3a0b8c0388445039e09c420681ad08020d1c3b0830d00a62574114823304260b6c2898129017e00a42d3866d0b9e1a1e32c80d90bb61a3400b45cf904a173c38c81170e2919b63e187c710e21d6a2e7c825157901c61a385cf0a3a01c417187610632014c25a82330bae00ea2e7c2e3056a18843b08053046614a42ec407185c601c415a87f680e30d1c17080590a3a0cd417181090dae08a43b08319061a0b6c289852b040a084c1bb84b50f7e199c2e788b510f2055c03846678cb22abc38c45cf894602d45578714886b0d8c19085cf0869169e3f087e50f3a19743e2459f817e21a454e87c5155e1c5a28ec7cb0a391636455875e8a3f22ac3b3451d84360b8c46783190cae0c3428e857d0fb2046c3af451d8436167a27ec2e309df1f2c11444c583a6070404244618202195a039c4610fc214dc03943c188ea154a039c46107ee1f8c10e874b00e60f02218c2550fc11076240871480e711841fb87e3043a1d2c3f080e30dee13e403987c3088a0dec4b4407388c21f842f082bd082e154c20e847d08da17542778072883b178415e82c901ae169c3fe43f3900e27141e6c1ef10120a3e147833687830c8c3b141838c2213140c1848e875318440c1c7490e5e0a140c1428f851e0a241eb438781b21cbc1928327038a1d4a1b3c20506ab038448842538922123c1f0844e841f0eb41988491031e0e1a074c40d12e102260b6802902dd01ee10a83b480e31b8c3a887630e020ad431086ca8003199c25187eb1102182c44f80eb0b9617942f1857d05a610c4102827506c213f41e683f30a26133c038845900f6107428e86410cda0f041c180450002083a038c4a31102179430585e30fd603ac44f82d304ea172c21884fd07e6133c26982050afa0d841e6851301d2268c03883a9141602241c183c10a3e137421485b10d520d542aa880903b6078c129407180e2128c440860b0752172c2f285e308620fcc1b384cf0d0e193c26c86af078a16c42c643a989460ea2313c1ad0c4d1ace13886268d63137432046a784e2210a351c33106bd192e18f80848a6717742f985350a66192a13bc27704411a2e15986d28cfb14b41f0839e832b1c640ca877c81ff03d406c839901fe021233dc55308ea161a331c7e50a6f0bfc10085368b0f038c37d85a30bae1f944db82010e0a154c233848108fa1c640e48663017e10842c381a305fd161e2d187350b0e1d9c15e85e10ffa12b403946638e0a038c37d82c9101e1cec3b382ff0e6a03442c3865981b603643444553936e17d44ab85f9112e17741e181050aa5000e001880e8caf16d407a86b08c9714644e5464981f204a2323c1cd010919162ed85f5122e119c203898b092118ee1c087dc8c5f0adc1e541b7810e14f202ec1b700b9189e3b081d70009189618e86cc8c4706c4345461f8436233a30ec42f0919070e0e181d701090e761f0839c8c33101c3b04615880e170a126c2c3066e0ce4049824c898314b4260461380ae08b2306c5c70c1a17022c9c78f0b89142604285930b7d12e623184b2886f09c40eb81c30971003e284800e883f1a0c21440f18ac21f42020c36307ea277421a84370082107c252880907ad01ce03980f08aa701cc2a9421d80e60872082c073020906560398194813301cc04c45a780e6169a239c07308e510ce039843285ff01cc17f424d80e60932135c07304d515ee03987fe8a7b01cc3c043cf80e60f3a292c0730d69081e03982068a3b01cc4e744e980e62692273c0730cf51396039884e89c701cc4f744e180e627aa0dac0730369137e039883c874f01cc1d344dd80e618ba26cc0730c9512c60398914891701cc324407b80e601ea22cc0730c8d10a603988de87af01cc31d43a580e61e221d1c07312010e8603986c880bb01cc02e4397862e1af219ec33109110a2e16382cf057a0a2a177c64d043623841b6429d84361a5a145c0d50e01057e16586dc827f0f8c1cb40dd82be00a41eb80dd029e14f4009412786960c5c14e41138dbe038c38f40d388ea253a062c073034a065c2658079103a18ec35384b108b222cc22d82ef01a6031453f40798b0a0a2c2d74073822601ca03bc36b085e10ea039c13f074a0e8c1d0807900ee01cc245833d06d6049c21784290f720dec21d413f827e1e4226bc4070db1131624780a7091913061f085c6897b0dec26d44bb842a05da25cc0850e2614742e242738bce09ca25bc3350e81056e296815a87ff0b9432b41d183a21eba002c2df0009059e1ff816686bb02041ae449b8a52126a02fc62100bd12d62628626889b13142264451898a114224ac4c5092910462628410881f131420744b3898a130224bc4c5092d00462738010894f1384008449189ca0042247c4e30021123626f8010891313a400841d383a600420ebc1d7002106f60de80108383070400841c383860042243c4b30021112e2448010888f121c00841d583aa0042222c447002110be2228010881b112c008440989b20042203c40d0021100626e801087c7102400843e1880e00421efc4d700210f7625d801087a312f400843c7896e00421c0c4b500210dee25c80108663) (q (ReplayFast.packedGroup 6 0xec35b4099829a0264544416185c61eca04cc36d0c9a0b8c04c870d09260e640ff804d002e1dc41718967056e0aa403987e70e51056e191814c815315bc05488548133053400b80990ee1053600b877101761f1a09bc5d70f8903160298084813300e404c8949088a12f204cc349123900ee01980ad01ea02645448137018a00ec3b3880f100e035400f8719029a1f1c0acc6790275053617188cf042e03fa09dc32109da18b2062c0ad018904de04c8a890fb2175c331403b807602f204cc0f505c6014c09b813b064601c405f80d905920afc15e871d0e020ce419b8289013104ee39a835d0252036438c87d90fce28a42c387e2818b02fc06c8719018a288a09bc24b00a602b403880bf059e031616482bf0e0a18b2038c0f502b10176407875e8077053432540338066005c3b580bb0f3e202c16480bf01aa174c383403385c600cc3cd80710f3e1cc4062805d0cd2084c2f58a89045e0c8c154803b0eaa1c8c46589a880bb1e64038879f0bae0ca43ce805d0a6e1c8a02ec0710f3e0b8c02e80f9010a0b6c1c440c5818a07dc3cc4071802e1dac2b680338b4620e40194003857a000a02ec2e30a220c8c38387590ea900ce00b876b05c604dc038803300ba08cc0f2813a826f014c15b823303ca031633481ff0f3101c61718071018a03e40e0803302510316171878f010a085c019823080e301c43cc40b5809a296a038c0170ed60b8c015866903ce0a1c3c782a311ce03e4288870680bb0adc05d87490f3d012e28c85150f360b8c2898033002e1dac05d879f06460cac3aa878f050208ca019c0170ed6014c54480bb0f3d00ae17182130332299c3c740178f960b8c01988cf00ba005c09b80e101ea012c0158071005e1adc2ad816080e3005c18a83fe805700cc17183170d9a08c4038852d005501c602e81f70a3a0c640258017026e03843df80710f1a1f62038c55b0f3d012e171805d002e0754099804b061a07dc05f81ed0b19012e02e801705c60754099802f026e03d435b869300ba00bc07a80e100660b8c18b86cd0462147429589fb0cd1005e01982e3009628b400b404b8f5a00cc18b86cd00ba00240fa81f70056056c18c844d0c3209c43b0895d041e01bc36585d8805701740fb851d06320c3412c40178f5a00cc17183170d9a08c428e805d002e1d840ff802b07221134203803a802f1adc01982e3062e1b34118851d002e03844a983630cd214ac34940178d6e147418c830d0d12211c43c887100e2005a019c2db006500ae015804a8067085c3d58213040a017428e82e3018a04c405f802f0ec20c6410180050446036432c8033069e1ddc1da83ab016a0e5c4bd827308161132111c30d00ba08140f6851d044a088c3108304844714741028225016a088c3f085db12961a3420e422386320c34112827313d201740f68222844b0c3418c805d03da147a101c341061a0b8c10b87ab0262031405f805d03da0b84101878b044722ac3b24203818a017410982e3042e1eac09882e1068e0c340178223044a080c2eb830a860b22ac05a876285c301741868319005e085c3d582130a3a17b425b830b0cb21a1c4a5847504e7111403842598fb21f54438875e826f0b8c09b416186321a2209dc02f0cd104de18a87da818b0b8c18a87ab025101c63b082b300ba0c543d582e30f9604a401786b304e218644ae825902ca0f5202ec1370946081428e80c500e2017417080b50f350176062851d026e017425182050f8602d628a84fc80e3031428e813700ba128c102851900e213f43e140718a3a031409b87ad09de0b8c3e58129017e04c42518213040a01c4002844510d20d1c1b980390a3213f405a8714818b147409b805d0f5a13bc17187cb025202fc09884a3042601c418c87c70fc6196438c82e1061a111428a879f0ece0fd44348477057a1f943c584cf09aa031439a413785c61f2c18c82b5046614a43ec82e30a3a01c43d680050946084c27787cb026204a415a87f7046614a409b82e3063201c43d680050946084c27787cb026204a402e82b50ec2111430c849312ba1c34014820f0c8a01bc18287c4826f00e405f844d10d20d1c38880b588ee29b4213405d8f5a0b8c3e58071000a0c6419f8233086a017448487e280bb04dc21a82e30f5a13bc05a83cb061a04ec3b1805d0f3504ee3e582e300e21eb4002833f046614a409b845d0e2104de21a80710f5a001417184a309de1f2c09480b50ec2084c10b851102ca03640e88619002d01763d682e30f9610d40388005067e08cc02e81610e2101762f3851d0946081417184ef0f5a1f2c09480b5017e10d43b08087066a042419085d109da13ac22e88a105da04ec09b82730916116452886710cbe11fc02e823888bb1f2c17180710f5a001418c84ef025202d419f82330ec210b430c85290c8a25743eb80290f160f56037820f87aa083a21ac2e30f5a13bc05a83cb0f9601c4002851d0632128c094833f0466144c3b08087061a02fc109820509fa1e7c32c87670e320d8c20b843507b60fac282845d0d3205fc2c28a5889fb160c34685c90a010f2e02c840d026102d628e80710f5a001418c80b509fa1d84186833f07961f8c43c876289fb10b427787ad05c61d84029844d026113be16d84a380e21eb4002833f09f90d1e1838a9c816b0c6428e834709fa0814109876105b6) (ReplayFast.packedGroup 6 0x1b6125806c848f092c123426184c202a2034c06901510df62b980a8861715d4054425f84be02a2133c26701510c0e125830a85fb15ac05442f18ae202a20fdc1fb01510aa615480a885570aac05442c3860602a20f1c2fd0151046e2a881a3030901ce0f186f700e61de400b874b0236263c38a41e383c601cc3bc811b0e2a032418685e884eb111424741e382361c543b181e304730b0c48e41e38e96046c38a81e30bae10c20f1c35d002e1bdc08d82730e29046e1ae811b0dee033c2f4830d03c5011e25b853701510076067865108ea241c00e80468237046c172835c83c7203c3b1411b823602fc0398779002e17a208dc0730ef2071c1cc87e1060e046c0d682910d9605b40c386cc82370e643f080730ef20c1c1a787e3038e055c08d80170e961f040b180530da61d8a08dc0730ef2005c3a583990fc20c1c1a787e300021f0c385879b0576071c08481570f821c8431f8075007e014c36987630bce046c4828ac304ea206417881e30a720fbc11c86730cee193c1be83a6873301cc3bc81c7071601cc3bc80170e960e5e15d8104872304141c5c4b701510d760398778847b08f4054434f8c2e0a021a4c2750c7d097612e80a8868f13743548554826301fc36940b7826202dc0994343876e134a197c3e7138a0cdc14683d686331c9c372420f8526083a09fc13f02390c5e2ac85910a821aac13e83d1010a1e3c30a43058ace02a2175c82d015109be2d8826f0b5507d64db85f50bf2255c4a285dd078600840fa42db87c20b6a0fec52b03fa1b5a156c2ad05d6048217bc44b04c50bb600a800b00260d3a051c0e30de502060fe80a880cb171403284110f6e020405181e583ca0882170c3ab076a1252131c2e10582098a170c99905221e4a04ac0950ed10b6e2628010821f043c054420986c626e431c4043893a0fb4248404186c6010c50080e70412082c02042af855e02a215bc2f701510a06172872b05010a261a58845031609e404242818c4a0d2a139c90f0ebd096618c80170df60c3414b8766835f06740d7848a846f11a42124235886617cc0d185cd03e20b1a119c1bd0c8d08961f086a284470a4c458421380021bba0b1c5e7057618c417682370c12241416380b308b607c40b1408b8bce022a107c3f90b6108360d6813c81631a2c05842038a2a160c34685cd022e0b5440f860a8153180c0548732834b16c40d2819709cd07062638577046a16244324199835e0fea0bdc0e302f503f62d5826f09cd02a6054871b0576070407e40af815e201a07ec19901fa11f42a940fd81fa031c06b880901521c6c15d8185040606642a94203884211b42ea84290a6a17ca0ccc0a90e3603f415d82c7018e035c054871b136e07e40cc41f5883e0d5a0e0c2c7034f076c169419993ce15ec0ed863e830b17742ef8428812f16b404b85aa82c314ac02c83cb0b4a08ba07ec0a9100a1c6a02ac417081a020402a80fd102604ca054c0a906321cd418680030e39056e13884c0812f025c27341598c360c6c0e1849082a713fc2818275041902a6054815306461cd20a9c0bb0e3d044e1718455043628b41a18597014102a60898029085a1c7c05d873505c61c7415e872d02a60164295865710ea04041cd840d1452201c16486fd03da02fc2e9822f0cfe085c054816082a71cb40898029085a1c7415e872306da1934163880f0402035c0ac414d882612ea09fc761068218ba09bc18508c904be1e38490823b086c20982df062e1d843668936807714b401d40ff8702111c24840fd810a2a1c0e9813f026202f61b0869a814f19bc25840a58d3224e404cc4d9140500ee02c840d073900a61718099014a112401480390c3d00a604c80a5014e0b8c4708217017a02fc10d80fd0886127422480290076227c16440a7813203f4221818f006a0b8c43380a7076a03fc25986a506461d244238a830731029e04c80fd006a00a4171804d023a14440538191034e04a405f80bb0e320c8c16482bd0e01047604c82e3042e233a07fca29006902960528191014f0ce401440a5813203f4171813100b2014c4678217043602940424035813203f41718445119e085c10d803510ba02141e580a5831e00e426d403580a6074c0984029813203f42da8017013200d417180fd10ce029c35c80db0e0603fc2228477023a02943b58029009a02fc01c8443093a23ec30484cf0efa0fb41fa87490ef20adc05540ff802e026417180fd10ce029c35c80a50d1e086c01c88d8814b013400b82e30da21dd4052856e814f026400b80fd05c603fc02c86d10892217405280a70eea14ac11984f3073d03fe00b8099006a0b8c470821b017e00e446c844510d2026e51d877a806b0b8c07e8867002e00d435c88e108de085c10d8449007202f201ac0fd05c6013409480350102217201ac01705c603f42888703002e03f4171804d025e0354222812910ba026c3ba81ff006a0d4442540bd85c611bc22280fd01fe02f4535818708c612e4191815281331efc0a6815b0eb6026402c8657020204dc3e1819908162a220ccc14d00b2195c080839b05c614ac1c58a89065201fc15b869109e2183209bc14d05c601642958281046604dc54482a90e5104de00b87e70ee102660ad875b029a0b8c04c821303ee1cc4533832f077e1ca43e188cb026d02661b6864d029a180400b87710132))) (q (ReplayFast.packedGroup 6 0x38c1de81d3092203fc16082f78bae2a32166c2f10bda0bdc07183bd088a0c44233844704c6244c166431184820c4217bc24105e20bdc188c3a909210bde22382c110610bc61208316846308c43b542cd888e0b0451542c38a6e1be2158c72f05620f0a150c07d0ef50a360ab82f6851704640fd825c84d3141c1c9426583f60ffa108c63b006908261bc833b13a907260e4804483e712245378010832b263c07cc2c30089029e0bc8720806b00d415d80a7059103360d58a13120d029e401893d0fca033403980f9127a1f9405381c903aa0652066c93d0fca029c2d181f303aa03343be41f583ee08420f9c93d0fca03e601a82bb01f20e443be40cd819a1f620d1c0d10089057e36980530f81029e053837482370aec16389c51522081a089c98f008903e610e8034814f0f042f685a3096a029c3be82e508ea17e4435854d024a1d9a053c9f707ce2a444e289e713e6296201ac74f006a24f43f284f9125628a429b87670a8601143ec86d501020aa41e14035927a00d40d186fa809716843b040358fb200d408d874e806b03e43a780350fca1e7c16489450b9a174415f82bd0be61d9c1e287d90226012c1b1853302a60f6405340f98fb21d3c00b877d0fca00d407c879f017e057c3b3811306c614cc31c80cd12a607e44db845881f302fc0af87670e9e0b8c206831f01f1057e3a782e3057a057c07481c9030b2474022415f8fca1d3c3ec85e1006a10b41b6864d054217d208dc035085a103402c8461073503e62628133025a014c36740cd8cf61f8a060c1bf008902a61a487d2814b0304066811a80ab0a9c054404595a21c5c02a85a3008a1c641fb8703014a03e402386dc81f32b4402a80450e32168c1fb8703019e203c380830d100a1bfa052cad10e2e01144f48718808b011436e80cf101e1c0407183130e050116568871700aa26dc4f381f908521c443328537008a029408986ff057607cc47c40a595a21c5c10085370e020a2c2f0880f057a21ac00f81e1090501565688717008a1c5428380550e0602ec1e085370e320a6c1558265036217142a184070ffa1cbc3804055808a1c542838ad10e2e0ad402a87190362186c18883130b8a150c38085e10db2096c203405595a21c5c02a86dd014a011e0ea8046814b2b44552401d803a0644090405580aa115a038c0710133176c4bb407184e2292c2df40558e2a0ad40228507061a005c10d82df0e021b7411581ed059901160af8703043a057c38186ff00aa1c5c07186dd04021c1402280710aee0262038c05903b20afc16482c7017e07b40f780710e221a9417883b08133057c38180e30dba1bfc1008099008a00a4216810100b20b8c3298339032206740d780ed04d222a426484cb11e2236c05f8351025203e4042840b0e2a145414689e0808b057c38180990e0a1bfc02a8717014a017c38a83e70e0e0fd428c815f0e06038c36e8029157a145c4ee893507d60d4c3588044814b1bfc0af870301c61b7401487070a3202640af870301761c640718417157a0f6c1048953094a174427681e9059102660af870301761bfc07186dd005210b40808099081a0e6c388409982be1c0c07186dd0dfe00a420b80550e2e1c641138707157a012c1ed820912a605fc27684eb03d2029202ac15f0e06038c36e81f5017624ac38c87fd0e02061437f82e3063e00a454484c5013201fc02a418583ea17cc2e682c70a6e17e423e81850cca07ce16480d7034e07ca04cc15f0e0602ec0fa8707157a18e44a985f90be626dc0bf847d0bba02620fac15f0e06038c36e83f10aa6251410085f50a96151406b85cd0b92177c16381f50af6076c19082d300521bfa22cc17f01310fc62f783f10e020a86236847d057a0b2406380d705410fc61f886ff02be1c0c05d83230e310fc62f7846d08fa1c1415d8201100a0a861d1848282bf2b4438b853715a21c5c1c5819108b21b740af85db08b6070c23a801d09a2238c12d851507e2045c2a282a088b72b4438b838b08b21b7418a845682bf057c34a870088b3057c3808ad103aa2a9434a415f95a21c5c2f082bd02be26c40ea838b0a6e1c5a0f0c1e10c5910f624e83c88347038c3be80cf100a203c0d1423589121244243844e83471d9c186874e823708d42a481a30236138a0d4c331035110d601c8564804b0cd415d863d12da0092075c0eb05a910ce0148742880b101424a442581c61be2118c0e30dd107960f28230802b005421244318e72109e07186e0884b004c00581fd81c61afa051c0a30ee902a60fe80a8855b0ab405440b5816a02a2078c0f101510e1e1c380a884cb188c054424b84ca02a20aac1550151049609280a882a305440544119823202a2093c1270151037612580dc884314bc054441f8b3602a220ec5950151106e20d80a88823092c50d43fd87fa02a21ffc83501510fee24d80a887f310f405443ef948a02a20b8c171015107ae0f580a881a303440544389871202a20a7c24b029d0f5637680a887971e8c05443c38f0602a2090c12101510efe2dc80a8853f0a7c05443b7925e02a21d5c62b01510e9e42680a880c7018c054406180c202a211fc23f015108ee11d80a884af095c05442b1856202a2037c24b00dd091612280a88487090c054439f849615e21cec56101510e662af80a880cf019c0544309861202a2153c2a70151) (q (ReplayFast.packedGroup 6 0x1fe02480a301a228a4022829b08ce175c1fc807300fe0af41008705065e20240ed82d30e8d034605180d1009101fe14d8a29008a0cd4233807e81a323e453d40a38092017c4e280a301c60a6c1de8a29008a00a4454832301a2119c47280bf02a90346168829b01c60344407828d03d1034619a829b145201fc02240a3938a080414c80e3077a0b4405181ef0aee194c07840a3858e1cec1474049833a012414c80bb040200d41f9876500c20c8c3a64061938a028a024c061033a038c37c805f145201140248765057a201c4078ac304021c1405f81fb0069012607186f9145201240224061833a017c03983f7006a018407186f9145201140688765057a201c19789c504021c1432a880903b60b4c3a680f181da22a401440d181a200d2030c2990402046c1f9874d06461d9202fca29008a0674071815d00be1be43b2806100e60fdc01a87e701a3078c0688387064a2a7436083270e12019c0b582f3051501860ae876501c61be4514804500c2012605d80d1153a078c01a8387064a1b043848067009205ca030c15d053202ec10080610e9a0de4051c3cd11f1018613a876480bf0a6c02f819d02ba0c8c50a405f853606740ae8a29066a07ac02f80730fce01841bc829b1452011419a807f08ce06640e08a91091501fe18485d70ebe03440514061808a0c2439b843103660e1c35d81710e5e03c4030405f94f618fc14d849d00be1f7410588f906f2127440281ed00be0a6c5148045018e081c17e82b100fd0a6e25480348147175c3af80a3070e1cbc34980db076d07ae15f82c703b60b4c53d415d893a0af440380bb04021c1401a815d03d60a6c197880903b60b4c53e429b8e0a08041468809065d0a3607183bd101e02fc40382e9145201140f78155861205520f5c15d017600d440780bf0e0a080440382bd1452011407186f9065e0fcc40481d903b61f5c169874d0ba60b8c01486c1085a07ac0268329089a1c24099415d817600d440780bf0e0a080440382bd14520114071807302ba1be41f981fb85561f5c316852903b2076c169874d0ba60b8c0f386c082bb201c0f6870504020ba4514804500be0fcc03fc30905fa0fe430885990b22057412488c104bd018603f811900c207ec1334289864a00d2024c70900ce196c0b58085053e052c2028048833b27dc4958339066e06741d283c085030eec130427983c6011213ac3230069094e15d895f0f0905f60be881884830a6c01a418786f600d2089c3350cea005c3a382e5046a061430087d7035a04f41a58289054e201405f81870225061600b8747057609040c241d3856a09c40e94241846a09043ea82b5142227a41384241838e22b42a6838a846b005c3a382bb006a0d3c3eb8235038e0e4211ac281039e0d3c3eb8045062624643af418786ee0b940e386cb060e04a4366804d030e104210fc335146e0ab402241f384f60b220ebc173008906fe3b0833f080e171a008c42f090e00420a2c38d0b8104fe2ae83b30fc104be3e280010e99049614680448247009c3ce40af857602bc407410d843e0e4a081c4ed020503fe212877a81bb1d0c34286e08197121c13a406d85ca0492013c279004e1b4c036402781ba04bc013844f04f203fc120807f080e075c0f9406d825e01b4065402780da011409783bd04f2175c01384070da609ca065c2a50089009e013824101ba032c223812f046a0644243806d008a0ef428380c9021a03841b2402784f2090406e80cb088e04bc11a81c3090e119421b8039004e048a06ec0cb088e09041f080dd090e187206ec0dd04f203fc09f86b281bb0f840658241088e04bc1de806d008a03242eb80dd0e8e039c0868191087a124206ec5d70f7d01b607f812f01960904223827907960eb418381bf0bfe05141f0849108c601b40b6816f01ba1acc42241458482032c2238279037e04bc1e583ad01fe08d4203806d08c6052c0a281490ec2094c1998107086a110a097c27903aa0b0418382e5025d0b061608044859b0f1c417412f84f2032c22382410bfe0d2c38985bb025d0b0613c82410bae02263ac813d0ebd01b6183816f011201b213cc5d704f1032e2eb80cb04f303fc0ac80348307131422287a082b305ec3ba40cb82b2060c02280cb05f609e4152c3bd0bae09ca13cc159002e060c02280cb05f6035431e82c884c711141ee88c281970ad412085590bfe074c1de84670306032c02241d383aa26220c1c24105220c1c530415985ee0564198824101fe0ad42e385c309ee141a0acc5a312f103fe2d182f101fe05641c0897882b3074c0c184d702b1074e17881d3077a111c2f6826308ce032e06588f083a703fc2fe834f030503fe152818303a60754178824101fe0b04120818302b20f44389860f0b85074e0c18241054a074c0e182cd02b209e41e8871302b50b3615282410306074c0e180ff05e20b06160800d15190a9626b818284f30564244837b089d074e1528632830709040e982cd03060b042eb8331067a09e426280a284f3166413c85c283070bc417b81d30482060a166c5690ac6074c1788241151a060e1c084470305074e17881d30702175c41d85d701460cb40e985d706f60b343df4311853e2572166c40d03a6175c24e841707b61e620e9c2f10482074c19884070812175c3088599010a061c2328a8c83a728ec166824105e2) (ReplayFast.packedGroup 6 0x1dd40bd831f131e0016000877500be0bcc000877502f6038c379802700fe072414885ff073a0c2c54680f1091e1194248840d029602743af8a8303ad000600281ad145200043a380170de60c3414a400185760b2c00281af035a00040af875f0c62254403a817c82bf1bcc15d81138592022605f82e5038e057a002c113046a001404880890de5001616081f30e8e0c9400241f3857607cc1598235022604f40b1875e85670aec16082a7062607ca13dc2b303961b4a11ac2350de6033c13d8747061a017213dc23509f61bca139c0cf01ce14c446983c8846b09ec2fd82348227044c16083070de60bec1394307802e1d1c089898f0581044e08986270de613ec3a3428b8012092414542b38296082c369427b84f60acc183801708290ace18488f104f6042406a82c1027a005c189875f0e8e0acc18a80750e4200040be895084f709ec193830911e10c9e193830785220c1a193c27b093217fc17d805c838307042484127824e0c960e587608647072c042432180c6021218fc2750e8d03ee222828f01f50c76126874685bb0dbc01a836c81b7019c06d81d6831709dc0c589490ef509de4c7874c8317005c37c890f061a1d92079c00913ca09dc0f340c38f3a1f5c29580f302ee1f140c580590cae1d34061840d131e20140e4805b046702fc1b0869b0255030e29580c283171e74295818a81e71e74102821b0e9a03cc3e28233063a086c3a68219040a016448880e105ba131412942dd80be2abc3bd81c705b90c7610d874d042a0864102831f00b2103402f877b155e0b943d5891101c20c74094431f84361d34102823392421be2079c7d70d3a08ca05ec5150a361e7407980bd0df20c7c102821b0e9a24843e2842f06aa148205ec51b0f3a1f5c28a869d0f8a016432b874d01e6103415d82c9017e03540e48253025602f402d431f8a2a144c28d879d031705dc3e286f901c61dec08e874d07d20d841b840f38a361e743eb85150a260c7c0bb87c501861be4071877b023a1d34073805b06c2254a061c1770f8a016432b874d00be062c3bd82e50f561fa455780c30d9a165c06c80f2863f146c3ce8515040a086410d874d0466016402f877b05ca1eac48880e112c10c7606d82b981b21b02119c0ff03a31be40ab82ca831708640bb87c5000207ec34b416980c61b4a0abc2bd05761d94186874c825b07541388011004e0ad40e9801705ca07440068529080e102435381e7062a1b4c14282ad031604b40b4822502ae0fea0e8c0270fad0046013831d0022168c09f87d6802300442a18634831f055c03786d3080e074200ac0e30e4d0046013824105ea063c0f4801508be05cc008882108490046120818f03d20bd400a845f02e6009c1f082a104660044233807d0f8a14c437c4015831e16dc29d85b305ea0f8412083d3004e2664356840d002a01f20c7c241006a0bd41f08241063e17140c782b90629063e120818f05ea150c23381010076009c2fc80fe863f14b417a42338466070a17ac2f50b46208418e813e85eb0f4c01387d705ea14ec546825505e10bd63cc8241006a1efc18f8639093a0bd201ac18700690c7e120818e863b119c48d82f086370a1401e81e5062f014c18ac23704660212108c52d07c209c4420418f8a0e00d41ef818f0b250636120821103190bd6120803485db1d8418a833f080e00f42e2418d85da0dba09bc18d026d091e1dc814b029e1b4c17a81cb048e23ac0b6431385ca071c1a5430988ce11dc183c2c10bfd082e0318044837b171c24881bd053d0086010801b033106d610581b4853711040c6829a85ef051c35c42cd828e0fba099c2cf058e035c15f857a809f013c06d813280d323fc372405780ae0f8c03180aa80a309e402882f504fa0b341ea8069058a0bdc02242cd85e21194166894301e1014613c8143028e052c08c81510d7201440338265010a07341f180aa8607021408c861285fb036c06c86b885f31e3c50442f7839a1b6a0abc1570605037e0ab80de82df055c24b406f82ae01ba035c15700d501160b7804482db05b402242f3861201120dec1bd008907360e6804485230a4402242c5858a0112178c44b008906e60dc8044837706ec022406380c60112033c0670089036e06d804482cb0594022416982d201120e5c1cb008907160e28044838f071c02242db85f20112160c3070089036606c804480d301a4022414b829601120a1c143008905060a08044829305240224147828e0112158c60109690ab63008332854b1804314429b8c0212ca01ec60100790a6630084c2806b184401a428f87a200d20e7c1cf00690a36285803484db0c9c01a4237863a00d2119c31b0069089e1948034840f0cac01a41fb8a1a00d20f5c313006907a62cc803483c7164401a41b1836200d20e0c60f006906fe30d8034835f185c01a41a1857606820cec341037d066628d88f482e7103416d415b883208da015c529005500de15a815a801f00dc007417185560ff209ac1ff0761027604e813482bb1dec01380728167178415d815d05aa02cc444416b8fda00a20aec2d3119619e20aac5af0b5a0fd42a6879c823708cc02240f1870200d2068c7e70fa9028e07183bc80ff089c01a40618532080452b82c680bf0674051805f04020a640308a7c80bf0344051805f033a01fc53e84d10c7e076c0e0826d035d)))) (q (q (ReplayFast.packedGroup 6 0x1b9437782c9136e1c1404f80bf00e6051c0fc89e708ce137446d868106ad0146071805080ef061c03b414d8026000c097811b06e6030c0f580570c7a041202bc2a700ae0c52001c013029a02ec3bd814f0ea214dc001414f81761dec150814f039214dc13c841f0529053e00a843101fe0aec0828050829b05342a18373115a030a0a6c01306e6053401b807314aa030a0a6c0c1066a0a9c09080c281cf0b6c178827a813f27e404f40b1865e125204fc1b104d1004e16080b100be1ce415d80130ef6041423a832d01020954435875100ea0aa409081c5013e0b9a058c2c10161029e1bc80a713a902f615c82f68163004c09780bd0e9a14dc05840bd802602f40a682bb145214dc3e280c306e60db4226805b040a085416b80e70df2071c2cf8784829b04bc05887c5155e082c13986f8825f07ec19e40bd825e02f40ca412f825e02f619682bb029e01cc06980c3017a0fd40a6854302a1053615d85ab0afa05320a8c2bb0a9e151c03082c7085207b403e815a829f06c40a6c97f065504be19a812f00f60c942a18073029a095423b80c3017a238c1fa80a90349053619a81310416030c37c80bd07ea033c06680a90b620394273413188ea0e2c2f88191038e033c47186e8825f0cb41b9858f03f6030c058c25503720e2a009c2c1002601240c4407d86a20bda009c01302d201f44f4874d14520b6c19682e501220ac4058409185ca1b4c31f8205102101f6009806d8a6e041a009c06d026204bc03e806d00260534041c32d01020a9c1728333012208ac50b83af01050536224836b04d501f6036807d0263150c201833a80fb01f419f807a80fb004c03684130b1e05dc141833f01020a9c199825f057214fc0c0401380da0adc009807b81020a9c16a833280270adc0a88081054e0ccc09a825f05720d34122801280db0eb41dc807d026201b41cf81691452053c17282b500f501b6098807d05e60ac403683390e9a1d9411c81f2826301f40a68130825f27a4097414d829a05a64f4874d0eca28a40b1414d9452053c172868b00f70cb40f3807b063d04c603e83ad0123015419682a705ca0ccc0f3835e80fb0244233807d0a8617dc083c4850df101f603e81070a6e0cb4045c08b0e99041e03e83490122117c0b7814f029a114421f8131020d053609a814d05c101f60488467066a0a64109807d0a621f120a4c0f901020a9c0b440918122150c45681d081230d041a482470122052422885370e9a093c3b24149865a163c09a814d0afa0ed40a48344848f024416d830f048d0d2610980a5025d0d16232849d0c0a298c4e04341867e0ee41968081054e0ccc133825f06a2285c1a0827b11aa0dc41c2830a868303544254299867e0a6209bc4bf026e10fa087c10f05ab285c133429987720cb404082a70666099c12f8a170b1e05dc13f88d505aa0a6219fc09101f10b5604082b70da60b541a285a0867b0864195433b85f20c1c4cc421384261b82175c2eb00e502964fb80a4867328dc0f9414f85b6053a079ca5500e500060798000866f1a74000413f827e00020b5c16b000100360068000835306a400041f583ea0002040c0810001015602a800086671084000402b805600020b0c16100010a7614e8000801f003c00043318cae0002125c24b0001079e0f3800085df0bbc000432f93020002196c45500010cae34b800086531934000405b80b60002193c52300010c9620e8000864715fc0004135826a00020b8c1710001059e0b3800086430fec000431f8b3a000218ec3b300010c4e2cb8000821f043c000431187560002185c3a700010c262ab8000860f0e6400041f783ee00020ffc1ff00010c16293800085f70d6c00042f986fa000217bc4f500010bce182800085d714a400042d585d60002160c5d700010ae61ac8000856714ac000408b81161d92048ca3701210a6e2a1826682d305a4133429585fa0a22148c2e5054e1b4c200863e83fb0b2c0ebc5cd0d1906ce0d986ba8247048c3cd414782da075c0a3806703f90a260eb816d00ce0bda135c29b087500f613f803c83571f141e4874c8123024437c40fd833606ac26680fc833f0de44ea410b81c2042c0cf423584b21d32105c1c7002e0b943a683150c7e014c10287c1077e0e2415c41b7836e0c520f9c0f9054e0c4a0ddc063062906e60dd8322835f07ac3b24185912607920bbc41302ed05e60e281b90109017613c805c81fb03f42d840b3857602a4274817905a9017602e80b282fb1fbc26f417b841623140eb414b8482052a0b9c1c905c6103402c804f144e02dc20d86c082bf08743a64159839209b41448119010a018c1f1895c82970f840d8807f05f1020e46a8260806b078c01a407f810601fa068c3bd0df101d61448074816709b4144832103ad01d61368084800301d400082550fad0276147849080ff0a3c0b9407580021f5c29b807f00be01d202ec1c50372017203fc0010fae01d43ba807f00021f5c07c818480ff23fc379407580ea1dd4060807e80eb0cd40ac80e30de6072403a875f013a1d1c1038227010a018c05987d5080e0c42059c0010fae178415e85f508fa09aa04ec0010fae0b44002831c80eb0cd40ac807480ff00041c587d6800b23e405980d7101d0006000877500be00043ba8005004e034203ac21d063d01761448084800b001406a805d0002) (q (ReplayFast.packedGroup 6 0xcd418a80870396018c133854305f216c4137808b081e139c055819b02fe208a045c00307ea14544ea80fd099d01ee00086e9052e01de0f5875480cb000c153808105ca03e418a805300c608a41dd825c80ab0b0402a801700aa00bc0398003037e000417282eb056a01940f1831a80ab0154034c02f04b1015603b805480af1be42d4874c80ab28a401b40518f3a27d4374403781f2015a017c2c10006000402a8515005e014401b879c80a3176c2a6825a805f01542d182b1005e01440f94055805e015400b89e90fc21d3451481630eca0bac0484055805e005c001800105ca01cc17582b501020c84179822b142e0a02017c003000201542c18515005e013c069815511220c0437c402f805e01542d182b1067e0b7c028812680ab00bc0348537061a01ea017c00300020cd404585830a2a00bc02a83f50b5e023c049874d08ea087c4cb4093841211ac273408f8126023c43d89070df1015600080550e79022e03480778a6e28a437c806d804a0b2a034c33f00af000403982b500250156000879d043e02bc3aa4051946e062a027c79d014a1ba201bc0030b060fd444885af00f2153c14984e48027020403982eb002500be00185150b0629540aa879d0e9a224415d8251058d003e01780de80030b04000804f001e00dc4c78234806f013c37c80370fc207f4001404b8152025a01bc04f00961be401b8211050a070a000c0170006012c0ea840d001e0acc172805901d2000403b404f84aa003a025ca29001f012c0078051081a030400b82b305ca01643a6804f016e0aec3c381f702c10146007804b00061be406080370fc2033c27d874d04b201162c183cf0c0d00de1f08271006e004418e849101e2121c24e80450355012e00780510096096402280f280a3012c028854d0be61734082404b8006030402580730a1e015a025c2f3006d011600182b3006e1acc138830905d9003e00780170006003c02285370e9a071c15982e500b2012c3b2830f0d160792025c80f11f202fc0f6812906ce08ba022c055001f003c03d8537008a0acc04082df0095011600780450a6e01ea022c00f000603e415982a70102011403486f9019e01b4058833b133204d412f82f704ce090c3bb83bb047e0d44031830b037202141c78385028205b44ec88570f8901b60018453019e1d943a68081054e03e419a806d011601cc28a887101ca026407c81bb04cd022e001808106420bcc1a8825f04ce215c21583bb0476018c3e28467061602141c7813680db000c22983b9019e1d34040806d00e61454072808b0133150c054882b019a139a045c3b904be09f4124406d80060204159832105e6097c1dd8249061609fc0a2406988ea21ac39b84fb0dc5003e186806d061a003a022c08105660be405e400f80060acc1538081061e1b4c0d182210c25000e1608003008a003a02dc2d912a501160b580590661003e04580ff04aa022c04c8003013e01a407f8231001e01cc28d8329025e0d8408d8045058607e44f38201136e1c1409984290af6077c32182c9114e108c1a8805b0bf1011607180cf0a6e01143304069811603fc02f8068813f022c07f80990006104c04f821b0a6e02041038302813f07ec0864099802a022c3bd800301320a72045c0030116086c19682df0ec20bbc18980a081170474001c2c1000501de05b80de801f06c42838241013e0f840b3800f0319000e001825504ed016e2a18332803f0d1c2f184ac80270bcc087400585ca09c415a81a903a6079c0c740038026000c002805b00ee007c29b808a81730e5c39c409f8362090416e401f803e022e3a6821d0ef5007e097811b011618f404f82c70592007c06381e1043a1cdc4e3848310d5027e31e87390242027c1318118811704bc08d804504f20c9403982e9065a022c28d8083059202fc06b81f9136e279c214864f0c86087405c836d06de0a3402e82f1058a221205cc081021210b4222818706d2261445381b306a2019c3d3404584f20112045c73d057623e440281f913ce007c0d38472810709e404085cd04da01d42f9811900c60a6a03bc05b08620aec165821d0dc9016e0098005025e000c0e781eb00ee0b940f9863d0a6e1d3416480bf03060db44bf805a80ef00140f5800300ee18f4082807b8272034203bc01303d604bc08d82a7010203e403d8237062a0be4183806304ba0a2c0c082f102f500160018013000a01dc0e4808301761ce41cb877a8107020c05d8739015e1d42041c279064a0fdc3bd80458542011203bc005063213ec2184045824204640a18045142e095c199400580060cb4009800500ee022c04180b901e5020e172832d01060a9c04081f30b020c9c10c836f055a098c1b640b9856a0cb40384077800a000c083863d0bb6041407c80b900f50016009800305b6001403b81d300e629543a68157022501de0098003000a074452a8051804a0412002c2db01820cd4153807b01ce048419d400380260dcc001812f023605340288077081a016419b814b00e6030c29b863d000a271c3a184170592035c06385d503c211e2002c00504a60b24119805a800b00143ad409f8ea21dc420b82c901ae031c3bf81e1100d01de31e843101fe0b2c37286e3000a0932028c37300a2056429b80c280a310c415d805105960b0a028c1a300ee09e421882bb01fe04bc08d837300a2) (ReplayFast.packedGroup 6 0x79c4a582f7042e1e3c12085bb098a0272016c0010e72257c00f40278012000c179808105560c8408f80310776037c12f816504c1007e160801f00e6009c01680030012017c05d802905c600ac008803306c6089c4a984c501c204a402685370d8100b60138073005a000400482eb05c600ac35c804d03ce0a8c3c784c50c9100b600080090ef6009c03982eb05c600ac4f486b903ce081c3c74027803e00bc02f8019800602ec03982eb003207640fb80110a6e1d3409182bb0a32263c47c803503e21f140308201082e0d8c07583db0d4224b4257864108a6005c09f807c80230024120807f005a1e3c00884c08033000c17580bb00e6009c29b81230e9a1b0428c898f057600640ff88f903de018410086a1125a190401a87c506c6005c002835108a60c8c17b4035801207241208445030e00d4092848e804f00242068059004e1e1a017c0010ef6000405c801e805b0024001824107c2103401d848d030e0402013c009009a103417d867c803f01cc010801e804b1e543aa8417057a11c2010c00905d60aac19082e3005602d41a6401f8582000c004800100e60bcc175808105560c8400e801f069a08940b885c10482008402c840d007607d408084c5025610e405d82a1094d00860018a1706be09841d7803c803f00240018081009a00b4140822c803b000402f801b87821dea00bc00d06fe229c0f8801b059d00360848009802e038c06882550006005c07180d10012003410089b713ce07e421481330e0a0e8c239873b03b60b24169842704ea1b8c43585e10905004e00189b7085219ac33282010266040c23981a101ae162c0a9400d8002005c051804901c60b0c004835d001a0904179808106420aac1758171142e004c2df822504c209e40f181e90edd0036004824105e60f8400683050b7a0bc416281e31529005e000801704aa026a00bc001002e14dc04d401780021b940048017019e203c3a8807500020b043bd81cd0552048200bc0010dca033c1608015800221a43bd400d84820bcc18283e1098206f4147829e8013000416080ff000600242878072801300042d18319002a033c004815d136614dc4078751000209e417985a302ba0204155812104be08f408d40098012168c052800c80130b04004400d85560072004c00101c61dea002c05b13a50006000801700420014000800d05ca0c5c0ea82c100121d32006c021008e0002004c805017e1f02000c00504b2002406880010192201453e400180420014000800901a20b043ce874d03d618f43b289ab00060cd418a81b705a6021c0da8a388013001412c82550006002428a8005001a153446585f3003e083c0f586e30006173416381f10a7a1cda00fc00100ed003601080c107150026010800504aa0bac03980c1056a073c0008315080e00342e282f503810016010801f0012009400280030a2a000401381ad027a011400188710ea9009e0278002804b0084004800514aa00da002c03700e6009c01782eb056a005c17280050e9a009416381ed12fe08aa017c07304e200ba01bc003058200dc028804a806f01cc00182af05e609c41758171006e005c1728081016a06a4203822b00d60a02004c01f007e00241608003000219743ce4009807e29540018001003e002416085150082013e3ce804586c6045a020c0510013008400f842d00e600dc004802105d601044c780dc803f000c010804f0b46007c022843310e21d6c02a80f3041a1f1202ac0810521012e00b874d010221c41488764808b000c160844500a2005c101874c803f000c0278021003e011452a80d10192075c16440458582000c52a8044803f000c02a82c1009e14542c1833501aa26cc37c890f0eca0c343a682bb0326012c02b85cb0bca1a6400f40578d1a000a02ac021009e000c1608051008b1be4067804480a3143c001404f804201cc0138271007e01440274005804e0bac002405180e60bac15a8071000609c40ea82b505ca0bac00b818500a606a42228027025a032c247813f13320f74284404f8f8a00be17582b5005d00fe039803f00420bac15a80410042009c02b802100e1010613880410d6500fe010803f00e5010600182ed0612067201fc2b505d609c4013802f0df2033c407876505b61acc036402f8bb622b42a183948013000c039802700021e7428c8003055e0bcc13882eb064205c404085bf03520d441f68407070600fc188822d05be0eec141822104c20024035402180d20b0402a802f0042010402780650082034c3a681af00060004084880f014e0144031849f0a2e0d8c08a83a080c7000c28a82bb07ea01e403086a107ae0d0c14980950c6e0552028c00307ea145403c833513aa133c274808d08460662027c00307ea14540c5847b13e6279c4fb891707ca13542e4819709be28844f1404180021e7439e804103ba232c40280890ea901060008065123201da010c055005e000c0008515066a0144031804f07ea01e401086f90dc215344f989e713ee088c059819f09bd00860018001007202943a681af0006029428a80410f8a0aec1fa8079101e26ac163802103de1384085811080a3000c28a818b08f601444fa89f3122e279c4fb83e511c61b842e4819702f9018e03d80630df2022c00085430261022e04581490dc5022e27c86f880c7000c1fa80f9054e020428a85a30002))) (q (ReplayFast.packedGroup 4 0x724009842909b204841b086550d3e04640ba80fb095e1dc431c88a90ed60384076840d00b2205c402400f8002001c002877b0542168c15280090006176c2c1851504aa0724090828711a2010c2d74007800200243bd82a108ea21ac3a8800704aa003c008c0d900b9003e00080090ef611d4435875104aa005413c81a3017e1ae4144806704ca05e2003c001031100161608009001e006402f800501ea001c05d800900420b8c05f80d5044e072410380c50251001600c805f001e001c00180bb015a01cc1758011007214dc00e874d02461f1415d851906c60b1c0f681ef03e224b42bb86410d3e005c002835108a604fc17b40078032017c007800700e602ec120801a803b002422280f680370c8411281708033000c00080090ef6003c056800700e60bac00c801d01ea00a4171842d020200ec3b5801b003e090411384c5040e1e3c04281a900a6101c4ae812900de036200fc001000600341b182d10ef62994255895313b60bfa00ec00100e602e400482ab024209540e4401b80120b8c15583110242014c42e40198002006a007c2c1003e02fc0078019003a02ec010c2750a6e203c3b2401d803200840394019801e017c00c801f00e60bac013400f80020024016801d0ef60a8400f807305d60b8c01582fd0d721204007803113ca) (q (ReplayFast.packedGroup 3 0x17c0068765043a201c3a6862d02e6076c09d8032801b000c00680090002001428a8705085a017c0e4820103f226dc4f384730746004c09982bf03b60d8c16484a1004a02fc2c2840d00b21494558812a801f0024000805f0392001407782790346036c00780110d81003e0048001000a03bc04182c9017e0172003c009000a080400384330f8a0aec47c880503f226dc4f3842901ae069c4044007801200a4003400b84f2019c125800a800f00040af800900060004002851501de017c0c3844503f2279c00983610875000616080010ef614dc00080050ef6001c007800300020034004851504aa08044f381f9136e) (ReplayFast.packedGroup 2 0x1608001000a1f9c100800301aa09544c78a2305921d3415f80090c5a008c42b40038102000402f8007001a09e40d1800f08ce0b1417888db0016000c09282cd0d81000e00280030e0a07e44db89e70852004c341801106ad0026014800880071454001401186c6000a006c0090006000400387050402))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  intro h3 h26 h28 h30 h33 h42 h44 h50 h58 h59 h60 h64 h84 h95 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z909,Z2051,Z3211⟩,⟨(R u71 Z321 71),(R u95 (R u71 Z1172 71) 95),(R u42 Z2348 42),Z3632⟩,⟨Z532,Z1536,(R (R Z2616 u59 59) u179 179),Z3964⟩,⟨(R u71 Z736 71),(R (R Z1843 u44 44) u164 164),Z2808,Z4084⟩⟩,⟨⟨(R u1 Z44 1),Z969,(R u42 Z2124 42),Z3305⟩,⟨(R u71 Z366 71),(R u84 Z1213 84),Z2385,Z3753⟩,⟨Z587,(R u95 Z1591 95),(R u84 Z2677 84),Z4004⟩,⟨Z771,(R u37 Z1873 37),Z2858,Z4116⟩⟩,⟨⟨Z156,Z1054,(R (R Z2220 u105 105) u123 123),Z3351⟩,⟨(R u26 Z443 26),(R u57 (R u26 Z1245 26) 57),Z2432,Z3902⟩,⟨Z626,(R u95 Z1636 95),(R (R Z2748 u113 113) u125 125),Z4040⟩,⟨Z791,(R u37 Z1910 37),Z2908,Z4142⟩⟩,⟨⟨Z285,Z1125,(R u101 Z2311 101),Z3472⟩,⟨Z493,Z1426,Z2483,Z3943⟩,⟨Z687,Z1765,Z2788,Z4060⟩,⟨(R u1 Z821 1),(R u37 (R u7 Z1973 7) 37),(R u57 Z3112 57),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z932,Z2055,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u7 Z336 7),Z1184,Z2359,Z3645⟩,⟨Z546,Z1546,(R (R Z2642 u113 113) u123 123),Z3969⟩,⟨(R u71 Z746 71),Z1852,Z2817,Z4094⟩⟩,⟨⟨(R u65 Z66 65),(R u84 Z1017 84),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R Z3312 u124 124)⟩,⟨(R u71 Z370 71),(R u84 Z1220 84),Z2394,Z3810⟩,⟨Z593,(R u95 Z1597 95),(R u84 Z2686 84),Z4009⟩,⟨Z775,(R u101 Z1889 101),Z2869,(R Z4120 u50 50)⟩⟩,⟨⟨Z178,(R Z1075 u69 69),Z2258,Z3384⟩,⟨(R u26 Z452 26),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2439,Z3914⟩,⟨Z632,(R u95 Z1642 95),Z2762,Z4045⟩,⟨Z797,(R u101 Z1933 101),(R u57 Z2923 57),(R Z4147 u50 50)⟩⟩,⟨⟨Z293,Z1129,(R u42 Z2330 42),Z3500⟩,⟨Z509,Z1447,Z2487,Z3948⟩,⟨Z697,(R (R Z1791 u3 3) u33 33),Z2793,Z4066⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1999 71) 101),(R u57 Z3123 57),(R u65 Z849 65)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u84 Z944 84),Z2059,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z341 7),Z1197,Z2371,Z3666⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u95 Z1582 95),(R (R Z2646 u113 113) u123 123),(R Z3974 u50 50)⟩,⟨Z758,Z1861,Z2834,Z4103⟩⟩,⟨⟨(R u65 Z70 65),(R u84 Z1021 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3319⟩,⟨(R u1 Z392 1),Z1224,Z2408,Z3823⟩,⟨Z597,(R u95 Z1604 95),Z2700,Z4013⟩,⟨Z779,(R u101 Z1895 101),(R (R Z2885 u64 64) u184 184),Z4124⟩⟩,⟨⟨(R u84 Z183 84),Z1089,(R (R Z2275 u106 106) u124 124),Z3390⟩,⟨(R u26 Z457 26),Z1341,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3926⟩,⟨(R Z647 u69 69),Z1712,Z2773,Z4050⟩,⟨Z801,(R u101 Z1938 101),(R u57 Z2927 57),Z4152⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1141 7),Z2339,Z3519⟩,⟨(R Z519 u3 3),(R (R Z1473 u31 31) u157 157),Z2586,Z3953⟩,⟨Z703,Z1817,Z2797,Z4071⟩,⟨(R u26 Z881 26),Z2025,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u26 Z881 26)⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z950 84),(R u57 (R u42 Z2070 42) 57),Z3298⟩,⟨(R u71 Z361 71),(R Z1205 u20 20),(R Z2380 u106 106),Z3742⟩,⟨Z580,(R u95 Z1586 95),(R u60 Z2655 60),Z3979⟩,⟨Z764,Z1867,Z2841,(R Z4108 u50 50)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1046 u5 5),Z2214,Z3324⟩,⟨(R u65 Z418 65),Z1228,Z2414,Z3866⟩,⟨Z605,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R u37 Z2716 37),Z4035⟩,⟨Z785,(R u101 Z1901 101),Z2899,Z4130⟩⟩,⟨⟨(R u84 Z187 84),Z1119,(R u37 Z2290 37),Z3443⟩,⟨Z467,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2472,Z3936⟩,⟨(R (R Z673 u30 30) u142 142),Z1750,Z2781,Z4055⟩,⟨Z811,Z1957,(R (R u122 (R (R Z2998 u90 90) u106 106) 122) u124 124),(R Z4157 u50 50)⟩⟩,⟨⟨(R u7 Z316 7),(R u95 (R u71 Z1163 71) 95),Z2343,Z3525⟩,⟨Z525,Z1529,Z2607,Z3958⟩,⟨(R u7 Z710 7),Z1831,Z2803,Z4075⟩,⟨Z897,Z2030,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z897⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z915 u90 90),Z2052,Z3225⟩,⟨(R u71 Z330 71),(R u71 Z1174 71),Z2349,Z3635⟩,⟨Z535,Z1540,(R (R Z2618 u59 59) u179 179),Z3965⟩,⟨(R u95 (R u71 Z739 71) 95),(R (R Z1844 u44 44) u164 164),Z2811,Z4088⟩⟩,⟨⟨(R u1 Z45 1),(R u84 Z997 84),(R u42 Z2135 42),Z3306⟩,⟨(R u71 Z367 71),(R u84 Z1215 84),Z2388,Z3754⟩,⟨Z588,(R u95 Z1592 95),(R u84 Z2680 84),Z4005⟩,⟨Z772,(R u37 Z1879 37),Z2859,Z4117⟩⟩,⟨⟨Z159,Z1056,(R (R Z2222 u105 105) u123 123),Z3353⟩,⟨(R u26 Z446 26),(R u57 Z1248 57),Z2434,Z3906⟩,⟨Z628,(R u95 Z1638 95),Z2753,Z4042⟩,⟨Z794,(R u37 Z1911 37),Z2909,Z4143⟩⟩,⟨⟨Z287,Z1126,(R u101 Z2317 101),Z3488⟩,⟨Z496,(R u84 Z1428 84),Z2484,Z3944⟩,⟨Z693,Z1773,Z2790,Z4061⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1974 7) 37),(R u57 Z3116 57),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z935,Z2056,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u7 Z337 7),Z1186,Z2365,Z3661⟩,⟨Z547,(R Z1551 u90 90),(R Z2643 u113 113),Z3970⟩,⟨(R u95 (R u71 Z748 71) 95),Z1855,Z2824,Z4096⟩⟩,⟨⟨(R u65 Z67 65),(R u84 Z1018 84),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R Z3313 u124 124)⟩,⟨Z386,(R u84 Z1221 84),Z2401,Z3816⟩,⟨Z594,(R u95 Z1598 95),(R u84 Z2689 84),Z4010⟩,⟨Z776,(R u101 Z1890 101),(R (R Z2880 u64 64) u184 184),(R Z4121 u50 50)⟩⟩,⟨⟨(R u84 Z179 84),Z1076,Z2267,Z3385⟩,⟨(R u42 Z453 42),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2444,Z3916⟩,⟨Z635,Z1658,Z2767,Z4046⟩,⟨Z798,(R u101 Z1934 101),(R u57 Z2924 57),Z4148⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1132 7),Z2332,Z3501⟩,⟨Z512,(R (R (R Z1469 u30 30) u31 31) u157 157),(R u57 Z2499 57),Z3949⟩,⟨Z699,Z1799,Z2794,Z4067⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 (R u71 Z2000 71) 101),(R u57 Z3124 57),(R (R Z859 u89 89) u113 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z945 84),Z2060,Z3292⟩,⟨(R u7 Z342 7),Z1198,Z2375,Z3668⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u95 Z1583 95),Z2647,Z3975⟩,⟨Z759,Z1862,Z2836,Z4104⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z1022 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3321⟩,⟨(R u1 Z398 1),(R u84 Z1225 84),Z2409,Z3824⟩,⟨Z598,(R u95 Z1605 95),(R u37 Z2703 37),Z4015⟩,⟨Z780,(R u101 Z1896 101),Z2886,Z4125⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1097 u30 30) u150 150),Z2276,Z3424⟩,⟨(R u42 Z458 42),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3928 u50 50)⟩,⟨(R Z649 u69 69),(R u42 Z1723 42),(R Z2776 u50 50),Z4052⟩,⟨Z802,(R u101 Z1939 101),(R u57 Z2928 57),(R Z4153 u50 50)⟩⟩,⟨⟨(R u7 Z306 7),(R u7 Z1145 7),(R u42 Z2340 42),Z3521⟩,⟨Z520,(R u95 Z1487 95),(R u122 Z2587 122),(R Z3954 u50 50)⟩,⟨Z704,Z1818,Z2798,Z4072⟩,⟨(R (R Z887 u20 20) u50 50),Z2026,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R (R Z887 u20 20) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u84 Z952 84),(R u57 (R u42 Z2074 42) 57),Z3299⟩,⟨(R u71 Z362 71),(R u84 Z1209 84),(R Z2381 u106 106),Z3745⟩,⟨Z581,(R u95 Z1588 95),(R u60 Z2664 60),Z4000⟩,⟨Z765,Z1868,Z2843,Z4110⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1050,(R (R Z2217 u105 105) u123 123),Z3325⟩,⟨(R u65 Z424 65),(R u57 (R u26 Z1239 26) 57),Z2415,Z3868⟩,⟨Z609,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u101 Z2729 101),Z4037⟩,⟨Z787,(R u101 (R Z1904 u69 69) 101),Z2901,Z4131⟩⟩,⟨⟨Z189,Z1121,(R u37 Z2291 37),Z3445⟩,⟨Z477,(R u95 Z1384 95),Z2473,Z3938⟩,⟨(R (R Z675 u30 30) u142 142),Z1754,Z2783,Z4057⟩,⟨(R u1 Z814 1),Z1958,(R u57 Z3106 57),Z4158⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u71 Z1167 71),Z2345,Z3545⟩,⟨Z526,Z1530,Z2610,Z3959⟩,⟨(R u7 Z714 7),(R (R Z1839 u44 44) u164 164),Z2804,Z4077⟩,⟨(R u84 Z902 84),Z2031,(R u122 Z3202 122),(R u84 Z902 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z917,Z2053,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u95 (R u71 Z1175 71) 95),Z2353,Z3641⟩,⟨Z538,Z1541,(R (R Z2619 u59 59) u179 179),Z3967⟩,⟨(R u71 Z742 71),Z1848,Z2813,Z4090⟩⟩,⟨⟨(R u65 Z63 65),(R u84 Z1000 84),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3310⟩,⟨(R u71 Z368 71),Z1217,Z2389,Z3756⟩,⟨Z591,(R u95 Z1594 95),(R u84 Z2683 84),Z4006⟩,⟨Z773,(R u37 Z1880 37),Z2862,Z4118⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),Z1058,Z2254,Z3359⟩,⟨(R u42 Z447 42),(R u57 Z1253 57),Z2435,Z3908⟩,⟨Z629,(R u95 Z1639 95),Z2755,Z4043⟩,⟨Z795,(R u37 Z1913 37),Z2910,Z4145⟩⟩,⟨⟨Z288,Z1127,(R (R Z2325 u105 105) u125 125),Z3491⟩,⟨Z499,(R u84 Z1437 84),Z2485,Z3945⟩,⟨Z695,(R (R Z1787 u3 3) u33 33),Z2791,Z4063⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1988 71) 101),(R u57 Z3117 57),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z938 u3 3) u20 20),Z2057,(R u95 Z3246 95)⟩,⟨(R u7 Z339 7),Z1191,Z2369,Z3663⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u95 Z1580 95),(R (R Z2644 u113 113) u123 123),Z3972⟩,⟨(R u71 Z749 71),Z1857,Z2829,Z4100⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z1019 84),Z2170,Z3317⟩,⟨Z387,Z1222,Z2404,Z3820⟩,⟨Z595,(R u95 Z1600 95),(R u84 Z2692 84),(R Z4011 u50 50)⟩,⟨Z777,(R u101 Z1891 101),(R (R Z2881 u64 64) u184 184),Z4122⟩⟩,⟨⟨(R u84 Z181 84),Z1080,(R (R Z2270 u106 106) u124 124),Z3386⟩,⟨(R u26 Z454 26),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2450,Z3919⟩,⟨Z637,(R u101 (R u65 Z1692 65) 101),Z2768,Z4048⟩,⟨Z799,(R u101 Z1935 101),(R u57 Z2925 57),Z4149⟩⟩,⟨⟨(R Z296 u69 69),(R u7 Z1135 7),(R u42 Z2335 42),Z3505⟩,⟨(R Z514 u3 3),(R (R (R Z1470 u30 30) u31 31) u157 157),(R u57 Z2503 57),Z3950⟩,⟨Z701,Z1813,Z2795,Z4068⟩,⟨Z864,Z2011,Z3158,Z864⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u84 Z947 84),Z2061,Z3293⟩,⟨(R u7 Z343 7),Z1202,(R Z2376 u106 106),Z3670⟩,⟨Z576,(R u95 Z1584 95),(R u60 Z2652 60),Z3976⟩,⟨Z761,Z1865,Z2837,Z4106⟩⟩,⟨⟨Z87,Z1023,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3322⟩,⟨(R u1 Z401 1),(R u84 Z1226 84),Z2411,Z3825⟩,⟨Z599,Z1606,(R u37 Z2706 37),Z4016⟩,⟨Z782,(R u101 Z1898 101),Z2887,Z4128⟩⟩,⟨⟨Z185,Z1105,(R u37 Z2278 37),Z3425⟩,⟨(R u42 (R u26 Z459 26) 42),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3930⟩,⟨(R Z651 u69 69),(R u42 Z1727 42),(R Z2778 u50 50),Z4053⟩,⟨Z803,(R u101 Z1940 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4154 u50 50)⟩⟩,⟨⟨(R u7 Z314 7),(R u7 Z1148 7),(R u42 Z2341 42),Z3522⟩,⟨Z522,(R (R Z1498 u89 89) u125 125),(R Z2590 u113 113),Z3955⟩,⟨Z705,Z1819,Z2799,(R Z4073 u50 50)⟩,⟨(R u84 Z891 84),Z2028,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u84 Z891 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z958,(R u57 Z2076 57),Z3300⟩,⟨(R u71 Z364 71),Z1210,Z2382,Z3746⟩,⟨Z585,(R u95 Z1589 95),Z2674,Z4001⟩,⟨Z768,Z1869,Z2850,Z4112⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1051,(R Z2218 u105 105),Z3327⟩,⟨(R (R Z436 u89 89) u105 105),(R u57 (R u26 Z1242 26) 57),Z2418,Z3896⟩,⟨(R Z621 u5 5),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u101 Z2736 101),Z4038⟩,⟨Z788,(R u37 Z1906 37),Z2906,Z4140⟩⟩,⟨⟨Z264,Z1123,(R Z2299 u173 173),Z3446⟩,⟨(R (R Z490 u90 90) u106 106),(R (R Z1391 u89 89) u123 123),Z2478,Z3939⟩,⟨(R (R Z678 u30 30) u142 142),(R Z1759 u106 106),Z2784,Z4058⟩,⟨(R u1 Z817 1),(R u37 (R u7 Z1962 7) 37),(R u57 Z3110 57),Z4160⟩⟩,⟨⟨(R u71 Z319 71),(R u95 (R u71 Z1169 71) 95),(R u42 Z2346 42),Z3548⟩,⟨Z529,Z1534,Z2613,Z3961⟩,⟨(R u7 Z716 7),(R (R Z1840 u44 44) u164 164),Z2806,Z4078⟩,⟨(R u84 Z903 84),Z2034,Z3204,(R u84 Z903 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z928,Z2054,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z334,Z1182,Z2358,Z3644⟩,⟨Z540,Z1542,(R (R Z2641 u113 113) u123 123),Z3968⟩,⟨(R u95 (R u71 Z745 71) 95),Z1851,Z2815,(R Z4092 u50 50)⟩⟩,⟨⟨(R u65 Z64 65),(R u84 Z1004 84),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R Z3311 u124 124)⟩,⟨(R u71 Z369 71),(R u84 Z1219 84),Z2392,Z3757⟩,⟨Z592,(R u95 Z1595 95),Z2685,Z4007⟩,⟨Z774,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2863,Z4119⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R Z1072 u69 69),Z2256,Z3382⟩,⟨(R u42 (R u26 Z450 26) 42),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2437,Z3910⟩,⟨Z631,(R u95 Z1641 95),Z2757,(R Z4044 u50 50)⟩,⟨Z796,(R u101 Z1932 101),Z2911,Z4146⟩⟩,⟨⟨Z290,Z1128,Z2329,Z3495⟩,⟨Z503,(R (R Z1443 u90 90) u124 124),Z2486,Z3947⟩,⟨Z696,(R (R Z1788 u3 3) u33 33),Z2792,Z4064⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1997 71) 101),(R u57 Z3118 57),(R u65 Z843 65)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z940 u3 3) u20 20),Z2058,(R u95 Z3257 95)⟩,⟨(R u7 Z340 7),Z1196,Z2370,Z3665⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u95 Z1581 95),(R Z2645 u123 123),Z3973⟩,⟨(R u95 (R u71 Z751 71) 95),Z1859,Z2833,Z4102⟩⟩,⟨⟨(R u65 Z69 65),(R u84 Z1020 84),Z2188,Z3318⟩,⟨(R u1 Z389 1),Z1223,Z2406,Z3821⟩,⟨Z596,(R u95 Z1603 95),(R Z2694 u124 124),Z4012⟩,⟨Z778,(R u101 Z1892 101),(R (R Z2884 u64 64) u184 184),Z4123⟩⟩,⟨⟨Z182,Z1083,(R (R Z2273 u106 106) u124 124),Z3388⟩,⟨(R u42 (R u26 Z456 26) 42),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3924⟩,⟨Z644,(R u101 (R u65 Z1698 65) 101),Z2769,Z4049⟩,⟨Z800,(R u101 Z1936 101),(R u57 Z2926 57),Z4151⟩⟩,⟨⟨(R Z298 u69 69),(R u7 Z1139 7),(R u42 Z2336 42),Z3506⟩,⟨(R Z515 u3 3),(R (R Z1472 u30 30) u157 157),(R u57 Z2506 57),Z3952⟩,⟨Z702,Z1814,Z2796,Z4069⟩,⟨(R u26 Z869 26),Z2022,Z3166,(R u26 Z869 26)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u84 Z948 84),(R u57 (R u42 Z2067 42) 57),Z3294⟩,⟨(R u7 Z344 7),(R Z1203 u20 20),(R Z2378 u106 106),Z3696⟩,⟨Z579,(R u95 Z1585 95),Z2653,Z3978⟩,⟨Z762,Z1866,Z2839,Z4107⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1028,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3323⟩,⟨(R u65 Z415 65),(R u84 Z1227 84),Z2412,Z3854⟩,⟨Z602,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R u37 Z2710 37),Z4034⟩,⟨Z783,(R u101 Z1899 101),Z2889,Z4129⟩⟩,⟨⟨(R u84 Z186 84),Z1118,(R u37 Z2285 37),Z3427⟩,⟨(R u42 (R u26 Z460 26) 42),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2463,Z3932⟩,⟨Z652,(R (R Z1735 u33 33) u50 50),Z2780,Z4054⟩,⟨Z804,(R u101 Z1941 101),(R u122 (R u121 Z2977 121) 122),(R Z4156 u50 50)⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z1161 71),(R u42 Z2342 42),Z3524⟩,⟨Z523,Z1528,Z2594,Z3956⟩,⟨(R u7 Z707 7),Z1822,Z2800,Z4074⟩,⟨(R u84 Z894 84),Z2029,(R (R (R Z3183 u30 30) u58 58) u190 190),(R u84 Z894 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z961,(R u57 Z2080 57),Z3304⟩,⟨(R u71 Z365 71),Z1212,Z2383,Z3752⟩,⟨Z586,(R u95 Z1590 95),Z2676,Z4002⟩,⟨Z770,Z1870,Z2856,Z4113⟩⟩,⟨⟨Z141,Z1053,(R (R Z2219 u105 105) u123 123),Z3328⟩,⟨Z440,(R u57 (R u26 Z1244 26) 57),Z2421,Z3898⟩,⟨(R Z625 u5 5),(R u95 Z1634 95),(R u101 Z2742 101),Z4039⟩,⟨Z790,(R u37 Z1907 37),Z2907,(R Z4141 u50 50)⟩⟩,⟨⟨Z284,Z1124,(R u101 Z2304 101),Z3469⟩,⟨(R (R Z491 u90 90) u106 106),(R u84 Z1425 84),Z2482,Z3941⟩,⟨Z683,(R Z1760 u106 106),Z2786,(R Z4059 u50 50)⟩,⟨(R u1 Z819 1),(R u37 (R u7 Z1971 7) 37),(R u57 Z3111 57),Z4161⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1171 71),(R u42 Z2347 42),Z3613⟩,⟨Z531,Z1535,(R (R Z2615 u59 59) u179 179),Z3963⟩,⟨(R u7 Z723 7),(R (R Z1842 u44 44) u164 164),Z2807,Z4080⟩,⟨(R u84 Z906 84),Z2049,(R Z3208 u125 125),(R u84 Z906 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
