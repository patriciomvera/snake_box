import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2425682 : Store4 := (node (node (node (node (node (lf 286725) (lf 4228243495) (lf 1843297) (lf 117659019165736)) (node (lf 1204243) (lf 68723570860061) (lf 7315693613) (lf 1204243)) (node (lf 120956816408716) (lf 360328107062231048) (lf 8523833451) (lf 120956816408716)) (node (lf 56628540137507) (lf 6510288983) (lf 3309867) (lf 56628540137507))) (node (node (lf 13221798021) (lf 11879702697) (lf 6778806307) (lf 138550948364346)) (node (lf 47830433718291) (lf 12819325111) (lf 1957999) (lf 47830433718291)) (node (lf 14966579351) (lf 5436448837) (lf 572024230804963390) (lf 14966579351)) (node (lf 26940786663461) (lf 6241869851) (lf 3195211) (lf 26940786663461))) (node (node (lf 110512261177481) (lf 1499191) (lf 531485236082262054) (lf 139654889193596)) (node (lf 1253401) (lf 12819308721) (lf 7382859856) (lf 1253401)) (node (lf 11476983971) (lf 1712209) (lf 3252619) (lf 11476983971)) (node (lf 8560118009301034123400) (lf 12839366271999406604316) (lf 3318163) (lf 8560118009301034123400))) (node (node (lf 11678236816) (lf 101717107875993) (lf 7449976939) (lf 11678236816)) (node (lf 120407194837147) (lf 112163609419908) (lf 2072805) (lf 120407194837147)) (node (lf 95119098552483) (lf 1522266157846519826) (lf 3326223) (lf 95119098552483)) (node (lf 59927477755949) (lf 69825498701911) (lf 100065759117336) (lf 59927477755949)))) (node (node (node (lf 1335429) (lf 11745452199) (lf 436900847076180000) (lf 1409068)) (node (lf 1812127763) (lf 68723570745373) (lf 68726792429645) (lf 1812127763)) (node (lf 2214846487) (lf 110514274869385) (lf 68727664902236) (lf 2214846487)) (node (lf 10847144912193109418018) (lf 5973401625) (lf 3211583) (lf 10847144912193109418018))) (node (node (lf 40133852209157) (lf 11879653521) (lf 1876069) (lf 1753174)) (node (lf 47832446984211) (lf 12819292335) (lf 7449927727) (lf 47832446984211)) (node (lf 53328528777233) (lf 7315497029) (lf 140754603065566) (lf 53328528777233)) (node (lf 22542538801160) (lf 14967087323) (lf 3342667) (lf 22542538801160))) (node (node (lf 9887797121271134789636) (lf 531458844581576742) (lf 130857454854310) (lf 9887797121271134789636)) (node (lf 2214797321) (lf 17181425848) (lf 7382630448) (lf 2214797321)) (node (lf 55528088969251) (lf 6510223433) (lf 3326211) (lf 55528088969251)) (node (lf 10994736881380318609451) (lf 123709890977949) (lf 3309923) (lf 10994736881380318609451))) (node (node (lf 5435957257) (lf 4501284810151336230954) (lf 16040960235) (lf 5435957257)) (node (lf 102815008776339) (lf 179226167279687) (lf 974935) (lf 102815008776339)) (node (lf 125905692598437) (lf 4353854988144777773126) (lf 3227927) (lf 125905692598437)) (node (lf 130303739125901) (lf 69825364451359) (lf 117657945423896) (lf 130303739125901)))) (node (node (node (lf 2483101701) (lf 3288719405) (lf 141302345474265) (lf 1490998)) (node (lf 204819) (lf 34638576148511) (lf 110016824868412175078228012) (lf 204819)) (node (lf 6375596059) (lf 745549) (lf 68726725247036) (lf 6375596059)) (node (lf 127005338443943) (lf 5973286937) (lf 3178821) (lf 127005338443943))) (node (node (lf 40134926016521) (lf 417827) (lf 59380406698020) (lf 2064508)) (node (lf 100615985504407) (lf 17114325151) (lf 13503584176538450182190) (lf 100615985504407)) (node (lf 10625756950164884652048) (lf 15906513101) (lf 140203706269886) (lf 10625756950164884652048)) (node (lf 101716705222823) (lf 1810525) (lf 3277139) (lf 101716705222823))) (node (node (lf 95118293049477) (lf 855785096552431766) (lf 128108608659657) (lf 95118293049477)) (node (lf 972878684850667656) (lf 1613893) (lf 974899) (lf 972878684850667656)) (node (lf 55528357437477) (lf 12396644407632368042000) (lf 3227913) (lf 55528357437477)) (node (lf 102815948431523) (lf 139103322218653) (lf 3244399) (lf 102815948431523))) (node (node (lf 2951695242168969035784) (lf 12752216234) (lf 7315742821) (lf 2951695242168969035784)) (node (lf 981886983952621714) (lf 14362935495) (lf 8523800631) (lf 981886983952621714)) (node (lf 1026913085091496068) (lf 122060287959238) (lf 3211553) (lf 1026913085091496068)) (node (lf 1062946280693907596) (lf 140202833862875) (lf 94568469331996) (lf 1062946280693907596)))) (node (node (node (lf 4630814725) (lf 3288670225) (lf 1153045214564909264) (lf 109963645616186)) (node (lf 237573) (lf 69823216672815) (lf 130307497500845) (lf 237573)) (node (lf 3468267126628559306774) (lf 1794253) (lf 69827243663423) (lf 3468267126628559306774)) (node (lf 819750800968704162) (lf 119311374549144) (lf 3342661) (lf 819750800968704162))) (node (node (lf 9740205152083120300036) (lf 3691405331) (lf 1892455) (lf 138552827412566)) (node (lf 118209782145171) (lf 140200551866527) (lf 7449976913) (lf 118209782145171)) (node (lf 6644080675) (lf 15906611405) (lf 141304291885280) (lf 6644080675)) (node (lf 6789194545579406164104) (lf 68725987057741) (lf 3342685) (lf 6789194545579406164104))) (node (node (lf 385041) (lf 855785096552431766) (lf 128108541542600) (lf 385041)) (node (lf 10404224882845128286226) (lf 1459221259950268420) (lf 811091) (lf 10404224882845128286226)) (node (lf 3020201989) (lf 114912656949392) (lf 3211535) (lf 3020201989)) (node (lf 1053944579064422562) (lf 1135030266232406172) (lf 3187075) (lf 1053944579064422562))) (node (node (lf 11879456905) (lf 4094124077) (lf 59930565189677) (lf 11879456905)) (node (lf 4093911069) (lf 40136939708425) (lf 8523849851) (lf 4093911069)) (node (lf 56627600613411) (lf 999917878962077846) (lf 3211559) (lf 56627600613411)) (node (lf 4228259887) (lf 140202699612319) (lf 100066832859176) (lf 4228259887))))) (node (node (node (node (lf 286739) (lf 7449468967) (lf 53332689952801) (lf 138549740404776)) (node (lf 188435) (lf 4094009373) (lf 8389501005) (lf 188435)) (node (lf 120956816408716) (lf 396356904081195016) (lf 8523833435) (lf 120956816408716)) (node (lf 56628540203047) (lf 53332287348761) (lf 3178801) (lf 56628540203047))) (node (node (lf 1122313) (lf 11879686313) (lf 7181492323) (lf 1638472)) (node (lf 30238650343447) (lf 12819325103) (lf 7449960551) (lf 30238650343447)) (node (lf 14966841503) (lf 6241787981) (lf 572024230268092478) (lf 14966841503)) (node (lf 26940786663433) (lf 6376087635) (lf 3244363) (lf 26940786663433))) (node (node (lf 110512261243017) (lf 34638307680279) (lf 531481387455791142) (lf 110512261243017)) (node (lf 2214797335) (lf 17248542897) (lf 7382859824) (lf 2214797335)) (node (lf 93469629776035) (lf 53331750395977) (lf 3260675) (lf 93469629776035)) (node (lf 8560118009301034107016) (lf 12839492372788972978204) (lf 3342687) (lf 8560118009301034107016))) (node (node (lf 1187857) (lf 12416524441) (lf 7449960547) (lf 1187857)) (node (lf 102814874558611) (lf 125358017388676) (lf 2064612) (lf 102814874558611)) (node (lf 125905424130211) (lf 1761367) (lf 3178773) (lf 125905424130211)) (node (lf 59927477723173) (lf 53332690001951) (lf 102264782405656) (lf 59927477723173)))) (node (node (node (lf 1335443) (lf 16040452267) (lf 436900847076114464) (lf 138550008840236)) (node (lf 5570224147) (lf 11658900734477227884572) (lf 68726792429613) (lf 5570224147)) (node (lf 4228128799) (lf 8560262142083443769540) (lf 68727664902204) (lf 4228128799)) (node (lf 100616656707747) (lf 6510288969) (lf 3277119) (lf 100616656707747))) (node (node (lf 40134925950981) (lf 797232803100295312) (lf 59930162520101) (lf 1835104)) (node (lf 47832447049751) (lf 12819292319) (lf 8523735087) (lf 47832447049751)) (node (lf 53328528744465) (lf 7315628109) (lf 140754603065534) (lf 53328528744465)) (node (lf 26391030841352) (lf 14832853147) (lf 3244369) (lf 26391030841352))) (node (node (lf 95117487743109) (lf 531458844581576726) (lf 127558852591782) (lf 95117487743109)) (node (lf 396334361072549896) (lf 17181425840) (lf 7248412720) (lf 396334361072549896)) (node (lf 3020202019) (lf 53331750363153) (lf 3350935) (lf 3020202019)) (node (lf 10994736881380318601250) (lf 139103053766813) (lf 3195245) (lf 10994736881380318601250))) (node (node (lf 3288604689) (lf 4501284810151336230938) (lf 16040943787) (lf 3288604689)) (node (lf 120409073868947) (lf 179227241021511) (lf 974903) (lf 120409073868947)) (node (lf 125905424130181) (lf 4353854988144777773078) (lf 3277079) (lf 125905424130181)) (node (lf 130304007577741) (lf 12913153249393756520478) (lf 126454038577176) (lf 130304007577741)))) (node (node (node (lf 4630585349) (lf 3288719401) (lf 1013431976714764496) (lf 117659958689846)) (node (lf 237587) (lf 69823216705591) (lf 130307900350637) (lf 237587)) (node (lf 4228112407) (lf 876621) (lf 16980484317) (lf 4228112407)) (node (lf 127005875314855) (lf 123709622509721) (lf 3195205) (lf 127005875314855))) (node (node (lf 40134926082057) (lf 417811) (lf 55531914428452) (lf 2080894)) (node (lf 118208171548823) (lf 105015911309487) (lf 140203773485287) (lf 118208171548823)) (node (lf 1335331) (lf 14027432077) (lf 17249067261) (lf 1335331)) (node (lf 97318121824393) (lf 68725987057755) (lf 3195229) (lf 97318121824393))) (node (node (lf 112711552966797) (lf 104465954168998) (lf 128108608659625) (lf 112711552966797)) (node (lf 118759605084296) (lf 55530505183301) (lf 1007715) (lf 118759605084296)) (node (lf 2751766533) (lf 123709085556937) (lf 3326217) (lf 2751766533)) (node (lf 129204227498147) (lf 139103053652125) (lf 3285391) (lf 129204227498147))) (node (node (lf 9731940489) (lf 12752216218) (lf 8389501035) (lf 9731940489)) (node (lf 1286173) (lf 15436677319) (lf 7986798679) (lf 1286173)) (node (lf 1026915284316102788) (lf 999917878962077846) (lf 3244321) (lf 1026915284316102788)) (node (lf 1062944631225090188) (lf 140202833862871) (lf 1277980) (lf 1062944631225090188)))) (node (node (node (lf 11074084997) (lf 11215841098488869093392) (lf 1153045214430691536) (lf 1523770)) (node (lf 1243008891927805956) (lf 69823216672799) (lf 139104127393965) (lf 1243008891927805956)) (node (lf 10671579287) (lf 1925339) (lf 69826438225983) (lf 10671579287)) (node (lf 1035923583082487970) (lf 1794139) (lf 3211591) (lf 1035923583082487970))) (node (node (lf 92918464454789) (lf 3959840803) (lf 61029808365639) (lf 138553498501216)) (node (lf 118209782210711) (lf 140200551833775) (lf 7449976881) (lf 118209782210711)) (node (lf 6644097059) (lf 14832738445) (lf 3162371) (lf 6644097059)) (node (lf 8560118009301034123428) (lf 53332555702301) (lf 3211615) (lf 8560118009301034123428))) (node (node (lf 148437157003280) (lf 104465886920854) (lf 128108541313192) (lf 148437157003280)) (node (lf 10404368998033204142098) (lf 125907840344261) (lf 811059) (lf 10404368998033204142098)) (node (lf 6778363941) (lf 6107619411) (lf 3244303) (lf 6778363941)) (node (lf 1417261) (lf 1826911) (lf 3219847) (lf 1417261))) (node (node (lf 14026940553) (lf 4094124061) (lf 68726792478765) (lf 14026940553)) (node (lf 6241624093) (lf 44535120453641) (lf 8389615723) (lf 6241624093)) (node (lf 30239724216359) (lf 122060220711062) (lf 3227943) (lf 30239724216359)) (node (lf 7449485359) (lf 140202699579551) (lf 102265856147496) (lf 7449485359))))) (node (node (node (node (lf 141839281831940) (lf 7449600047) (lf 53332555735073) (lf 100067101294636)) (node (lf 221203) (lf 8389107757) (lf 8389500973) (lf 221203)) (node (lf 14765236364) (lf 396360752573235208) (lf 8523833403) (lf 14765236364)) (node (lf 10846928735012546469922) (lf 5973401673) (lf 3326257) (lf 10846928735012546469922))) (node (node (lf 22541129293829) (lf 97318390276241) (lf 6913024035) (lf 117661166649416)) (node (lf 47830836387863) (lf 12819325087) (lf 8523735147) (lf 47830836387863)) (node (lf 53328528793629) (lf 7315529805) (lf 572022031244836926) (lf 53328528793629)) (node (lf 26940786647049) (lf 6376087579) (lf 3260747) (lf 26940786647049))) (node (node (lf 900803498022609028) (lf 30239992635415) (lf 531485236082032678) (lf 900803498022609028)) (node (lf 1677910025) (lf 12752191664) (lf 60480387940400) (lf 1677910025)) (node (lf 1351717) (lf 5436448841) (lf 3285391) (lf 1351717)) (node (lf 32438613270563) (lf 12839492374438441746460) (lf 3195235) (lf 32438613270563))) (node (node (lf 2214731785) (lf 101717040758936) (lf 8255299691) (lf 2214731785)) (node (lf 120407060603027) (lf 1630279) (lf 1040503) (lf 120407060603027)) (node (lf 125905692565667) (lf 47834326425623) (lf 3227925) (lf 125905692565667)) (node (lf 97318390292621) (lf 69825498701855) (lf 109961363914776) (lf 97318390292621)))) (node (node (node (lf 10872832132) (lf 16040452263) (lf 436900846807679008) (lf 102266795671606)) (node (lf 10403111059) (lf 1564735) (lf 59930162339885) (lf 10403111059)) (node (lf 6375612447) (lf 8560262138234951729288) (lf 68727664771132) (lf 6375612447)) (node (lf 127004935774371) (lf 53332287234073) (lf 3326271) (lf 127004935774371))) (node (node (lf 22541666230281) (lf 450611) (lf 59930162274341) (lf 1867876)) (node (lf 10256777031044749778962) (lf 17114325175) (lf 69826438324327) (lf 10256777031044749778962)) (node (lf 10625473221738958618640) (lf 14027432133) (lf 140754602934462) (lf 10625473221738958618640)) (node (lf 26391030824968) (lf 14967070875) (lf 3342673) (lf 26391030824968))) (node (node (lf 95118293082253) (lf 531454995955236886) (lf 1071984270166769830) (lf 95118293082253)) (node (lf 101165338640520) (lf 140750240546992) (lf 1007735) (lf 101165338640520)) (node (lf 6778298403) (lf 5436416017) (lf 3178761) (lf 6778298403)) (node (lf 102816082665643) (lf 139103322218701) (lf 3342701) (lf 102816082665643))) (node (node (lf 5436088337) (lf 4501275802401721630746) (lf 130857723322538) (lf 5436088337)) (node (lf 981871590655615122) (lf 179227241136199) (lf 8523800679) (lf 981871590655615122)) (node (lf 125905692565637) (lf 4353827965996922093590) (lf 3244315) (lf 125905692565637)) (node (lf 792728653582860428) (lf 12913288357382577635358) (lf 138548666662936) (lf 792728653582860428)))) (node (node (node (lf 303109) (lf 3288703017) (lf 1153045214564942040) (lf 126456051843126)) (node (lf 237593) (lf 69823216705583) (lf 139104127639725) (lf 237593)) (node (lf 6375596055) (lf 876635) (lf 140754468831452) (lf 6375596055)) (node (lf 127005875298467) (lf 119311441666201) (lf 3227973) (lf 127005875298467))) (node (node (lf 9740061028098951421956) (lf 3959873587) (lf 59380406452260) (lf 125358687682646)) (node (lf 118209782161559) (lf 140200551866551) (lf 140203773452463) (lf 118209782161559)) (node (lf 2617548835) (lf 14832738501) (lf 17249067233) (lf 2617548835)) (node (lf 97318121808009) (lf 53332555816989) (lf 3244381) (lf 97318121808009))) (node (node (lf 918820095555379332) (lf 104465954168982) (lf 128108608430249) (lf 918820095555379332)) (node (lf 1269787) (lf 55530236715013) (lf 1007699) (lf 1269787)) (node (lf 6778331173) (lf 123709085524113) (lf 3244301) (lf 6778331173)) (node (lf 129205167038635) (lf 1135030266232520908) (lf 3309935) (lf 129205167038635))) (node (node (lf 11879456909) (lf 104466155389082) (lf 7315742765) (lf 11879456909)) (node (lf 4093878299) (lf 15436792007) (lf 7986798647) (lf 4093878299)) (node (lf 1368103) (lf 122060287959190) (lf 3326241) (lf 1368103)) (node (lf 1062946280693858444) (lf 140202833862815) (lf 125354795368476) (lf 1062946280693858444)))) (node (node (node (lf 11074117765) (lf 97318524526761) (lf 6913040483) (lf 117660227125306)) (node (lf 1237015) (lf 11732412989545260630046) (lf 1135037413930598604) (lf 1237015)) (node (lf 12819095707) (lf 15705260236) (lf 572024230805094494) (lf 12819095707)) (node (lf 1035927981531652258) (lf 6376104027) (lf 3227975) (lf 1035927981531652258))) (node (node (lf 92919001391241) (lf 499749) (lf 61029808136231) (lf 139653278580836)) (node (lf 963857191877664914) (lf 140200551833759) (lf 7449747505) (lf 963857191877664914)) (node (lf 3615787041520735256611) (lf 15906480269) (lf 3195139) (lf 3615787041520735256611)) (node (lf 8560081976655523119240) (lf 68725987057693) (lf 3244383) (lf 8560081976655523119240))) (node (node (lf 1302673) (lf 12416639145) (lf 128108407095464) (lf 1302673)) (node (lf 87421711769747) (lf 125907571875973) (lf 679987) (lf 87421711769747)) (node (lf 6778298373) (lf 5839151123) (lf 3260687) (lf 6778298373)) (node (lf 59926403964965) (lf 53332690034775) (lf 85772107743256) (lf 59926403964965))) (node (node (lf 14027202705) (lf 8389107771) (lf 8389501029) (lf 14027202705)) (node (lf 10537353356) (lf 44535120437257) (lf 8389615707) (lf 10537353356)) (node (lf 56628003282983) (lf 1777753) (lf 3309863) (lf 56628003282983)) (node (lf 4228243499) (lf 1008928926708973726) (lf 109962437656616) (lf 4228243499))))) (node (node (node (node (lf 1204357) (lf 16040468655) (lf 436900847076180048) (lf 102266124582956)) (node (lf 679955) (lf 8389107741) (lf 7315497005) (lf 679955)) (node (lf 1302559) (lf 396360752573218824) (lf 2072701) (lf 1302559)) (node (lf 10847144907794660253730) (lf 48934106505241) (lf 3309885) (lf 10847144907794660253730))) (node (node (lf 22541666164741) (lf 11879686289) (lf 13060772241828668530722) (lf 138551887888456)) (node (lf 47832447000599) (lf 17114325179) (lf 8523735143) (lf 47832447000599)) (node (lf 53328528793625) (lf 6241755205) (lf 140203773386943) (lf 53328528793625)) (node (lf 26391030841380) (lf 4501428942933745877018) (lf 3293515) (lf 26391030841380))) (node (node (lf 1155085) (lf 34638307581975) (lf 130857454854342) (lf 1155085)) (node (lf 18143619768329) (lf 140750240546992) (lf 60480387940400) (lf 18143619768329)) (node (lf 2751766563) (lf 6510223437) (lf 3293443) (lf 2751766563)) (node (lf 10994736874783114616866) (lf 139103322218715) (lf 3228003) (lf 10994736874783114616866))) (node (node (lf 3288473609) (lf 1531963) (lf 7449960491) (lf 3288473609)) (node (lf 120409073885339) (lf 56630687899719) (lf 974951) (lf 120409073885339)) (node (lf 95119098552453) (lf 52232641372183) (lf 3211543) (lf 95119098552453)) (node (lf 130304007577771) (lf 69825364451415) (lf 1245208) (lf 130304007577771)))) (node (node (node (lf 73733) (lf 1450033) (lf 436899747296051232) (lf 109963377180726)) (node (lf 10335994003) (lf 34638576148527) (lf 68726792233005) (lf 10335994003)) (node (lf 2080595991) (lf 8560262142083443769480) (lf 563017030879117372) (lf 2080595991)) (node (lf 100617059377319) (lf 6510288921) (lf 3350935) (lf 100617059377319))) (node (node (lf 40133852274697) (lf 483379) (lf 59380406698052) (lf 1884262)) (node (lf 100615582834835) (lf 17114325167) (lf 69826438291503) (lf 100615582834835)) (node (lf 10625756950164884652056) (lf 14832771277) (lf 1153061708313116862) (lf 10625756950164884652056)) (node (lf 128104447402149) (lf 122060556427418) (lf 3227987) (lf 128104447402149))) (node (node (lf 112711552868493) (lf 105015642742935) (lf 130857387475110) (lf 112711552868493)) (node (lf 118759605084310) (lf 17181376688) (lf 974947) (lf 118759605084310)) (node (lf 3020234789) (lf 6510223377) (lf 3211529) (lf 3020234789)) (node (lf 129204361732267) (lf 123709890863261) (lf 3211631) (lf 129204361732267))) (node (node (lf 5436219409) (lf 104466155389082) (lf 1941613) (lf 5436219409)) (node (lf 981886983952629915) (lf 127008023060679) (lf 8523800663) (lf 981886983952629915)) (node (lf 1026915284316102818) (lf 4353854988144777674774) (lf 3178785) (lf 1026915284316102818)) (node (lf 1062946280693907620) (lf 123710025195735) (lf 139648178307096) (lf 1062946280693907620)))) (node (node (node (lf 565253) (lf 3288702993) (lf 1153045214564942032) (lf 138550679928886)) (node (lf 204805) (lf 69823216705567) (lf 139104127590573) (lf 204805)) (node (lf 6375858207) (lf 181426532859980) (lf 2089087) (lf 6375858207)) (node (lf 127005875364007) (lf 123709622395033) (lf 3293509) (lf 127005875364007))) (node (node (lf 9740205143287027277828) (lf 3691405347) (lf 1062977070777794724) (lf 126458199326806)) (node (lf 100615985488019) (lf 140200551866543) (lf 131407344877742) (lf 100615985488019)) (node (lf 2885984291) (lf 13758931085) (lf 17249050849) (lf 2885984291)) (node (lf 128105521160357) (lf 68725718605853) (lf 3277149) (lf 128105521160357))) (node (node (lf 253969) (lf 101167352037526) (lf 128108474212521) (lf 253969)) (node (lf 50031738707987) (lf 1459208065542299652) (lf 1007667) (lf 50031738707987)) (node (lf 55528088969221) (lf 123159329734856) (lf 3162383) (lf 55528088969221)) (node (lf 1053937981860438178) (lf 1135030266232520860) (lf 3252619) (lf 1053937981860438178))) (node (node (lf 14026940557) (lf 12550750362) (lf 68726792478821) (lf 14026940557)) (node (lf 6241361947) (lf 1646665) (lf 7986667575) (lf 6241361947)) (node (lf 30239321546787) (lf 118761685827734) (lf 3178789) (lf 30239321546787)) (node (lf 3288719399) (lf 140202699612375) (lf 138548935098396) (lf 3288719399)))) (node (node (node (lf 13221601413) (lf 11879702701) (lf 7181475939) (lf 125356808634426)) (node (lf 30238247673875) (lf 11732696719070832476190) (lf 1067481769849749676) (lf 30238247673875)) (node (lf 14966579355) (lf 1679437) (lf 572024230805094462) (lf 14966579355)) (node (lf 1384489) (lf 6241869907) (lf 3342663) (lf 1384489))) (node (node (lf 110511187435657) (lf 4026941476) (lf 531485236082262086) (lf 139653412798566)) (node (lf 963870386419859607) (lf 9371806279240076607646) (lf 7315529777) (lf 963870386419859607)) (node (lf 11208532131) (lf 8707854109071898083468) (lf 3227907) (lf 11208532131)) (node (lf 8560118005452542083208) (lf 68725718491165) (lf 3277151) (lf 8560118005452542083208))) (node (node (lf 1433745) (lf 12416639129) (lf 1925227) (lf 1433745)) (node (lf 102815008792731) (lf 125907840311429) (lf 549504032302579762) (lf 102815008792731)) (node (lf 88255274378863047984037892) (lf 6107586579) (lf 3293455) (lf 88255274378863047984037892)) (node (lf 59926672416805) (lf 69825498701915) (lf 92369177608216) (lf 59926672416805))) (node (node (lf 936845489248239752) (lf 68723570860077) (lf 7315693645) (lf 936845489248239752)) (node (lf 14765236378) (lf 396360752573235268) (lf 8389615675) (lf 14765236378)) (node (lf 56628540153895) (lf 53332287348809) (lf 3195179) (lf 56628540153895)) (node (lf 7449468971) (lf 1144037465621479582) (lf 1376296) (lf 7449468971))))))
set_option maxRecDepth 524288 in
private def p2425682 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1d1c10c85468ee3099402686ec8edf083c165476d85360a642ac476b89c2187a0a4c14908611da6094840e8e8f132c3a3834f0ab100460d3801103551d9e01981a88b0f10942214027800a161a00cc027003206b23b2c53d0af11d8e09587628adf042c0868520826315bc0984763805a08641a78070852f14141f282968e8f132c26183470e8d1d8628282950956147a3afc4a108911d7623f85a28eb707ac0824759894e13b428e475788e2107c2184755894a11c42614297852e14823a9c1a702ea11223a8c2cf05920aac35f47498e9214aa3a7c15108611d3628286768e97141439647498942130a3a3c4a50b4119de27786768e5b13b439647458a8e167417543af89ea05fc20e84428247047409183ae8e870f7c1f2865e8e8300cc0d6473f804e06a239ec3470cbd1cee1ed82e506e51ce62338737800a16040e3473580661a92399c033071a1a9235cc17b0d711c462df83ea81b715b406d46b982ee1b122edc56105d9176627882488baf12cc22345d38542097c16287110d7d172e111826305890e4637a831c87130e441c485e487230e141c885e88b930e3c1c585e48b8f039c0b742b5846208cc2a0426f856a09c201dc03b00fd087e10f822704dd156e1ef83e10b5215142ad85490b8b108426f426f8cd209bc03045c18a22142c1db83bf09f6168a2d9c22d049515de0ea831c80ab007c02a415f8db615042bb85a30912057a2c7c38b0d7115262c785488b1b163c2c645858b1e16122bac58f0ae9154e2c78552862f170418b405b8b82016a002c5c10009165e2e085968a87174c2a145a78bae169a1b0c5d706c115ee2eb857a8ad3175c2b445658bae15922cec5d70b39157e2ed855e8b43176c2d0453d8bb614f22d8c5db0b9516be2ed85b28b27176c2c945578bb2155a213c5c9084d169e2e384268abf171421343618b5e0d822adc5b106c10c5e2d3831680b7157c02d45578aae016a2a3c55b00b500162a380048a87150c00245498a920012322c4f50c891bc622986f08d5312543544687846a1a1a333c25d0ccd193e104864e83af082c0eb4731894e1b3620e84408b170bbc366455d8aba016a14ec58b05391cbe053824c8a7b14f4002472d894e147a395c3db0a611ca627f827d0a151c9e11682488a73100429c41b383660332392c4db086114ee002815f0a7617642bb472381c609ca390c09d02ea093238fc1d104e1050e0e981428a7f036c002853f0ad91c7627d84730a1102ee05d82548e37097c12a433b86720cec0f8467184c219c238cc0b506e51c5e05880ce8e2b0ec4336471389f21422388c0b104a91c3e15382708adf15bc02d470d80b604b42b7c5570bb215ba380c70103e11c2e0bf84a708890de617783788e13084c10c8707853e162e2c5805a8abb174c2ae4705869e0864264470384ca0b12380c46f0a111bfe116869e8dfb0a3416546fb854e0b2a37cc263059d1bde116864c8deb075413846f3851a09c2378c169086d19c612a8253016219c2377c28d0c7f128428f43a987520dc219ac4e50c7d0c2e19a832f06151bb615582a900c11bae0a786c6865b08a419646e9816a0342373c03d00fd0f6610783d78692132a18cc3d906320f5a372c4f90a190dd604e83db06e9075e23581d68dc707440a146e1808207021eec35b07ba0da236fc4f90a411b7602681048db7176429d80048b2b175c2ca46d983ee130a2a8c5d70aa11b5e27f86d5877a14322d4c5a9062d1b4e0aa81ac8da308b412646cf86960c12336c27d0cd91b36021830c8d97108c21286488d87008c36146c985de111a363c22d0d2d1b16051809f0c950dee1ed837a8d8705d40d546c1814e13dc125426f81be09ba35fc227043e01822c1c21b0b06016a2acc55900b51af620e843e8d77064c12946b98692103a35bc0b904ad168e2d183168d6b02d412a463f89ce18fa359c05302091ac610782c48b4b16dc2a2c3170a8a1692357c05303e91ab60bd828f04911aae26984308d4f09e435346a983aa07ca353c22f0ca51a961a483048d4702d412b46a185de1144225469f89ea05fc124469d88a606ea34dc4ef09f219da34cc17f034d05ce0bf81a882df0a84139400982de00240b94697850a08fa2c5c55d0ba6162a34ac47d0a15158e002809b0a7617642b1469381620182348c41d08611a3e1a784ca85eb0bd422a82f08d1b13e42854525860601a417f45238a4a1334291468b8a0a09a2344c4d109ae1482343c4f10526092a342c4d70a1919fe0e6867e8d07129c260468185de0dea2d0c5a1062d19fe15982708c0b183413c86048cfb0fcc296467b83a209da334c2a30cd119e60e682a304e119de1f085208ceb070409f81c28ce70a8412a4671831e0182337c193037d19b627f850c8cd70ab42954669854a0182333c221031e0702196c22100c10c3e20e843285c70c3c186832d05c519960b48457037915fe2ed857e8cc70a4c29046618952128c32fc05b062e15642ed85a08cbb114c224462582fe11021c4c3890c49196e237850a8cb3008c065465781be09ca32ac4f50882136c12645618b3e152e02d854b0ac1194e0a7823e8ca3056c11f464f82820672326c155047d192e002805b0a7a176c2ac4541800a14fe2a0853e8c93001418b853f0bae168a323c4ff0a15160e2ab85d90b0519160c184a90881190e1b584dd0495) (q (ReplayFast.packedGroup 6 0xab422886a105de1b240ca85d70e2a1c8c2e3826f001a0c7403e81d68e2b186c38a804690e71394319416d899e05b2438c4e10c4d21be08980ca90db05d4435c28d04a10b7e207839d07d905b60aa847d086101f624c816d05be10da03dc07b00fa0702434c0910a910c8e20483230819219e03484c88ed30d3c3b44865813a0942431c25d04a5218604880970a91217e173836890bb120c1df851090b713fc13e86948fe71fcc0c4485989aa1d6209ec421027906660a0819890af02741b74551806e15442a34817850e205a1b2c365088521560fb81a890a705540d4485181060932380c239013e09322ecc2350bb119ee3cc8669059107ce1a484c083e30744428867b03e607c410f8853020a0ec438048538e1e134c27c884d0c790dd61ba852083e319ec0e88851043e07c4427863090a3214438f46e3831a1b8a426c1f103da11bc0a2843083e705940f98493109921460268668909f126c24a831c909b126418e484b88fa10d2367c0310d9d176614985d89093026415a467b81ce19ea25cc50307be147425c8406908f09fc2854845845e0a14136823f03ba142a421c521040a1472420c0330c1d20fe0738272907b0ee4288483b82a6051c2a046e382c21b8a3afc1750ebd20e601687dc905f00bc1c686ce8c8713dc32147a189ee1e823f2c4f50fc9046e12e811a8f8f097441746d78a061f1a022c25d00890a0614086d6866f084c3dd420d88a2083202ac33700a920de08280ff00a2038c00648358282066a419c1d504ed1e9617387a506d920c60c9866682e308a40b8479187c20f7c3c8482f85921e64376466788a6112a0c7c28d0e990116333818f0442011400d81ba808b017c0228666905b1bb405d806090570a8412942b3831e0acc1294255811a0952414c3d30a290d2e1a5840c904f0d2c183482585a60b54324482389f21472410c48102b61a423bdc77b06d9182e13e82790c1502f6242868c811b023405e411b85420954129818f058a08a4030811b02dd207e27c872c903b0a4c3a5481b88fa1a42398c4f10eda15641f28520837f13b439840b78dda018405b825482e301040e140bd823602f2003c007001605c203cc1bb00f206fa40cc0950bcd205e27c86d4902b05ac0b1800c889b1154177844c9027053c2fc4811845a08fa407c4fb08ee142a245c48b050a056c3e6480d845a0a0c328480b8326095a404c1750371201e1a4840683fb107c0fe4805894e1102401c263100308a411086ed00c2096605882588fff08a416247fd877a0a1c23e85108fab0edc3ea47cb850e08fc049809909ae08c434285410a160edc1df87ca8ff71a5c26b850a8ff303e407d840e876b0ed41ef84068db7128433545918db6164416b47f78902181a337c2610cdd1fd60fc840f081201bc08b85468fe715ec2a347f183f607dc22047ef860e0c041c282ec8fdb05342a042e182aa10d2106c6a1041a1b2200fc01f066e0b823f5c06700d2132a3f4c2ad05911f9e034806508191f9634f817f09b611023f1c4fb08f6142a3f0c22d0d811f7e05380cb02161b023eec12b01951f6e0bd81770c950e1e27a80a7070e0b9c12684dd06d91f66278844b02ea1c9a3ebc3b30fab13f428647d38a1a142c19587d18766168a217c4d3085d1f3e2ac80910a791f36392823e8f3f11f43cf47cb88ee168a3e4c155034d1f1e1f384ef094e14723e2c47309f6142a3e1c4ab094a197a3e0c3490d051efe0ba84448f7b00c41a687b88f7712a426447b985ce0c1235ec4ed094e1af23dbc3b10a191ed626985088f670d2420647b18e5a134c21f47ab8a021eaa3d7c1550c3d1d76238875c8f5b129c39685230a021d0a3d5c5030cbd1ea616982fe8f4f02741b947a589b210fa3d1c5030a391cf61a7873c8f43029c1c186c109ba0daa3cfc1550d211e761a484c88f3713543c2479984520b3a3cbc2150e81150e12682490a86044c2b580ac8f2b14f43c9c59b05d11e46174878f8b3a168a3c6c441087e05f42b082e88f03135c28f469384be1bb41298255032e1a4a23cc4790f0102961ad835d0c91028605280a10c951e2e0a882150d311e2611b82390a791e1e16b85930a9d1e1627783e10a39083610681988f071214285446388c6137a330c4cb09860d3c1a38660851f0a441478546808f011c30d4781883e1d3a023c0470bcd1dfe08481150811171611d85c48efb080c0fd81a68d5b08d435646b3846a028c359477b89b2110a0fec5a308421502023c0470ef609f411784ff0d4e08fc336850b0122025c0a3832b000a15042c085a3074209b413581fd038d1dee13e84ff08e6142a3bcc2930a3d1dde09380a301950c0e01983028eeb129428f4773858a02ec35f45a58b4a0f023b8c4830a11031606281a8829310840a44047808e17fa35cc2490d72092a3b1c1ad026a06aa3adc1890355011e02386308d670a441254497855a094a072c2ad04a90376250846c808f186c2f380470a2a08bc3538609092e18b40aa823f04f617cc3ad810505961dc416740478c3614cc31984e50d4e18243b087730a6e18ac14b84e10122025c04a86b30be6041407f804700a201343b185470a8204cc0b8800d01ca037418e86bf00c2073c0f746b3812a1acc2f947738c6613943b086a70c1211bc24b849b092a18b418e8155073610c40488097084214dc2a0862b052e) (ReplayFast.packedGroup 6 0x10e625382e70f7e10e2377c16d0ef11b9e13086ba8d331bbc129455182fe08b40b6824d0dfe044c34c885303f2019c2a841f184521b9a005c00b03a207c43c0462f8cd20b122e0c6c70b820564049888c8b0f0ba42c343a184f213fc285866d108a0e84444443985ce129c3d2809d10d61ec2105c43904150026004862e81bb10e406e475f8ebe18ba35dc6bb0c5d20c6418862e8bd710e42f5466f8cde18ba0a0c43902811c5638a862e8b8f10e42e3465d8cba18ba2c5c58b0c5d19ae335862e85eb0bd4317437986f218ba340c6810c5d1b8e371862e889b113431746678cce18ba3ecc7d90c5d1b26364862e841b083431746938d2618ba3a9c7530c5d1bc6378862e8d3b1a7431746a18d4218ba0cbc1970c5d06460c8862e831b063431742ef85de18ba25ac4b50c5d12ce259862e8327064c317445388a618ba22ac4550c5d1146228862e8c9f10e4327419d88720672227c44f0c5d1126224862e8897112c3174447888e18ba22cc43908b10bce21c82f288b710e422d48b785960b24111826486670ccc1ac48b5834e019c0d448b3806605ca330c5090cc121ee095887a916302442a048af84c619ea3c1c4ff0f0502f614280bc8e4b010c37441358a0a04d2361c25f058a083c35f80b1019a1b0c12841ff8a0a07fa328c65102b61c9244ac2a104e1125e1a7821909950dfe1a483b506fe0f841dd840d092e04943e18895099122b60218263038522ae0c387268dd30e5437448a9859e0b24113866883af08bc0eb46578cd219e432b488f8cd2195a0c5c18b111d21e6117826c8e1f05b443c450989fa0ecc28441118532044200dc01b00fd198e282866288d71c3c153846b0a5d1e0e13f87828e4b120439248a7825600b4207806f03591fee142814f090a1fea42cc39f09bd1ce622b88588e6f05b4117850509bd1a2e10982190ab9119e1de8288815b09341248113015907fe0ff80150d1609ac28f8467026e021439b413583fe005414986870bb21a2c28f8083026a1ce2452c4b7047d228e0ba87268013002409f82f49143062416b85970af9202e277880a913f12a40be8444913b00c444dc21903551de628287788fbb053c0d345e989fe137a220c02f0fb903760ba85e901ba110244cc2190426197a144c485051214422d5c5950b55221e1f0836e89471f8c28883b90b450a56251888684d308bc0ad8279047d07fe14a826903fe147a25dc4bb0d31225e1b5836901561d1211dc2150475225628e852303f21eaa449c1150b6513a627482e7088521be085886e810f021c26f489188fa18b21bdc37b0f65223e0b181ba8fdb168c27e87d28f6b05743f6413b827604d421846578cae018231dc7b5086117de1a084c0896f08b4117860c83c7130c0f181a6841711ac10584b6847705440d341c98bee0f3c31d413d839204f20e2c23b038a1a2a446c541056a052c34b488b8492092c0c181810d891e861f087a09113123c23d85a8910f108c21f475f89e21d7a442c35b06d521b6253843e8adf00ac43642e3821215bc26b824a822312ac0bd82e2821f0444087868904951b3627a86cc908b13fc422430d89ea0c322c5c4550b15220e19783310a290dd60b68374905313b441447b189da1ec23d2c4f30f4920de0f88836808f067c023458b872a162a339c25f0ce516ce0b685b28e4f05b4393419984120662440c4c309920c941a847638f12092a3adc7630eb521fe01981aa8ebf17643af851e90fb080422045ad8aa616b243dc7e7019521e615a836109bd21de24a81d503dd21d628183df0a4120d6193883490e70e3c2f3486d80621f6a3d8c4a70f61218e0ad881086ff0f841bf880686eb0dd42d9478184e21e0413b485985ba10da414c4a710511e9e3e187ab0a3d1e0608e80ec899b05dc26646cd82fe111432a82e50f4d0c360bf86cc85c71e04124402185c600841864857802200da424c01705b120d619584348e7701ac39d451989be146422048298882134c3ac480b90b20daa30ac2e70c2919be22988150cdd185642b86149007159404d47e982260daa3cbc7e703550cd604983348e7701bc206473586ba020c1b646b18a0a147a30ac36909aa1364290886d088517ae13882530bd3082441a419b83aa11b20a0c19b04b60504138419b84b609c4104819a899b020c2b1449782520d2a19ac83b109208fa0b6c4970b8e139c275861502da17ac05a85e90669125e2758611092e21cc0b684cd03260ab412e8251016a179a266c497099a21cc0b685df016a17a6156871a892f133443984e902da17a430082610326125a266c4eb0c221cd443982ad04be133405a825102ea033401186b103551cd60b685e68e47097c26747158326200a339c0b50ce502ce06780d3016600f4030467d807e0182335c26110150bd622782f5089105b6273816d0c5d133e29987e882db13ac0b68873099e184231bc63104fa186a2ebc09d0e75171e27384e90c6d133e0c982ad10c505b62ff816d10e613ac29a84cd0cfa0ab430844cd89d218a2137c14f0f2d075e13e823e82db21cc315816d012a17ca0cac4e10c5905b6273862f09d6184426781950c5a05540b684310c6211bc2998515105219ac1e584b306390656273862f09d618441c784e90c520304266842909c218c40ca862300660d2439a8307012e0bb42cd859305b20ca41dc8508832b))) (q (q (ReplayFast.packedGroup 6 0x3462828784815f002416180e50802115c1a081af0c5218b406882c3028a002413086911036120431886090ba6058430d800d0e4602bc319818f04a1034613080090586039422b834101a202bc006816102c50d060b381638c5a208430440e5858606bc00480e506820b0c0048163001903960048261015e0944072828d054218cc3a5861a82c7058c22c434182d61162195c0af04c20332068c043072e0342161c2c30f8d0c9e273877a85d700f440442c384c20b0c16286ed007a06e412780cc858708a4161867084af00f400ec6ed0589002613081930e2a002400e81b88013002400ec03d0d25002630a81450326098437386a3051a0ab400e816100121284337816d065618cc28f86ab0a0a1fda00ec19304c21a8c37382ad02da095c057828d0d26185438a866f001a00740b3803b06820bac25084c1064e0cae31e86b10c3d0c9e0b686330902147c282860685d7064c17a418d831a112a121c44b06f205d410fc09d0cd504a613e85ec814b20ec2a3405b80da1c342044055819218c417580c109d60e0402d829307c2208c40b80a5048617cc30d806d076220dc30486c7050a0152052c81709d60f8441184f9045a016c149812907620ee41d985f30c3620dc304821f0d8e0a140ac814b0fc60edc05283ae85d713ac1c0805b05360f841938823102e179c053887b05d60dac094835b07721f0a121c29905360f84121870d07ba0c8c3e1432789d60e0406483e10bda029c335836b06de05d426a82e50f0a128421e844e85d70f84053887b06de090e1f0824305320a6c3a28327087a0d92094c05b05320a6c1f0838109d61c4c204806d080e11843868343014e221432f40c9870213ac06482eb00b60a6414d8293051a0f841b1837f00c61cec1a784c9081a132c250812906560da42f185dd04e2223c10482f486570cac2ff436984c60da416285cb09c2192c2f884810be90da62e5860709021daa036c06d08110cae275838101920bac283805b05320a6c1f0837f0e7e08641a782470992101c265836b08c20cac1ad85450b6e0da21bfc3e106fe1d1427b83dd0f3612943e1873d0646101c1dd870c86ff0f841bf874e86d3101c2068129078503261f080a709d60e041b7805b05d60dac26a878505320a6c43d874506b61ecc064877c84871374121836a86cb0d94126432787c21364193836886cb0d9428c432789a610ec3c242eb80b60f841c0880b048e20a202dc7a107c20e0427586430cee148c34480ab01521354281850104920da4101843d0e7a101c175855700b613dc3d5854d0afa0c9c183856f006a00040c342eb87c213ac1c086770a06148c280864301561a24124820309aa0da421e873d080e103434d82eb0fce04a418383270a8a16dc1e1406d80da101a175c05707c20e0433b873b09aa140c28083690e7a0bac203859b0b420cac265477d8692201c3e18327060d1d3e38687b28e7f0f843cb873b87c21cea388c25d0d751b4629b87c68d5f1514388466f84ba064c4154587814e028c2a386c50b3a161a0abc1570e7d19ae0b686d08caf00b444d41e189920784260464b865a08a406f87be804b086401281ac8c2b19ac057866e8bab121426142a5854a0b2a2d5c3c7079a0c7220cc415065e10622cbc38507c2185223cc78b042a054424084270996130c0d6877d08f210d41a48347002612c416b85970ba9164e10a81510902109c08884cb035a1d3c21a8349068e0d3c00984d305ae164c39844278902054410a81ad086a132c3f5801305fa16aa119c2f1088d06f617783a8833722443894101808206f2043c16d0f6a10ac119808680ab05b40a284f9094a129c25086e50d1a1a542378483090a2244304819b0bfe114c3788863089218440ba822d05f2092414d861b0202088c3e181f500c6195c02a419b82da051427c8153028e0ad41ce8521051a0ec4080861b008e0a4c36186108203066c08042b582da168c15a83b7862e1924213808682030ec41cd83b7063a17cc08086ae86db16542d140398f0e00e21aec1d3092a07ba014c2e706921ee41b6836f00520d741f1864a8d6f20c40c986b705e1218e0c9865c90bf14dc28a47f58692129c3e081e10991091626d824508851f46254821109911c661c987188ebf0d5420c441b872e106a392c4f1026913d627a888a8c2b13b430a443989da10e227bc4f7112d13be085870c85c7042c17143af89e60eba088c4f10221043e278810e888313bc443438d871a1102331c4ed10d918ae27886628803097c39243d588020f521abc40106ad0ffe20083fe87fb10041fe431988020c6220cc4190c55104e209862a882f105c3154415882a18aa20dc41b0c550fbe1f7862a87930f2431543c7878e18aa1c9c3930c550e5e1cb862a86ab0d5431543f587ea18aa1f8c3f10c550fce1f9862a879f0f3c31543cd879a18aa1a9c3530c550f461e8862a8823104431545358a6a18aa29bc5370c55112e177844a87070e0c053836e875f0e1442f430f8fea0ee43e842f985261d7a0b9c30f02e60be41d7485382aa1f2a112c47d0c750876112821d00c116ae19082d70b560d42423c4ff108d17a611a85e8843f0a144314101843e1afc0f280df02011b6614c84ab0db21c9a3b2c5d90d0e061c04f87648fbb08bc13d823e8f7f19a413942538f0205d41294781842a1f723bcc09d0b65) (ReplayFast.packedGroup 6 0x13ac05280c101b205140d3868b0ad60684041c0830159068608980a903490366304842b084e0b0c21287e502fe195408984eb088a029406081a10152069406c81a6834b07e410c8547065615020d0c19f0342083c0fc82190a96167c17482f70692116c260846f03ea007c21b40d98586108c26987e502fe195408984eb088a0c3405280c101b202a40d081f9043206942a584330b3e1734174834909820944248443384fa0b643848211113106863ce84c905d20d3c2cf855306f103660a982c30846109426c84d309b61f940bf8655022613ac222830d014a030441d853d0ada159c0d080ad04fa0b6414383670d9603641d983a688570b0c211842509a6136c0bf87e5061a13ac05280c1047e08e4195883b0a7a1f4c2758239047e194c0d0c4eb085607e40d0442f851a1dba215c79d0356130c2648069064a0de424885b10a9d109e186862c814b179c052817f014e1952052c5e702fe195c27584270e02195443f88b30146084c052442782fe195c27587010586111432a8425084e0ba405182130ac1109e43f80110f290f8e11c8562843708e42a141c5883a129c27886bd0c8a084417481c50b3e16742c2875d0982130c1a7821a82330d241f183490d9e086408c84ca883f086438644138a9e00dc2ac88550da50f8e2ed854b0f5216a21ccc355073102be05786ba87c31edc02341fb899607ec260416988ae05a445643d9894e0d241a7834704220f6441485230a3a05f426984d50a021eac21f85a106fe1e4a1ecc4a706920d3c1a383e107ca1e3421187430f22227a08cc2ed0bb6166c01882510b41043e1f2829b0efe043c171811883930f240e4416582ca18221e6c1690c110f1633a819c874b21042fc41c9863a0f340e4438790c6064c34c437f87c61fa21b6c10d0212190a01fc0b504be1c6c374803f0dd90d6e1d984b90a110b661dc877080cf0d242d0865f0b360bb4292830500ce004c16c826885fb10940bc880483071d44304402985ce20bc2798387014e06040c1802885b311f41eb42d58c12088c16742a584ba133c319426986da0b6211dc37f0b4107860f0840e84230f7c3d141e1873a10320adc20510f90546100818481a3128c285888d09ae056411f40c9842e1a3a037c4a701a100be017860900de1384316815b09020544064819f0f8e18440f086d904d210d4218861b002e108433d82630bce024429e85910af20c840c384cb0e4e085c3b641e189c218b430484810c6609a430d82a706b5032630484e10c5a17fc0648633042a120423c86110db6130a064c62d0c1208542408593084e08ec369814905c2130c06484ca82a31384410862c80df138431688210a6618cc29b84810c4601bc2ff821502a2164c11d81490986132c0d68435019312ac1a38013114101be22a85330c6614dc240815b082609a421882d10c36108408d8611002e032436c86290d92112c2c584a102ea179c26084c30cd601bc36241c5894e0ba42cf859d038a1a0c261806f068e152c14d87ac838b11d424387910f46168a0cac62900aa1842017c609005e13842ff862d02a20bdc10a84811042117436984130ea6128417e84c4805f05b40ca861100121b4412e84cf0bce0e2c3198349038a19440f0823f012e052c43085990236186c3b082970f9e085c01788270996121c42441e1845e046c30d41c584f21fd4337861a832b03cc0e285330a6e18cc0ca8349071605b40ad84810eae104c21886ab0db2132c16982d50842085c39887430a7a14843d9809109dd0716270862d038a09a430d41c583c20f2c1e9831d07a2071413185e7045a056c240843109a60f640ad8091012e0a94210843305a60842152c15b0122025c22f82a50c9220942468434854b024404b83110423117c0b682a508d60b2c319828d0ab614820f0c1c504c6179c283851509c211bc316815b04d21f3430d809708261a44218864b01220b4c26984d90842107c2a0853d104a16d42e883a506920784265821704221cc425843a581e60b2c1e2810501fe19a406a8077074e0f6c20b41c58cf6186c27082690c5902262828279045a05b4343826b038a148414b823f01120e940ac853e8827056c21a42f98a0a0be2204c34d0995100611e83fd812218ec21883b903f90a9632582a50df60ffa1b4c4a706d10f7625384eb0e5a135c3d8824b0bae148a1b4c17f06d10eee275870a86df049c14d836e81a70e5c069411f875a047c1fe42618a7a0982043c4f90d1a11dc244823f0dca021c21588590b450ebe23e842f0a150dfe2328462827b08b43358727022615642a3857f0a7a1ed409e437990ae06aa1b7c0a3021e0f9408c436b8ef203321b4c82907b61b321b2c4c103f6160a1adc2cb041e1d221a1c3db075d0d0639281d6866b13ec27e85a28657003c00a81a8847308e442841b5898606d4260432987b6104a0d0c567043206842ac80ad01560932161c4eb0c4909863b686b884b3147428f829b07d5095e33e86e883ff07fc0eb40af83261154057425186520c94183423388ba08ca0dac06f0b0506be143885d050e1f5419a87c50b45063622a818c831f02443ed416382fe19aa09fc1a10985022e04580a706c102be12e82ab0dda0cb43704009858600240da826104ad0026057813f00120cac0064009858600240b58340827f0b0c130813f100219d2072c2ab04b1)) (q (ReplayFast.packedGroup 6 0x17ca15fc517057d0ffe28b83fe8a4714c431945198a5218ca281c52d0c651406295863289e314bc31943f587ea18ca25ac5350c6512ce259863287f30fe431942b7856e18ca15cc2b90c650ac61588632855f0abc31942bb857618ca15ec2bd0c650fde1fb863287f70fec319449f896a18ca153c2a70c650ab6156863287b3149c31941cb8a6618ca068c28501a104c624f8130838f072c0e3436d89da0f6212cc4f104b105861c28438828705840a142fd82160db201cc4ed05f9004e009803889a313e428f424589a20912057c25d015d13f61cb875e808b002402240e584be03920b5c16b0e710cce03b8332814b05b405244fb8e5618ca1f8c3f10c65087604c80930c9107fe117827d02da07fa02ec05d043a012c0b381f488db163c311432583aa11b2190c321064a10d2215c42b0be513de111826308bd13ce41f85f2820b04142f940ff81fe17ca0ccc19908d90f2e1e585f2839307242f944dd89f21e121a0c22d04fa0d020cbc19708910a3e1f7828e814f18a4053861081670e4c0594221896e204c11f410f84c6088416240d98992175426e405b821e036402d851b0dfd072607981c889bb0d2431344af8dd617fa02dc05b108612bc269815b0a45136e3fd85fe862f0c5c2c042e382da094417187b2899f056c08b81b4898b120c41e402f805e1942062c14702ee031433544bb8ba2151c258870488bf0b141468669007a0daa141c2230df100be141802f0be5007611181710039104e29e841284ab117c12a442b88561bb423b43a1868a13221c8c61b02aa1f720c4c213031107e611182c483ef080c26181f703f21c9a1aec6d90b06132a043c4e504fa08bc04340d783ae19b41d0884502b2052c2d280d70a9106c6048809701a1050e1ae81b1028503ae2a585c281d30d241c58306809f09c413981cd01d603a40308391043a013c0fa44ab89ca1d820b4c22302d1128e0ee82c4893f176c399870c8463051c118823e8937145c29c4499806e12ec348449584be060a0d1c4e7094e06fc1ec821102fa13243418219034611c423f87ad10de197a161c6570d8904e609c81fd0a75034606887e3111a0b0c3e943c58012184a0e7c1cf00c107061e281c083b71504093854683a7074c236416982d21822017c1db005d124e0ed860a8923213c304435d86ba1822005c00b0c11087610e8608891b1bc430444878dc61822240c8b70c1111e6454860888ef1b0c30444758cf218220a1c1430c1111ae419860888cb21dc304407d80fa1822231c84d0c11118638f860888bf1dcc304443f8aee18221c8c3910c1110f62e5860888771afc304433b86761822219c5d30c1110be37a860888571b7430444278d521822211c67f0c110fce0ed860487c71994304404d809a1822025c04b0c11073e0e7860883d307a430441eb83d618220f2c1e50c11079e0f3860883ab075430441d383a618221ddc4950c110de6249860886d3076c24f405180a218220e8c1d10c11088e11186088457076c115405380a61822027c04f0c110d4624c8608844f126c30441ef83de18220fac1f50c11059e0b3860882c3058430441dd844e18220e5c1dd108e072a19ac2a10bd50b7e14385c08587123c4468334851f0e4c20a427f845e09fc1474291850a08b411f87d702960244430888901a106de0db8448851f08fc1d0814b02b221a2044c293011107360e686088407080c102872684a3045c44941e382fe078a0f6c1ed0c1108ee1a784c900d6102a11ac4a7006d06962808774802308d434f828d04760b7c00881a5018213ac0bf82c30c6106962758251050208ec00880c102fe08d434f82910d5a1f7413d8147014a08e41c0863102fe1a7c1468037094214cc217852f07b6069211dc17f0bb218ca063c0a70342103c0f085bd0b760ee4045823a802309440bf85d9018e17bc1c784eb046a093405387010d3e0a4435680370cae0a3c2ae85bf00220d440d0401182fe195c25e83490021031e06385e6861b1c34032806b0355031e11a869f051a00dc250872b04a20e3c275817f046a1a7c146824d0d5a00dc186817f0482031c0d5820f033e1c0a1a8c0c7107606a2186c17f0cae10343d984bd002300442c342df806e1284299852a84a309440bf82350d3e0a342ec82df0c8214dc16584e1041e1f2431e421b8436182216fc2350d3e0a3401b84a10a6a14aa161c1d702a6051c1f1425182fe176401b8633046a1a7c14684a10f06182429a852f07ea086e35f82ca814b08b410d8147047d00de05280d9006e0e4c1b486cd01530fcc3194037806e0c340bf8251035602a4041425181b20294060817f09d6094422282df09920bec1bc85ad1101094606c8037061a020c10787e5051a05fc16585370a6a19041dd816306ce20a2041c63909c218d201bc0d9014a03040bf84eb0fca0b0c222865509b6044c12883510d1615ac01b82e7010500de3f2817f09d6195408982df088a029406080d906a2084c2ab854d065600da1a8c2df0986132424182fb06a216b41bc42df8432219a128c62902fe06ac054c2130fca195408982190a8e06a4054883a843708b411f81530435078e0aa832b0aa1036606c837d09d605fc22282e50caa02741bb80d9070218a20d2c011035615043f3854683430b7c20640d982fe10ac06c821503c50366161842509b61f940bf86550226) (ReplayFast.packedGroup 6 0x3c2114c05d0ffa18b210dc0dd005e18b410d82290bbe088c11d885b0bc508ee15382c48453216c2ff81e30c35086e2f382630bfd07ae22a88ac83c70a9c21e41cb80a60cfa0dbc2ad0afd05ce12887b282870274061837a824312cc224410b8e4e13342d940f182e6078a06ec63101ba206406e862d01e200bc0e5849500ba0554308822d07220a9c04c8093047e03ec11d40f1805e17fc13181cb05a90376318802f0396042c0cf80f101ba048413282ad0a5616040a1831d044e0ffa0a1c1cb07960eb2090c1cb059e07740a140dd8c5a042c0cf81cb005e107427381550d2211bc1ff8529063a03740db8611055a14ac12d8121043503c6085819f039600bc11481eb01e20f2c1e98581063903c601781eb0796144c078423b8a02140c16584a107b6083c21d823b0f92041c3ed41eb83961454082804d03d615aa114c1cb005e125408581b70c2103c601782a705620abc21d804d01e106de316803700221264250856f0f5d042e017810b045217fc0e58223054a0b3c0b685e70c220acc28983cb07a60c742c084b3051a0abc393804d02ea06dc0fa42b3839614542378227077607dc18e84f30c361acc0da84a1075a1462114c05d021600bc31685ff10e6072c15282230bce1844116809704520f6c15983b100da13d415dc28d09010ace11181cb0452145411383bb075a0c72125c3cb063908a620e81cb0a32140c10582af009a118a085c10b0bfd00be017862d091618c2110c5ff001218420a1c2af0285081e15782c883a70a9c12e82b282cf1c1c3b185588287072c164410b84c6072c16482290df104260848525001904260288167084d03be1fb868081c3038407f40bf86ca132a05dc22d03ee1c3408581090495023e35a80bb0576095a02ec05d011e12d43cc82af0b15023e02e858b096a138c15382af00ba0b3c03a8419055a0774316880d04410176271805d005f00bc31640778c8a197a02ec4e3040e098c2f384b500ba02a419782af011e105c03b80950209023e13185e7012a0f4202ec4b50b3212d4131825d05620abc05f859b03a60cf413182a7055e166c12e82b1017e0f1c07785ab0776017404781430019074e15782b1054e12d41f883d901de074c248851483a7144c047805d0b56074c006433d882a0e6420b4207840e097c27184b50bce128c1f9809507a215842348369067a04121f9c2ad07e508ce25a845e840f184411984b50a0208cc27183f3096a18b41658207045601d4406841987a204121f9c4b50aed08ce13284e3096a18b42d6823308ba0a3c1c9853108322084259831c84430fcc110445d855e12d411984fd05e2138c22e85ad054e18b44108447096616a41e88561082e220c1b442338b5a138c25a82af054e18b405483d9046616a41e842338c5a106c41082328b5b138c15782a70c5a166c2d4c3910bfd166e1e8856c8b1712d416440f78b160cb41fa80f68b33088c165450f896a0b34107832d07ea13c425085d484d71f8430840f7896a140a06ac27d09fe09ac28780d501ee164e1d880fe8b1712d416545878ff6177a2c2c6a70c411606259850088370d5420d41a9896a097c15682c8831300cc3a081890351122625a82a709010af6250852281770af405d4319882e0e5c18c42b7850e0ada1dfc56d00c10ade15b87cb029a1f54407821c856f0efc2448510839b073415b80608a7f0a842bf448f890a0b7a058c0b108750ace15987ff0a9111ee25a82ad04ba14fa06bc847091e11ec06b433b896a0a9c164430b828e07463e28648837b0bbc0de830b07a9006e026810501fa039c07183d50676006c0e8800c8aff088c12e82c4823b037c08e45778a06117e16583f5087500d601a80e88667098c07f80df065a117a18dc227066507a6073831b020619a40f4827489e70a9c279456f854e14022b6c04d02090fe61e58566851f0f1c14741e7912a0a840f382ca875b0fe41d6843b063615ae15782ca8acf11d4073831b0a91158e0088563072e10541ed862b07e1158e22e82f105f2111c1f884a10bee105a2b0c3d10a29155e32f8649013e20e22a9c49f0a01154602981048a9b129c2ea45498f7e037c03044eb89d61cba15cc865019508a611482ae856f0ae42a241cd856e07322a2c0df04e5150e25a803d055e14fe166832d07ea140a251c2ad0a010cbe0548502809700cc074401b80960ce4197801b03e91046156825f09461a4a067c2ad096a0b32039c25f0306033c2088072819b0144082407384be033408280730d2514e6004860304be08540a781a702ea1a9c4158620839b07341384535812a17b2069c04304c6034a299c04d00a219a4230800d01c61efa298c0a90a3114be30180370c2d14b601e82af85620abc030452b855a140a294c3cb0a2911ae073816e81e303f40fa800701e10ffe1e985148637013408141e587b60274340411d8206079413a400f802e003c07440ed83aa0c6c2358271023a03b213bc1d10016039c13b437786ee04841ff452781c60032292c0e308d5145e2598519089e02a4178404180820d54026807e8667014c0fa431986660412079c0f3063103b607980ec81df03cc07740fd81fa17ca081c1030be50f461e885f2879f0f3c2f943c9879217ca026c04d0be5014602885f280a7014c2f943d387a617ca073c0e70be5038607085f281bf037c2f940e381c6)))) (q (q (ReplayFast.packedGroup 6 0x68c00984e500ba18b4002806f00f6090404f8149092e009c14b84ab0fe6151c0ab88b0804f027c316806f01d2141c013805c813f03a403d806f00ba090401780db0c360a84211842f0a92061c2b6406f800a004c272862d00f6090401785ff0236186c14b84ab013e10740df84a700de1cdc10881b50eba15ec1b080030309027e009807b0bfe046c30d84e5000a12ac14b80f500f617fc0c980130236186c272805d000a0e3c2558297005e097405f85830e8e0c4404f40f58c5a11fc04fc09f0e21036e316847108fe004c2728005071e12ac14b85050246168425c839f01b501ae3f5806a817f018c09587eb0dda0ae204fc0050026139414686ed10ea03d203dc0e90a0e017400280130c5a13941c7807b0c2202440aa80c5017e218441c88a7116a16e441a824710ea0f0a013c155004d01ee02e8005002618b430885ff06de025c03d826103ee027c2ec813b0ec9027e00984e50c5a017400280e90c2217fc03d81f706de098404b8507004e040c0a6812b02cd01ee02e862d00261394002822d012e11fc238807b0c3614143158687013e156a03dc0e9005e09dc03d8109030d040e009805d000a03a4283802f004e0514085836f04c2040a085c5f9044604fc30641038c5a05740a6801309ca00141c7802f06de07dc0b381b501220d3c29e840d0af2146c45540278c5a00bc3e68431012e0a2c0488421004d036e3168091000a004c14b85c5012e14f4091408b8116036a074c05d0c62001400984f9071e1394316847d0d2a0d6c04b840080f700bc032c27700a10176032807b0bce0904009802f04be10cc110861b0a0a1cb4146805d058901ee2f380650c5a0014009802f0c22015407885ff037e098c21e881d038a05d430d82f70cd21164026807b03e101960178005002618b403285e704be10cc004861b0bfe05b40aa8505052e1d8402e8757058a0a3415486ed05561d3429080630c521d0c3868257106a11b2063c49b09290196002801309ca00bc2f3861100aa18a403285ff04c610f414681a510ea1c9c0ba81030c4601ac011836a80d700141a4838b0c5a0c1407482ed05a61e3a032c62d0c220014009811100aa18a42f381550eae031c311838b06920b8c007811902160784277806b00ca1b4a063c02f000a004c1ca82ef018e186c13b81e500a102b62b480ad0a81062629981f4827f0c6c23283f90639048e2bc8559005a08643ad411d82ee001431687db0a821d7424b40ad82ee08dc05640f580c61e9a02ec02f0c5a083c21d805d0f91021e23a854880bf047421d4007851a19a436f835506510016316805f000e00bc00980050c36021c31888910e260ec40aa8757106a1694028839b0015021e1e8885f044e0eec0f4831c800b18b40098005010e18c2002c00500be067c003802f0a6e0f4442f849508de089c1dd8611063a0a3c2b140058c5a017c0cf80070026139401785e701ea048c31888910e2604fc0a4815501220b843ab88350b4a0e7404b86df000a14f42c8857d04961db40c441238a6e0f4442f847903ce099207ac05f000e004c07a8631008e0ec40cd40f587a2011a02fc5ff000e00bc316801300be088413182290c6211f434687130c6e03761d8833280bf17fc2f3805f01ea00bc06e80130c62001c38983b10436121c028c10501fe014429340f58bfe179c02f86310c5a216c30d40dd80be2244318405f800e00bc009853707a21b4442f85990c22089c1dd828d063a159c13581230c3618a415f881d0dde18ac1f7805f01ba0d6420b40ed862e071a003c01309ca18b401781f9033e214c0aa86310a6e0e4440c80950132024c23c84950c221bdc08880fb01ea001c21a84310292134c2a0853d01da0c84169825b099503b626c84d3002618b42c881fd04960e9c1f48546800f00bc237885f0b5607540768271000e0b0423241f9856607e431842b3805e17fc11185370df22062058c71b01620b12158c263044610f4146866905d61c9a0c1c00904be180c29b818283d7088c0f542a5802618b4324853d034a1d5410c876c84c300bc009862d083a129c32281b484b70864209876d04a2148212ac34d0fdd04fe3168013094e1a4409f81be8497086420442298a6e0b5210dc62d0026139423e84f9005e1074253881f099e1d620fcc2b70c5907961d4837706e1061e1e9824a82cf15642a3853d0af6061c380410388aa112a072c63f089d0376250851b1146113205cc0b90019031e31581e50d0d02fe272822d018a025c130405d82ea039202bc2ad03f100ee093812b080a02fa009c0dd0452086c31680dd005e017401d80570182004c15680c704aa05ba063c85b0afe17ea009c38f08fa216c009816702ba053411d816d041e088c21d84c30bf2041c101822d018d00ee02e80dd043618b401d805782aa059a01dc03b04ba17fa01dc62d00ba037410d802f02ce0514060850704ca088c009827700ae01340fa81ed03aa127419c8331020600ec293416788fa142404b83fc80af00bc316805d01ba0734009c16d071e11f4284885b0c1a12dc0fb809707fa0534063805704a2049c3bb823d06461ecc00983ae818f06d40b3812b069e1fac06380ca82cf1b140b34225859e0774103421b8c5a037410d805d02aa11f442582250f3e1d5c28483b90b42168c2e78595002e0b5c1eb8349042612c426040f182aa) (q (ReplayFast.packedGroup 6 0x754011800100060c541898473034a1c4c12583c10b5e1db2001c017018204441168025053601242b280310006026a012c0170182044411687270b6605dc05580310091005e1c284f90056054c0d68025002e0c1c1a284bd097e134428e87130eda0f9c2d783c08003030408884f9045a18a41c9805100020dd414d80490062000c05640318b3a13e407a854109be02041af804f02ba197c0188254809315542b98547025e00c41a68219049601c424180488003044411680010056054c0d68025002e0dd414d876d0bb6152c07b83010b86137c25e851d07460faa028c4f9062a11cc25281a50496096414d80ea809f120c38982770762033400640238bfe18440b682650bce025c06280a5009d001e032816d0016008c318839703aa00bc00383c9079e0c7421f832509421bcc2684007805e001c02f818902ca0142033c063010d008e005801f04ca008c08e806f0c21008e01186110bce18a43f0828d009f0b1421d805f01be0f241e7843f04e9007e0058067009e02240b684b50042007c1318283096e034430b80b305e2048c0ba8249049a0a3404e81b3058d0346142848500d7191c30d401f8016019c044801f0c620084051401f801612d4240801f055e02fc074804d063a0f24082406780ce022409f800b00d613e4051801f0c6e196a053c2a3021d029614686690b66147c03182030d89022600580890c62008402080a381ae186a020c4b50446166402082ae8113002c06980670c2204fc037c61b0bce0a4c3f0862905de1f62033c00b00b2019605e863080b306fc017c0bf01d20c741e481e8804709dc08d400b81321844318800b004605b42ff81af00ce188c1c58349005e0164032866d0b1e101c30d82fd07b60a9c29184a10f3a084c20f405986c60e2c11680970066029c27587df1072063a017c349071606bc01780650b1e101c086871d00b101960d787fb07620ecc03280558c3618dc27f8154805f0d241c580330e661ddc017805480cf008c2ff816d00161fec0d7811d00ce0df41c086290d92090c0de849f07f60efa033c11d0bfe06bc3fd806700c20714153827704e60eac07183d500fa0032030c0ff020a047c029804d055e148c259849f063a038403040678bfe0d8c08d8119026609dc0ba861b0c6e19ac35680a5098a1f143eb80a30656155a02cc06705da167c2ce85750976016409640678d4a1b3c0158131025a05ec10985710f3a1e2410282488047008c308404f893e04f2011c631045a05b4005804f0c520e0401182850d8e1f5c00a80d104721cd40ba82e50245008e09f80230c460bc400f844708de12840f94023844618a40cf80830bce1b04053824d02ea0804078812305ea008c172830909421f7c065838302d604ac201846f0b06131a027c04f0522121414285e70f060b7c28880dd0c35013e116804f08de02fc074831d07ee019c31183490e52130430d84a1054e148a033c1190e4203ba027c005044604fc0b5801f03de0634364811901b60824259800d03b20a9c027400b8132002c0448067001618c414284db0c22205c06e86e480cf06d4005c0e7033606540f2836301ce002c318801f09ca13e430886230bfe05a41ad82d905c60d24088806f00cd007e0028223003e05aa005c00b02360014111816b03de024c21f40e781e6039c044c631102e1844044861a81cf18c427c8285102e039c2c9850c81e707940e380f3075614cc07e41e58c62075630d83410c21071e2b388170c6101ae0358616838b0ec4336861a837f00141118188836b18c40d8c1870bcd007e00f81f48347205c29a41918b0a180a09ec1910279048628b811d0241009e14287fb090a009a0d0c4b504c61e64103419b817e03a418e418b896a08920c3c2850fae06c20c2c20f0e81055616c87c50462003c0aa41698716188a002c3cd0009020e0b480048027004c041416b891a00120b2c1650009059e1c3800482bb004c1344157802614ea0aac0130569053600983b682931adc002413f88a6001209ec65d000904ee4188004826b004c42441238cce001208ec4510009046e106800482331a84002410b8d3a0012084c18b0009040e0b5800481f721c4002407d80fa001207cc815000903de009855e81eb004c2d340f187c60012074c3790009036e16e8004817f0d44002409f886e001204cc4e10009024e16d800480f7115c002406f894a11cc260406b85f2188202ec00508a60f341118263038614b4166405585da176c2ce812b0b7a0682017c17b042606aa013c50b09fe17ea010c2a701ed004e2148005804e00bc316806b000a184404f8220800b01ac060800500261394316802700aa008407881bf094e07140c082110f8211c423f821c804301ac1168013000a015431484e50c5a009c017806f0042055432681110eae026404980f901f601ec311839505de01742058347069e04f40bb87db054a0a6c43a405d800a004c1ed83df07ca0dcc08e821e8043004c00280550c5201ac2ff80210c460e2c002806b0026015431485ff0042188c1a4862d004e0b8c1da805d0eba167417682ff085a1fe44084021805e0e5402181eb05de1154010409f88660e4203dc02701f603e42c7800480df004c272822d004e00bc13d81350fb901ae40c802680bb00141a4801300aa00bc260835d094a01aa013c05d000a004c316838f00de) (ReplayFast.packedGroup 6 0xfc1578063009a07d423780bf099607ec01d83570b0601fc09381150cb100fe00083490446001401f8617005218e4021804188de066c26083f7057900fe30880010692088c002819f007a00a4020861d007e010e00081f503de0134029820b0a460fdc1fd81cf063901061a4819f037e00fe23784c1094213ec01dc3490f6600ec203403d800208b413e84ff03ae1ca426287c50fae02443e9809702be04e40c084eb0e1d00ae0068622804b0004111800504c610f4157803d009a06e432781ec804702542f24017812a177a00ac00100220092001c0990002005400680170c4617fc001825f0b2e18a43398043018d000e00b8631102e00540d880030055006e31381870bc9005604c8017002a000440b84a70a5d005600080150182005c276800d0c62188c30885ff07161bfc0bf803700b6146c14d8299095a0ecc1dc830d0696197a00ac0170002126c253800d0a5e005415d881e802f18c405e80010c6213e4111872d09361bf200ac001094e02f406c86270c2e1f043fa822d03be08fa006c0990c620054006801701a6006c318401d866a000200dc015001a008c006801d05ee006c30880010b8e0654143800102fe00dc14083bd0d0a1434020869f049a134c26a8381040a0dfc221870706ce01b200dc5ff001a006c00a401d8c620054006801d007e0d8c17b85ff102e0a1c020c00109ce0a041de850d0d0a134c308800102fe1a7c126844302b6044c174829f0b1a167a00ec00d00370ef41448082802b2064006c631001a005400d87fb0039007e10a854c803b003400a8397003a125425a84f90002125425a825f0e5a0a34162871708750076308800d002a006c000801d096a00dc25086ff051a08cc278401d846a000200dc01b010617fa00ac631001a00543fd801f0002067c1328611046a062a00ac00d0036005400e85fe802b005400dc5ff050a1214346850b004213fc30d40158bfe010400d81d4801b003431880150089010e353861a802b1fec00a8241044100562428015050a01aa00ac001090a17fc03d82630086029c0e0820f065a041c00a4045810617fc0228433038a10aa022c001010617fc30886ff02c600dc0088235040a044c30d803180ce1c1a00ec07b000a097400e402f83a6126c3e3402d82261c1a00ac6610001003631885e7030e00b4017861b0c6e075c33687290fae02440a28015077211bc006830b0bfd003603d822304ba040c08481ef02e206ec0068209016d00be000802d10e618c42f38187054214fc01785ff0936129c1b6876f099100b600084e70c62179c0c38611045a00b430d8637114a13fc33680110d661f5c04880150772055c3658181026e17a4335808b04d900b6308863110e6179c0c38267004a006c2ff40258002139c04b80c502fe00dc37f81630e02080c08986c50a7a1504016812b0b1206ac18784ad053d006e000807b0446001423a808704ee06740804007800205bc046814080070a8421185450a9210ec00d40018132000c00080070c62008e0048016800f000c0008009000e008c26d8538804710440004007800e000c000825f09ca008c01286930a7210cc03981dd0c4202d4162850505e20a3412780e4804b02f421982410442011430d40238c62000c000800909b6031c00040078006000412f8009004a0ab4003860304a61042003c11d000e0ab412f8009006212d406784950b0208ac011841a8063097c047800909b610cc0e28060804b18c40018001004a002412082210062186c26d804583fe0a3423b402580060474000803f000218a41c084dd0942111c34d82e5051a110404e871a801701f418e4003800618c2003c49f032d000e40c800100060ab40058025008a12d42c0802309b612d400080070a5501160d880250c4617fc01786370fae0152017c1cd03ba006a005c00100060ab405785ff09b6002c00fc02f0089002e05785ff02da179c005861b0c6e08bc27f87d7046213143e280970299002e235801e800720640018001009e18c427c84e50c6e1b941d88047001617fa027c66f009318c426d846b054210bc18e80230aa101160e28046806302bc31884db005f11ac150802f085e0c74011809306a6072a001c1a3000500960c9813f0276011412e82f1105a05240124003800613940008631005613e4005c25d02cd000e000866f0542000c2728873001618c431185e70bfe06c4217831d063e126c3b7835b00960f5c00c847302b9009607c807880070004235839b0c62186c2f3800304fe064c12e80050446042a005c1a3000202bc0058025005718c431b87d700050096150801f823a18c40d8842f063a024c05f807d013e059429382728017068c1cd8001015e11ac001c6310bfe186c2f38637045e08fc3728015028e02441dc81d080030264000801f00060004318800b0c22123c25a805d1031000e0008003003f18c400bc1af0bfd000e3188001017a088c002813f0c222064131810b038605d401e85d90c5e186a000c001003e002c25a800309b6185c301822d029e085432981a7092605d43108121054e0b2c0e48553020a01d41154003801612d411282650006008c0038319002d008e1e483cf0639000e25980e90005005e25a8415000f12d41fa856d087615aa001c1990241000600f80010c2212bc31840018016001c00f816d0c2218c42ff862309f2))) (q (q (ReplayFast.packedGroup 5 0xc00780150c020f1440e861d09ee02f431c8537115d005600d8014803b026430b401b817a000404c86030012098c30b881d0c42029c05940178306180c30b8005103a0ac43104007800213e425384e709a21d643ea87c510ba001a00ac00101320e4c00a81830c06185c21e828d07b900562ff8011800210f4146881e801f003c04c8064801f206400185ff013218c400084f90e5a0a342bf805903a9001e08b86ae800702640088003002a001c12f82ad0016007401381908017097c0584007802a001c00b8095035e17b2003c001001a172400a845b0022000c0058007001e161c2f6400f84de061c30140078002002c1a48007001e006c2f68129007e177c0eb84c50f8a1f5c118833701d9006e2ff863104fa006a007c0010692003417985fb0bc61884399833705ce003c30e801b000200cc048823d02861d9c41c80cb02f2076a00dc04b098a008a005c00d0c4e17942fe801b000e186413e84c50f8a1f5c0488231012e1922003c001055a11ac0a0842f08c2001c00580b880471f143eb800f02b90056008800304ba0054318846700ad00560088009000600bc0db80150f0618c200ac5e3030e1882008c09900060054011801100020d242ff83370c2200a4000401180020034313860f0bfa1fec0d780370022058c37f84a90c32044c0184023804600ac0128023033e03043188285090a13143e287d70192142c2d087ed09ae153c2ca8697026a056401a402b80020e2c27383490c620a1c1de84c50f8a1f5c36a8769081e134c092865f0fe21eea011c00d0c4e183c0118467050a12143c1851101ba1862011c00d004a0a040f18618802b0004001800d0b92008c132845b00560d24016803b002900b600085e10bbe0cdc014c17f0022058c37f889d0059005600080230056005430b852f0c0612a40bf8163012e0314161401580520a9c3088015007a17ea014c0010692003401485f9074a012c3dc82d10c26010404f8145030a0b12014c001069200a400a8601007a17ec11d820f087613241fd82bc8057003431385e50c1e00542fe40238002003427380230056006c1a487d1007617b42f08285090a13143e287d7019202ec0b9865e8077000400682f3030e185c0218621054e00ea021c001030e139c0148639045a0d243e882790d6608fc007814b0f9e050c1c6403b8002003401483490fa2099c01d87b303c20f6c12883ed0a4616fc250855d042e036201dc12702561c1c06185b2804700043188287077a008c04a84c50daa1f143eb87690b1e1784269812500ed00ae015803b0bcd00fe2f6812909fe1f143e98879001e0214401403b8692088c002819f001a) (ReplayFast.packedGroup 4 0x12d411182cd051a0dac11040098002139c1738385064e091412484e9051a13641a184f0800b003c0028007000611ec26d83f2800b20640018007000a028c001802104ca0cea002c003000e12d41128265091212041118005096e0a34157804d03ea11bc06a861a800f00040018009000e00442538235002608540a786a70f0206b4264817d00d2005417d87b10cc60a7426981170eb1005600680fa80270004253819f09ce003417980990c4e14bc12f84330c4214140b0851d00260f6c38c40118002001c004801f000208d440f828d0017002c3084007800e003e04c8630800f00240d780010012001c253881f051a00e411a8003001e000400683630712067c27382650c1e178416282e70f7a1e941078303113e006405040078002002400182350c22003c1438006801f13e4283819f009218dc1f040098002139c001800d002a003c2538011001217f41c282e70f4a006c3d84009801a00241c28622801300041318009094e139c00680170a6e22bc01182e70dae1e9433187b1052a1114212828d048e05441668579041e0e842d040238002183c40e8618802f000425386270c2e0b9c3d287b1048e1112008c003002a003c05e80010132005c00084a709ce003427c80110bfa0e14173872d0f4a006e22282470bf2097c21c40158002)) (q (ReplayFast.packedGroup 2 0x2c0078011001202a41c983708023002c00e4009896a003404c80010c4e14bc3018639094205fc004400f8006001c0d080048017000c0028007001e136c000800f00160a342ff86ff0c21002e007800b000212d4165843b07ea13c425080370bfd003e0078011054e0342008c2630a1d003e1318543033e) (ReplayFast.packedGroup 0 0x3000e00140d4800100060014003800d05e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425682 : (runProg 6 (evenMask 217) (s2425682,get4 s2425682 0) p2425682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h10 h26 h28 h32 h42 h52 h56 h58 h60 h64 h80 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u96 := (R (R (R Z4070 u32 32) u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2425682 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1146 7),Z2435,Z3991⟩,⟨Z387,Z1510,(R u56 Z2766 56),Z387⟩,⟨(R (R Z702 u80 80) u94 94),(R (R Z1841 u52 52) u164 164),(R u57 Z3116 57),(R (R Z702 u80 80) u94 94)⟩,⟨Z932,(R u60 Z2229 60),Z3524,Z932⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1213 96),(R u57 Z2497 57),Z4063⟩,⟨Z497,(R u96 Z1580 96),Z2806,Z497⟩,⟨(R u71 Z749 71),(R u37 Z1906 37),(R (R Z3234 u64 64) u191 191),(R u71 Z749 71)⟩,⟨Z971,(R u37 Z2285 37),Z3663,Z971⟩⟩,⟨⟨Z186,Z1341,(R (R Z2616 u52 52) u179 179),Z4167⟩,⟨Z546,(R u96 Z1637 96),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z546⟩,⟨(R u65 Z849 65),Z2011,Z3322,(R u65 Z849 65)⟩,⟨Z1021,(R Z2351 u42 42),Z3756,Z1021⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1428,(R u37 Z2703 37),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z629,(R (R Z1760 u97 97) u106 106),(R u122 (R u121 Z2977 121) 122),Z629⟩,⟨Z891,(R (R Z2086 u33 33) u42 42),Z3390,Z891⟩,⟨Z1091,Z2388,Z3943,Z1091⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1167 71),(R (R Z2458 u64 64) u176 176),(R (R Z4008 u42 42) u106 106)⟩,⟨(R u1 Z398 1),Z1520,Z2770,(R u1 Z398 1)⟩,⟨(R u7 Z710 7),Z1848,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u7 Z710 7)⟩,⟨(R Z943 u3 3),(R u60 Z2233 60),Z3608,(R Z943 u3 3)⟩⟩,⟨⟨Z156,(R u96 Z1225 96),Z2541,(R (R Z4132 u42 42) u106 106)⟩,⟨Z509,(R u96 Z1584 96),(R u56 Z2813 56),Z509⟩,⟨Z773,(R u37 Z1911 37),(R (R Z3258 u123 123) u125 125),Z773⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z2304 101),Z3670,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z1363 u28 28) u155 155),(R (R Z2642 u113 113) u123 123),(R Z272 u5 5)⟩,⟨(R u10 Z557 10),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R u10 Z557 10)⟩,⟨Z868,(R u56 Z2028 56),Z3327,Z868⟩,⟨(R Z1047 u5 5),Z2359,Z3773,(R Z1047 u5 5)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1469 u157 157),(R u101 Z2729 101),(R u7 Z341 7)⟩,⟨Z637,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u60 (R u57 Z3002 57) 60),Z637⟩,⟨Z903,(R Z2191 u171 171),Z3425,Z903⟩,⟨Z1112,Z2398,Z3952,Z1112⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 Z1186 56),Z2473,(R (R Z4041 u42 42) u106 106)⟩,⟨(R u26 (R u10 Z443 10) 26),Z1565,Z2778,(R u26 (R u10 Z443 10) 26)⟩,⟨(R u7 Z720 7),(R u37 Z1875 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 Z720 7)⟩,⟨Z950,(R u60 Z2243 60),Z3632,Z950⟩⟩,⟨⟨Z160,(R u57 (R u26 Z1244 26) 57),(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z4138 u42 42) u106 106)⟩,⟨Z525,(R u96 Z1589 96),(R Z2832 u39 39),Z525⟩,⟨(R Z782 u32 32),(R u101 Z1934 101),(R (R Z3263 u123 123) u125 125),(R Z782 u32 32)⟩,⟨Z1001,Z2329,Z3703,Z1001⟩⟩,⟨⟨Z290,(R Z1388 u89 89),Z2676,Z290⟩,⟨(R Z597 u80 80),Z1712,(R u57 Z2922 57),(R Z597 u80 80)⟩,⟨Z877,(R Z2033 u39 39),Z3353,Z877⟩,⟨Z1054,Z2371,Z3821,Z1054⟩⟩,⟨⟨(R Z360 u136 136),(R (R (R Z1495 u89 89) u94 94) u125 125),(R u56 Z2754 56),(R Z360 u136 136)⟩,⟨(R Z651 u69 69),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z3012 57),(R Z651 u69 69)⟩,⟨(R Z914 u90 90),(R (R Z2217 u105 105) u123 123),Z3470,(R Z914 u90 90)⟩,⟨(R Z1126 u94 94),Z2411,Z3961,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 Z1201 56),(R Z2486 u80 80),Z4053⟩,⟨(R u26 (R u10 Z457 10) 26),Z1571,Z2798,(R u26 (R u10 Z457 10) 26)⟩,⟨(R Z728 u143 143),(R u101 Z1891 101),Z3226,(R Z728 u143 143)⟩,⟨(R Z964 u67 67),(R (R Z2273 u106 106) u124 124),Z3641,(R Z964 u67 67)⟩⟩,⟨⟨(R Z164 u3 3),(R u57 Z1251 57),Z2594,Z4145⟩,⟨Z535,Z1595,(R u56 Z2862 56),Z535⟩,⟨(R u1 Z821 1),(R u101 Z1939 101),(R (R Z3311 u120 120) u124 124),(R u1 Z821 1)⟩,⟨Z1017,Z2343,Z3749,Z1017⟩⟩,⟨⟨(R u7 Z305 7),(R Z1392 u123 123),(R (R Z2694 u120 120) u124 124),(R u7 Z305 7)⟩,⟨(R Z620 u5 5),(R (R Z1737 u33 33) u42 42),(R u57 Z2926 57),(R Z620 u5 5)⟩,⟨(R u26 Z881 26),(R (R Z2060 u103 103) u120 120),Z3384,(R u26 Z881 26)⟩,⟨(R Z1075 u69 69),(R Z2381 u106 106),Z3866,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z366 71),(R u26 Z1505 26),Z2760,(R u71 Z366 71)⟩,⟨(R u10 Z664 10),Z1822,(R u57 Z3106 57),(R u10 Z664 10)⟩,⟨Z921,(R Z2221 u123 123),Z3500,Z921⟩,⟨(R u7 Z1137 7),Z2424,Z3982,(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1148 7),Z2444,Z3997⟩,⟨(R u10 (R u1 Z389 1) 10),(R u26 Z1517 26),(R u56 Z2767 56),(R u10 (R u1 Z389 1) 10)⟩,⟨(R (R Z703 u74 74) u94 94),(R (R Z1842 u52 52) u164 164),(R u57 Z3117 57),(R (R Z703 u74 74) u94 94)⟩,⟨Z935,Z2230,Z3545,Z935⟩⟩,⟨⟨Z141,(R u96 Z1219 96),(R u57 Z2499 57),(R (R Z4105 u42 42) u106 106)⟩,⟨Z499,(R u96 Z1581 96),(R u56 Z2807 56),Z499⟩,⟨(R u71 Z751 71),(R u37 Z1907 37),(R (R Z3235 u64 64) u191 191),(R u71 Z751 71)⟩,⟨Z976,(R u37 Z2287 37),Z3665,Z976⟩⟩,⟨⟨Z187,Z1353,(R (R Z2618 u52 52) u179 179),Z187⟩,⟨(R u10 Z547 10),(R u96 Z1641 96),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R u10 Z547 10)⟩,⟨(R (R Z859 u89 89) u113 113),Z2022,Z3323,(R (R Z859 u89 89) u113 113)⟩,⟨Z1022,(R Z2354 u42 42),Z3757,Z1022⟩⟩,⟨⟨Z334,(R u96 Z1437 96),(R u37 Z2712 37),Z334⟩,⟨Z631,(R (R Z1763 u97 97) u106 106),(R (R u122 (R (R Z2998 u90 90) u106 106) 122) u124 124),Z631⟩,⟨Z894,Z2170,Z3412,Z894⟩,⟨Z1094,Z2389,Z3944,Z1094⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1171 71),(R (R Z2459 u64 64) u176 176),Z4015⟩,⟨(R u1 Z402 1),(R Z1524 u32 32),Z2771,(R u1 Z402 1)⟩,⟨(R u7 Z713 7),Z1865,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u7 Z713 7)⟩,⟨Z945,(R u60 Z2240 60),Z3610,Z945⟩⟩,⟨⟨Z157,(R Z1231 u120 120),Z2548,(R (R Z4133 u42 42) u106 106)⟩,⟨Z512,(R u96 Z1585 96),(R u56 Z2815 56),Z512⟩,⟨Z776,(R u37 Z1913 37),(R (R Z3259 u123 123) u125 125),Z776⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z2311 101),Z3691,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z285,(R (R Z1364 u28 28) u155 155),(R (R Z2644 u113 113) u123 123),Z285⟩,⟨(R (R Z571 u28 28) u140 140),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R (R Z571 u28 28) u140 140)⟩,⟨(R u26 Z869 26),Z2029,Z3328,(R u26 Z869 26)⟩,⟨(R Z1049 u5 5),Z2365,Z3811,(R Z1049 u5 5)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1470 u157 157),(R u101 Z2742 101),(R u7 Z342 7)⟩,⟨Z644,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u60 (R u57 Z3003 57) 60),Z644⟩,⟨Z906,(R Z2193 u171 171),Z3427,Z906⟩,⟨Z1118,(R Z2404 u39 39),Z3955,Z1118⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z1189 56),(R Z2483 u80 80),Z4042⟩,⟨(R u26 (R u10 Z446 10) 26),Z1566,Z2786,(R u26 (R u10 Z446 10) 26)⟩,⟨(R u7 Z722 7),(R u37 Z1876 37),(R u122 Z3201 122),(R u7 Z722 7)⟩,⟨Z952,Z2256,Z3633,Z952⟩⟩,⟨⟨Z161,(R u57 (R u26 Z1245 26) 57),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z4139 u42 42) u106 106)⟩,⟨Z526,Z1590,Z2843,Z526⟩,⟨Z811,(R u101 Z1935 101),(R u96 Z3294 96),Z811⟩,⟨Z1002,Z2332,Z3743,Z1002⟩⟩,⟨⟨Z293,(R (R Z1389 u89 89) u123 123),Z2677,Z293⟩,⟨(R (R Z598 u74 74) u80 80),Z1724,(R u57 Z2923 57),(R (R Z598 u74 74) u80 80)⟩,⟨(R u26 Z878 26),Z2048,Z3359,(R u26 Z878 26)⟩,⟨Z1056,Z2375,Z3823,Z1056⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z1496 u89 89) u94 94) u125 125),(R u56 Z2755 56),(R u71 Z361 71)⟩,⟨Z652,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z3013 57),Z652⟩,⟨(R Z916 u90 90),(R Z2218 u105 105),Z3471,(R Z916 u90 90)⟩,⟨(R Z1127 u94 94),Z2414,(R (R Z3971 u42 42) u106 106),(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1203 u32 32),(R Z2487 u80 80),(R (R Z4056 u42 42) u106 106)⟩,⟨(R (R u10 Z462 10) u42 42),Z1572,Z2799,(R (R u10 Z462 10) u42 42)⟩,⟨(R u71 Z742 71),(R u101 Z1901 101),Z3231,(R u71 Z742 71)⟩,⟨(R Z966 u67 67),Z2276,Z3644,(R Z966 u67 67)⟩⟩,⟨⟨Z179,(R u57 Z1253 57),Z2606,Z4151⟩,⟨Z538,Z1597,(R u56 Z2863 56),Z538⟩,⟨(R u1 Z827 1),(R u101 Z1940 101),Z3317,(R u1 Z827 1)⟩,⟨Z1018,Z2344,Z3752,Z1018⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1393 u89 89) u123 123),(R (R Z2698 u120 120) u124 124),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z621 u5 5),Z1750,(R u57 Z2927 57),(R Z621 u5 5)⟩,⟨(R u26 Z882 26),(R u57 Z2076 57),Z3385,(R u26 Z882 26)⟩,⟨Z1076,Z2382,Z3868,Z1076⟩⟩,⟨⟨(R u71 Z367 71),(R u26 Z1506 26),Z2762,(R u71 Z367 71)⟩,⟨(R u10 Z671 10),Z1825,(R u57 Z3110 57),(R u10 Z671 10)⟩,⟨Z922,(R (R Z2222 u105 105) u123 123),Z3501,Z922⟩,⟨(R u7 Z1139 7),Z2427,Z3983,(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1149 7),Z2450,Z4000⟩,⟨(R u10 (R u1 Z392 1) 10),(R u26 Z1518 26),(R u56 Z2768 56),(R u10 (R u1 Z392 1) 10)⟩,⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R (R Z1843 u52 52) u164 164),(R u57 Z3118 57),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨(R Z938 u3 3),(R u60 Z2231 60),Z3551,(R Z938 u3 3)⟩⟩,⟨⟨Z153,Z1220,(R u57 Z2503 57),Z4106⟩,⟨Z500,(R u96 Z1582 96),(R u56 Z2808 56),Z500⟩,⟨Z762,(R u37 Z1908 37),(R (R Z3236 u64 64) u191 191),Z762⟩,⟨Z982,(R u37 Z2291 37),Z3666,Z982⟩⟩,⟨⟨(R Z189 u67 67),Z1355,(R (R Z2619 u52 52) u179 179),(R Z189 u67 67)⟩,⟨(R u10 Z548 10),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R (R u56 (R Z2882 u52 52) 56) u184 184),(R u10 Z548 10)⟩,⟨Z864,(R u56 Z2023 56),Z3324,Z864⟩,⟨Z1028,(R Z2355 u42 42),Z3767,Z1028⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1444 u90 90) u124 124),(R u37 Z2714 37),(R u7 Z339 7)⟩,⟨Z632,Z1765,(R u60 (R u57 Z3000 57) 60),Z632⟩,⟨Z897,Z2185,Z3415,Z897⟩,⟨Z1105,Z2392,Z3948,Z1105⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1174 71),(R (R Z2460 u64 64) u176 176),Z4034⟩,⟨(R u65 Z424 65),Z1553,Z2772,(R u65 Z424 65)⟩,⟨(R u7 Z714 7),Z1868,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u7 Z714 7)⟩,⟨Z947,Z2241,Z3612,Z947⟩⟩,⟨⟨Z158,(R u57 (R u26 Z1239 26) 57),Z2560,(R (R Z4134 u42 42) u106 106)⟩,⟨(R Z515 u3 3),(R u96 Z1586 96),Z2817,(R Z515 u3 3)⟩,⟨(R Z779 u32 32),(R u101 Z1932 101),(R (R Z3260 u123 123) u125 125),(R Z779 u32 32)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z2317 101),Z3696,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z287,(R (R Z1365 u28 28) u155 155),(R Z2645 u123 123),Z287⟩,⟨(R (R Z593 u74 74) u80 80),(R u96 (R Z1657 u80 80) 96),(R u57 Z2919 57),(R (R Z593 u74 74) u80 80)⟩,⟨(R u26 Z873 26),(R u56 Z2030 56),Z3351,(R u26 Z873 26)⟩,⟨Z1051,Z2369,Z3817,Z1051⟩⟩,⟨⟨(R u7 Z343 7),(R Z1472 u157 157),(R (R Z2748 u113 113) u125 125),(R u7 Z343 7)⟩,⟨(R Z647 u69 69),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z3010 57),(R Z647 u69 69)⟩,⟨Z909,(R Z2194 u171 171),Z3445,Z909⟩,⟨(R Z1123 u94 94),(R Z2408 u39 39),Z3958,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u56 Z1195 56),(R Z2484 u80 80),Z4045⟩,⟨(R u26 (R u10 Z452 10) 26),Z1568,Z2788,(R u26 (R u10 Z452 10) 26)⟩,⟨(R u7 Z723 7),(R u37 Z1885 37),(R (R Z3208 u94 94) u125 125),(R u7 Z723 7)⟩,⟨Z958,Z2258,Z3635,Z958⟩⟩,⟨⟨(R Z162 u3 3),(R u57 Z1248 57),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4141⟩,⟨Z529,Z1592,Z2850,Z529⟩,⟨(R u1 Z814 1),(R u101 Z1936 101),(R u96 Z3300 96),(R u1 Z814 1)⟩,⟨Z1008,Z2333,Z3745,Z1008⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1390 u89 89) u123 123),Z2683,(R Z295 u69 69)⟩,⟨Z599,Z1728,(R u57 Z2924 57),Z599⟩,⟨(R u26 Z879 26),Z2055,Z3375,(R u26 Z879 26)⟩,⟨Z1058,(R Z2376 u106 106),Z3824,Z1058⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z1497 u94 94) u125 125),(R u56 Z2757 56),(R u71 Z363 71)⟩,⟨(R u10 Z658 10),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z3014 57),(R u10 Z658 10)⟩,⟨Z917,(R (R Z2219 u105 105) u123 123),Z3475,Z917⟩,⟨(R Z1128 u94 94),Z2418,Z3974,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1209,(R u57 Z2490 57),Z4057⟩,⟨Z493,(R Z1574 u32 32),(R Z2800 u120 120),Z493⟩,⟨(R u71 Z745 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z3232 u64 64) u191 191),(R u71 Z745 71)⟩,⟨(R Z969 u67 67),(R u37 Z2278 37),Z3645,(R Z969 u67 67)⟩⟩,⟨⟨Z184,(R u26 (R u10 Z1305 10) 26),Z2613,Z4157⟩,⟨(R Z541 u67 67),Z1598,(R u56 Z2869 56),(R Z541 u67 67)⟩,⟨(R Z833 u145 145),(R u101 Z1941 101),Z3319,(R Z833 u145 145)⟩,⟨Z1019,Z2345,Z3753,Z1019⟩⟩,⟨⟨(R u71 Z320 71),(R u96 Z1425 96),(R (R Z2699 u120 120) u124 124),(R u71 Z320 71)⟩,⟨Z626,Z1754,(R u57 Z2928 57),Z626⟩,⟨(R u26 Z884 26),(R u57 Z2080 57),Z3386,(R u26 Z884 26)⟩,⟨Z1083,Z2383,Z3939,Z1083⟩⟩,⟨⟨(R u71 Z370 71),(R u26 Z1507 26),(R u56 Z2764 56),(R u71 Z370 71)⟩,⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z1831,(R u57 Z3111 57),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z924,Z2223,Z3505,Z924⟩,⟨(R u7 Z1143 7),(R Z2430 u103 103),Z3987,(R u7 Z1143 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1165 71),(R (R Z2456 u64 64) u176 176),Z4001⟩,⟨(R u10 (R u1 Z396 1) 10),(R u26 Z1519 26),(R u56 Z2769 56),(R u10 (R u1 Z396 1) 10)⟩,⟨Z705,(R (R Z1844 u52 52) u164 164),Z3158,Z705⟩,⟨(R Z940 u3 3),Z2232,Z3603,(R Z940 u3 3)⟩⟩,⟨⟨Z155,(R u96 Z1222 96),(R Z2511 u33 33),Z4112⟩,⟨Z503,(R u96 Z1583 96),(R u56 Z2811 56),Z503⟩,⟨Z765,(R u37 Z1910 37),Z3257,Z765⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R Z2299 u173 173),Z3668,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z247,Z1358,(R (R Z2641 u113 113) u123 123),Z247⟩,⟨Z551,(R u96 (R Z1654 u94 94) 96),(R (R (R u56 Z2883 56) u64 64) u184 184),Z551⟩,⟨(R u26 Z866 26),(R u56 Z2025 56),Z3325,(R u26 Z866 26)⟩,⟨(R Z1046 u5 5),Z2358,Z3769,(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 Z340 7),Z1447,(R u37 Z2716 37),(R u7 Z340 7)⟩,⟨Z635,Z1773,(R u60 (R u57 Z3001 57) 60),Z635⟩,⟨Z902,Z2188,Z3424,Z902⟩,⟨Z1106,Z2394,(R (R Z3951 u42 42) u106 106),Z1106⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1182,(R (R Z2461 u64 64) u176 176),Z4038⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1564,Z2773,(R (R (R Z436 u74 74) u89 89) u105 105)⟩,⟨(R u7 Z716 7),Z1869,(R (R Z3183 u58 58) u190 190),(R u7 Z716 7)⟩,⟨Z948,(R u60 Z2242 60),Z3613,Z948⟩⟩,⟨⟨Z159,(R u57 (R u26 Z1242 26) 57),(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R Z4135 u42 42) u106 106)⟩,⟨Z522,(R u96 Z1588 96),Z2824,Z522⟩,⟨(R Z781 u32 32),(R u101 Z1933 101),(R Z3262 u123 123),(R Z781 u32 32)⟩,⟨Z1000,(R (R Z2325 u105 105) u125 125),Z3701,Z1000⟩⟩,⟨⟨Z289,Z1384,(R (R Z2646 u113 113) u123 123),Z289⟩,⟨(R (R Z595 u74 74) u80 80),(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u57 Z2920 57),(R (R Z595 u74 74) u80 80)⟩,⟨(R u26 Z875 26),(R u56 Z2031 56),Z3352,(R u26 Z875 26)⟩,⟨Z1053,Z2370,Z3820,Z1053⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1494 u89 89) u94 94),Z2753,(R u7 Z344 7)⟩,⟨(R Z649 u69 69),Z1799,(R u57 Z3011 57),(R Z649 u69 69)⟩,⟨(R Z912 u90 90),(R Z2195 u171 171),Z3469,(R Z912 u90 90)⟩,⟨(R Z1124 u94 94),Z2409,Z3959,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u56 Z1198 56),(R Z2485 u80 80),Z4048⟩,⟨(R u26 (R u10 Z454 10) 26),Z1569,Z2797,(R u26 (R u10 Z454 10) 26)⟩,⟨(R u7 Z725 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3211,(R u7 Z725 7)⟩,⟨Z961,Z2267,Z3639,Z961⟩⟩,⟨⟨(R Z163 u3 3),(R u57 Z1250 57),(R Z2590 u113 113),Z4142⟩,⟨Z531,Z1594,(R (R Z2855 u103 103) u120 120),Z531⟩,⟨(R u1 Z817 1),(R u101 Z1938 101),(R u96 Z3306 96),(R u1 Z817 1)⟩,⟨Z1011,Z2339,Z3746,Z1011⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1391 u89 89) u123 123),Z2689,(R u7 Z304 7)⟩,⟨Z618,(R (R Z1734 u33 33) u42 42),(R u57 Z2925 57),Z618⟩,⟨Z880,(R (R Z2058 u103 103) u120 120),Z3382,Z880⟩,⟨(R Z1072 u69 69),(R Z2378 u106 106),Z3854,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2758,(R u71 Z364 71)⟩,⟨(R u10 Z659 10),Z1818,(R u57 Z3015 57),(R u10 Z659 10)⟩,⟨Z919,(R (R Z2220 u105 105) u123 123),Z3488,Z919⟩,⟨(R u7 Z1135 7),Z2420,Z3978,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u96 Z1210 96),(R u57 Z2493 57),Z4059⟩,⟨Z496,(R Z1577 u32 32),(R Z2802 u120 120),Z496⟩,⟨(R u71 Z746 71),Z1905,(R (R Z3233 u64 64) u191 191),(R u71 Z746 71)⟩,⟨Z970,(R u37 Z2281 37),Z3651,Z970⟩⟩,⟨⟨Z185,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R Z2615 u52 52) u179 179),Z4161⟩,⟨(R Z544 u67 67),Z1605,(R u56 Z2875 56),(R Z544 u67 67)⟩,⟨(R u65 Z840 65),Z1957,Z3321,(R u65 Z840 65)⟩,⟨Z1020,Z2349,Z3754,Z1020⟩⟩,⟨⟨(R u71 Z321 71),(R u96 Z1426 96),Z2700,(R u71 Z321 71)⟩,⟨Z628,Z1757,(R (R (R u57 Z2929 57) u58 58) u185 185),Z628⟩,⟨Z887,(R u57 Z2083 57),Z3388,Z887⟩,⟨Z1089,Z2385,Z3940,Z1089⟩⟩,⟨⟨(R Z386 u80 80),Z1509,(R u56 Z2765 56),(R Z386 u80 80)⟩,⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R (R Z1839 u52 52) u164 164),(R u57 Z3112 57),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z926,Z2228,Z3519,Z926⟩,⟨(R u7 Z1145 7),(R Z2432 u103 103),(R (R Z3990 u42 42) u106 106),(R u7 Z1145 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425682 ok2425682)
