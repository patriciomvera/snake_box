import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1724139 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362705964) (lf 155653) (lf 155653)) (lf 30239724199971) (lf 8707854109071898083468) (lf 3187075)) (node (node (lf 1433735) (lf 14228676692) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 14564270233) (lf 3375413)) (node (lf 118208171548823) (lf 12416639129) (lf 59930162274341) (lf 3506533)) (node (lf 12819095707) (lf 117111747322053) (lf 68726792429645) (lf 1015815))) (node (node (node (lf 4630618117) (lf 786484) (lf 4630618117) (lf 4630618117)) (lf 26940786663433) (lf 14027399313) (lf 3195149)) (node (node (lf 14027071633) (lf 14362935368) (lf 14027071633) (lf 14027071633)) (lf 11879702701) (lf 53332555817045) (lf 3350935)) (node (lf 101715631349911) (lf 103916399599773) (lf 108203214782563847118798886) (lf 3424627)) (node (lf 53330676293657) (lf 127008023060679) (lf 13503516619794991923246) (lf 116558433779736))) (node (node (node (lf 1122439) (lf 126456051843126) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 12544200349672429731908) (lf 3326231)) (node (node (lf 29138736029715) (lf 1015887) (lf 29138736029715) (lf 29138736029715)) (lf 12550856883) (lf 121510666272924) (lf 3244363)) (node (lf 120407060603027) (lf 69823216672815) (lf 15638257893) (lf 3441023)) (node (lf 15235113123) (lf 119310502125705) (lf 811059) (lf 116558702215196))) (node (node (node (lf 110511187435657) (lf 548928) (lf 110511187435657) (lf 110511187435657)) (lf 97318390243469) (lf 972895731106496662) (lf 3227943)) (node (node (lf 117108257235091) (lf 15435874400) (lf 117108257235091) (lf 117108257235091)) (lf 11437512784544503480342) (lf 12986944728738332016672) (lf 3359067)) (node (lf 8117414157133615890572) (lf 581699) (lf 1908905) (lf 524295)) (node (lf 95119098552483) (lf 1925339) (lf 15571026104) (lf 13892911144)))) (node (node (node (node (lf 1106053) (lf 11543740460) (lf 1106053) (lf 1106053)) (lf 100616656707747) (lf 778319) (lf 3260675)) (node (node (lf 1187857) (lf 1597536) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 6241869907) (lf 3506485)) (node (lf 118209782210711) (lf 1414164371814629418) (lf 13134568224772871192612) (lf 3457383)) (node (lf 14966841503) (lf 125907571875973) (lf 13429788191944845393964) (lf 85772107743256))) (node (node (node (lf 10000343173) (lf 1032244) (lf 10000343173) (lf 10000343173)) (lf 10920940888539839889416) (lf 5704933395) (lf 3244303)) (node (node (lf 1543675923) (lf 13422788680) (lf 1543675923) (lf 1543675923)) (lf 11879686289) (lf 53332555767885) (lf 3473729)) (node (lf 7969714099905612644488) (lf 35738356244535) (lf 128108608413863) (lf 3187075)) (node (lf 88521357631641) (lf 1646665) (lf 1958125) (lf 126454038577176))) (node (node (node (lf 1122313) (lf 12482797626) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 119311307530437) (lf 3473689)) (node (node (lf 29139004497941) (lf 14363033684) (lf 29139004497941) (lf 29139004497941)) (lf 12550824083) (lf 12913153249393756454942) (lf 3178833)) (node (lf 10478164982626875818004) (lf 105015911309471) (lf 1908967) (lf 10200743943)) (node (lf 55528088969251) (lf 8560262142083443769480) (lf 2056403) (lf 126454307012636))) (node (node (node (lf 7379454313395251101828) (lf 1695808) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707655931444491223180) (lf 53332287332425) (lf 3424553)) (node (node (lf 117108257235077) (lf 15301836900) (lf 117108257235077) (lf 117108257235077)) (lf 101717107859607) (lf 7181475939) (lf 3318163)) (node (lf 6375612447) (lf 1630403) (lf 7449976939) (lf 1695751)) (node (lf 125905692598437) (lf 6241787981) (lf 208915598770268) (lf 125355600674856)))) (node (node (node (node (lf 1204359) (lf 524340) (lf 1204359) (lf 1204359)) (lf 127005338427555) (lf 1827023) (lf 3350935)) (node (node (lf 5436088337) (lf 15436636262) (lf 5436088337) (lf 5436088337)) (lf 35737416622125) (lf 14967087323) (lf 3424567)) (node (lf 48929945346069) (lf 138001528610971) (lf 1062977070778040516) (lf 3195245)) (node (lf 53328528793625) (lf 125908377182341) (lf 15906676941) (lf 100065759117336))) (node (node (node (lf 11074183301) (lf 13087719478) (lf 11074183301) (lf 11074183301)) (lf 101716168335497) (lf 14698586323) (lf 3457297)) (node (node (lf 5570224147) (lf 1753167) (lf 5570224147) (lf 5570224147)) (lf 3691421747) (lf 68725987057693) (lf 3178821)) (node (lf 7969822190145161560200) (lf 35738356211759) (lf 1071984270166999206) (lf 3416479)) (node (lf 1335331) (lf 57729796874249) (lf 1941681) (lf 94568469331996))) (node (node (node (lf 40133852274697) (lf 13893058618) (lf 40133852274697) (lf 40133852274697)) (lf 1053937981860438178) (lf 990910679573217476) (lf 3244315)) (node (node (lf 46732801155093) (lf 14228095060) (lf 46732801155093) (lf 46732801155093)) (lf 1387137825643986964) (lf 53332690051161) (lf 3227987)) (node (lf 121506572230805) (lf 105015575691422) (lf 15638257833) (lf 11275395112)) (node (lf 55528357437477) (lf 1695949) (lf 1728691) (lf 11274715176))) (node (node (node (lf 95118293049477) (lf 15301640256) (lf 95118293049477) (lf 95118293049477)) (lf 1433647) (lf 119311441764553) (lf 3260715)) (node (node (lf 1237015) (lf 1032316) (lf 1237015) (lf 1237015)) (lf 7010591510958326464662) (lf 15504023779) (lf 3440993)) (node (lf 4228112407) (lf 46734412161093) (lf 13355938164705535475754) (lf 1753095)) (node (lf 1026915284316102818) (lf 7315497029) (lf 208915598770268) (lf 11543150636)))) (node (node (node (node (lf 1597603) (lf 647220) (lf 1597603) (lf 1597603)) (lf 8486322024707295297670) (lf 53331750363153) (lf 3514795)) (node (node (lf 10805715081) (lf 1597566) (lf 10805715081) (lf 10805715081)) (lf 35737416572945) (lf 16846151899) (lf 3359035)) (node (lf 10330573011789929414664) (lf 9224227824150620029082) (lf 1062977070777794724) (lf 3342703)) (node (lf 35736342732817) (lf 8412670172895966150788) (lf 1067481769849749676) (lf 13087473688))) (node (node (node (lf 73735) (lf 116560447045686) (lf 73735) (lf 73735)) (lf 8560118005452542083208) (lf 14698569875) (lf 3277077)) (node (node (lf 10403094675) (lf 15301640271) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 105180088500219139439820828) (lf 3408201)) (node (lf 10404369013426501148690) (lf 69823350956063) (lf 57731273498697) (lf 3539325)) (node (lf 2886000675) (lf 99135754527527676485877768) (lf 974947) (lf 10469507100))) (node (node (node (lf 92919001325701) (lf 125356808634426) (lf 92919001325701) (lf 92919001325701)) (lf 11068532859376786243596) (lf 990910679573102740) (lf 3490077)) (node (node (lf 83417800140907063963435012) (lf 15436791910) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11437260579116744491030) (lf 53332689952801) (lf 3424597)) (node (lf 6936696433977169445004) (lf 1441187619047604256) (lf 15638241481) (lf 12214255623)) (node (lf 29140078338053) (lf 1794255) (lf 7986798647) (lf 11274838056))) (node (node (node (lf 9961593105864873607174) (lf 13422362691) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 14564384921) (lf 3178801)) (node (lf 10256632915856606773254) (lf 855785096552431766) (lf 15504007331) (lf 3375461)) (node (lf 10805829783) (lf 55531042086981) (lf 9224444023324234498218) (lf 15301640199)) (node (lf 30239321546787) (lf 14832738501) (lf 1720444884563640382) (lf 109962706092076))))) (node (node (node (node (node (lf 286725) (lf 11543511084) (lf 286725) (lf 286725)) (lf 56628540137507) (lf 1695823) (lf 3195139)) (node (node (lf 1433759) (lf 1753155) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 977398781112287384) (lf 3391797)) (node (lf 118209782161559) (lf 12416524441) (lf 13134568226422340206660) (lf 3539301)) (node (lf 14966579355) (lf 125907840344261) (lf 68726792429613) (lf 1106044))) (node (node (node (lf 2483200005) (lf 15301640244) (lf 2483200005) (lf 2483200005)) (lf 26940786647049) (lf 941365585509941392) (lf 3244301)) (node (node (lf 14027202705) (lf 13422559304) (lf 14027202705) (lf 14027202705)) (lf 11879702697) (lf 68725987057755) (lf 3375425)) (node (lf 119307817394327) (lf 12685099164) (lf 108203214755541699262988326) (lf 3539315)) (node (lf 53330676293649) (lf 7896134315035445444742) (lf 16040943847) (lf 14362542104))) (node (node (node (lf 1237127) (lf 12214829110) (lf 1237127) (lf 1237127)) (lf 10994736881380318601250) (lf 12544200349672429731860) (lf 3375385)) (node (node (lf 46730922074131) (lf 1695868) (lf 46730922074131) (lf 46730922074131)) (lf 12282388643) (lf 1826911) (lf 3260747)) (node (lf 120409073885339) (lf 69823216672799) (lf 15638257893) (lf 3473791)) (node (lf 8338730055520019054755) (lf 128106595147913) (lf 679987) (lf 14362574876))) (node (node (node (lf 110512261243017) (lf 1597504) (lf 110512261243017) (lf 110512261243017)) (lf 130303739076749) (lf 999917878962077846) (lf 3309863)) (node (node (lf 117108525670547) (lf 1015904) (lf 117108525670547) (lf 117108525670547)) (lf 101717107957927) (lf 12986944727638820388896) (lf 3277149)) (node (lf 2214846491) (lf 680003) (lf 15638012073) (lf 1105984)) (node (lf 125905424130211) (lf 1053962173398220994) (lf 16846250171) (lf 116559507521576)))) (node (node (node (node (lf 1204357) (lf 11543756844) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 909391) (lf 3285391)) (node (node (lf 3288473613) (lf 15301640259) (lf 3288473613) (lf 3288473613)) (lf 16040583343) (lf 6241869851) (lf 3522869)) (node (lf 6715326495144419672198) (lf 1414164371814629402) (lf 13134568226422339960868) (lf 3539303)) (node (lf 1318945) (lf 125908377247941) (lf 15906726117) (lf 92369177608216))) (node (node (node (lf 11074084997) (lf 102266795671606) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331913224) (lf 6107586579) (lf 3260687)) (node (node (lf 1812111379) (lf 13422805064) (lf 1812111379) (lf 1812111379)) (lf 11879653521) (lf 68725987057749) (lf 3506497)) (node (lf 7969822190145161576596) (lf 35738356244527) (lf 131407143526599) (lf 3219847)) (node (lf 88521223381137) (lf 44535120453701) (lf 1958065) (lf 10201563160))) (node (node (node (lf 22541666164741) (lf 13087752250) (lf 22541666164741) (lf 22541666164741)) (lf 129204227498147) (lf 117112149942421) (lf 3490073)) (node (node (lf 46731190542357) (lf 14227865684) (lf 46731190542357) (lf 46731190542357)) (lf 169328347856932) (lf 12913288357382577569822) (lf 3211601)) (node (lf 10478164982626875817996) (lf 105015844192430) (lf 15638257865) (lf 10201653272)) (node (lf 29140078338083) (lf 8560262142083443753096) (lf 2056371) (lf 10469998620))) (node (node (node (lf 9887797121270329483268) (lf 14227767360) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707709976289488486540) (lf 53332287332377) (lf 3457321)) (node (node (lf 117108525670533) (lf 15301853284) (lf 117108525670533) (lf 117108525670533)) (lf 105015642841255) (lf 6778806307) (lf 3342687)) (node (lf 2080595991) (lf 1728707) (lf 7315742819) (lf 1695879)) (node (lf 125905424130181) (lf 7315529805) (lf 25502392428) (lf 126455112319016)))) (node (node (node (node (lf 1335431) (lf 548916) (lf 1335431) (lf 1335431)) (lf 127005875298467) (lf 1958095) (lf 3416479)) (node (node (lf 5436219409) (lf 1015875) (lf 5436219409) (lf 5436219409)) (lf 35737416622121) (lf 14832853203) (lf 3473719)) (node (lf 48930482233365) (lf 138001260044443) (lf 1062977070778040484) (lf 3309933)) (node (lf 53330676293663) (lf 8412670172896167502018) (lf 15906676909) (lf 102264782405656))) (node (node (node (lf 13221666949) (lf 109963377180726) (lf 13221666949) (lf 13221666949)) (lf 128104447402121) (lf 14295916691) (lf 3490067)) (node (node (lf 5570256915) (lf 1753295) (lf 5570256915) (lf 5570256915)) (lf 3959857203) (lf 68725718556749) (lf 3227973)) (node (lf 50029859659795) (lf 35738356211743) (lf 1044962122311188646) (lf 3441021)) (node (lf 2617548835) (lf 99135754527527676485877828) (lf 1908913) (lf 10469408796))) (node (node (node (lf 40134926016521) (lf 116560715481146) (lf 40134926016521) (lf 40134926016521)) (lf 1417261) (lf 990910679573217428) (lf 3277083)) (node (node (lf 29139004465157) (lf 14228111444) (lf 29139004465157) (lf 29139004465157)) (lf 169328347742228) (lf 53332690051153) (lf 3277139)) (node (lf 121508719730843) (lf 35738356162593) (lf 1908965) (lf 11543085063)) (node (lf 29139809902597) (lf 1679555) (lf 137454121795762) (lf 100066832859176))) (node (node (node (lf 112711552966797) (lf 15435874368) (lf 112711552966797) (lf 112711552966797)) (lf 3288719403) (lf 14564384981) (lf 3309867)) (node (lf 17044108140563) (lf 855785096552530086) (lf 15772459235) (lf 3490145)) (node (lf 6375596055) (lf 55530505183301) (lf 16040960235) (lf 1753223)) (node (lf 1026913085091496068) (lf 7315628109) (lf 69826975096895) (lf 100067101294636)))) (node (node (node (node (lf 873787397950718084) (lf 1695796) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 12396576851988690042896) (lf 3547567)) (node (node (lf 11879456905) (lf 13422420040) (lf 11879456905) (lf 11879456905)) (lf 11215841098488869093392) (lf 14967070875) (lf 3391803)) (node (lf 10330573015638421454856) (lf 9224227824150619963546) (lf 1892455) (lf 3482023)) (node (lf 53330676293661) (lf 1630279) (lf 1957999) (lf 109961363914776))) (node (node (node (lf 188423) (lf 14362787894) (lf 188423) (lf 188423)) (lf 8560118009301034123400) (lf 1744981) (lf 3211543)) (node (node (lf 10403111059) (lf 15302516836) (lf 10403111059) (lf 10403111059)) (lf 3691405347) (lf 121510733455517) (lf 3424585)) (node (lf 87421711769747) (lf 69823216705591) (lf 57731273498665) (lf 3359103)) (node (lf 11208532131) (lf 99135754527527676485861384) (lf 974931) (lf 10469531676))) (node (node (node (lf 110511187370117) (lf 126456320278586) (lf 110511187370117) (lf 110511187370117)) (lf 103915728511147) (lf 119311441649815) (lf 3522845)) (node (node (lf 83418980732527781374738436) (lf 1753212) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11437512784544503578662) (lf 12986944728738600517712) (lf 3473749)) (node (lf 8117414157133615939732) (lf 1441187619047604256) (lf 15638241449) (lf 12214919222)) (node (lf 55528894341157) (lf 1925327) (lf 1908953) (lf 13087604776))) (node (node (node (lf 1302673) (lf 1695811) (lf 1302673) (lf 1302673)) (lf 7449468971) (lf 14564368585) (lf 3211569)) (node (lf 100615582834835) (lf 855784546461073558) (lf 15772442787) (lf 3391845)) (node (lf 12819112095) (lf 55531042021381) (lf 1941613) (lf 15301927012)) (node (lf 30239724216359) (lf 15906480325) (lf 1720444884563509310) (lf 11543371820))))) (node (node (node (node (node (lf 286739) (lf 125355869110316) (lf 286739) (lf 286739)) (lf 88858040197222780681601030) (lf 663631) (lf 3227907)) (node (node (lf 1695919) (lf 1753283) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 1794139) (lf 3424565)) (node (lf 100615985488019) (lf 101717040758936) (lf 13134568226422340206628) (lf 3359079)) (node (lf 12819095703) (lf 125908377215173) (lf 68726792233005) (lf 1032199))) (node (node (node (lf 4630683653) (lf 15435874356) (lf 4630683653) (lf 4630683653)) (lf 57727649128457) (lf 1728595) (lf 3162383)) (node (node (lf 7674638256168252833928) (lf 125357748158536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 68725718605909) (lf 3408193)) (node (lf 119307280507017) (lf 12684984476) (lf 108203214782563847118569510) (lf 3252619)) (node (lf 87045020344130017658339344) (lf 8486430125394151096454) (lf 16040911023) (lf 10201333784))) (node (node (node (lf 1368199) (lf 12214845494) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 12544182333624451366932) (lf 3408153)) (node (node (lf 29139004465171) (lf 1032271) (lf 29139004465171) (lf 29139004465171)) (lf 12282388627) (lf 69825498701915) (lf 3293515)) (node (lf 981886983952621714) (lf 96114251522628260181950494) (lf 128108608659657) (lf 3506559)) (node (lf 1351717) (lf 8560262142083443769540) (lf 1666396739890462770) (lf 10469769244))) (node (node (node (lf 6198790635083801870468) (lf 13422362688) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6936768500368374268044) (lf 999917328870719638) (lf 3375401)) (node (node (lf 86321931657349) (lf 1032288) (lf 86321931657349) (lf 86321931657349)) (lf 101717107957911) (lf 1859683) (lf 3211615)) (node (lf 2214846487) (lf 811075) (lf 15638012073) (lf 1597575)) (node (lf 125905692565667) (lf 1679437) (lf 16846119099) (lf 14362673192)))) (node (node (node (node (lf 1335429) (lf 12214255668) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 1712335) (lf 3293443)) (node (node (lf 3288473609) (lf 15302418532) (lf 3288473609) (lf 3288473609)) (lf 8781505959783715651750) (lf 6376087579) (lf 3359031)) (node (lf 7895918115861830975622) (lf 1414162721943142426) (lf 130307497681061) (lf 3359083)) (node (lf 35736342749213) (lf 117111747289221) (lf 15906726061) (lf 94568200896536))) (node (node (node (lf 13221568645) (lf 12214337590) (lf 13221568645) (lf 13221568645)) (lf 101716168335525) (lf 12470404363979179180050) (lf 3293455)) (node (node (lf 3422724115) (lf 14227767375) (lf 3422724115) (lf 3422724115)) (lf 797232803100295312) (lf 53332555767837) (lf 3522881)) (node (lf 7969822186296669536392) (lf 35738356244511) (lf 131407143297191) (lf 3375485)) (node (lf 88521290514576) (lf 44535120453641) (lf 1941737) (lf 10201579544))) (node (node (node (lf 40133852209157) (lf 109963645616186) (lf 40133852209157) (lf 40133852209157)) (lf 129205167038635) (lf 119311307415701) (lf 3522841)) (node (node (lf 29138736029701) (lf 125358553464916) (lf 29138736029701) (lf 29138736029701)) (lf 169328347856916) (lf 122610177917086) (lf 3244369)) (node (lf 10478164982626875768844) (lf 105015844192414) (lf 15638257833) (lf 10469212167)) (node (lf 55528894275619) (lf 876635) (lf 1859795) (lf 10470015004))) (node (node (node (lf 9887797121271134789636) (lf 1753152) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8707709974640019669132) (lf 48933972287513) (lf 3522857)) (node (node (lf 702645114753925252) (lf 15436054630) (lf 702645114753925252) (lf 702645114753925252)) (lf 100617327796375) (lf 7181492323) (lf 3375457)) (node (lf 4228112411) (lf 1859779) (lf 7315742763) (lf 14227767303)) (node (lf 125905692565637) (lf 5436448781) (lf 25502392412) (lf 11275305000)))) (node (node (node (node (lf 1335443) (lf 1597492) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 1712209) (lf 3449251)) (node (node (lf 82209907429036952849055752) (lf 1597564) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416605737) (lf 16846135515) (lf 3506487)) (node (lf 10330320810210796666888) (lf 7010609527555859234970) (lf 1044961022799544484) (lf 3211631)) (node (lf 35736342732825) (lf 7822338331541218279556) (lf 15906480301) (lf 10201071640))) (node (node (node (lf 13221798021) (lf 12214460470) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034123428) (lf 14698602707) (lf 3178773)) (node (node (lf 82814444134824463330082835) (lf 786511) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187619) (lf 68725718556701) (lf 3227975)) (node (lf 10404224882845128286226) (lf 69823350956087) (lf 1071984270166769830) (lf 3473789)) (node (lf 2885984291) (lf 99135164195684672269221896) (lf 1712305) (lf 100066027552796))) (node (node (node (lf 40134926082057) (lf 14362820666) (lf 40134926082057) (lf 40134926082057)) (lf 26941055082509) (lf 972894631594852500) (lf 3326235)) (node (node (lf 46732801187861) (lf 1753184) (lf 46732801187861) (lf 46732801187861)) (lf 1499191) (lf 53332690051105) (lf 3375445)) (node (lf 121508719730837) (lf 175926223028272) (lf 15638241481) (lf 425991)) (node (lf 55528894308389) (lf 1794253) (lf 8523800679) (lf 102265856147496))) (node (node (node (lf 253969) (lf 1015872) (lf 253969) (lf 253969)) (lf 3288719399) (lf 119311441764505) (lf 3457325)) (node (lf 30238247673875) (lf 855785096552530070) (lf 15369789603) (lf 3514795)) (node (lf 6375858207) (lf 55531042054213) (lf 15772442795) (lf 786439)) (node (lf 1026915284316102788) (lf 14027432133) (lf 69826438225983) (lf 11543248940)))) (node (node (node (node (lf 1089541) (lf 14227767348) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 14027432137) (lf 3383707)) (node (node (lf 14026940553) (lf 13893173320) (lf 14026940553) (lf 14026940553)) (lf 11215908654132681342992) (lf 9224371956933029675162) (lf 3522875)) (node (lf 10330573015638421438472) (lf 9224218816401005428890) (lf 61029808365607) (lf 3359091)) (node (lf 35736342700049) (lf 12027628456416746422278) (lf 69826438324327) (lf 10201194520))) (node (node (node (lf 319495) (lf 12214599734) (lf 319495) (lf 319495)) (lf 8560118009301034107016) (lf 51132995625029) (lf 3227927)) (node (node (lf 7748434236364146507923) (lf 15435874383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405331) (lf 121510330736797) (lf 3162443)) (node (lf 102815008792731) (lf 69823216705583) (lf 57731273269289) (lf 3383707)) (node (lf 15235063971) (lf 114912455614661) (lf 974899) (lf 109961632350236))) (node (node (node (lf 110512261111941) (lf 12483264570) (lf 110512261111941) (lf 110512261111941)) (lf 103915460059301) (lf 999917878962176198) (lf 3178785)) (node (node (lf 83418980840616371454885892) (lf 1753214) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11437512784544503578646) (lf 12986944728738600517664) (lf 3490133)) (node (lf 8117414157133615939724) (lf 175926222913568) (lf 128108474212521) (lf 12482723847)) (node (lf 55528894275589) (lf 1794243) (lf 1908921) (lf 109962437656616))) (node (node (node (lf 1433745) (lf 1695939) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 119311307448473) (lf 3244337)) (node (lf 118207768879251) (lf 101717107875993) (lf 1876069) (lf 3424613)) (node (lf 14966595743) (lf 97926090784102505085681668) (lf 68726792478821) (lf 15435874311)) (node (lf 56628003282983) (lf 13758931085) (lf 1720444884026638398) (lf 13892943916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126455380754476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811120685952352403462) (lf 647239) (lf 3252619)) (node (node (lf 927837191354318982) (lf 786499) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 6376104027) (lf 3473717)) (node (lf 118209782145171) (lf 1531963) (lf 13134550210374361710628) (lf 3408231)) (node (lf 14966579351) (lf 117111478853765) (lf 13429720636300764741676) (lf 1106046))) (node (node (node (lf 4630814725) (lf 1015860) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331929636) (lf 6107603027) (lf 3211535)) (node (node (lf 1204243) (lf 126457259802696) (lf 1204243) (lf 1204243)) (lf 11879686313) (lf 68725718605853) (lf 3440961)) (node (lf 6789122479188201341064) (lf 1564735) (lf 108203214782563297027211302) (lf 3449251)) (node (lf 87046200935750735069642768) (lf 8486466157489704943750) (lf 1076488969238724782) (lf 125354526933016))) (node (node (node (lf 1630343) (lf 12482773050) (lf 1630343) (lf 1630343)) (lf 129204361732267) (lf 12544200349672429617172) (lf 3424537)) (node (node (lf 46732801122323) (lf 1695870) (lf 46732801122323) (lf 46732801122323)) (lf 12550824099) (lf 69825498701855) (lf 3342667)) (node (lf 1286173) (lf 105015911309487) (lf 128108608659625) (lf 3539327)) (node (lf 29139809902627) (lf 8560262138234951729288) (lf 2056419) (lf 125354795368476))) (node (node (node (lf 7379382255801213173892) (lf 647232) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488486564) (lf 1777753) (lf 3408169)) (node (node (lf 117108525703317) (lf 126459138850916) (lf 117108525703317) (lf 117108525703317)) (lf 105015777091735) (lf 6913040483) (lf 3244383)) (node (lf 4228128799) (lf 1614019) (lf 1925227) (lf 13422362631)) (node (lf 95119098552453) (lf 5436448837) (lf 138004414546106) (lf 11275075624)))) (node (node (node (node (lf 1597573) (lf 12482723892) (lf 1597573) (lf 1597573)) (lf 127005875314855) (lf 1695943) (lf 3326211)) (node (node (lf 3288604689) (lf 15435874371) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 12765570287955625000986) (lf 3408183)) (node (lf 1253401) (lf 105015911211163) (lf 130307497435301) (lf 3178861)) (node (lf 35736342749209) (lf 125907840311429) (lf 130307900350637) (lf 10200973336))) (node (node (node (lf 10000375941) (lf 12214362166) (lf 10000375941) (lf 10000375941)) (lf 92919941079177) (lf 14430150867) (lf 3326223)) (node (node (lf 1812127763) (lf 14228774996) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 68725987057741) (lf 3547567)) (node (lf 7969822190145161576584) (lf 69823350956091) (lf 1071984270166999238) (lf 3391869)) (node (lf 88521290481808) (lf 57729796874309) (lf 1941713) (lf 92369446043676))) (node (node (node (lf 22541666230281) (lf 12482895930) (lf 22541666230281) (lf 22541666230281)) (lf 129205167022243) (lf 121510330671253) (lf 3195163)) (node (node (lf 46730922074117) (lf 126458065109076) (lf 46730922074117) (lf 46730922074117)) (lf 1387137825643986964) (lf 122609909481630) (lf 3342673)) (node (lf 121506840682651) (lf 105015844126878) (lf 15638257865) (lf 11274616839)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 1859763) (lf 94569274638376))) (node (node (node (lf 95118293082253) (lf 786496) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488437388) (lf 53332287234073) (lf 3195179)) (node (node (lf 954846693886673028) (lf 15436071014) (lf 954846693886673028) (lf 954846693886673028)) (lf 105015642742935) (lf 6913024035) (lf 3408225)) (node (lf 6375596059) (lf 1613893) (lf 7449960491) (lf 14228185172)) (node (lf 774711505958748292) (lf 6241755205) (lf 208915598770268) (lf 11275321384)))) (node (node (node (node (lf 1597587) (lf 13422362676) (lf 1597587) (lf 1597587)) (lf 8486285992611741450374) (lf 53331750395977) (lf 3482023)) (node (node (lf 10805715085) (lf 1032259) (lf 10805715085) (lf 10805715085)) (lf 35737416605713) (lf 14832853147) (lf 3522871)) (node (lf 10330573015638421454868) (lf 9224227824150620029098) (lf 1062975421309026468) (lf 3285391)) (node (lf 53328528777241) (lf 8412634141899923931268) (lf 130307497500845) (lf 10201096216))) (node (node (node (lf 7231862348606289805445) (lf 13893025846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560081976655523119240) (lf 14430134419) (lf 3227925)) (node (node (lf 10134659219) (lf 1695840) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 68725718491165) (lf 3342663)) (node (lf 10404368998033204142098) (lf 69823350956079) (lf 1908841) (lf 3506557)) (node (lf 6644080675) (lf 99135754527523827993837576) (lf 1071986469257216176) (lf 102265050841116))) (node (node (node (lf 92918464454789) (lf 12483035194) (lf 92918464454789) (lf 92918464454789)) (lf 11068262641749675245580) (lf 990909030104334484) (lf 3440925)) (node (node (lf 46732801122309) (lf 15302574180) (lf 46732801122309) (lf 46732801122309)) (lf 65425170161687) (lf 53332690018337) (lf 3391829)) (node (lf 121508719730829) (lf 175926223028256) (lf 15638241449) (lf 1105972)) (node (lf 55528088969221) (lf 1925325) (lf 8523800631) (lf 11274813480))) (node (node (node (lf 385055) (lf 1032256) (lf 385055) (lf 385055)) (lf 4228259887) (lf 14564384969) (lf 3522861)) (node (lf 10256524826167014998022) (lf 828762948696850582) (lf 15772475619) (lf 3539297)) (node (lf 10805829787) (lf 55530236715013) (lf 16846250155) (lf 1106016)) (node (lf 1368103) (lf 14832771277) (lf 1720444884563640414) (lf 11543273516)))) (node (node (node (node (lf 1409392645) (lf 1753140) (lf 1409392645) (lf 1409392645)) (lf 22542605918217) (lf 14027432081) (lf 3178765)) (node (node (lf 11879587985) (lf 116561655005256) (lf 11879587985) (lf 11879587985)) (lf 97318524526761) (lf 1810525) (lf 3277119)) (node (lf 119307280507029) (lf 9224227823600260169882) (lf 108203214782563847118798918) (lf 3391859)) (node (lf 53328528744465) (lf 12027736546106338197510) (lf 69826438291503) (lf 13892780056))) (node (node (node (lf 581639) (lf 125356540198966) (lf 581639) (lf 581639)) (lf 1400875) (lf 46734814781461) (lf 3277079)) (node (node (lf 1220629) (lf 15436734566) (lf 1220629) (lf 1220629)) (lf 3959840787) (lf 121510666338508) (lf 3195211)) (node (lf 102814874558611) (lf 69823216705567) (lf 57731139051561) (lf 3408255)) (node (lf 11476983971) (lf 110514274869385) (lf 811091) (lf 10469629980))) (node (node (node (lf 92919001391241) (lf 12483280954) (lf 92919001391241) (lf 92919001391241)) (lf 103915728511141) (lf 999917878962176150) (lf 3178789)) (node (node (lf 86321931657363) (lf 15301640288) (lf 86321931657363) (lf 86321931657363)) (lf 11437512780695877238806) (lf 12986944728738600452128) (lf 3539285)) (node (lf 8117414155484147122316) (lf 565315) (lf 1908937) (lf 12483354682)) (node (lf 88255274378863047984037892) (lf 1925315) (lf 1777849) (lf 11274936360))) (node (node (node (lf 1302663) (lf 14227767363) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 14564368537) (lf 3309873)) (node (lf 100615985504407) (lf 12416639145) (lf 59930430971941) (lf 3457381)) (node (lf 10671579287) (lf 97926681079912863791333380) (lf 68726792478765) (lf 15436144742)) (node (lf 56628540153895) (lf 15906611405) (lf 3162371) (lf 116559775957036))))))
set_option maxRecDepth 524288 in
private def p1724139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27964f285ec85e3290c04382c1008601141784a4390a2290a533c2c10642299a534c2c114cf178c126831694cb1e2c0ea87a694c710fc2204a6183ee08ea32ec65d00f1069603c81a50cbb1894394865c94bf164c0f48518948f0354523462b8742118a18dc7170c550c5618d85cb062929760ea880494b70ac44e94a59892a125c18c40a58842029252bc2b1148d0e661b383988e0b1cf4382466b92b219ac167443f8b7e10fc2834a5581fa117a529c413081e14d24d0c2f505e603fc4d04a518b3617e2249c49309221172527c1db039e1fa2526c3e1097d292e278852e939f1554288405d80ba273a524c5bd0b7628b2523c61505992916078845e94871d7c0434a4181e2130c22f45a789e213cc2d34a3f83c209241324a3d8492070a51dc2b305a128e639985e88bff1ca42ff80068d671c943594a3784ea0b6a36bc73106de1b5c2204a358902159403183ca946711842318435099928c62a485e0945f23bc2ec8844945b0b3449b8442945715842f04a29896217b2363c6c7079d24ee166893b0229289e23580d114352896190885e944726e41694a218b26146250fc11b13b60d7250ec55f0bc1286e08e893b05990f0621783c084630bd411882fa943310641dc497585ee0bd414389748783117c1e084648db3284436c85ec8c9b15ec2c1864c8bdf17042f78a178dfe141250ac4810aca284e03183c689df13b427788fa942312ac2214a0f85620b2a506c1d505620b3a4fec37513f9282e16789718b86110a335c9710cd5279636c8442931308244af46ff93121bfa4bcc46f13c9192e4bc864a8c8f1c9c323464d84de202a30dc61b0c99189e31380788d1b24ec08e461d8d1a1874504c6a306ad281e039826c8c2f185c3354a05841e0bca334c6690455280e2a08512920f08ac1ad8669920e19a2500c10705ed1b0636083ce93ff06541ab493992721b5a4fec4e70a0527ee081846093f303444fbc46b0342045a4fac30313e711e42f049f181aa12b44f549ef8a0e16fc22249ed8a9223ba4f5c46906ea111a4f2c19713c927a617f87ee93cf11b44f2c0550239278e06884448dc7082417946c38dc6182e1e7860b0d852786039826e93bf17241c0847108a1277637a864a93b7241c32349d9856624aa4ebc9cb03d608e4289851507f600b41ca49d582060bda2a2c4f10742151429949b78a9e26da4e9c5d903fe0b6a4e8c03b007a0b7a4acc53b03fe089a34fc1a112b217aa0fac0d105a507c60f8800d03e90d1603c83450c561c5c34f49cf83d608e231ac09f010d036e00380db0bfe1ca431a49cd89e20e142a28514939707ac1c885149393168c27b852e938f062c1ab49c5866a0d5239dc73b0e7a1a024e1c9090e590a8e15180869383162c27985108d7b03a422a46018c021af41e749bf85660b2a4dec72b0c0526ee15982d1137324742f549b78742264c2e685328937060c24d84cc936b16f42fd49b38a0e240e48182ca8db31ccc342c7270db11856342861513631ccc2f649af8bae0cec16e46598cb2021c4d6c13d06920c6232cc2450cb1195e32b86150d0a0b4a4d5c3850a2126a609f8964934f1afc1e74659868e0c5a30cc6190cb12696124831c84b30a7c043425791f2195a121c25704b215b412149a392961cb24d0c20d010d267e49b8444933b0a9c0f4823c9337141c37f86170d0e0b4a4ccc4f10a21265e1ae868392d20b4a309c6830c26254a4cac2a70479264e1d084609323160c2f5498f864e0c7a4c6c30312e5262e23d85e08ceb096433a85ea93131c6c39a4987870a14524c2c20905860bda4c1c5650bc1260600d897f86ce0da41e3497d859e240c283497b8dfe1c6c36d49798dea1cda4bbc28112eb05ec0434973890217824b8c6170d0d0f26206840f0791196e30d865a8ceb1cd438d86748df71cc437d43f587920f1c1fa839892df12c40a6496d8c76193e395864e92d70a9c3fa496991ee1a92337c72b0cdd2206440801a92cf1dbc457808692cb10cc05e46fd8e4e1bf2425c84b0ebe006a338c6530e2e19c228ec51d0bf1258e4a586ec8ccb2424332496180f20f3c313872b0d7d257e17982f7030a04324aec36f08a9256e2e684490a292566488835c8de71bd4379495788fe17824aac4dd0e5f1cbc39886ee92a71a941ae4951885e118249fc93f0e751a5e30d8696929f156c289494d895a066c26e494b8e7a1cea382c7050a41252621985d2928f05fc05d810a928b10bc22f49438e821a463938690928310c42e9493f8e7a1a8a345c61b0d1524f6217845c8233046449dc68312731cc4322471d8b8a17b438e873d0e5924de36e868881c303842198452926b071411e49338c3a1094498c71d0b891ade037826e8c5f1adc308c0790c2218ba497c06f010d24b625884dc9257073c16540a580de0292494c1db0595249e2a989258b26144a491c1d5059524860d08356923f0b3448ec8f90e651b7630c86dc92370acc166491992220d5a48bc1a1122b0d5c489c5ed12231a94487c7310e5d1be637c890d8e7a1c12485c6a312131cf434649078e4e1a9a482c00700f2180c39586268c0f001c302c6070c09240e34389018e361bfa47fc2b105991ab630d86ac91fb1cc436b48fb800e0f3c30287250d8123e630a868491ef1cc4341430f86420c3c13548f58a9a083c11d43df87be006a479c38508a1) (ReplayFast.packedGroup 6 0x1ccc342844095a322d45684aed91460e8446a4aeb852a1a7a574c42908892b7e3618ade82e705940b984dc82c70cb41ab816306152b9e13c86be840f081c1144ae58b3a147a571c6c109d6181a570c74d0f76258256fcadd12c2063c19c835695bb0a4c19b83548a97152c56dc4f9042614c256cc29912c12b5e07c811a857f0afc1844ad58572274a14ec0790cfe0a72389c587079e1c4a569c785112e2582568c775110e2582361c299033a0d7225cc6c309712b3e0b5830a959b101420484da95970d8c1af844093a327443ac4ac98ff61d4c3fb8960958f06743064ac589ea0db2561c071006d2b060c78356857f0afc3034abf9186006400780170e35101e4578406957b03c417a4abb86860d043134ab98eb61b0255bc2b5056e074c3038a8a956b066c1ab4ab3865e2052558c4a109b900e601d803902352abe1b5836d0ba52ab6202840909c12aae1b1835f08892aa60c7832d06ad2a9e149832b06a92a960c78173022d26f6068891a891f109c25084c5091d0fbe4de80f886ff189431386b10c0610a4221844507de0dfa0b4c16702d217ea551c40b081217da550c36306ca194219fc4c7067d2a7e0e484eb087e194254cc7e115312a760688a9095370cbc2fd4a99801e006400b86d0952f1a941aa49cf8ab211dc2f0433f867e17ea1c1c383139d2a56024811c952725a41654407801e101a380c5070e061c0434586dd059e170c4f1488190d22202548c91b065e2a3a52ec1cf14b9184e309891a951f25a41ab410982121182546c1cf132d2a2e19b83390c192a26273853b0a091b6e36d89010a0d221640d8884950f07442824a85834206543e24a83906e006400780170e21042608484cd08b92a061438216940713c45014a7f8a660ba42304a7d86de141a47dc0c701ae23ea53dc4a109521b1a53cc41914ef105c44849ef88ee275e2a785e0934f07fc2738522913314fc1ba89ee8cbf003c32f48958a9e14c2448c4c5098e2582446c04f033e0472444c4290885221600c8017001e1c22440c019002e003c386487d928617e2431c6a511ee24aa425c0d1059919c609b8671048120c609b896d01ed205614a83548cbf006400b884a880f006432f439f880e18bc1cf47db8a2a144c1fd83948f33175c16d477f8962066c0a4477b864201bc13247738b92114a35bc3210d6d029612480a500311dbe1648a59097a04fc00b85e306311dae2f2849c8ecb13cc2e943dd85920b1c1ee475b856a0adc3034751827a0d2418a474b89d21942314c4c50d8e182c314860f09d6194239ec2c912c91cc6163831c8e57172422a47298f5e07543e3472785620b72392c2b105b5197e00b871e83bf17fc303865f0d8216040ef472384d609942c685930032003c0f9472190d2093400788690492093400b870c8cb30c8432c401b8eee006a38dc7830e351c5e3a587168e231d6c388470d8ec61c32384c7570e111c7e3b788808deb1dcc37a46e98efe1ba2370c77b0dc11b4e3c386d28da31d4436843e38ed60f8a1b4c04706d10e9e20783a68747103c1d143a5881e0e92350c76b0d410e7e203839e873b101c1ce439f86c20e7a1cec36107390f8e3b283e2803300641f1400f801e0f8a00bc01707c5006e444801a8e37225400d47178f32006a388c83100351c36431801a8e13205400d46f5910a006a374c89100351b86446801a8da7226400d46d18fb6006a350c87d00350f761ee801a86d30da400d436b86d6006a1e9c3d300350d9e1b3801a86db0db400d460f8d42183a32ac6a10ca919063508640879f1ba41e740798dd201e2003c6e9000d182638b8608885b1c9421646618e4a198231ec7250c7918de39286368d6b1c9435a46c58e56269a301c72b0c051abe39587108c431cac31046258e521892336c6af0cd919de35786768c631c9c31846bb8e4e1aea316c7310c591a6e398869a816b1bd405a40958e360252319c71b0e1115c639e8570891f1cf424745c58e461712318c7210b8918b638f85c48ae31c342b8448f8dc2123a216c6d1085918a6369842c879f1b141e740b58c6602d204ac631012901e631680788c4b189403c460d8c5201e2003c60d000d182630480068c1f183c00349a185fa26824bfc00f13ad196616086588d7f102c35f44ef86ca13ba1fac97f07e926de23b89b6935f0ae44d7499d8aae2672103c03d040d081601e8204885b0d8c216441b880a106a1bfc35f06fd168620585a08997102426544c9881213221bec35f06f90e7e01f839e873b00fc1ce40f9807603e207bc03b01ed169e20985a6872b0d9c1ca4069808201a2032c04100c9019e020806688471034211410d80860432085c0430215085e0228216842b011410a4219808a0862266c41109990e4e1b38392872f0d9c1cb44cf8822133a1d3c369074d0e8e1b483a2874b0da41d2449b8822126a4a3c043128d29d61d0852e94270e845094a738c7e0c6e18d8078937b001c4de863a948f12d45234a71856e0ad40e986068c07180c00349778496099a146c59b05191a76357869c8d331cf434c409f813e25da537c87103aa1f5a498c5e50631194639e893085430aa415080868c0b092418b40a58bc60c5a030c06101490d3609b80070c0a19421a5c34d01060d2a35fc3cf0b421afc395871494db117c2e6853094d7042417a497192e20b32521c91d05a5)) (q (ReplayFast.packedGroup 6 0x24ac1f9859d090e1c4a42cc847075a20ac42f833510ba175c4c687d51092216c4078b1d0e721d1c2f585ed0bf217ec1f98569090e2cec278885916322d3635f88f90d4e2b7259dc3ad1056217c42383350eba2134407887d0742215258ec2b10d5a1a2c34b8b4d06a921f62eb85330a5e07dc2cd887d0e4915162a783a10a8a13c458e8a02931b1d744268565131a1e4a3aec7930eba1f541818b3b14552d562ad85e096a715442f04b51894617b25a7c5ed0bd60fcc598c4a30d811d761d6882b10ba1d74423880f05621774598885710be175c19a8b4906ae1a8c352890911ee2d3616d821d05952d262eb82b116960b6c10e82cb0d0223e44a5873316912d2e3478691121e1d045a4c5ed09aa17ea598c3ad10562cc43af835496630eb441582b110ba1a9447b890f16320b2c42c81c516922cc42ec85eb10b615ec5014b49838a0eb441581f703fe216c2788a030b5214c2598c6a312120eb441587250ebf0cd442f475d8f26215c42a847907520eb4415885d0ebe1d74424884f0bc22cc45a488590a92216c1d2885f108e17640ff8335153e17b4429872d12a2242407882e09693215423c85530bc12d1e1aa835d16220cc40d18960966312ac429842f16612d162a185e096830a640d1835c967b03240ca868d8d1a0b4a59cc0bf093e114a59ac2d305962ade066875a9513189c30686030eb603041664a7781a217b439c87330d161a144b849e786ea18ba285c1d50e6a142a4edc385139a11640e280bf05a5255619b833912c124b62b2898a8db312ac36c485192aa17b23dbc68b05951cbe1ab89db0235197e39785ec8a4b065c49643b58aa214d21d8c28b069d0eb659a884d10ba217c4238b390f26215c0d0885515120b543ae884f076a197c2ed847310a612ac57885ed06721cb439c8737121a1ab430d86f306ba138c26e828f012617cc2fa8a8b0c7a21443ea87b700920eb41d888f50476216c0fb85248f6f1edc08e485180aa279c3dbc11b018603e232fc3b5166a213442e885f108e2ce43c988570342215454488510ebe1d74424884f0bc215242b0855310b60e943ea88590baa2c8c02a8a9f01e2214c08d842f127a190c32381090986252c35386f1090a17dc2fd84e115ba1b0c2ce8339082e25821dacb35109a211c59c879310ae068442e885f10aa2a243ae8849109e0bfc2ef87d5101e01541da8a1b023a191432388f70d4e0b4c49086c3156d0ed642b81a110be2cf4429842f00aa21443ae8849109e02fc064845308aa1edc24f83f909760dbc2f681090cbe1ce439987370736159c35686bb0de60ed456e86c314ee137259ac85d10be211c59c879310ae068442a8a890eba212442784770abe178440782ff0faa2cf4429842f168202fc066845308aa127c1c285ed10b21ce40ea86ad0d162cd416589210eb62a2a5a0c1a1167a214c217875d1092213c5a0849f095e128c479885903aa0b4c47c86a70e662b7c5a1c57d0bd52d062f68b3f96061cda59ec4ab01a217b439987370d0a2c0c2128a10930711dc4c14a71859a29c41694b3996722cee23c885496730c04428875f0bc2215408185490abe0e945914b378bd21cbc26d4b31893e12c422980e70f6d2a263af84671662215c59b85e10abe21341d28a8910a92cde2338a309663217c42e884706021e4c40782ff0faa17743ae8849109e2cdc42c81130bd617b42bd885708ce11ac2378b3110a626ac42641138e5a1ce44a586ad0d161b0c56e8b3b03a6071c08982cd0b7a1d6c3068a8b02d20d5a089c0c10226181c59c4b3b85a60b2c06681130eb62ce65458356966f1d74424884f03aa2cdc39c86ad0d160b4c16580cd02261d6c1ab86c315152cde0ea885d08ce1d74424884f0bd617b42be8581093e215c23584a310aa214c56f842f08a61a9405f88f705a52cd614c86c3132e1a9405f890f08a62cce24f85ec966313d42e6875f093e12c425587b710a6114c58a80e306d92cbe2f5833512312cb6161821305f52cae2738aee9653171c2894b2788c211740c380b702152c964a58a5096372c6c4904b2388c6118451985d1031229aa590c45b0a652bf6217845081d303a422a802d02592a26233846f08d21e4c57e885291f716fc28444a983aa2a22250c4a1095223ea58fc533163b06ec1444b1b92d20b3258cc2b1124518be068862e962f19443404b15872200c428c43df83ca07b41ef4b1389e214ca29ec0550a7a19a6334835c96230ccc587c19306ad289e0d08a26961b11cc49e441d883a10024bdc3750a7e27ac4bd850a84a30a0c1284b0b83ba0b3a584c2ab0e361816163860485570b2409f831884a306fc12842a385560a8a583c2b1066a0b724cfc6330d5118be0ea862f0b8216fc4cf82ce960b05240a6816d00d618843134701873a1ad4360462f83aa1c020fec5210a3e07f43174b0393ba1bcc08b8a4109b918be317839c960300cc1cb4aff8e560fe43b94afd8206254257dc2c3058a0d9a57cc2bb057a180a57bc5cd08a92bbe54385830e6b240439a85ea953f11a425585ed0e661bf4342872d06ea14fc4f5850315de11042c0857d0b8616ec214843f0d8e2a7c0eb860e950f160c54342898a6614bc14482148a070dd429f85030b7e110257ac30b015e1956184830b0ada04dc32a86c695df109c2528aef0bd92bce083843713252bc6255891695df) (q (ReplayFast.packedGroup 6 0x144a541c4bd09762a0a132c24504c929562f289df82860c6228fc43714a90fde23d88f287cb0cd4197882b0bc6179454185c707ca0e0c41f43e5978e11dc19a832f1056210c2f185e51506277c1fb81a107ca20d43ac882f06720cdc2e485ed10a21cb439c8737098613142f985f5121a1ab4379845d09c60e6c1d08bc309ce147c29d81b90126215a4efc49f0956277c41c43f7866a0cbc41588430bc6179454188350eb20ce419b846708de11ac5e3883310720e044ef8aff093e12f41fb80bf0f6a119c0d085ed0e721ab430d865b029205342af83cb0092215c08a808b015e2f2618d863f01f12f1e46e8bc5866a20ea5e1c8ef066a21025e0c8eb066a20fa5dfc7a71172222c3bc88e90fd2044c2f641c1858210bc4a88b0d0212010c24d85e51282124418f81c116110006000804b019a03e408a4bbd90fe22b43b681d512ce234c352833706721b0c3068ab70e722eee3458b34956f2d0c2f585ed0b02128c4b048f5837a084c596853301e22ada0c2c549042606f429982c3038a233443f88ad0eda21ac46888cb030a1f8c47a8b2d05e603c418087a1103a06844b3864511922ade1d0889f08de25ce02a811a92cf23dc48782d305962adc5ca48f59196152456d886b0b36084c0de8533058623d43d0830105ee040c4b9809a91eb0c9c46981c5034220742d2c3570d461a944a588f70bf216f416541859196152456d85ab11a221ac2d2821305860bfc33088f503c2061419387ff12ce264402f87390f421ab44904bb98abe262a5dbc1d3038e181a32ec5910b162afa0d3c65d034d26d64da89d2947b0b1c27c81e114792e362298b8d1715042e217893d164e061c5c5800b02152c1e2eb8b06976b0ac419a8b1a976716542c68abe9763050c0af4b9f849a16342d1857896ef050c3b54aab8b9a1442314caf70a2111f64d5838508fa2bda2aecaa10c510d861b0855c876b15441da4629881218a21bfcaab06fd2db65568b6c94f3102453c4b57807a2d5a448c40911211576204855c961317345cf45ff86be17fa570c32116112b4e4628ad292ff1efc57040a5858e02924bacb8912e9017602e897e876b0bfc1da4b638a8e2dda4c4c013131127f62ca8b62879314e44fe435986b20f221cfc2ff16a50e0e2c88382807f00fc1cf42858bc60a121d3c047074d0e9602383a4975f0c840b0815b00e204fc3694ba5918e003c5d24bad837e085a5d5c4d30881257605f895c9753093418e461d8c3a1c925bfc32916fd2e9e48e85f0974b231c00c80170da52e8e2558a768e03083c500455d898a1c0202ec55d00b92c4e05084009403151c589495f832e28021d1cb8912bd026e02383a280cf026c033823897430b04106834705e52e7e2288453006602dc1b64b9d80ae08f2580cb0d02120f542488b5d160211424c4c01513112e6e10785350b5608d25ccc949155d119621b810708c90ed61da85e0883310640d184e2972f0c8409f815e972b2d0c5a7418585ee06141794b938086011417c4b9183b60b425c7c90f0bd91cf609f873c8ae3272c1c8857109e62e3625e84bb001d2e2e22a845307f20e5a5c4c043008a0bda5c3c235005608ea4c4c2c313111b8e152805703ce08f2330c2c30dc515c64e580eb0b9a115a293c36f11fa278a1d8c57b0a21043605d810c840b083c29882f305ee06141d841b989ce175448689610c1a15f42ce85710cc2149c0dc82048b3f175419b859f0bf12e1630a82d0970715f42c086c6970312ac30a4abb8bae2aec31386e5898e17ea1ccc3e70a110d661e8840d081e0e641e242738812180c30386e509960cbc184835904e6022c306435383460d4c18481b504e624120bfc1a1050d04360bf810c96ff0ae44e989c3938617b25bec0e716b90e660168398951f2a3c1694b7b85860da24f3c46d0a7e279a5bac00b002a07ca04dc235013608e2295c20f0aa214ac5ba85ab04752de60cd8a018962214222dc2c514010ed61078551076a14c422d85cf05ed2dde27881eb03c60da42994b758082083c2a88a53076a14cc2e385cf09f20bdc1798aaf030a0a2c02b80868c6b05dc31a428780aa11bc08e42858bca2afa0e1c285050e070a5b9c7f3039e1f4a4bbc58d12ed2dc60ea82b701820b3a571c4e915c511d6081847512a1285e50b89908d63129c2f645ff8bfe1ac41be4b6f826205e4096499b88a6114405f836f13352db613b84e309ba024c0ba860c96d70cc43064b6984f209d429040c5818a0b325b3c1cd0c0d2d962d184f70a612d8e15389e09347268c2fc4b6188e617825aec42f08e6114a49fc3310666184431286790bda128c25786c7053621762bf85ea90af06841ae475d895617b21d6c857075a1d74407885d10a712ac2358a76875b214c42b83ad08e621521d6c855085e0eb23afc5fb127e24821d6c75d108e0eb4415880f03422d74352875f06ad2d7e0e682ca96bb0eb441582b110ba2d6e47b890f16712d6625184af0d892d5e0fd81f912092ce61668b390bd90ef61de85b69677068423584ab09b9258e2fd896309b921662178473161a2544593818708a6213624884cc819f030c0678602909302fc08a475d8eba21342af884910b1263658e884f8e7217b2424c85d108e217c1d6882b131a1f54424884f101e216e0ff83350bae0ac43928b1d0d1e1ce43a388f70bd617b42fc85fb1632) (ReplayFast.packedGroup 6 0x20dc1d6879f05820bd408188b286b30d6446140858a9202121acc7e1103606ec45b840f113a157c4c583590b3222ba207c8b7037622ec43d8769081e100c2088a9f0a9906ee40d86310aa614243f088c3118e21a445b81bb117e21ec20784030822216c41b83010f3e214c2a646318aa6230c45b840f0822206c2f0854d0b33214c3cf84791165142640d8553118622dc20784110a1215364578b0d11651426429879f13ea22ca232cb5f0c0d0f6e09f82ab05ce02f21ecc29510ad0f460d18610842b07fc16c420383ce2f2a017c1e7005e09ba00ac0150af60f6410188bb0b26085432e43c9852a240a10ac553037622fc3fe8869116e231c14a887b0ed2100c40d81cf0bd619d4396873912961ab4345859f06aa0d7416582d30672068c15a82b7003e2412101c20309fa0f6c1e88598810b103c04284130a5e294c27c82148407005410d857b081e0f642098bb3040622fc2a4852f09ca1422101c57b04b2206a00ac57b07b21f8400a8593176622ec2b088c710d2206c10185eb0e661bf4396890903ee086441b820f05fe22fc4598b6113060f244574203854e15844638869116e153445f8465040620da232c40f08220bfc11a8b8703c2119435042038bd61cb44a5859f0baa139c39c868b0d5a2424399887b0ed2100c48182b104322cbc5078b11160e18c4101808f03ba02c448243c98792227200ac0150fc1082614b8960802b1d44461857b10d21cc400a881a8377103c2098a4a802b0f6c1e88599118e15840fb857b0bd616c43968739116e2424356861b037608f400a8219106e08243508059005a1e7c28a81a11242173c193823180922d54233811b01e208c210cc2b1066a1e6200ac8c70ac2103c0428015129e20dc10c833509e221f24a7c40f082211920ddc57b0bd61ce4345840f082207140dd81eb141e1a8441b846588ca22ca3a8c57b07b60f4446185990ea207140f181eb0d42206c2f587390d16283c41b82ff08b622ca3a8c8c307b60f442cc88690aae15ec2d8875092231b1414882970c4d15362a68a52846b0bfc11a4903938a24442f54509881e10343f0881b03aa17ac39986fd0a0a142429f836f113a0f1423b88b28ea308d4398c2ff060620dc3cf88b7118e0684597466b83aa240c25443dd89ea078c4a7431196c2262c04d42e186aa24444c842638a9e29d20dec1bd001909260b88116814b233406887a6801b0c840098249014a0b8400687510621096639a84a8801b0b841908013049202941ee8263013e00340f0825904da04f44ea400d80260f7419080a505c20034131809f051e0c9c3eb87d3054204f40ac80bf0fa20d5428bc96911fd098e124826287bb0b8419080130492029418a813d06230a84131400d84920c840098311001a0c5409e82a086230b841908249014a098e2ca826a801b0b841908249014a00342ca826c801b004c04f828f064e070c190800d07ba09240528517038a098c188815d02b2127c05f8731102221c4439882d056219aa398cb8f152d0b861908013001a0f7412480a500321cc409e8be1002600341ee858d00310b6617085bd05b106f610580a50492004c00683dd0642098c49785e30032165413681bb03790a9639f85f8837b06f42a485ab0a61070e0528249002600341ee83211766070c136826b038a06ec0de81e1051e0a8409e875111e20c5442188270fda21d4193809f054a175c0ac88ed017e15245068531164a1a024eac3ff02b90a9619a82a492b324244a58b070ef729042fd4665860227522bccacb018e180a152c9590cca296a0e1c321002600341ee8249014a145c47440a5802600341ee832100e6070c052420b841628f212cc013147e0a9412c451783ca145c1364263858e09241908317063a06040e18013001a0f74150826285170924009800d07ba0c8414580a5062a01cc09e82a1147e24ba145c01303860a2c04f857903020a822bcc249002600341ee832102ba1cc425e80188a2f163c28b428b83860924009800d07ba0c84131c77b125d070e1248013001a0f7419082c700e601bc00c84fb0e62178c0c0865906a2070c14582630af11dee1248013001a0f7419082c703c228fc3bd8073003213ec39881c30302021a497c26b0b2a1c8a28bc59700310546228815108a90ff61248013001a0f7419082c717c60ff40f284f50386145c1c580190b1e1cc41368181125d145e27a81e508a2145c25e858f00310ff65f18249002600341ee832117160ff422884bd02a21cc400c43fd84920c841638013001a0e5c1fd83f907fa281c13581bd013e057418885d297c70924009800d07ba0c840528315097a01cc09e845107f62f86150826a97bf2b7455b4381870212f42284387870e03ac22a450f8bbe150c27882ff17be01141098be30a1e144401a8be08a1f143c2c985af17cb07bc01583ca97c7177c5ef8213008a150c278851507122f861b38af311a92f7e2a184f107522bb42994bdd819206544cb4bdb88f2120404d4bd986aa25a458c4a1980a62862526c3d714992f5e069875a934b133403d817d00d204a21eec321028617941ee89a497ab034422140c3818622225e9c0bf16b92f463038b4e979f07643ad424f849e1cc25e6c8f90e6626425e5c07104dd09fe2fd827f0bed2f1e0cf804f0235099e0e2858d04cd2f0e47e8a0a8e63178c3984aff8b16)))) (q (q (ReplayFast.packedGroup 6 0x286c58d82cd0da21f540288337067223e41fe89610e6621743e7426184c21fac45382ff125909861308b61081e0ab43ee42618aa2153c3ee40838fca23641cf883a8003020c1f4800104c2175c2ea8873105a21b4438847303aa15245b082ad10ca14fc209849f0a1f16f424ac6150595112e27b85e3173d104e239842f0b7216f45ae8451017e0dbc4be42ad88260e842224261800221d212fc47111e5020e1f480010bae1754439882d10da13c42a1847316c211141d080010baa21cc1f4886d0a862d8421784f10bae20b404185d305860b14171870d023314c41c885a90a21020e000886507d221b423985d510e6175c41684f10a862d84222886f08de21d402a842f0436172c08c845f0986126c24c895f099a1ee4041807b031205f417d8b2d0a5a112c1eb858b0846280c28885b7006a0ab412f82610e1a038c0ac444b88e6179c44084bd0ea104662a18b6109e216f407882e90a622d942d48a030a2207141c58881092a2d7416580bf023111164a882e90a650fa6000886b01a221d4437846b095629221d8c1c51405070659082f6814b02bc09b896d01f1000600085d511c215241d881c1014a00042dc85bd11aa10bc23983e911be075429f82cb1336101647c849f13610fa600085bd07d223e4165892b038a1e6440143e9802a13c405283b100022354239842f0bae20f445a88870eea1a9c39985eb0bda15ec24f83f3140614445ae803107160fa456f85670afe200c0f2801b058a041c00b85d30932117a1f4c015085e121435881090f8a011c071836704262d9400c43b18382029400083e91196279c46f84f10a8616ec2de80d1109611b434488f90dba1ccc22285eb06de0ec21f4c0010baa23820e0c0010baa238400085d70382235441e88a311be11dc2878b448383029400085d70b7a075416588f90d4e1ccc2f585ed1686160446a8775110e22d441e88a315da2b7c23b8485094a042421788ca822702fc0688630814b238c000c3e908d6029446880a507d211ac23784670bae1754089849f00020f840e0840487c30f8433a44059086236c476844b115100060d085bd01922c6c2f98001059a0cdc0e781d30d1223e44ee86190de61a9c0a684df06ba1b0c1f6840504462c1401d8114800316f40648b1b0be60ce41f4846f0342175c16787310d120a5414c89dd0c321bcc0a684df07da106c36686cb0c7a1884000806a88970e84084411387d2119c23780a50342043c22581131151112e05281c1885e236a089c5d508a602fc54883ad11da236c4c983a113de216417381c0814b00541f4846b08de119c0d085d70baa043c089844b093e12bc25184b1014a23e435387330a9a0d743618add12420eb414a832706721b245a18bbd159225fc0de875111061dc44588ade8ea32d7407180eb0e220da40e046c9907e239c46b88cd114a0e840e040a58b7a0b2c16681d50149112e10d85bd0bda2efc39c81d50f6d044e1f4846b08de175422588bd111e1df446c88cf114e044c21785998bda127c1fb444b802a13f41f4846b08de119c0d0821b021e16f45a2854309e20c142cc82cb0e621a2447c829513ba1a9c399854d124217ac2f683ad064e15ec24f84b11406144401a86c90ea226ac22587f911421ef45f181c101c60da23a8c8c901de2bcc44f46c98d922d7444f88f515e61c7a1f4c1a10baa043c2de83e9038a07543a887690fc220dc34f835d0af61a9447b82cd017e029450187fc906f175447683e903aa23a40e781c51406206e2c988088fc31da43a883e904461f8405f863107d207543a8876904461f8405f85d5021e02942cc87fd91b22d7446740a5817e02945ae88d68b33073c0e28a030af6164c2f587fb0fee1d4c2cc87388fc306842de8a1a8f33164c501476987d216f43b48223144d1da62de88570d4a23dc425475187d206842dd849f0ed21e640688bd50dbe1a14356861b0de2047426e82230ea11da61f481a10b7a03243b447998342127c3cc879f90a217b42f989188f33127c1f481c703a6073c2ea879f0f320eb23b4ca1b059a088c3b4479f834216f4548832f0a9a030435186a70d56224c34c86470de60c2c01c84dd091a18242638653026d0fa60d083e90e611e6633a85e311da202427b8b9e8ed31a2447c86f30d4e13743a8c5f306b51cc62de8a9306b91b2646488a111ae11ec1c2845887d31b240d085bd05961a2447c86f30d4e24842f984dd07d21382364c299052606842eb85bd05961a2447c89dd0de61a9c01c8aad12420ce42f98a8b0c4a138431e86c908360a1c02a80c115ad1a8631e80f88ceb23443e584bd09762afa318c8db16ba23422ccc68b0d5a16f449082cb0d862b7419c81d3038e2a222a6c32f06ad142616082f6882713e42e683a108e2264c49e810900861244584441186ea278a207c2ff0bc1103619389c6880706cc482435997ae0b4a0ddcbb70eb6031c166408581822eda00ac359002a1e7c1818301010a22fc41b881b0fc221a443d84031186216c4634015802a103c3f04015802a103420983590bba16dc14788c7118621a40dd88bb05fe0a9c41b87fd066a0b82207c81b10d222dc0d08015081a104c1ac85dd0b6e0a3c46181bb117621ec3b4840303aa259c4a9435990d206ec45d8015081a104c1ac85610b6e0a3c15387fd118622dc463858305c2240c193832f0d3e) (q (ReplayFast.packedGroup 6 0x3a429488370cc9104e46e85d511b110163d685d50f51046600083010f5a17543d487950f4a1e2c3d5811903df1e84255850f038a29942098a028233000418087ad0f4617543d487a50f1617742ef82ad0f3604643d3853f080904662ef800106021e8c21785b90d4a17543d4878b0bba13c422281190ba6104c50181c50a1e127c2588b5d0f12038c58a878b03de1c5c10981e516ca1e341c58ab30bca1e4a209c0010b7a15ec2c985eb0f1a0b8e209873883df13c44cc85150b2616a456d81ee823313c41718119106d22761c5899890fb277408b416b90a61e0a052c16b014921ee155871090d3173c1078533170e20da0bcc20f106e28020adc20d010d025e0ad815f02f2025c0d74381885e11c41c04837858a2dea3fec00f002e006437a47f9802e003c00c801a8fd700640f743e38836136a1c5c39107160f8c00b801906cd1f8627a85d28b2f0e2c2cb851887fb12f41fe47d593720b2a3dec0eb08ad1ede021804708c11dce45488e913ce23423b7c8ab0aca1fba2ecc35712ce1a92118c171023506f6118823c8003176400081bd11a6169642988e4837b00042d281bd0ed315843914731864e0d5a2d2c5a5000223922d2c5d900021fbc2d280010e6214dc2a988eb080a2372398c001037a1c8e5b088dc8bb3000447844138d1624aa1edc0bf07b510162de81d50596101420945b98b7a2d6a085c42f021611822bfca4f14ba1f3a1edc49f16b90b5e1c28aab07ed06f600088f10afe0bfc42288dd0bb223bc43b821b0bbe06f440588c5112e1e1408785bd11ca068442988d310b210bc1d088ab08de0b5c16582cd167207640e580bf01821ce439b8b5d0c0e1ab4379849f07b60d722bfc001037a202c3f781cf10ee0a5439881a111c906f600088f10bbe06f417f88450bb223bc2a888dd10ee086c46288970f0a043c2de88e50342214c4698859085e0e84455846f060e23ac16b82cd05962ce405f80cd0182073439c873716ba181c35686f3093e215c1edcb6d06ad0b5e23781a10d1223e44ee86a70e66215c1ab82d7127e014408d430783d213c449241bd837a177c2ee800111e221dc2de88e5060e1f34064891f14510c1e000885311a606843f785bd060e23ac0ea857f05961cc41d688f9051e005419085e30bca1ccc5d285eb00e612f41fe81f30c990c1e2e385bd0b26144c0e281e503da0b2c36988f901c61ccc5998772837b000447885bd037a1f3406482cd11f21ccc51488e4837b000408783050fde0c1c1ed8321075a000446e85dd0bbe23c443b87870b7a23940d088530afe234c475842f0b7206f212fc42f04bd0f6e00088dd0bba177c47888770f0e16f447281a110a6234c21785b907b60eb42bf88eb037b164c0de88ab074a0154237893d0212286c2488bd2837b26ac1c284f506da038c57b4015802a06f2006c01500191c7e00a8b8c8db3005449741c3802a070a145c015051518d600a86348ae300542b846cd802a2c8a151c0150545003e00a800e802f005400b46cb802a1dba364c0150e45006600a8018813f005404f4659802a2682178c01505e10a8600a82a08c6300544ba45cb802a28ca2ddc0150cb1021e00a808687b7005416081bd07b62aba2dcc42f00660e1c25d83a502110f6e16080e307b50c1e000810f060a1fbc18383ad0bba000447888770f0e239442988d30afe23ac27885930a22280c1c881e50da62bec4a4457f8342000446288970f0a16f40ea89bf12ce1cc434088f90d4a0a4c14c86990e66058c55b4307802a17742ef8001021e0c1416a87ef0f0e0b0432c80890afe22ac02a8307000223c443b88c5112e1e142de88e50342214c2378a1b11a602fc2dc88eb03aa259c39886a50c8a0a4c1ab811b02e20d122dcc4f10b2618a45cf894107162e922bfc10f060a00042ee85df11e215fc47282ad0b4b214c469457f80022372296c4f10b2626aa105c5970415104624d845e87fb03ac1c68458871f07b4105c38f0a31061600a8a59002e003c1f18aae810707340ef403388a200cc22940018bae000442185d70002020c41d84731072034441e84670309000604184670baa000446c8473119e238406888ed030b16ec36c4001830a0344000820f0aa20bfc0418467021e104423b826108b60eb410583fd10de21d45c0891a8823034404184670b76235436c88da830b0004107855105fe020c087841108e611dc1da845b0b56082c11a8b87030a1c7a208c00105fe083c2a888c911aa21b418881a1173614cc29a81c50b9e166c17983270b4900060418467000216ec3f287e70fda11cc3f180d10db10ff606885bb0b7a0cbc48d8b1b0d12228c46f86dd0821098610782ff08b60ed42a882c10a560702105c4f116c6017403340838bae020c105883901a216ec41e846b0db2210a105c5d50416020c46788e110a623b2105c00101060e7c3f187e710a61fb2051c09d014608ea041c0010bae175408785bd010610bc1308835105e1d6442087d3107a216442183a1105a20cc0d0846f0f3e127c25884af09462d7422887b5017e00cc0718a9114362c6c1668711075a014419b833911f2082c4b0873310ba1fca130c0010baa09843f583e98ac2103a130c0150baa00042eb808304c20ea421785bd073e1f7c3ec874f0fce1fb43eb81a108de1e7c24f84b1095e128c5ae84510f5e02fc01980e31522) (ReplayFast.packedGroup 6 0x28a44044189831221320c0c2990c19056e16081be824f12ac2f687390d5a073c4a981a30159049615986ad0d161a740e083568247135c1ab411f898a2ac207dc5d1106e27ea03ec8f50a99017e4bf84ed08f225c417e81ef00be047c4c2886d08f2236405f848108f2119c14187711106228448187c311b612b40cd8b790bda279439687330e6e16fc486894b0d0a1bcc2cf844709c629e41d783ab15c9017e23c81ef11b2017c4b8812501fe03ec021848108f20bf4141856100fa198437a812705da08e40f38122824f0bf432c86e31362048e40088a1038a07ac46b84e70a720dd428386fd0e66264446d407d80860bbc151823a80bf11e4436847912e207bc03e88d908f2056c40f82fd058a0bd419380110f86066c02f81270c62027c04481a880bf11e417e82c505ea0c9c17b820d0022002c23f84810092017c1178233010e0d240c083ad017a0acc2e684250fb6048a0d4c2fd0502120423c81c508ce0a0c3b8888311421f0c4b180d5095a06a4223844306e2170c168873b135106a636a86df0d0a252c32d86f1029a138c1f689a882b70bf416282f5064e0bdc1068011001611fc240847905f221540438127069204ec024822f046602f42e684250fb623641d6848108f2048c159881e8247119c14188a111ae139c29c83750c5a194435c873f0daa0eec5d585fa80fb25c417e898508f207bc37a805911b2048c4b882fd130a11e409385db00fa0bd42e782af0dea062c00e81a90b62119c23c847f11ae139c1d684810506207c3b8888311420bac3e184c5098e0354256815b13e2073436a86df0d321944356865b085209cc0a645b18ab6144c2d8823c80fb05ec03e834e8bb725c417e81270246261423c82c117120bd404f86f503520a062b0823c835307140f5815b890211e4141881f11421f0c46b853906ea27c427386da824725c417e898508f2048c02c86f4824725c417e82f9024e048c0d4815b0bb60a024d8c2a30479069e1ab8355011e0a440d3485585f226c2175c9c710aa0bac37649c7919225343e149b18352021a17cc05f0356049a175c94b1535056e5c9815b05f10a0616082eb069e0a0411d49a98bf2167c2ce889092c712b40cd896292e325c44d0c47910d925c64b884ed88f22352152c4ed0b3a18b4152498b962e26fa4b8c97108f2207a4b8c1ef12e225fe23c88dc92fb164c150826e92eb0b042848a8105e925c64b88479050525c623c87e5090211e4233896d8ee222c444188a111b6236425585ed0e5a1ce4399873712961ab434286f30b3e24b420c80ad0c4e18340e381d3176e15e42148a1092bf23dc47e8970850711fc464421785062eb20d2c27f09ba136c0b48091812206920dfc21705f606fc18b421785f60c5c141821692a70a541ae494f8152036a4a4c299151506360c681990c1924be5db8358925b0ce4587435986b20b2a44cc60d15160a4c1ad44eb84fe25820e0c9bf12360d540e981c089430dd437d88fd03aa141c45d889909d213ac25048bb86ea1bec47e8a6313d501ee0c984dc80d301ec03441ef91760bf41078bdb0aa207ba45dc479103e21b445d88dc924b17b447848bb9176235247ac969137d22ee47a87e48247048c45d48f591ea236a48fc0df01ca1c6a481c0df01ca1bd247ac47f17b6120423383b18ee222c444188a1119212ac54f85ed11ae1ce439b84f10a861ab4379852f15ba10642d483b10159231e0e7853f118d23ce16080fb1351231e57785830b821f52461c295151922fe0e788be8dcb0c841d640ad895617b439c868b0e5a252c16582d3015a0ad406b86030c0e189c54586e48383031c0e048bf937e25a455948bb835618c22f9cacf15e9172e0d0846b09562bc42f9885088230b1421b8107082202f20d6c4bb097a22120c1c4f9035905f62e58463030605f40ac48b78002207a0bcc13f017901762e7820f00ba05e2370c00f00321b8239ac49f09b91af61c886bc877300fc1dc44bf87f212fa282c7350a0922ce47885d7108522be47885d511d9229e07e812c913f039456148698606260a370c0170e2d199609581310202017c04345b9893e12c45ae80e70f7116ae1c8870c8a8b003c00b80190dc114d625d838a8a1f2edc5b54061855206ac03041ad842614ca03ec07d03590d4e4648469114107060c98352823306ac0984001823214ac22d8001038211e4287830316a5143e287852b945e17542eb88408a5321dc2eb882c8a1f143c42288e50fde00040e0845b0b7a23c429487390d162c64507892b11d607143cc880a8a5328a42f687cd093e12ac5be88d28a1f175c41e87d30002070422d88430a52143c0e281d516e61e6441f4529893e12ac258883916fa1ed2131c54509e216a4131445b91ba175c41d41c18f5a175c3c841198382046202ec54700b9070617f80010a52070423c840582061b3420783b58aa215941d241c1800214a417f84050aa2083c1da845b0a6a16ac2958869038114d6000839f080914a617f84130aa2083c3d1839f17b607be29985350b9e0bdc07d852a81d3040c0748b608233000408c81ef080a104c23c844582061b3450e83a483df04642a481ef13e615244ab88db0fca235446484ab088a143c0ea88d6888b15245a284f108fe2f6c29788c90b5212ac50181c50a1d07be2a480010f161e943d587a316c207ba074c42f08ea))) (q (ReplayFast.packedGroup 6 0x494090803f103e0d4401f800d104e00ac19a84c30a3e12ac0bc810f0eaa204c3ab88250202208c2a480d900c2205a06cc4ab066a11a406c868f0dde106410885e90e661a1437e85028423131c26284090afa160444886c703f6190416d82d9057a03da0bcc5530eae2094080859314060ebc4cc41018fe20eac2f6400d898e131420484c3066a043c41384ab0eaa204c08083a9001a208c29d81790d1e1a4c48786330bd2269c2be858106c100365bf83ad0a3e043c4e188130eaa146c19a89d3042a0af407880f708be18ec2e6843515f20e0c00e88850e12159c00686c50fe216141e4410190261d5428d84c3066a205c1d2846908c611740788425042a1a3c34a869111fa1bcc3a0844108320dc44d4403f85fa236c19a82b105060bf440487830f02224c26384c509860d44015851f072a23b42a483b911d200fc454806187420184315845d020217340438289042214ca01fc4c708120cd423483750a7e11d4352868f0d721bbc39f8b070e4a07ec01f43b989e2206c2898511075f07b40f28366872b130c28f833505620a0c404851b14b60ebc34888e90e820e541d684450bf10e563c1801506421c6c03881ed072a25f41d2810108c50bf619a82fc8243049423e812081b311a429f80d882430cd41e8882680b70e8402d817d077205640908a3088fb0cd458e87470bf511d623484a087eb0fd422e4445866a0ac4141868f121223dc34d86a31236283c185830915ba031c0e3856f0ce10fd62e68288875f07541588a5b0a76139c347827f91ee1bec506843f0c5900fe1d7803e82870b2409f8ba9002d049e0a1800e824b00ac41c87b506a209fc261802b1076147c263880d108612ac41a882f0eb217b439c86ad024a2b741d681270fe60054388801d168206ee25585ed0e721ab456e868b0c1a06ec056427f80560fd4234883b1066203442184ab106a20bc3ac85ed0e5a1ce44a586ad024a09fc1d6812701f61fcc00a8711072a20fc0ea8b4101590fd601583f5101a210c2558337067220d441787590bda214439981a30d0a2a2c31380ad038e074c5db875b0af210162148a2c87eb210c1e8c4ab0bf62e3c39f417382e6024203cc0790cfe0a6a1e1c0d50777145c1ab417989ce14ec0ff89d3042a0af407880f708c618ec1cd8af90a461be40bc43b987ea00d41e3417983ae05e21d8c2af0ba2291416e43af89aa134c1ad829904420ee21cac05b072903ee06f80fa8327064c1e8403d807600f416c435188fe13b423c87e508f221b45ed848108f2119c1a843ab8e721ab440a4351903e232446d83b112d9024626e809109b5091600a876301f61c340f6807104da09bc0b0815f048a18d207dc2c901fa03ea17ec4ab131900fe20c8173007e0edc1d9822106b613642fd428390c620520bdc17b06a103661ba88fd117627ac22081c903ae10a4304863901b106fe04781be82f30dec283415980e205840ac8037092e12fa097c909129626d2081c335065e20aa07dc43702f102665c5803508a9017e5ac86268057026418089570a9202641808bb90056017c07d40db856a0adc06d40fb874a0a0c46e40998056017c04c82fd11b9026602f8099060203ea04cc0990056017c46e830105060e941e185e08133017c180809901f7275c01587ef00be234c1808b4511d6239446288970f0a22ac54f88f0813300ac46988290fde21dc18088e5118a1e1402f82d501321f3407d8469143a22aa07dc4ad01aa066c4af86a50dde0d741ab894d05320a4c0ba8611068a1bac1598a2d084e132a04cc8dd0602040c04c812f01ca06ac07d8630872b0e240f6889e869f15844ca42fd85fa101217cc3b50bc100ae02f83e900550bde2b0895681431ecc5bc882681030284318407f8086011403f8081172614241a742eb83d2155c4ce89fd144201641ca402b8602017c518830100be287401542d18f8a12d400f884e82330acc4c5402b8056017c1d2828311a900ae180802b0232255c2a48bb9074a11d4436411980561f5c180805f10d604645a2887105a2275c43242d190ea1d844308867153d0466015805f05a221b2015c30100be0bac4ab85490aa62ee42d985ad074a11d43f283a508ea207c1d2847500560eb4159832f11b623643b8888311ae19ac0ea8581137e01f434081a3129626a42fd402b860200aa07fc8e911721de4445820d0f8d00ae1608b89074a11d446d88b10ee2220c46b88a1041a231c3e1880101ce23cc00683210dea25d403880ff04d609bc122802b0232021a176c75b17290bae02f83011462017c16887e500be0c042f0855f00be0b442a982eb0eaa204c40c881d1046205c54f882685d70d4c4b688c885a30c0422242838602040c36642738d161ab413987c2841b28a439c801f8d5a1a2c1064003839e0a544a981a30c4e19bc001873910ba26440f7400380061a2c33b801f05a50a060e78683102908e647682390501049619781248487234412182818e7228a2139c8b10ee2220c10642438d161ab4456876d10fe083211cc68b0d5a1df444788bd041b0634062c92f056e03120c6cadd031a0d5c4a4835c825b12c45c7409982061b3404c812d041a0e92117c3850aaa0f12106c05b106d0266081812d02560264318401f803e090a0f7c92d15ba17b42f584af09461c4c4b081a312a507062aa847c837f024c27041a98f62) (q (ReplayFast.packedGroup 6 0x11e4233810f1076091440f826389560cd4158877103fe22c444185ed0e5a1ce439b890912961ab434586f3160e08640fc8b1111fe07ee06b81fa848b11e446d423f90da08ce4c1886480830ac419a8303021e0102095c81f1306205a020c34b075a08a434086a3123615341aa80bf03160a3c098812b008208cc07886650e4e1a3c348869b0e820c242fc823f051903de34488f90dba1a9c0d480f681b30b6c06c82dc84530ac419a89090d32252c583830b067e17ec057848d1061048634086a311fe2c440638120844f109406d4215856224cc072407b898e01ea108c0d706f6070449b84468403071450740f786aa2c4414b829114e603da0ffc0c7080907ee03b80f7040229ca0fcc1a306b6024c27141c181ae2c2a06cc19303f2110c0e080d883f3064c05480f7038318fc18d827d0bf106a60638ae880ef1824301863f01ee01dc03a8aba8327102c20485fc82431a0435188ff141e0d5406b81cb052e0a4448240fd86062d52006c1e703c21c42001c0031042003421d800310de1f9c015883d066a1dd444388b511c6216c23e8b1d0e721d1c2f585ed0bf215a41f984870d8212e45a680c4801b000c01588211196238c43787e7107a0cd444388b5163a216c15887390e8e0a0c2f585ed0bf215a41f984a50c021c3c2c38ae717b1000e1a8802b001a000c41687d710ea06a440882b1032604a4229849f024203f443881d5092903f622a84530d7a150c27883850b26280c58f81e501361c3407e84910a3d06a6001881100061f5c0068351035221b20c9c87501ce064c25887b8835304a443a802b105a0ac443985b9032611540bc836f10e2075429d84e71365064e05f8a5682f32d7422a8385074a2c342308187109904a6217886c81fb10bc35e83850e1a03f44d2851e81b724244a5877b0e4d000e01580030fa60cd43f680db00b61eba092c4c31289036e001800d0fca039c3f6802b0fa60d442178b5d093e1f4407280698e5a17b2001c00300d200ac4068335104e016c3d940698006207c0158351001a000c406833501ce10bc5ae84bd0976221441380690d4624244a581250bf6209426184f7076201842e982b90bc60eb2034c0e716ba12ec25e88850ace20643aa849f085e11543db8335102a1fc41aa835715ba0a3c0c9871900d20eb419a8b7f0bda16844d1406981f60c84145824d06ce01c436440038056000c06d83350056000c06d82b1001a10ec08780690d461a9448488f7121e00f45838219163207e452d892b059603fc0d48aa1038a04a43cc823880d32ad403487ca81b71d644178835108608343da40038056000c5e280da82e70a2c19085d10b9210c4219836b062e0ff4126800e81b7000c0068147087600ac087883b0562036c35186a5121223dc01e8b07043207e4550812985620b2c47f81d3129d036e46d806986aa2d241ab4003801a039c0a3843b06a200ac087842f16ba1edc22a849f00d20c9c19a832f06720cdc0818843150603ec2f685e30e721ab4345800306420a2c1268367062e1af415789231781000e41a882f0eb21fcc5b9892b0006036c1694069801a039c5ae84bb093e0d4421784550f6e051c21d802b02e605e407286810d461cb458c83570bda062c33a88e90cba154c0e0839109e6144c1ef80fd0a3e04a403484cc82fb1634136417982f203943514179902a0d541ab8b49101105ce24f8759106a210c54185ed0ace1cb439c894b0d5a17ec2fc881515ba0d541ab84c30b361fcc0c9828f161a163438c85a10a360e942af83bc825f1dec4d74125921204bc520821481cb0cd44ac40918ab226aa030c90912961dec16e405b833612c448a400d801a2044006886d001a00ac41682b110d621d452387b900c20cec42387d709560484190801504a60d041a183270ec221844338351021e03ec386801d01ca01c4092887103aa05cc439854900b62194234853f06ea11d404886670d72130c0bc83f507360ecc50c8a7916ae15f4063897a82f3089c11480530539016e03880e500b5024623484750dde02420b9c2b103fe14ec0b9868f0e0e0b7c4d380f1073605f20b9c53b09ce0754158827e824b03ec00a870d01ca0c842a9859303da0e3c1228513149a171c2e78184824321d43fa810185c617b2030c00d10da003443583510056204443a84ab0fae20b43b0886110ce043c1588061098613140808549024221c40ea812511ee1bec4878a0d0bd2031c06b858115c618b4212843f08ba14fc1d08864824b1a3c39f87270e4a17e407881f70b3629b2090c54910ea20b4255826310ca11a44e184f10e4e1c9407881f708be14c4212859b0b5217e44cc86d70e7d040643a88731386296a030c2b1148e12ac3b088670bf61d1c3a286970de61c9c52d872501e221cc0fb81fb136e21942348172801b00ac00687e3021e1fb43e884ab0fa60cd42f6872d0e721ccc484894b0d5a1a1458382190bf617e41ab892d04fa068c26b806081b310a407b40618e9e1f7c306863d01ee00fe0638888801b003401f80610eda21fc45688d1041a2072030c335033612b41e18915104d00fe006802b106a20bc3ac8843041a2032006c00d024a1ecc3e082fd0f9500360928335001a00fc2fd85f9103a131446888ad10fe0cd442d8b1d0e7217ac2f68569095e1354362861d0e2a07ec2d0403f866a1d1c58e881c801b) (ReplayFast.packedGroup 6 0x9341c8802d062a23ac0a78b1902620c0c3f7409f801a023c478802b108a21dc47280d70bda12c404f87cc81af0ac423f88c5112e1e1442e85ed095e128c06986a511ee0356494892b11d603f43f740d39622035a04fc00d101623c4015884510ee0ac4047847f11ca231444b814701ce249424f84af0946038422980d30d461a94484869911ee283c0e2809f10be0ca439385f30bd5027e3c3828b064205cc5d786d302f6027c038826481a7039c23f8453084a0ac458880d310be0ca41aa85eb00c61fbc0628b1d0ad61712069c787051605cc2068bae811f0034414800d11e2234c47284ab1226023a063c5590a32144c1c48ac4811f003446988e5011e11a4233802b108a21dc47888c5112e1e1406987390d16283c47f80c701b21fbc3b783030bc1034e3ae88e4811f003447888d311ca12ac43b802b108a034c48982b1095608440ff88c5112e1e14588875d0e5a1ce439b89090d161bcc50788ff039a023c30383310c1a068c5b6835c818b0a6406240d380560034422887711e2234c47284ab118a225c3c288eb01a6202c5c786a50d1e2c4406f80f70e721a2c50788ff011e03541948a250f9903de00688e510ee00ac42288f111a623ac069880b056212ac0ff88c5112e1e1406f87390d16283c47f80d50f9a03643f7830316aa120417540d996222d0406c40df91ca23c43ae88d281b3143c58e40d381a61fbc181897f16a9035e4888b4681a70ac42558100815324a42c18ba6811f008c39380a9011d03161498ad2811f0d541ab8725011e09d420140838d5a1a2c1ae80c5030101de2c18b2e801b01dc006882100060034015883d10de0c0c47188cb0eea221c45a821b021e13b404180d314622382041c2b1066a1dd444388b504361094213842911aa2d5406d88df0d021cb44c88b430382283c04185ea81a70ac45238335054a035c34086a30e5a283c47f80d30bd617b401180c7094a12cc0ef84ef0366171434b821881af0ac419a89091296194428e821881a70cd41ab81a702ca05a44a18b0681272f34494400d801a01de001806386060bda02cc56116c101062718b6d01260d6418d86250ca6187c09c81490296034c1f6825500d500de0ec81cb0c050036006881d001a2324015800d107221ac15888d100060c0c19a88ad10fe1db423c8b55119a00dc351872d06aa0d5c58881a3169628dc55b403790d608542738a31119d0036006881110da11e40018303021e260c43a886d16aa21c425585ed0e6e1bcc39986850e5a252c3b0886710ca11a41ba89f10882069421284c304fd0036001800d006e21a440f4037801a1204015810f0082016441d803704c5016600688db008321a4001400d801a207c001830308f228aa006c00d00b2043c020835304c6236a020c05905620cd4015810f08f200dc02084ab0bda07fc39687390e6e24244a58aa1044e1ab43798219160e27445518a2d162207e40fd404188f2000c1818b5500b200dc19a80f70056043c45487cb11d20dd406f83210082178202cc02b108620cc234883b08f20a0c406400d801a2044006800306060164234823e80b300344368003001a00ac41689a1056221d4255830316aa21c402c80d50c2a28a45c28b910e6607143fa868513e22194031834e80b300340018303046600343dc8003005620b44d0830316aa21c443a84ab06ea01dc02c80d7108e0cec2f6872d0e661a14113844081af03ec00a870c80b30c0c02c81e7069d01de43a87f503b6160c4c8802584da1cca006c02b048a00340128469006e000c181812a806f11a419a8003006e12ac2f6803d8e5a1ce44a586ad024617ea01bc33501ee0c0c3e588db1152018c2b289cf11d200dc1a781e703c2247c453871a806f23043c08893066a202409081db1212283c10c88f903ee1a9c11d828f06a9009601b802b048a209c006810f095617b439b86f300f61ccc3428acb066a1cb44a585f903261ce43568909007a27140fc827901b2189c2e18af9142200942204037805609140068335021e0ac407b80370956098c2f681ff092a1cb4399890912962a8411382150d0a00f45838193142206dc06b807681ef066c1e1403791b61f2c3c1802b00060914006830316aa23a401b80630aca03dc1a781e703c2247c453898081ef159403188c10f02224c19a8303021e202406f812106de242451a82190b6a298201bc30316aa23a43e5878311821e0444982b1021e22a41ba80df006e0eb411486810d461b5450781c1059a2c442a681a9039a02fc0c581a30c0619941388626806f1e0c07d81c3123e1c6c02c807103ce05645b780370356021c1c9829f07f6278206fc8c10f02224c19a88090242076c4848a0f01ee2c1a006c003060600ac42184ab101a17b43998685001a1ed441d8b55107e27c406f400d8056000c40683031076003423480df930620ca006c02b000620ec42184ab060617b439687330e6e1bcc0dc87f30506018c1a7800d01be229a141c02b000612ac2f6872d0e661cdc3798685007e1ce4345894b06062d5441f8835105e1d64419837513d6106422080d7084a170c14184c30bf611945454283860609fe17c845c837312ac03d894b06062d5441f8835105e1d6410d81db0b0609b41b7837906ea20cc2b28a35142a284c20a839b10822cdc271859f098a068c0dc426d8dfa1a1447d8440848b))))) (q (q (q (ReplayFast.packedGroup 6 0x22b446881a1005a0c9c19a832f06720cdc41c83ad058200bc0e2808d0fc60bfc5d0807f05ea03c404787ff03b6072c0ec88cd16aa119c04a8a8b1512181c34480c110f902561d682c105ea022414b82f10d3e29ac082857b018e120a047c2c105fe0bd4078834f0092023c3e080c91452192c08a408f8582299c19089fd14aa101a046c1c5066a20e419783ad064e234410d8243177a073c3e088cd0ffe154c19085931406144c2e380270086056a017c7a111962344016833510720cbc1d682c1066e0ce419388ad10fe1db404687e305fe2e8417a808f11f21a9c3998857145217ac2f6828f0f8215ec24f84af0946027c3ff8095064200bc05b80ee813f21741044095915a1db43ff80790642022404b813d05e1023e19a8839065e0c9c3d088ad10fe1db459a8a8b01120bc453588c8811b0ce419a88d1034222b443f876d04862ef403686810d1223e44a589dd0d4e1ccc5a085eb0bda07bc54584a30ad615a431e85f709a2023408b80f901620adc328408d819a03043ad842d0ca101b60d08b3505a6188c54580cd0d860a6402786a30d4a1aa434f894b121e17b45a784af10ba15a403685f709a60252031c8f90e662ada016c8ad10fe1db4490875f0d461a94262894b11ee243c2fc85eb0bda15a41f986c70d822cd403181cb03b200b43074063803a1b0438981cd03ba00de0ef802d8eb6030458d401d83aa073c3894005806e034400288b5110e1dd4471801d064e0cd41978339066e20f41d682c100c6071404687e705fe0bd4078808f1006076c0e581d911be2d542338a770966027c3228117033a00b4544409f921e217406f408f85820bfc17a80f101a20d3c024808f0f8a2a1425a8115171e1912047c2c10642299c4fe8a550ff102360e287770eea221c45a81d5039e237c40185530b26144c2e3802705a1018e19a883d065e0eb4160832701a207d434488f913ba1a9c016819d0d86265c3f3808d05fe2af408a402d91f21ccc2f684a50bd60fcc340894b066e0ce43ba88b50c222b443758569099217da00ec7770eea221c45a80d1005a00743f3856100c626f40fa884b11fe0eb40e285c1107a023c40182a701ae238404f835706aa06740c780790b3e1cfc3a1890f0c6617ac5b4857b09fe009c59488de813f1a8c352894b121e2e3c2fc85eb094a12cc2ce871303ba037a047c0d100c623fc41e82ff10960ad40fa8775110e22d40ed808f03b2237c5aa846714ee129425986c110ba1cb439c894b0d5a186c2fd85f906ae0d545528279033a2a22031c68111f2252c35387330bf20d5c1aa85eb0bda09e40ce818f07e615a42528ad0803b00b43bb8775110e22d40688281003a200c4de81f511fe0eb40e281d5107a237c01fc5530b26144c2e38026805b1f1454284b51229009e2dd82a90d6d007634088f912961a9c39985f906ae2b7436185eb0bda063c31383f30ad212943624005806e003442981a102d62a741d68027064e0cd442182c1000a1fb42b082ff1742198417a80f113f2191432388f70d4e236c0fa835d14d6041c0e2828f010e2e7438d400586720cd442988c10f0211ac06880050f9612b44af86a50c8a063401689f8800b214c06881a11186202419b8339066a0c9c54e83ad11821e04449846b064200fc14c8a8b0c2218f400e8a27059a012c02a8223044a1a0434488f913ba1b7437986a713f200143178063087a1d2c53d400588d6001201fc32703422a741d68853066a210c53482c1007e07140ea88e91036154c28985c715c20c641058126807f214c19a884303422a741d6846b01a200fc044888d009e16ec32286490b8e0a1447b88fd013e185c2ca8073059e127c11585c30a6e278c1b78511083a1dca01fc853066a0cdc19c832703422a741d688c10f02224c23580d1151618f400e82cf12d202b200ec781112603442e1803f0eb623a440d801d0096154c570811d0b8e19142938510815b18440d0846b01a20b3c340868913ba1b7437989f902fe0474025800500c629ec27480ad01f100161bf800501f102b62148650807f03442e1875b00960dec08e893913c500de00687a50f5600dc193833506720cdc3c8803f0ac20bfc03f80ad065e0eb2056c6610f461d243cb879d05822e8417a8a6b020e021c15187170112015c49a80ac807f12ac2f687390d5a1d243cb879d0f162d0406c4037895617b439b86f30e661a1439c86ad0e5a252c3a487970f3a17ec2fc84c701c2086c01e8355007e07e413c80ad0c4e189433c80370535038625585ed0e5a252c2fd84c70e6e1bcc39c86ad0e921e5c3ce878b15ba00f40fc80d881bf23dc5c782cd094a2ae206cc0ad03a606ea047c84b179e07d2041c565081d00b631e84ad011d009e0d0846b01a20d5c58d86a30d4a1a9c2e182b1056a0adc4a588f711fa191c2fd89e303ea020c01689f7098e009c1f740d78aa2083c11a40d589e6144a04fc8f71785023e07c82b703fd020e1b1835f10fe278c3cb406388d603440d0807b113218f403186df0186282c07c868913ba27e2031c68b0c362dc407c89f8805b00ec3b689f90e9100360068829005700ac006884510ee023c03187ef08fe239446288970f0a0ac404f87390d5a1a2c58e8b1111fe03541938331065202fc405885f005a1f340cd8082805b11fc3c3817305160c8422a845307f212ec3658ba50da6) (ReplayFast.packedGroup 6 0x146c1d28183103d05ae0ca872f143e046c14c8645121e05ac2f5418388e610bc580418188de23520bdc1490bda0dbc39c84550c3621220b5cb430d6216044aa40f581ea0596000800482b314041db40078a7e075424a80df0bda0ad415b83770e72001c356866d0cc62b74103413b8b861f5424a857d091212e207bc53f06e6160428540f5805e207441388171042009423684ab03421e7a06bc33503421cbc3af8b2f01ea131406b40d9866a06840ac875f165e19a42fc84c501b103be2c18aea81d3160c50b40e589e62bfa04bc29901ed014e29f83370672007c25384b70e722d0c56c86b112c2014c0cc866880f717242f185e50716114201ec969141d00be017803d00d200342ea85d7116e2094074880c807b00bc01e8069800200aa01ec13b103900be3d5878f02d600bc00080250f4200f43c887a300bb10bc02e80e5093e01a202ec001085e2d7405f80ee808f1a043968b38807b0fa43c5402f8f5605ac10d878f000200943d0819b060a00bc01e879b0a9e04d43d1403d8e921e5c3ce87a5041a1e2400080250f420ea401e854309e2011c25e84bb0dc2162c2d1899915b614bc227839100ba026a023c4f10a86000401287a100f6011c04d842f16ba2bf4019817b15f6084c56d85d316ca16a41c58a030bca07943c988bf0f1901ee27881830a5e05ec2d1845308b210c41c5403d87521d243cb879d0f4a08343c4821b000200943d087a714ca14fc46387a30f1a00f424f84bd0976125437082b302c900f621787b70f4e266c5ae8afd006613940bd8afb072e174c00a83d507ae179a017c7490f2e1e743d2820d0f12000401287a1005e00f43cd855900f612f425d86e109e6162c4d5407b84be04841d385af045d00f600080250f4200bc1d483a50f4610bc49e89510212126417285d3092213d4080402f8f521d243cb879d0f4a08343c4821b00021e9c532853b09ce050c3c6818f012e060424f84bd097612542f686e10bde1cb439c8737007a159c2c0894b0d5a1bcc0fc807b0b3e00ba0c0c99b085e1e8a04bc327065e1e4c16080970301063e3d487a709ce14ec10d8a6507520e940c787a283371e3c0b5879d0f2e066c3c8885b14621ea20cdc78f02d6086c00080250f42178429b8a31143a1ea41d285530f4e29943d184e7031f10bc49e81090922266a0c0c2c10642299c52a86e0812f00540bd83210b2a12f4039809702be058438b813d071a2c4c0d7417b81c603ac38b416b8f1e000401287a108e61e8a0b4c097097a12ec061416588961e4a0acc7470e7e1ab44878b4116222f7a0a7c29505c1052e1f98654829314ec27385070dfe17b20a1c53b165504ee01285d70baa1e3c40688b7104a0c0423c8a30813f0a4404f40e9860203a2020c277008100be566802e81b7000406d40e58002039209cc4730ea104d623882ac805b151c016411980020462098c0010c3904ae00a8bae81d311e407440b1858a02c2093c2c11359030e19080c28247150418341218ab20b5a08fc5410a5904060218b0881fb000439340fb88760f82035c2b705990086010806a81ef06641ae40ef866a23fc06d868081c320ec441885b11b1037e24a85ed0b821ccc37e850681b316042be8ae681af183c5c140d184fa1afa067c53b09ce1a8c352890d0df6148c10f85068197063c56340c7850a277c55f40c38286178c00b40b1820a04ec05e4025887600140128820815b1a8c48486990be626ba04bc13f012e2e5c05e80730b9210e40a14025887600140128826811f1bcc556402588760014006878f15e210ec0028335101a0ce419b80ad103200343c7802505fe023c3e840ad8162003421d8005015902c621d8005065e203c19a880d05820c9c1798025001a1e3c05887d1041e20940fb846b03420714061882309ce12ac2f6885102561cb42fa85390e09030e16081a10ab61d5c25585ed103e1ce4535861b054606f2058c33506720cdc40c808f88d6068425585ed0e721ccc356861b0d0a1b0c42b80c30446023408d402588760014012408d80762f2202bc47714390096058832f075a0cd440682c1066e0ce41938827095600343c7808d05fe158417a8ba10cc2197c0d0846b1032204c3aa8757103e29ac08382a3010e1c240448057004a08f40f58822811b0cbc1d68335101a0b0419b8339064e0684235881910261d5441387d1011e0bd407880c70dee186c5e389f70236032c02a808d102e208c4e7881e818f0cbc1d68335101a0b0419382f501e21f4419b8339104e12ac0d0846b1032204c3aa881f0bda1ce4356861b1682046c01280551046273c40b408f904e12ac2ef85dd0cbe1f4419a880d104e12ac2358b3b0986207c04a85ed0e721ccc30d86850186023c35686c2811f11ac0d084ab09c6105419b8339066a206440987550eae2a2c01286270c7a208c07c808f13ee046c20b80cf0092205c0d883cb07122602058c827001a02b6578878e812b10dc083845e811b12ac23586270c9e009437686ef11fa243c06185e9026a16042be848f12c1009630886cf0956047c271808d12c2106c2be8375004a17a2046c581011a28e2047c33706720cd454586110c7a1b3c07c8973083502361f383eb04d901762088716800b0034002879510de21ac2358ba310e900be30888910d9e0f8a016c4f100ba0812002c00d000a1e84465876d10fe)) (q (ReplayFast.packedGroup 6 0x9cc39c40378eea228c3f38055006d053e239881e82970b241638368827307a4493410b832a032454840f585660cbc00086a30d4a1a644a588f7121e0c2c2fd891b0bd617b40b7848d0182052a06bc16501ad03a6353823d0c8e2a5206bc02f103a00942e5882081a31ab434586c31516028659a8bb7018229c201bc19501922cf450d811d03a6062a013c81d116e0092003c02f01ea028400380270fda238c0d0810f01a2210c19a82b1006e1f2c46d8473085e042c1d283b502622c6c0fb80bf16ca1c7a01ec335007a2482068c2ff00b2236a01bc19501920eea013c0a1000e23a4454802f01ea043c10d81d500aa238c0d0846f00fa2cf41d68037004e0c1451883a50216236a013c7cb11d222a429f81d504361e0c013832706920d1c4838087051e0a544048015064201bc06880c7086610c438d8bb301d60c3c0af40d18f960c8421d80fb0cea093436c40c781a2114a013c8e9115214fc0ea8026806f11cc46d402785821f2c10d8783087619a414a8809002a0c845338a550cea031c5d98073004d001e05080f5006e11cc02e8007107e035c3f482ff00b1035e05080f5005e00dc239805d000e20fc45288b911161de4217800100aa237c07f820d01ae0c9c1978339066e0eb416080df00da29745338015064204e452a84bd0a89037e23781a100aa1a2447c89dd0d4e05fc08d86c301820232003c0f5006e11cc21780a1005e01740878007021620cc41a882f0eb20e9441e81a108de00ec3da80e901ae037c1ab40e988e6017441e8759105e20d41938339066e040c07487f30b06076c029869e81d3112c00a8a830271018e19c83371511001e07a803708e610bc050802f000e018c0c183a5073e1f7c3a787d90fba1f9c49080d701bf1a9402688f7121e0bb459c4063800e00bc239805d085e0c9c1978339066e0eb41608183074a146c1cf81a70fba0684237803b0f5e018c2bf8a67002a0c8409c8a55097a2a62031c473085e0684237803b0f5e1f643a787df00ba259c35286ef10ae014c3e78079002a106424f813880a7264414b87391776183201dc0c909622cfc5144007805e07540298007113621e43b381a91145001e0298183074a146c01781d50332053c239842f00ba000402a853f0076035c3ba87c500c6001c2a483ad093e26fc5ae86810346252c5288ada81af000423780d880c7200c3e2844b002a068c38f405383aa00bc000832f06720cdc1d6818307360e9428d8053113621e43b388a312ce0834352806d0d86018a029c00100a622d4237808e80a711cc21781d50a7e00ec02a833706720c9c02e80d7167a11bc3ba8053000d035e239842f03aa14fc01d8055118e01740ae81a1031e19a439982990bda2adc24f87530e9a005409c403b86be0d9406f849f133500de46b803b014200bc06b88a1000206040478bc5110600dc0d540d780760284450802f0002060407481c503b6023c06b8037839a07740ed800111061dc446a89210ebe1a94262890f0bd62e545a1803681af00bc19783ad0582035a047caa3116a1d140d0808e81af0cdc19c8327030200043f288b10ee2235440082ff140a068417982f511b207dc07884e70a720d3c024811b143e190c3238079121a1bc406b81be81d300bc07481b7910622c40d5c77111aa06a64b386a5124103a601788b1065e0eb444182c1066e0ce419380e8834f1f9c47082ff140903a60c087e50ee2235417f81a112ce0bd450286a50c8a03c446c88570236139c29c805101d201e20d2c1cd03ba076c0ca80c906ae1a9447b890f059a17ac5a186b1056e077a01dc03b11ad062e323875b0d4e063201dc0a111420754017800100aa06040c588d5034224843af872f0d4a102401d888312cd068e07180eb0035062e0d1802e82bb0b0429f88c703aa0b5410d8775110e1ddc40187c5000e299c1908015093e29543fc80730b2a009e01381f3006a069420085c9083e16ea013c59500e60c84013826f140e0c4c147815d031619a20d2c1f3006a1ef20d1c05503aa060459e853f11aa06843348299033b0cdc19c81d5000222c4441877100c601b20cdcbdd003e0a6439c86b112a906660ca80c9151d02860508826831f11bc02a86470d7605fc4ae83b6825f252c484812e82d70a5433440a18142208a06cc1a101b1056600a82d5027229a40d640d188a200cc0718366814303d4017810f0142207c239842f02160e9428d8813101a208419a85d703421d7c4908b2f0986131435185810afa117c484894b01e217e406882d88143028407a881f08e60564412839f0fa1056628d83a50305035e2fa85208143205c0c7802f043603d408780a101ae11cc08580dd874a0c1451840d98ebe290439740d780aa060444180d903ae072406b40d980aa14fc06c40d788b620ec458877101ae235206cc45b107622c43b880d911a9028629f802f00aa063c07a82d5103e02843d9882501ba07443f8818310420e6c237816b12421a94353890f0d7605642f540dd8f662064409875505aa14fc01780550876060c410839b08de068407786690fe20a4c14c816b12421cbc35286a7121e191c35d8ab7172a05fc1db80f30c6e0ddc06e416b864e0cbc1d6844b002a06b409c40a188e610bc02a81470eaa204c40c882108de0284520816a831f00bc07a810f0a360e940c7881f021711cc085418f81ea) (q (ReplayFast.packedGroup 6 0x139c29d80d1020b266c39c8b3281d328a40648a42813b00bc3f38887116a237c470809d03aa139c12c81430332160440187c502760c8408c83ac81af1f9446a88d7005e068407781d500fa035c1d640dd8f760c843fb40d98d4a2d0206bc8b111061dc4400820d06421f0a04ec1d5116a221c3ba802f065e00b406883ad10061ce419085eb168602743e240cb904e00bc00380bd021e208c3e8881f01960c1402b40cb904200bc40f842f10261d5440c80070abe11ec5dc8135104a175406589210ebe1a8c35286a70986131c4a5890f0c8e117c2cf85ed156e03c42688bc6819714ec27385d5005e03bc0d0800707520cbc19c8337075a023c51484b10e5a1ce43998737121a1ab437e86f310ae1b0c0c681fd0c221ad42fa86cf073a137c291841b043a16041cc40bd82ca00bc056c81d1042209c2e58024814b1ed419087f2814717ac2f6857b093e048204ec5810335026e1be85070392090415f408f8f660c843f8407b88e60c1403d408983aa26fa03fc0c90d1901ee5a283a510b101662f1876480a7175c19a81a105620d5c01e8b2f0ebe2c6c35181dd0b0215f4060855c809b0ae41978b2f06ae1604056403b9322076c17087390522014c3568ac0806f06940cc402d866e0ce44c881db0e72014c356868b06ba2cd4065401b83a205aa003c02f000e006c47181a1006e00ec1d6832f11b600b44598843004a2344239842f025e2822016c2ff00b200b446888af004900ee2ad88e30342043c46d803b1166210c012833511a221641d2882709e204c41ab81f70d4a14c447b85a90402280a01dc55b081e098401d40378036001c01787ed006e01341d6832f11520154471846f03420d5c39786a301e2252c4138001000a17ec2398124809b043c02688b3004a234423980dc809b0b0401d854309e20134468842f0ba6178c2f2865d113901360128001104d00ee457802511a211cc0b7403791b6006e003802f021e035c01b801b075a0cbc01d807b08e610bc42c83a5010a048c490804d00ba20d407a407b865e057422d808f11aa019c40f403b865e006c2ad82ff081e016401684670826023c46a892101ea207a00dc55b021e006c03f8473085e21641d284f10246272c04281a1009a0174419846f00761ed403d814b0ba501ee2f18a8300f5013640c818b101a1d5440988170fe20cd42eb892101b21a8c352804d00c2243c15d82bd10ba2f42042c473107a0174410407f8036057422d808f11aa207c5e280678342116c490883b11061dc435186a5056200f459781311296243c58d8023036617e406086070ad22d3a00dc55b021e0b0417f805900fe2e844c483110e02104c00d81a100ce0d5c3af805b11061dc446c87c30d461a942b8894b121e1bd42cf85f90bda10cc071813f017a04142ce84af010e02244484067821e26245d0807f05820c9c03385c709e6169c04d406793962e642f185e5071614442c887fc8037043c2ad840f08ce0bfc4c48ba100fe0b0441080850b8e173427985a701360c9c1a482a3010e02743e285710346006c09f80bd05de019c051850d0b6d02760ca80c903320d5c0e280e881370b0417a82f3021a0c6418f825104b607a42c9899d0b2e16dc04e8422810b272c00d84330ba6178c2f2838b0ff2010e2c88510806f035c003802f021e00dc02183ad010a037404d87e50302053a042c32f05aa021421787b701c20e9427880a503160004085810712421d7c20480f4820f0acc3f388bf020d062e40b846f10410296217832f014a0004159808f021603d449083550fce0a5408340f582160acc00086a3154203d2083c7c51006249c0e281e5092a127c06340a5865e1f4440b882100aa068449080d90e5e1a8c2de879f0d32016c18584a30149038621787b712a22c3408481070922126457e803306ce2bec3f0408582ba0212021c10f0086038406ec0dd10b10386021809b01c206062a184f10a5e2c7c2d48a0281c305745e280e10fc9010e1608043085e05bc2a184f10ba6178c2f2838b1332115428a85910b2600c43f5416f885e1edc16083a502f225445868109016e12442f28afd0066174c27a83668087026c0b780430fc905be160854309e214bc2d485a313320e2c036c5e51281010e0ae881f008601b20aec181114100de06b8007005e119c2398037010a0eb20a7c32f11aa2484351890910762b5446c40858fca0cbc04d814f0a8613c4297859b103e000404785f90e8e1ab4345892115ba0d5c48d89bf0eea221c04280ca829f0cbc070c06d103d00de239809b08ce00dc22d808f02ba053c07087e482bb150c278852f163e0a24289851512b60b1c2b985d301bf17941c5403788e6026c233814f0002023c01b87e500da150c278852f0b3617e43a386ad0d16248456e83570eea221c05080ca80db000404788d5124223644418771008b1a8c352894b11ee243c2fc80a10b3a2d3a01bc46708e600dc02187e508e6026c2a184f10a66011429785a30b36119c000808f02ba1f0c19b833900020b5445088830ee2037c03681c5039e00fc400415d88ce00040478775110e1f1406887390e8e17ac2f685f70af6127c261899908922ddc1c540438fca000401b87c3011e235419b8339064e000416a88a111061dc406f806d038a073c400803f0642249c02185c702b500de000808f028e220c01b8a290fca) (ReplayFast.packedGroup 6 0x401288d100ae00bc0878305013a23b447181a1085e1fb43c184770036007c0a38387013623a429d84e703aa266c03e867501f60eb42f182c10ba6049c27d84cd012a0db200fc063000e009c4138001004a234402b802f021e0c1404e88ed11c6068421787ed0f02224c460847700361f2c06488c31012007c4748559070a097c0bc8a21017607140cc401f8192230c29d84e703aa02b400f899b17ba06643448703093e0a4c14c83390c3212a42838627029a0fc4310802080c7001c013802f021e02f402b8305013a00bc0878007004e02f402b8305085e11dc00d806307020e1c04d808f0fbe1d3c3ec87e70fa21fa400080a5124200ec3af80f50f9e130c1d68015012a1b42052c7d90e9e1f7c0178327065e00b41d687cf058229a452a8a98813710bc23b83870702097c07081790976038c1b484f50032162c048408f800e0e0423b842f0f6e10ec00d802f011e029449086a30d4a1a644a588f70df6243c0c985ed093e2d7457e80c7017e0dbc04d87791116208c47380a100022d3c2ce85f8813717b425184af0326001c1d4802f01de2d0c0568755102620943f886c1079e14ec273859f002a1acc3398507075a075c04d40ad83aa0b4a052c1470876221c45a882111c2237c00081d504b2050c29d84e70b02200c4cd813b093e12ec08c871d02921fe41d682af06de178c12681510639023e217800708ee0e1c1c087b7003600bc193832f075a0b040528a55015a023c2a285e30556174c27d8aae811f0b0452a842f01de023c29d84e7018607544cd849f0d9605241b4836f0032054412740c382b21fc2056c3270eea221c45a882111be1fe40168a691005018e0178a85018602b43ef874f0fb21f9c3e887e90f5e00dc51484b1019203a45c78739039a0774352868b0cb6018c42b808b0299030e0178a85021e001c01380bd00ae0c1421784770036156412f8179093e245405dc007005e043c193832f075a0b0452c84c1070616442e38b150632056c05d80ec815b00bc542810f000e009c05e8057060a10bc23b80cb015a1ecc3e287bb0f7e1d3439481070bb102b605e842f000e11dc00d802f015a016c193832f075a0b04052839b0185032e46f80ff1045030e0568a2909621cb439c890d0d5a215c06182391049030e2ea853b09ce148c0fb821d04420bec078817a815b1dd444388b51042238400f81d50a76139c08240a5858210bc5868109093624c2047c807002a030c37440538fe600540618710804f236c017810f000e009c029847b0ab20e1402483a7062227344cc83050b52164c2d7854b17c9014e02987e480cb00540634053903e235c01781d5036e00bc0ea88b111061dc446a820d12ce03640ce4039810611ec013c8b7000a009a00dc007005e006c2b2805311c600e40d0847b081e210c19a892111b61a8c35286ab085e242447b86f3104e2c1c07888ff08be044c08884c30e69014e003801b0aca00bc08780bd08f6103c029842f10b20e84032838504be05e40aa8a5f0649019601780070aca11ec207810f010a068442c83a10a56086c032805d107e20d404783ad01ea1532047c82f0eb220d4047803700760292047c82f0eb220d40d08339066e00b43f98321008a1ed2032c02f03422034411881910260cd403b875f00b61314047804d0759014e003801b0aca02f423d840f005e014c05188d50e7206843568bc506ad014e003801b0aca02f423d840f087600bc40f88d511ae1dc4029883a8037001c017810f00361564032803908f60e1446d89cf04be10bc22a8155104e0c1419183250f960b042c98a2101222c540e2825d0b8e03b40cc80b9131d00e6017803911a10196003801b0ab200bc08780bd08f60e1403289cf04be10bc22a8155060a0c8c19282c10b2628840488b1504ba171c07680b9012a062418f4065817a006c003802f021e019400080a30e5a1ce44a586ad0d162a8c46a81a1124215341938335075a02b43f28759105e0342056c38508f615641608049074e047c278899913b60c942c585a902aa054c44a872b04a20c7a032c007017a006c017810f070a11ec2ac8049074e047c2788999064a0e0c2c581ad110a10c41fb4049870a08bc1e384210b5e019458a86288073009400080ac8037001c1d4802f017a11ec065800100722304449878111c623a43f681a103aa157c01e807d10860eb45dc88db085e04d447684e70a76006c40483210f96066400f8bdd06720cdc381870b0532189c254850703fa1abc1f8859d0b11006e29d84e70002230c4a98049003602fc1cd845506de033a024c1d512a6006c35280490df629f41e34039819600bc00380bd021e035c01c8057060a02762a78134807300bc05e80cb01ae10ec04e80390fbe1d3c3ec87e901ba248401b803b01ea1ebc37287ce81bb1f643a787df005e06841978339066e00b41d687cf06421ebc022ca29019203a439c81dd039a1ab4345865b1512215c045896e807300bc0d0842f0002001c23d80390ef2222c45c80ff11ce0374022892081bb22e44458779005e0cbc06883ad0e720c842f68805093e2f4c4614039805e068400080ef03aa01f41d680e901ba049408589210ebe1a94353890f12ce191c2f684d1007104963fd83210f7d042e19b833901de075407480dd020e0c843a9896701a21a9439c86c3156d041e0ea87c90e9a)))) (q (q (ReplayFast.packedGroup 6 0x20440b28059108e02ec1f4812910220acc3eb8067092a127c3b1804f000603ac063800d00de21c2033c1c503aa21c42a98a2100de16aa02bc81102ca0164423876308660b1407180b10542013c0e2805708a612ec0ab84bd11021634134857700cd015e0408810809f0acc04a400b806e204443b816500b202ec43788750f2a002c0368811108e0acc0a382530ec2219c4308057017e000c0718045059a1c34257868111f206c434c894b0e6601bc4388b43009e0fa43eb406f89ea249a02bc811108e0acc02b807300de01f43868087110210c425d8452810f021c04ac495093e024e5ae886c810f13ec0e28977124e0a9c537407d8ec610cc22980b1093e12ec1508087092a2204123826680af211c159876300ae10cc22980b1093e12ec25e82a1092a22040e2858d04dd015e42382b30e1a01f424f84bb097a125444081c5049605f2005c037102221dc0b28059108e0acc05d8875001603ac038809307fa025417f85dd0fae01f424f84bb092a22040e281d500ae21c203ec45302c2057c218807c812b2ee451885e1074a15842a985ad0b66060c137826b0132085c2e883a28127204443b808182ca01b6239886c80b302ec16080150642023c018870d00e2016c02c838d097a0ff42ca8b5d02c2057c2ef8401021a020202cc76311021c842f1858d04d60aa42dd40378fea02ec43b88750ec620440b2806d105a0ac404988710aa621b4239842f16c20c1400287b900b223e439985ed0bd6127c2bd803680b323fc50780bf038a039402c4085923a24a2036c81110ee059405d886f0f2a1fd443a806d08f62ee42af80830fae073c07487b910da04d4439809b028621c2036c0bb0f2a021443b87f510ea21b4432816508e601b443881831322076c1d287390e660e7c34586fd0fae0b2c2e0809c80db10bc23982c102de01b427880bd0ba5021606582d5108e1fd443b887510de1d844338861012a1f5c06888110002073c4ec82b3092a1a0434488f9095e128c34c894b13ba1ccc19f80c3010a029442e863d12c2067c051886508de0a1c5e380c101f103460678876812b0254067c1651021025617f85610129032e423887710ea20b415c833b10da20440b28473085e036c02340bd8bc6037a057c853102100c600a808f01d61c32012c00711a600943d6400d902202bc0764003902202f443880010062071400681f103e62dd443b80af000603b2057c8750362094c3eb80bf0ec2219c430814701ce00543ca884714761a0447c869912961ccc43785ed168626ec1f9804f80020acc061833f0946182c1e786c70ca619cc1208611061a013c0cf8137015e24ea061c33d061209ec2fc400d90220004006886f017a21c43ca8811038a030c07187b901d221d2061c811006202fc0e2870d03c21fd443a8583144502f64088031017e071405e81e30e1a038c3dc82d311f21ccc43a8a2910dd02f643a8811000202fc0e282d311f21ccc05e8865001a1f5c3ca886f017e20440e282d30d12277400080310ec2219c430846f050e25e444681910f72038c38681e50fea21dc47c87330d02252c2f585ed10ba0fcc25184d509d502f643a85530b320e142e6843115560e0c2c58880817700340008810814b21745a7406d8aa613c44cc858b0b2201b4440409d8a7e2a1a04acb6110d9023e071805c800b000443b856110de28a400680050e721e5434580c911fe20b44368473081d0216438887513221fd203ec177028901de0b3823080cf15d42e9406586662b0200dc01b03b22cd2031c1e700e2080c4fe805b0b1a003a02ec321059205a202dc4bb1761016622a853508a5015e2c780d4805f0ca4017405385660d5c35186a50d3223dc48783090616246c4df85ed0bd606d42b680ab091603340ef404d8ac607a41c28a208093032447f40438716010a022c5ed123a246a01ec1171482149200dc75b003500ee0ed8a0e80370b34060801a807323dc48788ff07b617c201bc3dd018d00be1ab890b01f900b60ee8b66804f24642f54025800e23c400385a51051007e0b382488037181c3ad81cb0595001e0038025017a10bc23b802f004e0e1422a80bf0036007c02e8bb511c5007e00d8007003e009423b80bd010600bc013825f093e209c0428335122d006e01280bd085e001c23b8027070a115405f825f093e007c2b28083005e006c421880d01462e3c39c86a50d160b3448d82d3055e0eb40e28059130e146454185c709ea0ffc3da8185032a1cc2013c02d004a009c003802f021e007c23b80bd00ba23a447181a105620cd42b2808310b210bc01e8b1b026207140ed80bf03ee202422a82a7077e08da016c027066a001c00f802508ee02f4041802f021e21641d0852b104e206440988211046016c0d087b300ee1fc401781a1000e0cd402d8025017a11dc21787b712421d7c35284c5121e01342f683ad093e0192013c007003e009423b80bd010600bc0878859074214ac217821b1086203441a8759105e20fc41e80270ebe00ec01b892109861ed407a845f07020e1c1d6894700a612ec3b54027800e007c0128477017a020c4178759106a2034217802f00360c9c08183e5005a1fcc30280270f6a0e1c43d4027866e0ce40d08044804b009401788d510760cd446d845b103e019c204875e804b001c01c801e804311ec2ac8048803f018c0038027104e) (q (ReplayFast.packedGroup 6 0x9421883d5015e00a400280070f5a068402084730096013c039803d15fa00cc080807d072d00f6218849f0976124c5c787cd00f6191437780530079013e3d6804b08e610c401b82cd0d12013c24f8493160601ec029c46f1155013e239843107aa2d7457e8033072e01ac040807b012a02c2025c0bf01922d7425d87cc8083000c00388dc806f0abc15985d30bca0eb201ac00d004100be399893e8053000c009c00711e100160018007000200ac01280af0f5a068400288ab08f6157c478801311d60e144e0802f0b2216bc5d283c5079610c403183f7013212ec248802901da02dc1e0402f870a11ec09080910c52146424f85c70b9e13d405f8b15122a0184022832701c602e41d68319063e097419240138006001c00288ab000200ac01288f1177210ec44b87850f5a231405784e7002616042be8027108a0bfc3f781d50a7600bc00682cb014202b415a86c1019a17fc2518148805f07540d086890d0e23e44ee89010d4e1ccc2838b4110ae24845a7805f05261acc1a2837d02e203340258114804f15f42c085830006001c057800100561eb40d08785118a009416a83050436009c35288571242019413b832900f20eb404580bd0f9a03244b7825711fd009e47b890f00b1004e0018007000a22ac000802b11e202bc3d682590d3e000c00380010056009423d87ef010621144dc80128013005405280088027000c00388970f0a000401587ad001a008401d880b015e000c000802b000e1eb40d08785004a23fc05f80c90f9a004c08888dd00722d7435286ef093e2db449040138006001c000802b004a11ec05787ad034200bc01383ad064e017400a80a5070e1b4a002c003000e23c40018007000200ac012804f1016032c02080a7000a004c4754005815e000c000802b000e1eb40d08025000a07a404787ef008e1f32009c0a701960a3c0018007000200ac01287ad009e202c1d48013015e11bc0d088c50a72002c2bd80530436015402380370d1a1f341d680bf00ba0054190806100e2016c32686d9006a093400784bd0802107c05d4053800200ac00180070f5a002c27e80af0752068444b8785118a00943f780750f9a02f41d68053065221140c188dc814f01040658003000e000401580250f5a013c40580af038a0014475853909ce07540e681dd018e029c37b86ef0d16243c2f684af00b1029e23781a1112e1e1446280c3014e0a6c03c867d0cf61d6c30386c5001a03cc0608133085602d434440c784ee2da44cf8920814f11bc1d48013037e130c58688dc80eb11bc0d084b101922e3c48a86450dde09dc00f841900f10016057846f0342225c3c288c50aa60014072838b018e12143e684b101922e3c48a86450dde09dc00f80c308322582020c0cb0006001c000802b004a1eb4027880b015e11bc0d088970f0a23142b383cd019e071403a88eb00de00141c880c70da61f3405384b101922de42f68045171e24540ba87390dde1a2c32d804080eb0f3423781a1168607542be87390e6e009c34586f304ee0034010867d0dce0a6c03a84cb037d033e2b38003000e000401580250f5a013c40580af01d21f3406788eb0a7215f400540cf8006001c000802b004a023c063c0050a6a031a047c0010056000c00387ad015e11bc462802503d207b40f287ef0da6015404780370759032e0018007000200ac01287ad009e202c057846f0342215c35286ab11ee243c37980c300b2159c5a188eb0bda127c25887cd018e07140f4853d0fdd031e493806f000a171c2e685cf07220e2c00486d308e611340a0849d12ca061c2674059800200ac00180070f5a00344058025112e1e1446280af169e2cd40508021038a1fbc475856114be03941c5848500b217aa061c417095e138a027c7ad015e225c3c288c50186215c35288f7121e013a061c3a900260a543f7856111ba11cc2078858817b15ec2c1880b002a0c8404782a70406018201bc037137d02ee1908015011e04ac03081af00e204f40af405980b21c4a058c07b164d02be437800711c9002600480c6807f002401f40a5801205ca051c00906d90276004836a813700241e9409988f61152026c9c90099025653f804c81270e7c026408d826a0132043c44b009902064f7804c80ff2d94026407d9326013203dc3a1009901ce27c804c80db150c026406b8a9e0132033c4f10099018e28d83a68027146c1d240118a920132004c06300260024008870c80c7004c004801100c3001c369405f865a0cac02f85ec80b300b4360404d809a21ca02bc2b30619013e00d80a4809b001c477404788de015403f40378566068450d80c10d021a2447c869913ba1a9c08d8b411242058c5538329011900c603c80a10c1900860168b34801b0304035400b8faa170428240058aa62882001c877019e204443a886f10ee00dc001800b10e220b415880bb0f2a14a40108847000a1f5c0ea80e9092a1ee424f80310125001601b8253017621d44b58005001a1ee2010c82d05620cec4368473085e0184023400d802a0c84047803100c61c32005c0bb0016003409183a510b221b2006c0bb00f621b2005c553009a00841828310800700dc05d879510de21d400187b9015e12c40cb886b1022001406480e90fae2e3c0e281d50c8a21c4143855314420e14432400390ee20440b2806d10ea21dc01b800b00ae) (ReplayFast.packedGroup 5 0x1eb45dc88ab009e0144057846f005a00d402a80130053001c44b8785006e1ce4356861b10ae24843618077052600a201ac007008e00d4012402d800e011c012802d006b1da43f7402d806a001c0238025177222ac3d680af08de013c02888970f0a015429f80130086075405080f700161a2447c885712421b0c2be89dd0e660a4c03b8b51005900d635288f7009e014400380470f5a225c3c280350085013e02380070aa61c8c012403390ba00ca023c069008500660278062801f006400740178aae0392007c017001e0182004c009008d018e037804680bf080c023405d8272011a01fc03f008d005600a804680b7299c02340598b1a011a02bc1ed008d014e1908046803b12bc00e405191d6001c438404f83ca011a026c001154200ea021c0431021012e07180eb0135011e40580070fe9010e0038828808310cc04e403d852e0a440144023897a12ec5d2401f85860b14369401d8046071c00e856d00ae0c240b680ab06990016002801e80630014018403b800a017a01cc00500f10076002801c806f00145ca4033800a2d3a017c005127d00b60028960805700143134029800a1832013c345000b001440c4011955a2db42578b30800b0004057802b0006001c01288c50f5a1e1444b81a1000a00a4008856713da009c05f804d00fe0c440fb85df005a1fbc049822d108a0394158813111d60ca41d68087101600ec05488f9094612bc35380d2805b009400387ad13da0134188821b060a001c4f6804d062201fc17485df03422374217807b08be2d7445584c3093e11bc4284027802200a400280af0006000401580070f5a0684016884511fe23e4353885712420ca41d688ff11f21ccc00388970f0a23140138087127e0a5c405402d8006001c000802b0f5a001401480af13da00440d08025009a0c444f480278ace001c461880b010e0eb4159891b0c26011434088f9094612bc34c86a702c6031200fca1b023a1a3415b8645005a243c5ca40118006001c0578001005600943d680050052007c01988eb0342225c3c288c500220104217847316c200dc10d8093108a2164158802700f600e445586a508de215c490803d059a286c47c8051005d00f605f80c90e3e1f3201bc0010056000c0128007000a00440208b6108e610bc05787ad003e00cc47581a10fde0c140ea808d115611bc02380550f9a1a3405f871e80672e9403680670085007e001800711ba00040158003004a001c21880050066019c01b8485015e00a43d681a1112e1e144628473009600f416683f70d1223e445589dd0de61a9c399846f018605fc42b8921003e027c3f78139101500ce000802b0006))) (q (ReplayFast.packedGroup 4 0x17aa000c003000e23c40218001015e051c02387ad0342225c3c2801312420d7419382770012086c1ec86c3060a002c1d682b3155200c4015868111f2193c34c873316a201342f5856d0ad60c3432880b3026d002e00280510032011c0018025000e0b0402d803f00a62954005802300ae0e2c025804108ad002600980af0006001c02387ad11e2248419381a106ba00140288553112e1e1401287ef05fe15c4422806506520eb4004805d0032014c2e382ab0145002614b803d005e247400d4005815e000c00388f1008e1eb40d08025112e1e1400988dd08e600143f782ff0086211400686a512420d741938329051e00b41d6829700a6005400480230d96016402f8060801b23dc0068020800b001c3d68005008623c444b8785006d001610d8025000e2374239842f11e21eb444b87850d4a191437783d900860c1416a89210d860c9c002846f11560e041c3801f00160eb404488f90071002e02d805314aa003a002c327000e1e1444b804303aa00d446e847303420014112800b0afa004459a88f90e6617b401d849f00120eb2002c1a1000e225c3c28005023600a403b80c10d4100e63998b43007500de47b8b71004100d60d08857132e1a940608020805b0ccc19882b100720214017402191ee243c01080368027000c0238007004a) (q (ReplayFast.packedGroup 3 0x10c42280c900921a2447c86190d4e1ccc478835d06ae25bc045802e800b011c10d8013060a0b54001800700021f343d68043019202bc0d0878511e204b425886a50c8a011404b89ff06ba09dc013817102da04543bf82230cad000600280510006001c02380250026010c00086a511ee00243f782ff108a283c47f81c5017e005c0118b5d11b9002600086a5121e23dc001800711e2010c05780470f5a225c3c280a10066004c0578003000e1e1444b814711e2010c00086a30d321a9447b890f00120eb4023821b060a00140288025003200fc00581c500ae0b9c1698061017e1cf2004cb51056626fc48d85ed003a) (ReplayFast.packedGroup 0 0x47002602bc00180070f0a225c3d681a100021f3400287ef05fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724139 : (runProg 6 (evenMask 217) (s1724139,get4 s1724139 0) p1724139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h28 h30 h43 h56 h58 h61 h64 h90 h120 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724139 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4009 u43 43),(R u1 Z5 1),(R u1 Z5 1)⟩,Z928,Z1957,Z3318⟩,⟨⟨(R u71 Z328 71),Z4086,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1163 71),(R u124 Z2269 124),Z3563⟩,⟨Z526,(R u124 Z1430 124),Z2560,Z3782⟩,⟨(R u71 Z745 71),Z1749,Z2770,(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4027 u90 90) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,Z976,(R u120 Z2056 120),Z3373⟩,⟨⟨(R u71 Z369 71),(R Z4106 u43 43),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u120 Z1212 120),Z2330,Z3613⟩,⟨Z578,Z1534,Z2616,Z3837⟩,⟨Z777,Z1799,(R Z2829 u56 56),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4045,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1046 u5 5),(R Z2138 u58 58),Z3430⟩,⟨⟨Z443,(R Z4128 u126 126),Z443,Z443⟩,(R u121 Z1274 121),(R (R Z2379 u112 112) u126 126),Z3665⟩,⟨Z632,Z1571,(R u120 Z2674 120),Z3883⟩,⟨(R u65 Z856 65),Z1853,(R u57 Z2927 57),Z3971⟩⟩,⟨⟨⟨Z185,(R Z4065 u96 96),Z185,Z185⟩,Z1114,(R Z2220 u123 123),Z3501⟩,⟨⟨Z470,(R Z4148 u112 112),Z470,Z470⟩,(R Z1366 u28 28),(R Z2460 u64 64),Z3733⟩,⟨Z704,(R u37 (R u1 Z1672 1) 37),(R u124 (R u120 Z2691 120) 124),(R Z3909 u96 96)⟩,⟨Z891,(R u101 Z1901 101),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4015 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,(R u37 (R u7 Z1973 7) 37),Z3323⟩,⟨⟨Z334,(R Z4090 u112 112),Z334,Z334⟩,(R u71 Z1174 71),(R u37 Z2281 37),Z3569⟩,⟨Z538,(R (R Z1469 u30 30) u61 61),(R Z2566 u58 58),Z3789⟩,⟨(R u71 Z751 71),Z1754,(R Z2777 u56 56),Z3939⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4033 u90 90) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z994 u28 28),(R u57 Z2074 57),Z3385⟩,⟨⟨(R u1 Z389 1),(R Z4112 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u120 Z1224 120),Z2340,Z3617⟩,⟨Z594,Z1554,Z2630,Z3866⟩,⟨Z785,Z1818,(R u128 (R u120 Z2887 120) 128),Z3955⟩⟩,⟨⟨⟨Z141,Z4051,Z141,Z141⟩,Z1054,Z2145,Z3436⟩,⟨⟨Z452,(R Z4132 u43 43),Z452,Z452⟩,(R u121 Z1280 121),(R Z2404 u43 43),Z3689⟩,⟨(R Z675 u30 30),Z1591,(R u124 (R u120 Z2678 120) 124),Z3895⟩,⟨Z868,Z1869,(R u121 Z2940 121),Z3975⟩⟩,⟨⟨⟨Z190,(R Z4069 u96 96),Z190,Z190⟩,Z1125,Z2234,Z3510⟩,⟨⟨Z481,(R Z4156 u126 126),Z481,Z481⟩,Z1375,(R u57 Z2493 57),Z3756⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1698 65) 101),(R u37 Z2703 37),Z3918⟩,⟨Z903,(R u37 Z1907 37),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4019 u90 90) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z956,(R u101 (R u71 Z1999 71) 101),Z3328⟩,⟨⟨(R u7 Z343 7),Z4094,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1184,(R u101 Z2304 101),Z3575⟩,⟨Z550,Z1489,(R Z2588 u122 122),Z3811⟩,⟨Z765,Z1758,(R u120 Z2791 120),Z3943⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4037,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1004,(R u121 Z2096 121),Z3395⟩,⟨⟨(R u1 Z402 1),(R Z4116 u43 43),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1239 57),Z2345,Z3632⟩,⟨Z598,Z1558,(R Z2642 u123 123),Z3875⟩,⟨Z811,Z1837,(R u128 (R u120 Z2900 120) 128),Z3961⟩⟩,⟨⟨⟨Z159,Z4055,Z159,Z159⟩,(R Z1072 u69 69),(R Z2164 u122 122),Z3445⟩,⟨⟨Z456,(R Z4138 u126 126),Z456,Z456⟩,(R (R Z1313 u30 30) u58 58),Z2436,Z3701⟩,⟨Z685,(R (R Z1604 u96 96) u127 127),(R u124 Z2682 124),Z3900⟩,⟨Z877,(R u101 Z1889 101),(R u121 Z2944 121),(R Z3981 u90 90)⟩⟩,⟨⟨⟨Z290,(R Z4073 u96 96),Z290,Z290⟩,Z1129,Z2251,Z3522⟩,⟨⟨Z493,(R (R Z4167 u126 126) u127 127),Z493,Z493⟩,Z1388,(R u121 Z2516 121),Z3760⟩,⟨(R u7 Z722 7),Z1723,(R Z2722 u61 61),(R Z3923 u43 43)⟩,⟨(R Z912 u90 90),(R u37 Z1911 37),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z3999 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4023 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,Z969,Z2029,Z3337⟩,⟨⟨(R u71 Z365 71),(R Z4102 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1199,(R u101 Z2316 101),Z3589⟩,⟨(R Z570 u28 28),Z1496,(R Z2593 u122 122),Z3825⟩,⟨Z772,Z1763,(R Z2804 u126 126),Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4041,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1020,(R u121 Z2109 121),Z3417⟩,⟨⟨(R u65 Z418 65),Z4120,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1248 57),Z2351,Z3653⟩,⟨(R Z625 u5 5),Z1563,Z2650,Z3879⟩,⟨(R u1 Z823 1),Z1843,(R u57 Z2920 57),(R Z3965 u96 96)⟩⟩,⟨⟨⟨Z181,Z4059,Z181,Z181⟩,(R Z1102 u30 30),(R Z2169 u122 122),Z3456⟩,⟨⟨Z461,(R Z4142 u43 43),Z461,Z461⟩,(R Z1362 u28 28),Z2444,Z3710⟩,⟨Z699,(R (R Z1630 u30 30) u64 64),(R u124 Z2687 124),Z3905⟩,⟨Z881,(R u101 Z1895 101),(R u57 Z3014 57),Z3985⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4079,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1139 7),(R u124 Z2259 124),Z3545⟩,⟨(R Z519 u43 43),(R Z1392 u123 123),(R u121 Z2529 121),Z3775⟩,⟨(R u71 Z736 71),Z1729,Z2748,Z3927⟩,⟨Z919,(R u101 Z1936 101),(R (R Z3233 u61 61) u64 64),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4010 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,Z932,Z1958,Z3319⟩,⟨⟨(R u71 Z330 71),(R Z4087 u43 43),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1167 71),(R Z2271 u112 112),Z3564⟩,⟨Z529,(R u124 Z1440 124),(R Z2562 u58 58),Z3783⟩,⟨(R u71 Z746 71),Z1750,Z2771,(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4028 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,Z982,(R Z2059 u112 112),Z3375⟩,⟨⟨(R u71 Z370 71),(R Z4107 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 Z1215 120),Z2332,Z3614⟩,⟨Z579,(R (R (R Z1549 u90 90) u96 96) u126 126),Z2618,Z3841⟩,⟨Z778,Z1813,(R u120 Z2833 120),(R Z3952 u43 43)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4048 u126 126),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1049 u5 5),(R Z2140 u58 58),Z3432⟩,⟨⟨Z444,(R Z4129 u126 126),Z444,Z444⟩,(R u121 Z1276 121),Z2382,Z3666⟩,⟨Z635,Z1572,(R u124 Z2675 124),Z3884⟩,⟨Z859,Z1854,(R u57 Z2928 57),(R Z3972 u43 43)⟩⟩,⟨⟨⟨Z187,(R Z4066 u96 96),Z187,Z187⟩,Z1121,(R Z2221 u123 123),Z3505⟩,⟨⟨Z473,(R (R Z4151 u112 112) u126 126),Z473,Z473⟩,Z1369,(R Z2461 u64 64),Z3746⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1677 1) 37),(R u120 Z2692 120),(R Z3910 u96 96)⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),(R u121 Z3149 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4016 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,Z947,(R u37 (R u7 Z1974 7) 37),Z3324⟩,⟨⟨(R u7 Z337 7),Z4091,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1175 71),(R u37 Z2285 37),Z3570⟩,⟨Z540,(R (R Z1470 u30 30) u61 61),(R Z2567 u58 58),Z3792⟩,⟨Z758,Z1755,(R u120 Z2780 120),Z3940⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z996 u28 28),(R u57 Z2083 57),Z3386⟩,⟨⟨(R u1 Z392 1),(R Z4113 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u120 Z1227 120),Z2341,Z3618⟩,⟨Z595,Z1555,Z2632,Z3868⟩,⟨Z795,Z1819,(R u128 (R u120 Z2894 120) 128),(R Z3958 u126 126)⟩⟩,⟨⟨⟨Z155,Z4052,Z155,Z155⟩,Z1056,Z2152,Z3437⟩,⟨⟨Z453,(R Z4133 u112 112),Z453,Z453⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2408 u43 43),Z3690⟩,⟨(R Z676 u30 30),(R (R Z1601 u96 96) u127 127),(R u120 Z2679 120),Z3896⟩,⟨Z869,Z1870,(R u121 Z2941 121),(R Z3978 u126 126)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4070 u96 96),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1126,Z2236,Z3512⟩,⟨⟨Z484,(R Z4157 u127 127),Z484,Z484⟩,Z1378,(R u57 Z2497 57),Z3757⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1703 65) 101),(R u37 Z2706 37),Z3920⟩,⟨Z906,(R u37 Z1908 37),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4020 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,Z958,(R u101 (R u71 Z2000 71) 101),Z3331⟩,⟨⟨(R u7 Z344 7),(R Z4099 u126 126),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1187,(R u101 Z2307 101),Z3577⟩,⟨Z559,Z1493,(R Z2589 u122 122),Z3816⟩,⟨Z768,Z1759,(R u120 Z2792 120),Z3944⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4038,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1006,(R u121 Z2100 121),Z3408⟩,⟨⟨(R u1 Z405 1),(R Z4117 u43 43),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u57 Z1242 57),Z2346,Z3635⟩,⟨Z612,Z1559,(R Z2644 u123 123),Z3876⟩,⟨(R u1 Z814 1),Z1839,(R u128 (R u120 Z2903 120) 128),(R Z3962 u90 90)⟩⟩,⟨⟨⟨Z160,Z4056,Z160,Z160⟩,Z1076,(R Z2166 u122 122),Z3446⟩,⟨⟨Z457,(R Z4139 u127 127),Z457,Z457⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2437,Z3703⟩,⟨Z688,Z1614,(R u124 (R u120 Z2684 120) 124),Z3901⟩,⟨Z878,(R u101 Z1890 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3982⟩⟩,⟨⟨⟨Z293,(R Z4074 u96 96),Z293,Z293⟩,(R u7 Z1132 7),(R u124 Z2252 124),Z3524⟩,⟨Z494,(R Z1389 u123 123),(R u121 Z2519 121),Z3762⟩,⟨(R u7 Z723 7),Z1724,(R u101 Z2729 101),(R Z3924 u43 43)⟩,⟨(R Z914 u90 90),(R u37 Z1913 37),Z3230,Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4024 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z970,(R Z2034 u56 56),Z3339⟩,⟨⟨(R u71 Z366 71),Z4103,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1205 u56 56),(R u101 Z2317 101),Z3591⟩,⟨(R Z571 u28 28),Z1497,Z2594,Z3830⟩,⟨Z774,Z1765,Z2806,Z3948⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4042 u43 43),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1021,Z2117,Z3424⟩,⟨⟨(R u65 Z424 65),Z4121,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1250 57),Z2362,Z3654⟩,⟨Z626,Z1566,Z2651,Z3880⟩,⟨(R u65 Z840 65),Z1844,(R u57 Z2921 57),Z3966⟩⟩,⟨⟨⟨Z182,Z4060,Z182,Z182⟩,Z1104,Z2205,Z3458⟩,⟨⟨Z462,(R (R Z4145 u43 43) u126 126),Z462,Z462⟩,(R Z1363 u28 28),(R Z2456 u64 64),Z3712⟩,⟨Z701,(R (R Z1631 u28 28) u64 64),(R u124 Z2688 124),Z3906⟩,⟨Z882,(R u101 Z1896 101),(R u128 (R u124 Z3095 124) 128),Z3986⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4082,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1145 7),(R u124 Z2263 124),Z3546⟩,⟨Z522,(R Z1393 u123 123),(R u121 Z2532 121),Z3776⟩,⟨(R u71 Z739 71),Z1732,Z2753,Z3928⟩,⟨Z922,(R u101 Z1937 101),(R (R Z3234 u61 61) u64 64),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4011,(R u1 Z15 1),(R u1 Z15 1)⟩,Z938,(R u37 (R u7 Z1962 7) 37),Z3321⟩,⟨⟨(R u71 Z332 71),(R Z4088 u43 43),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1169 71),Z2276,Z3566⟩,⟨Z531,(R (R Z1441 u90 90) u96 96),(R Z2563 u58 58),Z3784⟩,⟨(R u71 Z748 71),Z1752,Z2773,(R Z3937 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4029 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,Z989,Z2064,Z3382⟩,⟨⟨Z386,Z4108,Z386,Z386⟩,Z1220,Z2335,Z3615⟩,⟨Z581,(R (R (R Z1552 u90 90) u96 96) u126 126),Z2619,Z3854⟩,⟨Z779,Z1814,(R u120 Z2839 120),(R Z3953 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4049 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1051,(R Z2141 u58 58),Z3433⟩,⟨⟨Z446,(R Z4130 u127 127),Z446,Z446⟩,(R u121 Z1277 121),Z2385,Z3668⟩,⟨(R Z651 u69 69),Z1579,Z2676,Z3885⟩,⟨Z864,Z1865,(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z3973 u112 112)⟩⟩,⟨⟨⟨Z188,(R Z4067 u96 96),Z188,Z188⟩,Z1123,(R Z2222 u123 123),Z3508⟩,⟨⟨Z477,(R (R Z4152 u112 112) u127 127),Z477,Z477⟩,Z1370,Z2488,Z3752⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1678 1) 37),(R u124 Z2693 124),Z3914⟩,⟨Z897,Z1905,(R u121 Z3150 121),(R Z3991 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4017 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,Z948,(R u101 (R u71 Z1988 71) 101),Z3325⟩,⟨⟨(R u7 Z340 7),Z4092,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1177,(R u37 Z2291 37),Z3572⟩,⟨Z541,(R (R Z1472 u30 30) u61 61),Z2574,Z3801⟩,⟨Z761,Z1756,(R u120 Z2783 120),Z3941⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4035 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,Z998,(R Z2086 u43 43),Z3388⟩,⟨⟨(R u1 Z395 1),Z4114,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1229 u96 96),Z2342,Z3619⟩,⟨Z596,Z1556,Z2639,Z3873⟩,⟨(R (R Z808 u96 96) u112 112),Z1825,(R u128 (R u120 Z2896 120) 128),(R Z3959 u127 127)⟩⟩,⟨⟨⟨Z156,Z4053,Z156,Z156⟩,Z1058,Z2158,Z3439⟩,⟨⟨Z454,Z4134,Z454,Z454⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2432 u112 112) u127 127),Z3691⟩,⟨(R Z678 u30 30),(R (R Z1602 u96 96) u127 127),(R u120 Z2680 120),Z3897⟩,⟨Z873,(R u37 Z1885 37),(R u121 Z2942 121),(R Z3979 u127 127)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z4071 u43 43) u96 96),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1127,Z2238,Z3515⟩,⟨⟨(R Z487 u90 90),(R Z4160 u126 126),(R Z487 u90 90),(R Z487 u90 90)⟩,Z1381,(R u57 Z2499 57),Z3758⟩,⟨(R u7 Z719 7),(R u101 (R u65 Z1704 65) 101),(R u37 Z2710 37),Z3921⟩,⟨Z909,(R u37 Z1909 37),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),(R Z3997 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4021 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z964,Z2011,Z3333⟩,⟨⟨Z360,(R Z4100 u126 126),Z360,Z360⟩,Z1193,(R u101 Z2310 101),Z3578⟩,⟨(R Z567 u28 28),Z1494,(R Z2591 u122 122),Z3820⟩,⟨Z770,Z1760,(R u120 Z2795 120),(R Z3945 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4039,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1018,(R u121 Z2102 121),Z3412⟩,⟨⟨Z410,(R Z4118 u112 112),Z410,Z410⟩,(R u57 Z1244 57),Z2348,Z3645⟩,⟨(R Z620 u5 5),Z1560,(R Z2645 u123 123),Z3877⟩,⟨(R u1 Z817 1),Z1840,(R u128 (R u120 Z2905 120) 128),Z3963⟩⟩,⟨⟨⟨Z161,(R Z4057 u43 43),Z161,Z161⟩,Z1088,(R Z2167 u122 122),Z3449⟩,⟨⟨Z459,(R (R Z4140 u43 43) u112 112),Z459,Z459⟩,Z1341,Z2439,Z3707⟩,⟨Z697,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u120 Z2685 120),(R Z3903 u90 90)⟩,⟨Z879,(R u101 Z1891 101),(R u57 Z3010 57),Z3983⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4077 u96 96) u126 126),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1135 7),Z2253,Z3531⟩,⟨Z496,(R Z1390 u123 123),(R u121 Z2523 121),Z3763⟩,⟨(R u7 Z725 7),Z1726,(R u101 Z2745 101),(R Z3925 u112 112)⟩,⟨(R Z916 u90 90),(R u101 Z1932 101),Z3231,(R Z4002 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4025 u90 90),Z35,Z35⟩,Z971,(R u120 Z2049 120),Z3341⟩,⟨⟨(R u71 Z367 71),Z4104,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1206 u56 56),Z2325,Z3596⟩,⟨(R Z572 u28 28),Z1498,Z2607,Z3833⟩,⟨Z775,(R Z1787 u43 43),Z2817,Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4043 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1022,Z2122,Z3425⟩,⟨⟨Z436,Z4122,Z436,Z436⟩,(R u57 Z1251 57),Z2373,Z3661⟩,⟨Z628,Z1568,Z2657,Z3881⟩,⟨(R u65 Z847 65),Z1845,(R u57 Z2922 57),Z3968⟩⟩,⟨⟨⟨Z183,(R Z4063 u126 126),Z183,Z183⟩,Z1107,(R Z2217 u123 123),Z3469⟩,⟨⟨Z465,(R (R Z4146 u43 43) u127 127),Z465,Z465⟩,(R Z1364 u28 28),(R Z2458 u64 64),Z3713⟩,⟨Z702,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2689,Z3907⟩,⟨Z884,(R u101 Z1898 101),(R u128 (R u124 Z3096 124) 128),Z3987⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4084,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1148 7),Z2264,Z3547⟩,⟨Z523,Z1428,Z2541,Z3778⟩,⟨(R u71 Z740 71),Z1734,Z2758,Z3929⟩,⟨Z924,(R u101 Z1938 101),(R (R Z3235 u61 61) u64 64),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4012,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,(R u37 (R u7 Z1971 7) 37),Z3322⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4089 u112 112),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1172 71),(R u37 Z2278 37),Z3568⟩,⟨Z535,Z1447,(R Z2565 u58 58),Z3786⟩,⟨(R u71 Z749 71),Z1753,(R Z2776 u56 56),(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4032 u90 90) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z992 u28 28),(R u57 Z2070 57),Z3384⟩,⟨⟨Z387,Z4109,Z387,Z387⟩,(R u120 Z1221 120),Z2339,Z3616⟩,⟨Z593,Z1553,Z2620,Z3861⟩,⟨Z780,Z1817,(R Z2858 u127 127),Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4050 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1053,(R Z2143 u58 58),Z3434⟩,⟨⟨Z450,(R Z4131 u127 127),Z450,Z450⟩,(R u121 Z1279 121),Z2392,Z3670⟩,⟨Z652,Z1590,Z2677,Z3886⟩,⟨Z866,Z1868,(R u121 Z2939 121),Z3974⟩⟩,⟨⟨⟨Z189,(R Z4068 u96 96),Z189,Z189⟩,Z1124,Z2223,Z3509⟩,⟨⟨Z479,Z4153,Z479,Z479⟩,Z1373,(R u57 Z2490 57),Z3753⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1692 65) 101),Z2700,Z3915⟩,⟨Z902,(R u37 Z1906 37),(R (R Z3155 u126 126) u127 127),(R Z3992 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4018 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,Z952,(R u101 (R u71 Z1997 71) 101),Z3327⟩,⟨⟨(R u7 Z342 7),Z4093,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,(R Z2299 u61 61),Z3574⟩,⟨Z546,Z1487,Z2586,Z3810⟩,⟨Z764,Z1757,Z2786,(R Z3942 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R u65 Z66 65),(R u65 Z66 65)⟩,Z999,(R u121 Z2093 121),Z3390⟩,⟨⟨(R u1 Z398 1),Z4115,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1235,Z2343,Z3620⟩,⟨Z597,Z1557,(R Z2641 u123 123),Z3874⟩,⟨(R (R Z809 u96 96) u112 112),Z1830,(R u128 (R u120 Z2899 120) 128),Z3960⟩⟩,⟨⟨⟨Z158,Z4054,Z158,Z158⟩,Z1067,Z2161,Z3443⟩,⟨⟨Z455,Z4135,Z455,Z455⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2433 u112 112) u127 127),Z3696⟩,⟨Z682,(R (R Z1603 u96 96) u127 127),(R u124 Z2681 124),Z3899⟩,⟨Z875,(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121),Z3980⟩⟩,⟨⟨⟨Z287,(R (R Z4072 u96 96) u112 112),Z287,Z287⟩,Z1128,Z2241,Z3519⟩,⟨⟨(R Z490 u90 90),(R Z4161 u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,Z1384,(R u57 Z2503 57),Z3759⟩,⟨(R u7 Z720 7),Z1712,(R u37 Z2716 37),Z3922⟩,⟨(R Z911 u90 90),(R u37 Z1910 37),(R (R (R Z3183 u30 30) u58 58) u61 61),(R Z3998 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4022 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,Z966,Z2022,Z3335⟩,⟨⟨(R u71 Z362 71),(R Z4101 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1196,(R u101 Z2311 101),Z3579⟩,⟨(R Z569 u28 28),Z1495,(R Z2592 u122 122),Z3823⟩,⟨Z771,Z1761,Z2798,Z3946⟩⟩,⟨⟨⟨Z87,Z4040,Z87,Z87⟩,Z1019,(R u121 Z2106 121),Z3415⟩,⟨⟨(R u65 Z415 65),(R Z4119 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1245 57),Z2349,Z3651⟩,⟨(R Z621 u5 5),Z1562,Z2647,Z3878⟩,⟨(R u1 Z821 1),Z1842,(R u120 Z2908 120),Z3964⟩⟩,⟨⟨⟨Z179,(R Z4058 u112 112),Z179,Z179⟩,(R Z1097 u30 30),(R Z2168 u122 122),Z3454⟩,⟨⟨Z460,(R Z4141 u43 43),Z460,Z460⟩,Z1360,Z2442,Z3708⟩,⟨Z698,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 Z2686 120),(R Z3904 u90 90)⟩,⟨Z880,(R u101 Z1892 101),(R u57 Z3012 57),(R Z3984 u96 96)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4078 u96 96) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1137 7),(R u124 Z2257 124),Z3534⟩,⟨(R Z515 u43 43),(R Z1391 u123 123),(R u121 Z2525 121),Z3764⟩,⟨(R u71 Z733 71),Z1728,(R u101 Z2746 101),(R Z3926 u112 112)⟩,⟨Z917,(R u101 Z1933 101),(R (R Z3232 u61 61) u64 64),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4026 u43 43) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,Z973,(R u120 Z2053 120),Z3372⟩,⟨⟨(R u71 Z368 71),Z4105,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1209,Z2329,Z3610⟩,⟨Z576,Z1499,Z2615,Z3835⟩,⟨Z776,(R Z1791 u43 43),Z2824,Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4044,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,Z2126,Z3427⟩,⟨⟨Z440,Z4123,Z440,Z440⟩,(R u57 Z1254 57),(R (R Z2376 u112 112) u126 126),Z3663⟩,⟨Z631,Z1569,Z2663,Z3882⟩,⟨(R u65 Z849 65),Z1848,(R u57 Z2926 57),Z3969⟩⟩,⟨⟨⟨Z184,(R Z4064 u127 127),Z184,Z184⟩,Z1113,(R Z2219 u123 123),Z3488⟩,⟨⟨Z467,(R Z4147 u112 112),Z467,Z467⟩,(R Z1365 u28 28),(R Z2459 u64 64),Z3715⟩,⟨Z703,(R u37 (R u1 Z1666 1) 37),(R u124 (R u120 Z2690 120) 124),Z3908⟩,⟨Z887,(R u101 Z1899 101),(R u128 (R u124 Z3097 124) 128),Z3988⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4085,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1149 7),(R u124 Z2265 124),Z3550⟩,⟨Z525,(R u124 Z1429 124),Z2554,Z3780⟩,⟨(R u71 Z742 71),Z1735,Z2762,Z3930⟩,⟨Z926,(R u101 Z1939 101),Z3317,Z4008⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724139 ok1724139)
