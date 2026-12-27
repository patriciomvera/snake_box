import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2294815 : Store4 := (node (node (node (node (node (lf 57349) (lf 417827) (lf 7315742765) (lf 85772107743256)) (node (lf 1543675923) (lf 21475369008) (lf 139104060407996) (lf 12482797626)) (node (lf 8117414157133615939732) (lf 101553901283135817486237712) (lf 3359011) (lf 16912449656)) (node (lf 2751782949) (lf 105181121531399715726983244) (lf 3539297) (lf 2751782949))) (node (node (lf 1105927) (lf 103366241058964) (lf 132507057627309) (lf 10469531676)) (node (lf 46732801187861) (lf 14228750533) (lf 16175079617) (lf 12885884992)) (node (lf 106113677893785) (lf 118761551593620) (lf 3359031) (lf 106113677893785)) (node (lf 129205167038635) (lf 53332690001951) (lf 3375481) (lf 129205167038635))) (node (node (lf 79791760605864921497911300) (lf 1414197357163462698) (lf 1007735) (lf 13892911144)) (node (lf 84023517438318590189256710) (lf 972891882211803272) (lf 3416479) (lf 13422755912)) (node (lf 1351717) (lf 119311441666201) (lf 3227975) (lf 1351717)) (node (lf 7449485359) (lf 892997) (lf 3383707) (lf 7449485359))) (node (node (lf 385055) (lf 139100906021021) (lf 25233924214) (lf 131952938975276)) (node (lf 32437673631771) (lf 15906480325) (lf 3457297) (lf 14228062292)) (node (lf 99517413531813) (lf 122060556427418) (lf 3539285) (lf 99517413531813)) (node (lf 62126769446953) (lf 6912811049) (lf 1105987) (lf 62126769446953)))) (node (node (node (lf 9518817198302440767492) (lf 1482805) (lf 68727060930637) (lf 102264782405656)) (node (lf 1220629) (lf 21475369008) (lf 1720444884832141406) (lf 117660227125306)) (node (lf 2080595991) (lf 5704933395) (lf 3162411) (lf 2080595991)) (node (lf 828755251310133384) (lf 139103053766813) (lf 3506533) (lf 828755251310133384))) (node (node (lf 581639) (lf 170432221560870) (lf 69826572574827) (lf 123155772080156)) (node (lf 99516339658901) (lf 127008023060679) (lf 3162371) (lf 14227767363)) (node (lf 8265006124671624773776) (lf 52232641470487) (lf 3522871) (lf 8265006124671624773776)) (node (lf 26941055131685) (lf 140202699612375) (lf 3506553) (lf 26941055131685))) (node (node (lf 24740152582149) (lf 104466222637226) (lf 1007667) (lf 126455112319016)) (node (lf 153933305790472) (lf 1925325) (lf 3547567) (lf 14362001487)) (node (lf 3020202019) (lf 123709622395033) (lf 3260747) (lf 3020202019)) (node (lf 12819243183) (lf 195720318058532) (lf 3539327) (lf 12819243183))) (node (node (lf 1302663) (lf 106115557073053) (lf 8389615675) (lf 109963242962996)) (node (lf 10404369013426501148690) (lf 778319) (lf 3277079) (lf 14362280022)) (node (lf 2751782947) (lf 53332555816989) (lf 3359067) (lf 2751782947)) (node (lf 106114751783081) (lf 991305) (lf 14227767303) (lf 106114751783081)))) (node (node (node (lf 1409359877) (lf 169328347856916) (lf 7315497005) (lf 123155503644696)) (node (lf 29139004465171) (lf 581699) (lf 17114833137) (lf 109964048269376)) (node (lf 12819112095) (lf 51132995510293) (lf 3440941) (lf 12819112095)) (node (lf 32438747504683) (lf 139103053717709) (lf 3285391) (lf 32438747504683))) (node (node (lf 1630343) (lf 106115288703145) (lf 69826438324271) (lf 139648446742556)) (node (lf 116558702772373) (lf 1646665) (lf 3227907) (lf 16912449603)) (node (lf 2885984291) (lf 122060287959238) (lf 3375425) (lf 2885984291)) (node (lf 11068532859376786292772) (lf 1585320401457348688) (lf 3375485) (lf 11068532859376786292772))) (node (node (lf 9887797112474236461060) (lf 106115557187765) (lf 8121147495) (lf 98967589650476)) (node (lf 119309428007061) (lf 6241787981) (lf 3326217) (lf 983119)) (node (lf 3557105701) (lf 1794139) (lf 3211601) (lf 3557105701)) (node (lf 1450033) (lf 130857387475110) (lf 11274616839) (lf 1450033))) (node (node (lf 927837191354318982) (lf 139100905906333) (lf 8255135803) (lf 117659824472116)) (node (lf 1286173) (lf 1827023) (lf 3522841) (lf 15033368672)) (node (lf 6912532515) (lf 53332555767837) (lf 3277151) (lf 6912532515)) (node (lf 132503030833297) (lf 8121098281) (lf 15033491552) (lf 132503030833297)))) (node (node (node (lf 4630618117) (lf 846777897163456660) (lf 132507057873069) (lf 139648178307096)) (node (lf 46731190542357) (lf 5704884293) (lf 17114734785) (lf 117660629778496)) (node (lf 14966579351) (lf 12544200348022960848916) (lf 3424565) (lf 14966579351)) (node (lf 58827026554915) (lf 1826911) (lf 3391859) (lf 58827026554915))) (node (node (lf 40133315338245) (lf 105565532881064) (lf 131407411994799) (lf 105564391079976)) (node (lf 2080579607) (lf 7969930299079227113608) (lf 3293443) (lf 117661166649416)) (node (lf 1351843) (lf 122060220711062) (lf 3506497) (lf 1351843)) (node (lf 8707709976289488486564) (lf 15101304993) (lf 3473789) (lf 8707709976289488486564))) (node (node (lf 112161729937549) (lf 103916399665309) (lf 8523800663) (lf 116559775957036)) (node (lf 7969822186296669536392) (lf 14027432133) (lf 3244303) (lf 117661971955796)) (node (lf 3557072901) (lf 104576584825608357357961242) (lf 3375445) (lf 3557072901)) (node (lf 35737416605737) (lf 843817) (lf 12080701492) (lf 35737416605737))) (node (node (lf 5435957257) (lf 140200551866543) (lf 208915598884972) (lf 12080578612)) (node (lf 1279072873654419468) (lf 53331750395921) (lf 3391773) (lf 138553901154406)) (node (lf 127004935774371) (lf 68725718556749) (lf 3408225) (lf 127004935774371)) (node (lf 3959857203) (lf 1941739) (lf 1106040) (lf 3959857203))))) (node (node (node (node (lf 155653) (lf 417811) (lf 68726792478765) (lf 92369177608216)) (node (lf 1812111379) (lf 21475369008) (lf 2089087) (lf 109963645616186)) (node (lf 8117414157133615939724) (lf 132506252353737) (lf 3457315) (lf 17046683768)) (node (lf 101716168319113) (lf 123709890978005) (lf 3391845) (lf 101716168319113))) (node (node (lf 73735) (lf 3422871575) (lf 139104127393965) (lf 109961632350236)) (node (lf 46732801122309) (lf 1630279) (lf 139654889996480) (lf 138551351017536)) (node (lf 123705863938201) (lf 120960574849172) (lf 3408183) (lf 123705863938201)) (node (lf 102816082649251) (lf 69825498701855) (lf 3408249) (lf 102816082649251))) (node (node (lf 110512261177481) (lf 1414197357163462682) (lf 974931) (lf 116559507521576)) (node (lf 86871620378758) (lf 876635) (lf 3449251) (lf 138551887888456)) (node (lf 29139809902627) (lf 123709622493385) (lf 3162443) (lf 29139809902627)) (node (lf 3154468903) (lf 892965) (lf 3408255) (lf 3154468903))) (node (node (lf 9961593105864873607174) (lf 106115557138605) (lf 8523849851) (lf 11543707692)) (node (lf 32437539397651) (lf 15906480269) (lf 3178773) (lf 138552693194836)) (node (lf 94569275629730) (lf 1810525) (lf 3359063) (lf 94569275629730)) (node (lf 62126769446929) (lf 991345) (lf 13422878792) (lf 62126769446929)))) (node (node (node (lf 1335431) (lf 29140480991253) (lf 68727060930605) (lf 105563317338136)) (node (lf 15944596496403) (lf 21475369008) (lf 1720444884832075870) (lf 126456320278586)) (node (lf 6375596059) (lf 102157552558725185994768402) (lf 3195179) (lf 6375596059)) (node (lf 828759099802173576) (lf 123709890928845) (lf 3178861) (lf 828759099802173576))) (node (node (lf 1122439) (lf 170432221560854) (lf 69826572574823) (lf 126454307012636)) (node (lf 117108525703317) (lf 963883583378350214) (lf 3187075) (lf 14362001475)) (node (lf 8265006124671624741008) (lf 12618104422856248672326) (lf 3359035) (lf 8265006124671624741008)) (node (lf 59926672416811) (lf 9371954918371161129118) (lf 3539321) (lf 59926672416811))) (node (node (lf 24740957921293) (lf 104466222637210) (lf 679987) (lf 131952670539816)) (node (lf 153933305774088) (lf 128657491869900) (lf 3383707) (lf 15033172047)) (node (lf 3557072931) (lf 1008925627905638600) (lf 3293515) (lf 3557072931)) (node (lf 12819226795) (lf 1892455) (lf 10201653272) (lf 12819226795))) (node (node (lf 1433735) (lf 103915996946589) (lf 8523833451) (lf 12080242740)) (node (lf 102815008792731) (lf 909391) (lf 3408153) (lf 138552827412566)) (node (lf 3154452519) (lf 68725718605909) (lf 3178845) (lf 3154452519)) (node (lf 106114751766697) (lf 991273) (lf 14228185172) (lf 106114751766697)))) (node (node (node (lf 2483101701) (lf 1387137825643986964) (lf 68726792233005) (lf 131951596797976)) (node (lf 46732801122323) (lf 680003) (lf 17114833121) (lf 12885549120)) (node (lf 10671579287) (lf 1531274456545771588) (lf 3457325) (lf 10671579287)) (node (lf 32438613270563) (lf 121510330736797) (lf 3342703) (lf 32438613270563))) (node (node (lf 1122313) (lf 106115288703129) (lf 69826438291503) (lf 94569274638376)) (node (lf 116560313417877) (lf 44535120453701) (lf 3252619) (lf 13422420040)) (node (lf 2886000675) (lf 122060287959190) (lf 3408193) (lf 2886000675)) (node (lf 11068532859376786292748) (lf 193520556818524) (lf 3391869) (lf 11068532859376786292748))) (node (node (lf 95118293082253) (lf 106115557187757) (lf 8121147479) (lf 105564659515436)) (node (lf 119309428072601) (lf 7315529805) (lf 3326221) (lf 1695864)) (node (lf 29140078338053) (lf 6241869851) (lf 3244369) (lf 29140078338053)) (node (lf 35737416622125) (lf 925799) (lf 11275395112) (lf 35737416622125))) (node (node (lf 1187857) (lf 106115691405487) (lf 2072701) (lf 123157382692916)) (node (lf 1279038238836817932) (lf 1712209) (lf 3195163) (lf 138553498501216)) (node (lf 6912598055) (lf 68725987057741) (lf 3318163) (lf 6912598055)) (node (lf 132504104607913) (lf 8120770601) (lf 15436144742) (lf 132504104607913)))) (node (node (node (lf 2483200005) (lf 103366442524836) (lf 139104127639725) (lf 92369446043676)) (node (lf 29138736029701) (lf 5704818693) (lf 16980517089) (lf 123158187999296)) (node (lf 88521357631641) (lf 1531274456545656852) (lf 3473717) (lf 88521357631641)) (node (lf 10994736874783114616866) (lf 53332690034775) (lf 3424627) (lf 10994736874783114616866))) (node (node (lf 22541666230281) (lf 105565532782744) (lf 1974385) (lf 11274838056)) (node (lf 5838675991) (lf 936859236700815496) (lf 3318163) (lf 123158724870216)) (node (lf 11476983971) (lf 123709622509781) (lf 3522881) (lf 11476983971)) (node (lf 8707655931444491223180) (lf 1925351) (lf 3506557) (lf 8707655931444491223180))) (node (node (lf 253969) (lf 139100906021045) (lf 1040503) (lf 117659287601196)) (node (lf 7969822190145161576584) (lf 14832771277) (lf 3260687) (lf 123159530176596)) (node (lf 95119098552483) (lf 14967087323) (lf 3391829) (lf 95119098552483)) (node (lf 35737416605713) (lf 8121098343) (lf 12483354682) (lf 35737416605713))) (node (node (lf 5436219409) (lf 140200551866527) (lf 208915598884956) (lf 138550545711156)) (node (lf 121506840682651) (lf 62128917192777) (lf 3440925) (lf 139653412798566)) (node (lf 127005338443943) (lf 51132995575837) (lf 3440993) (lf 127005338443943)) (node (lf 3557187619) (lf 1941613) (lf 16912449543) (lf 3557187619))))) (node (node (node (node (lf 286725) (lf 3959840803) (lf 8389533805) (lf 94568200896536)) (node (lf 5570207763) (lf 2621505) (lf 14093884496544902529118) (lf 13893058618)) (node (lf 8117414155484147122316) (lf 5839167571) (lf 3211559) (lf 8117414155484147122316)) (node (lf 6789194545579406164104) (lf 139103053766869) (lf 3424613) (lf 6789194545579406164104))) (node (node (lf 188423) (lf 7986274327) (lf 1080994218401956012) (lf 10469629980)) (node (lf 83417800140907063963435012) (lf 56630687899719) (lf 139654084690112) (lf 139650862661696)) (node (lf 123708011454621) (lf 990910679573102740) (lf 3424567) (lf 123708011454621)) (node (lf 129205167055019) (lf 105785658223678075989245982) (lf 3424633) (lf 129205167055019))) (node (node (lf 110512261243017) (lf 1414197357163397146) (lf 974899) (lf 117659019165736)) (node (lf 1253401) (lf 12175328519692063703106) (lf 3482023) (lf 14227767375)) (node (lf 2751766563) (lf 123709622493337) (lf 3195211) (lf 2751766563)) (node (lf 7449468971) (lf 565285) (lf 3441023) (lf 7449468971))) (node (node (lf 1187975) (lf 106115557138589) (lf 8389615723) (lf 105565196386356)) (node (lf 50031738724379) (lf 663631) (lf 3195157) (lf 123159664394326)) (node (lf 98967590576290) (lf 53332555817045) (lf 3424599) (lf 98967590576290)) (node (lf 97318524526761) (lf 925769) (lf 1105999) (lf 97318524526761)))) (node (node (node (lf 1327238) (lf 1387137825643986964) (lf 8389501005) (lf 13892780056)) (node (lf 29138736029715) (lf 106115557105825) (lf 1720444884563640414) (lf 12483231802)) (node (lf 6375596055) (lf 1744981) (lf 3309867) (lf 6375596055)) (node (lf 828759099802157192) (lf 139103322218709) (lf 3211631) (lf 828759099802157192))) (node (node (lf 1237127) (lf 1396180759026647062) (lf 69826572574767) (lf 10469965852)) (node (lf 117110136316053) (lf 1035941177416278150) (lf 3195139) (lf 15435874371)) (node (lf 1335331) (lf 12618104422856248672278) (lf 3522875) (lf 1335331)) (node (lf 26941055082509) (lf 9371954918370892693662) (lf 3187075) (lf 26941055082509))) (node (node (lf 24740957888517) (lf 103366643761306) (lf 1666398940255895602) (lf 11275272232)) (node (lf 101715094462601) (lf 1679437) (lf 3178761) (lf 15435874383)) (node (lf 29140078370853) (lf 1008925627905638552) (lf 3342667) (lf 29140078370853)) (node (lf 16040452267) (lf 7449927719) (lf 10469212167) (lf 16040452267))) (node (node (lf 1433759) (lf 139100905971885) (lf 8523833435) (lf 13893009460)) (node (lf 120409073885339) (lf 1712335) (lf 3424537) (lf 126458870415456)) (node (lf 6912548903) (lf 53332555767885) (lf 3211615) (lf 6912548903)) (node (lf 97318390276241) (lf 598057) (lf 14362001415) (lf 97318390276241)))) (node (node (node (lf 4630585349) (lf 1387137825643986964) (lf 110016824881924623630434348) (lf 10201530392)) (node (lf 15944596496389) (lf 1613893) (lf 17114833089) (lf 13893107776)) (node (lf 12819095707) (lf 1531274456545771540) (lf 3375413) (lf 12819095707)) (node (lf 58826892337187) (lf 139103053717661) (lf 3482023) (lf 58826892337187))) (node (node (lf 13745036271621) (lf 101716973658265) (lf 110620845065368920025317422) (lf 98967321215016)) (node (lf 1237015) (lf 44535120437257) (lf 3260675) (lf 13893173320)) (node (lf 10699336765825203077155) (lf 118761685827734) (lf 3440961) (lf 10699336765825203077155)) (node (lf 11068532859376786243596) (lf 193520556818512) (lf 3416479) (lf 11068532859376786243596))) (node (node (lf 112711552966797) (lf 106115557187741) (lf 991351) (lf 109962706092076)) (node (lf 6789122479188201341064) (lf 7315497029) (lf 3162383) (lf 16912449615)) (node (lf 3557138469) (lf 6376087579) (lf 3342673) (lf 3557138469)) (node (lf 35737416622121) (lf 991335) (lf 11543830572) (lf 35737416622121))) (node (node (lf 1140957193) (lf 106115691405471) (lf 68727732019293) (lf 126455917625396)) (node (lf 10478164980977407000588) (lf 53331750395977) (lf 3277083) (lf 131956831289446)) (node (lf 88859811084653856798556166) (lf 53332555702301) (lf 3342687) (lf 88859811084653856798556166)) (node (lf 8855301943827497320592) (lf 7315742763) (lf 16107233392) (lf 8855301943827497320592)))) (node (node (node (lf 4630683653) (lf 103366442524820) (lf 139104396091597) (lf 98966515908636)) (node (lf 46732801155093) (lf 117111747322053) (lf 16980517057) (lf 126456722931776)) (node (lf 106113677910169) (lf 120960776315076) (lf 3506485) (lf 106113677910169)) (node (lf 10994736881380318601250) (lf 69825498701915) (lf 3539315) (lf 10994736881380318601250))) (node (node (lf 40133852274697) (lf 67623924883483) (lf 16174948529) (lf 109962437656616)) (node (lf 5838659603) (lf 972888033719779464) (lf 3326211) (lf 126457259802696)) (node (lf 1368227) (lf 119311441764553) (lf 3547567) (lf 1368227)) (node (lf 8707709974640019669132) (lf 1892515) (lf 3539325) (lf 8707709974640019669132))) (node (node (lf 385041) (lf 103916399599773) (lf 974951) (lf 123156845821996)) (node (lf 7969822190145161560200) (lf 15906513101) (lf 3293455) (lf 126458065109076)) (node (lf 99517145063587) (lf 14832853147) (lf 3424597) (lf 99517145063587)) (node (lf 62126769446957) (lf 8121016393) (lf 12885426183) (lf 62126769446957))) (node (node (lf 10035389090457605734408) (lf 1144019871287591070) (lf 1711436586065690716) (lf 139650057355316)) (node (lf 103914386186389) (lf 53331750363153) (lf 3473693) (lf 16107110512)) (node (lf 1384489) (lf 68725718556701) (lf 3490145) (lf 1384489)) (node (lf 3557187603) (lf 68727060930667) (lf 16912539772) (lf 3557187603))))) (node (node (node (node (lf 548869) (lf 3959840787) (lf 7584194605) (lf 98966247473176)) (node (lf 1812127763) (lf 21475369008) (lf 1720444884832141422) (lf 116560715481146)) (node (lf 8117414157133615890572) (lf 6107603027) (lf 3326247) (lf 8117414157133615890572)) (node (lf 792726454291169416) (lf 121510733455517) (lf 3457381) (lf 792726454291169416))) (node (node (lf 319495) (lf 170427658059798) (lf 1957999) (lf 116558702215196)) (node (lf 83418980732527781374738436) (lf 98531217785703672605851654) (lf 138554573062336) (lf 13422362691)) (node (lf 123708011454617) (lf 1761367) (lf 3506487) (lf 123708011454617)) (node (lf 1417261) (lf 140202833862871) (lf 3449251) (lf 1417261))) (node (node (lf 1155085) (lf 11585104749883086422042) (lf 1007699) (lf 123156577386536)) (node (lf 153933305790484) (lf 1695949) (lf 3514795) (lf 14228774996)) (node (lf 29140078338083) (lf 119311307448473) (lf 3244363) (lf 29140078338083)) (node (lf 7449468967) (lf 7315431461) (lf 3506559) (lf 7449468967))) (node (node (lf 1302673) (lf 139101174472885) (lf 8389615707) (lf 12080144436)) (node (lf 10404368998033204142098) (lf 647239) (lf 3211543) (lf 126458199326806)) (node (lf 1368103) (lf 68725987057755) (lf 3490135) (lf 1368103)) (node (lf 132503030849709) (lf 925737) (lf 1695879) (lf 132503030849709)))) (node (node (node (lf 872488965) (lf 169328347856932) (lf 8389500973) (lf 116558433779736)) (node (lf 46730922074131) (lf 565315) (lf 140203706269886) (lf 12885450816)) (node (lf 10805829783) (lf 51132995624981) (lf 3391789) (lf 10805829783)) (node (lf 1400875) (lf 123709890928797) (lf 3244399) (lf 1400875))) (node (node (lf 1368199) (lf 170432221462550) (lf 69826438324327) (lf 138548935098396)) (node (lf 117110136348821) (lf 1035945575865442438) (lf 3219847) (lf 983107)) (node (lf 2617548835) (lf 12618104422856248573974) (lf 3350935) (lf 2617548835)) (node (lf 11068262641749675245580) (lf 1843297) (lf 3219847) (lf 11068262641749675245580))) (node (node (lf 42334217805837) (lf 104466155389082) (lf 8523817079) (lf 138549740404776)) (node (lf 119309428007063) (lf 5436448837) (lf 3227913) (lf 15436734566)) (node (lf 29139809902597) (lf 1008925627771322520) (lf 3178833) (lf 29139809902597)) (node (lf 8781505959783715651750) (lf 61029808136231) (lf 10470088732) (lf 8781505959783715651750))) (node (node (lf 1695903) (lf 139100905971869) (lf 8523833403) (lf 116560312827956)) (node (lf 119857371906203) (lf 1695943) (lf 3490073) (lf 131956428636256)) (node (lf 3154436131) (lf 68725987057749) (lf 3244383) (lf 3154436131)) (node (lf 132503030833321) (lf 8121098313) (lf 14362402902) (lf 132503030833321)))) (node (node (node (lf 2483134469) (lf 169328347742228) (lf 139104396091627) (lf 138548666662936)) (node (lf 29139004497941) (lf 5704851525) (lf 17114734817) (lf 116561118134336)) (node (lf 14966579355) (lf 1531270608053633044) (lf 3391797) (lf 14966579355)) (node (lf 58827831877675) (lf 139103053652125) (lf 3359091) (lf 58827831877675))) (node (node (lf 22541129293829) (lf 106115288604825) (lf 140203907735783) (lf 102265856147496)) (node (lf 1677910035) (lf 972891882211819716) (lf 3285391) (lf 116561655005256)) (node (lf 11208532131) (lf 999917878962077846) (lf 3473729) (lf 11208532131)) (node (lf 6936768500368374268044) (lf 193520556802128) (lf 3441021) (lf 6936768500368374268044))) (node (node (lf 112160656195725) (lf 103916399665325) (lf 8523800679) (lf 13892943916)) (node (lf 7969714099905612644488) (lf 7315628109) (lf 3211535) (lf 16913129596)) (node (lf 3020201989) (lf 6107586587) (lf 3277139) (lf 3020201989)) (node (lf 62126769446959) (lf 843849) (lf 12080021511) (lf 62126769446959))) (node (node (lf 3288473609) (lf 140200686117051) (lf 1711436586065690716) (lf 131953475846196)) (node (lf 1279072873654468628) (lf 62128917192781) (lf 3326235) (lf 15436021862)) (node (lf 96218610196643) (lf 68725987057693) (lf 3375457) (lf 96218610196643)) (node (lf 434227) (lf 7449960491) (lf 983047) (lf 434227)))) (node (node (node (lf 4630814725) (lf 101167217803412) (lf 139104396091565) (lf 105563585773596)) (node (lf 46731190509573) (lf 13691846853) (lf 16980385985) (lf 131954281152576)) (node (lf 123705863954585) (lf 120960776315028) (lf 3522869) (lf 123705863954585)) (node (lf 102815948431523) (lf 69825498701911) (lf 3252619) (lf 102815948431523))) (node (node (lf 40134926082057) (lf 1414162721943142426) (lf 1085498367919390896) (lf 11274936360)) (node (lf 5838725143) (lf 972891882211819656) (lf 3350935) (lf 131954818023496)) (node (lf 1400995) (lf 119311441764505) (lf 3211591) (lf 1400995)) (node (lf 3288719399) (lf 1925283) (lf 3359103) (lf 3288719399))) (node (node (lf 647185) (lf 139100906021037) (lf 974935) (lf 126455380754476)) (node (lf 1269787) (lf 14832738501) (lf 3326223) (lf 131955623329876)) (node (lf 99517413499043) (lf 14967070875) (lf 3490133) (lf 99517413499043)) (node (lf 35737416572945) (lf 8121016361) (lf 12886007872) (lf 35737416572945))) (node (node (lf 10805715085) (lf 1581121) (lf 208915598770268) (lf 105565599039546)) (node (lf 121508719763613) (lf 62128917192721) (lf 3522845) (lf 138554572243056)) (node (lf 26940786663461) (lf 68725718491165) (lf 3514795) (lf 26940786663461)) (node (lf 483379) (lf 8389501035) (lf 17046757502) (lf 483379))))))
set_option maxRecDepth 524288 in
private def p2294815 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd4111816700ee004c0088033059a1814330860b0f461e9e30381610c2a0f8c30981ef030d198601a860500ba00dc0b380130022005401980050002105430382130a3613142c383c907ea066c2858615095e0f542828174882b07ac0b0823103090b36036822302ce02d403b80390026004401982cd082a1e8c3308745846a0dfc2ec865107c619dc0f78785030d1986194858b03110ca61948654882b017401b81670072004c00880150066001400084150426146c262858707920fd40cd850b095e14140ba83d507a61e6c0c585978b2e07ac0f7869e8b2f194c0f98660882b08f420a823d06520dec0f581850b1705840ad85098bb200321bdc6650f1a1a5a194c6510f1a1962166c05d006e01b411181670026004400a8033000a00041bd82130f5211d41e483f50336142c257850502ea0ca41ea83d306fe062c3d38161059911d603b84b30b05105634886690caa07ac0b0818486f7017401b805b006a088c11280130022005400280030002145428d851d0996131426385970b0e157c1e483f50336142428584ab095e162c2738505018205d4182874507a60c6423a837b08291e0618680f10ca602cc06a81270f011ea611e87a90312058433287ab83d6062a3d4c23d0f4f19442ea87a58e1e06223d1c281041a1e8638885328f131754006478582b600323c0c31b06e219723bfc37106351ce611b81eb030915ae31c878b0977098c10d443d8e32168a1edc73909f10e062ae84c309f603e2194c189030e08d41bf865107b60b360f78676847b08d411b866483eb172c30382310ecd067633c878d0dc101be02e80050a1606743c0406d816a059c02d805d006a00dc111800100061e2406082cd064e069c11280f100ee00e4039805f002600440078033000e0014194827f050214c429984cb0982165c27c850f0a2e03e40da820d06a60fd43c082c5095e150c2a48505095612dc0ba856b09ea0f2c074823d081e1d141c083af07aa1854360879f09761e7c1bf80db025201b40c581f501b604a4034806f055e10f415f44bb8c861e1431a437f846a19e2194c0b500b6017401a82230002000c3c480c1059a089403c807700be004c008800f000e00141bf820d0efe145428b85190a8615242a584cb0982130c25584b70976165c2bc84fb0a2215ac27a850d01f206d40ce80e9047a103c226830506520ed41c0479f868e1b823cdc2370d411b1e2f586c700e11e3e1a384610dc115662ef800c86ff02d40b3805b00ba00d401b82230002000c3c480c1059a01dc01c8013002200540078033000a0dfc1a98781095e14140ba855907a61e84397c7910f161e3c2f1863d0d221afc0f9872e8ab300dc00080b502ce016c01a822300061e2406082cd0066003c00a8011002600e403b837f06a6089402f8007060a1e1c1fa82c50a9212dc27a80e9047a11342cb84cb0ab20c5a3cbc5db00191e4e32387930692036a1bfc0f909f613f426184c50aba144c0da837f081e101c3d087910f161e3c2f1863d0d221b0c13387668f1f1e2c3c686430d2e1e3c36f437f860a0c62166c077006e00e401a80130022003c0198797098214cc14082cd041a146426184fb0a220dfa3cbc4f90a1e0dfe07c82d703690b361668411036a144c26284fd01f20d8c1ba837b06fe1e5c30b860b093e18423cbc79f0f361e5a3d0c60b0c06181c30982310f1d1e7e3c5879d0d761adc14f8345015a0c923cec78d0db61a5c3ccc3490f311e6e33786650c6a19cc1a382370f33049c06d47978d221aec24f86c28f2b130c2ae831a8f13017400284e7095e142c0ce878100ee004c008800f0f1203e427e84c50a2610440da47938c72049c32347918cca18d433b82370f1f07cc0c5478d815a0d1c06c478b846608d431c478980ee004c00a800f05ae1e1e0da85110b0b130c2c283c88f0b1e0c05680d88f0708d432642c386821ba20cec2c301ca06723c0c54509e6017c02d8007000603a40cb82c48eff083428c84c309f6144407c81b505ae0d4c1fa82c48edb1db4141477d8ed215da3bdc2df053d1de603182c509ae16bc2a24777871a0c7a3bac73505151dce29c857d8afe15f23b8c3b30b661dbe2da85788edb121c3aec75d0b7d14a626485288ed70dc41d947698b8216fa3b3c70f043504fe09f800c8ecb169c2d241138226030a3b1c0ed06c11d861cf83b28ebf0e5424045258b4e14922b2c5c50b4e15923aec5c10a611d6e264851e8eb31cfc28e475786fa11ea3aac59708991d4e08e8070899b018c02084d50b5a13323a8c0eb04951d3e057822089bf096411044bf80c612fc26f474d829a083a3a5c155041d1d260fc874782a2083a3a2c30508991d0e0fc847d04221d0638a85b68e7f131c2af473d83f2084239dc73505091ce62da85328e6f0a1423d87358a661cce2da85b28e63057c006472f8e1e0612396c5310e5717042904729850a1694393c5a70a691c9625984f88e47002403184ad0b5e135a259c4c10a660a02258c009096612c2390c5a30982145c108471f83f2083a38ec1f7041d1c6e0fb82108a77132429d47198b6a156a38bc009058a12c42cf85468e2b130c28c471388d211e225ec009097e12f2388c5b50a2d1c3e0ae800c8e1b0a5c18943a1817e0e84196844b04551c2e17b870986ea0eda1cdc36907360eca383c3e307aa1bd2382c1dd0505) (q (ReplayFast.packedGroup 6 0x36409186c10f3e17e43788731055e09bc2ad8701041b13041b7820c895f12bc01a87c30f9a181a257c7c3000a02d403c8039006612bc3e686650cd2187411e8799024219cc06d8347068219bc33880010cfb156c2608579076a0edc1cf836f0cfa125433d46298c3e1e6431447cd89e60c6618c85168f971a4431186b7046e048405580d48f1f0d1c1a0878f08a61b623e2c00d023a01c40f487c489e7004c00886ee895f01dc3c087c286af00042ad83198982000e2d187c88003001401a805b0022005400180010ede030427384af09e6039c1ab835306311f2622a84608f87001405a8039006a004c00880150066088c3e147c78ed216c23e2c18b026e06323e1c6150f831e6c360862d0d4219e409080db0f3e0abc2af84c70a3a1bba3dfc395063d1ef6055862c844701dc009801104451eee1df82ca8f4f0d2409180da8f231d6410a44b38966156a111c2b90cf1001601b8035000a180c01c863d016a01e4008801500661eec3c8878b0f1a1e4c11186428f23003c0088013006e00143dd86390c6a1e9c24e864f042e146426184fb0f22128432347a7800a00dc3d3864c8f7700dc00287870c990f6e1ed80f8800f16d427c4005806a001c00287b980ee1e0430a47b787f610fa372c45308c11b6e0b081ef03190bb603b801300220ae2163c34906821b6c3b786e4800f00440098007000a01dc15cc2170966145a150c2c705da0bbc15082b88f6b08d405687b38e1e087a3d8c2a906691e963d2800c8f5f118c3d6c40f08f11eae03b856a800f0014003878780ee1e0622a856a88230f5433a438188d211ea157c76f058505961b880f8800f00cc2fc800706fe19e40b08189031a07bc37e800d02f21e8a02fc44708f5001e01c86c1000e1c3c0b240078066003c00a8011016a0dfc03b803500be016c0098007000600040c486630da619e40ce86570f1a1c0410d825b001a1a340bc80e50f0e104420082c50a8a12bc27380c1064e0c1415782bd06920e02037c55d0b4e13ea002c033006a001430a8455001e0044009807700de1bbc28b86138982168c230406f8c1601bc30344bb82c212ea037c2310f0208c42e5876704ce094430b860908d21c3c0c681f30c26102c0da806f08f11e06302867783d605840c640058066001433b86a10bbe069c006815b027a1e023d2c15b03ca05dc0c346ef83ee084a09dc1eb082a058413186ef02760032377c1b703720b8c02b427584ea01c2059c0b301b119de01980050cbb08dc0f5818d0316056c017800c8b0708242c14165827205922cbc3e30ced13fe26484fe80df16e42ca8512800b01dc01c8013002a003c03786910caa00142c1c5e30cd20ca43d786c28653099c398406f816a00e40088015001e00cc0378653051a194c33182370b2e1e92146c2370f321974104858b065101be05a8011002a003c019828d000a08f4332806f0f4906be2da858280df07cc3d68676800b001403b803500be016c0098011001e001c0018001042e145428c84cb0986148427d851101f206d40d7835305ae0fd4162806f0a9212bc25b84e709ea0304074845f0ddd1e960c6818b026e0592398c2350ecd1b7e0ae821a851b08d43d5828d001600bc2ef818b07c61cc2146c2350f1a0824146837b0f4a1c3c36f47af881e1e1a36fc235031a07cc36f800d07a605e436e428d8e1e08d40c4818d043600340bc828d07aa1a72377c1ff04510a3611a858b03e60a3406d83490dda0f4c37747ab8bf21eaa32bc40f06fa195c0da47ab8e1e1eaa1c0c31707021bc23d5c2350312063400681790d4207cc37e87a387a61bda2c5c77f07030dc41c042cd859a0c6a106c579076d0016002858b041a00dc03b864d044b08942b5c28905b314d415fc4c30b4a118215ec2bf057a0b6415042238efe0dc4166420d806e00d430180390c7a088c05a8077002600440078033041a18cc2b586350426146426184fb0c7219343d1864709421e9e1f1864a8f471e4432783e3093a192a3c8c37701f1049e09380d68edf0c1418b420d841a18d43c5878d0f26190c1b881af0caf03e4289859509f9162e0028035006e088c0b380770026004400780330ede195c3d1858b0f4e18123a2c3e30c25162e008801300ee088c3d1816700661d142c54785874e0cca2c5c1890b16175438786508caf00cc0078011002600d401b807702ce088c002876f0f22195c10985170982168c30a822508c1195e019800f002a00440098073006a00e401b80b502ce01dc11180050ede1e44109851d098e157c32b86910caa08dc3d546578cae08dc32985df0f3600340ad8781830e165e1f185968caf08240c4818b0cae177c3c286528caf07ac0f485d50cae1e040388659023a0d1c06d47a989ce16bc27947918f52181430584150c0d1dbe106876f050206bc287c53308eb16d4287420d841a06bc23a85188edf1dbc30586070462172c3d2476f8ede1e443d6c3e30cf11dbe11e818902ba08f40c5858707c6146c398c1f30cc317d4006458782ba142a28dc5df0e1d142e2fc800c88eb169c28842cd876e01b63b7855a80bb0d8c18f400580da0b3428d803700ba004c00a8005000211d4285451b806e00d4301863300ba088c0098011002a0014000856b0c6a084c28d84c50b0e142e1e483f50336142c257850502ea0f54326456b8ba61cc42b542cd80da) (ReplayFast.packedGroup 6 0x1ca423045178112032a289c36f06290a060ff82810a231cb427644fd888e0c5227dc0b9016e1c8a27cc21309e7112c18a44f187320ce201ac47d006a0c52276c0bb08be08aa271c40508f1135e2d384ec8993132427844cb8a660a12263c4d700c51316057821c8987026401f44c185f60eda25bc547058912ce0508371095f0a5c18d403f807e032a228c4510df512ae04e831689531c84230448d858a12dc2a4448b816a1ec2215c16b04510eae140872709d90dee12f81a103790d7e22e816d04510b360ee840b08d20b321aec025004e08b21abc7c708f50ca622484450ed90b363ba8478858f0e1419142a18b82158a146c35d01dd029e00480a7095216b42714287889e118213dc141041d09e62df85c10a2909ce39585b0844b08942e78255877a0032112c3d50c55088e20b841d05950856154833083eb12ac2a182c4833b10ac1cf80f4830b118c23c41178b4e16da07ec11706be0eaa07ac48d0882122a03bc46f048101be2228449091100e60a88678806f11a43ba847a806b16dc007c5a70ab900160f581848007116c1154001806e001407e806f006a180c05a8077006600043c08224800303f401b8035000a180c01c863d000202d40088015001e00cc30d800304fe08cc3c9878d01e9000e0078011006e00040028077000503d607a8642800718e4001861a8313067c124411d889211ea07ec005006e18d400980110dde145c26085a30f9201be01b864d000b000403b8035002600440078033000a047430581890c2e01bc07e819d04ca181430080f309fa131428981f481fb01bc0098035000a004408e86150c16181c111860104aa03f4304406f806a001408e860b042a01ba0cec2310ced01be01a80050c0e004400981f70dde145428c84cb098614ac2888035000a00cc0078011002601cc03b811d0002182c0c48617033a1804037860503eb103c0da406f8c1a172c0fa8609049e01bc12541f588d2090a0cec19d03e9085611886c28313001401a811d0c16185424e874482ef0fec240413b85520ce208fc5450589047600280350f7102ce05787be80df03ac3d28070800b000405a807900ee00e403980130022005400780330166082411a800500de02a406a81210246177c348837b0d360b343e8406f80de04ea07ac77f06e203d2037c2350f1a01bc2e785df0bd6162c3cc85f080df08d43c6820900de0dec313879d01e613e419484c10dc615e406dc377076d01be11a878d023a036c037858b0c3e0b34194862e80df18a4163806f01e5036e11a878d01b60a84387800d023e162c30f81770ea5047e11a86290d361974194828d0cae1bca08ec2350f1a0d2406d82a1023e01c4387811d001905de11a811d82ee0622059c001016a01dc01c80730026004400a800f0066047435a85e30cd20ae43488237033a188c3e5812101aa02cc34181f9042a145428e84cb098e14ac2af8317088e090a08ec0b500f2004400a8033023a0014139823d0cca1e9c0908673050e036c33783410ce219f43b741e584f209ec03840b384aa093c05940fd83f20792059c0fd016506160ad8184800b1e1c002432581d60932157c19f04990a7605587be84eb048c06b411d823a1874139c7cd0009079618c8214823b003c008801300ee00040f2811d033a08f208ec033001e0054008801300e600e403b80b50002079401b82230cca197408e865081eb01bc07a411d8cca1e6433985d90cda03cc27e84c50a2606d42c5866f068e036c08e80710bb200340bb84070e5d093e13982748447003c008801300020672106c39f0911079600182b90c39068e0f28070833b03cc1068216800b000405a807900ee00e40398013002200540078033000a067407887c2833b02d40d1819d0277178c348813b0b0619520cec62d046a08242fc819d0d4204ec19486630cae1c020d1c0030c59001601980150022004c01c800501e2088c14e40fd801a068c12480fd049d0a7605a87c081671d44038400580721b0400080b5007201cc0098011002a003c01980050f821e6c05a80b3068e036c36985f90f8a1a82059c79b016a1b8435087990de20dc407a84fb0986157415780b2841b1c5427d40058c5a000403b8011001e000e39280f2800302d401b803500660014106861b0c06000431a8003044b02a431c878b02420352001c037041a00e431e8035000218d4002861b0c9a01dc03984b30c8611540018259051618dc29881ff0996148411282288007174c06f861b0c0602a400683470442057c3198003098216cc14e8363072a193c176c40f08fd0a760828325053a0162143c347050d000601b8035041a180c002861b05da18e4090864d007218f405a803309e6145c28e84c1098e168c2af80010c861e3c143c0ab01ad083601a820d095e1854143845504621eac3054287806a083425780050c02172c03b83570c1e00042ad84c10a661b0c13282870c151b0e2e58766896701dc2598000859b0dbc1664357815e1eca106c4af016a01e401c8033046a1f3c05480d502460d5c2f186bb0f6a1cc435b826f00021b0c106855a8fa31a8c137873086af02d401984af046a1f3c05480d906821e3406a8121002a004401c807700f200143e1820906ae0dec36c84530ad51f3e0198015002200e403c80b5000a12bc3e182350c461e341ab86268f8708d431680a901aa))) (q (q (ReplayFast.packedGroup 6 0x11da3a7c26b0e9d1f3e23287ce86d30da41ce83b2903712dc185846b0b1914661bb80970a3116ce1b885b29033052c2584817872e1074240434d85520d3240ac5630b31204e2988284902304bc107480f88ca100c23c480d85321f7a02fc7330e320dbc02f8512901714d4142480982d605a439147ff84221ffc23d480786de0eca3bec4890efa0eca402c17f0b7a11ea0bfc1f70a761d6c294817f0505200e29987330a791026204847e900311ec23c82d706ce12da0bfc22902fe083a3ffc08900b91ff610b820f0c07026c2cd44b9898e12e4256859b011a08422cfc36f013a167c2de85b70eb6003c279459f813a047423d8751088e180a1fec3fd0ff9075e0eb859f0ef21ff62328478885b10b421487788ff71dc423d47ed8fda15e23fcc733063e0d8c23d47f1880a061217dc73b0309046617d83b481870cd419881190185149e293852509f617143f8406d80da0c4a394c46b0e511fde182832a8e5311b43bc42ff85fe1ca23fac0bb09da112c19647f3850a14c415087690fe30cb4223820c8fdf1dcc144474783ee1d1a3f6c7190629167604e859c8fd7055410b442588360b2a1fcc3f908491dee3bd831e8fd31cd423c47e782b2084a3f2c16104ae086a3f1c501096d080e055831e8403080410184ac8eeb1dd423f448588b20e7c24247e18486021c073c24104860fd407384f789ee15323efc36f0f2b1e5423b47dd81120c5a39bc36f0e6d0c1e07283068f2b1e542db47db86120c5a3ecc72509111f5e08683b2885707fc21547d583fe02e411547d386de18723e8c46909c51f3e1ff84788f9b10c424347cb83be0a2a084c10904850a4e149828f06251f1e04787168daf1b5c16544dd8d2a107434f40b181e202c2103c207061213723e2c1ff0f651f0e1b283b28f83113c28e4023804a008c06447bf828208823dcc26704de187a3dac2d1059e0c6a1acc2e505d20ed217bc2f706da0ec2183c30706ca0e741ac47b3852616323d5c46f0f530e8c24446418c820b2a3d3c4e10b891e961e986488f3b1e343cdc75d05091dbe28583d90edd1e6620f84808f271164374478f877a142a0d5c1ab00ed1a5634a82ca8987053415c41f5860207d42a744af898602641b884eb0e3212ba3c6c46f04191e2e1b2836d0a99091e17e82f50f0d083622c820c80c7018c26d850d09ea066c07382468f0f0e741d187788f0300ec065477f87ce1bf23b7c3bd0ded1db618483148ecf02743aac72f0e791d4e2f385330e221d323a8c09d04211d160fb809d0e630844397c71109951cb61de85688dff0f9c37f472985ee1de22f8c3f700130024286819a8bd7039c3d480c08bcf076414145cf8176031a2e0c1910e4516d61b887608b5f1ec437b45ad88b608a22d3c37701ed167e0eb83fd0ef115d625f85748b3b07dc2cc82110e22148a2cdc1fb03fa12c22ccc1f7045516560fb82288b2312c420684b68aff117c39445738be200322b4c5fd0019159e2e5800c8aaf17ac006454b8bde00322a2c5cf001915062ff800c8a5f174c00642ef8bce0b2a155c2ef05550ab617782ac8a0f179c006402985ce0a4401445038a5e141a27bc52f09ed134e29784d289a314bc26842c58ae60b12031c57300c500262b98008896b164425a45018b3e150208fc5af023d12b62d784ac89cb16bc27244d58b5a1352270c5a709c113762da84dc89f715fc2b344d98b2a136203ec59500f90d662e08358826b170409a444d8b3a1132270c59b089913762cc844c86b315a41ac430b8aae0c2a162c54b058904d6280813489b3140c09a407d89c201f2031c4dd00c5135626a80628973136403140098972002225ac4b50011133601284fa8743117c1d0443585d615121d6c02309990dee20d837a800707fc0014175804e05d2185c29306150c061728300874b0bac21a42a785d20e92020c023008100a601482a68183009406040c3805a030a178c2f1075903f617880fc822700b40894729860a02ec196472789d2136e26d80628c470df431145a588c216942d385b70a7b0dbc23d44ad895a0022296c53d0a5914ae2e0852a86330fac32341f1863208420f3c1f103ce01c22c6c5c10ea9151616284350a8a16bc2c647258ed2168235fc399066113ce27982108d0b0f8c1f486be891f0e9c24745db8d0a176a390c3bb0d391c36154869c8ddf0fa434842b387620acc19546c3888e1c32311c0a10c451ad6231847a866f0aa419b45f587c617d226dc59109b51a0e0b383d1884e0f4233ec1f706bd10f6182843d08c1147e29e851f0e3519de1f4863c88a30c1418a42df8be6003208bc463022d0b6e2278450856f0b7c16d82b68cdb00bc01883d08cbb19741f983dd0c91197631e83df0d79195e0fb874a8ab716942d185a70b6a16dc2ad863388f618a622383128c47045c108461d88c6113c290c52108f5110e22584430951184e01680310671176e2ed80708a33184c25482110882045e28c811708f5184e22285210239183e05a860d87320cca0adc15b033e06da304c4630911181e022818a899f167c267443d887a0c4a302c2110c071d6418a45bf8a760a122d9c4610b4616d42ad80a109e612a22c5c4690b070ddc23d454d8a9a0b122b1c72d0509157e12b82208abb0eac064454983ee08b2277c4ef0afe16a42304547867a0c7a2a1c38506c1148630985b28a3b) (ReplayFast.packedGroup 6 0x192436e84610b42113c1d8872b0ed20fc4224846b08da0db407a822902d610d236bc0cf07b20f761cf864307ba193235ec72b0ed21b5a1eec287089e1684224872b05421da411487f705230f3c07a40fd88c216841508769052212ea067c239019e034c06883dd0dee1b9c36e8287068216842d182ad0d7a1da407e826f116503f638c8297112e0c4c1b180fd02010f761ee885f90be0d0445782c290bf197436043dd87c20f74326470f90be0f5437d421f812612a206cc0d9008a22d206cc0ad01b2087c016870e8e4b0f5416f405d80ba187220ec41d0e4922e601580d8916f1f0437448b5815a0c82453c2850a6214cc3b4871100de083a18cc3190de121de45388768a5f229c29748b391221be2159c305056610f22b5c1df0ad522c60e482de90830ddc420477985a20e6c3bc48af87be1912456c73b0fb122ae380882f0dd122a642a8662851b092c146831e8c1b183437448a787aa0f6432648a5912219ea451c8910d451f0e1ce87c2914313c43b5489f8036029a44ec2bf0af5226e44886ea912f111c44b4433890e10cc217878689e71c4438c84f28e9b07643a648998d820f8437b489789e21222392c6270f4a1b8a148c291073e16843b4819d041a03d4235846d054b0b9c2d4857d0b5614ec14482d1112a075415284348c6f18dc322878d0e4a0a1a44ac28905a20ed40ef81f481fb03f419c458d88d2163235dc3f30d75224e1d982d106ca047a3fbc39f0fed18be3b482a1052212ec35543b18b5215f42d0876905420e7c10684bb087a0ec4235846d00520b3c3f1441d8b662244317441786c6107a178c643067e0e541788481094a105c20e864101da150a20fc481083e1292448c4630b491fee1cf87fa82c70ef40b147a18f421c7a3a6c2830a6214cc3b4871100de1d322a5c1c90a95053633c86e1105e05323aec75d0f191fee23187fa89870764261414d8e0209c413086630d1a053438f87a10bcd1f861118480821304243f0488f88821cda446c6df0a151e4e3c9870291170fac324445d88aa1172444c31f06c60eca22ec78f08b9221e34688858cc62154316488387ca1bf2440c35b090121fe1dd887090fb1cbc107453d888214f2066c0cd05791ef63d886c087a30d8c1bb87bd063d0a8e0b382a307a121ee161886a90f309c42f3866290ef1a741de8558872f108c1cb848090eb106c16548738346142a438c389072e0b2a22ec45d0ded0cc6325847882570f94360410f87ae1b02082c33d066101fe0808105021e01fc095486f87ce1932436c70510cd14be32483bd0a5d1a7e33b864c89bb1a7c20b84dc90d70fb4360486987b21bda433c4910df92186430865290cb070c3bc4583812e1112283c4410b05109628384248347141c0d141c98a0e07220f2c50703c9093e283824e80e3141c03848638a0e072400648618a0e07242ac485f877a15021adc38507220b2a198c2a901850ade1dd82a906620adc1ad82ca90bb18b442dc8550d19216622b8334822f045c1074857893a1bf242ac5070392142a429c3bd0cc121461dd82ca8f331b8431683950e010b461d982d107691b4e38086630f321bf2293c39f0a4d1b3e02283208a0f1b4c28383bd0d9d213e12d821c89bf02bc26f47a586ee18722d6c1ff0b591b3e1ea86ce8ec707dc2d646ff85061cd40c244f987121d8a222c1f70e61106614187350f5d0c9631a83eb0cf108be0548218844f08bc2228226855f190c1f586e083cf02741b784770b7a16dc3ad800f09f1068e3d2819f055e09740d1841903cd068e12e82af033e1e9419284250dfe068a425c60f09111eee04e86148833109420c4325833e1e9412e81e68347193c192800b02b607b40d1464b8dfa101438041c984ba07240c441e7827206f20e4c7bb0016212c08a81e7039201c40f683bd0c952136231820c9097067c12e824c909307dc27647bb8f4a067c12e8139036d1e9615787a4884b108c21247a580aa1eea325c64b07b20f9c37a464b8f4a192a15cc0970571211e2208478908b1c0c421c6f1092e1bf2420c7110e66047410842af84ba03b4157408f811e1db241fc7150b6e1eba081c0ed020520f61b7831a807700ec064481d8e321ccc40e483b881a0dcc23f482988c61f3c0c2847b081a0d9c3bc46038e221ccc10b820f0c0620c23f9c39f0ef9053e05488288287053c0a184b08daf01bc1af442188b6166220cc42108321b5a22cc4590fe510f6229843c905f0dbc3b8c46308f60e7c3b841e38afa0eca0ebc1e303ad1fce1cf87f28f4f11643d3424785d2091a25dc459105d10b611884ba85ff0bac21642e585ca0bfa404c02710111fd622f87f48f0f0ba43c3430788e20c1a165c6d305950ab601882ac889b13b4294844c9073068412648378ac61652139c46904e50cd63c786f6864700b40188334855700c4155429f853e0c8a41ac2fd076d20ce17e83b490631f3c400482f873e0834223832a8ef7055413886528c671c64399863286431dec190482d85e600cc15d443388ae10cc24347ed86e21fb228dc51b043520ae0ae87889053096410e40b1861a02c2413c25b04951e9e237878d03fe1e9a412c5850b6d1ea622d87a9098d1fb63f683b2904709ac10c482181ce061240fc045031909ce0ff835f04e611ea3fdc3770ff51f662318582889f113c3ec828684471b4c111481d89fa)) (q (ReplayFast.packedGroup 6 0x6763ff86a282ff04bc05e889e81df0924077824c80bb01741ab823907d61c04374879b1099046e33d819d0ce103361cf86e5089e16842d48449088e11ac236872b05421da42be822907420cac07a83b5013f071c1e782e5074a10d42c982f9097d01760bf80cd013e0d5c08d864d0c9e017431a411b86ae03340bf809f02350ace39587690456183c304411b87d61c0433c846307a20acc3048399015a1ad419085b1023621a202ec0ad00b90d5e066817f013e0d5c3268635015a0c7c1c283910c820f541dd864886af033404f817f07d619e4056831f06b60f64192c3bb0ded060612d868c82ff05fc41b82850a661c440c0871c8613149c2cc42a38e560a843b482a285e30dbc19242bf8b7e1602157c3050612030208ac0930ed901b63be83b3088e01b2077c11501dd0a8e2ca82a30fed05ae0b585ec85570c2430240cd90ee03340bfc51d0c990336066851d0d5e1b840bf839f0b6a0abc3f7417f8a3a033404f86e90dc205fc29885390afa1dac1cc83d9055505fe37486e10d5e0a240bf82af83c207541b8876b0efa15dc2bc844708d611b43b486bd0e3203d4189829908690aae37b811b10d5058e370867901fb028422240cd819a186c1f5862c819b033407e86430c9a1914143839f07ba1684227864905ce1cac3b48449056203d411482ab0d0503f606680fd055e1b6437086e302c62132157c3eb115503f607e82ae82c70afc2e240fd81fa0fac054826f07b21bdc36e8162819b033432684610b42027c178839907aa192408d867685e311842d087690e5601bc178822a819b027c1f586e1019a1c04231836f056618241cc886906de1ad41f685b102361b0219bc8a90d190ace1ab8700819b0fac07e809f019a05fe1cc886907da085436040cd81520f6437b83ed0d820aa40bf85250b8a122423780cd0d1905fe0bf868d0916000a0bfc2a9015203363d880cd109d0536425800282371da439582a9066e02d408d40fd82fe03f431d86430c9a191431a8287073e0f7417385a10b52113c39582a10ed215f4235846d0b2a0acc07a81c706da046421a40fd82fe0fac37086e907e2053441787010dba1ba437b83e101f905fe0bf83f30c861b3432643f382fe0fac37083f30cf105fe04f817f0c9a18d414385a10e561084178c0b50dae18f43d883d50c9105fe178827107e211842d5853b02fe0a0c0ec865087e319e433181f70ea50bc61f5867903ee1d4c33183d90dba1bda14fc2a90916046e11586bf00dd034603c83b6813f027c1a3829f013e0d1c08d809f068e0cfc068863f0c76174432686450c7a0e7c2278461089216842d585a90e560a8429d857d04520e84144883305a206fc39440d1813e0cfc1a383ed0d4e1acc36086b9073e0bc2067c37d0649027e18c80cf013e18e4350869708c216a42be861f06e203441a087610d31027e04f83cb8f8219321d8c0a10e350c9639d86b4813f033c28e86d10d5e1b843168371064a1ba41cf83050ed61df42bb858108921cac150853b0fda0e84144809f03be0ec2192c51d068221aa178c3f108c2113c2d585a908d611b429d857d11290a96314848681a700940138226819f033c1a380d3053f191c35d86f081a7033c1a380d30237034431c40d3819e0cfc069811b04731934322864f033b0e7c0ce411b867e08e408d86d10d5e17dc380884d0b92170c2e3853b0a521ccc27d85e70742198c42d842b0506077c414411b873e0a1c2d082a10ed218bc10684bb01ea11ac236811a84730cfc37486c90bda1aac37582870b4216ac2d1872b0a761ccc2f3865b0472152c344423988c6113c1d1842b0ad620a208dc3f10549034e06780ab067e0c341ca80d3053e08e4326863704c20bc408d80eb02010a7e13784c48473033c19f839504720a7c28e82610d1a1d7443c429f867e1474374423984720c941cf874d083e0fac33142398ce207dc3a9841f0cb5034e1ca80ab068e034c11c826f0902041c171829e86bb076420c40cf819e1a6c17bc51d0de105ae012852706b9033e067869f0c9a190c15883410c8a0f7417340cf85ee033c0b583eb01521b84356821c833b118c227416b833a1a4c34786a10cca1a5c23085a10b521cac15087690afa19f406882b106821a643fb80290a7e14042c7816a833b067432e82b106820f2c35486c50db21b84143839f0b5616a4227853b0afa0fc43cf43cb86820f2c1618679029a0e7c417874d0e02198c36ec87f083d0f2e15883cb050e0b9c2d5817f0ce119761f5886a87e71c04231836f10090446088827c833b0fcc15883410cba03f60ce86e101fa1b720cec39f0dce1b4435786790dee19f435e85250a6215dc2e2820d033a1e7e235846d11291b9e07e82e68cbb217c37343f38cba2262067c319019e21da17bc3eb0d4105ae1cf820d00de03d4235846d0452047c0b582f70749034634883f30d41033e06783cb01a2190c326879f064e0b9c158834a8f3f034432283410d3d1b5e1f4864c8d9b224432740d18d9a0c9c1a580cf047203441f5879f07d6058c42a868d060a1e9a0b1c6ad02c608821d8c229045602f440442a3854603d2173c327050e168415087690c5e1fdc10682e7005211ac23683b10a7e0db408f46cd87d621ea0afc15f0a151ab612c826f04d61a34380866308de200c2f340cf819e0c9c1cf834b05621b5c37b86ad0d9a) (ReplayFast.packedGroup 6 0xa7c208405b8052000402e833f068e016c03082350f3a0a14298872b0ed218bc06982e9019a060444640618cf2175c333866b0199016e37483e90d7100a601481f70002016c28e816b0da21abc374839f061202fc0308285106e14c429c82a10ed215f410684bb01ea0e6c1da846b013d0186239830d0c5a1e64101405b818a0c9c14e851d0d5e17dc3168837050a14c439584210a7215f429987110e3a1c6c097801b01120244256831f09ce0d8c14d80c080530314000830d067e14740fb816b0da21abc37483470d8200a43168309017a016c13082710d1a198c3c6827902a6051c2e480a70a3d00a618480bf073e00a202dc001061a0cfc28e86e9073e0d1c36084730f32220c21d84730da60554453400180020a4200ec84d0b921d6c294871b041e08a40bf84208003016c000822f00c201f4456882f003901860628061105e1c04358821880c30824052889102ee058c07e8060814b1c042d9841d02ee018612e81a2803b03141b786b50b7615f414d85b7001e0a4c23185b10ed2121c17485bd0a761cac069828300f6070403084c708960804289801d0625016e000805d045e08f402d88ab050e168431782191135016e06283270f8218b4052805b043d02963168177039202940f1423d81fa072412381e2845f228c350421f86fe18b433c8161045d078e33d88910cf1072611a88a506fd016e02d81a380fa118c1b7889108f61a3415585b082ef07dc03e836f1122045c0aa866280fb1f04380405b839215a4448850a80530a1441b85310a721da42be820d01ea20cc23581c70ef1000600086970a3a1b82000c02900ba0004350805b047a199428d87b904b60dc433f846f0fe61a641f48691008a0af41ea870c80b7000402d406d82ee0f2202dc6a108c2168415081a30d4211842d0872b0b3216542d5875b018a01f435084610b5215f42d5875b0b421da40fb85dd0d1e1a4c036821f00b501f60fb88108003078c02e80c5054609bc12d826d0f821b4435785f70c5a1a34331846f03fe1e7414285310a6e1cac2958769060e000c12180770f56038c0c88193032e030427384e9023e12b426d804f05f200040ed807c854708d4123c7c11119078e1528247018a078c13887c102c7058c31641e383c60dc43e0862d04c21a3423788130ed2083415541e383ee0a8c0f18309017e0b0c157866285870864147843c83c7078c0b186630c5a0554130871d0d1a0aac28a41e383ee12a405181e2848f091c152c7c10cf1018611480610455091e3e081630c5a091c3748309017a02fc157866310261da43c682a4855f17dc35786d106410aae23781f70e5614ac3b4842104861eac244808706aa17aa123c7c100520c643318417048e204a14dc3a30765091e0fb829b0cc60c9c0b1862d0e561da42108763048e16042bc875b0e32045415587ab05490aae2fb86af018a030427384ad025e1c7c152c30f0d19091e395876308421da40fb829b018a0a94123429b81460a6c036875906350a960fb82a2848f1f5c05a83270bee1abc368805b048e05c441a87bd0ded0a8e04982aa848f016c060816f0e4d086614385a10ed20ba439580d30199078e14385a10ed20ba439587630842034c2d4857d0b461c642d5853b052604543eb80c100b613a40b784db00f70a2403d83b680db028c3f3402980ba00a403686970bd21aa4370866f03c609bc12d826d0c4e1a1c32c846f03fe1e7414286d90a6214e41a0872b0a561da42be86b70b5a01dc244848706d2071c0cb83cd07de10d4123870883c708d436f855680db00a402e806d047a1a84332851b0f720dc419586a10d320e7c23081e30b5101b6014805d00da0d2c3e082c306fe19e41cf82190c5a0a143b9876a80db00a402e80c506821f0436885f70d820dfc33c82190c5a0dc414285310a6614e439587690e3215f43b5883507460a5c189844b088e08a4036822a843309bc052c0a90b0e0862030c2e900c20c54223806d855e121c27481c709b5018617480810182139c27484e509b602940e3801d054900a6148802900da1a8423085a10542018434c81a385461fda030c6a108c216a42be85a30e3216ac3ad85a10ed21cac2ee868f0d2607dc23980c5064e0d04348820f052e12cc0a581590c3e018402d80030cfe068c2ac406181261f6a02dc4bd096a12b427480c100c2016c3eb87a908d61e2a036c029041201b41a582eb0586058c182862d061e1e9c346430f88e621ca13cc71f04f21e32175c06d03ee05ac14385a10ed218bc17480cd116d01b619383410f820b9c0a58159102a1b0414b85f70d5e1b44062844503ee024c25e84b509d203041d1828500da14d4187878b08d61382174c2eb05d203d2014c02905231a5c109c7c10dc100a60fb829106321a4c34786a108c216842d585a30b520a843ad81af0afa0d5c1a5869905620e7c3fb815504260ecc1b6836506220f541e4802908021f8a151c39f0ed21cac2ca80f505460f3c34e43578d420cae1a086ee86430c8428a85310e361c7414180a3028e076c0e9872286430e7c39582a10ed20a8c3b187f701ea0f3c37b431982aa0b9e397871c8523198c14385a10e561d8c148834106321952148c663050e16843b482a10696196c158839f0fee0a44173431987d2198a172c59b028e083a0f0c1e1080a1bfa02ec31900ba21da11cc0890951)))) (q (q (ReplayFast.packedGroup 6 0x48e0ff84630e5614ac3b4842b0486121c30483550869044639d847882070904099817481b322c431540d38e6a1d5a068c1230152037205ec26b043d02c6331815f017901fe1b5847a80fb161c326406d826e142a031c161105500fe0af86628027004c17b40238b62008c39581690b5900ee298872b0a560424001402383fe118c2d885bd0e5614ac3b4853b000610ac3ea80770486182424387cb010e0fdc1aa8062802b02640b2401384fe120c18680cd0026147433c401385e201fc03e806d00261efc00a401385e201fc03e87c100da00fc044801505e201fc011807d03221abc368862d0a1604b414285310a6a00ec3b484d706c60d941b680c7019602dc00984ad0962141425b846b0912121c1cc842908621bf406c81c100cf07fc346403f84fe120c00080b0804701fc178807d00da005403f827f09060504178807d04420224011836d06e20d8c0338191094a0a1429885350a7214ac3b484d70eca15f401f8287034218b2011c06700460a1203fc27f090605fa00ac48304fe0c3400a406f8aca01ba03dc4630a6214cc3b48733090e11dc21387b680eb0a5c4128476802b128c00a87c10de100560c0801502fe01b6137806d0f8218b2036c09906e20a1401dc059004714e42be803b0045019e3c081df0755016629a853909ae15f406880ca80770e8c14d877d0af21c6427e4023876e1f0c29885330a6a1da438c84d700460ba4065831b09fa1ed414782b501a6067200ac4a500761f04316837102fe02642fb86d1087601642e485c30b8e14ec26487190afa0a24065831b05360edc03d80150f6a0ad418081770a9e075426a4059887600ec3e0862d06e205fc04c85f70d5e1b4414285330a6a14e438c84d70afa0c6c06587c305360edc03c87b5056a067201dc03b09490126446864c80771e6c0c0803b00da0d8c3e0841f00b2198c35786d106ca0db40bf819101e2000403f848907320e8c14285310a6614d429c852b08ea135c2be81a103b607043468049040e07fc0734049836a06c40248075032e064c3e380ca80b311bc40b84810d1a088c0768827049a072c13e811100ce0164081407f86c60ac414b834f0356122410683990dd20ccc03f880a838313e43f0407f816a0d8c26b80c70112044c03f41ab888e12041fd83c90b12161c39f87dd044101b63cd817f0076060403682bf08761f0c14d83b7050a14cc29a871909ae1d9414381c103561ed20e0c6af05d206440ce8079019606ae04481a38b0e0882036c2bf05d205fc0c880f10f860a6c1d983b7106a0bd43e086af050a14c429985350a561c64036868d08de023c14b83130b0a112c073406d8d5e0e6427c881705961b0c219832480770f2c15f817f03220a1429885330a6a14ac3b481af09ae1d9414383ed00760d8c1b681a10f020c4403641a18d5e10ec0d083990902107c111866309f20d8434680df08de09142438197038a1e1a0d0c359076a1224180846b1126154201dc17f050a14d43b2828707660e7c3748399076e0a6c298876909ae0fb436086af0f860d640c8843b0342067401d80b507b204ec37b41a1859e0b4c2c2419d860215442a7811f09aa11ac3e641918bee13bc0114181819a0a920bfc0010f8218520bbc31b076e032c03c87b5056a0c0402084d10aa9033606680010d2e182c04e86a108c2147c2d540d3890e034c244416b886601ba0b1c1550571046e20d81a10371040e1c4810281fb0a6418d40d387460bfa066c213019a000406986110de21bcc04e84a908c2112c2d585a30eb61c64399821709560f1c0c240d381a6167c28e870081a718544488616819b000428e86150de21b843b3868d019a0d8c1b8862d01fa0554069866281fb0274397821681b311ac39587690452121c217817481a7098420f40cd8002147430a86e1013a13cc265409f88da0e7424440018002027c38140bd8152208a052c2850a661c4439986330e3a0f1c23f409f800214743524091881e0bea02dc3c30309007638285330e22195a000c0010de2000428e869a80030174000801d013e02b404886a300b61a64052831f06c61dc2052c3470dde1a82048c05d0002027c00e82350a3602b43dc884f04da19fc32981ff012211bc2ee868f0d260cfc1a386990d220e7c3c685c90b8e14b42be824300ee20cc0708191032e1de204fc001003a199404f86a1014a07dc05e40c1907e1d2a05ec6a308c611842d585a30eb61ccc0ce40a5868e1bba04fc01d013e1a641cf80010d4211842d4857d017a029444440bf84be107a05ec6a103ee08e2052c09f00020d1c00e86910d421a6423085a90afa16843b4872b073e1774347869305a20ed417e839f0b2a166410680f5017e071c394409f803a1a840fb8239003a1a84000833f063e0e141c8869507aa1c82014c41b04be06841bd81b903da015a00ec00100ba00a400e805b013e08d4456851d0dd22234316884d029e09ac2e485c30d1a198c29d852d0e6607fc14181ab0309027e35885fb0daa1c0406686ea80b70cfc048401d8052000402d801d013d016e15280010052016c0fb851d0e020acc23181f70a2a16c43ff405b867e016c04fc11b0cf1016e19f801d861a03140fb816b0a3a1abc38086e9115a0072014c0290002017402d8091846a0362030c2250c5900a6014805b0cf2018414286710a621cac3b483e90cd2) (q (ReplayFast.packedGroup 6 0x704285410b850a013c29885330a6a14e439584750e661d942be87c90e021b44357866300a201fc407811f0a9a15b4269810b06de201c29e811d054e1f5c115410b8bf2063c0858845039a0774205807100e6005a02fc70100be1bc208cc09901ed00f608c803d02b904b60fb812c81eb088407a821c82bb15d415341578cf212442cb414f86e203da0a6c6d10d96115444e8358825b02740f840f38b6e01fc2fb86d10a6a16dc079411b8cf2167c37840f3817a075c145405186f203ca00bc1b30362005c028410b8de2123c37440f3882611fa073c7330f59033e399807f0e3211ec23f86330526119416a848c817b0de4204407f88ce01fa03dc205032601da033c15d0441017617284b0809f1f04009403b88860c5a011c235008a1b6a009c05d004611cc009830d00f61e641c686f10b0619e422d806f0dd2048c241827f00760d6c0278663094a072c37b80c5050a14c4395852b0836019c0f781610372046c0c7868d012307fc03b40678c9a08ec1af80cf00cd013e009812300ba116c011807b071a1bc403786e9067a0c34239879906c600ec14285310a661cac3b48007017a1bdc1ec864d009e03e404481a3012e19e2027c12300260c3402e845b00460e34378806f0dd20cf42398799050a14c43958769017a1bdc36885f70d5e012c026804f012211240b54091845208ac0b98171099901ee22d805d0026048c04886f100de1ba419e831f011201ec222867880f7004c091805d08b60244378806f0dd20cf414285310e561da405e86f701ce11bc03d85ac81cf048c009830d00ba116c04886f100de1ba419e827f0906008c01d841f0cc602cc31682850a621cac3b480bd0dee14cc0d780070bf20034096831d09021294111835107f60c7c04482950da217dc35783c902ae039c05b80b9097a12d425884f501d203dc0798375035a153440d842f0651039e22d822b044e112403dc3cd00f502f622d829f0dd100ee009830d004611cc02e80bd0cf200ec2c18798807702f433c81f700ba004c091803b0de2053c39886e90112151a01dc0bd0cf2017401d80d18b0618b205ec02304b61a34237845b00ba004c09180bd0de2053c14286e90a620cf43958769029902f609180130686008c12d868d03fe11bc22d805d050a14c43958769000613b40e3848881230344011403b80460984138868d0cc6083405e40138dc207b437e802309362164009402380ba00ec37887010da2008c33c80910cc60a1445680e710b9008e380805d00761bc401180c504fe024445686630c5a09ac3a784c501eb058411d403b8e021b4402e803b0cf2024433185830c5a2154109403b8e02048c011834308c600ec33180f50c9a0bec14283fb0c9614c418181ef0ed210fc213807a81eb116c01d86630246008c1a1805d018a09fc0be823b019e1a340ff856309da08ac1af86e9016a16ba067c25702be086a03dc483090e03d422b87930732085437b403b81221c02011c6e10e02008c378888f0025008e37081ed0dfa048c181870100460244085868d03fe19340f686fd0cc607bc02e80cf08b6118c36886af050a14c4299807b0e5614ac399820706d60de43ea882080470174067845b0da217dc357835d110a1a3401186b506d600ea112c0bb043f158c0c8413982720b7a10cc28b0a1e06c2037c39f00dd084e34680e7050908360aa87a10e0901be05d852709da01bc3fa41e383c61bf2101c58709bd058e0ee816283c30ce4089836083571d3c31641878826100c2a64169852a0f2201dc1ff08c60bec142840d0075042e0b4870081cf042c0fc845d08c614c43d980e68217025c3aa40e783f2117423185310a6614ac3b487110e66090c304873d030a0e040858355011a039a066c45d0199053e05d845880bb048c02e867903c61bf40a781410c2a00e40aa864d0cc601140f7818702ce06aa0e3c0b50c19053e02e82e70cf1048e36083d7066902c642986f480bb120c13f82090162048c3708615046a1e0c02e845b0002053c37e849b0e02082405881230c2a118c370827f046a017405682850ff214ca0a7c48304fe116c00080ad03c21ddc38041238c2a082405886e108b6048c241827f00020d14056864d063e1b3c1dc80dc824709fc30a820901621b84056848308b600041a283d90dee0c7c1c1838b10a10176241833f068a1e4c02e40e785ae039a058c45b0162048c380410383fe1cac29587690b5a01dc24381c707ee040c1d285030b25048e00980d183da02f624d86fc81631abc30a867903da118c0a7868d01621e0c101873b08f60de43e78123102502c60a7868d0c2a19e406880cf0162193404880bc81631854067862d08c61abc0f6873b08f60de405885e7101e048c29840d1829e1a3430a86790026033c31682030c9a0344087420383fe158c1af414f8c2a19e40a78783019e18b41ae88a8829f1854067814f0c5907f6340846f0f8907b61f181e38f1e1e8a081c1ff08de040c2d641df8c2a068433c40bd817a198a0eac65f077a1e220e5c33d056d072622f844c8383117428e41ab88ba20da014c2c90051068611a888c833b11742ce419784e20e5a08dc25f0235064622e8598830302a42844093812605fe0fe821082ef080411541758132031a068c34901a105a60678884817b18b405e867881a3011406841658a2e088209bc1f70ea1) (ReplayFast.packedGroup 6 0x3bc34e849d09321bdc08c86f881df070437b40e18dee03bc07041198f4a1bea077c0ef0dee08c4445411387c61bda077c6f70e0e03bc128868b04ce1be423482650c561bdc22a811306ee1482089c4a10dd901d61b78074821b0dc41db40bd801e02f2079c3eb0ded03be09c821a81c3070434e40cd88761c1a059c73308c620c40438602810702340bf407790c20332028c80f00a201fc25b401b88de090c03b80e101c61702004c0b3003601dc121848707ee04c4041800881cf02cc00d80030b5a01dc2438081025e17c206fc20f042e07e404b867f04c2187a068c37d08ee16ec04c873f0635033638f867e817b15ec3b040b9819a1a9205bc1f70181016e28a85b100b6083a05ac39f065d01d62078074816709040e284868093203c40040418eb6042a01ec02d117100a639680bc803302e40a987fc800f02cc00c80070cf200a411286e8805319e400b86e109221bf4239803d0d1a1d5404480970f3200a201ec85501a1001e00c80b304fe03141368007011203d2014c0e7063d001e05980170dc20064326816104da124c37884910dfa0a1429885330a6a14e4395852b000e135c2be80290d1a07fc27686e9009203cc22084710faa08a411580b501de1ba436885f70906010405b833d01be032c360823f038600f2079c2430482037c0c780b701e612040de8363008e03e2079c42310e903be136850b084a0efc44040b78752150a024c0f30c9900a61368161018a137c01485cf0a160d6c37483bd033e093407781130082012419e82ac80331c0432686af0da217dc05980190cf204342c1885c80331c0400b86e104fe058414285310a661cac29580070e66006437884a703de02dc00b86e10d5e17dc0d380890abe1a3423481ff04860904041874f0c5a0ddc283809508fe08a41fa81330386002205bc161016e1a3423481ff0482063c3a7862d06ee03e423f804707f606ea05bc5f9034e221408c80df0b4d006600b86e1050a14cc3998483075e02dc422811b0dd2117c00c411b8bf203141d3833b0666044c08c87d10d19046612b813f049904360fc8469050a14c4299852b0e221ccc12082430e7a1c7c1c0847902620fd4041835301361642085c0970e3503ce07986e0820b1cec2c540f382c206aa067c3810e821cf2059c0f30166198c3168867019e058c33c40cf89261bc4382853509ae14cc23a853105421cac0ee86d1020a1ba405d85cf05020e842ae8089012a1a3412d82210282101c1f28219036a012c06783ac820b005c37080c507ca1b0408287a281fb0ddc20780e881e702cc331862d0e0203cc207801703ba0a2c3ba853306ee1ccc3788847016e0062079c7010cc6103c059862d10860ddc074c73b08fd034e25b8467100102e62cd80d2816702e43268663016619e432b87150a6a21b2059c0170dc2124437e81dd04061a3414086e90166039e19e812a81a70844046805c8173034c2fb86d10d5e198c38080e70cf211740fb80f303b6074c2b1822b050a02e4299871101d103ce14585330e221ccc38e871b101e051c0a9808d096212f44008467030e1c5c1b9877481cf005c37080f30d1a11a414280e70a6503ce101864c81d31c740a3871d02a612e2069c0d30d1a005c37086f103fe02dc1c78285043e14c433c872b015e13b4374833b063d034e32680170de202dc3708203043e19e205bc6e1016a02ec374833b0f09021e0ac881880bf13c4403404187520cca00bc017009e01042ff805f04aa0b6a02fc51d0081016602787028083013c00b8702803314c4299872b0e6608ac22484e2802f070400b86af0da217dc04c804f050a14c429985350a72001c38c84d70afa017c37e80b709261bc40ba80cb0ed61c2c1b885cf00b2053c043810d01f2130418d8355054e0064020405f8922125c02f40418ade15b42b884cf0962080408f84db008206640b78145026902f61ea86f8816f070436886af0e020df414280d30a6214cc224844108ca119c234872b000e1ccc1158119017a02e405b84f701d1034e0698284802f1d1400b403386da03f200bc0170066055a024c3a903c100ce03081c1002e124437e886f01e6005c142853509ae14c4150872b09221bf413780c502fa01241f286c102361204019812d110a198c3468197083607fc16584ed02161ba41b0811302761e8a096c30d0dfa03140d383d30dee0fe416e82e105820d3415d40338066060c0b2411b90e20f4c192410b87320ea43fa86e881e7124c00bc01701e61d1433d40f3802e042c24b81c10cf2067405c80f28217046c0ae8673025a1bc2079c6790d5e1bf409b871501e5005e00b8073038218b412c826b0cc61a342348737009e0b34422401780e6005c08584530a39042e00b8305021611a40ff81c882170534027884502be042c088415f8816221a0a6c73702170a142248510802f01cc0e0801708d21cdc37884970e760cc2067c1c3044d005e00b81c10d19005e085801700e707043804017802e053403981c10de101ce02780ce802f07041d7804f0bf21b4435785f7108a0794039888503ba102c14185310a661cac23a8733108e01fc05e83fd08f2153422484d3045608a400b80b910c9033e1b78737050a112422084670a6214cc29c872b019e15f41158571100e02e4153410b821601820aec737050a110416c410b849603ac124810b0312))) (q (q (ReplayFast.packedGroup 6 0x9ac06b40f784c6035a07ac7e501ad03ce0db80d681df148c38883b081cf03d406b406b867a01aa071c0b5017d002e00580d6817f1c7c03f8367000502d60fb80be80071c542db85150a561cac0fb846307021c4c0018373016903860b6802e81bf094c06b40dd8e2a16dc38940d781ae075206cc3d9005d02b605682350199017602e871e814b119423380a481af0f54331401b809a012c0ff801a81ab1934118888c80a30f8c02840098e3e002439e40d380b61bf2066c045068e0372064c36f013a079c224879109f9031e22e854881870da405d40c188d21d0a05fc377022d022e071808b01ed01de03b80d2803701dc00d40bb80ee07d205cc077106102d603b8108816701dc16240b180ee1352052c077096d028e3dd86e0812711a4088407780ca1b4202ec45b00b901be22f806e800312740004071875e129a034c49700d1017e1c7806880b712840344059824a01a2020c49f00d10006248849b000100660f980708003000402c86a10003117400081c10c161a9414385ab0eb6006435180410c3e016c107877b08ba00040e0860b0d4a0a1c2d5875b00b6083c00c86a30172010430f839502aa107c329405b80b6022400c81c10d4602e422e80010c161a94020861f050e168c0d785ab0eb6082c06f84a50ebe10ec1fd805f09b9016e00c81c10d4602e422e80010c161a94020861f072a0a1c2d5875b03e2085c0fc867f017e05543294041850e01042d540198382117400080930d4a1a4c034868f0c160a1c2d1873308c617742d5875b0032020c30e818506ce0b5c03b87cf00b5024e22e846108ba000403485ab0b461ccc04986310eb6188403486010c4a173404180b2812714643ec861880ff07e4234845d0702033c08b85b10e5614ac3b480e680f307fc2c64071846e181a035c0210185006e03d801a80d31bc4032c3d5005d017e0b482c680a30f5405840498cc21bf41ea80108017002c431402f801600ba01ec00b049d00d60058070801b002c00640318892112c01a402f84aa0122016c17b009100ae0bc804880430aa4024401f88720122008c3bd0091002e2fc81c10bbe115400f85d908c216ac3ad81f7002200ac005802d03e202240188545024a008401785568043177c0058011003e17640fb81f100621514044845508c2168439580210ace014419d803c80a3002c04480310a8a00842b38323007b21242f74021868a0082018c08900d601a4032802b005a028404b86c70b960d14093402f826e024c2e54021805600b413a401f801601e40e0855880230084005805f0aae15cc00f837108aa11842d4857d0ed60e641db80110056184c14a82f300620aec1a540218016017c2ab8573003e0dc422a8031005a118421e85a90bde15f4450401f8016017c2ab803d0a8a02d40528573014617f41b7845508c2168c38c81150e6616ac3ad81f70bc21794010801f0b4a156c03f847f041e014423282d502821e2425b802f0286174a05ac455001614742ac40a3814600f422a8001092217d2051c00b0a8a00f405180a5824200ac005802d0bb2060411980d4814711540fb84610b561d6c13d80a3007a0294017c02f00561ce2051c45508c216ac3ad85d5014602243f540a38016151401e8121005600b4049c0c101a9017e01e8011068e024a01ec00b0ae6115423080a30aae00f42f785a90afa00c401680b500be17f205ac00b0ace028c2ab80170bbe12742fa40a3807a17bc008833d01270fa42f14079814a00bc0158231031607cc2fa403d8016159c22a800b0ae611842d0872b05421da401e85410e4a19b421b85f4807b02ec1cf80b5065a112c223822d090a0f3c213866d0be500460088455001600f42b384610b56132403c85ef0062030a03cc0890b9d004600883230bdd00460498455001600f42b384610b5215f42d584c90a761684150872b0ae617842f280210176028c1d080c701920edc0088079044e05dc14481bf098d028e005803d0ace115423085a10e56177c05188490bb1028e005809308aa11842d4857d0b461ccc2b980cd01461d842ff40cd8016094413382650f2e17f42c5854481470194035806901461b1c005845508c2168c3998573092a17f40668545063e0e4c1c382ef0776012410e823107be174a066c06b00d20194078858b0bb609dc14640a3801600f42b380bb0126115423085a30b420a843958573002e15fc2ef839f0a82028c24a85fc81471ccc08e822a8127002c2b9803d0ace115423083230bde024c04483630b420a8418f8557002e0dbc2bf85df0bfa0e7c24a8540812716ac26485ce807b00f4018802b07d20af42f1403d88aa01ac03480650056002c01680a3015a024c01e80d70ba608cc2308559025216ac29d831f06c60e541c980ff070e03ec2fe80cd05de0eec02482731072176a066c5e70ba9028e2ec81f703e200ac016808901ae00f40348065014604a4060c237014b0fac2e940a388aa11842d5802b005a022406b853b001604841428558812702b411a803c80931bdc02486ed01de1a7406684a10de90146049805080bb11bc07340498092044c37a400988de002201dc36f0149007e051803b003e085a028c05d00a1016e04384b68093012407986488093038433a81f702fa03bc34e843b08ba127424c86f90df6118c060865f00b6040c345811901b1006600c80488233) (ReplayFast.packedGroup 6 0x13c3508051000f001c009c001009e019401386a0800f00940038001009e0194350800f0c9a006c00986788037019430a8001009e1a84016801a800f000402780650d421a340138065004a0df4003867901421cf4060851507fe103429580dd003d001e1be800108de013c03286a1001e039c326806301ee0454014847d01fe16c4360872b0a5616b40488167031e045c00381130086015a014c001009e0194350840501a5007e0fc800108de003c05f80910386007a012c0650002013c0124013846203d2002c001000a004c093402787ce034a00fc1330165001600980d307ce0012009c3eb000b0014014864c800b007c0008027002600ac022800f046e0f8c28583d3000900b6000810b0e821fc2015c3e3024d009e00f843b01e1004e000804f002600a4012c6a100821c02009c00f00521a8407d8679001e007c00087f10b6216f43ad802501be185438d810b0112017c02c80d100aa01840298077004e00f401a83d300260b2a012c6790e5600943b4852b0002116c007868d03fa0172014c3e3003f0004097801b80b6012200cc7d300010036032864d0002013c350800f001a035c33c400d8dc2003430a80150146000423181f700321f7c41e83c30f2100661e283c10191005619a8701014a00ec000400d8c9a0004027802f07a60f5c360800f0d4204540068049003201b440f400580560012009c1e9005a069400f81ce801f00bc1e9800e8017193400b8615018e002a007c049001e016c017812d0001003e01783d50dfa00dc30a804700ce003c00986e107b201a2009c3770002118c1ec87fb0dd2103c43580210195003e000804700ce1ebc2de84ff0b621da429580370c2a1fec1bb85f70d5e004c350802908b6003c06a82510d1a022c04f801b00f603e404a84b5010a01e2007c001008e019c3d785bb0afa16dc00785bd09fe16e41bb80370c2a118c20785f70d5e026407f8015021a1f0c047829b006200cc026804b060202ec2a9854f096202c40a48195017101a6000865d00d601bc37440678ede00a400080130d42014604d80d4808f0004380803b8026127435040378dfa1dbc014800100261a84326802f03e608cc1eb86c100fa207a014c02f07aa19e401487010002004c42b86a0805302dc0004023893a012200ec50b027a001200bc615001b08dc3264001805e02940118000801702ac0664001805e0234032800d001601a400080fd0e01003601783d30201002e00b80510016003200bc00d01b21a8400e80a90052005c03380e4805302a410481de803b003400586a10002012400e8678801b019400080d90d421c04207800d005203b407280af01261a3407781a2805301a400086a101b2003404b80290342048c0568347019e0c7a014c6a10e0205f4006878301ca0dbc01480ef0d1a00ec3608045006e07442c3818c80770dbc17685b10a5607fc234824100ea06a401b40298342003618c8678800300040f68106800303cc03980f3005201a406c803b00920424032801701ca0004062867900c6036c082868d0222046400680890236011c08e403b80d210ec0384029807600a4380803b81e601a403280e70cf207dc01d8081078621f2040c0e70cf207dc074887d01ce19e40a5815906ee029c2d885bd0e561d6c040871a814f0ddc38988868103039c33c85f70d5e029c04081908077039c01d8678820f002c024410180161bf206cc0d90a5d00fe01f822081ff02641be82970f2903ee07b80d481cf004430a40db81b602bc073406980d200bc1e9884481e70194350408d87aa1a82034c06900a10156046805501a1015e171805681e31a14095804880cf02bc033800c81db185400b86a081d716c42de875b0011015e078805680c3040403040db81f60182029c05300c1033e07f8060818f048403040a984de018204dc26500c1025e054806080ab0154030408d8726018203bc0ed00c1009e075806080471264092400b89220492003c063004500060e08001038201cc0138007018e018404b8377019e002c3464007804e01cc0e08013024a001c0ec85e709861d4c0948533013602340fd841308061ccc35785f700ed031e0e083370382004c09280db000d009e06381c1004d031e0e08130801707040098125000e130c0058061023e132a000c001004f004c092877f000d00263b4852b03f211740044025804a009c06340ef84b20182072c0650dc1037622e846903f21eca034c0690249036e3978748804703dc08a80f28023078c285876f0c9a008c087801081a3041c03040c3878220f42b0800f099215ec3c080c301b5032e04c80d1103a0a542758579019620b406d40bf81de16b205ac0dd0e7900e633c8039016a01842fb86af017e0cda02ec1f700ba1cf2059c2410486066c07280b2826310ec02d8127108904be0328126825b0f5409341298ea60a2c22487e8824f004c35040af815e0182059c0b30a1902ae0558060824b1c3c381410382060182052c3d30091017e02f806080b301640304087810e029205cc16f09b1029605c883b014901de2588076823f025c4204085810a0c2a05ec0bd08a104761bb83db0509035e21680d68047008c06b411b82b6035a08cc55f01ad001600280d6822f105406b405380a6035a08ac1eb01ad015602a80d6822706e406b411184ae035a084c1ef01ad040e13480d681f7)) (q (ReplayFast.packedGroup 4 0xc380800500021f642de875b0216185409380170c9a01140008065024e003c00e4007805e00040328127001e0f6407d4003800204bc00180650d5d000e00181ed0045000e0328701000a0004007800b000e03ec33c85f7110a1a34071807f06ce000c00480830b62021a003c701000e003c081800d0cf2003c057803e801b0014000800f02a217dc006400b805e002c1ea8012801700bc1ea802f0022003c0738701002a002c0874015800a000400780388023001c1f58010800f001c370401388e60052006c0e3001e221a003c005061a001c1f5800c800f005400380190009001e0038615000a000400d809906de02f437486af002612bc36080250876004c00284af0132007c1b7800108c60f6401080cb07fe030a00dc00506de0004231847b0b621cac00980e1003500963bf8012803f00140008463081a203200dc00f000216b44434007800e004e1868011801a0012003c3eb001e004433c800506de0004231847b0b7a1d6c3a34005800e0014072400780ca003c00380110cf2000402786a1002607dc020870108c6188c442401380ca1a3403285f70d5e003c00380110cf2000402786a100821c0402d864b01d61c4a003c00f00ca001c4428065004a11cc000804f0d42016c32586150d1a004c33c809d0169004e00980650002) (ReplayFast.packedGroup 0 0xbc1ec802f00020194093800307a6215a001c065005e043c03280070cf2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294815 : (runProg 6 (evenMask 217) (s2294815,get4 s2294815 0) p2294815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h27 h28 h30 h31 h44 h50 h52 h58 h64 h66 h73 h113 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2294815 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 (R u27 Z1250 27) 57),(R u50 Z2760 50),Z3939⟩,⟨(R u1 Z389 1),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u31 31),(R (R Z3209 u122 122) u125 125),Z4051⟩,⟨Z701,Z2034,Z3477,(R Z4165 u124 124)⟩,⟨(R u52 Z974 52),Z2350,Z3764,(R u52 Z974 52)⟩⟩,⟨⟨Z88,(R (R Z1339 u89 89) u122 122),Z2795,Z3966⟩,⟨Z459,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u128 Z3310 128),(R Z4076 u124 124)⟩,⟨Z796,(R (R Z2167 u105 105) u122 122),Z3572,Z796⟩,⟨Z1058,Z2389,Z3858,Z1058⟩⟩,⟨⟨Z164,(R (R Z1469 u30 30) u31 31),(R u57 Z2919 57),Z3989⟩,⟨Z515,(R Z1870 u116 116),Z3331,(R Z4111 u124 124)⟩,⟨Z864,Z2258,Z3645,Z864⟩,⟨(R u7 Z1139 7),(R u52 (R u50 Z2553 50) 52),Z3881,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z314 7),Z1536,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4013⟩,⟨Z602,(R u101 Z1937 101),Z3395,(R Z4137 u124 124)⟩,⟨Z901,(R (R Z2325 u105 105) u125 125),Z3715,Z901⟩,⟨Z1200,(R u52 Z2657 52),Z3913,Z1200⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1288,Z2767,Z3944⟩,⟨Z440,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R (R Z3234 u31 31) u64 64),Z4057⟩,⟨(R u7 Z716 7),(R u57 Z2074 57),Z3517,(R u7 Z716 7)⟩,⟨(R Z1020 u116 116),Z2365,Z3782,(R Z1020 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R u27 Z1363 27) u28 28) u31 31),Z2808,Z3973⟩,⟨Z478,Z1799,Z3317,Z4085⟩,⟨Z808,Z2183,Z3579,Z808⟩,⟨Z1077,Z2420,Z3863,Z1077⟩⟩,⟨⟨Z259,(R (R Z1495 u89 89) u125 125),(R u57 Z2925 57),Z3994⟩,⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R u101 Z1892 101),Z3339,Z4116⟩,⟨(R u50 Z871 50),Z2267,Z3666,(R u50 Z871 50)⟩,⟨(R u71 Z1163 71),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3886,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z327 71),Z1540,(R u57 Z3112 57),Z4022⟩,⟨(R Z625 u5 5),(R u37 (R u7 Z1973 7) 37),Z3427,(R Z4144 u124 124)⟩,⟨(R u27 Z919 27),Z2333,Z3733,(R u27 Z919 27)⟩,⟨Z1213,(R u52 (R u50 Z2661 50) 52),Z3921,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u50 Z2772 50),Z3953⟩,⟨Z446,(R u37 (R u1 Z1672 1) 37),(R u128 Z3292 128),Z4067⟩,⟨(R u71 Z739 71),Z2135,Z3530,(R u71 Z739 71)⟩,⟨Z1025,Z2372,Z3823,Z1025⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1431,Z2821,Z3979⟩,⟨(R (R Z488 u66 66) u73 73),Z1818,Z3321,Z4099⟩,⟨(R u1 Z817 1),(R (R Z2217 u105 105) u123 123),Z3614,(R u1 Z817 1)⟩,⟨(R Z1098 u30 30),(R (R Z2456 u44 44) u64 64),Z3873,(R Z1098 u30 30)⟩⟩,⟨⟨(R Z269 u5 5),Z1527,(R u57 Z3001 57),Z3999⟩,⟨Z588,(R u37 Z1907 37),Z3359,(R Z4126 u124 124)⟩,⟨(R u50 Z879 50),Z2276,Z3690,(R u50 Z879 50)⟩,⟨Z1182,(R (R Z2645 u116 116) u123 123),Z3899,Z1182⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1546,(R u57 Z3124 57),Z4026⟩,⟨Z652,(R u101 (R u71 Z1999 71) 101),Z3439,(R Z4150 u124 124)⟩,⟨(R u27 Z932 27),Z2342,Z3754,(R u27 Z932 27)⟩,⟨Z1224,(R u52 Z2665 52),Z3926,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1335 u89 89),Z2783,Z3959⟩,⟨Z453,(R u50 Z1729 50),(R u128 Z3299 128),Z4071⟩,⟨(R u71 Z749 71),(R Z2142 u58 58),Z3566,(R u71 Z749 71)⟩,⟨Z1036,Z2382,Z3835,Z1036⟩⟩,⟨⟨Z154,(R (R Z1442 u91 91) u124 124),Z2845,Z3984⟩,⟨(R u27 Z499 27),Z1866,Z3325,Z4106⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z2222 u105 105) u123 123),Z3618,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1124,(R u128 Z2477 128),Z3877,Z1124⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1532,(R u57 Z3011 57),Z4008⟩,⟨Z596,(R u101 Z1932 101),Z3385,Z4132⟩,⟨(R u50 Z884 50),Z2299,Z3707,(R u50 Z884 50)⟩,⟨Z1193,(R u52 (R u50 Z2651 50) 52),Z3904,Z1193⟩⟩,⟨⟨(R u7 Z341 7),Z1594,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4031 u124 124)⟩,⟨(R (R Z678 u16 16) u30 30),Z2026,Z3452,Z4160⟩,⟨Z947,Z2346,Z3759,Z947⟩,⟨(R u57 Z1242 57),(R u113 (R u101 Z2732 101) 113),(R Z3934 u124 124),(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 (R u27 Z1251 27) 57),Z2762,Z3940⟩,⟨(R u1 Z392 1),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3211,Z4053⟩,⟨Z702,Z2054,Z3483,(R Z4166 u124 124)⟩,⟨Z1010,Z2356,Z3776,Z1010⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u27 Z1355 27),Z2799,Z3968⟩,⟨Z460,Z1765,(R u128 (R Z3313 u124 124) 128),Z4077⟩,⟨Z797,(R (R Z2168 u105 105) u122 122),Z3574,Z797⟩,⟨Z1060,Z2392,Z3859,Z1060⟩⟩,⟨⟨Z186,(R (R Z1470 u30 30) u31 31),(R u57 Z2921 57),Z3990⟩,⟨(R (R Z540 u73 73) u91 91),(R u37 Z1885 37),Z3333,Z4112⟩,⟨Z866,Z2260,Z3661,Z866⟩,⟨(R u7 Z1141 7),(R u52 (R u50 Z2554 50) 52),Z3882,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1537,(R u57 Z3106 57),(R Z4014 u124 124)⟩,⟨Z605,(R u101 Z1941 101),Z3412,Z4138⟩,⟨(R (R Z913 u66 66) u114 114),Z2329,Z3716,(R (R Z913 u66 66) u114 114)⟩,⟨Z1202,(R u52 (R u50 Z2658 50) 52),Z3916,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1296,Z2768,Z3945⟩,⟨Z441,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z3235 u31 31) u64 64),Z4060⟩,⟨(R u7 Z720 7),Z2086,Z3519,(R u7 Z720 7)⟩,⟨(R Z1021 u116 116),Z2366,Z3810,(R Z1021 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R u27 Z1364 27) u28 28) u31 31),Z2811,Z3975⟩,⟨Z479,(R Z1813 u97 97),Z3318,Z4087⟩,⟨Z809,(R Z2191 u44 44),Z3589,Z809⟩,⟨Z1080,Z2432,Z3864,Z1080⟩⟩,⟨⟨Z261,(R (R Z1496 u89 89) u125 125),(R u57 Z2928 57),Z3995⟩,⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3341,Z4118⟩,⟨(R u50 Z873 50),(R Z2270 u124 124),Z3668,(R u50 Z873 50)⟩,⟨(R u71 Z1169 71),Z2594,Z3896,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z328 71),Z1543,(R u57 Z3116 57),Z4023⟩,⟨Z628,(R u37 (R u7 Z1974 7) 37),Z3433,Z4145⟩,⟨(R u27 Z922 27),Z2335,Z3742,(R u27 Z922 27)⟩,⟨Z1219,(R u52 (R u50 Z2662 50) 52),Z3922,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1312 u28 28) u58 58),Z2773,Z3956⟩,⟨Z450,(R u37 (R u1 Z1677 1) 37),(R u128 Z3293 128),Z4068⟩,⟨(R u71 Z742 71),(R (R Z2138 u44 44) u58 58),Z3531,(R u71 Z742 71)⟩,⟨Z1028,Z2373,Z3825,Z1028⟩⟩,⟨⟨Z141,Z1432,Z2824,Z3980⟩,⟨(R (R Z491 u66 66) u73 73),Z1819,Z3322,Z4103⟩,⟨(R u1 Z823 1),(R (R Z2219 u105 105) u123 123),Z3615,(R u1 Z823 1)⟩,⟨(R Z1100 u30 30),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3874,(R Z1100 u30 30)⟩⟩,⟨⟨Z287,Z1528,(R u57 Z3002 57),Z4002⟩,⟨Z591,(R u37 Z1908 37),Z3380,(R Z4127 u124 124)⟩,⟨Z881,(R u37 Z2285 37),Z3691,Z881⟩,⟨Z1184,(R u52 (R u50 Z2648 50) 52),Z3900,Z1184⟩⟩,⟨⟨Z334,Z1581,Z3158,Z4027⟩,⟨(R (R Z673 u16 16) u30 30),Z2011,Z3443,Z4151⟩,⟨(R u27 Z935 27),Z2343,Z3756,(R u27 Z935 27)⟩,⟨Z1226,(R u52 Z2667 52),Z3930,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1336 u89 89) u122 122),Z2788,Z3960⟩,⟨Z454,(R u50 Z1732 50),(R u128 Z3304 128),Z4072⟩,⟨Z785,(R (R Z2143 u44 44) u58 58),Z3568,Z785⟩,⟨(R Z1046 u5 5),Z2383,Z3837,(R Z1046 u5 5)⟩⟩,⟨⟨Z158,(R (R Z1445 u91 91) u124 124),Z2859,Z3985⟩,⟨(R u27 Z503 27),(R Z1867 u116 116),Z3326,Z4107⟩,⟨(R u65 Z849 65),Z2250,Z3619,(R u65 Z849 65)⟩,⟨Z1125,(R u121 (R u113 Z2525 113) 121),Z3878,Z1125⟩⟩,⟨⟨(R u7 Z304 7),Z1533,(R u57 (R u27 Z3012 27) 57),Z4009⟩,⟨Z597,(R u101 Z1933 101),Z3386,Z4133⟩,⟨Z891,(R u101 Z2304 101),Z3708,Z891⟩,⟨Z1196,(R u52 Z2652 52),Z3908,Z1196⟩⟩,⟨⟨(R u7 Z344 7),Z1595,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4032⟩,⟨Z682,Z2028,Z3454,Z4161⟩,⟨Z950,Z2347,Z3760,Z950⟩,⟨(R u57 Z1244 57),Z2753,Z3935,(R u57 Z1244 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z1253 57),(R u50 Z2764 50),Z3941⟩,⟨(R u1 Z396 1),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64),(R Z3232 u64 64),Z4055⟩,⟨Z703,(R u57 Z2067 57),Z3500,Z703⟩,⟨Z1017,Z2361,Z3778,Z1017⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u27 Z1361 27),(R Z2802 u114 114),Z3969⟩,⟨Z461,Z1773,(R u128 (R Z3315 u124 124) 128),Z4078⟩,⟨Z800,(R Z2169 u122 122),Z3575,Z800⟩,⟨Z1064,Z2408,Z3860,Z1064⟩⟩,⟨⟨Z187,(R (R Z1471 u30 30) u31 31),(R u57 Z2922 57),Z3991⟩,⟨Z546,(R u37 (R Z1888 u5 5) 37),Z3335,Z4114⟩,⟨(R u50 Z868 50),Z2262,Z3663,(R u50 Z868 50)⟩,⟨(R u7 Z1145 7),(R u52 (R u50 Z2557 50) 52),Z3883,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z319 71),Z1538,(R u57 Z3110 57),Z4019⟩,⟨Z609,(R u37 (R u7 Z1962 7) 37),Z3413,Z4140⟩,⟨(R (R Z915 u66 66) u114 114),Z2330,Z3719,(R (R Z915 u66 66) u114 114)⟩,⟨Z1209,(R u52 (R u50 Z2659 50) 52),Z3919,Z1209⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R Z1309 u28 28) u30 30),(R u50 Z2770 50),Z3950⟩,⟨Z443,Z1646,(R (R Z3236 u31 31) u64 64),(R Z4062 u124 124)⟩,⟨(R u7 Z723 7),Z2117,Z3524,(R u7 Z723 7)⟩,⟨(R Z1022 u116 116),Z2367,Z3820,(R Z1022 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u27 Z1365 27) u28 28),Z2815,(R Z3977 u124 124)⟩,⟨Z482,(R Z1814 u97 97),Z3319,Z4093⟩,⟨Z811,(R Z2193 u44 44),Z3596,Z811⟩,⟨Z1088,Z2433,Z3866,Z1088⟩⟩,⟨⟨Z264,(R (R Z1498 u89 89) u125 125),(R (R u57 (R Z2929 u49 49) 57) u58 58),(R Z3996 u124 124)⟩,⟨Z580,Z1905,Z3351,Z4122⟩,⟨Z875,(R Z2272 u124 124),Z3670,Z875⟩,⟨(R u71 Z1171 71),(R u52 Z2601 52),Z3897,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1544,(R u57 Z3117 57),Z4024⟩,⟨Z635,(R u101 (R u71 Z1988 71) 101),Z3434,Z4148⟩,⟨(R u27 Z926 27),Z2340,Z3752,(R u27 Z926 27)⟩,⟨Z1220,(R u52 (R u50 Z2663 50) 52),Z3923,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1313 u30 30) u58 58),Z2777,(R Z3957 u124 124)⟩,⟨Z451,Z1712,(R u128 Z3294 128),Z4069⟩,⟨(R u71 Z745 71),(R (R Z2140 u44 44) u58 58),Z3563,(R u71 Z745 71)⟩,⟨Z1030,Z2374,Z3830,Z1030⟩⟩,⟨⟨Z152,Z1434,Z2829,Z3981⟩,⟨Z493,Z1831,Z3323,Z4104⟩,⟨(R Z833 u49 49),(R (R Z2220 u105 105) u123 123),Z3616,(R Z833 u49 49)⟩,⟨(R Z1102 u30 30),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3875,(R Z1102 u30 30)⟩⟩,⟨⟨Z293,Z1529,(R u57 (R u27 Z3003 27) 57),Z4005⟩,⟨Z593,(R u37 Z1911 37),Z3382,Z4128⟩,⟨(R u50 Z882 50),(R u37 Z2291 37),Z3696,(R u50 Z882 50)⟩,⟨Z1187,(R u52 (R u50 Z2649 50) 52),Z3902,Z1187⟩⟩,⟨⟨(R u7 Z335 7),Z1582,Z3166,Z4029⟩,⟨(R Z674 u16 16),Z2022,Z3446,Z4158⟩,⟨Z940,Z2344,Z3757,Z940⟩,⟨Z1232,(R u37 Z2710 37),Z3932,Z1232⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1337 u89 89) u122 122),Z2793,Z3962⟩,⟨Z456,Z1749,(R u128 Z3305 128),Z4074⟩,⟨Z790,(R (R Z2164 u105 105) u122 122),Z3569,Z790⟩,⟨(R Z1049 u5 5),Z2385,Z3841,(R Z1049 u5 5)⟩⟩,⟨⟨Z159,Z1467,(R u128 Z2905 128),Z3987⟩,⟨(R u27 Z509 27),(R Z1868 u116 116),Z3327,Z4109⟩,⟨(R u113 (R u65 Z853 65) 113),Z2251,Z3620,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1127,(R u121 (R u113 Z2529 113) 121),Z3879,Z1127⟩⟩,⟨⟨(R u7 Z305 7),Z1534,(R u57 (R u27 Z3014 27) 57),Z4010⟩,⟨Z598,(R u101 Z1934 101),Z3388,Z4135⟩,⟨Z892,(R u101 Z2311 101),Z3710,Z892⟩,⟨Z1197,(R u52 Z2655 52),Z3909,Z1197⟩⟩,⟨⟨(R Z360 u16 16),(R Z1604 u91 91),(R (R Z3183 u30 30) u58 58),Z4033⟩,⟨Z684,Z2029,Z3455,(R Z4162 u124 124)⟩,⟨Z970,Z2348,Z3762,Z970⟩,⟨(R u57 Z1245 57),Z2755,Z3936,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z1254 57),(R u50 Z2766 50),Z3942⟩,⟨(R u1 Z398 1),(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),(R (R Z3233 u31 31) u64 64),Z4056⟩,⟨Z704,(R u57 Z2070 57),Z3506,Z704⟩,⟨(R Z1019 u116 116),Z2362,Z3780,(R Z1019 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u27 Z1362 27) u28 28) u31 31),Z2806,Z3971⟩,⟨Z462,Z1788,(R u128 (R Z3316 u124 124) 128),Z4079⟩,⟨Z803,Z2170,Z3578,Z803⟩,⟨Z1076,Z2414,Z3861,Z1076⟩⟩,⟨⟨Z247,(R Z1473 u31 31),(R u57 Z2924 57),Z3992⟩,⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R u101 Z1889 101),Z3337,Z4115⟩,⟨Z869,Z2264,Z3665,Z869⟩,⟨(R u7 Z1148 7),(R u50 Z2560 50),Z3885,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1539,(R u57 Z3111 57),Z4020⟩,⟨(R Z621 u5 5),(R u37 (R u7 Z1971 7) 37),Z3424,Z4142⟩,⟨Z917,Z2332,Z3722,Z917⟩,⟨Z1212,(R u52 (R u50 Z2660 50) 52),Z3920,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u50 Z2771 50),Z3951⟩,⟨Z444,(R u37 (R u1 Z1666 1) 37),(R (R Z3263 u123 123) u125 125),Z4065⟩,⟨(R u71 Z736 71),Z2124,Z3528,(R u71 Z736 71)⟩,⟨Z1023,Z2368,Z3821,Z1023⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R u27 Z1366 27) u28 28) u31 31),Z2817,Z3978⟩,⟨Z485,(R Z1817 u97 97),Z3320,(R Z4097 u124 124)⟩,⟨(R u1 Z814 1),(R Z2195 u44 44),Z3613,(R u1 Z814 1)⟩,⟨(R Z1097 u30 30),Z2435,Z3868,(R Z1097 u30 30)⟩⟩,⟨⟨Z267,(R (R Z1499 u89 89) u125 125),(R u57 Z3000 57),Z3997⟩,⟨Z582,(R u37 Z1906 37),Z3353,Z4123⟩,⟨Z878,(R Z2275 u124 124),Z3689,Z878⟩,⟨Z1177,Z2613,Z3898,Z1177⟩⟩,⟨⟨(R u71 Z331 71),Z1545,(R u57 Z3118 57),Z4025⟩,⟨(R (R Z647 u69 69) u73 73),(R u101 (R u71 Z1997 71) 101),Z3437,Z4149⟩,⟨(R u27 Z928 27),Z2341,Z3753,(R u27 Z928 27)⟩,⟨Z1221,(R u52 Z2664 52),Z3924,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2781,Z3958⟩,⟨Z452,(R u50 Z1726 50),(R u128 Z3298 128),Z4070⟩,⟨(R u71 Z746 71),(R (R Z2141 u44 44) u58 58),Z3564,(R u71 Z746 71)⟩,⟨Z1032,Z2375,Z3833,Z1032⟩⟩,⟨⟨Z153,Z1437,Z2837,Z3983⟩,⟨(R u27 Z496 27),(R Z1865 u116 116),Z3324,Z4105⟩,⟨(R u65 Z840 65),(R Z2221 u123 123),Z3617,(R u65 Z840 65)⟩,⟨Z1123,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3876,Z1123⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1531,(R u57 Z3010 57),Z4007⟩,⟨Z594,(R u37 Z1913 37),Z3384,Z4129⟩,⟨(R u50 Z883 50),(R u37 Z2294 37),Z3703,(R u50 Z883 50)⟩,⟨Z1191,(R u52 (R u50 Z2650 50) 52),Z3903,Z1191⟩⟩,⟨⟨(R u7 Z340 7),Z1583,(R (R Z3179 u58 58) u64 64),Z4030⟩,⟨(R (R Z675 u16 16) u30 30),Z2025,Z3449,(R Z4159 u124 124)⟩,⟨Z944,Z2345,Z3758,Z944⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u37 Z2716 37),(R Z3933 u124 124),(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1338 u89 89) u122 122),Z2794,Z3965⟩,⟨Z458,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u128 Z3306 128),Z4075⟩,⟨Z791,(R (R Z2166 u105 105) u122 122),Z3570,Z791⟩,⟨Z1054,Z2388,Z3854,Z1054⟩⟩,⟨⟨Z161,(R (R Z1468 u30 30) u31 31),(R Z2908 u116 116),Z3988⟩,⟨(R u27 Z512 27),(R Z1869 u116 116),Z3328,Z4110⟩,⟨(R u113 (R u65 Z856 65) 113),Z2253,Z3644,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u7 Z1135 7),(R u121 (R u113 Z2532 113) 121),Z3880,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z306 7),Z1535,(R u57 (R u27 Z3015 27) 57),Z4012⟩,⟨Z599,(R u101 Z1936 101),Z3390,Z4136⟩,⟨Z895,(R u101 Z2317 101),Z3713,Z895⟩,⟨Z1199,(R u52 Z2656 52),Z3910,Z1199⟩⟩,⟨⟨(R u71 Z362 71),Z1606,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4050⟩,⟨Z694,Z2031,Z3458,Z4163⟩,⟨Z971,Z2349,Z3763,Z971⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u50 Z2758 50),Z3938,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294815 ok2294815)
