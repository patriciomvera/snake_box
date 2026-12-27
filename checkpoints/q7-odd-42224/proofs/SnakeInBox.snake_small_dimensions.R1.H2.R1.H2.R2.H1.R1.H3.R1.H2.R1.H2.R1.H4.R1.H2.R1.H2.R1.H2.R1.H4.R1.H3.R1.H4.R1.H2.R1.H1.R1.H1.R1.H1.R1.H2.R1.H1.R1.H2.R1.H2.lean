import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 94568200896536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 14027432133) (lf 974931)) (node (node (lf 1187975) (lf 102266661453876) (lf 1187975) (lf 1187975)) (lf 12819226795) (lf 15101272217) (lf 3244301)) (node (node (lf 7969714099905612644488) (lf 13422420040) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685107355) (lf 1144036915530023070) (lf 3195205)) (node (lf 53330676293657) (lf 55530505183301) (lf 15638241481) (lf 3285391))) (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (lf 11342766245) (lf 1712335) (lf 2089179)) (node (node (lf 5436219409) (lf 1597622) (lf 5436219409) (lf 5436219409)) (lf 106114751783085) (lf 53332555817045) (lf 3490073)) (node (node (lf 10478164982626875817996) (lf 16913129596) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 103915996946589) (lf 1013430876934635680) (lf 3178833)) (node (lf 3422855203) (lf 7822338331541218279556) (lf 15906726059) (lf 3441021))) (node (node (node (lf 1237127) (lf 139648446742556) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 8265082710607389065360) (lf 70927023595583)) (node (node (lf 84672462880915) (lf 116560715481146) (lf 84672462880915) (lf 84672462880915)) (lf 1482805) (lf 105180088500219139439820828) (lf 3408169)) (node (node (lf 1302559) (lf 139653412798566) (lf 1302559) (lf 1302559)) (lf 106115691405495) (lf 128108474179749) (lf 3359067)) (node (lf 29140078370853) (lf 12101532530700077023300) (lf 15906676941) (lf 11275395112))) (node (node (node (lf 7379454317793297612932) (lf 139649252048936) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8707709976289488486540) (lf 120960776315028) (lf 3227907)) (node (node (lf 17044108140563) (lf 139650862661696) (lf 17044108140563) (lf 17044108140563)) (lf 1499305) (lf 139103053652125) (lf 3506485)) (node (lf 14966579355) (lf 1441222253865320496) (lf 127558852591782) (lf 3391845)) (node (lf 125906229502117) (lf 1794253) (lf 17114718443) (lf 1105999)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 14832738501) (lf 679987)) (node (node (lf 1302663) (lf 109963242962996) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 6376104027) (lf 3244303)) (node (node (lf 50031738724379) (lf 125357748158536) (lf 50031738724379) (lf 50031738724379)) (lf 12550758555) (lf 53332690051105) (lf 3375433)) (node (lf 106113677910173) (lf 55531042086981) (lf 1908937) (lf 3359091))) (node (node (node (lf 11074117765) (lf 102265050841116) (lf 11074117765) (lf 11074117765)) (lf 11342749833) (lf 1712209) (lf 2072701)) (node (node (lf 11879456905) (lf 14228570196) (lf 11879456905) (lf 11879456905)) (lf 106114751766673) (lf 51133398294557) (lf 3277083)) (node (node (lf 121506840682651) (lf 125358553464916) (lf 121506840682651) (lf 121506840682651)) (lf 7084401006900703232156) (lf 7181492323) (lf 3375445)) (node (lf 6644129827) (lf 1630279) (lf 68726792478765) (lf 3359103))) (node (node (node (lf 22541666164741) (lf 102265856147496) (lf 22541666164741) (lf 22541666164741)) (lf 1053937981860438178) (lf 745555) (lf 14093889002893308837950)) (node (node (lf 86321931657349) (lf 138550948364346) (lf 86321931657349) (lf 86321931657349)) (lf 169328347856932) (lf 139103053766869) (lf 3522857)) (node (lf 6375612447) (lf 140200686117023) (lf 129757741613220) (lf 3342685)) (node (lf 55528894308389) (lf 12101532530700077006856) (lf 15906480301) (lf 12080701492))) (node (node (node (lf 42333143965709) (lf 105564659515436) (lf 42333143965709) (lf 42333143965709)) (lf 3288719403) (lf 6376022039) (lf 3326211)) (node (node (lf 100615985488019) (lf 14227767363) (lf 100615985488019) (lf 100615985488019)) (lf 1482905) (lf 69825498701915) (lf 3440955)) (node (lf 35736342749213) (lf 12953575601) (lf 57731273498665) (lf 3539301)) (node (lf 8412526040113757855906) (lf 1794243) (lf 17114718383) (lf 15033171975)))) (node (node (node (node (lf 1597587) (lf 10201194520) (lf 1597587) (lf 1597587)) (lf 57727112241161) (lf 14832738445) (lf 974951)) (node (node (lf 927837191354318982) (lf 123157382692916) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622125) (lf 12765570287955625000986) (lf 3490067)) (node (node (lf 87421711769747) (lf 14227767375) (lf 87421711769747) (lf 87421711769747)) (lf 103916399665325) (lf 12987084341976450695200) (lf 3490121)) (node (lf 106113677893777) (lf 117111747322053) (lf 1925227) (lf 3539315))) (node (node (node (lf 13221798021) (lf 109961632350236) (lf 13221798021) (lf 13221798021)) (lf 32438747504683) (lf 12396576851988690042896) (lf 208915800236124)) (node (node (lf 7674638256168252833928) (lf 16912924796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879653521) (lf 53332555767837) (lf 3178785)) (node (node (lf 121506840682637) (lf 125359358771296) (lf 121506840682637) (lf 121506840682637)) (lf 35738356244511) (lf 57731139264581) (lf 3490133)) (node (lf 11476983971) (lf 8486430125394151096454) (lf 13429720636300764741676) (lf 3473791))) (node (node (node (lf 40133852274697) (lf 109962437656616) (lf 40133852274697) (lf 40133852274697)) (lf 11068262641749675245580) (lf 1531274456545771588) (lf 140203706269886)) (node (node (lf 117108525670533) (lf 109964048269376) (lf 117108525670533) (lf 117108525670533)) (lf 12685058197) (lf 139103322218709) (lf 3440941)) (node (lf 6375596055) (lf 140200551833759) (lf 108203214782563847118798918) (lf 3375457)) (node (lf 55528894275589) (lf 8560262142083443769540) (lf 139104127393965) (lf 12483354682))) (node (node (node (lf 9887797121270329483268) (lf 13892943916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3154468903) (lf 1540295950055653398) (lf 3482023)) (node (node (lf 153933775577110) (lf 15301640259) (lf 153933775577110) (lf 153933775577110)) (lf 864791196094234776) (lf 8523604059) (lf 3350935)) (node (lf 18143888220177) (lf 565315) (lf 15638257893) (lf 3457383)) (node (lf 56627600613411) (lf 1679437) (lf 16040730801) (lf 15435874311)))) (node (node (node (node (lf 2483101701) (lf 125354526933016) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929636) (lf 663631) (lf 2072811)) (node (node (lf 3288473609) (lf 139650057355316) (lf 3288473609) (lf 3288473609)) (lf 35737416605713) (lf 1827035) (lf 3375385)) (node (node (lf 120409073885339) (lf 15302516836) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472885) (lf 1013431976714764496) (lf 3244363)) (node (lf 8265006124671624741008) (lf 125908377247941) (lf 7449960547) (lf 3219847))) (node (node (node (lf 188423) (lf 123155772080156) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 14027432081) (lf 16980353213)) (node (node (lf 10109185075051814371347) (lf 13087752250) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 3557187619) (lf 68725718556749) (lf 3211559)) (node (node (lf 8117414157133615939732) (lf 126459138850916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216705583) (lf 13134568226422340206628) (lf 3424599)) (node (lf 29139809902627) (lf 57729259987013) (lf 15906726061) (lf 10201653272))) (node (node (node (lf 79791760605864921497911300) (lf 123156577386536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318390243469) (lf 186923151433796) (lf 70926889394241)) (node (node (lf 7822230220957885309074) (lf 123158187999296) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12282290327) (lf 139103322218653) (lf 3375413)) (node (lf 12819112095) (lf 70922862583857) (lf 108203214782563297027211302) (lf 3490145)) (node (lf 99517413499043) (lf 876611) (lf 69826438291503) (lf 1597575))) (node (node (node (lf 112711552966797) (lf 126455380754476) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 15101272277) (lf 3178761)) (node (node (lf 10805780629) (lf 16912449603) (lf 10805780629) (lf 10805780629)) (lf 1414164371814563866) (lf 140202833862875) (lf 3506497)) (node (lf 53328528777233) (lf 1614019) (lf 15638257865) (lf 3359083)) (node (lf 127004935774371) (lf 6241755205) (lf 130857723101360) (lf 17046683655))))) (node (node (node (node (node (lf 1106053) (lf 98966247473176) (lf 1106053) (lf 1106053)) (lf 6715398561535624495238) (lf 14832771277) (lf 974899)) (node (node (lf 1302673) (lf 105565196386356) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 14564270233) (lf 3326221)) (node (node (lf 1269787) (lf 13893173320) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 1843297) (lf 3227973)) (node (lf 53330676293649) (lf 55531042054213) (lf 15638241449) (lf 3309935))) (node (node (node (lf 11074084997) (lf 94568469331996) (lf 11074084997) (lf 11074084997)) (lf 11342766217) (lf 1695943) (lf 2089147)) (node (node (lf 10805715085) (lf 13423263816) (lf 10805715085) (lf 10805715085)) (lf 11879702701) (lf 68725987057755) (lf 3522841)) (node (node (lf 1279072873855819788) (lf 17046683727) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 139100905971885) (lf 6913040483) (lf 3211601)) (node (lf 2886000675) (lf 8412634141899923931268) (lf 16040943787) (lf 3473789))) (node (node (node (lf 1368199) (lf 94569274638376) (lf 1368199) (lf 1368199)) (lf 129205167038635) (lf 696403) (lf 69826438225983)) (node (node (lf 99516339626131) (lf 123157785346106) (lf 99516339626131) (lf 99516339626131)) (lf 169328347856932) (lf 105181121531399715726917660) (lf 3424553)) (node (node (lf 2214846491) (lf 139654889193596) (lf 2214846491) (lf 2214846491)) (lf 106115691405487) (lf 129757943210180) (lf 3195229)) (node (lf 24741763391493) (lf 12101424440460528091144) (lf 15906676909) (lf 11543085063))) (node (node (node (lf 7379454317793767399558) (lf 98967589650476) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8707709974640019669132) (lf 118761551593620) (lf 3252619)) (node (node (lf 1677910035) (lf 13422362691) (lf 1677910035) (lf 1677910035)) (lf 1499289) (lf 9298167940976811344076) (lf 3522869)) (node (lf 14966841503) (lf 1441222253865320480) (lf 1071984270166769830) (lf 3424613)) (node (lf 125905692565637) (lf 1925325) (lf 16040943791) (lf 1695879)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 15906480325) (lf 1666396739890462770)) (node (node (lf 1433735) (lf 12080242740) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 6241869907) (lf 3260687)) (node (node (lf 32437673615379) (lf 126457259802696) (lf 32437673615379) (lf 32437673615379)) (lf 855787295844155546) (lf 70925010329681) (lf 3408201)) (node (lf 123705863954589) (lf 55531042021381) (lf 1908905) (lf 3391859))) (node (node (node (lf 13221601413) (lf 105563585773596) (lf 13221601413) (lf 13221601413)) (lf 15637749925) (lf 53331750395977) (lf 70926889492573)) (node (node (lf 11879587985) (lf 15033876576) (lf 11879587985) (lf 11879587985)) (lf 12953460909) (lf 68725718605853) (lf 3326235)) (node (node (lf 86322065875085) (lf 126458065109076) (lf 86322065875085) (lf 86322065875085)) (lf 9298023808194401697948) (lf 6913024035) (lf 3391829)) (node (lf 87650737709102135901454371) (lf 6912811079) (lf 68726792429645) (lf 3383707))) (node (node (node (lf 40133852209157) (lf 105564391079976) (lf 40133852209157) (lf 40133852209157)) (lf 1053944579064422562) (lf 679955) (lf 14093884494345342271550)) (node (node (lf 117108525703317) (lf 139650460008506) (lf 117108525703317) (lf 117108525703317)) (lf 169328347856932) (lf 121510733455517) (lf 3195179)) (node (lf 2080595991) (lf 105015911309471) (lf 1062977070777794724) (lf 3244383)) (node (lf 55528088969221) (lf 119310502125765) (lf 139104127590605) (lf 1490951))) (node (node (node (lf 24740957888517) (lf 11543273516) (lf 24740957888517) (lf 24740957888517)) (lf 3288719399) (lf 6375923735) (lf 3350935)) (node (node (lf 819742003734659206) (lf 14228676692) (lf 819742003734659206) (lf 819742003734659206)) (lf 1581225) (lf 8523620447) (lf 3522875)) (node (lf 35736342749209) (lf 12953559217) (lf 57731273269289) (lf 3359079)) (node (lf 8412526037914533249156) (lf 1925315) (lf 140203773452463) (lf 15033491552)))) (node (node (node (node (lf 1597603) (lf 13892780056) (lf 1597603) (lf 1597603)) (lf 26940786647049) (lf 15906480269) (lf 1908953)) (node (node (lf 1187857) (lf 125356405981236) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 14967087323) (lf 3211543)) (node (node (lf 102815008792731) (lf 14228774996) (lf 102815008792731) (lf 102815008792731)) (lf 103916399599773) (lf 12987084341976450596896) (lf 3539273)) (node (lf 123705863938193) (lf 125907840344261) (lf 7449976939) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 10469629980) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 32438613270563) (lf 12396644407632502292496) (lf 208915598770268)) (node (node (lf 1204243) (lf 17047142526) (lf 1204243) (lf 1204243)) (lf 12953460881) (lf 68725987057741) (lf 3359011)) (node (node (lf 121506572181645) (lf 126458870415456) (lf 121506572181645) (lf 121506572181645)) (lf 69823350956091) (lf 59930162520133) (lf 3539285)) (node (lf 93469629776035) (lf 1035941177349128326) (lf 13429788191944845393964) (lf 3506559))) (node (node (node (lf 40134926016521) (lf 11274936360) (lf 40134926016521) (lf 40134926016521)) (lf 11068532859376786292772) (lf 186923151433810) (lf 70927023841377)) (node (node (lf 117110136348821) (lf 12885549120) (lf 117110136348821) (lf 117110136348821)) (lf 12148056213) (lf 123709890928797) (lf 3457325)) (node (lf 6375858207) (lf 9371806279240076607646) (lf 108203214782563847118798886) (lf 3408225)) (node (lf 88255274378863047984037892) (lf 8560226109437932765320) (lf 9298226494919463764140) (lf 12885426183))) (node (node (node (lf 95118293082253) (lf 116559775957036) (lf 95118293082253) (lf 95118293082253)) (lf 4228243499) (lf 1540295949250248726) (lf 3514795)) (node (node (lf 153933305790472) (lf 15302418532) (lf 153933305790472) (lf 153933305790472)) (lf 1531963) (lf 6376087583) (lf 3375425)) (node (lf 35736342732825) (lf 581699) (lf 15638257893) (lf 3506535)) (node (lf 56628003282983) (lf 5436448837) (lf 130857723298000) (lf 15436144742)))) (node (node (node (node (lf 4630585349) (lf 126454038577176) (lf 4630585349) (lf 4630585349)) (lf 10920940888539839889416) (lf 647239) (lf 2072795)) (node (node (lf 5435957257) (lf 12483739706) (lf 5435957257) (lf 5435957257)) (lf 35737416572945) (lf 14967070875) (lf 3408153)) (node (node (lf 981886983952621714) (lf 15435874383) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557073053) (lf 1013431976714764448) (lf 3260747)) (node (lf 1335331) (lf 117111747289221) (lf 7449960491) (lf 3375485))) (node (node (node (lf 319495) (lf 125354795368476) (lf 319495) (lf 319495)) (lf 10994736881380318609451) (lf 15101206729) (lf 139104060407996)) (node (node (lf 10134659219) (lf 109963645616186) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 51132995575837) (lf 3227943)) (node (node (lf 8117414157133615939724) (lf 138553766936676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216705567) (lf 13134550210374361710628) (lf 3473751)) (node (lf 55528088969251) (lf 40136939708425) (lf 139104127639781) (lf 10469212167))) (node (node (node (lf 110512261111941) (lf 125355600674856) (lf 110512261111941) (lf 110512261111941)) (lf 6936768500368374268044) (lf 119311307415701) (lf 3162371)) (node (node (lf 7822230218758660702340) (lf 125357211287616) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 104465886920854) (lf 139103053717709) (lf 3391797)) (node (lf 14966595743) (lf 70922862583841) (lf 131407143297191) (lf 3514795)) (node (lf 125905692565667) (lf 12175328519692063703106) (lf 13503516619794991923246) (lf 13422362631))) (node (node (node (lf 918828891648401540) (lf 138550008840236) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819243183) (lf 14564368585) (lf 3293449)) (node (node (lf 10268876937) (lf 16913031292) (lf 10268876937) (lf 10268876937)) (lf 1414162721943142426) (lf 123710025195679) (lf 3522881)) (node (lf 53330676293661) (lf 1630403) (lf 15638257865) (lf 3309933)) (node (lf 127005875314855) (lf 7315497029) (lf 130857454665904) (lf 17046757502))))) (node (node (node (node (node (lf 1204357) (lf 12215058456) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 15906513101) (lf 811091)) (node (node (lf 1433745) (lf 12080144436) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 1008925627771322520) (lf 3162383)) (node (node (lf 32437673631771) (lf 116561655005256) (lf 32437673631771) (lf 32437673631771)) (lf 12819325099) (lf 53332690051153) (lf 3342661)) (node (lf 87046200935750735069642768) (lf 46734143692805) (lf 15638241481) (lf 3342703))) (node (node (node (lf 13221568645) (lf 98966515908636) (lf 13221568645) (lf 13221568645)) (lf 15637749927) (lf 1827023) (lf 1925307)) (node (node (lf 14026940557) (lf 1491023) (lf 14026940557) (lf 14026940557)) (lf 11879702697) (lf 53332555816989) (lf 3195163)) (node (node (lf 88521223397525) (lf 17047347326) (lf 88521223397525) (lf 88521223397525)) (lf 139100905971869) (lf 7181475939) (lf 3244369)) (node (lf 3422871587) (lf 8412670170696942895236) (lf 1941613) (lf 3506557))) (node (node (node (lf 1630343) (lf 98967321215016) (lf 1630343) (lf 1630343)) (lf 102816082649251) (lf 6107603027) (lf 14093889002893308969054)) (node (node (lf 117108525670547) (lf 125356808634426) (lf 117108525670547) (lf 117108525670547)) (lf 169328347856932) (lf 123709890978005) (lf 3457321)) (node (lf 2214846487) (lf 106115691405471) (lf 129757943210148) (lf 3244381)) (node (lf 55528357437477) (lf 12101532526851584983048) (lf 16980484301) (lf 11543830572))) (node (node (node (lf 1155085) (lf 12215222316) (lf 1155085) (lf 1155085)) (lf 8707709976289488437388) (lf 120960574849172) (lf 3285391)) (node (node (lf 2080579607) (lf 13423370312) (lf 2080579607) (lf 2080579607)) (lf 1581237) (lf 1826911) (lf 3359035)) (node (lf 8191210140627843104918) (lf 11806492703664705503264) (lf 1908841) (lf 3457381)) (node (lf 125906229436549) (lf 1794255) (lf 17114718439) (lf 14227767303)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 26940786663433) (lf 13758931085) (lf 8523800679)) (node (node (lf 1433759) (lf 13893009460) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 6241869851) (lf 3293455)) (node (node (lf 10404368998033204142098) (lf 138551887888456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187757) (lf 70925010313249) (lf 3424585)) (node (lf 106113677893785) (lf 97926681079912863791333380) (lf 15638012073) (lf 3424627))) (node (node (node (lf 11074183301) (lf 10469531676) (lf 11074183301) (lf 11074183301)) (lf 11879653513) (lf 44535388905489) (lf 1711438235534458972)) (node (node (lf 14027071633) (lf 15302312036) (lf 14027071633) (lf 14027071633)) (lf 11879686289) (lf 53332555767885) (lf 3391773)) (node (node (lf 103914654638229) (lf 138552693194836) (lf 103914654638229) (lf 103914654638229)) (lf 1564735) (lf 7181459491) (lf 3424597)) (node (lf 11208532131) (lf 98531217785703672605851654) (lf 68726792429613) (lf 3408255))) (node (node (node (lf 40134925950981) (lf 11274838056) (lf 40134925950981) (lf 40134925950981)) (lf 1417261) (lf 1744981) (lf 17114718431)) (node (node (lf 117108257235077) (lf 12885450816) (lf 117108257235077) (lf 117108257235077)) (lf 20669964324) (lf 139103053766813) (lf 3244331)) (node (lf 4228112411) (lf 140200551866551) (lf 1892455) (lf 3318163)) (node (lf 29140078338053) (lf 119311039013063) (lf 139104127590573) (lf 1491079))) (node (node (node (lf 42334217805837) (lf 13087637548) (lf 42334217805837) (lf 42334217805837)) (lf 4228259887) (lf 1540295950055653446) (lf 3416479)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (lf 1581209) (lf 6510338079) (lf 3211583)) (node (lf 53328528793625) (lf 12953559201) (lf 57731139051561) (lf 3408231)) (node (lf 8412526040113757855876) (lf 1925339) (lf 9372022478413690945710) (lf 15301640199)))) (node (node (node (node (lf 873787397950718084) (lf 116558433779736) (lf 873787397950718084) (lf 873787397950718084)) (lf 57727649128457) (lf 8707854109071898083468) (lf 1900760)) (node (node (lf 5435957261) (lf 126455917625396) (lf 5435957261) (lf 5435957261)) (lf 35737416605737) (lf 1810651) (lf 3227927)) (node (node (lf 120407194837147) (lf 15033172047) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021037) (lf 12987084341976316379168) (lf 3162443)) (node (lf 123708011454621) (lf 125908377215173) (lf 7315742819) (lf 3449251))) (node (node (node (lf 1105927) (lf 13892812828) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 14027432137) (lf 1711438235534458972)) (node (node (lf 1812127763) (lf 105565599039546) (lf 1812127763) (lf 1812127763)) (lf 7084346957107568115856) (lf 53332555702301) (lf 3457315)) (node (node (lf 6936696433977169445004) (lf 138553498501216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823350956079) (lf 59930162274341) (lf 3359063)) (node (lf 1351717) (lf 1646665) (lf 15906726117) (lf 3539327))) (node (node (node (lf 40134926082057) (lf 13892911144) (lf 40134926082057) (lf 40134926082057)) (lf 11068532859376786243596) (lf 186922681647172) (lf 70927023841345)) (node (node (lf 117110136283269) (lf 13893107776) (lf 117110136283269) (lf 117110136283269)) (lf 103366241058964) (lf 139103322218701) (lf 3309873)) (node (lf 10805829787) (lf 1581121) (lf 108203214755541699262988326) (lf 3440993)) (node (lf 95119098552483) (lf 8560262142083443769480) (lf 1957999) (lf 12886007872))) (node (node (node (lf 112710479126669) (lf 123156845821996) (lf 112710479126669) (lf 112710479126669)) (lf 7449468971) (lf 1540295950055555094) (lf 3547567)) (node (node (lf 1261025489527685128) (lf 15435874371) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1414164371814629418) (lf 8523603999) (lf 3408193)) (node (lf 53328528777241) (lf 680003) (lf 128108608659625) (lf 3539303)) (node (lf 10846892702916925472774) (lf 6241787981) (lf 130857723297968) (lf 16912449543)))) (node (node (node (node (lf 4630618117) (lf 138548666662936) (lf 4630618117) (lf 4630618117)) (lf 10920940892388331929608) (lf 778319) (lf 2072763)) (node (node (lf 3288604689) (lf 12886392896) (lf 3288604689) (lf 3288604689)) (lf 11215841098488869093392) (lf 1794203) (lf 3424537)) (node (node (lf 1286173) (lf 15436734566) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 1013431976714698912) (lf 3293515)) (node (lf 2617548835) (lf 125907840311429) (lf 13355938164705535475754) (lf 3391869))) (node (node (node (lf 581639) (lf 126454307012636) (lf 581639) (lf 581639)) (lf 102816082665643) (lf 14027399313) (lf 2089087)) (node (node (lf 10403094675) (lf 12482895930) (lf 10403094675) (lf 10403094675)) (lf 3959840803) (lf 68725718556701) (lf 3309863)) (node (node (lf 8117414155484147122316) (lf 139653278580836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11732696719620923834398) (lf 13134568224772871192612) (lf 3490135)) (node (lf 29140078338083) (lf 44535120453641) (lf 139104127639725) (lf 10470088732))) (node (node (node (lf 110511187435657) (lf 126455112319016) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486564) (lf 121510330671253) (lf 3187075)) (node (node (lf 7822230220957885309060) (lf 126456722931776) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1499317) (lf 121510330736797) (lf 3424565)) (node (lf 10671579287) (lf 70922862469153) (lf 130857454854342) (lf 3539297)) (node (lf 125905424130181) (lf 1695949) (lf 13503584176538449985582) (lf 13422878792))) (node (node (node (lf 385041) (lf 139649520484396) (lf 385041) (lf 385041)) (lf 16040468655) (lf 14564368537) (lf 3178765)) (node (node (lf 14563877013) (lf 17046683715) (lf 14563877013) (lf 14563877013)) (lf 12819341499) (lf 140202833862815) (lf 3547567)) (node (lf 35736342700049) (lf 1613893) (lf 15638257833) (lf 3211631)) (node (lf 127005338427555) (lf 5167947789) (lf 129757943038128) (lf 85772107743256))))) (node (node (node (node (node (lf 1335429) (lf 102264782405656) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 14027432077) (lf 811059)) (node (node (lf 1695889) (lf 13087703092) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 1794139) (lf 3211535)) (node (node (lf 32437539397651) (lf 123158724870216) (lf 32437539397651) (lf 32437539397651)) (lf 12819325083) (lf 70925010329693) (lf 3227975)) (node (lf 87046201075363972919820304) (lf 55530236715013) (lf 15638241449) (lf 3482023))) (node (node (node (lf 10000375941) (lf 12215091228) (lf 10000375941) (lf 10000375941)) (lf 11879653541) (lf 1958095) (lf 1794235)) (node (node (lf 10805715081) (lf 1695926) (lf 10805715081) (lf 10805715081)) (lf 12953460911) (lf 68725718605909) (lf 3244315)) (node (node (lf 88521223397517) (lf 123159530176596) (lf 88521223397517) (lf 88521223397517)) (lf 139100905906333) (lf 6778806307) (lf 3342673)) (node (lf 6644097059) (lf 8412670172895966150788) (lf 68726792478821) (lf 3539325))) (node (node (node (lf 1122313) (lf 12215189544) (lf 1122313) (lf 1122313)) (lf 129205167055019) (lf 5704933395) (lf 14093889002893308969022)) (node (node (lf 117110136283283) (lf 126456320278586) (lf 117110136283283) (lf 117110136283283)) (lf 20669964338) (lf 123709890977949) (lf 3506473)) (node (lf 4228128799) (lf 140200686117039) (lf 127558718357668) (lf 3277149)) (node (lf 29139809902597) (lf 12101532530700077023240) (lf 16980484269) (lf 12080021511))) (node (node (node (lf 24740957921293) (lf 102266124582956) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 990910679573102740) (lf 3293443)) (node (node (lf 10256524826167014998022) (lf 1695811) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1482921) (lf 6510338139) (lf 3391803)) (node (lf 1318945) (lf 1441222253865205792) (lf 57731273498697) (lf 3506533)) (node (lf 6641602578041397330052) (lf 1925327) (lf 16040911023) (lf 14228185172)))) (node (node (node (node (lf 1335443) (lf 109961363914776) (lf 1335443) (lf 1335443)) (lf 57727649128487) (lf 15906611405) (lf 1040503)) (node (node (lf 1695919) (lf 116560312827956) (lf 1695919) (lf 1695919)) (lf 26941189365801) (lf 6376087579) (lf 3326223)) (node (node (lf 10404369013426501148690) (lf 139651399532616) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557187741) (lf 12987084341976450695248) (lf 3457353)) (node (lf 123705863938201) (lf 97926681115943859833552900) (lf 15638012073) (lf 3473779))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (lf 1400875) (lf 53331750363153) (lf 208915800236140)) (node (node (lf 14027202705) (lf 15436529766) (lf 14027202705) (lf 14027202705)) (lf 12953460905) (lf 68725987057749) (lf 3522845)) (node (node (lf 121506840682645) (lf 139652204838996) (lf 121506840682645) (lf 121506840682645)) (lf 35738356244527) (lf 1876069) (lf 3473749)) (node (lf 11476967587) (lf 927851487757353094) (lf 68726792233005) (lf 3441023))) (node (node (node (lf 22541666230281) (lf 13087604776) (lf 22541666230281) (lf 22541666230281)) (lf 59926672416805) (lf 51132995625029) (lf 17114718399)) (node (node (lf 99516339626117) (lf 13087801408) (lf 99516339626117) (lf 99516339626117)) (lf 12685058213) (lf 123709890928845) (lf 3391789)) (node (lf 4228112407) (lf 140200551833775) (lf 57731273482279) (lf 3342687)) (node (lf 55528894341157) (lf 128107132035269) (lf 130307497500845) (lf 12482723847))) (node (node (node (lf 9887797112474236461060) (lf 109962706092076) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449485359) (lf 1540282755110715414) (lf 3449251)) (node (node (lf 18143619768329) (lf 15033983072) (lf 18143619768329) (lf 18143619768329)) (lf 1384601) (lf 69825498701855) (lf 3277119)) (node (lf 53330676293663) (lf 869299194305052832) (lf 1621353597059760200) (lf 3424615)) (node (lf 1368103) (lf 1053962173398220994) (lf 16040960177) (lf 15301927012)))) (node (node (node (node (lf 1089541) (lf 123155503644696) (lf 1089541) (lf 1089541)) (lf 10920688686960707141640) (lf 1695823) (lf 2089213)) (node (node (lf 2214731785) (lf 138550545711156) (lf 2214731785) (lf 2214731785)) (lf 26941055115281) (lf 14832853147) (lf 3277079)) (node (node (lf 102814874558611) (lf 15301640271) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021021) (lf 123710025212121) (lf 3195211)) (node (lf 7084274890716363292816) (lf 117111478853765) (lf 7315742763) (lf 3187075))) (node (node (node (lf 73735) (lf 116558702215196) (lf 73735) (lf 73735)) (lf 58827831861283) (lf 15101206733) (lf 16980484285)) (node (node (lf 5570256915) (lf 12482797626) (lf 5570256915) (lf 5570256915)) (lf 3959857203) (lf 68725987057693) (lf 3178789)) (node (node (lf 8117288054694580748428) (lf 139653010145376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823350956063) (lf 13134568226422340206660) (lf 3408215)) (node (lf 24741763391523) (lf 44535120453701) (lf 16980484331) (lf 10200743943))) (node (node (node (lf 79790579942186610048679940) (lf 116559507521576) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 103915728511141) (lf 1531274456545771588) (lf 70927023611969)) (node (node (lf 6641530511650192507012) (lf 116561118134336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819292327) (lf 123709890863261) (lf 3195187)) (node (lf 10805829783) (lf 35738356162593) (lf 108203214782563847118569510) (lf 3473761)) (node (lf 125905424130211) (lf 8560262142083443753096) (lf 69826438324327) (lf 1105987))) (node (node (node (lf 95118293049477) (lf 125355869110316) (lf 95118293049477) (lf 95118293049477)) (lf 7449468967) (lf 123709622493385) (lf 3383707)) (node (node (lf 153933775577096) (lf 15436636262) (lf 153933775577096) (lf 153933775577096)) (lf 1414164371814629402) (lf 105785658228184424664121374) (lf 3440961)) (node (lf 35736342732817) (lf 811075) (lf 1908967) (lf 3228009)) (node (lf 10847144907794593103878) (lf 7315529805) (lf 1071986469257216176) (lf 16912539772)))) (node (node (node (node (lf 4630814725) (lf 139648178307096) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331913224) (lf 909391) (lf 2089195)) (node (node (lf 5436088337) (lf 1491011) (lf 5436088337) (lf 5436088337)) (lf 11215908654132681342992) (lf 1810525) (lf 3473689)) (node (node (lf 1279072873855819802) (lf 16912449615) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 139101174472861) (lf 1013431976446263456) (lf 3342667)) (node (lf 2885984291) (lf 125908377182341) (lf 16040960235) (lf 3416479))) (node (node (node (lf 1122439) (lf 138548935098396) (lf 1122439) (lf 1122439)) (lf 129204361732267) (lf 15101206673) (lf 70927023726687)) (node (node (lf 10403111059) (lf 13893058618) (lf 10403111059) (lf 10403111059)) (lf 11289668610479358230546) (lf 68725718491165) (lf 3375401)) (node (node (lf 8117414157133615890572) (lf 138553901154406) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11732696719070832476190) (lf 13134568226422339960868) (lf 3539287)) (node (lf 55528894275619) (lf 57729259970569) (lf 16980484325) (lf 11274616839))) (node (node (node (lf 6198790635083801870468) (lf 138549740404776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707655931444491223180) (lf 120960776315076) (lf 3195139)) (node (node (lf 1237015) (lf 138551351017536) (lf 1237015) (lf 1237015)) (lf 1581239) (lf 139103053717661) (lf 3473717)) (node (lf 12819095707) (lf 1441187619047604256) (lf 130857454854310) (lf 3375461)) (node (lf 99517413499013) (lf 1679555) (lf 16040943847) (lf 1695751))) (node (node (node (lf 9961593105864873607174) (lf 12215287860) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 15101272265) (lf 3195149)) (node (node (lf 10805780617) (lf 17047249022) (lf 10805780617) (lf 10805780617)) (lf 12685107371) (lf 1008928926708908190) (lf 3178821)) (node (lf 53328528744465) (lf 46734412161093) (lf 1908965) (lf 3244399)) (node (lf 127005875298467) (lf 7315628109) (lf 974947) (lf 92369177608216))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186c350845f14a6100428c815b0a011a8630b8319126e0db423c892e8ceb19d435143198c2e0c6452d88608d0f1a1c03f43198c2e249447f89fb0b8a269430b8a3f103e29541b6892f11fe24944fd861d1196276c35083910732243c18c893c8d43185c47f892506da24bc4ed8a3f103e295430c895d0c3a232c22f846508f6243c02a86a086330154161889906320c9419188e1108221f414a8a37038a1bbc10f42c3856e072416189e1934203da350c2d101ee226435082b713c20b1a4d2c61706da24bc47f892513f6159430a847b121e296c430856d134a24f252dc61714b30b844594a5786fa0f1252ac61711660b7c30b88ff124a27ec1b6892f0c3225740b388b305c6207c4708181126e11e4529c5210802117a528c57b0c29098e03c82628ce319c43624a49886201fc39087970d09290e21a85fc87270e4c2c28542947325ac10f46c38f2a1b0a518c1e105a928ae2b8854492d725ac361494792d61c3238cc71907b51cc60b983628ddf1b143c3869e86db185c1b6867385ba22ca336c99f0e55156e291853686db185c47f892513f617141b643d3830203c21b6c61706da238430c861d119623fc49289fb113228c449e8a2b1082251c31d832710fa0f4c30a8a5110fa0f4c521861487a7073c15b82c70dc219cc39886df0ce21d9436d866d0dea1a6c524893714a60f4c51c890e87a724943fd88ff0906207c0c0844301e203dc22a80df008e0df445982e110c20a541af832d05b610d42f986ef0ab60f4a529c565149a0e0c528c589121d293629d860508a928ae30b861d11962264518893d056e0b1c37086730e62293c49b8a2b0c2a27f44878a43856e0b1c36f86710eca290c2c5886094870e0c2b281c90a76148c2bb894086db185c30e88cb11320adc16386e10eb61cc41b6849f12ad0db630b86190c3a232c47f892513f622645218841056e0b1c370875b0e6218ec1b68a4d126e293e2588956949b28ac525c4370a4128ae309847f1456243a524c47f121e291e1c189d8948b0e0c22c4a43928e290618f863a947f185c51dc2e3116528c630b88ff124a226430e88cb056e28c41628a3b13f528f620085fc947715fc2a18a390726243a51cc6e10ce61cc45154a3782ea28ba515ca2b13b128d623f8a338b0a1852518c1b5137d28be02a80f6945b0c7431d4a2b86fa0e0c2a1893c9453174431d47478732152238dc1c3043d19963a383db0cca1c6a513c07904c928963ad86a0944725ac34e466f8dba19bc3d0863294430adc4ca4a1f8aca14dc29f8523039e072443c857d1085287630189b086930d2420489fa936f13f450b47358cb206044db862e8ddf0ecc1e941ed8f561cd20f4c1e9000e07b219fc07f067e1a2c3c086ee943707741cf85469433177c2ae47a98f521eac36c42a5854a024250bc2b3054e024238ac0ab04fa024232ec65d0e2a0f6a50ac5230a71284e15b82cb859628464c1862e941f1e543d043498c7616dc2e283488b33164c2cc8536941b110c238409b878a026c1e04a0b858e28263048454940f25941624a058f421cb63ca872c88af1114253845694071c5c1ed4a018cda1cac22a46778b7e236a1a2c6770dca0bda1a1c343068927fe275864893fb162430a49fb8c320d2630d83ee868f0d1c1a4809093f3267422a49f793a20d9a4fac1d905a91ab63cf86ac93e70d9c4f8c9d1059927be2df8544832f1464290815b032d27b62e6880093d716b431749e992de15524f3c7530a2527963c387a2872b0e542a349e392ca14ea4f0c6730dc10d161a2809084f71d943c3872e82b309ec0ac809093bf19c436f46af8cea1aba369c7870da51d863cf876093bb19bc3aa49db8c7618644ae49d988861152352c7990d491b3e3cf86ce93af1b743ca86d093ab0d7c4e9c2c313a3253c37a46cb8f321b2a475c8eb0029273e21d83d4939b1f9c4898090939710ec29047638f2a1d8a4e4c8b90fa200524d8c9b106c1271e2b98614938b26b43a849c380fe0f6c34387990e2d27062bb8614937f15fc2a249bd89a611824ddc479137315fc30a49b792ea0d9a37cc6f90eb31d6c3ac49b58a221e763ce879f0ea526ce37a83669363191c4d1c9a30f511dbe3ca876e935f161c2a249ad8f561ea24d5c76f0f2a1eba4d4c4eb0a21269e3d787950e7126962df83990a85268e3d586f28dc719d437149a18db6267e3cf869a8f13182c31887890f561e6a4cec9810dc1266e25e863093330b8c45149978f12182a33cc1b50a89016603f80590d0a1e5c33c468f81a60b52335c07f0cd61a3a4cac1c10589264e03980b09323073c16249898afe26224c7c37d08a926362e181e10a89262e32c89849313170c2a24987856e0724162498583020d8a4c1c9510f412606339873092ff19b4395895692fb0adc163497b84ca09840d7824a92f306044bbc3630c6225d637a89738f3e1e724b8c43f0a3925be3af876b8f561daa4b6c2dd114525ae3ca86f692d3000403f865f0f321a1a4b3c6f506bd198e00086618cc619824b2c6df12c71e1c3b2496192b60b1a4afc2b705891bee33a86fa92bb132426d83ee92b71b844acc6730e62255e221845292ab1e7c395495380020f6c33087930e31254633786dc929f1e7c36d494d86260c0c130494b8c3e18841f749498326062c04843eb87d600524a3c4cd09c20fba4a2c39508bd) (q (ReplayFast.packedGroup 6 0x29e622182b712be1b644a789ad0dea29e440d86110a46265a53cc2b70aee2afc53c83610b8e0a342fa83190baa183c3234abf86660db24f6c4430afe16fc4f6854312be0df44fc49a78c8a269c23649ed836a07044f68544957b0e0c29d4abb894212b438f4ab9900a0b7440149ff88521472383c60f13fd0eb6333870707592ade2918554956b15b41c18a4c9567170c2bf85f495631c343d748ef801223ba47fc4e909de270a14bc04f02fe03da033c29700ce0952472c8ff11c91d060048740955f171c5164aad80221d6a555c7a90c8d2aa6446863b0b6e171430d8aa7802600440048778954b004c00880090f0d29f636487128f27186c31d85d10b7a235447f80130f2523ce45f88f294f3200447d86f5129e2652351c5230d45294e35a869e91e723fc4794a03864e26924e4c6b5078926962e3863a91ff18ec30c861b0ba200223a0c01100261d02373c29506c20bdc37386f491f70a541b048f7802600443c648f38c76186430d85d111df004c00889c891d7004c008877091cb18ec30c861b0ba21e660098798919f0b9444e48a1852a05cc1b386f50dee255434e80f700aa228c23f8a4f1155221e0e28a1490db05cc1b386f70d3a03dc02a89fd1145213e2b9882f8a8e1514406c40b00bd1fce51180f682bb270440d40eb838a087a05fc15d017e03aa3f3c66b0e9d1f8e31280128fb3125426e862500211f1615c82bb0cc51ef62068464861b103c20584648553044c1a5830a85430c3415082a90f551ee629289968f570d0c048811306151e7e41081c910751e6600887908f2f196c33186b70e3216ac0e9479584c2096c2dc85c3002600240f5479380221e1a00ac7eb00291e3e3fb878e8f1b1ee43c6478b8f9a1e2a3c3c7d50f0d1de63e487788f231f9c47547778fe61dda3b8c7bd0ee11d6e3f7875a8e9b1fec3a647438f821d0a3a0c7c50e811bc63ee86f087df1f8c1f7437b88460dea1d7c423075d0ec621183b0875b106c1b983ac87df1f641f7401380260fba004c00907dd004600883ee802b23bc00a478f91f600523c6c80d00291e2e45080148f0f233c00a4779910e00523bbc8f700291dc641780148eb723cc00a474d91fe00523a1c84f00291d0643680148de3239400a43e987d200521efc3df00290de61bc80148cd31bc433446ab8de21aaa341c6f10d050f6e3a683da80ff1d3403f40018e9a000233dc74d0cf51cf63c987768d771e4c35d46958f261a52383c7930e0d0afe3cc82be8e3b1e64501465f8f32197a380c7990e851bf63cc87008cff1e6433f46858f2e1a12364c6fd0d911a463ca86908e1b1e54386468d8f3e1a32373c79f0dcd02e63ad80b88e231d6c39e470f8eb61c42344c7870d111b5e3c387708d6b1e1c387459d8f561672248c7ab092106ae3d581aa8c171e3c30546b38f22182a348c78d0c151a363c5860a8b3b1de42ce44918e8212421edc71d07b50afe36b82be83571acc0d546898d6a06aa05cc691017101fe346807e8d0b1a1403f46678d1201fa000c667000119a633480008e2f29e453e4715883e1c5a2eec37713490d261bc834880b300dc02c45db899e294a0fbc03b03ed07d601d81f481cf00e40734501883e1772218c41908610e361b8838c89ff107c2ed44f7883a13da1c7c371071d015e01b8056875b00f41d64433883210ca1d0c4270e29017e1bc83a0807f00fc02f4063807e018a220c421088103ae02080ea840b010c10242038086080a1d1c37907450e961bc83a4884b109428043b3884a13fa1bdc37b07650ebe1bd83ae8bdb109c2f643b186f60ec2030c03f00c129c61418a708d171a2c03f4a75897a29d2551c2bb0572071c331465f8cbe000236ec6dd0b4a1e543d0862e8dd71bf43754aa185ee0b1436c86e58f561b920acc0ab02b1265e3d58996953f0ab415180908d4f0434330c0010cc21a9a38bc3db0bb61c5c3cc877c8ecb1d941634411881e10441304a9d8082010c16d4a9b8dde18c24a5c8bf12952a663ff81c910312a5e201840f0bf12a561be899e95270acc21f85f8952313d427889c28d631ac403f43b78a1e0edc23646b18d0a1e5c35847818baa17d21a9c08501060d4a345c7810d15264e155819113252a3e0e48876951b230c27588ca932710f44c94a858b9217e253eca7d15090e9e1bc83a6951715e42f285fa951317842dc85f8950f16942a54a858bf617f4207859f07dd2a0e204840307a12a06187882694ff073c0e0885a94fb0de41bd83d094f70d3c1a8809094f3109c21085fa94ef110c2394a75941e0b1a4a5c7d1012122e631188b91295283e36e8a0f0c6129ce1be83d694e3168c12441d583aa090412d4a6f8892139c2364a6d8ca6192232dc7970cb60002381c7930e0529ae2f2855c93bb07b438447398a22277439c4a698ed61afa533c2c7133a114a532c4b70c611c7e38f83da86230c4416a46db895e1b6a4cfc5c30a951b6e07b899f0db5298e2c48a6188fe185252fc1ef05b5297607a8a2306cd296e07b8a5593420b1a51fc42f078d27ee3958a050c612796303863313bf1a8429c49db88860e0c22a827b0a6d2696294852b12a51cae25784528ab70e0c2ad46db8db61cac4aec2c90ecb182422946c593be1b12377ca0508a51a8e1d585548d4327943b2469d8f2a1a7218cc61711fe24941b6892f063224dc30c895d13f6) (ReplayFast.packedGroup 6 0x212402c879985ba211202cc2df1096215c3ff805910a225f43708981088611541be838310b615fc3c9c5bf0a851d0e2818484841b002400980110e8501664be894f0dea1b844c08a25056e214c1da85890c2a11fc42c844303020f4c22a89f714b60d8c072801b01320cbc02c406780ce22c4496881d11920834380c2dd112d083648f88f90fea0b7c46f897d0db21b8436f894f0dca28944c0867112c61bd4106890d00aa28bc3a080f3030205ac0be8173127615fc22180e308aa114c1be837f070a1c0414a887b0ecf170c2a14701856e0d8419786870e02197c26181b9091a085c0d182fa841b162430a83b512fa1b844c08a250dbe0adc48f88f90fea11fc49a84430302083c1e9829708aa114c4fb80f701ca038c25682930092083410986870dfa197c38e838d0a4e1a2611b86888e83072455a47318dea0d82250c6bb03ed083e22284a108a501b610c81ef0abd019e03388a905ba01b416f88d680db230444782b7102a01b4494820f0392274a107c20f10e623ec19983188dcf00243cc420f92262394193883706320ccc398406d86aa230444782b7122615fc2df863b0c32186c18c85450a860ccc018806d10e60ca40f386e7001e004c08180db081a04da036c0311226095c0ed85fd0f221004008406793da21b43a0879300ce01b4107857f0ee1083e2b2820f0b1215fc2bb88bb118a231c1c4c3830a460b0e29d87690ece1b8c4c08a090591083e2c482b7058e1b8436f857f12c626045278ab501730b7c456406d916a21a451081c10b1215fc37086df11a22be446d40678f260b0457981c1059a1b6437086df0dca26043698963147a083c16f889f0f96229444d88ad15a22ad418f8aa5104e2bf403685a500ce01ac16185390a7e149429383890e320e2c15b86630172041c17d42c38ad2085445789c108fe0b0c0ba88aa80db0b7c5688619145a0dac521406b83820b3436f86d30dc2019c12a825300da01ac05c4afd888a12a4229420f83820b3436f89630da61b844c08a250dc61f4c46688d3116a236c15b8ab50c2a2a9423f88d9052e110c560845508a60e2c1c484a115fa1974147820f0a72149429387190e3e198c33580e302da03c2107c28f052e0adc0e08215041e14c416180f302da038c333866304661a2257ec5330632183c359465d84aa094c03782350cba19f251ecafd05be2b442df86190a8628b41b58a3c95fb16fc31d83290c32186c2a28543145a00c4206840103ce17cc2fe800f04fa0ad406d8083023604da3c9c7930afe2abc45a88db056e07242c482c911a21b8436f8af99302258c55a4af783de037c16d40e185be22d205cc2b7046608c411a87190e3e198c3358447020e038405c4af390d22bae16f8864954b2344527c2df114528b630d8ac505be20d646a8aa48f2720d43c98327063a22d446d882b056e072430a82c70dc21b7c4c08963156a234423f8a4f11b11e4e31d87930b7a174430d82df158920d62e68a2d116a150c15b837d15f20b1a3a0c741106a15fc3b882cd0dc21b7c4c0896315d60a5443b8589156a21ba575c57f0ee20b344a786f50dbe19c42b2821f06c201541b6833315cb162445d48358afe20d418c88eb118a16240e48adf91762afe16689a1145d23ae4be833315d520d62b281730b8e18ec193883b0f3e162416688310dc21b7c1c1898112c629323a0c74115ca0a3414a883510ce1dc443b897d0db21b8436f8615135a26044b18ab510de11fc56f8874906b1d0441a88eb117e23142e381c90bfa0b3430c861b0dc223bc5128435145e22ea475c97d129e1bd455f8362906b05cc2e3863b064e186430d8ac7106a17f421b800911d52b963a08af303022bdc46288c30392185423f82cd11761b7c02a856d151f19c410f477183822a3a3a0cae5051a0a543a085cd0c32186c2a28543036a0b344a786f50ee222fc51e88ee8e8321c42df85fd0c32186c2a184010e811dc62e6863b064e186430d83190a8a0ccc0f181db06c61cc43b88ac7106a004457dc4370bf92b96572817315ee20a42df88f310ce150c0e0837d059a2be622189f895ef25f44a786f5157e0d8257ac039006e03ca579c9f7118a07244f94af18d8a087a479c32711e52bbe071866295db115400e83fd00dd2b964fb8ae50b9a19e44f949f793ee25f2575c9d106c52ba61d48ae78baa1572572c86715c707044f948cf866a0cdc333486d93da21b4440887f119e0b7c4414ae187560f12467c443119e15942c4857f0aee2224449889500aa0e0c1d58ad9878a26c6500870a841308241b348cf8c2a233c44989b110c60a540e28ad908fe22440c083670de626b456fcacd06d92b7629185690a712b6e218865d0e412b66221888900aa15b41c1821f14021b024d8caa9064e209418c817306660d8c37986f7135a1a745668a2f112211fc44448cf8b7e186430d83190a862a9c3078333080217cc2fe85d5051a26c2450c4b1114228da436c86d05ba233a56bc3c515ab14ec569c7610e1521b64f682dd10d9228634d8955148921b65688323064a21944138295114221b2568c63b159f16dc2e2861b1589233e467887e959b0ccc3834aa7911a2a9a565c1c50a712b2606f80f2958f06040b98838958b229c009800900221e2a561c1ed0d312b06258845294f30f2c2a149ed900e201455c89ed10322a6453c82df1011))) (q (ReplayFast.packedGroup 6 0x230c32b863d11360b744408849172e201c0c088bf0a9a186c30c88ef0b8a037431c88c50392148c2b48add0b1222ec02a8a39052a219c47989a110512b762e2854d110e22d407c88c30cae18f44248b97100e06042018429086a22ec02a8a39051a17d42ea8b6a8c7315fc2a18401080717f42f9827d0bd9037645f861b0c3223bc2e2863908060374462857f0691037644388b501f2230c5cb88070302072406e89f311760a342c485fc9143072456e40dd972e201c07c88c316ee037446088a110512e764d68706971716245c54b9b8ac206b41014b998062017a105c5670a46082a52aca5501e12e561d58550971f27441634b8d88f629425c5c4830c292e164aa845296ef22fc5bb85b70b8a186c47749a1859a268451b420b8e6e1cec3b086b50dae14ec1e2820b0aa92df62a8876f0f5e2d4a06ec8bf0c7613342708b8481b3036400280dc943f110c229846d12aa1cda2e6c1b5038228ac2e6886681f303e4443c2df113504b62e2863a81f304b407c88c10af711e430a40f9825a185423f88bb11360b8416e8849110203e446285418ada0b0e1c1867e81f316fc07c422b84f61142096c0f90b7e04b20cbc1c1059904b607c85c7025a230446280f90b4a219c0cb87690dc62df40e782cc832f219c2b28197070622ec2c7857b1092221c463419790ce159429f8a1f038a22041738848825b134407c8613117e186c30c845f081623ba07cc8bf0a822e2c16188c108f2134430d861908c2117c30a88ef05a20e6c20684010bb603e4096819701ae0ca404280ab001e092c12f822b03d50b0e2a088c5116a2e3c1618b7d96fa2202161cb8d172a148c2b281c90b1222ec1c182c2972f0b8c44d415b8a32056c2124b958b1621225c7c8c517162e3c53088ba972705cc229866d01e12e3e5c78b87100d2e464cb86d8971f0e0c2218b9110522764399867516962e3a5c8c325064e220443381cf17112e362bb88c6971722fc31d861b0c32135447742cf836a0b3c5c545418a822e344604b8f909216ee170889a8a8311e426885bb0a82117a5c6c57f0a8a150c0da837d08862df45c5c881171327e41664b87890218525c2c61911dd2dde31d861916ed2e0e2388ac301e116ee45f861b0c3216ec3a388ee96ef22fc2648b76869316fc1a4854297031c443b94b7f8afe23125bec2dd11352dee37b835e8eaf1ad43ab45cb8afe150a2ddc8bf0b76172c4774b7992d608722a0c5410c2928e651c836696e72dcc4614b7789b623ba5bac05507912dce546851093df160c4f74b7182de0d8a4cec99d058d2dbe0c08a5a8ddf12f4377899a96db0d8c522c9d112f90ac621a841484ff0e0c2b68a4504f614fa00cc9f306ce00643f941b184fe06c200dc01b01ee1a6c4a789550592007c22a414d83a20b2200dc019003605320d8c1b104910a9615882a4876318542bb85890761261632b898496d718341d584eb0aa2144c3ac877296d3253c4aa8a0a8cff07245b486070c0a05364fc82c880e3047c091814d00e219fc3434b6983920b0a5b3c43b07ad2d9626284f90a352d8e231840908c12d8602480f696bf11242258952950b11cc23a844b0cc613ce38c84f30ccd25a607280e312d10ab61568439150927764ee83c696bb15ac1d583c516b70df42a14b5985560c6c1b74b57850e2d562d687a392c61e8c3174a7994f229aa5a9c60f09d61912574c60f03da26b42368ae90c892d4625786310f421cb45224b39941e25f2565c5430a8a00c402f83e3086e2ce2143c5ad1595080e2b0855d050e080a5a7c4550cda03ca5a6c43b08fe14825a5c173145d203622284a7166e18c22f5c5730ac215742f58203000e06b4515880d0a8d2d2622184af0dde18b25a3c827019e1e2a5a2c32101860b5256cc37306ea0dc456c4b438d6a1cba5a0c70d0f4125e62578978967f06d41be8b3d933e219a59dc5d50be52ce62fe85f3054e17b259bc7a10e5a114258fc915163d2cd614a873496532c7459441438662050c1b142bd857a149c3464b3388521482598c27704de08620a1c14305ed2cbe1378714965b07dc10d4b2b8e32149c3314b29964e270c0b5833706c52c9e149833506c12c963658686964707fc2af4a4d8ec225541c581cb14991dee14d89c2853f01fc36a829e8b6316c41edc3db0ef52c863fc88fd13852c7e3f488ed13852c7614d817d06cd199633284c0963701541e34b19883210742874b1795ea28b44e1471b80921c6a58ac17d0ccd2bde57b80f4833b087c0ce821c9627166c11c4b1180f2105257bcaf704392c3e223845492432484009800900221e3a489c61b0dcf244c37348f78c361864409800911ed2ab62df8aac961b10dc28e4171809e05c407b4aad92321714009800915592c2e21d851c961316fc43b4b078c32186c5534b058f8a1c62580c2b90576071c5804b03865a297a580c663119d2bfe027817d01ed23de40986190c3623da57ec17b06c52be619988fa95e700e401b80f4949f1c0c1c64a43883210742894a3d88a60fe422a4491888a042425488e5092128b61ba837108a928260b5833106c527b6149832f06c105460b5815101e12396222848908a51bfe34286870dfe197c223845308aa0fe41c641878d62061a436c41f083a1912033c37506ee265a02cc06700b2217a106c8550419016602c88468f631ec436b855080b3) (q (ReplayFast.packedGroup 6 0x5ec2588b850a212f3e2cf85ec979b195c3834bcb830228ba5e4c04b01ed025604a8254978f00941d34bc5897a255a5e1c005001e07aa3d7c4b713691dbe3b787af0c1e19125bec3ab0c1e13ac5be8605134d2a8615b8aa0952718743138920939721940e08846936f16d42f08a93068e0dbc4db865088ef11dc4e5468f86421a3a5e0c1c905760b22595c5a70c5d14de22a86050a6d129625284e90a2119862928b2a891f123c330810e977f277c4f54bbd895618c24f1c45f06fa278c166455384de09ac2a94bbb858a181c29d4bb7837e198a5dac5710a852ec60e4853e974f06445d34ba98bbe157a5d3c18901212dfe2b88a6a96e7017c1f1863896d716a43174b29830219641b34ae588f22782569c6310c92191c24483ff0b261992546c5d7138527862c586149197128c259871c8747134c4de819508be148406884010745231615585c30a8615142fe81e30802017a45ec57714d51c5e34e86f71639147e0c084af0a21124e2f28562814f11fc21d83d107aa009401f80a701522d3428f84930e2d22ee0c0870701ea19d43da48b981a626f245bc9730d81212629b8ad30781139e53784e70c6120a625186308f9f18c431783ff09461c622e6c5a5145513b614d818306cd037606e889a89cf25cc39b42cf89da139c4e140e18dae1cba06ecba7176e037446482df116a0b3c465865501c2230417188070f9e22dc45e85cd0aee185423c88c303022dcc25184b316522dac21488290b4a17f42f9828d0baa0d9c4d18b529053195439a862f051a1e6c2fd89ad0fa317545a945cd81c223041718807167e22ec02a80dd11920b7c45a82cf119619543e788b7117a231c30685cd118606045b98a8d094612cc5d880f68b9b03844608b3f11760b8c40382df116a11e430a857f0b9a059c0b985db1052134c4de850588be03441d142cf8fa2059c170884901c2230417188070a0a2cfc2bf82cf11751f4617088490a0a15fc46280e111820b8c4038b3f11760b7c45a80f9030222e4461478582e6142e4f082cc8a0b038446082e3100e185423c88c301c2230459f88bb05be22d406e88c90cb218f402a8ae505260a6c3e885650aee15fc46388c50392148c0c087cf117a14141d5861101ca0cfc33583630f0a1bcc37a876b0ec2154428585388fa30b7c45a80e111822cfc45d805515ca0a6c149818101ba232432c863d0fa21f3c45e83af16fe29ac463850501ca0cfc5d2c9f106c52dfe3e788b7117a06e40e3896914d614144634b3f88f627f2572c2df116a0374464865903021fcc1b348b9917e11e42ed88b89417199c433c7c5058d1d062918b568587194431083b281c32e9457280dd11921f3c45b88bd01c20b7c45a8a61095e0b0c46188c508fe22ec22182e1109201543a0837d13b22da45a787330dea1db43718b1d032e0b341638867036a06e430186070b862ed45d447419416037446487410a862cf62d2862e94171d043d387a10dc61cb40cb82cd167e282a530c6310f4e1e84371872d0ec90b0e3a080dd11921f3c45b88bd094e12e453088bb07062764399872d0dc61e8416682c703a21f1431785a70e31038607080dd11921f443a082df116a0b8432a884911960b0c46383af14d50b0e3a08b7f01c222ec06e88c90f9e22dc45e856b0586231416f88b50cb21954221895713b20eac51e84a706fa0e145dd86d9059a065c0da8b3c9777184422181ed14ee11b407280e309ee2ee62ee874b0f8a265a3a0c58b0e812dfe39986e30e5207b407088bb01ba23243e882df116a195416682c71196180c303860905720ebc5bf84e508da0eac5dd4b7f8ed622fc3e88b7f14f62ee45ddca6b118d2ee6049876b03da1f3c45b88bd075629dc5da8bb785c221225dac3ab0ad6071c2a8855504ee25a25bfc6510baa179446382e1075621242b5855081c32b9406e88c908fe230c32c80e095cb2b9430a4a6181ba23242578a6111852b96170874190922dfc0e482cd0dc21b7c4c089630e822b923d1c1c90f4614fa5d9c335066e270a594c7510eba1d4c4d686fb12e62ca45a94aa3859a2a8c16349fb888612bc4fd4bb18d321a6c34e89ad12e61bdc3228b298c5e164c5944baf88861caa4dac9b50c612eb64d68a6c97571b8c1624a2386c6288c07a4b7381ba23245b9879d8f3a18c25c2cb850ea52ea651588c6935726ac2ab46958d2a039a285c5930a01141602a856b075618443e788b7117a060407a86990d361a7c0f6876b12e61ad4537847308ea0f1c302850b09da1414215842f0aa2270c06e85930c5a23225d3c2dd11012e961718806974713ac276833e97431b045cfc94f05992e662bf8546972f07fc16d4b81970211d25c7cb8f13091be637c851296ef2e642a14b6b918611f44038a8d0302144a33ec6850cfa01ba56fc44308d92b7623689c58c0a15422ddc32d06bd03762dd80dd063123ce072888784e60cfa2e6c57f059f231407cc1c9157d037644d82dd1102212444388b501f2230c5cb8807030222fc06e88c70aee270447988c50b7e0d242e68a2b0a860df456f847b1182110c16748f3938215dc44388b501f2230c32b863d039223cc45d847b11822a34166844315d21b62479c1c90aee221c45a80f91186195c31e8b97100e060402a856d14720a3414a8867151a171c2fe85f50852175428989c516a5037644388b501f2) (ReplayFast.packedGroup 6 0x2f409d807b081a104c2a54249805a00bc013854b027616d42e08115158906be014886501861f3445383430c3a22c41a288ad06de285c15381130f5604ec013807b07c610342098249035e15221a2c8a70f9a2d242d68343039e0b3436f86d306de0a341538253045e1eaa145c2b7132100a606181390f9a229c01483430226285c1b740298052030c09f841317c622c444d80c3027e00a42038413081a019409c88650516057c1b7828d055e211c172887f1442272c36f86d304aa16b42e588ac85171f344538a1701220dbc08dc2890bf100a60618139027e1f34453807b000a00a450b836f0686127408d4029818604fc015802902720194089811502be2b1444d886506de0a34157884704f222c4172887f13960adc4ca86df0da609542d285ad0a9222b213cc5b70c7508fe2f08650844b179432841358c9209e4322413180aa228a061c0c31691033e214856506fa0f3c5ba88a28187089411f85a31156033c09888a9093e030c175828b06de0e5409a889b16720d1432988b2826b1f34453834300e604d44a68497081e2b121a2c32d0262030c3e688a70c460d1c44d8073056e25f409a86d902060d121cac49f12b90a2e24f82ab12b908fe09880cf11520bac423823f0b1215fc4518541115908fe1f1862907da138c45482eb108e127c11f8a35115a072412dc95b059908fe175884711521f3445388a30a8222b44db823f075e286211fc5b515950896067849f09a60c14455823f0ca618c411287a7051a0abc15586c91396211c59f82ed1146201402a8217043e07bc2b2856b175222ba11fc61f1165089609882eb108e0dbc19680cf060a134c455849f0c621e6c4d682250c4608fa112c7a70dc61e6c372889b056e288417a82c510ca08bc0da85b904b904c606787cd114e2e9c0c48a17032a22ac54b812902620644314849f180e0f8c1f684e3048e226c15b86310f361e9c4d686e3044a0cb41a3823f8e0e22ca112c5e307c60b14112823f0b422a1c4e54225836a178c145825b10ca272c0e78225115a0e5420242478686091c1854c098b12162c4518a2f108d301e06783051152065445587cd114e2e9c0c48a17152e127c5304c058bf217d42c48440952f194c45985e9092a187c54b8ac4950f17e42fa858d088125764ad845c8b47131c26b8ac488bb272c166412f92aa2572061c2e50185033e09788b0818721fc0618865093e033c2d188a909be117418288b10c4a226c4c988ad0b6a15224c9c5ad039e264a2d1c0c310ca127c09788b105d6272c16686e112a226043d085a3115a16b431945a38afe11641be8a870c6504ce2da8544825f133427086191589033e06180cf026604ba182c4dd09962b12099c00f005a0bac17681e901b615fc22e8542825f00b417581e6819f06d443f849f0b4a103c06788b11326226c31386251589033e2078c04818704cc24f82ab019e0c1444d85a30b4a171c458812f04b606d4061887f132719bc4af40c3818607643c5412f8b8e22c42d2812f045e264c5a4c2e510fd264e24f82b70c661e6c5ac86e5065a0bd22d1c305019e0aac097813304c209940d7878b01862d6414082eb049607ac2d18ab2860b0aac09781330c46264c130830516b1264e45985a50b8e103c2dc88b1158a132c26388a91156194c5a440cf855604bc09987cd114e001c06780d1005a008443f88a904ca096c2e185b9115a2d6414082eb0496211c1a185411326228a602c4cd0b6e2b12601c523108e21942b48b56975b26145d686f29183196447489110fca07245cf88c10dea0cd419b8b1d17f230063d38bff8dc60b325fec5ab096618d2460c92f0392196447489110fca2e7c37a8b29163a0a4c5fd89510f422cac31786310b56128c4e183310c4623025fdc1c905992fe6595862f0c6216ac25189c297ef015407a41b9838e06e433146b18b8216d449041858d6206125fac11709ae01e409d4b7b8d862dea075c56d01d52fce2e485b912412fc6258896097df18542c582f08c73170431c4a498c46187c31088be876f12bc32986310f3626b45a981ed0886183c27587a10e5a11443d28759076e1c1c13c8a0d029e107c01c85110a1e027c1f98a488dff28b437f4bd986e22f625d1c41d17450b3e20e82ce92f319644bc4969807225a2279c41d09e52a4620e8a90934f183c4d348ff883a23fa4e2c61113892d7e1ba8b5e94f315c453c4b2192462c825dac20700b11eae18787aa8a3f196428f40a78b12029a1d8c0450761156e2b3855a95670aac55943938b820e4a566c65715992c262df8bb491df171c58448bf917e23ba549c62515250dee022837a97d724940048bea972712f45c946c58d8a0b1253eca7d078d0386291844307560e0c2aa80e108a92dce3ba86c9043107960f28b730a85294e52980f497db0e1c0e8853a97d7249400980110e992fa632c8be7895e29825f2c5230ace14e24e2c1ed0ed6271423941fb83f615d2056c0ad082915d62ba8560931f18144c78546875f01141d74be3863e138431d4be183de158255bc567156d2f7e217851297bb0c4c08b813c8d47159c3514bdb96561f3a5ecc381070e254a5ebc5a50f0110162fa85fb080a02b42204bcf8bfa2f3c2fd431b904e0c6c4324bd58cc2265a05dc0bb08c928061be8a0097a716942a14bd18c1a0cd42ec8646874f0e9c20585fc970b)))) (q (q (ReplayFast.packedGroup 6 0x136c562402988f62512002c8a7000a06443e68029068e22cc5d38289050a0a0419681951156062450b80c300ca22bc03185a5159e22c4329862f173a1e6a031c8ab0c7617e42fa88b10afe16242c58653115a1104601807904c100a600281951156229c3e68189174e030c03a8865155e22c4014865300f622ca014c0c3000a059c0c681950f9a229c5d38189142e00a4031807510ca06d444d8aaf05ca21fc15b88b1058a25443d086e1144a1b644d688ab100a18bc2d2807b11661f4460485f480f717a41614075800a06340ca87cd114e2e9c0c48a170052018c402824d036a226c45588a705ca0bac43f81e9056e15fc03a83490bea22c42ea85e9058a22cc36c8653135a2d4a031c0050052226c0ca88ab031a201445387cd0312285c5d380c305ca21fc15b806310ca0bac42389cb00ea18ec45882c50dc2254438787a100f616b44df88ac80f718bc3198653095e22cc45485e90bf217d4067861308bd01d6175884711360adc45581670b4a2b3c45882c50dc2254451287a10c6612bc4548b3f145e228a031c02911360b9443f82b701862abc4588005032a22ac45387cd0312285c0c88ba705d6211c03188ad03920b1436f895112c61e8403a85a5114218cc45784af0aee179c4548b3f080901d612e8a2705063012031cab30b860a0c12e4033895e2ce2014c623116600143e688a7174e00cc0c88247023600140ca88a70f9a062450b8ba7005206440198247061606c41228a7100ca22bc17588ab00c622b430e88b10ca6300a032c5770ac617ec20283cd0c29018e2bf85c10be900ce00287cd114e2e9c0c48a170052065445580c3023200cc31d88b10c4622cc32982eb00c617d42bf857700e9018e2f185e7158a22bc6018639115900ce0028127022e046409287cd114e2e9c0c48a1700520654455818d0322059c0618625158a17042e2840b116222b417282eb10fe272c0f4806300661e2c1228623036622cc0fe8653180622ba031c805008e018c36d88a908f6119a014c23d06160464093806504c100160028b590052001415580c30f9a229c1a180730276253408c80658b9216e456240298186001415587cd114e226c172887f056e00a409f813900e6040c1b7832d02be0bdc04886e90512254416282eb1566211c0e488ac8053229c00280c3155e22c444d82e510fe0adc4be802900e61f34155836f068e22cc36c832d00f2009c4d682eb108e05044558b4d11460194454805f0a8222b42e185ca80cb2d343e688a708f2146c0b1809105122acc1d140298db21b9409d810305ee0cb45ac40058186219400282b3005204e408180651166188c1b7889b065a0bac172884710fe07045504075915e300c4564065800a030c014813f00ea04e4159863d00ca22c413c836f158a04641a940658c7a001406180290272020c032897109361092032c63d000a030c014813f00ea04e41598865114a1f2c44f88ab0ca60dbc196835305ca046443f8ac50b2204aa014c2e5005222c443f80651166219400282b3018622943e5889f06de0cb41a980a5027602f408c830300f610e421f8ac511561644329812b82560506329870682571ed43d686e312e60b3416387cf01f707343e2407b90fe0acc058807b01f6008445680db0f1604ac59f80608257075c11181b2814b21fc032800505660dbc1a988b3005222c443280c300ea029403d88ad021616d408dc627158901ee0e782cd12a21e844f58653115614841758b4d08f2211c4518541115101960148865000a0acc04980c30c460dbc44d832d056e25f436c86df0dca258c17a82f7046a08c41198103027601d4052807b115a073c032407b80f604563108ac4821715fc2fe407b8b6a17842fc40659162219445287cb113e14bc2d68993091a01942e9859f0bf6159429f853907f2148c4e188af02162a2c5ec88a280cb17e42fe85e50aca2854457402981862b42002cb49035e226c45387cd000a0d1c1b4832d0052030c15b897d0db21b9417b81030276009c03d83e30826101c2fc85fd023615dc2f6400590ca00a40d7889b01861f34453836f051a0abc50b8847000a003c003824911620b9443f806513960b3445686df0ce2045409580cb08ee2014451847900aa271c10f856b115d04564328029035e226c1b780050186229c3e68a17000e092445882af05ca21fc03288ad1396045409d807b081a104c2e5412b85da036a08ac8ab059a25443d086e11302289436c86e5056e229c3e68a1702820abc42388a50f96227c081812b022a058455082fb046a08c411f88b30ca618c425184b305da270c14b8804847f229c3e68a1702820d54452889f0c7a194411f833d0bde17c456286ed07e2105438e837d0732115c454406586de0abc42388a70f9a285c14680c3038a16b41ca8065027605841458a130dbe19c44b188a1115e0f3c4558653044a22ca1e7c51b161603f4451880500aa03aa1cac5ad06de0abc42381c5051a0954368895112fa2d22124c63b04f21714562807b022a04ea002c2af108e229c3e68a17051a219401481af1136030c172887f1396092416688ad0dc21b7c4c086d312c600143c580d1004e22a409d8ab5022a228c5a688ab054e22c431d8279068b171456242a7895e264a002c02910ca030c00280bd0276019403d8255082616b45f188b0849315fc124878b03ce) (q (ReplayFast.packedGroup 6 0x11541be85430a5e0b7c037867711bd01be30986010c060b1c370898108aa0df42a185a50a8e06d451e86df0da619c4512854d0a5e049457f84e304c20a541298255003a158c02a8b4b042e01bc13881a309421a022b1c6171219138e30182c70dc2289457f85a50c02260451e84550dbe1b4c533852f076a11fc130829504aa00741c687050d0601ac57684b1122901ae30182c70dc2289457f8601130228f422a8a2d15ea1b7c3698a670c1e094c12a801d071a1c143418aed02e612a44ea80f100d623ca12ec4970c260f940928467082e0b7c46b861308fe249c32c825d14d6179414683cd0bf5119e1f284670249126e10b81ef0bca157a24bc61507ca1804301849710ae0b1c37089810afe216c120858910a1125e30a83e50aee15fc249858907cf0a2c2a083e68927184449544838c2e0e52233c61712590f961f2846708ef0b84175889c88cf0f94092860308ce184c23d83af154a108c22b805508ee11042b681c9058a1b7c338821b03de124a23bc45708f60ebc5bf446787ca270422bc45705be0e8a22bc61111b9110605c88da884f236416f88aa8847212c210c2df108d0f9609283e50c2611ec1d7842105c2184453588ae884304941f2861308f211ec20b83ed0302180c1fc836f0515105e1d78a6a87cb0d5407682c107ca0b845f743e5937218542b283e513822cfc1fc83e70516072402a827906ba0a2c02a860314b50f964e083f9137218541f285650bfe180c1f381c9081f0b1436f895112c61e8429d863106fa127c22f428b8c22242a12ec1810e6a0a2c12e440d8c2e22c2205c40510a2159c42e44058ada15a448543e5824a185c1f243f98c2221721f6c61112650f9e308893887cb2cfc1f28613075e1844535893e87cb18542bb839487bb184443c43cf8afa0e8e30888ae872b184449f430794fe1dc442141258c1e180c092887d072a24dc52c88610382265418386df128619c44b188b305be238414a83a30aca18540c6847f121e184402a894117c2085a1d1c5ff050e087c49e8055146a243a1cac60f072a0e7652c8860872b183c1838943024a21f4301899512a222cc37b82df011e2382183c60f063104963078a590c1e049416f88b2824b183c43088e1024a183c18c894312461fe449b865903022fa44978395127a07241838b9f04ba1bd434d829305362cfc1b1833f121e053c5fb43958c1e0c644a1893717d224bc0c0857f0c1e180c30a847b121e0dbe02a8a5a86d3196453241258606183c30086031382184c23c847f125e243c16385410dc224f44c084550b862d6a043c0870249064604381908237021c08d4349810e0d22152c0870549002604380088023021c0084353810e1f62009c087002505660438158868f021c53d4343810e2a7a048c08701210cf60438948860f0604307892311fa1fe430181c912be2e7c12e86d912a21bd4149829b0dca1e840a18bf8860718444a042c383c60e742a542b38c1e22ca157c45f005e1182002c89d000a209a14fc0f301ee051404e829e8543283c162428b836a1732144c1c90c02180c2a082c9121a241c37089810e550a160b98a5a850716943d081888503298c48542798c061b1410f426191de170c43d425d8c06274c1b342498a220fd42894247925a20fc26e84cb12410916199836284830e0c22a423d875611b2111c3f51385076622184eb1709021e043881305c6229a043c1d91232021c47387df082e108421385f30bf215942c585770b120a3442a891d1206148c02a86110756229c16e888d0392087c35f86c10d8e07b43b5894f0ec21c3c2aa85511782228429d8bed078e07cc0f886630b260fdc5af8bd90efe11b4278850083b3021c21084270afe17ca01fc025007d07563e28666811f0a5459440878446075448c85c3114e15fc103808f010e0b7c11e41d5844616941f383dd0a5e075443885d303b215dc45382dd123a223445087690dc628840fec61d01b9076610381fc83ab088c21183e5084e171c5f981d5048224720eac5a503a9075e29183ab13d2156a0eac1d503ae22320eac1d907ba24945248245123a075c0ea42458846109c120c5770ab9076645087630f4218bc453865503b1088e1118854847f0a644e141fd83fa023c043823d8842109c15a85fa846b0a540e0825284470b8445341fd85be229a0ecc2df11a9075e16e88a683ab22340d9c2b7035f072450388a0832b075c4d7418d88fe0eba093c36112ea27aa092c313001a0904093818d024a0aa40c84125831a0c4c0068241024e0494150819483232a7c0ca412584820c4c00681af024a064418541af831a0c4c1208127032b17241304125801a0564146832d031a04941898127060e04ec24f84d71156227432c80650e6106460898a9e831b189c3f141898caa18ba0b1c939039222520afc7630a7104960938241001a189c189812504c22a7c154861d116104ae2a088d0824b04945f9411b820609040068627062604ac3f1830b00f2044c54f81d5023505060ed85cf0e8d04ae0068127025605640a0815f153d050631383130276189426e80128257049c08182410c4e0c4c095811a824f189c093412b8c4e0c4c0ea812780f21f8a092c5d10b7a004a08dc2610b921e52081c1d90d1d033e38388aa8187259416640a582e627ca03dc483075d01d60298a3e80cb25cc31840638992) (ReplayFast.packedGroup 6 0x11c23cac65714ca1e063d386db8df61b8c36d4771838227c447d4751959a220236dcaa302d11ae615d82c682d32c9c0b483630db60d9a143c5230ad20a1a34bc4df08c11a5632b86d1164e18c431784b3094616c44e181830db91a4e05085128be30a343c044b5959a12963da81798dc625f2090c5f10489043e32f86b903e9039e4d68bcc80d305ec27583ab0cae01a43da87b30df61c443ac83630da211d423681790d2901a60bd84eb0756195c252847514de11b45e6844b066e0cd45a980e70bae1a4c34b86a50e3a1a2c08784b500d2092409086af0eb912960bd84eb0cae1cfc0f686fb0ea20d8c36884a502f2092419a89c30bae2d4a115c523070608ac29d45bd897a16f23b3cb9112bd1d9619385c70c32186c31d84e107cd1d6e44788930a1f0e0c105416f89d6195c31889b509ce1e940b781830eb2270c215850e8e8f037456689a304891cc64a789550ec90e4e1c98930830b0d841b1829b03091a562258695119d1c561b9837509d611b2376c09703091ba601c803d08e91b7614a836684731b944cb82f705f614941978b25047105e60bc8bde8db70a6c467416982d205dc33346d1866e2dc2362c4eb15bd0eb620d83ac8d1f00e401e8a76826b04d44e14689959a2322340c16f0a2114fe350853e8cfb07241c18b888cbb05ec3d746038e2a2c9c4b58b308c0304d438a86448bff1ed43d686e30ec22eea2f8c9d112bd17be01881e68bdb2bf42f5c9a31599178e0e086d90599174e0e0856d0ba32d5c2d686070595173614a8ae28b7b29d43048a9a8b4707042d145b78cae12bc60086308b47257c4e88af88b43257c06e45798c1e243a2b1c06b0c1e226202bc3c50136015a233c0090026119a2afc61f0c42004a1e5c9df0c5d01ae1e582ed00d614e616f88048937183c4a1446780221e321e5c3cb0936119a271c0090022004c3ad449b8746133424d84e314a20e8a271c3a300f622f2266c3af1179126e0358804815f17cc05785f483ff07fc2b043cb85c201ac24d84670796105e2bb8a63082d0f2e1e584cc89b7139432844cd80d6126e171861110350f2e2bb806b07960b8c40443cb88ce0b041e5861700d6180c30a82e314d6205c40e8a99075e0f3432c82c50dba0d421e5c5e516462dfc4e383af079629e41c985470b8616d40f386210011125e2d28b5a88cf119c159449386c22c0c10b448382f623aa233c06b05c6119a237cb2b165d119e307881e88af05ac5054441899a1384562442392ca14f21fcc4db07cd0fb61a682da814704e409e8157014606621f3c0110012004c00a43e58012079a1eec4310a1d0e7e1cf839907de0f3e008801306f10ece008801300121dda1cac16714b50d462f285790be50c0e00986f085170344232428984f6243212ec25d121d09ee49d8541125909e62ad827b04810976430893d0a8224ba108c92709b220da092c60f060501be0a780f480d701ac17083cf00d60b8403786010c060b1c3708981024a1cac108845506fa18041d788a30c22090445788ad0aea08842a342118b1e09e430a412580d60b84092406f80d60b84037406b81da0b0403582f106aa108c300860304220b1c370898105121cac12e428984220a2407682c100d60bc41aa849704f2228c2a08440824b1034092428981da0b0403582f106aa115c035849707ca049430086030422299c12e84af04f217ac0c688aa84f311fc455425d80d6183c18c88b0842301ac037c3e5115101ae10883f90422115c108806b092e09e412e8be900de0f9a13cc21109060492108c06b05be125c1f281250c02180c108884b10ae216c16386e113020904428847f10b22fa412ac61710bd084603582df092e0494300860304aa0b1c37089810422236c2a088d108fe236439582538c2e237a108c255092e180430182c70dc2260451e8455145a254437b86df12c619c451286d903da299c0358613024a17fc1298629095e129c53585e5075201140c6893103920e2c14483cd0be617ec2d2828d0a72084413c84e508de037c077821703de2ea416d835107660d0c1f085d284f3194416b855e8423245457f85ff0c06296c078835f0422039431180dd065e2c7c344896884a7125c309812504a6095424b806b0c26049413c8617126909e630182c70dc2289457f8601130228f451686df0da60604560820f003629ac13c83cd075d09e62f285f30bf616941468617123e24ec3118621039203745f9865d10f5095603582df092e184c1f281250c06235c49481c9058a254437b846714d606344938181118219641b1406b80d60fe4035849708ae184c300860304ba0b1c53386e10dbe28944c086710da62bd457f8455147a0df41ca84af097a01bc1458a2f070a05ac13c8255052a1d9c1ee4279836a07044cf83dc84ab015413c82170ad6246c2a185a50b860f7411a825504e219f21cac60f06320e5212ec3e5092501be23f83ec80d7125c30983e5024a1804301806b10ae0b1c370898108aa0df45358b09031a217c395885880d70b7c24b8613024a1804301825d058e1b844c0845506fa151c2a181b500de1cac035825311b101ae30182c712a21e842d2862f0dc22604300872b0dbe19c4512861300d6138c02a8a2f06ba126a271c613120e094e0c68a6a80d7169429783b508fe24542e18875052a01aa037c6130c02180c16386e11302))) (q (ReplayFast.packedGroup 6 0x26fa05ac12f11ae07e440488d9119a234c0d482cd0db21b8437289ad144a2604107825b0a1a12c428380f10c3a22d415b82f505ee192c2cd814b016a090a0d4c12f03f2202446c88d7059a1b6437086e5135a06a4227c84b039b0b8444e41a9944a1f4c466829712b212b430e88b5056e0bd4324864704ea232a097c1f9035204bc40a8927125a0734454844f09d206d449688c1038224a44c48872889f2054493892d039a22a422784e985c2215a11fcb6b047d113e4968657122223a43f288c1059a1b644a889ad0dee1e840c486950b262d4a0e6c657122223a43f28985175a1bcc37a84e9135a253c4b98647031218c42c983ff0e320b342e381cd089d171e38c85b103a2113e3e28b8e856307240e085b0825f06a42e3812f126a0ac4455844f095206d40e481c10cff24c42b7c98910e9113e4558655059a254437b844f163a12a61708858889f19544a887a10c62129c0c483ff0b4a1b844c08335066e2c7c59589310afe2d6c4ec42b185621aaa1b2c6550de61bd44d6897300ca191c0c484a70972175c2d881d109510ac632a87e911da24543b881ab10ea0a2616681b503922624498423b897a25da0d5c6550db225444d686f70f42191c1b18b27163a0624318816b0d0e0ffc2c984a70e3904be0d485c717d213bc458812f05c2217a097cbe9025e04a441f412f97d2195c0c085cd10f60cd419b891f0fea23e4097829b119e19ac381823b16de0b1c0248055042a1b6437089810eb206ac33f8365089e1ee455d41ab89d62764124838c825f2fa409781b5039224ec13089be825f2fa432b818111d603740d58297009e1a6c34f8a93129e255409786710b9201e4164849f043e18242b2845506fa150c158828883572fa44588335066e0cb40c0891f0fea233c39e81ab04771fd447c86090e0e1f1449d8261009215fc07b869b1402150a0d5c657030223ac16486d90dc21b7c0f68a25130219c41e98bcb01ee037c02482db03de08640d58569075a1b120d5c0df05b607bc4d686870d961bfc2b7852b035613ac11d859b0c891c1e30487c500920e2c07b866d08a9171e0fc8817076f0edc40e44a9929e019416384a71609120e36b869e835307e40d48815124e11160c086570c3a1d1a18ac857045f0b8445441a983f2120c40b822f088a1d9418a8839158e230c4be8333056e1b644a886e50dee0bd417b835f020a041c3558269102e25f43708a250fd223b448a829b0cce06e40788b61088625a40d48766888b205c3f488ed122a21d42228839158e171c19a88ab05c221640e08abf059a1b643708a2513022d840788aff0886255c4ec896901c6233c51e84a905721c0c340cbd50719171e35585b7852a07044f8835e888b205c08e8317118625f419982b70db21b844a886e5144a260437b82f505ee08c445586290fd2245417085b710b110462228447021908be0fc8483102e1a0443a87650b8e2b1c30e861b0c3218ec46183e712fa0ccc15b86d912a21b9437b82f506be08bc14684108d030d2440b8681158e132449881cf059a254437b835f052a1aae34b88588d03047430e88c306660adc40b8931039e0b3436c86e505ee0bd411886970d02216234bc2e111551a060e782cd12a21bdc3708981144a1fa448a86290b6f0a5457f835f02d619ac3a4844312ae28f424684c28afb23cc41c40fb858e03ec16644838906195c0c0894889df060432b836301ce1bca241c48309930ccc0fe4483899207e42778327062a1ff4241880689df13240fc861d100e120c3fe85c70c76138447b44838cae120a264c1f91002195c3b884b5900a0b843ff412f929e04ba22ec37506e2115447443658302195c4d441f983f228ea1a9c29b05262c82185c99d161d046e2be811a860b26444c189ea848704343558aba83f30bbc012414d871627e40a641d989de1a020c1c18306ca028428a419792be1ea456641298cae076208dc1f90ac1009617188ab004a0406171889c804b0b8c423802505c62472012c5b705c600943e5889f114a22c43ca8826804b16dc26484b505c61a5c1968337066a229c458802510ca117437a80bf929e065a012c7cd01960c4c08d846108c60c141a9824306f20c2c01280bf0252040222ec8a5113e1f2c32b886508ba1b744a881830f422fe45b586948d2f132406585b7096a0b8c32b88b10e0e1eb44b98631093e11822dbc4c9096a0b8c2db861d01ba17b434b8826929b1e7c4af45ed8cae17b21edc3f707b51326171889d05c61324423494991d607f24a2c6d51207240c55449259382225236ac325064e218a2d9c3af11a9132617188a909d60b8c26485b30b6f187445344c98cae132445884af0c9201943d644c9899224722d9c91d116212bc452889f0f96195c4da8183119e16dc0e381b90f8a111c53344c983fa195c2528648853b01fc36a829c87b70f6c2d943f989920fe21a4c57f06912476174887e896b11f425a491987fe122433048d58ae62352481c4e1160d12d617184b5115523ce3b2887491cf06d429d44b585c60ba444e88a910fe0edc25a81fd116123561018561000e06b44274693813a1a4a465c59b11fd229e199889a911b232c343487180ea0b3a42ac70b0789204e32b88250cba225a3f1c00900bd1f7e25e86db0f4e18c23b3c2b70ecd1f6653485568fa31a8c1d58b808d2f032c34b47ab829e) (q (ReplayFast.packedGroup 6 0x2062088c65510221edc40587df00e2140c40d856b0756044429781a5058618bc31884b9094e1dc42d885d70a521ec432341a58afe206c038863d0666037409388010b8618943138403086e119a093c2950382049c0f685e2824f0cb41d5856b0886113c239864301be0b6c0f78b730aad04461d5856b0886202c3db86551532206411583830a1e12e43d185ff089e169c5e88506803b0074422807785ba211a00ec07114c619a415e811101da0d541788577075e07fc08888890caa01c422681270aba15842ea801d0c8e1ed43d686fb12e623ec1b0862f10c60a342d289890bfa150c0f1850c803b15dc16c81ef0f8e222c00e8825110a0ccc06e81a510c60c4c03b41a58886015432a824d052a06941be822301c60afc3d3862f0b4a17bc51542bf852a1bec3648b1d0926233c0e181b70cc5088e02a8b4e834b150c2a385a5036a18bc45b8216824f0ebc3e3888b1112007441288850aee153432a8071089a224c2b6838309d220344318127034a088c44042758cc61a9c36682f904ea2c4a0d2c6550ada0e0c40684430f8e222c02a888505e62d3c07280e3057e1bec0d28b1d164e0e942928a9b0972270a15fc7130f6a0f142358648834b1bec3648b1d164e1a1c15f81a1034a086a1d2c6550d1a1e2434886f50f5a12e43d0836108de191a093c7c90666037418986250c4e2a9c2e4843709ae01e42fe841506860e94089818b005e04e2088c57700e20b74531844d0b6622b4088856d1145044622685b300e2160c09383af114619541c1880d022201c445287cb113e116406e8223844626b4573864688b3189c22c41278caa0a5409388ac8b07195445388ad114a1f2c451856d0706007431384e908b10af633480ed00e20af4270c47f0762029a15ec669057a160c43f857f09c222bc32a84430dde113441388a30afe195402a853f0df623ec1b08865051a0784190833889c3195419a88af114a227c451856b00aa263429f84e110c9160e16e88890afe01c416e8895075601542b586550a7e1bec2c188fb06c2218c14685c30bfa17d421485d5078e2ac432345838afe0b7444588850c7a0ccc19a80dd09c2218c2e186250806189c21b8aa689c31b2414a871b09c114fe38987a7167a2d72270c6fb0cea1b2458e819d12d203ca15ec6690d5a0af443f4459904e2194043853f03be0b4c3c5858d17ba01e42c142bd915a102c45188af0caa0e0c274805508860eac452889f10ca143c1e2845914ee1c24389870b01ba26b437d8a4d057a2f44355445991460e0c291868909c20eac04383c50a7e116438546ad8cd20b7444486ad1129088e02a86550de61c243cd8b1d14122c9c1e486311656088a356c893070601542b485231116221432a844d08860eac3ad83c514ee1c24389870b0ed626b44cb86fb149a1a8c5e881a50d572c744b4401d8caa0072334c66910fe19a417488048d1322b4451882707061382334c2dd05c6200a2e7c16b1629115e39f8733088611b451e84f108ad166e37d859a803b05cc25e801d16950b0e3cd87a7135a1bec0a4864880ef021c3e48201067a189c3128aa709ae01e42e782c300ee04ec05e87788b8f0cf409d4077810e04fc09c8077022e1de2261c0550439115e2618956809f05f458e804f0dee1a743618af6803f007c3e24365888e06ac3b882cd038e0d941b18b27163a115a223c335066e171c25c84a70cd20a6c1ab88cf17661c0c2948447059a2afc3708a25130227645b0838c8cd3171c25384b9066e0cd4334817d119e2ecc2948689088f071c0dc87c51416111c5c84689859a1b8436f89510dc6289433886f708861acc3e280490d032b242494669866e0cd41b389f30dea1bdc0e3894f0d3a2bfc50545c78c6201943d386f50b371b8c58e82c716020b322c6c4c709ae160e31280108a7f209c5a28b4706210526593836302920612088c173047503a607481110181138622184e08a3f160c3c9450d886e017a283c443152226c404d44e993d616b40e2853e89c312f459b899a895b16344e744598ec2239a227c44304791116253863081c3159c07040a3822e028c06040718c7a0d5422680b500e2110618b889087fb0b8442243dd8eb2290a19cc5c30afe152c51382650056017a038c63d06aa113419c8070868b037419989850de626b434443398c7a0d542268345095e195c3ce8338867715fc4564071816a01c419d83b785ba22c21a2c07103f20eda19dc1f910060cec44b84af0cae1e7219dc897067313ac28f425b83e219a2038c25b00e20c5e16e88aa859329dc56180f284b7111412d412985ba186c30c8345104e110431d4123852a03aa038c0b500e22114170887e80e302d444882c9062e04a200ec69b0d3a1ab44aa86f7024611641b38363164e2c7400e83fd052a01c218bc657062e1b5406e833311f61bcc4d68750859302d444882c9025304a441242c9816a240a12dc1f9016a2ae2121c2dd100904be47b84e1025902d609788d911ae02d446f81a98ca62f9a0a5c66b11fe1c9c1ee40b5825e052c097844f025e02d431481f911b2235c40487d3119a234c30e88b5056e0ce419d82c90db21b8451289810eb20a5c107866b0e0a1c9c4ab849f095a06a42868a2f01e203dc024844313b2038c34041a990120a5c5da8167145e10c42758512816b04bc05a814b889e06d40e488db0cee) (ReplayFast.packedGroup 6 0x53421d805c80ef03fc038801d10b604140768077108a0424370898109c2291c428410992fa07f203bc0ff00ed04160c280ff80e2041451a80fe80bb0f542f985fd00ba095c13e82b481ff01c4082847f089a03fc27041078a4607da082c071003a18f422682bd058205341198071003a0af408c835701ba0414418810710de0c9c194410780e224240e482cd0db21b9419982b705ea0bdc37187db120218a428185b7046205ac0be866b0d161d2435484110ece148c1d68456820b0af408c82331212072416686d90dca0d5c06e8333056e0bd417b86e1130228943ed88e3120205cc0838109020a2754149829b0d0e255c5b084bb0cbe08dc58b43578c3a0072119c071003a0af408c82c10c7a11342a08055029a187406e82b714b605cc41d84d914060464038801d057a01542a0844d0c7a0b040a6861d01ba0adc52d816701da18a40b9883b09b201641ae833312fa1b6437282f50dbe19c448b87ed060e21dc1ab8217046208cc2b584a10b9d0af6038801d0c7a113415e814d0c7a113405f42bd82320af41acc96d11110ca643786190c360794181c01100120c0a15ec01d057a224c038861d01ba0ccc44588850c520d644a28863104a0ca40f28b0686b3015414a81c501d61b044aa876115690ca61c1856d00aa0d5408e8b4b06521a6434d869f049a1b944aa87610d6a11542488537079218241ed859705e90af615e830b85ba22b215ec30b057a04a2185c325057a0b7441342bd96961a6c4aa8a4683cb1354514411980e2007431e844d0cd20b040a6811909020b8c4e088a3115e15ac45681c907110466226863d00e2007433482c1029a0464407414d869215fc2df83af0a8a150c018805f07c610dc31c85fd0b66095c0ff81e68233204440587b700e2206454c856d070617fc16686d90dc21b7c4c0867112c62ec429d86070c0a148c40d89c10aee06341858451029a15842ae891903de1754574821906b2192a05fc57f0b7e0b742d981e50a8900ae193863a803b01c401584e1017e0074015881d10be22c4226890d04f615fc02a8541075e04642b081ef057a0b3437086df130219c44ec821706fa0a541308542857b06d40e0898910f5046649f83ab0ad6113413d857f00aa247c47c87f502320af41ab81b5038221ec4cf837d16d221521abc055059a2afc36f835d151d0af6226827b0afe01542a0877110f609840f1c127057e0b32093c6e10e1e2d7208cc57f02320d6c3208a2f1586113a08cc0550a82049c2cd82610e262d7205fc01d076e225a015c01d05c622c200ec071003a02fc15e884714c61954530849f0b7a2084038844d06ae15fc1d7836503c615742b086e30bce177c021897d059a105419e80dd036a17044278547041a00bc0158119026d0d961ab857f0caa214453084b9109a1efc42e8365080618bc2d284150db225444d686f70c8e17c41b044158afe19e416644038f361e9c0f689ad0df6113c5e8864706c6175c0be8a9086cb21741ab857f0caa214431e844d06ca18bc2d285450a8600c402f83a587c618e21b2c32d07561e6c3d381ed0ed61b8c2278a77058e190c06f860714be15621abc65510a229842538853109a1efc42d8a4705e71954399872d0dc61e8416382cd0c5e27ac59582b9057607443cb42bd817e061642382e30ffd02fe0c280be835703b4270418594c601c207fc3b1087611fc2c483d107aa03fc5e38a83169902fe00e8655017e06142bb81ab1202238c3ed82bd12120bcc0f1c7330f4e078c4ec41ab830a03b4160865500e20d54530849f034a0d5c0d582f086af01542bb844d06e60dd41b8845d16d21ca434d870b15d228bc1e184e502ce27fa0d5c1850aee19541d781ab0aba17541ab86470f6a1eb437d86e30cea2da41b18b27058e2bd41c287c50b9d0d5e32a82f9036a070451589890b4a1f0c0c4859b0f4d06ae32a8a61094e12e42a080710fda110c1ab81ab058e2a8c38c83650c5e164c3238a1d0f6a0a4c37d85cf06c50d9632a879b0f4e26b437d8649163a2c9c27a866686af150432a85bd10761fb4530849f0666166c06e87330f4e1154317837d0b4a0be418386250c4e138c21b8b1085f301541668abf0dc21b7c4a88357144a19c437b8680830b061448088e30fb6242c15e865511c61f6c48088a31212111c0d58771059a0afc43742bd8caa298425384b903920b3437081ab142228944c08335066e169c57f8b16830b19542a08055057a061445688a50afe22bc3e5853f05e71bec371859b06c62c9c161caa30b9d061615e8655034a061215ec05511ea15ac56c41a5888605220c2c6550a8206140d287f108860af40d58771059a21e415fc1b513110af632a87f10afe166c39987a708aa078e24b862e834b15fc2a0865506ca015457a86750a7d061632a89390fda0d9205fc0bf0039044615086310c0e1e843b1853a817f02fc4cc880e817f0ebc05f80710a82044445641498836107c20e89a6822315fc5c38804817f1954038850305c61edc40588110fbe110c3fe81110aee07fc0d2855d0ac217542f385df00860b6419e80bf0c8e1ed43d986fb0e220d8c5938149030a051423840bf85c6195440887b710161f7c3fe85030666037405f88010626262431381e308ce2fd43c64223822e04ea05fc337066a19543ef8295038202fc37a86c10dba1bb424941a58cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x15b4034805511d224443f28447125615dc000811100a60572088c65507b60724474891100d618f41aa80b50a0604442c886250cca0374246833315410446035863d06aa02d4281891111d219540e4856d07b60fe42e9887302221e8c2ff85a50b4e199424384890dce07643224111906e127c47489110fca140c1be83870222113c24386e6889f19942608525082a1d12088c4370b922c42000c56d0392195415081110c620ae415d83870f4e000437d86c90d7a2c9c596444780d600743f2891111d22414494863d06aa02d42818410882b01ac16687c51721104632a81c907b601543c283f90806169c03583ab08221994244846d17fe1cfa208c56d0392044403582a10c620ae415d879b17b207b4278846c8807062435088a087f3182416582a10b4e122c33243db8ada0e042d587a2879316b459a422789d6089a1d8c5ad177d0eb631e83ad0652158a1d6c01d06cb223c1abc2dd115101c614d8070821f159c08741778caa01ac36d87a70f6a06243188bbd0c8e0ffc2c987191546254437b88fb0b61014e2b68335066e195436d84ab097e1e9c595877b177a270c02981771471076621b8b3a81cf190c2a84069848601a4073863d06aa028c4dc414b9356191a073c069030601a4177824300d2039c17183550c7a028c4e088ae81cf052c121806901ce04bc171884706aa01ac31e81f9014615a40e48523116213444f1414b80d20bbc0a5410f856e148c035879b0f421b943b589ad132e1d8c17a818517a2112c5f681a3021d052e034814b03070b8c456414b848601a431e83550146052c4e0817b85c622ba0aec1c90caa01ac36d87a70f6a06245de86470b562cac301414b848601a409782e3108e148c2b481c900d2039c035863d06aa07e417182430146278c3e5889f114a195424f84d30c621e04413412f85c621fa073c06901ce01ac00e82e31151039e12180ad86ae223a051c4810ac607e2034c243096a200c05680a3103a26e44e08207153204bc40b865700d6007440a881110161edc40d80e709be1ff40bd8121167e01a440740e7903215a4035801d01ce2052097c6150aca26e4035801d102a13440ae80e79032081c54c8326814702b440180a301ce294440740e7938e04bc035801d07922052051c12f00d6007440a80a301ce28cc40740e780d6007440a812f014614bc40d8817029615ac32a881110161edc5be80e70bae1bcc3cd86948297205c408880b0f6e05ba051c81b0f6e202c40888170f2a1ff432a820710322a642b4852306ca20041e480a313c6127c26e84cb054218c423389e50f361e9c3d285910b5626b437d8759030607645e8814a81470d5419980a2825f26e4035801d102a04bc10388191532138440789c10ada206c193c52313c504be32a881110161edc24f84d30c621e043fe40ad900601ac00e881508f2205c32b8613015a20741d68221159a1ff43da86fb15f22004193812e875b187440340ad80d6007440a8479102e13ac32b881110161edc1d6806b003a205423c847b101e0f2440b87b71016204432b83af0666201c0b7881b0aba17545a987ad12e618bc2d28543073202b20b7c3350cae15ac1d58b7d0762175c259816e8793205c3db880b10221e543fe8657040e0d5440c8a990ba6065c40080a3900e028c056c6250c4e119a051c08707920c4c2e484dd00f2028c09e813f0f1a044c1cd80ad03310f2606280d10f190ec632b83ab16fa09842eb8bb300ea251c27643ad94da1ed437d86e309da07f459383a79546199a121c2e904850e262b485230a761a8431843658ad21d0201ec03d007615521abc01d0c7a158c00e863d06530b7415942f782ce2ed211fc291047d0bce3298bf8857b195c45d42838ca61eba115c5670455075e30881d682df183c0b7414b9632052a130c4a309cd08de0e785d0846701ac3b3422d86ee1982114c6110fa1089e32c865c83af159c0eb41d98cae0762110c3330bd907f632b86d083bb184422741a5807a0eb20c2c6110d45053626883f8823314bc13041098b7e1ac207fc18d076101c60bb836680b705cc078401d80e2113400e805b0b0e03fc170810913de16fc28f81dd02320ed402f8437044e17f2084c071003a016c17085870212271c0c68575044222c4221814c8213007417088af01ff016c00e80710c7a11342a6837b01fe27bc28f81dd021103fe00e807105c222c40c280ff003a016c221854d076a161c31e844d074a05340da81dd059a017c4a882830a8505362a285470b4a0df40c48a0508a904261d2805f08fe08a4256405b803a016c17088ac80b7016c00e80ff05c2053408c8a470e661b8c084414d80e2007417080ff029a061653188a2829b0e0c5b4876d0e6e1c2c34783830ace148c44f83ab13b6113c2a8809b0782175c2ec83f71521046608c807080bb0b8403b405b80b60174456405b803a016c070c2e11161016e07f805b00e20074170820701c20466451847f14a222ba070c38316d21cdc347865514c2129c0d2889f05e6276202dc05d0a9a00742c58071040e11341bd80e108fe016a070c655034a228c32a8a61094e0384523803b113e0bca082c2b7172225f207fc05d003a01de173887e80b710ec1e884ad045a016c1d3405d85c20076038863d089a0d5400e807700ba138405fc0bf029901762bf85bf0a8a0d2424082e90762) (q (ReplayFast.packedGroup 6 0x12e034828b0666012c06e428b85c22132025c65500d604440af85230756159c0258263883e10743b7855082bf07640af407f866a0cdc32a806b00fe0b343c186d912a226b43d08189165616ac27f8a910c89044617087be809711e42818655089a148c2b383b100961e14052c2e10f82210c0818820809719542b3852307620cd419b804b00a20a7446780a5059a10540888a10846f22ac0f5c06b08b90006027865500d201ac02980010fda23c448b890903d624c40c0846709d62eb44da8337066a12cc2518237059a071c50584ed085e1be211bc4eb0caa01ac36c8951135a1e84114cb530c02164c0c441eb921201a448b88f10fda11e40f581771076134c11b838900aa1954035856b075608a411cc655075615ac0e3805500d60d8c51186f30dea1bdc07289ad129e25cc38686470c922f445058189078e175c278842d056108de47887ed122e05dc41d84d308f224241c480550caa01ac2b583ab03fa08a60b3851b0a421394214864915620f1a0fec655174907ae23c806900aa1fbc48b88f10fda081c32a833301ba07ac0e38307020620ec0b980f714b605a634e87c50dee05a20f5c47900aa1fbc3c2883b020621dc14a81eb0aca18520f5cba1043d0006027865500d2014c0e482370002240447187db120e2e7c37a8b1d164e07f41504001839201a4114800113e22612000c06900aa07243c2865507b611343f488ed122a08e420883f9000215dc0f580dd0466257c29286d90cca1224574422980d201540e487850ada19541ed806b089a0ccc19b833501ba08a42a681eb030228e414d84eb136a128c14582af04c601fc1b9837507b21e0c27f89a6855f2bcc56186e88517106420d820284c7072432a82bd176507ae2b686550ba6072410382c10fd223b443a883900021894043849f0c4e0f9c09dc1eb0b9201e4189826504c60c24146813b02ce28e20f5c1eb00620a2a114c56d0caa01ac11c818109d626d42518229055e116448d422986e60dc411488f4855f19542b681c900aa060451c829b066a0cdc1ed82af0fe2270c15ec2cd0b4e2842157c4eb00720af2150c2cd13060bca11cc7e911da24542088932846f013c0e4865500d2014c23c823903b210144858523046e115c41884d313c508de48584030b4e16ac32a8405046e1f6c4718901039201a419980dd05420abc41842a18caa029436d829b0f4e2ef45d9423980a6013c18581d900d219540e484570ada174c1ed84790a0601ac22683fd09a611bc06e82b70242278c4af82a102d605f430283770a4a149c29186d9029219943f8848d047111be2b686550ba60724157445782e62e92185c06908f20ccc06e81d90ada19542e985030392113418583fd055f134c4de89e3055e03142918777010e21e21fec7bb105a20cc208883c861701540e48784809f013c18588b087930a5451c430b8e02013e027830b11250e260ec89388207021c08142bd80aa13ac0c0860f0caa15a41d58b7d0bae1764101842b085e0d645d989c301ca0af21acca6f09461ce2101c5130eae0f1a081c4d3137a117c15780c506f1013e081804f04050c4631e82b304131174455420380ee211a0b7c2e110a1040e027810282bf0b8442e410385ba0ff2027c35902de01a4029804f0c7a0ebc15982090712227c08181b5038a21fc455882710ca13ac0698311114e2eb2081c8af0aee057c10388ab104e0f24432810304050e260ec88ae841322bc0ec82088417089c4764209844e22aa027c16f00a6082410580690c1e0ebc2b680550caa0b744458825112a057c0da81c5039606ec431857714320764448818109d62eb41968333066a03741898627154e1724513828d14ba013c4b4415f91161f1c307856d00aa19540ec8891030213ac51c8bad136a0a4c14d83370966128c1798bb30f42169c292815e84170b744424209823a0b7444a81d9112213ac40941d988f227020b7c05302de228c03488a5113e076443f87cb104e119c06988ab08f226f20ecc1d90c1a19543e5820a83b3229444f87cb03b105be245806900a60e2432a85690c1a082422c846b075613ac5d6803908de05ba104c0550c1a19542b48523089a140c23c82dd0f8e221444583ab0416209426982090c5e18c429a85ab078a115c3844209875615a43d082090e1a059c59983c684170eac0dd81cb02e608243178b2b177a14d42d5871916be082c33180e308e508263cd87a70ed61bec104818487130e24238848b85ba2222238c0550caa15a43068459075611ac0c084eb16fa098451c8bad136a175c259803905362ecc237c3710453082c38a4039807200ec114446b85ba2242233c60d02de11762758bac88b3107c5be8914871311e416e888900aa222c44287c70a0615a42918655089a18f41d581d9104a134c1c483f508ae1c243cd83c7165610a433285210a32121c0c5842488af18340f6876b088e15442eb866487eb0e042d583f51091111e244844908d90e2632a838906fa117a0ecc3ab00aa15a4291865502e628e4149829b03b212ac25f84470d321afc5b080f50436113e0f88968888f183432a876b135a15442eb8a91176619220ecc17300aa19541c48631070e1e6c3d3876b0df619d40c2816901ea07c45774053875a01ac00e892d00a601ac00e885700d6057600e822e822316ac1fc405380d6007449481c9120a) (ReplayFast.packedGroup 6 0x39e14a8b7b01d5038630c861b0c76171437340c185ba00e205dc4c90001021e572869680ff158c0ae404f908a224c2b68055009d01de2d785a90e3d013e0e283c880970e042d583c5168218ba018c6850e4210ca000c03101c200c442f80690062012c49a8001068a18f424d801d125a24d4027893f0ae601dc2a18627021101de1cc8a92809f13ac31e849b121a015432b81810fea23e448f83ab0ad6080c5be88b1085210ac21785d50bae15fc2778181065a2ecc2438a6f02121cfc2fb86750d920a3457b404b8062012c043892c809718f424d801c80630004034803101ce013c02580dd05c201fa025c2e10c7a0acc12488ab00ee07ac0c083af0b0e081c22686550a5e0cdc19a88a3113e1f2c2758227136a209c24f8a1b009622bc08d855d0f16177c06281170182052405d404b8caa060427589b5094612cc1d5813b0bae012c5a940538b82150a027c0e700620004034804f01ba014c03fc63d05660ccc10440538666014c03f879880a70ccc1d7865500a615cc2ae85d5029601ac252864682970ccc23580a58bd62612029c3330c7a049422e833300a611aa027c04f062218f41598249075e195419b8335108e228c44f87cb115601540c080a5115e15cc2ae8b9b1456151c2cf8148814b13ac1d5856b06b2080c5be842b085e2a32027c3af0caa02940358249009e01fc02985730aba175432387b50df61b8c4c28b2706c61fa447682c280ff07ac42c405383d601ac12486550fd223b44838933075615ac029807f0bb207cc0a5407f82fa05ac02a85cf0d0a1c8455186e112a21c3c3d083c5078e06241fd843280a708e40fe404f80d609241d7844d0caa0cdc19a804f0ae615742ea80530f7e213442c818109d62d4c4da87b50f5a1ecc25984a30df625cc3ac807e80a70ebc2b9855d0bbe175403582490caa05a40c084eb055e2d4c3da87b300a61c4438a416980d609243f488ed00a61e9c0c485a50a860526313839e809f0cd419b806b04921954297804f0f7e2134428885910ba060427583ab136a0984259813b0bae1914025c7b50f5a1ecc37d89730eb22ca45b5804a82771c644e1870300a210bc289875d0eaa19d43868bc9071e0f0a027c06b009e092432a852f0276060427582af136a12cc251814911c6242c02987a70f6a06245a985d7056227c434a41498caa060427589b5094612cc03582af00aa05241b983710e2a23d439d856b13910526275806b0caa014c23387a70f6a08a209dc06b049219543f488ed120e24cc02980550ad60eac389873f0eea1e9c1e281890c620fec22386650223164c2948550809f01ac12486550416089c3f4890710b2015402740a5875e02942b9855d0baa195423582dd111221145a987b5021f19d45e540a58c7a0494052845d08d5029631e812504921954235818105ba1f1c4428889108a225402a856b09d60eac5be83590406175c21580a4820705cc47540e78062021e4dd8000806318f41aa8031075a017e03580b480630004034803101ba0eb4035801d120a0c54035801d066619542d188730b8603fc2bf805f125628ac2ae81b50baa2aac4af405f80aa049c4be4031875a01ac00e822f00d60074281885700be00c4454405f80d6007447489110fca19542978177106e017c3d387b515a6062202fc06b003a195437d86e311f60d84439828d06260b340da8338806301ac00e890510ae015447489110fca0b0432a80ff0afe013c41b80530f4e14fc0c486311256169424f81ff1456150c2b0803100be010c10081e707be01e419e83130445014e32a859a809f05cc3c28a5b01ee071c0b44039856600744544001800200e4070885e8073013c000893b121a01a402981c9007224d40c086570242037449a8055127607243c28657030215b4160883f040e113451c829510f6021c312824702762a4a01cc56d00d201540e48785107e134c23c81c903b20c9c49f4001800200e445682e110b501fe594823f00971a4c14e40398002013c02980690072012c451823700d6092432a8337066a227c3e588ab030213ac4da84b3094601fc0e8811080ff040c073807e809711e44f0884680730004027804b02de01a401c81d1021e01a4035824905160522124c65510da24543d9818107b9052619a83370caa01ac254818109d60abc4da84b3094604460888b2b0b4e1e9c3d287350dc61d643498a0a82231c645d987c500a2296a01cc0690072043e0f584a8807301a432a810f051600e2087c06b10da05243da8609175500e603580390952060427582af00fe040e0be8655173e13ac21789e68073040c3f484eb0071040e25480e78ace0eac32a806b03022e7c2758b7d04c21d4c12485130bae02962178bb280970004027805302de1954035804b014a057c29183ab0ace098c03481d1037e057c1d58523051604440e785030caa01ac22680e70206037415b810f031218c459585ab16be19943468737088d040e23c82e10f82210c081879e81cf06fc0e881cf0caa05cc1b186f5129e25cc163818916562ef415d8796814b06fc0e881cf00d211e419980dd0222057c14585230756159c17087c11086040c3cf817301ce214c02880a481cf01ac07b8a5b0d3218240f6876b01ce11b2052c33512d2233c3e28a54809711e432a806902be148c2b383b10096115c05280dd056e103a052c4790149))) (q (ReplayFast.packedGroup 6 0x2184094835b034624f412e8bfb039211fc21d85890dc2142c4c0804714e611520d1ca350afe243c5178abf0d3606d40e08b69152a21f2094c0010312042c44c8be9126e22cc170886100d6110c0de88fd0ff6248c3fc844d14c204a424f84bd067e2104133826d04e60cf40d28b4d10fa243c12e82bf05f104b6096817d06ce026452d41898216113407681a30312188c310861f040201ac5f4891511da1fa446183e712fa0cbc19883f10dc228944c082e110b2110c4ab801d15fe041425386151386121429283928403042c0c488910cb227ea0d2ca61097a129c09481c1034a01dc16686830dc21b7c4c086d315da09420d2c0010b9a06940b5817d110d00762bf8589003a241a0d2c1c1046a275c166418983460cb40c4806b04120d6c3118a9d01ba0cbc198897d056e1b6437081ed144a2604221895713b2041400d8a3d14b603c425380df05b60b840b480f101c607ac2ee820b0402089427284fd15be02441dd80930349082e42e8a2f050108260c4862301ba0cbc19881ff8c4603744be89510f4218bc31884b90dc2260415b806b0db2019c0f6844303d6276408285950a6607f40b4c41d02d107f64be89510f4211143708981144a2c5c2d8817d047e27da0f5c68f15862bd20dec153037906260d1810b065a052e3e4844d0c42187c53180ff05c22a9c44488bd108a225402a856b0c220eac0c481dd14ee139406f814b0ca20b6c41285d503de2d2c241855683130eac308873b0eb61ad40c441a382160cb40d5832f066221fc452889f0f960794035897d0dc21884512898103460d6c30f8a63158a228c1f88bc901e203dc221895700a2041425389c30a5a25a20d1c87f12fa25443d086e113021b640f682b703ca29d431788270b4a18843e6844d0c3e298c56288a3086e052c27284fd148e07740d188ad0b6622ba0f2c87f17d222aa0e3c7a70f421b8c39682c7003e27620dec147029e2e0a0d5c62301b9068e152858b0bf9042e0008673065a042c32c83170c3e18840b782dd029b03b456287cd00fe03fc45188bd00aa22bc1d1819703ba13940a5814d104d052e21b84d70295065e1d5873b0a1e1ad445681898b8205de2bf8b5c82df0b740a4410b85ba042a0a5c6510a3a17a419e410b82960374198832f0c3e188456288a50f960fc40b788ab030212bc31887a70f4a1bec3ac83670a2a0a3421480a10d0a1c841738847011e10c44328b510b92042c456416f8c3e18845628331065e0b9c22186ef104e135c0b7816702fa211c28183f10f962294076803100fe03fc21b88a3117a147402a88af09ca15ac1d589dd03b905be423850307e21f2c45280ed00fe03fc21b88a3117a22bc2b583ab02de18bc2d2817706ce1bdc34e8a2e82ef1f2c44f88a5051a0a6c2fe812d067505be02a87a70f421bec3868b1d00620f1a0b4c41b15bd057635a83c682b710dc212851c829b12f45a5897f0d35052e00086230ce505261738846825b111459589c3097216ac31a41298e2e2bfa092c2dd10c9007e00f82cc8243026414e410984b20a8c2e3410395f603865bb8544819f198c3e281bd0589030600580030f1902b6303853c80d312e42d8403986c60d840b5817d052208fc33387a70dc603ea000c0010c7a00e4170806900032cfc000406980d218f4060863d06aa158c05a80ac817711ec51940a584660372034c0690356000203fc2e709c1013e0288968805725a45424001800202ec034802b05c2013c45580cf1309013e32b88aa805700ac5728000805700ac000863d00fd00ae1738000803b24c449385411121000605d800100d200ac30e80dd075e18f41aa80e10ac600740278103022e029408441178afe2c2450c861b073d042630c861b074a0f9a070c04f06920b7419288ab0cae2b1c1b180cf8de626b4067404f8c7a26ec05f402b81760004034863d0c3a03740708563003a00ac4288889121224140e48197120e11e426881d91216102c193402b8c7a03842b1801d0056215c08b847909a2186430d8109041900ae07080550056013c32b88911262072409d8785052a15f2027c04f03022b1c44887650b4621d2027c04f048a1bcc37a89ad129e261c5668930809f2244110804f0241040e31e80b5111d00ae02a863d01c2158c00e802b020611e4268812502ce05cc1ae85db0a4210a4096813b0252141441d413b839215b45788986825b224c49281210ada0eac53e80ea824b18f42b1801d020611e402a8125056e296a094c4d108f21182092c4d10c362c1c084c43702b6176a081c055111e24a448888e9056e07242b689870db21b8436f86e5144a19c417a821f043609a414d835d03462f244b480f48057140c02a863d01c2158c00e861d020611e4268810902ce05cc28d84e50c921ed437d86e315f204844a6898710ee23bc0154121928a2092084c7f306c5040e31480ed111e24a408181c904220bdc09040e192da03840844117814a2162084c1170211046e30c814c822f0474192812882130b7441382211155038607082dd08f2134408481170236186430d8461041a0b44096411b80aa209c0b980e7915a039c432411786462692084c47911710386076810901c2121431e89c1024a00741ab41098c7a15e400e890481c3140c31e8329003a215c4948055021221cc0738173106e084419280e082130c8c0f286191225) (q (ReplayFast.packedGroup 6 0x19fa030c44d00722fa41708859003a18543f488ed00d6006c00080610bca22f41d48069120e0f3422185fb051a0d7c0b580a512622fec0e486d90dc21b7c0f689810ce22b7c4ec806d11ca13dc1c58531082a1d2a052c3510bca07f42da862107cd01a61708859003a185407683b50909018601c8be905c22164226801d1266110c030816b02fa01a44988523039208cc0d5406997d201a4166894f17d20b34370898113b20df44ab84a7088624cc34d81ab059a1b844c08a3d0db21b945f4891500360adc11982f50a52150c58b85c3046221d2034c1b500b215ba030cbe9122a23b400d835f0b6e024c43a869b129e0a22024c94f16d20b341be81b500b2267c43a4039803625e44484007803e01fc07f8a6305c222f4003806914c60b8407f88bd0072001c030890b10a204cc024894f059a2fec0da81c112122624437404986ba298c170885101fe22f448584430e6e1a6c360804901e6037c0ac86e10dbe26044b1845508a60df431588a1121215fc077821f042e07bc2a783ed014903be0da81c1133e21ba024c16b088601ac281800101de012450681590dc21b7c4c0896308aa114c51e88e50c5613dc4508a4f0e9504ce48088e300360d7c2db886f01261a6c4a782cd17f606d44c4890881270a4c14d806b03d6110c07b80f116c2084c07289690cce14ac20a406194c60b8407f88bd0072001c03581eb038e01842a0809306ba02c441e89390afe04cc4a78b69059a0df40da81c1133e21e2099c0ff117a01ac0f5835d0162246c0b3805508861cdc34d86c101e6038c099854101fe22f449c857f1236015403581eb088618840ac86d90dc2260422a8453147a0e14253862b029a139423683b9033a087410f895304ee09c40da898f0b390536085814b8c3e0eca099c35d00d6173c35d8aa303721b8c10b81f70572069c35940b182fa01542b583ab002e10644ee81688127015452d82b703550186221806b01fe22f4170885310ba0eac03081670126139427c8a1f03ba18ac39f873704f21b8c5b4885b059a0df42bf81b50a9604cc2e0820c81272084085861f0c420832030c06b03d6140c00d800102de0d7a003c503003620943e4888b0f8e2224422889502960154221856b075618441a7834d068e0cf4049843f000e005c1af814d0de61bdc0f981ed0e1a11cc0728176802f0eac2b580550a0600040b5801712aa008c0f9821d0d7e1b1c0f6870f01cd008e1d581770cd61c243a781ed03ba239427b40178ad61b04385821d03e605da003c0930c2222241d58443108a2214445844d01da0a34149829510c601cc54480b100c2008c00380170496097c2d285c311261d6c0eb844f08e500e607f88bd05c2298c0cb803900d31bd44a781588073140c00d836306c205ac01c8851052607fa01cc06b038e00e420c841b123605a4429856b0e7601540ae403980360d8c0be816b06c2298425c84a700d607ac221803900d2253c4aa8b690d720b341638241070a068432d8a0b0d6e0a4c0e941c791ea21342b5805515b101a634d801b06c605f40b5836114c212e4253806b03d6110c000803900d2015414980f30b9e270c0718aa3038e06e4370862f1302165422a8385082901a639b876d14c2129c03581eb10ba0a741d581dd04de09ac27b85590e96071c0344197908a2254531888900aa15ac0cb86f30dea1bdc0f689550d3a1c340738a2e832f298c444856b00aa1f1c4458503003600041b18361163a05ac149866b0e9e0eac0bb87090e1607b44b981dd088a13da0bbc3c5078e0dfc0184069888a148c294863100d218ba00fc07f003e105c0f2401f86aa03b400f81e502a311fc30a858f05e1007e0f280010a060e8c00f816b10fe227c3e588a5114622bc22183ab02b21b6437081ed1302077453b89d9147a239427b80e3070a2ee200fc3a30a06006c000887f113e1f2c45188af02ee0d7c37986f50dee07b44a7895516d21a740ee82c711ca007c0a8874b09ed05de45287cb0a0600040b7c1590db21b840b781ed144a05440ee416f8756110c36c86e103da1dac512898103ba29dc5e480f713b228f447280e300a20efc2ee84f70aa61f9a0acc97d035501fe16e807f116105365bc835e80ff0b7403f40e782ce0eac0ee83c709ca10a44ab849f0a3901fe413807f003625e4455407f82de006c076807f0f9a228c02a81770c42187c562814d0216193c0b381590b921704073417781fe22f445783ab0746139427c8adf0e76065c28786b5158a22b42da81768403294c1e241fd8b8216042f94159821610dc0ac85f88217135c586401b8002042c00d812d86da250a094c2b714cd047e0b9811e803700041b6801a80b30704254401b825a01ac085844d01da188c310861f02522484197833112fa0adc1f888b10db21b8451289810886255c4ec8997093e006c0b3835b00b1006e221810b11f2247c3fa801b01e20b8442f8a2f15fe1a1c4b486fd0a4e0e3202cc2e100b104b60c4812c837b2d2c451418980020db2096c10b112e0b7408588b08253185c31188c88217000408581890ff2248c44c88fd00d62fa449b8129065e0cc44be82b711661b8451289810886255c0828a3d094e04b41ad801b01e2038c116893d034606961708860825b25f44a887a10dee0adc096862f0b2a07f2094c001031222cc221810b11322fa449b844d05c2) (ReplayFast.packedGroup 6 0x87a02ec14700dd013e30b801980ba024c422885f0c460374027882112fa254437b86e1144a1b643b58173056e01ac03b87bf10a6019400c824d167e21441d788bd14b601b4078885d00a2196406f80e50756216423c86151372159442d8523030a15440f78277053a16ec16d404f80ba217c31180dd0126211402788590032093442986590f7e0604036404f823a0174049884500ee188c06e87bf109a019400c824d08f2185426985650132216c027815f167e148c42889e303a206fc03983ab056e01ac4be810514aa1b64371844b0892039423486e504ea01fa039c16716ca292c30f820c809f017404c885b00ca11e430a856509a6188c06e8093108a0adc03b884d10a60cbc039835b02be2cfc291885113c607440df8a55009e296a039c05d0132216c03284d3023a188c06e8331065e019423c86150aca140c02e885f0126211403580770f7e21344298019049a001c0af8b3f0a4621444f183ab03a22ce4036810507ea05f42258072813326ec032409385ba01da03fc73f0eea2b7203bc84700bb0b8403b805d0c46037400c824d0f96229445888ab03021964036407795ca0192036c06d16d901ce15b806b0cd61a1c3a4865f098214ac224848d04661acc0cf86eb05f501b6198832f056e27dc0908a5a80930e7c2a440398e060e3a00cc07704aa18f403280770032208442187bf109a214c01c8845009201b423c885880730b7401c406d908626e442d83070b5a030c0394065800e0c52029c39f00a501260b98659096e0124032806d1365006630b801880e72cfc4288be5099a217200cc03900320b844214019807218f403b885f10a61efc00c885b0b5a0b74422830700fe0b74422801910b6001c42b857b0aca134c23c832702bd006600388570f7e2134429863d012616a42d78b3f0afe214416e857b108a21641d7806b0302196445e885d0756098438c806d1652006437a894f10cd01b60c0807300d9024e3df8853000e215c31e857f05ba15ec422807f90b2012602d804880ef0b8401c40738b5e16a415b865905320a4412782cf12be26d436c895109461b9437b8143138501b62d785a90cb2060403582990522093c16782cd0db21b844a881ed144a1d6437b85130a220d8c251833f0e3a053c391847501ea0ef421840498e6a196414c8291009219640c0806b0c1218bc3cd87a703da1bec1b18ba30f560cfa02dc6590c5e05e43d340398c2e001c01c8181115222c442388650cb2052443f805b06c61bd437b894f12e61a744f588ad0b0e286c4f588ad16d601ac45287cb113e2cfc45183af17922dfc45783ab04c218bc2d285af032a1c643c580b3019d016e4588659000e22a4432805b115a16b40e7858b167e228c1d78a6b115e2d545f2405b8b0e22c40358659000e22a459f88a3075e2dfc45783ab04c2016c30f86210e6a0e7c5e9405b9162219445287cb113e0a64148862301ba007c198866b00ee012631787a70dc60b1a01cc847000e22a457288aa803b07445db401792f601cc0484007800e000400b8937003a22645f4812c803b0b7400e4017800e000400e82dd113211341aa82e114c603fc430890f04ba15fc0d1816702e6210400b89411432158416b82d90072020c02489710216131c5f540498932109201cc57f01fe15742f38a190ff6024401c810b02ca12745f540398afe03fc2ae85e70ff6024450c89b914c613ec28b816117d617045158103056a008e12b8108802f05f40b580550a06000449187f90ad60eac00b829302ee2d0c011401d8002001c459401b833a08740f98968800f01fc052800702e6006c00082e105ba00e44488859003a012422185b7117a270443a83cd06da0d4449a85c9097a04a4524403980fe029416e82e1000e000401c806d06da006c0b984b10e621bd41af869b01ee026402d806b0e6e05a4347885f11f22fc40728b6105260752036c07f014a0b7401c800106da225a024c07f014a0b74170800702e6006c00088ed122a2244499885906da24d425e80490e62259a024c173178a19b4049403997d200e200ec44d1122241c42c806d003a2d2c024869a814b01fc003818902e6006c45588b10cb208ea03fc41700020db40738a6300fe0b84052844d0162217c486827b112d02c6531807f05c202940038bc50e661b8c33a80b11696056444440e794c6029403f86170afe0b8400380b101ce22244868bc50e661b8c0ac40e782e6006c5a580550d361a7c34e89550d6a1bdc1af8295178a24fc08c8b5c8163110c422885f097a04a40d540a585ba01fe000836d01da0d5403f8151000e105c45883a302e612f422181eb115e255c5c9889f10fe228c39980e501c604a453383ab0cea1abc15c8a1f1792123c08f407f800e298c45884bd0292255c3998675037901b649889070a822162034c0010631007e15b889a800f062403f8007112e007c49a88b1030201ac47c891f0fea006c170885f0b6e21ec22180690db21b844a88a2513021bdc1e98aff16c2083c51e835f01ca0a4c3338969162e1f14296899680d30b345fd81b5131224ea00fc897003e22c2030c6d90dc207b4387898101cd007e03587f5003603fc53182e1117a243442f893f003e0a5405885b6803f1134170885f04f615fc02a887b0232078a003c07f003e001c01c8be905c2216403086f5129e0b345fd81b500b2)))) (q (q (ReplayFast.packedGroup 6 0xb446e8615004a22d415b80650fa6234c44e82c505c61b8436f8809144a2604338806111b211fc07f841711a2158404c8055157e07bc4ab89d911be03cc0a28217097a0df404e8543030e170c1478868801f0734425800f11ae150403088d114c62362007c1cd1096019401288b5056e0b1436f8671113a0b8c4048b3f11a201542b6821b03de003c309802d075e158446e400f913a0b8c4048b3f11a207344258065004a22d415b82c50dbe258c2b6800f11b21f4c46988cd138200ac46e400f801e11e40ec88dd0a46020c29d4025839a212c03287d311a60094415861d11be22741718809059a00bc37088d1144a260451b88d900be236c2a088d703b2008c46e405f937211e45e288d6805f16240174025839a212c012808d0c2600b446e862300be0ebc50c86271069023644e82e310120734425800f0c2a15942bf85770b12236c46e88d10a82235c02a852303920eac56b808386fa118a02fca6308f6017a012c06b0582073431188e10152020c17880250146063c5254083839a212c00780830c2a2d8c2bf858911ae04ac46d408385c61f540078623015202c41f081cd1096184c01688dd01920bf41808083017a056c0618136810702a40468083056a033409b8413080e17f2066c0e90152062c0ab805f172e11941cd878681930b8c3ea800f0c4602a405883e301920d2c08982a9027206c40ab82da819302a41f0800f017a056c09f80c38f7a017a05ec1cd1096184c01688dd001e1f5405e80ab0872064c2fe830d00bd02f604881990bce06342ae40b1862601e409e830902260642054c4d709ba017a052c653060901de2b5818514d2086a030c89d089a140c16e888300be188c45a897d0dc22604030402d805a009a039c56b098500b601680658392019446d402d8c2a00bc4688073090211e4404802d11ad01ce08088d9005e234430a87d311a62334404848500e6236c166802b8a4601541d5856b00d61b6437086df03da1dac3878963156e154403a83c717ca2fb40f881f30b2610ac01540738a9a00bc468805506f6003c03688df00e60b344a881270f421694319407380aa127c16683ab0ad61b8438783c506fa1192036c05517fe0292017c61508f611fc46b88d9059a1b844c0802e80cb06d40e0898910d100860548085087a2f3a007c00f11a2162430a800f11a211ec23f80cf0042220a030cbaf04a5008602f88d711b20084017cbaf0162237a010c7330dc6188c4be88b4801f008446d800f00ee030c4dc400f8042236c00780fd1371003e007802111b60ed424289b88043227401082dd1106039c46b4021913a0b8c40482e1109601542b6800f11b200843e988d3119a033c44181c901de0b340b6817502fe1b8436f882b144a19c44b180c501e6019410d878704d6066c33389690d76041c5f6400f8202033c01788d7001e236c0788882805f202400788db0a061f4c46981d911ba227416e82e11106212c011c3ab00aa072403585670a46142c16686d90dc21b7c3b58a250e1e19c42a880f3078a0f1c0728381013e2cc4018400f8afe003c2bd88d6801f0734067889d110611342bf83b500421f5417180db01b2003c05e802f00c2213c0f385c30206038426b802280c30b8c404884b005a2372017c44d036a15fc417402d8ad601541668061157d0086016802f00422e6446d40218042009e067888280430b0403988df004200bc03688d901922344013802d01e2235c06880cd03b2202446e85670af6162c42581c900aa0b3436f867112c6087c4508287051a1694434826504be0bfc19540c988fe0322078c89d01cf0b842a0884a80e701b446c802f005a039c067888300e62272064c58916cd01ce1708a63109623442a0807311ad01b6067802d005e01b446f80e7110603c406680c90212235c415858b0aee1624258884b11ba23440e48443045503c603688df110600b401780e70a060414078410981fa1852078c82b1106202406c817501e1041606880b081cf236c33b857f0a9501b6017802d00da235c06a80d1019a220c415880902ea039c46d80f1913a03be1708b3f109603e446840e781be21a459f88d1113a0b8442581c1157d01b606780e700da00bc01680ef0a8e236a077c503089a220c02f80e710d20a9c31188b480db21a4257858b0afe162442588db00da23442d6827e81cf039c44e405f80be2382073c02d005e037c46d80cf11060b8442581c908861cac39986e3059a220a06fc57f133d033e16e889c819705d414140c388b62e6205fc277059d02d62d3862c816718bc31883ff022216c2058c06b0632185c05a40a58e2614bc33b857f16ba045c46e4099889a01ac47080b5146a02fa049c001125e001c40f4077839a024c04c88db0afe02ec468807711be029430c861b073e2c22052c6170c32186c1d288348127026404988da81330b4c0e6852f03d22f0c42582d3110600b40da80990202035a04cc2cd0dbe19c43708a25049a1f4c46980cb10122cfc468856d00aa019410d826b053d024e23e89b880ef212c40480771376236203bc2d3110606d416686e1144a01ac01687d311a623345178a37052e05b441580c50f0e076c434807711c226e422d85430b82157a03bc9510f421b644d686530c5e18c45b583ff0946142409a407388f2134422f406f840e013a036c8db10d2071442540658392) (q (ReplayFast.packedGroup 6 0x147401140fb8a32008a07cc521004503c60c5802281df131401140eb887e008a073c43b0045038627e802281b310dc01140d7899e008a060c4d3004502ee0c9802281531204011406588f2008a001c0030016000c03288110152234c00389110002248c014c0290115029e060802280f711fc011406585da234c000892300f6000e07080bb1022019401180a911a6000c32c80070302013c48880ef083a106c20c856b00aa080a032c0a9102201ac46980011246013c0378031014e019448040bb81ae244405d800701cd035e06b80d901d603be59f890081d701ac03280e79022038617188a481b3248c42982ef1022013c17588d281af18f4054809480cb107420d841900aa15ac1e3870903da1dac03240bb91a602a616f88a480cb0194302846c811321cc59f886e80cb106c20f855080b326e443b4047927623244c3885e800701ac0fc800f01260164001800b00ca00a604483ae8007003c00080590016008c03581f90126207c01480a9127a060405d88610392000c55f890e800707245f5847b000610d41eb80470a1502ee007800114b102a65f5800d00a500a624a802300d607e40078001103e024c02c80bb01ae0604014890f075e02a2065c001116502a652d88b300aa02a443040bb801e000449e806b03f2025440f802301ae02ec3d386e3019502ee32c8b2b17fa02ea06bc2b70c4e0372065c2c503920e7205dc4870cb2000447e87f912461c6405d89510dee2ca400087f911fa248c24387190176254437b86d90dca121c000862701ba0adc0a188b306a60692050c5150a22028416740bb8d72007204ac00f00020c644a14069885612cc28a4059801e000403581f90126008c40f8b3f121e016449e8069128615fc1ce8659030223f43fc89230ad6015403685c310fa07041e4406d80aa15ac1d586590302049c551806d09da2ca44c5828d04da17f4333842902a6080a036c6f70e1a2d7202cc00f00020e740078001004601ac0fc8093103e2cfc487818101f1008e06c802301120ebc213808301c1008e01180d90176008c2bf80d900b2170c34b8859120e01b423e881700aa22ac09382df11b2000449b82bf062e22444af8623118501b64dc802391560c5c448806d120e24c434b8859122a1fa41718023102d01b659f80d880b3110406588751156205c47687e900b2039c30980d705c221642138001000e0a5449b89270176241c1d7805500da15ac1d5821f0d821b1c367894f0e1e2d7407d83c5078e169439283f3012a10ca06bc8ab102e035c59f8927000e109a06bc8170952241c49880d700aa0b7c1d788d900020a5449b80eb010603a63608761050d039e45580d713721854498858b0016162442c8287120e1da402a86c901d60a5416f88d881c3000449b40db82362aba06cc92701b2109a03dc04300f6020a06cc0070196205a06bc0d70002109a06bc3191269032e17188aa80a3014451f402d89d6032a001c0030059005e0018016819f000c1bc40cd80060f7a064c003068d024600183428057000c1d040198006024200ac0010e9a005430b878e802b1e2c00a82dd0ef100560018629000e1e441ef83e907d600043a68019005611e423d80150de2060402a8a5b056e0322015c00300021d340038791058203b41ef837907d20fac231802b01ae127c26980150cb22ce4064c623117d00862a6802080cb286403240c183b20192058ca5100c902a60fd8064813b2354032408d8a9a102a045ca6b00c902265c68064810722f403240818a9a0e92036cb7f00c901165158064808727040324041938e019201ac54d040900c62a6837a801b15c4032400b8aee0192001c7cd05be0034001800b0f0e0004018800d0006002c30b874c806300c43ea82df0f9900c6040808b0112003402180c1000e27343fb87cd008a1f8401a80310cb21fac23c82e1014e07644dc82dd0f821f7403287ef00461f22018c00d0006002c000874d008603043fb80410f9a0b7417080190f922914020800d0182020c3d3862f0c620ffc389806d0fd602040458089000e27342bd856514122c744f687eb001a030402287e1006a00c405381d90fba01941d58b1a81071f5c3f080350df61b8c5048b1d13da0e9a036c0410102022c0448007139a02a402a8b3f0fb9010e17187cc80831f3404580890102010c00680030082002c4a583ed0ff60b6c1a080010f0d01960bd881b00ca217403680b080cb0274041816700ca24cc40d88dd000e24ac23c8207011a22541bd80a71372242c0b18abe8107206c46e800712560194499800108f2250403289330bb6020a04bc097078d030e2578630817b0cc4197888d0c6102c617588dc8147137c2df8a4080cb019446e809d85be22ba032c09d011a2254000894100ca217459f890b0146231c15b817b103606041b740a9856e2dba051c0010c462502032c20705de019204ec92b000e05ec40d4099874e0a72046c2dd115d020e310814a80db0004027894080cb013c40d401d803a0b32030c1750a15017e0c2896f17c900be00f82c4805b0e5c1c883ce80570fbc009800900220de422f402780aa04ea012c2cb0c0e0f2a007c027039a212c0328025116a0adc00788db0afe185401688dd0056235c59f847d08f2234440488d9075e01b445e855d11be23842ea8653058a1ea45a9402b801e236c0e6884b0afe) (ReplayFast.packedGroup 6 0x12644e8105115100561728014802f02ec494401581ee0b9400780010ce6038c310861f002a0394024401581b6185c00a80b50c4600a416e8068802b188c30f80e305d2188430b802906aa036c0258117024a0b7416a80bf002a004403484dd00f204fc09e815501fa021405580168097188c06e82e90052036c06a80c701a600542af82e705ba043c03f8b3f0095038e174862101ea187c2af80718022002400a406981ba0ba459f82e700fe012e41380e300961964458404b904e18444588071012227b43e5889f100a22b445180730ad20eac025826100d1038e37a897306d222c200ac0150f1901f61d585230c220f141008ad70e121c2c07181bb0396039c3b587610cbe01f42a8877d0b32140207bc00f05d2041c1ab40db82620d5c0328043024e0ba416e80cb05ce04c41ab806501b6201441381730c2a159459f88a300e60eac07b861f0d3e020435a8a5708bd04c61728243000e003a05dc0bb11b5032e16e80cb024d04be59f8092824f0b9400740db8182034c03284608007036c0014109849a0422092c9f50005005e00b80028247262400141179462000a087c1410005040e462800281f72abc001407980f2000a07ac5c9000502fe0ef8002816b0c84001409b8756110c25783830ace1144394872f0e5a07b43b586b512c61e840ee809b0782156c05a83f7017d03c640f80010a722022076c2ad000503960f08002813b170c0014041813a010206fcb3f121d034649e800111b503360ed80028177001c40c40678cb201ac03380bc813f22c400082df11bd025e15b8bf080ff013c3ff40738262211a028c09f012d00fe00d8899000203c200dc12f1006040c00d89b9025e056c449803f019a200c42280d100a2220a034c069024d01b614981f300e627b2034c659030201542d38b2b0f4e1e8433a876301ea039c5f240518cb222143e386230c3e18844408aa707e22f2c34d869d12e61bdc3188b2b13da282427680ba8037006c09788028073037c001401b81a2220c30980ed0206001c02782f1111e056c032847b005219640c088890ad60eac02a80fb00721754028801b01ea271434c40518cb2014438986fb1639006e44186590302013c003888f005215ac1d5805501f600e42f085d5110a18443e3801b00fe03942fe8429078e1c24386876b0eaa15442ab80690a5201b2072c883051a18845538a3900a6072c449407f875615ac087807e807317cc05784290192136c101401b80aa18441d5856b0302196400380e50a5607c42a887750ee61b2438787590436006c1e28069037600e2072c611025603940f987d881f7221407d85c90b72188455340e780aa15ac0dd81cb025603940f980e681cb038c331801b81ca045c149801a81f701541d5856b03021964001808f052a1bdc52e8a390d861c340e18051003500fe401803f00ca056201fc803007e211402782eb110500fe4018125007d03861558002807f033402a888f008621fc16f888301d2000c30f8621154e036407d85c901c2193401f40e981d2048a0adc617112d05664478125800e03c2081c2eb00de220a078c88301a30b7c43f40cd93fa222202bc6b50dae015a02cc3ab01fe11d422480e5024d015e02c80570cf61af205fc523007a2adc05f8550803303c400c40b390a206bc48440598aa2155413b81f4800721940ae800301da0b7c081400390e6000c09288628007219416f815d016603940ad8843167e21bc066887b00b221ac3e188690002196443e802901a221dc2bf80030b4a1cd431782930536260c04c40b382b6210c0ae8b3f10de0154066887b00d60164435815915d621a400081810cb221f407a80290d321a6c1d5856b0ed625cc13080b282b321bc43282df01a301640ae8055039221a40c0850a819b2bac43480010c2e21f2014c00b0051031606280d10199016602c88648113019430a405985be0574076886902060564439884300ca18542b280590a5e022400580550a460eac43282dd10c60c1c3c28ad71046057e1be80c108bd01660ae80ed020621cc032805882bb2004171886482b70bac177886910020566000806f10f902c603d80b082a709dc28041518a46159c55e414f87f60fdc1e0414b8b5a052a0a6c4dd09962faa0a5c1cf0049052603280928177128c09340198176006204ec0ef00f60272039c96b00e5051e10c80e794d20612048c33116e100fe04885f88043039c1e883d5004200fa0a1c94f14410446371807e82170b7c45440ef80f60eba040c0d701de2b12036c1f3059d003618c800108ee0c64000800f05ca0c64000800f001a0c741a4400d8216186430d8109022216fc30b8081001a150c20484010c760dac2fe4003800601b204cc003013102f600180bc8167000c059413b80062b6a00dc003003504e60018952826f000c5ed413580062f62099c0030f9d04b60018b5e8257000c4b441298006061a093c00313850486001871e823f000c335411980061a1a08bc0030ccd044e001833e806b06b401a410b8c3618642978aad0216044c30d86190a92151431d858508121f8a089c637137d044618c8001001d042e30c861b0a5e2ab41cf85ca8213004c1f2410785ba041600388048207200400388688007000c44582dd1149040603289b881f7036406b80fa80a70f84029407f8c2201fa07fc611047903f628181988047))) (q (q (ReplayFast.packedGroup 6 0xba400d847d00860b8c01180270052169c2064029835e188c00f40278106001a011c00705de0b8c174801b004607244234023800e0bbc17188470c7a002c003847d008618542b282e9003601ac17782e3004e227c29183ab0056008c22582bb007607cc0d782c50db21b840f6870f01fe053c438402380760eac291866300461dfc5f2875f0ed600a2015c38715ae0134423402380760eac291866300461dfc537873b0dae00a60a98550804f07c44234023827204d456a814e802f22a417180078012003c0058027000e0d940148857102a060400c807100aa142c004800b004e001c1b2802910ae00640e4803d002d001e004800f000e008a014c009001e01bc011c027102a202c0148009001e002c30b80230cb2006403887431372012c00b40298016009c00c802a804f00a40138049100900a6013862301ba185c00c800b0012003c1738015005201fc45882950cb2228c402889f00e615ac0c0808f00da0eac52e8a390dee06dc0e1870d00ea04aa013c2dd05c200a431180dd0012003c30b80190016006c03f80270f6e203c405881d12fa196403586d912a21dac37b87a1012227b427686310c5e047c25984a30242164c2948034804f0b84004800f003601fc31180dd056e185c00580270382011c4e9808e808f00240078029052a070400c890d00aa15ac02b40278012003c013857f0c3e18840298012804f002c004800f03020b8400d807f0c46037415b80190052185c01384e5009e175402d804680b31a744a88af30131011e035890d1276011c29186d90ed600d2027c61f0ca2188406480ed0025009e30b801b00160024007818105c201fc31180dd056e01ac01480190c7a013c030890d0fea23e449d8047004e01542b581af00fa1b6414d82930b260e040f6805880c3002c004800f0032188c06e82e1005201fc0c082b700b70dbc030404f80360374027805b00c319640c082b70fb6238c48480b30392261c2d38b9f12a21bd43d08b1d017a0d8a02dc18100360adc1b7404f921a011c2b583ab0221009e486802712750126004800f00de0bc201ec743137100ae3a18042803300240078b8b005610d430f801880572e2c004800f0c2e188c06e8b3f0016008c32c802b05ce01bc00d8033102900ae004800f00162cfc30b80230cb200ac31180dd00fe00f437a894f12e628840618364807b023c40a804905ba00bc00d402b8c462e2c06e80150036002430b802b0b4a2cfc005800f00b6008a015c5890bfa2cfc30b800b00122e2c14680150036003c011802b102a06ac017c4af0cb22ce2015c6590302188c4fb80dc80472074003892c80331884009400b80d2002400780610036013c103802f05e2002c011834d01920d3c06e80eb056e00ac4dc803d002e2064484805500320a1441d40198182006407c4057843e050c360403d8012003c030801b009e00bc005861f007900d62b58b948057019430980610012013c103802f05e2002c01180c90036003c30f86210c9e00f400980af0b82005a011c0570c3e00bc02780610036002400786230c42037400982b701b2008c4dc8819002e242402a80d7072a03e2011c009001e00bc30f86210026036402b8061009e081c178861300ca005c2e085430bfa15142f9840904fa00d4326802305b6055c0154071901e001c48240578c3e00bc027806100360024007803d8ad2072429186230c4203744c381b304661b6436f876b12c600f44078303000e015c482403d8ad20724291853b07f601ac5f6803c80af019406b89e2807b148c2b4803d075606142a881f10b2604b2017c04f00c2006c004800f05c602a402189990ad6015c29181c90c2e188c06e802f036608cc36f889f0f9622c42d385ab0892112c4b1805f02422fb412d4057815226e40c1404f8012003c027805710a20bbc407405780160024007804f00ae01c4041c2e305de211a038c815010e1ffa005c00b008603bc0454057889a0024007804f00c2006c02b80710ffe0b84024407185de02a44dc885a80af015c0a887690dc6188c2d04057809e06fc0e885670706148c22183ab00d6188c06e82b700ae182a02fc3ab039201ac0c2814700be01dc3ba877305360a4c2d585a7009a1b8c38882c50c121f14279846c80c325b403082e9002a0b9c00482dd00920024007807f005201944dc88ad013603a2030c617076d0026172861706aa006c00482df00c100260048355154a01a603d89fc80c318f40304011812e0372004c069076a02141768083017226e42bf800907c217042fe80d900e21d0a004c085017215fc17582c1016a1784310855f0156002400880cf013a150a030c061116102d616f8083010a02e42bf85f50b6a0452055c6210abe00240088109019e151a041c2eb05da0b7c1da80e10c46020c423828d038215ac01786df0ce2087c04dc0551009020e1d78082810b0bb416f83b5075e01e4041880507560724291856d00aa2b5c1c3807703e607c444f82cd0a161b84512870f01e60144095407985d61082034c2e50035018600782df001e0bac03488ad1166003c03c8061021501e642381c9059a1b844c08bae80c3211c0e4800f05da2cfc014880500e6188c00f81af00c216b418d800480d3003c16f88b300d2042c31080718c3e0b7c2bf8053158901a616f84af0c46007c4b04013802601c2025c6110135) (ReplayFast.packedGroup 5 0x26b43d08b5317ae18ba00ac00d002a2cfc006800905be01e4172803f0006001c40288b3114600b400588b101f61864031401585be209a006c2e5007e0b7c0018007021600341aa88b3000a209c187831f01ba22c4329803280230d5400f8a8100090036003800305be0b9401f810b001a22cc0d488b0801b000c08582e5007e1874008400380d2000c2bf8089001a005c001857f0205000e00b82df0052211c0068015007e005c16f80030216006c2a088a2803702e400b4003802e0b7c01480a7000602344564003802e0b7c0148847002e0b7c451801705be00a4053800d000622c400a803f00d6008402a88ad0a460724011849f0182209c16687cb113e020436c86e10cde01dc1d5859103da28942d581f303e200ac096801a8047003400a803f0392029c291806513c5006e23981710255005e0068015007e00a40108009000e003c0008093004e218449e8065014e2cfc2b481c90a46243c02a83ab0f0a2b5c0af8840801b001c00b80950052008c00685890062006a006c02905be211c16f80290046005c458800d05ca00fc53f88a305ca00fc16f80210ad6015445683ab0a46150456b810b06fa019408d845e8047029c08582e5007e00a400680b105be110c21088ad0cfa228a00bc023005e00fc00680a7000e0024049800f02160b7c05888ad002e228a017c009000e0b940218149001d008e01480070046032c01f40298012001c2c582eb001e02240494023801a0084004800700460b7c00780d10002024c4308b3f121e01540744023801a01ac00380290aca162442388a3004600bc45688b30ebe1cec29185ad029606bc3b580350c120eac31f846c805f258c011402980120b04178800d0062006c0148089021500a653f82cd0dbe258c011885102a2216a011c287115900362bf8027001e0b7c1758029001a0b944588023007d00a604480408047009c00782eb05be008c42340278012001c0808092804715fc018820700360b7c01188a280370024003801a80470b7c1aa81c100d600842b580550f960eac080810b059a2afc16486e10dbe051438789810ce201445e2821b03e604a2010c009000e03c200dc07b0041005e2d68383039e005c12086090c0a108c4c84017839e16b4399872f0dc6258c0568990801707044d04009800e0bb400780011475001e003800905d2006a004c61703560024007800705c6005c005802f116100660668122802f001c00b847d05c626e4456800705c600644518017000e0b8c1778847000e11f40218023030a1db43b087750dc6148c174801b0c2a15941718009001e072403b89870a7600dc06e83710c3a017c4584023800e)) (q (ReplayFast.packedGroup 4 0x2afc34f81b503921ad4068809d007201141be856b15c1004e0048005000e04bc007400b800e00140078001001a2104004881f002200fc00180930016037a008c00701950036002800f000e00043398007000a003c000839d00221bd44b9894f000e001400780010632250c01f80030cb223f43fc8aa3001a2dac099400d800a001c01f80110dea253c00680d1024606d41664011800e001400780010632250c01f806b0006196408e8009103e060447e87f913160d9c1368013011e2c7400880dd056e282404c81190db2254435286e50f4220a4033862f0b2e165417d8997016e0432008c007000a003406880190012003c04980010c4a189c008814d073e03142324013800a003c0008007073900360018005001e001c000831900120032008c6250c4e004a006c00f0002250c32c881f030223f43fc88b305c20b74430803f0392004414a8293001a1bd434d87530536262c00a805d00b2044c3d08b2b017900560e48055042a00942d585a70142128c167813b0a2500364a78bc10019004632c818113e5003632c894f12e6007409b40058006001c17282df007e0054006811d00220d544598005115a0c6c18f80a5013d003616f82e5007e005408e8011001a01e41aa8003000e15fc05188b3000a22c41b5831b0ca6070416286d912a2) (ReplayFast.packedGroup 1 0x7000a003c000839d000e00140078001001a21040018009103e0604008803f0016004c4878a3700aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724140 : (runProg 6 (evenMask 217) (s1724140,get4 s1724140 0) p1724140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h10 h27 h28 h30 h43 h44 h58 h92 h120 h122 h123 h124 h125 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3941,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z961,(R u101 Z1932 101),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z319 71),Z4018,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1169 71),(R u124 Z2268 124),Z3375⟩,⟨⟨Z594,Z4103,Z594,Z594⟩,(R u125 Z1483 125),(R Z2434 u107 107),Z3633⟩,⟨Z777,Z1724,(R u120 Z2685 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3960,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z998 92),(R u101 (R u71 Z1988 71) 101),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u7 Z344 7),(R Z4037 u27 27),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1210,Z2330,Z3437⟩,⟨⟨(R Z676 u30 30),Z4129,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1543,(R Z2487 u128 128),Z3689⟩,⟨(R u1 Z819 1),Z1760,(R u101 Z2736 101),Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3979,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1054,Z2059,Z3221⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4056,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1288,Z2351,Z3509⟩,⟨⟨Z705,Z4161,Z705,Z705⟩,Z1580,Z2583,Z3733⟩,⟨Z875,(R Z1839 u44 44),(R u120 Z2791 120),Z3900⟩⟩,⟨⟨⟨Z191,Z3998,Z191,Z191⟩,Z1126,(R (R Z2166 u105 105) u122 122),Z3321⟩,⟨⟨Z494,Z4078,Z494,Z494⟩,(R u124 (R u92 Z1429 92) 124),Z2375,Z3569⟩,⟨(R u71 Z746 71),(R (R Z1628 u28 28) u30 30),(R (R Z2644 u113 113) u123 123),Z3776⟩,⟨Z908,(R u101 Z1891 101),(R u120 Z2834 120),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3945,(R u65 Z23 65),(R u65 Z23 65)⟩,Z971,(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z327 71),Z4022,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),(R u37 Z2278 37),Z3385⟩,⟨⟨Z609,Z4108,Z609,Z609⟩,(R u125 Z1493 125),Z2439,Z3652⟩,⟨Z787,Z1729,(R u124 (R u120 Z2690 120) 124),Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3964,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1010 92),Z2011,Z3158⟩,⟨⟨(R u71 Z366 71),(R Z4041 u27 27),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1222,Z2336,Z3446⟩,⟨⟨Z682,Z4134,Z682,Z682⟩,Z1547,(R u57 Z2499 57),Z3707⟩,⟨(R u1 Z830 1),Z1765,Z2762,Z3880⟩⟩,⟨⟨⟨Z155,Z3983,Z155,Z155⟩,(R Z1072 u69 69),(R u57 (R u43 Z2076 43) 57),(R Z3234 u61 61)⟩,⟨⟨Z477,Z4063,Z477,Z477⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2361,Z3515⟩,⟨(R u7 Z714 7),Z1589,(R (R Z2592 u113 113) u122 122),Z3749⟩,⟨Z879,(R Z1844 u44 44),(R u120 Z2795 120),Z3904⟩⟩,⟨⟨⟨Z262,Z4002,Z262,Z262⟩,(R u7 Z1132 7),(R u43 Z2183 43),Z3327⟩,⟨⟨Z531,Z4085,Z531,Z531⟩,(R u124 (R u92 Z1436 92) 124),Z2385,Z3593⟩,⟨Z761,(R u92 Z1637 92),Z2651,Z3783⟩,⟨Z912,(R u101 Z1898 101),(R u120 Z2841 120),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3949,(R u65 Z32 65),(R u65 Z32 65)⟩,Z980,(R u101 Z1940 101),(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4027,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1184,(R Z2299 u61 61),Z3408⟩,⟨⟨Z626,Z4114,Z626,Z626⟩,Z1531,(R Z2458 u44 44),Z3658⟩,⟨Z798,Z1749,Z2700,Z3841⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3968,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1025,(R Z2034 u56 56),(R (R (R Z3181 u30 30) u58 58) u61 61)⟩,⟨⟨Z386,(R Z4048 u27 27),Z386,Z386⟩,(R u120 Z1227 120),Z2342,Z3469⟩,⟨⟨Z693,Z4147,Z693,Z693⟩,Z1556,Z2544,Z3713⟩,⟨(R u65 Z849 65),Z1814,(R Z2776 u56 56),Z3884⟩⟩,⟨⟨⟨Z159,Z3987,Z159,Z159⟩,(R Z1097 u30 30),(R (R Z2138 u44 44) u58 58),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z484,Z4067,Z484,Z484⟩,(R u92 Z1326 92),Z2367,Z3530⟩,⟨(R u7 Z723 7),Z1598,Z2615,Z3758⟩,⟨Z884,Z1865,Z2799,Z3908⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4007,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1141 7),(R (R u43 Z2193 43) u44 44),Z3335⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4091,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,(R u92 Z1441 92),(R u43 Z2394 43),Z3613⟩,⟨Z769,(R u37 (R u1 Z1666 1) 37),(R u120 Z2674 120),Z3789⟩,⟨Z921,Z1905,(R u120 Z2895 120),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3954,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z992 u28 28),(R u37 (R u7 Z1962 7) 37),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u7 Z340 7),Z4033,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1196,(R u125 (R u101 Z2316 101) 125),Z3432⟩,⟨⟨Z635,Z4121,Z635,Z635⟩,Z1539,(R Z2482 u128 128),Z3665⟩,⟨Z809,Z1755,(R u37 Z2712 37),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3973,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1046 u5 5),(R u120 Z2053 120),(R u125 Z3194 125)⟩,⟨⟨(R Z410 u10 10),Z4052,(R Z410 u10 10),(R Z410 u10 10)⟩,(R u57 Z1244 57),Z2346,Z3500⟩,⟨⟨Z701,Z4153,Z701,Z701⟩,Z1568,(R Z2563 u58 58),Z3719⟩,⟨Z866,Z1821,(R u120 Z2783 120),Z3896⟩⟩,⟨⟨⟨Z164,Z3992,Z164,Z164⟩,Z1114,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3280⟩,⟨⟨Z489,Z4072,Z489,Z489⟩,(R u92 Z1375 92),Z2371,Z3563⟩,⟨(R u71 Z739 71),Z1615,Z2620,Z3762⟩,⟨Z895,(R u37 Z1883 37),Z2824,Z3914⟩⟩,⟨⟨⟨Z293,Z4012,Z293,Z293⟩,(R u7 Z1149 7),(R u124 Z2261 124),Z3351⟩,⟨⟨(R u92 Z584 92),Z4099,(R u92 Z584 92),(R u92 Z584 92)⟩,(R (R Z1471 u30 30) u61 61),Z2411,Z3618⟩,⟨Z773,(R u101 (R u65 Z1692 65) 101),(R u120 Z2679 120),Z3801⟩,⟨Z947,(R u37 Z1910 37),(R (R u120 Z2909 120) u128 128),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3942,(R u65 Z19 65),(R u65 Z19 65)⟩,Z964,(R u101 Z1933 101),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z320 71),Z4019,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),(R u124 Z2269 124),Z3380⟩,⟨⟨Z599,Z4104,Z599,Z599⟩,Z1487,Z2435,Z3635⟩,⟨Z778,Z1726,(R u120 Z2686 120),Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3961,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1004 92),(R u101 (R u71 Z1997 71) 101),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u71 Z362 71),(R Z4038 u27 27),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u120 Z1212 120),Z2332,Z3439⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z4130,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,Z1544,(R u57 Z2490 57),Z3690⟩,⟨(R u1 Z823 1),Z1761,(R u101 Z2742 101),Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3980,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1058,(R u57 (R u43 Z2067 43) 57),Z3231⟩,⟨⟨Z472,Z4058,Z472,Z472⟩,(R (R (R Z1309 u10 10) u28 28) u30 30),Z2353,Z3510⟩,⟨⟨(R u7 Z707 7),Z4167,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1581,(R (R Z2588 u113 113) u122 122),Z3743⟩,⟨Z876,(R Z1840 u44 44),(R u120 Z2792 120),Z3901⟩⟩,⟨⟨⟨Z192,Z3999,Z192,Z192⟩,Z1127,(R (R Z2167 u105 105) u122 122),Z3322⟩,⟨⟨(R u43 Z497 43),Z4079,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u124 (R u92 Z1430 92) 124),Z2376,Z3570⟩,⟨(R u71 Z751 71),(R (R Z1629 u28 28) u30 30),(R Z2645 u123 123),Z3778⟩,⟨Z909,(R u101 Z1892 101),(R u120 Z2836 120),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,Z973,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z328 71),Z4023,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1177,(R u37 Z2281 37),Z3386⟩,⟨⟨Z611,Z4109,Z611,Z611⟩,(R Z1494 u89 89),Z2443,Z3653⟩,⟨Z788,Z1732,(R u124 (R u120 Z2691 120) 124),Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3965,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1011 92),Z2022,Z3172⟩,⟨⟨(R u71 Z368 71),(R Z4043 u27 27),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1223 120),Z2339,Z3449⟩,⟨⟨Z683,Z4135,Z683,Z683⟩,Z1549,(R u57 Z2503 57),Z3708⟩,⟨Z833,(R u43 Z1773 43),Z2770,Z3881⟩⟩,⟨⟨⟨Z156,Z3984,Z156,Z156⟩,(R Z1075 u69 69),(R u57 (R u43 Z2080 43) 57),(R Z3237 u61 61)⟩,⟨⟨Z479,Z4064,Z479,Z479⟩,(R (R (R Z1313 u10 10) u30 30) u58 58),Z2362,Z3519⟩,⟨(R u7 Z716 7),Z1591,(R Z2593 u122 122),Z3753⟩,⟨Z880,Z1846,Z2796,(R Z3905 u27 27)⟩⟩,⟨⟨⟨Z264,Z4003,Z264,Z264⟩,(R u7 Z1135 7),(R u43 Z2188 43),Z3328⟩,⟨⟨(R Z545 u107 107),Z4086,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u124 (R u92 Z1438 92) 124),(R u43 Z2388 43),Z3596⟩,⟨Z764,(R u92 Z1643 92),Z2657,Z3784⟩,⟨Z914,(R u101 Z1899 101),Z2850,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3950,(R u65 Z33 65),(R u65 Z33 65)⟩,Z982,(R u101 Z1941 101),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z334,Z4028,Z334,Z334⟩,Z1187,(R u101 Z2304 101),Z3424⟩,⟨⟨Z628,Z4115,Z628,Z628⟩,Z1534,(R Z2460 u44 44),Z3660⟩,⟨Z799,Z1750,(R u37 Z2703 37),Z3854⟩⟩,⟨⟨⟨Z87,Z3969,Z87,Z87⟩,Z1028,(R Z2035 u56 56),(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨⟨Z387,(R Z4049 u27 27),Z387,Z387⟩,(R u120 Z1228 120),Z2343,Z3477⟩,⟨⟨Z696,Z4148,Z696,Z696⟩,Z1557,Z2547,Z3715⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1817 u107 107),(R Z2777 u56 56),Z3885⟩⟩,⟨⟨⟨Z160,Z3988,Z160,Z160⟩,(R Z1098 u30 30),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3267⟩,⟨⟨Z485,Z4068,Z485,Z485⟩,(R u92 Z1328 92),Z2368,Z3531⟩,⟨(R u7 Z725 7),Z1605,Z2616,Z3759⟩,⟨Z887,Z1867,Z2804,Z3909⟩⟩,⟨⟨⟨Z287,Z4008,Z287,Z287⟩,(R u7 Z1143 7),(R (R u43 Z2194 43) u44 44),Z3337⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4092,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1447,(R u43 Z2395 43),Z3614⟩,⟨Z770,(R u37 (R u1 Z1672 1) 37),(R u124 Z2675 124),Z3791⟩,⟨Z924,(R u37 Z1906 37),(R (R u120 Z2906 120) u128 128),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3955,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z994 u28 28),(R u37 (R u7 Z1971 7) 37),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u7 Z341 7),(R Z4034 u27 27),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1199,(R u101 Z2317 101),Z3433⟩,⟨⟨(R Z651 u69 69),Z4122,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1540,(R Z2484 u128 128),Z3666⟩,⟨Z811,Z1756,(R u37 Z2716 37),Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3974,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1047 u5 5),(R u120 Z2054 120),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u65 Z415 65),Z4053,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1245 57),Z2347,Z3501⟩,⟨⟨Z702,Z4156,Z702,Z702⟩,Z1569,(R Z2565 u58 58),Z3721⟩,⟨Z868,Z1822,Z2784,Z3897⟩⟩,⟨⟨⟨Z183,Z3993,Z183,Z183⟩,Z1123,Z2158,Z3317⟩,⟨⟨Z490,Z4073,Z490,Z490⟩,(R (R Z1393 u89 89) u123 123),Z2372,Z3564⟩,⟨(R u71 Z740 71),Z1616,Z2639,Z3763⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),(R Z2829 u56 56),Z3915⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4015,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1163 71),(R u124 Z2263 124),Z3357⟩,⟨⟨(R u92 Z586 92),Z4100,(R u92 Z586 92),(R u92 Z586 92)⟩,(R (R Z1472 u30 30) u61 61),Z2412,Z3619⟩,⟨Z774,(R u101 (R u65 Z1698 65) 101),(R u124 Z2681 124),Z3816⟩,⟨Z952,(R u37 Z1911 37),(R (R u120 Z2910 120) u128 128),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3943 u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,Z966,(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z321 71),Z4020,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),(R Z2271 u107 107),Z3382⟩,⟨⟨Z602,Z4105,Z602,Z602⟩,(R u125 Z1488 125),Z2437,Z3641⟩,⟨Z780,Z1727,(R u124 Z2687 124),Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3962,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1005 92),(R u101 (R u71 Z1999 71) 101),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u71 Z364 71),(R Z4039 u27 27),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u120 Z1215 120),Z2333,Z3443⟩,⟨⟨Z679,Z4131,Z679,Z679⟩,Z1545,(R u57 Z2493 57),Z3691⟩,⟨(R u1 Z825 1),Z1762,Z2753,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3981,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1060,(R u57 Z2070 57),(R Z3232 u61 61)⟩,⟨⟨Z473,Z4059,Z473,Z473⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2356,Z3512⟩,⟨(R u7 Z710 7),Z1582,(R (R Z2589 u113 113) u122 122),Z3745⟩,⟨Z877,(R Z1842 u44 44),(R u120 Z2793 120),Z3902⟩⟩,⟨⟨⟨Z247,(R Z4000 u27 27),Z247,Z247⟩,Z1128,(R (R Z2168 u105 105) u122 122),Z3324⟩,⟨⟨(R u43 Z500 43),Z4080,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u124 (R u92 Z1433 92) 124),Z2382,Z3589⟩,⟨Z754,(R Z1631 u28 28),Z2647,Z3780⟩,⟨Z910,(R u101 Z1895 101),(R u120 Z2837 120),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,Z976,(R u101 Z1938 101),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z330 71),Z4024,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,(R u37 Z2285 37),Z3388⟩,⟨⟨(R Z621 u5 5),Z4112,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1528,Z2451,Z3654⟩,⟨Z796,Z1735,(R u120 Z2692 120),Z3837⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3966,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1013 92),Z2024,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨(R u71 Z369 71),(R Z4044 u27 27),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u120 Z1224 120),Z2340,Z3452⟩,⟨⟨Z690,Z4138,Z690,Z690⟩,Z1553,(R u57 Z2506 57),Z3710⟩,⟨(R u65 Z840 65),Z1788,Z2771,Z3882⟩⟩,⟨⟨⟨Z157,Z3985,Z157,Z157⟩,Z1076,Z2117,(R u125 Z3251 125)⟩,⟨⟨Z481,Z4065,Z481,Z481⟩,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z2365,Z3521⟩,⟨(R u7 Z719 7),Z1592,Z2594,Z3756⟩,⟨Z881,Z1849,Z2797,(R Z3906 u27 27)⟩⟩,⟨⟨⟨Z267,Z4004,Z267,Z267⟩,(R u7 Z1137 7),(R (R u43 Z2191 43) u44 44),Z3331⟩,⟨⟨Z546,Z4089,Z546,Z546⟩,(R u124 (R u92 Z1439 92) 124),(R u43 Z2389 43),Z3608⟩,⟨Z765,(R u92 Z1644 92),Z2663,Z3786⟩,⟨Z916,(R u101 Z1901 101),Z2858,Z3927⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z989,Z1957,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u7 Z338 7),Z4029,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1193,(R u125 (R u101 Z2310 101) 125),Z3425⟩,⟨⟨Z629,Z4118,Z629,Z629⟩,Z1535,(R Z2461 u44 44),Z3661⟩,⟨Z800,Z1752,(R u37 Z2706 37),Z3861⟩⟩,⟨⟨⟨Z88,Z3970,Z88,Z88⟩,Z1032,(R u120 Z2049 120),(R (R Z3184 u30 30) u58 58)⟩,⟨⟨(R u1 Z398 1),Z4050,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1229,Z2344,Z3483⟩,⟨⟨Z699,Z4151,Z699,Z699⟩,Z1562,Z2560,Z3716⟩,⟨Z864,Z1818,(R u120 Z2780 120),Z3886⟩⟩,⟨⟨⟨Z161,Z3989,Z161,Z161⟩,(R Z1102 u30 30),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3268⟩,⟨⟨Z486,Z4069,Z486,Z486⟩,(R (R Z1339 u89 89) u122 122),Z2369,Z3550⟩,⟨(R u71 Z733 71),Z1606,Z2618,Z3760⟩,⟨Z891,Z1869,Z2806,Z3910⟩⟩,⟨⟨⟨Z288,Z4010,Z288,Z288⟩,(R u7 Z1145 7),(R (R u43 Z2195 43) u44 44),Z3339⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4093,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z1469 u30 30) u61 61),(R u43 Z2401 43),Z3615⟩,⟨Z771,(R u37 (R u1 Z1677 1) 37),Z2677,Z3792⟩,⟨(R Z938 u27 27),(R u37 Z1907 37),(R (R u120 Z2907 120) u128 128),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3958,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z995 u28 28),(R u37 (R u7 Z1973 7) 37),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u7 Z342 7),(R Z4035 u27 27),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1205 u56 56),(R u125 (R u101 Z2322 101) 125),Z3434⟩,⟨⟨Z652,Z4123,Z652,Z652⟩,Z1541,(R Z2485 u128 128),Z3668⟩,⟨(R u1 Z814 1),Z1757,(R Z2722 u61 61),Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3975,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1051,(R u120 Z2056 120),Z3211⟩,⟨⟨(R u65 Z418 65),Z4054,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1253 57),Z2348,Z3505⟩,⟨⟨Z703,Z4157,Z703,Z703⟩,(R Z1578 u27 27),(R Z2566 u58 58),Z3722⟩,⟨Z869,Z1825,Z2788,Z3898⟩⟩,⟨⟨⟨Z185,Z3994,Z185,Z185⟩,Z1124,Z2161,Z3318⟩,⟨⟨Z492,Z4074,Z492,Z492⟩,(R u124 (R u92 Z1424 92) 124),Z2373,Z3566⟩,⟨(R u71 Z742 71),Z1626,(R (R Z2641 u113 113) u123 123),Z3764⟩,⟨Z906,(R u101 Z1889 101),(R Z2830 u56 56),Z3916⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4016,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1165 71),(R u124 Z2265 124),Z3372⟩,⟨⟨(R u92 Z588 92),Z4101,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u125 Z1477 125),Z2418,Z3620⟩,⟨Z775,Z1712,(R u124 Z2682 124),Z3820⟩,⟨Z956,(R u37 Z1912 37),(R (R u120 Z2911 120) u128 128),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3944,(R u65 Z22 65),(R u65 Z22 65)⟩,Z970,(R u101 Z1935 101),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z322 71),Z4021,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1174 71),Z2276,Z3384⟩,⟨⟨Z605,Z4107,Z605,Z605⟩,(R u125 Z1489 125),Z2438,Z3645⟩,⟨Z782,Z1728,(R u124 Z2688 124),Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3963 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 Z1007 92),(R u101 (R u71 Z2000 71) 101),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u71 Z365 71),(R Z4040 u27 27),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u120 Z1217 120),Z2335,Z3445⟩,⟨⟨Z680,Z4133,Z680,Z680⟩,Z1546,(R u57 Z2497 57),Z3696⟩,⟨(R u1 Z827 1),Z1763,Z2758,Z3879⟩⟩,⟨⟨⟨Z141,(R Z3982 u27 27),Z141,Z141⟩,Z1064,(R u57 Z2074 57),(R Z3233 u61 61)⟩,⟨⟨Z476,Z4060,Z476,Z476⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2359,Z3514⟩,⟨(R u7 Z713 7),Z1588,(R (R Z2591 u113 113) u122 122),Z3746⟩,⟨Z878,(R Z1843 u44 44),(R u120 Z2794 120),Z3903⟩⟩,⟨⟨⟨Z261,Z4001,Z261,Z261⟩,Z1129,(R Z2169 u122 122),Z3325⟩,⟨⟨(R Z514 u27 27),Z4082,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u124 (R u92 Z1435 92) 124),(R u43 Z2383 43),Z3591⟩,⟨Z758,(R (R Z1632 u28 28) u30 30),Z2650,Z3782⟩,⟨Z911,(R u101 Z1896 101),(R u120 Z2839 120),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,Z977,(R u101 Z1939 101),(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨(R u71 Z332 71),Z4025,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1183,(R u37 Z2291 37),Z3390⟩,⟨⟨(R Z625 u5 5),Z4113,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1529,(R Z2456 u44 44),Z3656⟩,⟨Z797,Z1737,(R u124 Z2693 124),Z3839⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3967,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1023,Z2029,(R (R (R Z3180 u30 30) u58 58) u61 61)⟩,⟨⟨(R u71 Z370 71),(R Z4045 u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 Z1226 120),Z2341,Z3458⟩,⟨⟨Z691,Z4139,Z691,Z691⟩,Z1555,Z2541,Z3712⟩,⟨(R u65 Z843 65),(R Z1813 u107 107),Z2773,Z3883⟩⟩,⟨⟨⟨Z158,Z3986,Z158,Z158⟩,Z1089,Z2122,(R u125 Z3252 125)⟩,⟨⟨Z483,Z4066,Z483,Z483⟩,(R u92 Z1325 92),Z2366,Z3528⟩,⟨(R u7 Z722 7),Z1597,Z2598,Z3757⟩,⟨Z882,Z1856,Z2798,Z3907⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4005,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1139 7),(R (R u43 Z2192 43) u44 44),Z3333⟩,⟨⟨Z551,Z4090,Z551,Z551⟩,(R u124 (R u92 Z1440 92) 124),Z2392,Z3610⟩,⟨Z768,(R Z1656 u128 128),(R (R Z2668 u56 56) u60 60),Z3787⟩,⟨Z917,(R u101 (R Z1904 u69 69) 101),(R u120 Z2889 120),Z3928⟩⟩⟩,⟨⟨⟨⟨Z35,Z3953,Z35,Z35⟩,(R Z991 u28 28),Z1958,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R u7 Z339 7),Z4032,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1194,(R u101 Z2311 101),Z3427⟩,⟨⟨Z631,Z4120,Z631,Z631⟩,Z1536,Z2462,Z3663⟩,⟨Z805,Z1753,(R u37 Z2710 37),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3971,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1041,(R u120 Z2051 120),(R u125 Z3193 125)⟩,⟨⟨(R u1 Z405 1),Z4051,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u57 Z1242 57),Z2345,Z3488⟩,⟨⟨Z700,Z4152,Z700,Z700⟩,Z1563,(R Z2562 u58 58),Z3718⟩,⟨Z865,Z1819,(R u120 Z2781 120),Z3895⟩⟩,⟨⟨⟨Z162,Z3990,Z162,Z162⟩,Z1113,(R (R Z2142 u10 10) u58 58),Z3274⟩,⟨⟨Z487,Z4070,Z487,Z487⟩,(R u92 Z1372 92),Z2370,Z3555⟩,⟨(R u71 Z736 71),Z1614,Z2619,Z3761⟩,⟨Z894,Z1870,Z2817,Z3913⟩⟩,⟨⟨⟨Z290,Z4011,Z290,Z290⟩,(R u7 Z1148 7),Z2260,Z3341⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4094,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R (R Z1470 u30 30) u61 61),Z2406,Z3616⟩,⟨Z772,(R u37 (R u1 Z1678 1) 37),(R u124 (R u120 Z2678 120) 124),Z3795⟩,⟨(R Z943 u27 27),(R u37 Z1908 37),(R u120 Z2908 120),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3959,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z996 u28 28),(R u37 (R u7 Z1974 7) 37),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u7 Z343 7),(R Z4036 u27 27),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1206 u56 56),Z2329,Z3436⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z4128,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,Z1542,(R Z2486 u128 128),Z3670⟩,⟨(R u1 Z817 1),Z1758,(R u101 Z2729 101),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3978,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1053,(R u120 Z2057 120),Z3219⟩,⟨⟨(R u65 Z424 65),Z4055,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1256 u27 27),Z2349,Z3508⟩,⟨⟨Z704,Z4160,Z704,Z704⟩,(R Z1579 u27 27),(R Z2567 u58 58),Z3724⟩,⟨Z873,Z1834,(R u120 Z2790 120),Z3899⟩⟩,⟨⟨⟨Z188,Z3997,Z188,Z188⟩,Z1125,(R (R Z2164 u105 105) u122 122),Z3319⟩,⟨⟨Z493,Z4077,Z493,Z493⟩,(R u124 (R u92 Z1427 92) 124),Z2374,Z3568⟩,⟨(R u71 Z745 71),(R (R Z1627 u28 28) u30 30),(R (R Z2642 u113 113) u123 123),Z3775⟩,⟨Z907,(R u101 Z1890 101),(R u120 Z2833 120),Z3918⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4017 u27 27),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1167 71),(R u124 Z2266 124),Z3373⟩,⟨⟨(R u92 Z589 92),Z4102,(R u92 Z589 92),(R u92 Z589 92)⟩,(R u125 Z1482 125),(R Z2430 u107 107),Z3632⟩,⟨Z776,Z1723,(R u124 (R u120 Z2684 120) 124),Z3821⟩,⟨Z958,(R u37 Z1913 37),(R u57 Z2920 57),Z3940⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724140 ok1724140)
