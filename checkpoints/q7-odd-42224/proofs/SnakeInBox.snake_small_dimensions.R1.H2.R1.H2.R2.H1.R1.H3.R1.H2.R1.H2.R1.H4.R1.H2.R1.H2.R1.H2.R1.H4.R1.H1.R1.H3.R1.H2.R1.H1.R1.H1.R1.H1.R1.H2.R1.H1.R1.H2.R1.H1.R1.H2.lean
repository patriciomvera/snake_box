import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2216566 : Store4 := (node (node (node (node (node (lf 155653) (lf 62125695639569) (lf 1958123) (lf 3539327)) (node (lf 29139004497941) (lf 106115691372719) (lf 8523833435) (lf 12215189544)) (node (lf 10671579287) (lf 132506252353741) (lf 3195163) (lf 14227767363)) (node (lf 10846892702916925472774) (lf 139103053717709) (lf 3391829) (lf 10846892702916925472774))) (node (node (lf 73735) (lf 169328347856932) (lf 8389501005) (lf 1105999)) (node (lf 10256777031044682629126) (lf 175926223028256) (lf 69826975096895) (lf 105565196386356)) (node (lf 53330676293657) (lf 1761367) (lf 3244331) (lf 14227767375)) (node (lf 792726454291169416) (lf 140202833862871) (lf 3318163) (lf 792726454291169416))) (node (node (lf 1946296333) (lf 11585104751532957909034) (lf 110621361578709332567638062) (lf 92369177608216)) (node (lf 10805780631) (lf 12027664488512300269574) (lf 3260675) (lf 1491023)) (node (lf 2617548835) (lf 1646745) (lf 3244351) (lf 126458065109076)) (node (lf 3288719403) (lf 1892515) (lf 3506535) (lf 3288719403))) (node (node (lf 2214731785) (lf 139100905971869) (lf 16175194289) (lf 92369446043676)) (node (lf 88521223397525) (lf 7315628109) (lf 3326221) (lf 131953878499386)) (node (lf 3557072931) (lf 53332555767885) (lf 3227975) (lf 138554572243056)) (node (lf 16040583343) (lf 1974503) (lf 3252619) (lf 16040583343)))) (node (node (node (lf 9518817198302440767492) (lf 106114751733905) (lf 7584194667) (lf 11274616839)) (node (lf 46732801155093) (lf 140200686117023) (lf 2072701) (lf 13423149096)) (node (lf 14966841503) (lf 5839167571) (lf 3522845) (lf 16107044931)) (node (lf 127005875314855) (lf 1826911) (lf 3539285) (lf 127005875314855))) (node (node (lf 1122439) (lf 169328347742228) (lf 139104396091627) (lf 14362402902)) (node (lf 963857191877664902) (lf 106115691421873) (lf 14093884496544902398014) (lf 13893009460)) (node (lf 106113677910169) (lf 12618104419007622332438) (lf 3440941) (lf 15033172047)) (node (lf 3959775267) (lf 8265145767599913156766) (lf 3490145) (lf 3959775267))) (node (node (lf 112710479126669) (lf 104466222637226) (lf 140203907735727) (lf 105563317338136)) (node (lf 50031738724379) (lf 1794253) (lf 3416479) (lf 15033876576)) (node (lf 11208532131) (lf 6376087579) (lf 3375425) (lf 123159664394326)) (node (lf 7449468971) (lf 23891640388) (lf 3457387) (lf 7449468971))) (node (node (lf 5436219409) (lf 35738356244527) (lf 1007699) (lf 105563585773596)) (node (lf 8117414157133615939732) (lf 1695823) (lf 3260687) (lf 13423345728)) (node (lf 29139809902597) (lf 53332555702301) (lf 3195211) (lf 29139809902597)) (node (lf 7583703087) (lf 1974473) (lf 3375485) (lf 7583703087)))) (node (node (node (lf 1409359877) (lf 3959857203) (lf 893035) (lf 1490951)) (node (lf 99516339658901) (lf 140200551866543) (lf 1711436586065690716) (lf 117659019165736)) (node (lf 35736342749209) (lf 1744981) (lf 3227943) (lf 1695944)) (node (lf 1384489) (lf 53332690001951) (lf 3490135) (lf 1384489))) (node (node (lf 13745036271621) (lf 103366241058964) (lf 62129856929895) (lf 15436144742)) (node (lf 18143619751945) (lf 106115489988768) (lf 17114710206) (lf 126455917625396)) (node (lf 106113677893777) (lf 1761481) (lf 3375413) (lf 16107044943)) (node (lf 129205167022243) (lf 53332555735073) (lf 3391845) (lf 129205167022243))) (node (node (lf 1302673) (lf 106115557187741) (lf 1657386792662171728) (lf 13892780056)) (node (lf 10404368998033204142098) (lf 128657491869900) (lf 3547567) (lf 17047142526)) (node (lf 1368227) (lf 14967070875) (lf 3506497) (lf 139652339056726)) (node (lf 91277957943850287122169894) (lf 195720318058532) (lf 3375473) (lf 91277957943850287122169894))) (node (node (lf 3422724115) (lf 69823350956063) (lf 8523800679) (lf 116558702215196)) (node (lf 2080595991) (lf 909391) (lf 3277079) (lf 117660629778496)) (node (lf 434213) (lf 68725718556701) (lf 3342667) (lf 434213)) (node (lf 4362477609) (lf 1925227) (lf 3473789) (lf 4362477609)))) (node (node (node (lf 4630618117) (lf 3959840787) (lf 925805) (lf 1105987)) (node (lf 116560313385109) (lf 1581121) (lf 16980345020) (lf 138549740404776)) (node (lf 53328528777241) (lf 1531270608053633044) (lf 3457321) (lf 15436677222)) (node (lf 1333091880732508196) (lf 105785658228184424664121374) (lf 3277149) (lf 1333091880732508196))) (node (node (lf 9740061023700435124228) (lf 12282282134) (lf 62129856897071) (lf 16912539772)) (node (lf 1261025489527685128) (lf 1613893) (lf 3187075) (lf 12483739706)) (node (lf 123708011454609) (lf 14295834777) (lf 3506485) (lf 17046683727)) (node (lf 1351139265060618276) (lf 1585320401457250336) (lf 3539301) (lf 1351139265060618276))) (node (node (lf 927837191354318982) (lf 139100906021021) (lf 1657386792527724592) (lf 126454038577176)) (node (lf 119857371906203) (lf 5436448781) (lf 3326217) (lf 116560715481146)) (node (lf 29139809902627) (lf 68725987057755) (lf 3195205) (lf 139653010145376)) (node (lf 11745452199) (lf 1612353545167495206) (lf 3482023) (lf 11745452199))) (node (node (lf 29138736029715) (lf 106115691405495) (lf 8389615723) (lf 131951865233436)) (node (lf 86441664369572614550798358) (lf 62128917192781) (lf 3424537) (lf 138551351017536)) (node (lf 11275640994) (lf 139103053766813) (lf 3260753) (lf 11275640994)) (node (lf 7583834161) (lf 13355992209000642732074) (lf 3383707) (lf 7583834161))))) (node (node (node (node (lf 286725) (lf 62126769446929) (lf 16040943787) (lf 10200743943)) (node (lf 46731190542357) (lf 106115691372703) (lf 8523833403) (lf 102265856147496)) (node (lf 14966579355) (lf 123709085556881) (lf 3277083) (lf 14362001475)) (node (lf 10847144907794593103878) (lf 139103053717661) (lf 3424597) (lf 10847144907794593103878))) (node (node (lf 188423) (lf 169328347856916) (lf 1024109) (lf 14227767303)) (node (lf 100615985504407) (lf 1441187619047604256) (lf 69826438225983) (lf 12080144436)) (node (lf 53330676293649) (lf 12618104422856248672326) (lf 3309867) (lf 14228774996)) (node (lf 1400875) (lf 140202833862815) (lf 3375457) (lf 1400875))) (node (node (lf 1946263557) (lf 11585104751532957909018) (lf 110621361574202983892762670) (lf 98966247473176)) (node (lf 1269787) (lf 12027736546106338197510) (lf 3285391) (lf 1695926)) (node (lf 2885984291) (lf 1008923978503880856) (lf 3277119) (lf 131955623329876)) (node (lf 4228259887) (lf 1925283) (lf 3539303) (lf 4228259887))) (node (node (lf 3288473609) (lf 864795044787683484) (lf 1007735) (lf 98966515908636)) (node (lf 86322065875085) (lf 13758931085) (lf 3162383) (lf 138550948364346)) (node (lf 3557105701) (lf 68725987057749) (lf 3260743) (lf 139654083887216)) (node (lf 1450033) (lf 1892553) (lf 3449251) (lf 1450033)))) (node (node (node (lf 1335431) (lf 132504104607889) (lf 68727060930667) (lf 11275395112)) (node (lf 29139004465157) (lf 105015911309487) (lf 1711436586065690716) (lf 11274936360)) (node (lf 1318945) (lf 6107603027) (lf 3440927) (lf 16912449603)) (node (lf 127005875298467) (lf 53332690034775) (lf 3359063) (lf 127005875298467))) (node (node (lf 1237127) (lf 12617949348) (lf 139104396091597) (lf 15033171975)) (node (lf 1253401) (lf 106115624304816) (lf 14093884496544365527102) (lf 116560312827956)) (node (lf 123708011454623) (lf 14967038103) (lf 3457325) (lf 15034081376)) (node (lf 7181131819) (lf 9371950412022486253726) (lf 3514795) (lf 7181131819))) (node (node (lf 253969) (lf 104466222637210) (lf 140203773485231) (lf 10201096216)) (node (lf 32437673615379) (lf 1925325) (lf 3449251) (lf 15436529766)) (node (lf 11476967587) (lf 104576584825608357357961242) (lf 3408193) (lf 126458199326806)) (node (lf 4228243495) (lf 23891640356) (lf 3162479) (lf 4228243495))) (node (node (lf 11879587985) (lf 35738356244511) (lf 1007667) (lf 10469531676)) (node (lf 8117414157133615890572) (lf 663631) (lf 3326223) (lf 12885549120)) (node (lf 3557105701) (lf 68725987057693) (lf 3244363) (lf 3557105701)) (node (lf 35737416622121) (lf 1974441) (lf 3391869) (lf 35737416622121)))) (node (node (node (lf 2483101701) (lf 3557187619) (lf 8389501035) (lf 1491079)) (node (lf 117110136316053) (lf 140200551866527) (lf 208915598770268) (lf 123156577386536)) (node (lf 53330676293663) (lf 51132995510293) (lf 3375401) (lf 14228717652)) (node (lf 26940786663433) (lf 69825498701855) (lf 3539287) (lf 26940786663433))) (node (node (lf 22541666164741) (lf 104465886920854) (lf 69826572574827) (lf 16107044871)) (node (lf 10330320810210796666888) (lf 565315) (lf 17114579134) (lf 131953475846196)) (node (lf 123705863938193) (lf 1761433) (lf 3391797) (lf 16107823216)) (node (lf 128654538793122) (lf 1585320401457348688) (lf 3424613) (lf 128654538793122))) (node (node (lf 1433759) (lf 139101174472891) (lf 1657386792662171696) (lf 116558433779736)) (node (lf 10404369013426501148690) (lf 1679437) (lf 3178761) (lf 105565599039546)) (node (lf 1400995) (lf 122060556427418) (lf 3522881) (lf 126458870415456)) (node (lf 11879702699) (lf 195720318058532) (lf 3408241) (lf 11879702699))) (node (node (lf 1812127763) (lf 69823216705583) (lf 8523800663) (lf 117658213859356)) (node (lf 4228112407) (lf 1827023) (lf 3326231) (lf 123158187999296)) (node (lf 303109) (lf 105181121531399715726917660) (lf 3178833) (lf 303109)) (node (lf 3288670225) (lf 7449976939) (lf 3506557) (lf 3288670225)))) (node (node (node (lf 4630683653) (lf 1482805) (lf 68727060930637) (lf 1638407)) (node (lf 1237015) (lf 35738356162593) (lf 139104060407996) (lf 139649252048936)) (node (lf 53330676293661) (lf 12544200348022960848916) (lf 3522857) (lf 16107765872)) (node (lf 1333091880732508168) (lf 105785658228184424395685918) (lf 3162463) (lf 1333091880732508168))) (node (node (lf 92919001391241) (lf 104465886920854) (lf 69826572574767) (lf 17046683655)) (node (lf 1261025489527668744) (lf 5704884293) (lf 3195139) (lf 12886392896)) (node (lf 8265006124671624773784) (lf 1745049) (lf 3522869) (lf 17047347326)) (node (lf 1351139265060618252) (lf 1585320401323032608) (lf 3359079) (lf 1351139265060618252))) (node (node (lf 1187857) (lf 106115557138589) (lf 16175194349) (lf 131951596797976)) (node (lf 1286173) (lf 6241755205) (lf 3178765) (lf 117660227125306)) (node (lf 2751766563) (lf 53332555816989) (lf 3227973) (lf 131956831289446)) (node (lf 16040452267) (lf 1612353544697462822) (lf 3359091) (lf 16040452267))) (node (node (lf 46730922074131) (lf 106115691405487) (lf 8389615707) (lf 138548935098396)) (node (lf 10805829787) (lf 62128917192721) (lf 3473689) (lf 139650862661696)) (node (lf 1368103) (lf 139103322218709) (lf 3342673) (lf 1368103)) (node (lf 7583703057) (lf 16040960235) (lf 3408255) (lf 7583703057))))) (node (node (node (node (lf 548869) (lf 106114751783081) (lf 1925291) (lf 10201653272)) (node (lf 29138736029701) (lf 140200686117047) (lf 8255266875) (lf 105564391079976)) (node (lf 12819095703) (lf 132505178579089) (lf 3391773) (lf 15033172035)) (node (lf 100616656707747) (lf 139103053652125) (lf 3473749) (lf 100616656707747))) (node (node (lf 319495) (lf 1387137825643986964) (lf 893005) (lf 14228185172)) (node (lf 118209782161559) (lf 1441187619047604256) (lf 14093884496544902529118) (lf 13423247412)) (node (lf 106113677910173) (lf 12617996332616565440534) (lf 3375405) (lf 14362001487)) (node (lf 3959808043) (lf 140202699612375) (lf 3408225) (lf 3959808043))) (node (node (lf 5167620109) (lf 11585104751532957843482) (lf 140203907735787) (lf 12215058456)) (node (lf 32437673631771) (lf 630851) (lf 3326211) (lf 14228570196)) (node (lf 2886000675) (lf 6376104027) (lf 3326271) (lf 138552693194836)) (node (lf 7449485359) (lf 15705358498) (lf 3359083) (lf 7449485359))) (node (node (lf 5435957257) (lf 1135012671898730652) (lf 974931) (lf 12215091228)) (node (lf 121506572230805) (lf 15906611405) (lf 3211535) (lf 139650460008506)) (node (lf 2751766533) (lf 53332555767837) (lf 3342663) (lf 139654889193596)) (node (lf 3288719401) (lf 1892521) (lf 3187075) (lf 3288719401)))) (node (node (node (lf 1327238) (lf 1080969475564880040) (lf 7584194667) (lf 12080021511)) (node (lf 46732801187861) (lf 105015911309471) (lf 208915598884972) (lf 13892911144)) (node (lf 18144022470681) (lf 5704933395) (lf 3359011) (lf 17046683715)) (node (lf 127005875364007) (lf 69825498701915) (lf 3408215) (lf 127005875364007))) (node (node (lf 1368199) (lf 12617949332) (lf 131957302051020) (lf 15033491552)) (node (lf 18143619768341) (lf 106115624304800) (lf 14093884494345342271550) (lf 117659824472116)) (node (lf 88521223381137) (lf 1761493) (lf 3522861) (lf 15435874383)) (node (lf 10994736881380318601250) (lf 1843297) (lf 3539297) (lf 10994736881380318601250))) (node (node (lf 385041) (lf 104466155389082) (lf 8855513644349823500462) (lf 13423018008)) (node (lf 50029859659795) (lf 1794255) (lf 3482023) (lf 16107618416)) (node (lf 1351843) (lf 14967087323) (lf 3440961) (lf 131955757547606)) (node (lf 7449468967) (lf 195720318058532) (lf 3285391) (lf 7449468967))) (node (node (lf 7674638256168252833928) (lf 69823350956091) (lf 679987) (lf 13423050780)) (node (lf 1302559) (lf 647239) (lf 3211543) (lf 13893107776)) (node (lf 2751766533) (lf 68725718556749) (lf 3260747) (lf 2751766533)) (node (lf 62125695688745) (lf 1646761) (lf 3416479) (lf 62125695688745)))) (node (node (node (lf 4630585349) (lf 3557187603) (lf 8389533805) (lf 12885426183)) (node (lf 117110136348821) (lf 140200551833775) (lf 16980476124) (lf 126455112319016)) (node (lf 18143888220177) (lf 1531274456545771588) (lf 3408169) (lf 14362935382)) (node (lf 26940786647049) (lf 52232909938719) (lf 3359067) (lf 26940786647049))) (node (node (lf 22541666230281) (lf 12752183462) (lf 62129856929839) (lf 16107233392)) (node (lf 1261025489527685140) (lf 581699) (lf 140203706269886) (lf 138550545711156)) (node (lf 123708011454621) (lf 1843413) (lf 3424565) (lf 16912449615)) (node (lf 3288637453) (lf 12986944728738600452128) (lf 3457381) (lf 3288637453))) (node (node (lf 1695903) (lf 103916399665309) (lf 13577312605488510795824) (lf 117657945423896)) (node (lf 102815008792731) (lf 5436448837) (lf 3211529) (lf 13423296570)) (node (lf 1351717) (lf 1810525) (lf 3547567) (lf 131956428636256)) (node (lf 11879702695) (lf 1892455) (lf 3441009) (lf 11879702695))) (node (node (lf 1220629) (lf 69823216705567) (lf 7986798679) (lf 123155772080156)) (node (lf 6375596055) (lf 1958095) (lf 3375385) (lf 126456722931776)) (node (lf 3557072901) (lf 139103322218715) (lf 3211601) (lf 3557072901)) (node (lf 7583703081) (lf 7315742763) (lf 3539325) (lf 7583703081)))) (node (node (node (lf 4630814725) (lf 29140480991253) (lf 8389533805) (lf 1638535)) (node (lf 47830433718291) (lf 1441187619047604256) (lf 139104060407996) (lf 12215287860)) (node (lf 35736342700049) (lf 1531274456545656852) (lf 3162411) (lf 16913072252)) (node (lf 1333091880732491784) (lf 105785658223678075989245982) (lf 3211615) (lf 1333091880732491784))) (node (node (lf 900812294652502150) (lf 104465886920854) (lf 69826438324271) (lf 17046757502)) (node (lf 10268893333) (lf 5704818693) (lf 3227907) (lf 1491011)) (node (lf 8265006124671490523280) (lf 1843401) (lf 3359035) (lf 117661971955796)) (node (lf 1351139264657915916) (lf 1013431976714698912) (lf 3408231) (lf 1351139264657915916))) (node (node (lf 1140957193) (lf 139101174472885) (lf 132507192107217) (lf 138548666662936)) (node (lf 10478164982626875818004) (lf 7315497029) (lf 3195149) (lf 123157785346106)) (node (lf 3557072931) (lf 68725718605909) (lf 3162439) (lf 138553901154406)) (node (lf 12819226791) (lf 1892519) (lf 3391859) (lf 12819226791))) (node (node (lf 46732801122323) (lf 106115691405471) (lf 8389615675) (lf 139648446742556)) (node (lf 10805829783) (lf 12396644407632502292496) (lf 3490073) (lf 1638467)) (node (lf 56627600613411) (lf 139103322218701) (lf 3277139) (lf 56627600613411)) (node (lf 35737416572945) (lf 1941739) (lf 3441023) (lf 35737416572945))))) (node (node (node (node (lf 548899) (lf 132504104607919) (lf 1941613) (lf 10469212167)) (node (lf 46730922074117) (lf 140200686117039) (lf 8255135803) (lf 11274838056)) (node (lf 14966579351) (lf 132506252353681) (lf 3490077) (lf 15435874371)) (node (lf 100617059377319) (lf 8265136760400524181660) (lf 3490133) (lf 100617059377319))) (node (node (lf 581639) (lf 1387137825643986964) (lf 8389501005) (lf 14362001415)) (node (lf 118209782210711) (lf 175926222913568) (lf 14093884496544902529086) (lf 12080242740)) (node (lf 123705863954589) (lf 12618104422856248672278) (lf 3391789) (lf 14362992726)) (node (lf 7181033515) (lf 140202699579551) (lf 3440993) (lf 7181033515))) (node (node (lf 9887797112474236461060) (lf 11585104749883086422042) (lf 140203907735783) (lf 102264782405656)) (node (lf 32437539397651) (lf 12175328519692063703106) (lf 3350935) (lf 14362787926)) (node (lf 10699336765825203077155) (lf 6241869851) (lf 3350935) (lf 139652204838996)) (node (lf 4228243499) (lf 7315431461) (lf 3391851) (lf 4228243499))) (node (node (lf 5436088337) (lf 1564735) (lf 974899) (lf 102265050841116)) (node (lf 8117288054694580748428) (lf 8707854109071898083468) (lf 3244303) (lf 12885450816)) (node (lf 335909) (lf 68725987057741) (lf 3162443) (lf 335909)) (node (lf 4362477615) (lf 15503794345) (lf 3219847) (lf 4362477615)))) (node (node (node (lf 872488965) (lf 1080961229026295952) (lf 8389501035) (lf 12080701492)) (node (lf 46732801122309) (lf 140200551866551) (lf 208915598884956) (lf 116559507521576)) (node (lf 35736342749213) (lf 102157552558725185994768402) (lf 3211559) (lf 1638479)) (node (lf 8486285992611741450374) (lf 69825498701911) (lf 3424599) (lf 8486285992611741450374))) (node (node (lf 1122313) (lf 12148048020) (lf 1957999) (lf 15435874311)) (node (lf 18143619768329) (lf 106115624206496) (lf 17114710238) (lf 123157382692916)) (node (lf 106113677893785) (lf 1843415) (lf 3359023) (lf 15436734566)) (node (lf 102816082649251) (lf 53332690051153) (lf 3375461) (lf 102816082649251))) (node (node (lf 9961593105864873607174) (lf 106115557187765) (lf 1974385) (lf 10201194520)) (node (lf 50031738740763) (lf 1925339) (lf 3514795) (lf 16912924796)) (node (lf 11476983971) (lf 14832853147) (lf 3473729) (lf 138552827412566)) (node (lf 7449600047) (lf 23891312676) (lf 3309935) (lf 7449600047))) (node (node (lf 1812111379) (lf 69823350956079) (lf 1666398940255895602) (lf 10469629980)) (node (lf 4228128799) (lf 778319) (lf 3227927) (lf 116561118134336)) (node (lf 3557072901) (lf 51132995575837) (lf 3293515) (lf 3557072901)) (node (lf 62126769446959) (lf 131956832010408) (lf 3441021) (lf 62126769446959)))) (node (node (node (lf 2483134469) (lf 3959840803) (lf 7584194637) (lf 12886007872)) (node (lf 116558702772373) (lf 140200551833759) (lf 16980476092) (lf 131952670539816)) (node (lf 35736342732825) (lf 1531274456545771540) (lf 3424553) (lf 15034024032)) (node (lf 10920688686960707141640) (lf 69825364418591) (lf 3490139) (lf 10920688686960707141640))) (node (node (lf 9739988966106397196292) (lf 12752183446) (lf 69826572574823) (lf 16912449543)) (node (lf 1261021641035644936) (lf 680003) (lf 3162371) (lf 139650057355316)) (node (lf 106113677861009) (lf 1745097) (lf 3473717) (lf 16913129596)) (node (lf 1351106279309082636) (lf 1585320401457348640) (lf 3506533) (lf 1351106279309082636))) (node (node (lf 1695919) (lf 139100906021045) (lf 1657386792661942320) (lf 123155503644696)) (node (lf 120409073885339) (lf 6241787981) (lf 3227913) (lf 13893058618)) (node (lf 2751766563) (lf 53332555817045) (lf 3178821) (lf 138553498501216)) (node (lf 16040468655) (lf 1612353545167495238) (lf 3457393) (lf 16040468655))) (node (node (lf 15944596496403) (lf 11732696719070832476190) (lf 8523849851) (lf 126454307012636)) (node (lf 6375858207) (lf 1712209) (lf 3408153) (lf 131954281152576)) (node (lf 99517145063587) (lf 139103053766869) (lf 3244369) (lf 99517145063587)) (node (lf 4362477585) (lf 7449960491) (lf 3359103) (lf 4362477585)))) (node (node (node (lf 1105927) (lf 1387137825643986964) (lf 7584194637) (lf 1695751)) (node (lf 47830836387863) (lf 175926223028272) (lf 2089087) (lf 102266661453876)) (node (lf 53328528744465) (lf 120960574849172) (lf 3195179) (lf 17047289982)) (node (lf 11342766245) (lf 140202833862875) (lf 3277151) (lf 11342766245))) (node (node (lf 1155085) (lf 1531963) (lf 69826438291503) (lf 85772107743256)) (node (lf 88520954929289) (lf 11953868503918561476612) (lf 3252619) (lf 1638582)) (node (lf 1335331) (lf 1843353) (lf 3522875) (lf 123159530176596)) (node (lf 1351139265060569100) (lf 1925351) (lf 3424615) (lf 1351139265060569100))) (node (node (lf 5435957261) (lf 139101174472861) (lf 16175194321) (lf 139648178307096)) (node (lf 10478164982626875768844) (lf 5167947789) (lf 3244301) (lf 126456320278586)) (node (lf 303139) (lf 51133398294557) (lf 3211591) (lf 139653412798566)) (node (lf 16040452263) (lf 16040911015) (lf 3539315) (lf 16040452263))) (node (node (lf 15944596496389) (lf 140200686117051) (lf 8523833451) (lf 98967321215016)) (node (lf 14966595743) (lf 12396716465226540220432) (lf 3522841) (lf 1695811)) (node (lf 56628003282983) (lf 139103322218653) (lf 3375445) (lf 56628003282983)) (node (lf 62126769446953) (lf 15906726059) (lf 3506559) (lf 62126769446953))))))
set_option maxRecDepth 524288 in
private def p2216566 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3c25a41d785ea075a054c02b0151063e016818e87570bd422643a985e60eaa01ec2f3075100a6014803c9187076c46140e581ca21e2480c8af091d21ae14282ae89d313a402744ed801221ac27648ff86c6123a47ec285096923ee044879c897712ec004453f8aaa14fa29ec5f90a7923e61cf84b2848f034412348f78f3a23d629885db8bf2176a053c0a7046d23ce1a684b2901b203411148f19152123a30bc617103123be02c802b11db00b411948eb82d61902474c3fb0961239e0aa83ca91cb09fc12448e3886e0f62470c477091d237e25c855689d3173427445bb8bf216ea46ec7850449236e112851903312366184831691af18c400648d581360c9a469c28305020162468c2091015206640c8234919f0a5414b8058902b05c41e545878b0e205424948cd891e11a418a48cb86120ca2464c235030e01640518236918f062411c48c588ce119446048c3880606ca400c477095112de2f284b70011156e2f0855a89af178426b45eb900217aa460c2230f671ecc18b48bf8aa60a8245ec47d06d6123a2b8c571058d22ee04484fc917302e444082a6916f05ac0ce44fd817613f42d58539044522d60c3823490bf22c442f848e916716d41e548b186c60c5a457c469062d22b6112880d88da0c5a28cc80d0a3122ae24888a990be0c5a453c3eb082a1d8a452c48d11471f4422c47e3830a1f8a450c1190775207624585b5903a16d22f1c81509f913fe20a848c89f3178c27c44d189a213fa272c4e5009d1ee63dc80ba8127024c116489f812a08b244ec419099313242a544cd899a146244dc04f0ae6179427145b18832132626485b0913305243f1478d8f1a067228bc5e30a2d225e04d88428f6f1f641dd478d8f1a145a2b5c56b058d16063db8580912b05ec0cc4893824202d2448c4190795223e0ff82a6911b022418c40bf817e0682445c185046915b60b2819c89870b1c261856c911316ac27e4887847208d404d8267110b02d4441c29d11031e3427c45b18b620f2a3e6c46b08ce1f3243fc1210fba123243ec0890451162e2fc858a90f709e41254879869e036243bc13704120aba43ac24f045521ce027827709d217342a1487180d601622fbc5f70bf214c2437c3c10019159e105820700b1075e03581d700b112e625c8567058d21b621b838f095521ae2f384ba90d3080c17d8458827b11dc246413b8276014409e44ad86120c9a255c4ad08c612aa433c48304812196233846b0951218e3c1822090c31e5c151485f8bde160e2f18582851b11ac24740d581aa0a34125485d886e114242dc4070939216604b822c8ad315a41634857837e141e2038494899f133c28342938422089a148c291052601621d0c3a1096509f60d7824884f709ec13e4855871e12a2429c091045921461c1884f84b21262426c28b0465212e211849287eb06dc0df83f5035921261bf8498908f0dfc422c2610931210e133823690830e0c41fc25f093120f63e385e8907709e411b48398f660c6241bc259049520d6147823690671ecc11348318b6a133429b82288a0b17b4282482f8fee08a2416c151001920ae2038355092920a622384b08fa708a4299c7d30a65158e2e685628edf1dbc11747d389921f4a413c47708461232412c371104711f4247482188d2123a40fc285046d20762ec85f090370a142584819830a003213ec27d00b1205e2da85d90b09203e0c3880e902b16ac2f94813801a20460c28238901f0a04119480d899a14da284c4d10a1114ae2ec852a9017081402c48098ba6201e2f685b0900b05dc115480384ba08aa400c4c90b4a0eea3ffc30906311fee27685018bce1402293c5ed0a4d14d63fd85348c6b18d400647fd8c2e1dba3fdc5e30a511fe6307800c843f0a7410f87f78ee6152a28fc5e70a3d1e6e3cd85048feb189439180588fe7185c00647f18c3a1dba2d9c5e30b651fbe12e84988f9b1f3414f47ed8f8e168a3f5c10301b11fa60a6822a8fcf052400647e5809e0b1c27285e70ad11f8e11a8239020a02a23f0c38309311f7e1c484b28fbb1e5c15347db876e1f662a885a98b5616a23ebc3b70fab17ac2f685a48fa7152c15347d18f2a174a3e7c7c70ba11f3625387bb8f7617da2dfc5e30b7d1f2e1b2811b076d1f2608d82a28f8f17e42fb47c587ba08d22ddc5bb07b10d4e06b83528f870e3c1db47c1822e0a9a3dfc3270bfa163e2f1858e8f7b101c24b47bb8bf2152229dc4d10a751ee629987b78bda13da3dac28509651ece3cf85388f630dc424745db8bb611ba3d7c04f0072138c2f284d289d71594263c04f098e13aa3d6c17104411eae03a822c8f5308443d3c16b04411e9619987148f47048415047a1899617ba3cfc4cf0b0d1e7610882228f3717b42a5479982420a8424787978a961e562f685ea8f270cec3894307860e0ef23c8c5f90b751e3e0a683c48f1b178c2a6478b8012013c25d85e709c91e2610886d5051e1afa25fc465062d12f600484bf09791e1e110878587961e0e29b87818bb216d23bfc21104411df62c4829d0aa713442a9477b86ee0e0416847798bda16023bbc009058e12f42f0856a8eeb097424b44cb899614d2262c009098e13123b9c5ed0a65049e099812700b11dc622484b08edf05dc006476d829600323b5c379070a0b421b4c2f906d20eea3b4c35b07160eda3b3c1f9053d) (ReplayFast.packedGroup 6 0x14364ab87bb054111be141856685ef1d84106c3e90e39014636786e30cba11bc028871d0df20bdc3b2833d04190bde0ff87c9041f1d741f1871c80a31d14227865d05ee1d941428237055e08d40ea820f00a21c7419880a885ef24740b389810e3a120c39a870b0c6e0f8c198875d0e9e10dc2388309071e225c252857f0b5e17ec18c87cf125a143415d82bd042e08643bb420d8eae1be40ff8121054e153c297854d0a2e13e42a58527089e18e439b894d005e261c03a822f02aa06640bd8419046a11640df8295119e0bdc01f820d00d9261e0ff8121054e26162a68517110e05ec4bec1670331236e0a485c6912f0e3c239858b0f8e12b444b88eb12f911be36786e30cba1d1435a808908de1be40ff853302422602237c2110cba02242378765050a0abc0f1816b11b6260e0bd823493031d5c4bfc33d0e3925f61f1875c88df0844044816b044a14ec482848308dd25ee288818288df0c24239846e92f310dc23884a4925b10241e547cf86160d5c18b42e784ea12a215cc2b905cd18963e784528c0b181436c86c50c4a1aac1088163125a08824bbc16308321e1a4bac7f7044125ce229897184ce10bc25846258c4a25be3a188df87d21c4a312c6d90ca61c84380849904ba09840fa86ef0ce2045c153854b0a9a1544293880709f2145c2d4894d00661c4c198833d0e7a1cfc20c81670ed20da40dc83cd0356237c15f46058c0a18924b6c3cf0b7216dc29d879f044a11b44464967837e06e402381ab0972136a302c9670c0925963a989650e95137e2ad84de92d71b844b4c3e90da9259e0b5892d10f925763ce826d12b92596184893092c7008c01080b692c305ac1e5495f911a006416f80468a6714cc3ce495d8fee0a824adc5490f8e12aa4aac1630fa524fe13782710981189649f862512971acc4a3c3e90d491896312849904ba24e637b83e90dd118963028625129612641308939067a07c44a381170cd924e61a1894107d21d543a6867903e20c2449c82a692970cbc198849904c225040f88947854e153428b894a927f181449f89550d42126412f866312b225443568309128e1aba4acc3310d49255649f860509320974489825d04c219a44aa833d0dd1255637883090de6251e20c81671262205e40b83ca927f181449f869f128e152c3bc86d5067a0cc436e86db09320c2413089310ccd251e0ff849904c20a9c08b8666927f181449f89470b9625524abc48304da21524aac1ff054e04844a9c6af12a30cf435249498d520b424a3c49903fe113c13089471291253e203861c929b06740cd815502f608bc11c8075013602da4a5c66d02ce045c041893a92930a7c153826704da045c11a867d092a12c41ef81df07f60eaa082c235047204140544947892a101c4a2c54b100e18724a1c3d507dd250609081170ce924fe34e8625893209843128664927b1b0c168493b833205ec44349398a961de449844f58b1613d22d8c1670b6124de11b823903ba05240c749359012114a499c85b079524c60418365062d24be241885491d7120c48f46058c8e1814475877f125b14dc3c085078a0e0f2a495c3e90c9922661ab83610ae11f26241826d053e1eec48f46058c8a181432189250f92192412e822b113205e23e4c7c91253195c493c33d0c991f261d6834307d20f8c32d865903ea10640b383cb0b72201c2a985d308a610bc21b865f093212c413082670f9218fa492c3310c99248e21d84c08f6f1edc1514921886615a242ac47310a9247e2388437094d247603a80830cf6246e12d822c89f713ec297845892330e341c987e4922f00d408f80ba828f06a40a341f383e601040df4915861a0c5a489c3310dd12446483890f8a961dcc3d3490d8112088a485c2f90fc924260aa822a920f07c414f49058e9e240e198871c913b0cc43364625810607c408b82a70a961de435f833d06621b24363836511b118760b383ca8c3307d422c45f982ce22422f6c3e30ced179e44080ba8bcb014410745e18e0a1ca4315878a8bbf07bc20587e48bbb0a3c12645d98426085425e45d7882a1a5a2e6c4bd084215aa2e5c16711391726316800c8b8f18e400645c58c0a00322d5c61300191686312800c8b3718a400645978c7a00322cac60b0019164630e800c8a8f186400642c385da0b0a160c2ed05810b0e15a82c285830ad416045458a8e1512279c54709e513862a384e089b3151c26c42c78b420b1a004c5cd001115e62e685788a23178428844ef8bc213ba2b0c5e10ac115a62f385688977179c25d45598bce156226ec5e709b9013e2f2804e8afb17942e5451d8bca14722aec5e50b3515562f2855c8a37155428d452d8aaa14b2286c5ed0a19139e2f684e689c716ac271456f8b561642285c5d90a1514be2ec85d687f317e41fc434b8bf20d2a0e8c5f903a1051e2fc814688df177c237450d8bba11ba1fcc5c507f1142e2e483f889cf171c1fc434b8b2a0d2a271c59706950c3e2be830e858f15bc16341d18a5e07420a3c50d028d03e628580f8809f138c02744c189ce013a004c4c100111ebe01087ae830700940c14181804a0602187c2b7061d1106178844085ff0bac17f444385e2110a1cec2ef07390e661778398857f0acc15f4039804200e201bc021006d0b0e01382c28583009c16042fd85d60bf21cdc2ef0735028601180a0889b)) (q (ReplayFast.packedGroup 6 0x22445847d78fae123a534c53b04411f563ea848e945728ac2d2483d907a04f2533c77b082a1b8a52cc47114b1223e090888e93ff08bc0aa89ff0795299640389ec94c70e3c1c8887294c3105409e4a5f886e27f252ec77b13da1b8a52dc18b0479290652087a294b310dc1eb47bf846a08e4133809b0f7e12aa52bc04f09b6011a52ac203054d294e15288a908a9293623f8a4c93030c24191440988122602528c123054d293e21b891f095611fc48c4a4d89021f92525c481094929263c8898292170bec485498393060f623bdc77b12d5291e19b86d4948b071c439477b8daa1dec1f68682948705c43e94a418fee088a51fc41908a528f62168a3385ca1262515c779062d27760b189dc8ef710643bd4a23810208a23bdc6d50ef61b4c0ff8a230dba0f8c36f861d0b7216cc2a985d508a610bc21b86e50962099c4b683410c8d25b609082a48ef728ac4b6877b07aa27a419b83ee92db28cc5118a3912da1a0c51dc3ed068528c61aa849892db28cc51c86d912da191c36d8a3109320d5446c85850f021ef430e477b92da28cc5118a3907d21dec1a1496d92d628e4323825f0cce097434f808102e225b251cc3410da928de23489f093d30fb436a480b946e27a4469812510160aaa51bc131146b08241584a3386621b52518c0890d3e09743d54a2f86120c5c19187790b1928b63b9890c94571b7c1f186d494530224513c171045128961fe842c8ed302243b4496d92da08a22c0c117062e160405a4a23867a1b523bdc49708521dec24c4a21864e13d405a477b8dae1dea50fc119016928762b785c08f1b1e341534a1b8aa61e8a50cc6b908fa1b3a50bc113054122ee09088ba915314bc2a7482581060dc44548824942b1e5c2464a1385421fdc47d4a1183ba077c25845e7810a1f4c15380130bcd15fe0ec857e941f021441c80bb09ee1dcc3bc8225003a2232506c175044920e60098015107115fe0a781b280ff01fc2bf420f820e02a203fc07f041d20e641c822480ff0644106807f07aa0cf41f74a0990fa25b629b8781112124b616085610ad51da60b5896c89d70f641eb817f09d515fe505869889d713ac160407f8d9e1d5c106876106ca046404180ab0e6a1c2c31b8a0b0d3215fc50683bb0e3a0f8c198874f141216242c2853b09a21e0405a807f01361da435a8937045d1da617c816b044a24b42ec87690ad515fe106865d00ea1d5c08c836514161a6450687350e1618dc3b083bb05f61c741f183310eba1d3c50484750afe16243c884d1016a01fc04d8237047205ec0ee83d9031e10e409f8a04941b16943bc8a0894170fb438e4a0991b2241203fc03300fe02ea503c4110c390e562b583950981281604f809d0f15280e3ee84929403096c33349ff8f0217c424949fd827a27ee3e8845293ab10540b5887d0a6e1dcc265852f0a9617bc4ea49f989f2169a4fbc415092527d64f6842313e71e042f8848c93e311cc1c784a488a312343e8845093df10540b5848d0f42088243fc41510fd27b6211861c8f8307fc3e0410d818a043406e49eb86c6122c2f785b311ce08aa4f4c8d30559279e35283e30d611e661b1879893cb1f74247487f88fa07fc43f49cd8e5227324f1c1f110fd27860e681c50331277e22284ae93bb260c0cc424788da0c3412349db82d608a24ecc1f1136d275e0f5826f053d0e5e2b585610fca0e5c16049d583fe114c4e5848d09260a9c14f847908f60db408881cf0fc905b640382bd02da0f3a4e9c47d09fd2746207848c887b10f425349cf8c661c243f249cd8c561c143f249cb83fa272608e82a6938f1e5427f49c5856e0acc18a49c392c626343f249c188620f5a237c2b108de0ab24dfc56d097926f608e84c093770b041ed456d806615b24dcc469090a121c16d8570936f04841534165837206ec0b28046882f105c20483c70ae21314186807b0631226e44d82fc936b07fc14f49b38e460b424d8c16b10f9045601a81150175253e403894e935f07c415349ad813608da4d5c81b0d3926a62ec856a82b7056c1e549a7897a24fa4d2c035023a02ea490c45912420bec27249a3829208d24d0c11b05410d161a283170a1f0b6c287499f84da241a4cec357076d266e01180210171266616b82d50639265e4448551054107b60f681cb039e06641e38452932b15c426282170bb5264e17582ef07710b6e18b82db0631143e261859906e5060e28781829323052411c434b861603241af83450695263e133891e931b0adc1598318931707ac134829e81eb044407a80b4868b0c2c1a2831693130c2c1ab838d069513b627680a0930f0adc2ed42e789060e4c173492188b2114c17c892092e7120c139843b094d17fe49685ff079d257618685da8bff0aec2b4405180a21a642ff8680929b1a341684605811225722ffc94d0d06181433f89870c0a19fc320868f0d120cc419e86910d260c2409085ff0d36126424a8261080e19840fc89310b1216142a9852f12e60a8a4c3c7ef0d09260620b856a8bff0c244ab838f08e617fc2b785a9064e0edc04d836504721984130822b02921652302c68f0c8218144a6c8970d2d18163448605129a1a12475c26d11d52536044833d0d26048448ec1f90a65225e1f486888c0b0844344808906620cf40b886910d26089c18485390f3e24c424c825f0cc10146302805105ed) (q (ReplayFast.packedGroup 6 0x1e1a590c1f102c606e258fc16b12c21e0e3c1877e90c705ac431896086a70de41a94b1d886e1a9458dc1f912692c5e17a82f3095e1cea1e1c3c3162d2c66543817110c50f0e12c844f1466125c1e1842c962f2c5c1e0875d0d6a2c6c12886f91632054411a86ce926b106449a4b1b962e1ad41e0875d02a6092458c86f904f21b3a58cc41903f21b3c1478765086e24d258bc255100924d649a8a86962b0d8c5014b13853e2c463cb8826961f03cc05a4af395e60f2a586c7430d66196c4b58754961708a404785d8961305ac35840af815e066a583c4730d5925ee4bd893e960b10dc4fe4b038d2e05ac3594b018d6607fc33f4aff8d2607fc3aa4afd88ee215257dc081022e1f4a519ca33092d2be6231848c941b1dcc3ca828d0445022e04585d8878f022450683c704492bde044831695eb01ec48a4ae995d208aa579c437126900a6014806c95e305bc2ec4aef899617bc413449b8852126a576c3e90d7d22b63bc88ac95d7054c2d54ae9829a16aa573c14b0b552b9606b824a95c70ffc1244ae186f2126256fc49715060de4214893c95bb13a427880a0958f2b1c0b5846b0442132c2a689d8958f05ac38087210c4629dc2a589d894ef1dcc3ca8229044229dc5634aa9805621ba4c6c091155105660b4815909790d162198344925b0d940468309118116061bb8494823f00d408f4345931a0d121cbc2b5072d0ece0418580848f0c2c1234323856a24b2033c36308ee123c2f487c713e2162c1848473071e0c8c2f78583062a17cc2d48855039e12b407982f100460edc1d980670982158416182d5009e15cc21b82fe932b0acc4ca45df8406177a08fc2fb023d0d161778344872f0bbc1cb4a8593262a12123c469048d298e1778a6294db0bc4536490b85d6242a2c3c2ef0b0d28160118a049073023c41c439585de0e521a5c487069524661778918925b0bbc49644b7856612da4e7c731139d1f8e0c88050842f002c3f14147842e051a4c4c48113112b6e04a85a095b302442e249c186160c3426289c095af053c0c749c18aca15c416089c08b030dc42c045198a32088256ac51b03312b4e4028596925b0e3c1c6892c878f05841e34ad188322a1c404885c949309e45244acf84f208d2566c187051608d2524c2531491202e12f880a951f079c5474acb80560032564c17711ad2b1e2cf877a958b222c2e24ac3851e12c2016c25500592b061848371010622aa55fc4b3095e07841d582cb059e0fec24a849704c20e1a557c2cb155d2af614b80a8841f08dc10784b2957720142e34ab9883205c446e48cd8ef21e544664ab382aa27ca016cab3091900ae015802d047117ae08c836b0bd52ade08085dc943b061c14a8234865311d423483db143a0ca24f9c41513e62a5a3fcc88b0ff1292611b810110f527a607e80a88ba311c421b841513d2114c1338a490ba11f4620a836308a61f442454ab582360d9451549e988ee27a2559c47d0b091ff63fe822a956320142e44aaf859e0e1a4fec41513f92ab61158aab82ee166a31cc3310c712aa612a822c954f0dc44784aa584ae092a551c66504c208ac550c1770b552a7e1aa8365108a199254ec1011186177231cc6390fc6171a3c5c78b04691efe0fc86f083830c2423a838f038210dc0bd87be8b7f07e437744178f3e17bc20b45b5882a16d454b41c1886e11cc1ec81c10b7e026c2fe823704ce21b254dc58b09592a6613c82aa8ee30a1c3b848d58712235254bc41507952a560fc865a945728ac1db4a9388e2238a548c77911b128de1b287ec8f1706142e341c1871e10dc1ec85c10b7e15bc2fe8a37064d050e091829b0482050c0e0878a951f13a428187e501a212141214101820202a2546c5b307952a2e1b888d895130234040865290e30dac3eb40fb81f621c220bc8af09150f1e1e3841706160c62187c56b061e11fc2ed423b814608ea543c419102922ce459882693ff05c421189ff044112de25b8557057d2a160e183bb076e01a407b84c087a705ac1e94a83870a10ac24e4a398262049402c49d1850a0ab41558a3903ad01860328061077117ae2f584928b3f11e44e8439d8b3e0e722dac5b5027920863ca877906c620844584a818bd204f253fc8010f761e8a27dc161044108061ac83670ad1047e08f820109f602e253ec3e30685299e20a8a0292d325a42a54a61824229761b183b68fdb12a43f683b694a301ec04384ba93ff11ac2464625923e10dc31249e9923e10dc20a862492d31e54530441b8836124a3bdc48f091a0b841ac856a8dc307f4528458787220e2c3f2458592d2161c34f877b0dc61b844f4868314ce1b5419e833706621b7436c86db06c627fc03a88d90b0a1e0452e4a7b850a206c1ef8234914707d445147b98f7208a253cc229044229de04285d894eb139426084bb0bb201e41114a73882a2582523c4611035161e2c38a470db129ae0548236947303f411b48a39146124a4b5c3630f65161e4b586e10ef61b8c20a86d506620d0419e86db0c8e1b7453583630b0d25ae4b58a390c8d1ece04487b30bea17bc29d858310191ece044828d091e243423487b292d70fac4b54a7189660cac11b496b8d061dec371816b10fa14dc3c083cb082a25aa537c16b0331102e2058a6e8bbf07bc2ef87e514df11e42464a6d887610cc3f2485f86120d8c42f4a6b8612) (ReplayFast.packedGroup 6 0x1d8c239874c96831c7c2398714967f1d94238875c921f1d6423987488e5f1d94239874e8b03118c47f43b1892a1604397415982b20ec4199822511930fb432643b1844a0f941d848398056233c46444578fee0a720acc159067e0894493415982b2115c11284670666190443184190a3324ac32d4457844a0ec60f6834112e107b632a84750cb105661f186e907c60f840ac8b3f06761c5c344871b03fe089423284670e26186c387890f02d6044c09182210a3214e429b84cb08ae20e401b879f099a14bc2a683b109a60c544da81ed009d2cfe112864c8287044c0a1415982b223f647e8b3d8da211c43654b3b8da211cc363415982b22cec199822507ca23b259dc3e513b90f0637a83c10fe505660ac8225065e0cfc32f84730ca927be19989dc82b327bc19989dd07c20d0419d81590e3d27be11282f391da0f8c326415988ce11cc39e86910e921bc431387250e061d340b5815904421334265854d05e527765a3847108e61d2a476c65f08e219620acc4670a9e14dc4da861f0446088449f807d02b1137e26f82be918b03dc43948a986f20e1449e487f81e21cca397c38105a11c46147823c8dff17e43b1413f827e00320c5c18b02091b5e46784b309620e9c2248058844b1bfc38883e507c60f8411286d70d121c6c38e887f0e251b5e37f83e507c20cd43978692844b089437f86d707c61c7c454848916762372454c9ef066a29ec37946ff8dfe22a459e88ed06621c74462871291db2d044ee88c581120d8c46248a993a222a41f686ff044a1ba459e88ed12e12cd61428a7091532cfc4e886ff167a22a419888ed8e26022446286bf06ca23b412f866c91531bfc59e8b3f1682022446288a906ca097c59a4b3d866e2cf259fc6ff044a244c59c49d18dae1bfc5a648ed850a206c25989d1065623b257ec71f07da1a6a454c49906aa125c1128b4f11520cc437486bf07de116c40d48a988ca119c5a08b1701120c5c0b588328dff0f8c1f088dd11521c6a283c81b00562742112c2250e22141c1f183e10e3a237437f871a8a0f122411285070e232bf44b8832f0e2d141e11283e311ba1c5c19a8b3a844b08940c883eb07da141c389870f167e1c6a283c22507da1c42112c22516a2141c4b58ac70d1d141e23284670a0e1a225a8c2250e231c4459ec32d12e10896388846508ce0cc419b8b41162e02244b5816b044a14e429b879f0f020c5c1aa8b3c969f1b5c5a6c75f08ea2d2e3a88b4986621c7a487c90f0d111c461f083e30e3604843884b478ebe11d43a84b4586f20b425a1c1f9136d2d063a084750e792bf6198833d15f92cfe233890d0996153429c88890112119409088bb1126283c150861f054e03cc0e187ae967b05ac1e58407092a277259dc46508ce141e389871d011224340b5853711821e041aa8506947328e43654b398de211d437a4b358ce611d433b49718e3211d438a44578a6e132c297854d08ae25c414f4b178d2a11d43484afd8ea611d43a44a6983e21a4a4eec9dd0e9d28e623a86c693df0cd436449dd88ea1d72397c72f0ead1dae2cf87e48e2307e40b8871080ab01543b548d180aa234207dc05501f5202e02a880a92eb015451c446f80aa11ba168c05505a1234e02a88d2919f0154467429180aa0a42464c055119123be02a88ee8acf01542b3427b80aa09ea02cc05500b1049e02a8126921f07fc0b5871090ff022443f47fb8112224a36bc471121e1fec36b8694921f0f943fd84730d220cc434448fd878216aa46ec3e507c61a223fdc7fb115322a42dc85f8915305ac2338a6890ff119c0b5841511b91fee23984710e760f841f1871a8e771d2c39bc3310e311cce03980d10ff60282397c6ff0ea91cae19787228e4f0cf438a42f383fe0bca391c3310e2d17b62f6866c8a33119c28c819c8e23119c4ba82a68dff118c23389ee85af0edc16b83b88ddb13bc05046d787da1c62361c8a905491aa64038a868d1b144449f44fb8bb213ea328c4330a15187e0918a5480ab01541f6871080ab015434644f383f227f2226c4f31131022e0458228878f05642ec807d04450bd613087e085e726d413389dc85d30c241c78ab4830705340bc40558d86060c02a86a9121e1cac1e386ed0e66113c17982f50ca21c4419b82e907c61cec2268abf0dae21fc39b43c78d8623f439d890f0e561c44174c73306620cdc1f187270e460704397405784c2214a02ac2e90d8601541e3872680ab015c13380ab06420154535405780ae0f1e198871080af015c174c65103070d0438840578e22243c39580ab162e015c37686c315fa18042fd853b0ef2201c0c186d704221ccc37f861f05d20cdc39183c712c1060e02a818295fb1c9c57e892f0e6e29242c2490f867a1c420c1c27914d5015e58b818300ae1ccc0ff843701b31f34487829e80af060c1ea86c30322015c133826d0b0a2cd439b80d915ae08d259bc41f16412cd63998183166710dc0ff89fc915322a422b41838e5e1b0c0c187c584ce1f120c1c16b0e6607fc37f861f053e152c2a687730a2e088411488b714de084c10a87cd002212ec21d81829663052c1184b2f84ae08b2596c253092d2cae4d680b49653097442c491b8122246a47ec2f305ea23f2399c73307d21c42166c151031d036616680550492093412c80d8964f09b41504b2583ee1f92591c21102e2)))) (q (q (ReplayFast.packedGroup 6 0x29b45ba891503de0ebc52940e9872629b202ac05701d209b42c2805504b217f431f405584da1614133824b0186015431f8a8902360d9406e89550a0a19042a582a707d62a5202ac2670c8a09b42c2824909120fc432d80550c822b341e184050365015632282670496035c06a80db018609240d186030c96193c10d840d011e02642e28955001606c40d7810b00aa0b444768058881b058c0fc89250c3e15242a589890a4e1dcc0dc8b37044210344d4492582c607e41378271127e17643d385370a5606dc59b8a5681d3015c2fe863f01d2096449240e980ae03a4492c647109a190449283eb0cb524960fc87c907ca19622fec9a702ef249432a40e980ae03a431f8a8906ca05dc4d040e987e2196c3b3854b0ee607e4301864b0c9e03a403882230452084c10a87cd02de13145a943f1950612642fe849681d305c404780750c06192c32783f10216044c09180e91246196c24b8a8316ed248e0fc87670a961dcc11085d912461f321f8c6030c960a845a8854b0aa20e343b987790b52088423685d90932192c3278355070a0de41dd831505a20b541f8856a89cf29343f28a6d09cd22b63b988ac970f12ec26a8038950b224c1db8a85071e13bc5c2c0a116e708545b942b7856e0acc380888d0c952e0e01186230ff6180a045c10f01152bbe2158b768f5b2bbc3d64b8182de057425d408b811613025bfc8050b212df64ac86ac96b70e4c5ad4b7380fa2dca4abc123054a01a41dd45a1900a16823ecc7d90f9517de3bf85f712ad2dee17882ef095503a612c80e896f310dc49a4b7788520b422cac14d0b292db61b2811b0fda11a45b64b7594da29342534915895612a42408a6c917f22fc2d646c380fa2452275c43703fe0e3c1c982a50d86152417d879109d52b9e1338ac904ae0924573822a92b707fc21b895b054926ce24c8a33092e0de421489b293af2a0c24c849706f210a44a443c788ee0d8c24785f50aa6275c29d84c1078e267a290c5210ad606b459b4adf95be12625b9c30d11812dc61c787ca96df01941dd4b6d89062ad42c28075165d2dae0f88b1280af015c1a086be81d3035c074494d893228cc24b83790852253248cc3f712312b2613686b884030804272401b845208841e783cb0426085400d8ac8963710dc58d4b578b5e2a1a421c21110851e1e235878696ab07043784b51854215242a587c70ee6219411045d183fe17425a7c0f3064d2c7634f89570d592b5e12b822a95930b7425b4a378236255249bc38d133905de038854a80af14fc4068057155228dc49b8813045e05dc5644813805602f44094177867608bc56b8176926f0ccc49b80bd1022166a49bc333126d2c2e1f58634946f0d04374834115521c6419d834100ae28dc3898ad786820fac0e0871a95570fac38d4a3786820ccc1f58b1d0e9905de0bb85a0926f2aac11740578a7e015c54d48ff88ee23fa02bc057101901be04d893680af01bc1a0833b0e260d0402b8b590f49015e1a0805715ae1614241826d0f4a0e3c336811b146d1e961a087a495af095c116822b017a2b2e11c8149159501be0378a9b86821ba2037c06f1019210e47a877e901b0d0438b45fd88522d12037c06f0b1f0d04352406f80de14fc21f831106662d5419983410e2a0c44033884280df01bc29fc3410e3d01be037832986821a22037c06f065210fe1a0879286530ccc1a08b5680e31dcc3bc880c80df2aa41998071087e0ca42c289570c02154c29d853f067601ba194c43f071e0964194443f86761cf2038c333155201c2194c28b04ce0762145c1f116a101c6038884d0b0901c612c81d904ce01c40118027004a18bc31388cb0b1e17f4194885480e300ac12c80d503b20a2c02c805b04ce10fc383872d0e960e3c54d8b4f00e110fe015825901aa0764145805900b6099c0f8829f01b215242a5843f0f8e1dcc3d3846b10ca21541c98b0a83b3092411a81d915ad2da624182110bb52d9e145823303b209225b2c11b135d03a61bc80e88edf00ac3b74871823621c25aacb550d312d8e1b2808d11b12d861db82d706ae15a2585c7030e4a13040b18b0b0f4d232e01180271196189a045c171011608825afc67312ae199a5aec74f12ae1b8a037c06f0d1d1e760f88163037d01be39087010c461b64108848304da2c9c3bf879d04860a7c0b4806e96b7044c1db4b5980ce1c725abc7150cda269e1c789a696ab1a44033868e96a710cc44c4b51853e15245a7c54b0f8e1dcc43287a690870e3c38586370e6a1d1454d85490a96162c3e38773095a1e9c04d884310c92a6e0f8838f053e0a9c1338123046e01c404d8a9a969b09b43ddc9a10f76255a583c47710e1269e184814280e3058c0f885310a921e9c114829f00e2084c04789a694f7046c046895583e22552426c1631099267e23b8363091e17d429d85e90f8e088411480710426023c25d84bd09ca24fc1c98800909b1dfc3fb899e831b063442644a18242118c1b1879909421f5a51cc74708e61cf24e8c59708e6166a43bc159160e1ada41cc28510ee20e20a1c08d156901be037814291db01240754225826e04a402c415982b229ec19f815913a229ec199822511da28e4142802b046e206c11a84b3014a028c0ef803d00b20b3c09b83ab148e0aba53dc22513a207b43228b3511db27bc47649d193a20f8c53d86be968f) (q (ReplayFast.packedGroup 6 0x6ce35981210d4e183414589e6831b015c00486af02d206444eb86a50d662c040e2826704da1a742c288370492106457986b1066204041df8a5b031a06ca0e2c6b303222c0409086a70c1a25b42a885a9076e13ac4f3416980ae002432181c50cb6195c170863f02d201d4174817685c309841f8416985c205a432b43c384c20f0c11641c580ae002432181c505c3099c13686450b0a08d412b822b029217120e2c00900ae195c32181c505c219041e1863f16da0e3c0bb43c384c2201456c42e180ae19340ff805707c6196413ac41915e5071600480570cae190c0b4cb2f0b0a08b413080e98c7e1eec0bb40558a960a7a004c0090dde015402b86f30c9225ac37c40d983960f6202ac0d900aa00240b586850d76099c30b40d9801224e402a82670012036434286170d75036602b80090c921bbc379887d0a6e1e0429c888901b20d94334835706aa015404486150dce1bac48b83c30da609cc13a85ff09c9036600480570dde1924044887d083e14e202ac00905c2015437b816b0a41015602b80090de60b8432486ef02d61a1402a86d311f614c43e3840480ab1a140e280890c2a1b9c375807109ee17ec02a85890a762434235821310ca129c1c980e908761a140b480d8838b0d94334848903890b8600480570c921bcc377887d0a6214e429e87c705c21bdc254852187d61a12254c8890112185437389170a420d541b283610cd2213c36984830422219c25484a703922462290c089083f1e7c02a43f392261bc2170c3f30d0a1bcc02b8649011221f429c85310f8e1e7c02a83650cd212241708405890603a21f9c6f300ae1924044887d0a7214c43e3879f00aa0d94334836106aa1f3c29b8781111218543738917014e120c36983c384b224ca170c6d3038b0f0c3f9405580aa1ba2074c91f07ca1bd2053c4a701d212a202ac8d906621bc2004c057001201540b886530e7e1d140e286c504da1614137827104ce1c84380862305c21a3c56682370136029c265854d0bde26dc470836706b20f1e2cf8b24814f1b1413386530e7e048439087010c4629e4110893f08da016c47780a70e7a0e3c19385930b1613442d1806101710b865638744838b11dc39087010c461e8c53f85490a960e343e387730f2a129c09e88e107e60b842b58a790ad605840ba85cd0bb201e452040558012015404483c70e521c143158757038a099c138826f0d92107c11b809b02ba05bc3d9836d0a4213dc05a811d080a29d2290c7950b3e0c3a20fc6c904ce022443e85391112101408e87d300c626b40594405899617bc470835d027a0b8413782710b3e27320e2c089080a2434109887d08ee18ac38287290c0a05bc3d9835d06da15ac2cf85e90bea1f1c2a984d11002129c150829f01ea071408e8a74880b11dc29884cb0f8e15342f784a705420a7c09e88e1038a047408882e107e60d744e643c78012015402b896b10aa099c36783c70f161a621e3c089024225521a2c0330175015602b86570cba0d14133827104de1914562836311c217d42a986030c96193c32086e100a90d161b188e10be616a42f785830bea154c2f487c708ee180c325864f1002129c1c9829f0d86255c0e2899f17021392187c773141a088c1ae89a881b3245c53a4055933e05a41e3400980ae0154329873f024200243a180d90b0a2c9c2a58773043b05c43bf40d98e7e03643388081024225541f5868e81b309644d9400980aa1cfc02b8653001208742c2873f0ca6048459385490f8e23ac06c421d8242096410e867104ce2d0c04086c50a9a13e4595400980aa015c00486710ca616fc3e6421d8ce202044d0854b0ee608a40b5868f0ce226842a587730a921f1c1f2821d04450a2e275895a8013015402b800904ce09b43628585049608dc08083310e25002602a85bf001216143e480d98e820f94426868e80130154362823f00ae0154329873f01aa03643478acd0fea016c5a185490f8e16fc09085e70012221c5208189043b11ac48f874080132d0c2a587730a921f1c09087210e02188c03c8009043a21941c9892280131f1c2df87210e02188c110815d07ca12f40048741086e247c4368481061e107c17c8a5281b31cfc5a1854b0ee6149c2df87210e02188c0b180d9086610ec488828b14f2084c1c6852080ab015c02a83450cae1d9c20248ed83e2058c417829c81a30c2c18680d08ecf07e43b3858504b219d43e6c17115f51d9e47d826d099615343b3434580aa0d14202c75506e70fa438b434785b60d1c1b9434580aa0d14136858504ce1b2412484050afe08d2202c405049118164868af110f90d1602b80550cae0d144a082a10a92152c3e38773121a21f4235891f0ea60f940b58692868b036c244808903f21d9c2a4854b0f8e1dcc3bc890d08da21941a287cc80ab015c02a8089024218142c288ed04e228c412c8925134e152c27b85a5054e2e0c44980bb1326018c49f84ef131219e44aa83eb0cc1249613389250a962d0a492c08900e20d943328b430a9a13e44924a3191da09c402a81210112015c51880710a9613dc2d282a717062a124d3c773145126264d38365170924964d6889291db015402b8855824202241508a410a92152c2a6846b08da084c10a87c70ee61de427c88550952223443e82b71706224c1c9801d09d917f615d831c881b0d8417c83ba875f) (ReplayFast.packedGroup 6 0x5a40bb867f07d61acc3d185490aa216a40c6840d126e1f1c35386a30c1a029c23f81b39132057c262416982ce1a7413387f90cfd03a609f8155045604fc0aa806902d206cc2c281770532127c02b80e9054a1a64367822f00ea171c3d188110a9a026c27c889281d3197432083c301d106ce0b48069027e055414c849f00ae2b5c115865d04aa0b9c33d416980d204fc24f829900ae05a20bbc167027d05a613682670b0a0554117822b00ea095c12a865d0d9e250433d823706ca026c44984f709f214142a680df036a0a9a034c169093e0a64188800900d21a741338235027e015c32181770cfe0624358817b02420d8c23b88e10fae17a425185ba82ef09c413786a702420d8c03388e10bea17bc2a984d10b06272c4db8af5032a12a405c406988ee04fc0aa81770f3204841b1847704de09c4287822f132629841dd8075071e2084478854b09ee0c344db889300d212a20bbc49f0532015c0bb413f893e0a6418881150916015c32e813f0b0a09b40e287a2827f127c14c8311022a122c0d9869900ae002409f865d09ae19ec22682e689af095455d444d8916127c14c8311022a06cc34c8267089906ce24f829900ae0c4408a8009027e122c32e81b309ae241c0e2c5490f8e240c5ae41b3893e0a641888115001204fc24580570cba135c09081b306ca19ec12a84ef045a01d40f88885013608e436741b3893e0a641888009022a04fc24580570cba135c0e2849f05320c440048115027e122c02b865d09ae048449b8b5b07760b9c0f8867b12da09543d581b289af099c13686e30d9e08dc11a809b09de19ec0418365112627e426b44ef84aa236c11544d782420edc1c789048953008c56e448b893e0a64188805702d2099c254848b158a1912254c16906c611dc090850f0776135c03484a889af29841c783630242264c1388477091e17d42f7855309a2160c4db899b15ea07c449f84d709de028444980b9010e00e2287c5a50f2a23fa254c48f0f2e26da0b4c49f0532015c0b4817780ce05da1a2c087068906ce2a684f90a961de42a487c7024207f40d9448b8012045409f80570cba19041b1848b04ce09b43228585046a23842fa855309522d9431f44a984aa08b4115814915b1122e08a805716d6197209fc48b0d3a099c02b86430ff21ad41b184770faa19fc35a836311c217d42f784d10b062bd409f8553139504fe530838f04de09c435386a30c1a183c49f84e509de0284449813f14a1122e02b86b508ee1e64321444d8f161b3a122c36308ee105424587d10be6128c2d48a6082d311dc3cc411580ae05a408a8245089a036c09d84a90082045c275c3e507d61d4c3aa81f90f920a742c2854b04ae201c115841911cd12a6133826d0d920ba62c2804584ae12a2020c0830e2e036c42c82570dba120c08b869303e20a742a585050a921f1c315870509120144253835505d2043406f80c9008201141f48a6d0ea912a62908248889b091408a867504c208ac0a685c888772ac434943af8a1e22ba122c11502d2091412b8585054b0a941d74405812e08ba152c365010609b415243af84c2095c2c2826d02420a842a487c716be098444e431789a22caa173c36501060a9609082a4848b05a408a824504ce09b42c282490a422baa122c121048a020c1b282a5934212a4202424582420a942c28483054215242a5854d0aa214f43e3877909f216a45bd82e7125e24dc1d7822d045601d405a809b0e6608e41218245029211b410c81ab0a8e0c5c22680a0875f15cc09082a10aa216a449b854d09f2120c2a487c7094e0b9c5bd854b0ef225cc20687ab09d607f45518680854b2cbc1d78573054a201458542a580ea04842c981f1054a153427c80b5013610ea1d7cb2f00ea04840fc82a50a9a13e405a809b075e10f417d81fd06aa12742038a53086e16fc40288d7118e16aa2dfc43b0d010ebe09080750a9a13e405a85510b52103449b899b0a921f1c2028355093a101c04d8b7b024210ec35e83af013e1afc19886c688772b2c11544058aa216a4090843b0809164e34b894d0cc115ce3668adf0cc91486115802b0ed907f6090891703fa220a275c4331385139e44a8238895315342a884f90b522dbc05d443d84060bec3db443b87262d6c3f685a5083f1de44574405877624dc2a4854b0a9a1f1c3bc84f90367266c5bd831d115e266415981b287a3003c52b42e9854e1e6c06e41b3814e06ca170c2b307a106ce17f85750ae615a4027847f087904560b480090d5e045433f81b30516099c136869d0b0a09641f582370cc61acc04d808303f2224c44089b6851704841708663117e0a2a170c67f04b216141f586b303f21f241f286b08367002402b81b304ce09b434e8585046e092c4ac810085172dc45be41b380121abc0b481b306aa1abc24e840709921e8a0d9c1b3038b286c2d641b3824206361db811f871e2df208ac16900121abc09086a70c1a064408f894716020a9c2a4854b0a9a15443e3850509f216a40d982590cc6020c1b2811516e2224c0c680dd16b624fc03986ec83671a941988b1c823f05a400486af023e198c04186a505d20cc4356418d80120714357411f82d2064400486af0d4e1a8c30689d716021acc0c6835506c20d5c0d9826704da09c4137869d0b0a12742038ae30492068c2bf823d0136047c49084e70ba5))) (q (ReplayFast.packedGroup 6 0x28e40228b4680af0ccc19f887700ad0b9e57386ce848b0b9c322824505cf0bcc24f8299067e015c19d8333147109161798653065a04140a885c4804f009c01283da83b329942a5411f8e9e029432e407381e201cc2544045808a01040ac847113cd011602283d08163099c13682e8808b011424f88fd0081011617981ff0162127c020846708c611942388473008a1614136811f03b20cbc1f18717024225b42a4854b0aa214f43bc85a9126224dc3368261045a090c03a887f1109076624f82f30162010423880450b0a09b41e1811f83fe2774197875300df172c4b6404583fe064412b8ad7165e055403a806f07860cbc1f1804504ce07fc38b812112da22142a6809b0a2e139a037c9dd03b20cbc1338753024201bc44240b18082056423882e70d6202c41f2867e81630b9c02081590d6a047c02082f303fe056417386a70d6a11c412280b085cf010424f82e7167a10f41f28680887b010417386cf07ff118c4fa42e785ce0f4646e804108e2127c39b89dc85cf0b9c1f183d1023e1c721e8c7c505cd0f0e055818b13a10b9e179804108e2118c24f8b3f05ce0f0a179c2f30082127c1e8833316750f461798041093e0f42179c041093e0bca1e8caa913dd0ebe18584e2872f0c241cb40e983ea03a2091c123087905de0108176872f11944e042a593262d82111c027072d05de02e83d082c3096c574414184ba201203ec07d042a088a09ec117010602d208fc1f90945043e23483ae811710dc4fe81ff0279010608f83eb023e0104045810f09160102087c3ed067e05dc38c408b82c2050408f828b0082047c1f6833f065e1c5438d864d0612022c2c2848302e9022e37e861b0e1e0104275810f011619b20f3c4eb0ce5050608f831702c2050408f81e705170fb435f427187fa0f120f3c11f07da1a9438d827103f21064579862502aa120c0f3427184ce09b411a8585033e2b5a137c3e50eb905d610888f511f50586145814187d6047a087c26704de09c411a817b11c6170c2a9853b021d04560888114821f21f4486817502c2176453a84c514a9022e046808b0b12180448f846b08d211fc24082230996153414f82a1040607bc08787e505760dbc18d408b8aa614ec14f82a1040607bc045413d886e105423b813d0b6a2c1422885e9040607bc17587910f8e238c253802502820a92145c28b023e0dd61f6871a8517047c145831787da0f9438c428b87da0c5c38e411f8082047c19e868884eb10644a28906823f010419e8275023e0a2c2c2837502d621f4298853d090609b410882410486186c387808911da0694088811d09d2140c068884286eb0dd408f428b80820a2c08f84eb0cda0dd608b811f04ea02244aa4275823e010414582750d4a0dd42c2826d062213bc1ff80ab01b62162277c2610cda045c04181f102ce0a742a6851712761afa1ffc8490cd909d635f811f015601041f7832f04e90d3e1338ac9154a092424c849714660d3c1ff893c86eb095c24b8499146610a41ba82d089d70dfc427411f80820cfc08f428b808225fc145837d112d135e08b8083078e1ec2262c11113790f7635987090e6218cc34b8b0310fa132c2a685ef13961daa0cdc33d0e35056e4da854b0ee626c2058c41503fe11dc24685f50aa60a9c4e585ef0b66160c28d827104de056c45280b1033600944bd40b1804202c44cc83dc894725a414f428b80820a2c245c33d0d7d0a2e554828a889b0a9c2a585e7061d10ce00e85d887bb00d444d4317886e13ca145c28b0d9e0a2c340828b0d9a2ccc365428b85161a6418b8694878f178c05a43178d2e10dc23b85d7091a17a43c887c7123e099c4c1428b85160c5c317872d0e0e1d743ad847705ce0f0c4ea86b0861f1e54205830e878719dc0ff83c304aa16141368969120d0f0e11588d7029208d41338b12862f0c5c3b0837d88ee27d218bc1ff01d10b9e3e082b58f2e1ec2152c68d03010a2e020833f0c82197432d85d10cb109d61ee810483cf2b5c2c241c586fa12520dac1f9147d06ce0b381b8831b0aec18a4189856a0f5a0bbc189065e04120b4c35d091d047e493804081d3059c13a40a78d0609543304069812208ba020c069014e127c14c831100121abc08f875700ae195c130894100821a4c07484ea827f079c1e3411f9622127c14c8311001201a435780a700ae195c020869301d20a7c0fc83eb0ea903a6133826d0dba1b2412b82550eae19d44a0847706e2020c24783170be9029e03480410d26127c14c831100122ac4357404180d20a6424f80570cae0c4400486af014e03a40c8811f0eae098433a813b0081047e0538b6a822b047427240e98532127c034831100121abc484849f05320c4403480a7022a2dac3ab40a782ce127c14c8311001201a4357826d0dba1b2413380570cae04543ab847700f6095433a894103e20dc44f2407b845608d40a485c880d30a6424f805706220024074864302421a9c351860d00d21ad409f816902ee19fc14583eb0d661e8c2a4854d0aa21f1c27c85a9126e10340c6835510b601ec05d8013014e047c03040a7814e11fc25c84d3007101ee14c849f00ae0c4400480e90c86021c03d8121027e05a40bb867f07d61acc3d185510b5206342a7852f03f21a9c351860d036a0bec22a8433036506d614c849f00ae0c4400480e90c86021c03d8121027e) (q (ReplayFast.packedGroup 6 0x5c02340e1838e073c20e85e90bea17c42f9852d0a5e06ec0dc8455002e0b6402384db0aba0e6c1d784b908f20fe203dc5790a050136201857e805f073c229400b80160dc4041850f001608fc00481c309ae03cc286400b84ce0024055800b054e15242a5858b0a4e1e540b4859f01c600bc20e8b1515f20134190804b04aa19f43328237013612cc1c484ac809708fc133824b049204040d180d7037606e42b880170095013600482a70a96149c13382450492068c0dd81b9002e08fc00e804d0ae2012e27085450096011a026c32f0e0500be03d8321005e002c07182a70a961e542cf81690a9a13e4293800901c2095402640e386da109c50140e18cf2029e1f4866c809b08fc13380ab0496092408081a301ae15c4053854500970134025827681af08dc35e40a7814e15c203dc00b054e152c3ca81690aa216a4004807b005e002c153854d0a2e099c00482450492007400c80b3045a08ac03a8155127502ce1d086c6814f13841a28047084606ea017c0a70642099c00480ab005d029e00582a70a961e540b485510b52099c00480ab00da01ee1b18a5d083603dc1ce406d814e092400c801d074200ba005c267001202ac0fc81f100160c84017c0a70496092408080190a86053c38888050d01006629086d0801707c40e181f703f2078c11f80090032002c0178169092604fc07980f714c213ec2d685a5010e13443bc80b9138a139c26c8038805f17d42f984d10b52266c4628a5c8017029c11f8267062202ac2618547003a092c1248873084203b4079807501ca150c00581af0362025c02c80d701c60384168830300da00bc05984f70ef21e54247849308d2101c15c831a8033029c0e1823f04ce0d8c1ae836d0986151c219887301e610841e380750492068c05a84f70a4e1de42118018803b01ec36440198b3e01d42468469063215cc00c801d037915ce2b884e1008e24240de43c78a8e108403a83c68843029c1248b31014e150c124413f82d2108409f40a7847e029c12a83eb0cf1151e34d83eb0ec5150e46184b0827f07c40fb81f90b3e273c2a1813f07d618222a1c3eb0d0d10ce38284330e19091611f8255048a19f41d086748a1f0a9c2a587790f2a22bc3d844d789ae11a41d9450d86e2020c13b8543083613dc4cd80bb00c613a227dc8210b4a29721d7c47b06ba0eba271c4e305b61f92279c9a51102272a277c36d0843108424944c38c7618ac1d0862688670e84381441b8f2a05a43bc848f092623344e2847905ba130a1ffc36d083505a623d816887b710cc43e4369837e06ec0ab83f703590ba6514869e84db084447b408f84da023c0b7822884db13ec25e42458db6095433941fd82920412058c8510b09022e0418ab48013022c1f68008808b16541154041829a235a004c08b066e022c198824507b60ffc136849f0a1e00242778121008a02ac11580b1045a01d408281dd03fa05240c783e105d213cc02081ff0e7a188c3808adb12da22141c786710a92154404f87c70b520da448a44bf81aa02a20eec10500a60774535426d81160cc404583ed01160cdc13644a383f21a5a136c3ff008a09b4004c49f053221dc00484a284db0ffc28782450a1a127c12b84bf0b0a2cec13680410e79128e24f84a2897f0ffc287824501561434244829904ae0984058858502761e8c13687e30a961cf433983550ef2010404184be8a1f127c2874045808a1a3a286c08b07da0f6a250c7f7135d0f6e1ed833701150f6e045833107b6127c3a2872f00810f6e1ff824508ee0f6c24f80410942243a173c1ff05ce0a7a1ffc33d01150b9e4e3854a84db09b4286408b85ce0cb404582450d7e0bce055826e85cf022c1f582e6808b0114020869708e20f8434a408b81160cb41798713008211c41f0871885e7022c19682e78e26011438d408b85ce022c122849f07fe1614179887700821a2435287150e2605ac2fb83350e2d0bce1798715066a1c5c5a682f50cd91436090850c8a1f243c020873e85e7127c5a082f289e70ba40208742893b02043dc43ff893a13cc42886890d4a19b40b583fe89e7095c055834f0d7d127624f849d10ee0bca24ec0ab093e1274277cb3b00821b1224ec257069f08ac01587e702090b9e045824504da16141a782e70d4a0f941f5871916361c6a173c48901620b9a1a7c49d069e1a940ac8041065a1c4a24ec6bf093e0d3c43b804104ce02ac34486a50e2607c40b5849d15f619b224ec38304b220dc24e824902022b8c2bf823c869f02c412b834e89cf109c209857089c70d7418588f08787059c1e1426f805609ba251c6ab10ee0102045c08b0e3911ce4c3853088cf152c3d1443d91161722045c08b07a305c41e843ff822e020441782a08117022c38e43c383e21e32137c2170019066e12a889e8117022c19686a50e2a127c5a08477048a0cd438b838f10e229fc336826d113e09542c2408b8336022c12282f308e209bc1f2874084df11c4137847109420f943a9419b8116066c1ff83c287b71a3c1ed873e87ff11c41ff83e10eb90ffe122868908c61c5c1edc42313c5066e389804500821a5c1ff87608117066c1f5808a87a3108c459408b8336022c19782e8811701043a2874307ca022c3a0419b8336127c1e183e1065e27721e1c0410e8a01041be868e8337066c022871285e7010438942e9893e) (ReplayFast.packedGroup 6 0x22e024826700161b3c044819f0612056405940498326012404583090642099c18880ab09660e2411e86af024228ec0ab866301060b0c41481650d62026c23a8a2085872c043ec89b682cb064c024808b01560c44190869d047a28ec133835282af064c024808b01560c44190823d147619fc357812104ce12cc1c486a30c1a0c2406d8157068a07fc45c82a7006a15242a5854d0aa2162c29384f90b5212b4192889305ae0edc23a82c306aa157c427849509ba294434f8407035205921a2c4b10d6620a4222831b0d62252423a8379095a12544a7858c82af036c0c98049011602ac18883210d3a08f451d867f0d5e048413384b307121a8c353839d03fe0a9c2a5854d0aa2149c27c85a9068a0b5c1db83b906aa0d5c17d884f092a1a7c203826912ce055c502439d8136099c3598353905203b218dc42b070a125218cc5f90cfd08f60c9804901162542076c0ed04790c161f686a4859b0f9450e83aa857312c424c88f3054b28cc24b83fb05a106ee3668445037624f2045c08b0156099c190820e84db122c364408b8612099c25884b3071209b4332848b01161b22136c261108a125c1fd88a881db284416640b389660e244d68a208093064c19080490016099c05580ed06220eb405940ed846e03b43ab419384ce064c36380ab041d071647c82d1037710ac0e24193833e2df413381bb14e20e84364812109662a7c1c48193076d0916519849707f624f20ddca71036d051e0ab817d028d06de57686cc833f002c367874f04ce29c2025c3a506a5012600586ce805f0d9406e401f854a1392005c0090092002c35b808902b21c3439c863b00960c241cd81b70ec6067c3d9801f06ba0db41b8802e836f0024024813e8097012400487510012012400586b712d60cbc3ac404980920c2415c8159011209b402582b912d6099c0dd804906420c2436e84b1060a1a4c0ac8089073618ac3828729001213cc43981c3038e1ecc1b8835d011213cc0b1824509ce21f427085390a6e1e7c295895f036d0c16055888b153a20d215cc00b00961abc15c86b306c604840fc8a66857306ec005804b0d5e012413384b309620e242238a610d62168c23a80b98b1626b425640498096002c05c896b0e521c14315804904d209ac47d853709961e042f7831b12d60c440558b0d07d627b43494049809602e44b58049037618ac382872904ce10f44ea8692848b02240048955048a044408e8a44848b058c590853510f9012602580b912d6099c0dd8749001602ac1888b0d07d61a4c31686d70962111425983a505a20c1402d862b0e52022400487b306e219d4024824509ee03bc43981cb03860402122c7b306aa02243b987790f2a2434235846d091a0c6420382b88173002c055804b06221ab405c8b0d0d5e0d8c09086a700120f1c07b8245054e152c3ca841b02d20e721e3ca61032716b42a98b428173002c02586af06c6048430781bb04ce12cc36b8389017211f43eb40b98016099c25884470d62016c21784b30712012c3578a610b4a1e542d684d10aa6168c3c88121001618343538009136e16040e1887307d603cc33f80b903260f62136c47d04d90c0e1d083030e990ebe17780e481c30c8446584f512c5007e3d9835d033e007a017c1c3083a0384205802e873703dc0d1401f801221cc00f84cb11f50e661f68714863705a400fc54d0bde007a077c0ef161d012e13381bb09660e8c1d0804b046d0c0e1d0824b87d21c52122c00b046307e435941f7813620d20ddc00b0367122c34e896b0d9106be04485f50bde14ec2c1890d07b61ffa0d1c0ef01e628820cfc7b306da022408e82030899038e2a685ef01c504fe1f4871e820327b40b38ad50b7103b625983a30151039617689810e49038e0b4801f88160ffc3f285df1391002e0058267003e002436882350b0a11f406b875906c6123c2fa855316921d4442f8075045e27640cf869a81af002419e871e809702ac054401f80161614135826904ce012c2c2801f14e202ac18880b3846a08dc25984b11422041c1ef8343007a0fa416783aa8097099c134826b003e11f4364812106c61f7c3eb401f81560e8425983a314d61b1c23e828b0d020c2441286110d7a1b040f88aed0d9a107424687dd08fa12342f785830bea14b408e811509ba007c0dd80b3002d007e23e81ab03522944271400b84ce002c177801f0e520484025866f010613ea025c01f0e52095412481210c420bbc27d80750eda08c200fc0090e720bbc17683a10e4a0c24061866f01060dc45538463145d00661a887ea8017002c14d8121023a044408b8267001202ac00f80190642012c12a867d0cca02be11b8235020212c4026824c80970064211826701560c84125810101ae08fc0718873038e072c18480e502d2167c57c849306da15a4025859d0a4a14a41cc858b0a2e02bc19340e58bea14b40d940b386da0b7c18a401984ce0914124801d003202cc11a804d0961038e303863b01870954036c4b10492054c461401f80160a6c090811d0222045c11f8267001202ac036841d01860c8400f887301c205a42cf83ff005e19ac35e80d704aa12fa017c1c7005d03860e7841d13f5007e00f861110321822061c0ab04ce01b420e823f0986091421988730496071c06180e102d2167c1ff802f8972136c00b85270ba600ba00bc1bb0372))))) (q (q (q (ReplayFast.packedGroup 6 0x6ca076c017005a042c0c980ab033e152c3b988fb0b0a0a3c1d084b108020b341d580ed03b62ada0cfc017005a042c0c9819f00020cf40d741b38d2e07ac1ee41af8e3626d434441a38e9a26d4348419f87da0cbc044815900020a8414f87b302220d741b6839901c21bf4387871b03de01be03785de83271acc35186a7075a064c2a5854d0a9e201c3ca84f90a5e05a41ff840b0ad215d4182867f1602105424983c908b20c4c4d282fc83270004118829e828724343c480ec82170f841f583e9128e05640858309028615242a5858b0ee623ec2c2828f0966235407641438f660db41ae81590112038400082a1053e044408e86fd0e1e1a240f584c50fca06bc2cf410b865e092a061c54b0ee61e5443e83ff02de0c3a037c1af098900b60d98017802e00b44bf87570e3a0fa43b0800103e201ba016c017005a02ac34c86390e3900b63678017805a005c06181430cea250408583630cf2055e0ff8a668287030c077c33d0cd9030e00080ef0216030c2c2847d0f320b9c3aa410b80020c4405583e9068604042c2847d0f321c5a080c28f14e103be000832f067a030c2c2847d01de0b9c38d40ef80021c9c19e83e103e203bc0ec829c81df07c4184847d12e21bf4387861b0e3227b408085af0b7205f40bf85db0a36131410c89be81cb07740c740c3851e030a00bc665005a00240008aed0d7a1b0436681ff136a152c2a6854f0a4e1e5428b852f02d2102c1ff82c70972173c26d80e507aa03bc3098255083a01b422982910886016c0e4801681cb0ffc0b486c10d7a102c25c84db058e148c36580e501df286427f40e58c2608fc12a841d0ada01b422982910872016c0238368805b00b433080b787da19b2032c28f046900b600080ab01160194190834f04aa161423e8799016602dc032832101560d3c00080b3067a00b438d40b387d6225a032c00100ca09542c2847d0f3202cc34983eb016f1d54016c1f9083a0a7c3cb802c81670cbc1cc869080cb0004032822d065e01d421d882108cd022e145868080cb2ab4348404d8bde16cc4f6404b84c22b4a005c3eb0d350006004800100160c8431e80ab0da20126416810480630844460401f84b22474372400b800200245a5400184ce02ac02481590112022c259838900020c8418481a30016048400f80af0b0a09a447d82110a6214dc4608a0f09fa162c295835506c20394025401f80020124133808b09660e240ac80890016048418481a309621b04026801f0b0a09a447d82110a6e230450784fd0a560d541b08030809b12644798244803f00040248267011612cc1c4800b061212c403283fb003e0132032c4b307120c2424b8259009b050c332401f9152213a005c00106120c84133808b09620124044800b062202ac026810b003e02bc2c2821111820d5424a805107f60fac166404d80920004133808b09660e24184808902b2068c1908a210136007c41a858504d223ec10885310a7214dc4608a0f09fa162c3cf852b06aa039416d804b893200c624a840704360a6413180db02ee00c40b881be8063018c0f887ae803f0124133808b09621b2447c81bb02e22822000c267011612c4024800b062202ac077804b0b0a09a4135801f0216045c090829b00021d24059867306fe125402883fb05990006090811d022e23ec29b852b0a721e7c44485310a7a12c425983a1074a0e9c31587291282045428081710c5a1ca431582110112000416883fb02ae125405b835516e6230418e8247002a06a42f0400185a601341c280b7092a12a4203800114ae06fa00fc0490096161447d85370a5614e42d4879f11120844135826904ce022c259838901120c440558193075a22ec3fd8963056e01941aa836506c2126424a84070062007c3928a3b02ee1e74348401f84ce12c41fd858507120e9400f82d0806302244b18993006101965b983b505d60194254401f85a609ac134821b0532098c06d831b070a1cc424a8177080e05c402681bd00c606ac00f41938b0a23ec29b878103261d245438302832712c41d084b3074a0a943168729074e161447d85370a5614e44448089016a02ec1b9875502ae0b44394821b053205c40fc804d04c5055e1fd844b092a01641aa805b16e612a2026c0db05a60e140bb88568097022c024808904ce0c44055804b02ae013451d89550d210136045826700960124044819304ce012404580ef033e013415c8259011219e41b2807109ee07dc3fd404d89660e9c1d282b904b212c4044844505a210ac24a835500e213dc3fd809b0e22013443c85dc833f099c04580490112012c0ab83730eaa064e0fc8a4282af0e8439340ef8092099c077858504d223ec36386c10d7a184429c83a111121b240908aed00621b32077c0490116099c25984b101121b1c1d083a50d92091412c866506ca01c42a58b43036d012e08b812102ae25043a4804b04b203ba0abc3a103cd03be519849711d20b4205cc42b05a102ce22281c48063022405d80b501de056401888fb042214cc298853900c61e7c26384a913722572018c00910e609dc30f80310a8202cc2a5408b80160124044819f0116002414d8a0b0d320564184839b0c6e1cd408e80b910e6072c0ab853702cb13345374157801601240448a0b13b61a6205cc267001612cc1c4819f0d9e01240ac88fb017214c2059c5d91459) (ReplayFast.packedGroup 6 0x14142a48009002e1c3439c808306ca00bc06f87cb017603d409188af0692003c01c87af09aa15a420881a7086a0fe2030c009002e1d641b188a7092500c600b80d6805b005c014c009027d005e00b811700020c44055803100c200a40168063147602bc2c2807301c61ab4580830901a1038e08b805080e700043578aff024d018e0188029062202ac53e8061005200c400b80db062202ac1078a3b052e042a016c03101560c440718029802e00c4030802907c20f941f1871706ca000408b80830e361a240ff80ed110e0e241ef84ae8053005c014806306620d940418117000201cc150402980c2005c041811701b6000418880ab00c600a4070809b132e224a014c001002e045c0418031005200b403080db062201fc55f83a50656204413883c5092a0b2c1c3406380621c8a014c031002e020c08b800107d60fa4014871706ca018c14e807380e6152a031c36507d2020c031807380e21a92031c3e90642020c08b84f7027a02ec03186a50d121c3c0ca81eb10fa01cc29c84cf005d00a601883e900c20fac14c801701b602ac09d8083022e000418880e10056026c195813d09ee13e4282854d053a078c534836501be00fc36b84af08be00a2030c031021e005c041811700021b241b286c700c20a82087c3310d7d03b63ed82a081c70fa41a140d18efa24c2018c0170106045c00080ab0916038c01883e5067a0f840768321015e161438d86890d4a07fc0b58211043d00c6071848b002e020c08b8001015603b41908309021e047406880af0b0a044401881ff053a152c3b988fb12a100c618483210106045c00086090d161a1c33f8b170061044635981110d2d0346068807f002d049e22b88fa823b043c07683090642038c24580170106045c00080ab07da02bc2c286fd0c361c3c38d86a512e200c601888fb04220d7c1b785310a72132c2ed88890a9a121409e829d0ad2027c10181ef09c9043e07683090642038c2458017010602ac1f583e9021e02bc2c286890d4a044658f882b0061043e1f4871d07d2122c1f580ed0612038c00b83b301de026c2c4853b02861a92077c0831515038e24580170106045c000833d01c60f941f0871b0d1207fc4c2829c81c7122c015833d065e005c05580e301da083c05788cf0b0a016c077410b81520382077c3090106045c000871b0e321c3c4b881f9053a221c2a4854b0a9a05ec3c8877909f20f6416d834b027a10c421c809f138503b619e832f0e29038e245832f002e036c18880ab07d6038455e820e81c308dc11c8295031e052420240d18002005c08b8083005b0dc4150802d083e152a04ec3fb08590186548854a805b0ad41504017805a022400080e101c6005c33586070cea25043d180510a9615342a8828f0ee613e42d484b300fa21f405d838902de057403088ed170d005e07180e1005a005c244810b013a161400088fb099615343d1862b0e521c1429c879f0a6214f404481f901d9027600b80e10216038c0168489062202ac2c280ef147602ac18888fb0a721e7c15b85310b1605641d788cb09961534444853d0422022400080d102421fec45d87cf053a018c08783090139043e476869081a302ac18888fb0a721e7c15b88890a6214f404480010d262694476811101a1042e12c828f057103be07783310e3503be044800107d20fac38b812111da1a2204ec09d013e0b6c54740e381c200b404480170156038c0778355065e19cc05783090062199a077c21b053202ac24c832f04c602be14780ae81c70eb4016808902b2005c2448311015613ac071858511f6084429885390b161e7c19780ef06120adc08540ef805a23ec265854d0a721e7c298853d075a022400b848900020a6431387250e061efc076c29d02220474068c21101de090412181a509d2140c2cc80d1068e2302071c01709d60eb4070802d0112056424480e30a6214e429b879f0f021614108832f01da1c24398810f0e9903b619784eb0b0a08442c5837f092a101c1d6808902b21224076817106120b84085c3af0215043e184810b8bb603be2428487021d03b61bf849508520c6c31482d1038a233c1cf8133060d038e10d88fb05d1038601680170cca038c1aa848b01120004038854b01c1038e2458001109e01bc48684cb0a9a03863d186c881870d842fe406f84221ae2028c00114261612016c311005a0144357806f00020484150854b100e02ac4ac8a3b0631029e0d281d080df00b44a54051805a198c00b80510d6607e4000829f00a21acc2a58807060a0c62028c37f092a183c18d842912920e7c257844908ba049c1de402d805a01bc000867512820a64055813b002e122418880a7054215442d480c304ae038402883550cda0edc1f18389157d038644e8a3a818712645198387069a19b41f18abe80df005c1308845092e28cc1bc83fd05a100b600b884701dd005e00b802d0d6a08343b08a0b0d3200040ad402d802e0c44055802d00de03844b580890e0a1ca431580ed161a030c4b5862b0e521c1400082a1053e04440f780e3098a132c2c1890d08da0f6c44640ed81c225ac1b940e180021abc0908799054211f42a885850b520a3c3ef8a6080df00b400b810b032603b403789a70a9501be085819300020a84088829f07ca02240ac87b306ba0db419781a301c2067c4da81ef0d161a1c037419f87ca)) (q (ReplayFast.packedGroup 6 0x15bc13b83370e4109ee1f4870e84ef0bbc176898081ab120c06a405b8676016a139c3ad070d09c61d68342807b0eb401e401d877a007209cc139003904ae095801c84d30e8c00e426386020072126c37f0039092e1bd801c84930cfc00e4247866a007209ac1350039091619e801c84630cc438741d585da0bc41eb41958dc61ea434c4187824e1d8a07ec1270ec902fe10f8187017e203a00ec0fd003a1aba085c2d5057e042c17e40fd805a03f200ec231048a03f41be824503aa1cfc00086f301fa1d640a5801d04b619d41b8813a803b075439f80010de61d640ca801c829711f42c2824f045609fc47284b10296230a122c69307da1c5a07ec1d501f908f60c8804a81fb03f4379823d0e7d090612e822b02f22ca40a4832d020904a61208129040103f63ab80fd0d5e17240e9c25d0fd103ee1298279049221ec0158a9903a603ea120c20705560a0410f413784a604da101c203055d03f60ea873f01fa08f60008231901a195a07ec80d0e461d5c0ea80fd0eb21b2451d80af0d260d0c2c283e9042225dc3aa4227829a2d5a07ec6f3101a1c5c1f6869302d61cfc36483310e920c245248585029a14c407e42258d5216f20eac3370e2d065614286c881fb21f432b406b855a075407e806b00b1043e1c7810e805700ac0ca4099805602620d7c02b035d068e01581a2826f00ac09b41e78056079a10fc02b0449083e01588d081f700ac07d420d8056202a105c02b12e9081e015846e840700ac46941d78056075a100c02b0acd016601580588047008c27641ef8102287a006c02b001907b61b8808d0362089c29c84cb082d06c6235846d1155048e1ea81b08083048c02040e587aa0392070c3d501c1079e43780408317062c02041d187aa2ce20dec3d503d9067e46e804083270f9c020418f87c601020b7c3d5031d04761ea83aa822f0f543c740eb87aa0f12071c3bf008102d61f08040805700ac309409984a604dc156820904f501c604089da80831c64020833d0ea501060c980410e82026405a875d07020ddc16880e3023a1c62020c0e30cee046402086b1010202641aa83ad000201c437a85a5076e1c641c48331022e1d7c25982850d95038e05a875d01320d5402086b107061d040448171045214e43cf88d90e7502d602086b112d6074204cc2010eba067c3ad80990dbe10540208b230d6102660b78659033e08043ae80990dea012c0c881ee813305bc32c82010eba010435880990cee0dac0408119016902660de82510132235c0f38ae505c6038c16840998132094431880eb026225d413d827d11ad079e0b7865904021d7402086b112d6079a0f7c75b082a07ba100c20103a307443a0420182de196402086b100021bd40e286df04221cec496883f0ced07de108892c83df010435886951612007a0f5c26b04d2080441141e78e82026418f41dd83fe03b204cc1d102de010404c41db883a228a0e8c3370e3107161298498838709e412440b580821ac450684f70d9602d413c89ac837b09e436541af84a206f4098897504f606ba0dec2ad0562082c13d41bb84221eb20d9c25f092d010602086ca83630d041f741af840e0aaa062c0c50485069e1b288a083471db443a419585620ab414188d0822f1d2c3a9896502320d94024c583022d01060248041045501260248753032a0cd43a0419580921d4c19f8659032a000433b825b0de906560248753067e0cbc32c874b0002020c18486f5049e097436f875d08fa0dc40cf88ab083a1d6a024c0490e82065412d825d0cee1d741d6819f0eb6050c2f785830e320d0419889650cb10126318833b065a0122026c04d0285067e1f48718832b1bd400081938cb205be1a0871882d30f7c1f7415d823212720adc59f09de05a42b54153890606ac328414d82b22da20a1c36b13ed04de15882ab026e09ea09ec33b11bd04ee4f68423103904ce34086cf024f10540b5801e822b01bc11040f9884a06fc16f83cc819707c4000821d0a6e1e0426685310f22132c0b8821102b2218c54383cf004e22dc503856d03320b74159803502fe05f425b82bf0aae15642ad85550afa11041eb82ed0582013c08a8a05072a09ac06580f8814b029441a4123888e2b0a08ec337067a2aba08bc5a70f85044612a8668821f046458340f582320dc404186eb0dce03d42d283bb021e16242c185090bde037c0b48493091e017c16c84790ad215d420e82fe821f03bc1f9410b8ab615da07ac7790f2a2402076c11b054d0396072810481c706c412440d780121d1c000865e81ab09cc12081c9094d034616482cf085902ee0fa897c8117129425581c3149901ce015800d012a0534117406383e2128a030c47d13e9014614782790eca002437c401982a60064126404b8116012c028860b0156012202dc1510209014602582f30115012e19680010d1e0fb4389403982e21e0c54340318ad611ec3bd402d884605c400fc3cb0f0a16cc2f789fe802f14dc3c084231029004e0b889f28003005c00480310eb200b4009812100020a842a588070dfe1a6a009c009002e00c43ac8121005a1d8c00082a10a9a13e42a587950ee61c3431e863b032201843b280630cfa012c35b808900a2243443e807d0ff602ec00f821300261b4404d84bb01aa2d9c26a805900b600e2031c12100020a842a885a9081a153427c854b0ef2) (q (ReplayFast.packedGroup 6 0x18c4d1808f04ce2182029c6cd020a1d0c1ba82490cb61cac00086f7103e014c05441058e860014395874d06121b34124865b02a61614082825b104a19e2082c2490e5608ac08281490c69029e3c889e103ca05fc06c80a6823b078408e41fd884607b20efc3410e3506ce24f8005080e108c3b081b30cf2101c24f800508461d845968585042205c438d824506620cdc3a681b50e8504de1128a928133026409b41bd829e1972029c053051209ec118419780da1aaa0b7c21f055d059614e857a829f1914057c0af031e1932057c92b015d016e138805b02de0412083c4b1096608dc22d832b020e056c24a40e180ca2b0c11d81df029e05ba01ec03d103502be32d88c90c82250c19883370ca603840b2864901ae02bc24b8647080e2c7c32180e5845607f407241658caa24a428381c10cbd038607086491492097412f86470c8618fc54480be81c319543298309037a232432089290c06192c06b80af0c8e05942fc80110832003c2d7843908622c7c43482f90b16161c321832704c2026c07041658b62174a008c1f5147d003e20c8618800f03a40f340058ec6002449c400383e2154c15381130dc20a7c28d853b0f52058c0018197004a09f2001c6e102c607c400380030efe21343d08004800f00840f889b7053e058c0e581650be214dc2cf89db0442004410a8213051a0d641b3836305b21c0419d864a800700840f882a702261b8414f80ed02c6003c14d82830a56147c00180070bb2088426585ef00120012007c6e103e20a9c089802102c60a7c29b877f001209f2002c29f054e044c010859f000a09f2003c29b0a3e001c16282c707e900160ac877f08fa084423981ea8007008400280030022003c1148537099614ac2f783f50b3e07aa174c3370e390b9e025864082fb2a6c32440a187222d3a011c0a1004613c40be856313750b9634e82dd0d6e1a9419b86ab06621ab412289e707d2070435942dd85ba163c32142dd92a6279c352833105ba251c172869d007b0a143da82e7007a0b3c08e8a1104690b9e083881e85cb26ac16ec6a100021aac19b86a483b307644ec42d786d6046c50142d58ac20a0a12bc69d04ba08ac550868101d2063c35f418184ae0602164c3370cd90ad615d82d68553141c0854281871a292a131c30d06160b620cdc19b0c8503660e780d88213111408489de843b00e42c2420d90c61a22102c205066e2104374420592de1bbc03686ab150e16e429d851b043a1b64102868f017605ec56786c4840b1bbc10686c481c7038c51e84968133081404c410386a2040c01e42578a220a0a084c4b1021200f2125c2ad04960aaa035c06b0555092e09582008037201c00d405d80ba268a121ca4710d507160e28b2d05ca0a0211dcab7106908c611d8231055d08ee09c82ae844f1aa42fd420388462b020dacb63011a20ca030c0610b090686004853e830b10641e58809036902fe1088ab880570fb43c98333005500ee38e80670e3d00ae1f68715061200ec352802b032216440a4888b159e0fac1428afd0daa089c38d403b87da1fc4015c02b030a00ec199859a807709241a081a1155500ae05f802b0076083c154823a834320e40f3833b06821c7c0e08712817f081405f415b869a00f201dc1a1017e00ec101407d8f2a01f40ad401d8592098c00e81090751066e3298647033618fa088c243049e0442121ca010da50816102821e8387050400641a9900a00320d2c69d02c3058433241a38e3e1d940d1825304ba1b9435b821116320b720d1c76515fa125c24c840706aa0cdc3a383310ea20c2430e85b70f3e236457b8075045a1ada0c1c6fb00ae035a0a9c24f0346070a085c19115f9023e1b2849280fb01f404740c98496125204bc15102dd01b638983e901921d1403686ef04ba025c0c1822a812f01b4377809701931d0c20c80c90e8e11dc0d286d913a617a42f785f10f221f1c2d9837d0d1e0c5c21b85b514be29644bc83c902a611440b981fb05aa0c8c08541a58e8603243a3806d0dde21d40aa85b4819301b4377814b0e861c4c1f6868f02ce27ca036c2750ca600243a3823d0d1e1d0c03686d90c461c0406480cd848a1c4a064c16703f2106409089b7078615242a5854f006a00cc29e8527100e14bc0dc80f9079a06d40d481ab034a12dc15f842f0432155c25882b5009e099c24380cd048501b63a1806d04ae09543a286710192194c13ac3410e25032611e868f03b21f02036c0090e8e1684347874304ea099c03640c7818e032416c42b78fde1dd45198281885a0b3c139420b84d6285a067c12b0272016204bc74504ba168202ec281045a082c04b401582d61e1c3d482110a6214dc29e84cd0a561e0445b81b9037e0f4c07c8015034a05dc02e826b056e033c12142e384b604d410342df818e01dc06e42dd827e1d8a148c9ed0d35075615f855b052100c60ea803083d707540f5415b83aa056a16dc1d50811022e0ea808a85b307543bb417783aa05da16bc1d5072d0b4e0ea8a76859b075452742c783aa295a161c1d513290ae60ea85fe856f07544b342b583aa12e2152c1d50ad10a760ea84c685370754272404f83aa013a148c1d50ad50a0e0ea84c084fb0754439427b80a61792094c129040d09de0008644846304ac02c41d5846207541f6870e83ab079c13d89430e4a079c23a81d50b82) (ReplayFast.packedGroup 6 0x2bf400e86b700b6010402f865f00161d8c0ff80010e8e00a438680fd08320e0c00a884f0dc9017e00e805b0532015a02dc0410052016c02f876480b71bec12f87e100b5017e00e86b70016061a020c00b0ec6007435b80fd0082016e00e8183091214fc02d4041808214dc3c0801d0d6e05ac00588910ec5010600e86b713b6020419d865e807704d4014401d803a197c02081a11535007600e82450e3d0076055800b0ec6042c34d803b0df6035c02f8029003a0bd43b2405f80761bec085869b00161d8c386863b00bb07d4076854f0a5e153428b854b100e149c282800102ce10642b680f9079a02ec00881b903e60afc0e6814507ee155c25b81d50a3a013c03b835b021a06b201dc0ab02161a6c02e80db00be00ec3b2405f801601343b1405d8052096c3f4859680830924020891b0051010606d800b00821d9412e8093056d01060058763028617bc2d9810b052100f61e583c902e6057c25b402f87162672014c00b0cf202dc2f680290cfa00bc164867112860cc433981c10cc900be2f680b7001600ba014c5ed016e002c014802f848a250a014c5ed001619b41a08337066218fc33880010cd200f4332402382d60004447854b00371dcc00d401d882a059c082400b87d2010438f801d0046002c326844f005224e4017866d035e161402e81bb05c9017600e844f005224e4005864d00821c7c011802f0cda096c41385ef0b6627b45bf8688805f01741b5811908ee043c24787150bea17bc2f9832d0a12160c2d4896f0106030c57a8a5d034e24dc01780df0726017c17f807b01a501761b581190c3622f408785e90bea17bc2f987150a7a1f1c28485830b520cb44b789310106030c0d3846d08ca043406f805f05fe03540b240238e561c54011830900b9008e011805d848e237a011c023089e00a449c81af0b0a01045a0801d0e3e11dc005864d00ba05d4172405d889e00a449c802305c606da011c66d0e2a010400e871f08ee002c326844f048e25bc101801d8046091435f8023048a1c74020871f00161934227802912720fac123872b0d1225bc38a8a490612161402e801d0cda025c172816b029a14c4149401d826a097c1268ae10496126c00e82d080bb113c011824712de091438e800b0c9a020c044805c80cb05540b8880305c9008e059800b037a0644032844f005224e40398321065a0fa438e80230cda06bc12f858500ba08443de820c80bb113c01489390cda097c00582e5034a200c103805d0b21008e05a8471089e00a449c896f0322002c06d802301460b92011c08306ca046437e816b0ed222b451382bd0b7a13dc29c8b7303de133c01180f1005d01ce1f4844f005224e405a804100e621dc172800b0e3a027c3368205062209c204fc0810e2a186c0b58a270a6214e429b815d0d7e22243cf84cd0f0200cc01a8a4903de2d8c4b083cf0b0a027c21282bf014e156c14140738322113c0148939001601cc06d83e90e3a028e12086be812f036c005824100fd01ce005807307d209c2039c02906220ba410282c880d701ac11b4065889e00a449c800b0082016e0d1865e807709043684029808200a2005c2490076002c1f486bf07d200ac344400b8076010422789390012002a01dc44f00b6002449c803b0b0a0fa435f82791076028c10080c1055d016e020813e8077016c172813d04220fa4020844f0e3e1afc004816b066624e438a81290076097c0da866c80b70104227833b03420d0403689390e3e1e9435f812904ba2d62020c05b05ba01040bf8333016a0fa40e98117045e003405e815104721afa02dc07307d60fa43448041016a016c0bf83330f4a074c04b858500ca1afa04bc1f7163e19b4203831b168a1252032cac300ca112404b407387d200b438e405b91be0cec020c44f02de24e40658aed0082016c0b783eb016a02e4039832d04ca039205cc3e90c9a016c0bf844f02de24e41f582e700820fa416e85850e3a11f409082110c361bf4106816b0f52103c16984cb0a9617bc4e581eb0541010605c83eb008204040704031897a00c205cc64500b605fc227816f127208f417381d90d9d016e02d8585042a0fa405c82cf016a1afc14780eb096502e6083810901720ec2084c10702fe0cb4084421584b20fc2083c16f089e24e4065c3e903c5016e227816f1272127c57683eb015e000402d80b50d1e0004065819680b72bb41f583e902fe02d41968107052a016a0f2c65d00021d120bfc24502fd078e0f1864c81d70064075417f848e113c0b7893902fe078e000871282ff0924326416f83c611841f481e50d7e0a140b7817e83cb2cd435f41e390362bb209dc36b027507863bf858482df1dc40b741d3859e04220bfc81f13d2090a0a9c3750d2d052e1e58af30b5e078c3e3898f0555012608c804911b1052635d82770d890416264888e81530af415a40058ec200143b181df0cb6000437b825d0a0e1b32002c7610c6a127c0e98004811f1d0c3b08053011e1d8c23b83630151023e3a1876100a60d8c047814b01530dd409d8696811f1d843a183750d2e1bdc000865b011e2634030408f8e861d8402986cd0dee1d8405486f70cf2046c000865b0ec20dd434b863300c6108c0b38265011e08fc05285f50be61d342a9852d0b521f2c15181f30372071c53140a98002196c1ba822b10a619e431a84230236)))) (q (q (ReplayFast.packedGroup 6 0x50a012c01700c207c421182d7013e024a00ec02d05c9000e0258003002e1a641b1800b00320b9402f85d700b6124a001c02f0096005c00182e5003a0154005808e8007015c017804b002e05640b5800300f618dc385800b0ec207fc0128585032a14c429b84cb0b1613343c0854d033226d430f898b041605ec133829b04660ae404d811f071612b2012c00b0ec21c2c31b816b02b201440128097046a1d3c04d817b14de144c28a858b0ee6201c0b684ad04420f2c2ec838b05b5000e0b58363024e029c05a81f10846212c03b85f50a9614b4001829f038e06e202bc01700ae018c35d405583fe0152031c04b00160064047806300aa007600e807a80ab059c20c836314ca0154425815705ae076c28a85f502260be405d819d0a5a072c0bb81be80af0b9400581330d99005e0858017001603141ba805704ba094c034858480af03f40608056818b042c13680f3018a08d4005824502d1031608580a504d9015e02b80c6813b125c519809c80af0ab4155812b03ad005e00b810b00ae039c145406980720b9202bc017021603141078057019e03c202bc28b002f091c00b800b00ae01b400c82490e56023c0b38419048a01a43268715102e03ba02bc01700ae1d14124806980fe24a202bc2e5002e043c03480570d1d01a6211800b00e214dc3c08a730e861cac1b880690e99043e00b82e5084605c40f6810e802f091c0858017021b086c065806b034900ee05f8584802f0b940858017007625ba00bc2e5021a002c08580170ec200ee01d821c802f05c400b887c821f0924329410d849224a2085c247005e012c12480011251042601180190cfd041e0698498819f029445a80ce807700ec05880d50559041605880c682030384158406b814a01aa07ec139146903d610480c081b7097400587ef092e28cc068c0d101b5025e04b823681e7029406340f1814a0aba075c045045902f605e80c68183030c060805881cf029406440ad81ba0ac2043c42f086e025c063402f805e012c00580870d760cec056832d1286062c00640ad805e0cdc025408981ae1262017c3c1005e19240438084805f00bc20c8938805f00bc04386a10d0a05ac1e5802f010e1a14350816b011220c2043c3ed0dd100be01783c080f328cc5128496805f00bc03c87fd0d0901e60178a9b0322244c07286ba805f244c378830903a205f407589390c2a039c37c841d06c6019403c85e90bde17c42f981110b16160c2d4847d11622bd418a808701e603c4017838b015a12b2079c6f10612107403285ef0b060d8c0c640f1858606ac218850a81cf03c407583110016034c0798389002a039c16582cf07f6036c24a40f382fa020c075811906ca0c2451540f18d7603ac374893906622d52075c2450dd1039e00a811d0191036e06d82728053039c01440e3824a00a2070c1310051037e096802881bb04bc01440d7870600a206ac2510051034e1308028819b097c01440cb84b600a2048c091005100562578014819312cc00a40c789620052062c2690029030e144801481830a1c00a40bd852a0052059c297002902c613f8014814b0a1400a4097851e0052042c00b024501e600080f480e710640d94025814a0092033c00b06e9012e04b86ee8063058c3c280708047008c0258001012e00c429b80710f5202c40144031809600c40118001012e032420387810c3900c60908023009626bc2a5877302c6000404b80310706213c0f04031809600a40408a36804702cc0908023009607c44ec895500ce01cc2a5808500f2084c2138413083a1e5405380b5006102e6005871a816f09ac06240b5801618ca011c00b0ec218dc0258023016700041238096814f002c38440a381ba037c02180c680d701ac11a409f84aa00a204bc197019a09d400587430c46194c011804a80ab07c45328054812b0de4014407d8282164203dc1e50df101de3b9807c80e7019c153846b142901a6044830903622302033c4a10f4d017e0058152808b02540144019808a006434783370d110066005815300be1a6420e801900d21a1412d824f0e5600a42c2869106e211f424885ef0b0603bc03340698002019e12486408033002c0a9805f0d3210741b184930bde17c42d9852f00ce1a1400080630c82114c2178a9702aa0064034802880331a1400480150016018c34c8153083a124c2fa855301b6046c13282a304ce12d400c800c80cf1a24005805f0d32054c20e8363092617bc2c1825b00520d0432080ef06621a4202fc31100be1a22032c3630925017e347825d0d0a00041a0864080af05c40fe4025804a010600581de804b00540208025001202ac02b82e5062e05f412b825d045a200c05e899102f1015e02080250016015c02f825301c5017e21f8041004a09240c7805706661c540cf816b0016161410881b50052097c07140578436015a012c249002a010421f83110012017c23f84830902161403282e5086e11c45438137126a2b442d7802503d207ec17c858b0f221f1c52c818904460a9448582cd0abe03cc25682c080cb002c055817d131a071202fc0090156017c172817d04ba1064032814a80bf089c21b89f100be0ccc313405f883210dc23884a50726129c4f88a8708e216bc2d987910baa296406c885d05820bec16a405b8bde16cc5434041802a10fc12487a500ce00761a0871c802b) (q (ReplayFast.packedGroup 5 0x5c400a805f0832006c00f869880370b9400a805f150e16e429d80010016003432081710042027406682530035008617280f3020a045200ac2e502e200340008017002a008402f8a870b7216cc29d85ef0286288c32e402185ca017c10e80b101aa041406482ad055603fc0eb401585ca003400083ed002a002c0a986bf015e03ec00dc0810075005600080cd05522bb404e80c7018603041078100801b0054006801900020d04010400d801a00560c88084801b0b941a0801700be2a1c2d985ef001a050c38e805f089e0d044a1800105ca017c006802b0132161405f808d0035003654385b30bde106422783410002005c0068015004300ac35f400d800200344a1401b86761b1200ac69906760194347400f805a1d82006c0dd019a0ab407a80ac800702a44984001805e0004001800f002a012c196800d042e1afa00ac31103c5003e1f6800080070d0400180010d7e204c3b7400380020b9401188c900060004007833b0095003e0f382e5011a05c40338341017e061435f80870da9000e0018001001e034c0d4400f805e000c1728023029e002c01780010322054c0fc801708320b940b88341062e0ccc35f8a87126a16e421780870a5a031c00a80bd0b0a06fc059810302b6016405f803f01be01d401440038002019c01780010006006c010804507da003a010c14903c60cc4137401b800602441a0800f845a027c2c2871d08fa2acc117400380020b940168a0a8003000401a800106521902000c003005e0004025800f066e02e2007c003005e005c09081ff02ce106400780ed0786152c010880705c20172007c02f083207fc0b38121000200ca001c01b0a320cec001801b001e1224025800b0009006e017801b004a005a01bca33092e034424c40258832046c0b381f1054e1e342a4854b0a9a153c010853d0a4e201c28b852f03e606e40df83cd01f202ec22981c907ee010c1598145006e1354269851f09760a9402781ad0432121c05b401b8006003c00d80d30912041c24b809501ae2bbc002804a8037000c007844f01a601e2007c02f001e005c1728a7b0096006c19d8518801f0b9400b802f001e010428c400f82ce07c420c8a8d0a9a17542948907054e003c00881bf02260be40e78177116e1aa428a401b82d6046c0ff81dd0f1a152c010801a8007000c012803582121a12012c025000602ac174807a8067223c3c6854b006a00cc2938807037e0f3407c84df008d0096001802f03b2005a001c0030032000c34c802d0cfd000e012865d00060ce438e40258006005c00e802504360c4428c842313ea187423e85b300a2066a012c01d005e009400140518bde) (ReplayFast.packedGroup 4 0xdd410d82f7000a09740cb832d036e03940c58634801b000c0058001001224e4065800d091203ac047400d9272032c10d82f7000a02240cb400380060b94000800b00be010403980310a31000e172802d0002002449c82f7019a000c044896e800706dc000800912720bdc02f82e5016a029c00580410a321c6c3b48331031e0aec15e8a4905ca00042c287a90422218c2988411028e098c0a6400183ce005c000800d001e004400580030322005400d804d0cba250c03f833700d9006e000810d001d005600d808e8007054c001806b05160062001c0150032232408c8419049e16141f686fd003e050c1b5847d0bd627cc2f485f50bde186c17c815f0f2214242c185b305be0f24001803c803f1b3c052878a802b006406580150412083c06080e30559005606582ab0562038406040118002003c12e806b002e00440c88161002a00dc00dc33712850056000800f04ba01ac57640118002003c0e18018801f000417280150036003c54385b30baa00e42c28105085e0042007c00b001d006e00a82e5001a000400b801b003e2a1c2dc853b00e2053a00fc00b05ca196c05380b500e2046404085310a7214dc2678781140e18742038425165a12542c28355028e028a00dc001002a0b94066800b092e027420380f3020a01bc431401585ca))) (q (ReplayFast.packedGroup 3 0x1064540400b800600040058477001200bc0078013001a0b92007c0030002001c000800b001200bc00e80cb00320cc40c98003000211dc20c8437001e1cf441e89f0801f000c0008477083227aa005c00b0489003606580ea80170004001800b001a0064074818e801b0004004802f019620142e380010012070c017400b83ce0b94002c17102b20004001841915a210dc1e58b7905f60be42d781e90b161e443e38a59004e062414082cd000a0b041c789f1011611a405040058abe1594152829d08fe0e4c4bc40038016000c002800d048e014a006c0010016054c006800508ee04ea002c0410016000400489390006) (q (ReplayFast.packedGroup 2 0x40058019001200bc002807d0e39002e000800b07a20b92005c0050e3a0004004802f05ca001400186890d7e03ec10e4005866e00140008477000613fc2f785b313da2a1c17283ed00310016122818f0002002c004802f000a0b941a0833101b61d1432e874f06ca020c024400b80160912006c0030002) (ReplayFast.packedGroup 1 0x40028007000500160008003001600640028477062e11c400687910f8e009c549891f12f2036407b89f3160a057c0fd8180800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2216566 : (runProg 6 (evenMask 217) (s2216566,get4 s2216566 0) p2216566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h27 h28 h30 h36 h44 h50 h52 h58 h60 h64 h66 h73 h92 h113 h124 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2216566 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1201,(R u113 (R u101 Z2738 101) 113),Z3886⟩,⟨Z452,Z1584,(R u57 Z3117 57),(R Z3982 u27 27)⟩,⟨(R u71 Z742 71),Z2051,Z3443,Z4085⟩,⟨(R Z938 u27 27),Z2372,Z3708,(R Z938 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u50 Z2770 50),Z3919⟩,⟨(R Z519 u27 27),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3230,Z4019⟩,⟨Z777,Z2170,Z3521,Z4114⟩,⟨(R Z1017 u92 92),Z2414,Z3756,(R Z1017 u92 92)⟩⟩,⟨⟨(R u22 Z261 22),(R Z1469 u30 30),Z2830,Z3940⟩,⟨(R u108 Z579 108),(R Z1787 u36 36),Z3323,(R Z4039 u27 27)⟩,⟨(R u1 Z814 1),(R u124 (R u108 Z2269 108) 124),Z3609,Z4135⟩,⟨(R u7 Z1132 7),(R u121 (R u113 Z2529 113) 121),Z3791,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z339 7),Z1545,(R u116 Z2892 116),Z3960⟩,⟨Z679,(R u37 Z1913 37),Z3380,Z4061⟩,⟨(R u50 Z873 50),Z2340,Z3645,Z4163⟩,⟨(R u71 Z1175 71),(R u124 (R u116 Z2678 116) 124),Z3854,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1225,(R u50 Z2754 50),Z3899⟩,⟨Z456,Z1589,Z3158,(R Z3987 u36 36)⟩,⟨(R u71 Z751 71),(R u57 Z2067 57),Z3458,Z4095⟩,⟨Z952,Z2382,Z3715,Z952⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2781,Z3924⟩,⟨(R Z541 u73 73),Z1634,(R Z3234 u64 64),Z4024⟩,⟨Z790,(R Z2194 u44 44),Z3530,Z4118⟩,⟨(R u22 Z1028 22),Z2430,Z3762,(R u22 Z1028 22)⟩⟩,⟨⟨Z288,(R (R Z1495 u89 89) u125 125),Z2841,Z3945⟩,⟨Z609,(R u101 Z1891 101),Z3331,(R Z4043 u27 27)⟩,⟨(R u65 Z840 65),(R u37 Z2291 37),Z3614,Z4140⟩,⟨(R u7 Z1145 7),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3806,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1555,(R u57 Z2924 57),Z3965⟩,⟨Z701,Z1958,Z3386,(R Z4067 u36 36)⟩,⟨Z878,Z2344,Z3663,Z878⟩,⟨(R u22 Z1186 22),(R u124 (R u116 Z2690 116) 124),Z3873,(R u22 Z1186 22)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1242 57),(R u50 (R u22 Z2760 22) 50),(R Z3905 u27 27)⟩,⟨Z478,Z1594,(R (R Z3183 u30 30) u58 58),Z3991⟩,⟨Z764,Z2117,Z3501,(R Z4104 u36 36)⟩,⟨Z970,Z2389,Z3722,Z970⟩⟩,⟨⟨Z152,(R (R Z1339 u89 89) u122 122),Z2807,Z3930⟩,⟨Z557,(R (R Z1658 u92 92) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4029⟩,⟨Z798,(R u124 (R u108 Z2257 108) 124),Z3563,Z4124⟩,⟨Z1067,Z2450,Z3776,Z1067⟩⟩,⟨⟨(R u71 Z320 71),Z1529,(R (R Z2880 u52 52) u64 64),Z3950⟩,⟨(R Z621 u5 5),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3339,(R Z4049 u27 27)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 Z2317 101),Z3618,Z4146⟩,⟨Z1151,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3826,Z1151⟩⟩,⟨⟨(R u1 Z395 1),Z1563,(R u57 Z3010 57),Z3971⟩,⟨(R u7 Z716 7),(R u37 (R u7 Z1974 7) 37),Z3427,Z4071⟩,⟨(R u50 (R u22 Z882 22) 50),Z2348,Z3670,(R u50 (R u22 Z882 22) 50)⟩,⟨(R u22 Z1193 22),Z2700,Z3877,(R u22 Z1193 22)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u57 Z1254 57),(R u50 (R u22 Z2766 22) 50),Z3913⟩,⟨(R (R Z490 u66 66) u73 73),Z1606,(R (R (R Z3207 u122 122) u125 125) u128 128),Z3997⟩,⟨Z771,(R (R Z2141 u44 44) u58 58),Z3512,(R Z4109 u36 36)⟩,⟨(R (R Z992 u28 28) u52 52),Z2406,Z3746,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2813,Z3936⟩,⟨(R (R Z571 u28 28) u44 44),Z1712,Z3318,(R Z4034 u27 27)⟩,⟨Z804,(R u108 Z2264 108),Z3569,Z4130⟩,⟨(R (R u22 Z1098 22) u30 30),(R (R Z2460 u44 44) u64 64),Z3783,(R (R u22 Z1098 22) u30 30)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1536,(R (R Z2885 u52 52) u64 64),Z3955⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 Z1909 37),Z3359,Z4056⟩,⟨Z866,Z2332,Z3633,Z4152⟩,⟨(R u71 Z1167 71),(R (R Z2616 u49 49) u52 52),Z3830,(R u71 Z1167 71)⟩⟩,⟨⟨Z443,Z1580,(R u57 Z3110 57),Z3976⟩,⟨Z728,Z2025,Z3434,Z4077⟩,⟨(R (R (R Z913 u66 66) u86 86) u114 114),Z2365,Z3692,(R (R (R Z913 u66 66) u86 86) u114 114)⟩,⟨(R u22 Z1197 22),(R Z2722 u49 49),Z3881,(R u22 Z1197 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1202,(R u101 Z2742 101),Z3895⟩,⟨Z453,Z1585,(R u57 Z3118 57),Z3983⟩,⟨(R u71 Z746 71),Z2052,Z3446,Z4087⟩,⟨(R Z943 u27 27),Z2374,Z3710,(R Z943 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u50 (R u22 Z2771 22) 50),Z3921⟩,⟨Z525,(R (R Z1630 u30 30) u64 64),Z3231,Z4020⟩,⟨Z778,(R Z2191 u44 44),Z3524,Z4115⟩,⟨Z1023,Z2418,Z3758,Z1023⟩⟩,⟨⟨(R u22 Z264 22),(R Z1470 u30 30),Z2832,Z3942⟩,⟨Z599,(R Z1788 u36 36),Z3324,(R Z4040 u27 27)⟩,⟨(R u1 Z817 1),(R u108 Z2271 108),Z3610,Z4136⟩,⟨(R u7 Z1137 7),(R u121 (R u113 Z2532 113) 121),Z3792,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1547 u86 86),(R u57 Z2919 57),Z3962⟩,⟨Z683,(R u101 Z1938 101),Z3382,Z4063⟩,⟨(R u22 Z875 22),Z2341,Z3647,Z4164⟩,⟨Z1182,(R u124 (R u116 Z2681 116) 124),Z3861,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1228,Z2755,Z3900⟩,⟨Z457,Z1590,(R (R Z3179 u58 58) u64 64),Z3988⟩,⟨Z758,(R u57 Z2070 57),Z3463,Z4099⟩,⟨Z958,Z2383,Z3716,Z958⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2793,Z3925⟩,⟨Z546,(R (R Z1654 u92 92) u128 128),(R Z3235 u64 64),Z4025⟩,⟨Z794,(R u108 Z2203 108),Z3531,Z4119⟩,⟨(R u22 Z1032 22),Z2434,Z3763,(R u22 Z1032 22)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1496 u89 89) u125 125),Z2847,Z3946⟩,⟨Z611,(R u101 Z1892 101),Z3333,(R Z4045 u27 27)⟩,⟨(R u65 Z843 65),Z2299,Z3615,Z4142⟩,⟨(R u7 Z1146 7),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3818,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1556,(R u57 Z2925 57),Z3966⟩,⟨Z704,(R u37 (R u7 Z1962 7) 37),Z3390,Z4068⟩,⟨(R u50 Z879 50),Z2345,Z3665,(R u50 Z879 50)⟩,⟨Z1187,(R u124 (R u116 Z2691 116) 124),Z3874,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1244 57),(R u22 Z2762 22),(R Z3906 u27 27)⟩,⟨Z482,Z1595,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3992⟩,⟨Z768,Z2135,Z3508,(R Z4105 u36 36)⟩,⟨Z976,Z2392,Z3724,Z976⟩⟩,⟨⟨Z155,(R (R Z1388 u89 89) u92 92),Z2808,Z3931⟩,⟨(R Z567 u28 28),(R u37 (R u1 Z1666 1) 37),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4030⟩,⟨Z799,(R u124 (R u108 Z2259 108) 124),Z3564,Z4125⟩,⟨(R (R Z1072 u69 69) u86 86),(R (R Z2456 u44 44) u64 64),Z3778,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨(R u71 Z330 71),Z1530,(R (R Z2881 u52 52) u64 64),Z3951⟩,⟨(R Z625 u5 5),Z1905,Z3351,Z4050⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z2325 u105 105) u125 125),Z3619,Z4148⟩,⟨(R u71 Z1158 71),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3827,(R u71 Z1158 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1568,(R u57 Z3011 57),Z3972⟩,⟨(R u7 Z722 7),(R u101 (R u71 Z1999 71) 101),Z3430,Z4072⟩,⟨(R u50 (R u22 Z883 22) 50),Z2353,Z3689,(R u50 (R u22 Z883 22) 50)⟩,⟨(R u22 Z1194 22),(R u37 Z2703 37),Z3878,(R u22 Z1194 22)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1288,Z2767,(R Z3915 u36 36)⟩,⟨Z493,Z1614,(R (R Z3208 u125 125) u128 128),Z3998⟩,⟨Z774,(R Z2142 u58 58),Z3515,(R Z4110 u36 36)⟩,⟨(R (R Z995 u28 28) u52 52),Z2407,Z3750,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨Z184,(R (R Z1392 u92 92) u123 123),Z2815,Z3937⟩,⟨(R (R Z572 u28 28) u44 44),(R u50 Z1729 50),Z3319,(R Z4035 u27 27)⟩,⟨Z807,(R u124 (R u108 Z2265 108) 124),Z3570,Z4131⟩,⟨(R (R u22 Z1100 22) u30 30),(R (R Z2461 u44 44) u64 64),Z3784,(R (R u22 Z1100 22) u30 30)⟩⟩,⟨⟨Z334,Z1538,(R u116 Z2886 116),Z3956⟩,⟨Z652,(R u37 Z1910 37),Z3372,Z4057⟩,⟨(R u50 Z868 50),Z2333,Z3635,Z4158⟩,⟨(R u71 Z1171 71),(R (R Z2618 u49 49) u52 52),Z3833,(R u71 Z1171 71)⟩⟩,⟨⟨Z444,Z1581,(R u57 Z3111 57),Z3978⟩,⟨(R u71 Z733 71),Z2031,Z3436,Z4078⟩,⟨Z917,Z2367,Z3696,Z917⟩,⟨(R u22 Z1198 22),(R u101 Z2729 101),Z3882,(R u22 Z1198 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1213,(R u113 (R u101 Z2745 101) 113),Z3896⟩,⟨Z454,Z1586,(R u57 Z3123 57),Z3984⟩,⟨(R u71 Z748 71),Z2053,Z3452,Z4089⟩,⟨Z945,Z2375,Z3712,Z945⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1312 u28 28) u58 58),(R u50 (R u22 Z2772 22) 50),Z3922⟩,⟨Z529,(R (R Z1631 u28 28) u64 64),(R Z3232 u64 64),(R Z4022 u36 36)⟩,⟨Z787,(R Z2192 u44 44),Z3527,Z4116⟩,⟨(R u22 Z1025 22),Z2420,Z3759,(R u22 Z1025 22)⟩⟩,⟨⟨(R u22 Z267 22),(R Z1471 u30 30),Z2834,(R Z3943 u27 27)⟩,⟨Z602,(R u37 Z1874 37),Z3327,(R Z4041 u27 27)⟩,⟨(R u1 Z823 1),(R u37 Z2278 37),Z3612,Z4138⟩,⟨(R u7 Z1139 7),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3801,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1550 u86 86),(R u57 Z2921 57),(R Z3963 u27 27)⟩,⟨Z685,(R u101 Z1939 101),Z3384,Z4064⟩,⟨(R u22 Z876 22),Z2342,Z3651,Z4167⟩,⟨(R u22 Z1183 22),(R u124 (R u116 Z2682 116) 124),Z3866,(R u22 Z1183 22)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z1230 u86 86),(R u22 Z2757 22),Z3903⟩,⟨Z459,Z1591,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3989⟩,⟨Z759,(R u57 Z2074 57),Z3477,Z4101⟩,⟨Z961,Z2385,Z3718,Z961⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2802 u86 86) u114 114),Z3926⟩,⟨Z547,(R (R Z1655 u92 92) u128 128),(R Z3236 u64 64),Z4026⟩,⟨Z795,(R u124 (R u108 Z2252 108) 124),Z3534,Z4122⟩,⟨(R Z1049 u5 5),Z2435,Z3764,(R Z1049 u5 5)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1499 u89 89) u125 125),Z2855,(R Z3948 u36 36)⟩,⟨Z612,(R u101 Z1895 101),Z3335,(R Z4046 u27 27)⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 Z2304 101),Z3616,Z4143⟩,⟨(R u7 Z1148 7),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3823,(R u7 Z1148 7)⟩⟩,⟨⟨Z386,Z1557,(R u57 Z2928 57),(R Z3968 u36 36)⟩,⟨Z705,(R u37 (R u7 Z1971 7) 37),Z3424,Z4069⟩,⟨(R u50 Z880 50),Z2346,Z3666,(R u50 Z880 50)⟩,⟨Z1189,(R u124 (R u116 Z2693 116) 124),Z3875,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1245 57),(R u50 Z2764 50),Z3909⟩,⟨Z485,Z1597,(R (R (R Z3205 u122 122) u125 125) u128 128),Z3994⟩,⟨Z769,(R (R Z2138 u44 44) u58 58),Z3509,(R Z4106 u36 36)⟩,⟨Z982,Z2395,Z3733,Z982⟩⟩,⟨⟨Z158,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2810,Z3932⟩,⟨(R (R Z569 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R (R Z3263 u123 123) u125 125),Z4032⟩,⟨Z800,(R u124 (R u108 Z2261 108) 124),Z3566,Z4128⟩,⟨(R u22 Z1088 22),(R Z2457 u44 44),Z3780,(R u22 Z1088 22)⟩⟩,⟨⟨(R u71 Z331 71),Z1532,(R Z2883 u64 64),Z3952⟩,⟨Z628,(R u37 Z1906 37),Z3352,(R Z4053 u36 36)⟩,⟨Z864,Z2329,Z3620,Z4149⟩,⟨(R u71 Z1161 71),Z2594,Z3828,(R u71 Z1161 71)⟩⟩,⟨⟨Z440,Z1569,(R u57 Z3013 57),Z3973⟩,⟨(R u7 Z723 7),(R u101 (R u71 Z2000 71) 101),Z3432,Z4074⟩,⟨(R u50 Z884 50),Z2358,Z3690,(R u50 Z884 50)⟩,⟨(R u22 Z1195 22),(R u37 Z2710 37),Z3879,(R u22 Z1195 22)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1296,(R u22 Z2768 22),(R Z3916 u36 36)⟩,⟨Z497,(R (R Z1627 u28 28) u30 30),(R (R Z3209 u122 122) u125 125),(R Z4017 u27 27)⟩,⟨Z775,(R (R Z2143 u44 44) u58 58),Z3517,(R Z4112 u36 36)⟩,⟨(R (R Z996 u28 28) u52 52),Z2408,Z3752,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1393 u89 89) u123 123),Z2821,Z3938⟩,⟨(R u108 Z576 108),(R u50 Z1732 50),Z3321,(R Z4036 u27 27)⟩,⟨Z810,(R u124 (R u108 Z2266 108) 124),Z3589,Z4132⟩,⟨(R (R u22 Z1101 22) u30 30),(R Z2485 u128 128),Z3786,(R (R u22 Z1101 22) u30 30)⟩⟩,⟨⟨(R u7 Z335 7),Z1539,Z2888,Z3958⟩,⟨(R Z675 u30 30),(R u37 Z1911 37),Z3373,Z4058⟩,⟨(R u22 Z869 22),Z2335,Z3642,Z4160⟩,⟨(R u71 Z1172 71),(R u116 (R u113 Z2624 113) 116),Z3835,(R u71 Z1172 71)⟩⟩,⟨⟨Z450,Z1582,(R u57 Z3112 57),Z3979⟩,⟨(R u71 Z736 71),(R Z2033 u36 36),Z3437,(R Z4079 u36 36)⟩,⟨Z921,Z2369,Z3703,Z921⟩,⟨Z1199,(R u113 (R u101 Z2732 101) 113),Z3883,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1217,Z2753,Z3897⟩,⟨Z455,Z1588,(R u57 Z3124 57),Z3985⟩,⟨(R u71 Z749 71),Z2057,Z3456,Z4093⟩,⟨Z948,Z2377,Z3713,Z948⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1313 u30 30) u58 58),(R u22 Z2773 22),Z3923⟩,⟨Z538,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z3233 u64 64),Z4023⟩,⟨Z788,(R Z2193 u44 44),Z3528,Z4117⟩,⟨(R u22 Z1027 22),Z2427,Z3760,(R u22 Z1027 22)⟩⟩,⟨⟨(R Z269 u5 5),(R Z1472 u30 30),Z2837,Z3944⟩,⟨Z605,(R u37 (R Z1888 u5 5) 37),Z3328,(R Z4042 u27 27)⟩,⟨(R Z833 u49 49),(R u37 Z2285 37),Z3613,Z4139⟩,⟨(R u7 Z1143 7),(R u50 Z2560 50),Z3803,(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1553,(R u57 Z2922 57),Z3964⟩,⟨Z700,Z1957,Z3385,Z4065⟩,⟨(R u50 (R u22 Z877 22) 50),Z2343,Z3661,(R u50 (R u22 Z877 22) 50)⟩,⟨(R u22 Z1184 22),(R u116 Z2683 116),Z3868,(R u22 Z1184 22)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1231 u86 86),(R u50 Z2758 50),Z3904⟩,⟨Z460,Z1592,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3990⟩,⟨Z761,Z2086,Z3500,(R Z4103 u36 36)⟩,⟨Z966,Z2388,Z3719,Z966⟩⟩,⟨⟨Z141,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2806,Z3929⟩,⟨Z551,(R (R Z1657 u92 92) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4027⟩,⟨Z796,(R u124 (R u108 Z2255 108) 124),Z3536,Z4123⟩,⟨Z1060,Z2437,Z3775,Z1060⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1527,Z2859,Z3949⟩,⟨Z615,(R u101 Z1901 101),Z3337,(R Z4048 u27 27)⟩,⟨(R u65 Z849 65),(R u101 Z2311 101),Z3617,Z4145⟩,⟨(R u7 Z1149 7),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3824,(R u7 Z1149 7)⟩⟩,⟨⟨(R u1 Z392 1),Z1562,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3969⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1973 7) 37),Z3425,Z4070⟩,⟨(R u22 Z881 22),Z2347,Z3668,(R u22 Z881 22)⟩,⟨Z1191,(R u116 (R Z2696 u114 114) 116),Z3876,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u57 Z1253 57),(R u50 Z2765 50),Z3910⟩,⟨(R (R Z488 u66 66) u73 73),Z1598,(R (R (R Z3206 u122 122) u125 125) u128 128),Z3995⟩,⟨Z770,(R (R Z2140 u44 44) u58 58),Z3510,(R Z4107 u36 36)⟩,⟨(R Z991 u28 28),Z2401,Z3739,(R Z991 u28 28)⟩⟩,⟨⟨(R Z163 u36 36),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2811,Z3935⟩,⟨(R (R Z570 u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),Z3317,Z4033⟩,⟨Z801,(R u124 (R u108 Z2263 108) 124),Z3568,Z4129⟩,⟨(R (R u22 Z1097 22) u30 30),(R (R Z2458 u44 44) u64 64),Z3782,(R (R u22 Z1097 22) u30 30)⟩⟩,⟨⟨(R u71 Z332 71),Z1533,(R (R Z2884 u52 52) u64 64),Z3953⟩,⟨Z635,(R u37 Z1907 37),Z3353,Z4055⟩,⟨(R u22 Z865 22),Z2330,Z3632,Z4151⟩,⟨(R u71 Z1165 71),(R (R Z2615 u49 49) u52 52),Z3829,(R u71 Z1165 71)⟩⟩,⟨⟨Z441,(R Z1579 u27 27),(R u57 Z3106 57),Z3975⟩,⟨(R u7 Z725 7),Z2011,Z3433,Z4075⟩,⟨Z892,Z2361,Z3691,Z892⟩,⟨(R u22 Z1196 22),(R u37 Z2716 37),Z3880,(R u22 Z1196 22)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1309 u28 28) u30 30),(R u22 Z2769 22),Z3918⟩,⟨Z500,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3211,Z4018⟩,⟨Z776,(R (R Z2168 u105 105) u122 122),Z3519,(R Z4113 u36 36)⟩,⟨(R u116 Z1000 116),Z2411,Z3754,(R u116 Z1000 116)⟩⟩,⟨⟨Z247,Z1447,Z2824,Z3939⟩,⟨Z577,(R Z1734 u36 36),Z3322,(R (R Z4038 u27 27) u36 36)⟩,⟨Z811,(R u124 (R u108 Z2268 108) 124),Z3596,Z4133⟩,⟨(R (R u22 Z1102 22) u30 30),(R u121 (R u113 Z2525 113) 121),Z3787,(R (R u22 Z1102 22) u30 30)⟩⟩,⟨⟨(R u7 Z338 7),Z1542,(R u116 Z2891 116),Z3959⟩,⟨(R Z678 u30 30),(R u37 Z1912 37),Z3375,Z4060⟩,⟨(R u50 (R u22 Z871 22) 50),Z2336,Z3644,Z4161⟩,⟨(R u71 Z1174 71),(R u116 Z2627 116),Z3841,(R u71 Z1174 71)⟩⟩,⟨⟨Z451,Z1583,(R u57 Z3116 57),Z3981⟩,⟨(R u71 Z740 71),(R Z2034 u36 36),Z3439,Z4082⟩,⟨Z924,Z2371,Z3707,Z924⟩,⟨Z1200,(R u101 Z2736 101),Z3885,Z1200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2216566 ok2216566)
