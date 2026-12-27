import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17046896766) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 990910679573102740) (lf 208915598884972)) (node (node (lf 5436219409) (lf 117660629778496) (lf 5436219409) (lf 5436219409)) (lf 132503030833297) (lf 68725718556749) (lf 3391773)) (node (node (lf 119857371906203) (lf 139653412798566) (lf 119857371906203) (lf 119857371906203)) (lf 175926222913568) (lf 1925283) (lf 3457357)) (node (lf 2617548835) (lf 7315529805) (lf 1080994218401956012) (lf 3375485))) (node (node (node (lf 1237127) (lf 139648446742556) (lf 1237127) (lf 1237127)) (lf 8707709974640019669132) (lf 999917878962077846) (lf 1720444884832075870)) (node (node (lf 1220629) (lf 17046683715) (lf 1220629) (lf 1220629)) (lf 136902151184553) (lf 139103053717709) (lf 3260715)) (node (lf 6936696433977169445004) (lf 5167980613) (lf 128108608413863) (lf 3539287)) (node (lf 303139) (lf 663631) (lf 140203907735727) (lf 10469212167))) (node (node (node (lf 15944059559941) (lf 102266124582956) (lf 15944059559941) (lf 15944059559941)) (lf 16040583343) (lf 123709622493337) (lf 3350935)) (node (node (lf 5838725143) (lf 15034081376) (lf 5838725143) (lf 5838725143)) (lf 103366643761306) (lf 105785658228184424664121374) (lf 3506487)) (node (lf 12819095707) (lf 127008023060679) (lf 7449976939) (lf 3506533)) (node (lf 6912548903) (lf 101553310987325458780586000) (lf 1657386792661942320) (lf 14227767303))) (node (node (node (lf 1302673) (lf 109963645616186) (lf 1302673) (lf 1302673)) (lf 62126769446929) (lf 14832853147) (lf 3260687)) (node (node (lf 6789122479188201341064) (lf 138552693194836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 140200686117051) (lf 12986944728738600452128) (lf 3227975)) (node (lf 123705863954589) (lf 8560226109437932765320) (lf 7584194605) (lf 3375473)) (node (lf 1333091880732508196) (lf 6107603027) (lf 16711876792) (lf 10470227996)))) (node (node (node (node (lf 1409359877) (lf 105563585773596) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 990910679573102740) (lf 16980476124)) (node (node (lf 10805715081) (lf 16644571200) (lf 10805715081) (lf 10805715081)) (lf 132504104607889) (lf 105180088500219139439820828) (lf 3178785)) (node (node (lf 51129505521691) (lf 16913465468) (lf 51129505521691) (lf 51129505521691)) (lf 106115557171361) (lf 23891640356) (lf 3277139)) (node (lf 11208532131) (lf 7315628109) (lf 69826572574827) (lf 3473789))) (node (node (node (lf 40134925950981) (lf 11274838056) (lf 40134925950981) (lf 40134925950981)) (lf 3288719399) (lf 122060220711062) (lf 17114579134)) (node (node (lf 1946329093) (lf 117661166649416) (lf 1946329093) (lf 1946329093)) (lf 136352328261800) (lf 9298167940976811344076) (lf 3211569)) (node (lf 8117414157133615890572) (lf 46734412128261) (lf 132506789404841) (lf 3342687)) (node (lf 335909) (lf 1712335) (lf 9372026984762366017742) (lf 11543085063))) (node (node (node (lf 42334217805837) (lf 11543371820) (lf 42334217805837) (lf 42334217805837)) (lf 62125695688749) (lf 136904298930377) (lf 3482023)) (node (node (lf 117658348609670) (lf 16107823216) (lf 117658348609670) (lf 117658348609670)) (lf 103916399599773) (lf 140202833862815) (lf 3440955)) (node (lf 14966841503) (lf 1646665) (lf 16040960235) (lf 3424615)) (node (lf 88859811084653856798556166) (lf 132505178579145) (lf 132507192074449) (lf 15033171975))) (node (node (node (lf 1433759) (lf 117660227125306) (lf 1433759) (lf 1433759)) (lf 91882494649641645491191824) (lf 53332555817045) (lf 3358995)) (node (node (lf 7969822190145161576584) (lf 131955757547606) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 140200551866527) (lf 1585320401323032608) (lf 3424585)) (node (lf 88521223381137) (lf 876635) (lf 8389500973) (lf 3482023)) (node (lf 128104447402121) (lf 102157552558725185994768402) (lf 8523849851) (lf 12886147136)))) (node (node (node (node (lf 4630618117) (lf 13892812828) (lf 4630618117) (lf 4630618117)) (lf 130303739125925) (lf 52232641372183) (lf 139104060407996)) (node (node (lf 14027071633) (lf 1695811) (lf 14027071633) (lf 14027071633)) (lf 2523156) (lf 139103053766869) (lf 3227943)) (node (lf 10478164982626875818004) (lf 869299194305052832) (lf 195720318058532) (lf 3473749)) (node (lf 1368227) (lf 14832771277) (lf 69826438324327) (lf 3383707))) (node (node (node (lf 9740205152082650513412) (lf 116559507521576) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 7449468967) (lf 123709622509769) (lf 3195139)) (node (node (lf 117108525703317) (lf 16644636744) (lf 117108525703317) (lf 117108525703317)) (lf 172627285327898) (lf 1826911) (lf 3424565)) (node (lf 6375612447) (lf 117111747322053) (lf 136905372803273) (lf 3473761)) (node (lf 3020201989) (lf 1712209) (lf 1974385) (lf 12885426183))) (node (node (node (lf 112711552868493) (lf 123156845821996) (lf 112711552868493) (lf 112711552868493)) (lf 35737416605737) (lf 9150593986187843240136) (lf 3211529)) (node (node (lf 101715631349911) (lf 16913129596) (lf 101715631349911) (lf 101715631349911)) (lf 139101174472877) (lf 8265145767599913156766) (lf 3408193)) (node (lf 35736342732817) (lf 1477220814650114056) (lf 7584194667) (lf 3441003)) (node (lf 783718705347707014) (lf 132506252353737) (lf 1085498367919390896) (lf 16107044871))) (node (node (node (lf 1187857) (lf 16644522042) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 51133398294557) (lf 3277079)) (node (node (lf 32437539397651) (lf 126458870415456) (lf 32437539397651) (lf 32437539397651)) (lf 1144019871287591070) (lf 123709890961617) (lf 3162443)) (node (lf 123705863938193) (lf 1925325) (lf 139104396091627) (lf 3391859)) (node (lf 8560118005452542083208) (lf 51132995510293) (lf 8523833451) (lf 1695896)))) (node (node (node (node (lf 188423) (lf 126454307012636) (lf 188423) (lf 188423)) (lf 6936768500368374268044) (lf 1540282755446259734) (lf 1720444884832075870)) (node (node (lf 1812111379) (lf 15435874371) (lf 1812111379) (lf 1812111379)) (lf 2539558) (lf 123709890928797) (lf 3424553)) (node (lf 121506840682651) (lf 581699) (lf 196819964190758) (lf 3408215)) (node (lf 2751766563) (lf 13758931085) (lf 132507192090855) (lf 3506559))) (node (node (node (lf 110512261243017) (lf 131952670539816) (lf 110512261243017) (lf 110512261243017)) (lf 12819226795) (lf 119311441666201) (lf 3285391)) (node (node (lf 1237015) (lf 14228774996) (lf 1237015) (lf 1237015)) (lf 855787295844155546) (lf 69825498701911) (lf 3359031)) (node (lf 10551960966121102983190) (lf 56630687899719) (lf 1117024664621465800) (lf 3375461)) (node (lf 1368103) (lf 62128917192777) (lf 1657386792662171728) (lf 13422878792))) (node (node (node (lf 253969) (lf 138550008840236) (lf 253969) (lf 253969)) (lf 62125695672337) (lf 6376087579) (lf 3195149)) (node (node (lf 119309428007061) (lf 123159530176596) (lf 119309428007061) (lf 119309428007061)) (lf 1135011022429847708) (lf 53332690051105) (lf 3522881)) (node (lf 10625612834976808796176) (lf 119311039013063) (lf 7315742765) (lf 3244399)) (node (lf 26940786663461) (lf 8265082710607389065360) (lf 24831279186) (lf 16912449543))) (node (node (node (lf 3288473609) (lf 109964048269376) (lf 3288473609) (lf 3288473609)) (lf 97318390276241) (lf 53332555767837) (lf 3195163)) (node (node (lf 10404369013426501148690) (lf 139653010145376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 21475369008) (lf 1013431976446263456) (lf 3293515)) (node (lf 123708011454617) (lf 128657491869900) (lf 139104396091565) (lf 3252619)) (node (lf 32438613270563) (lf 12544200348022960848916) (lf 8255135803) (lf 15436284006))))) (node (node (node (node (node (lf 1335431) (lf 92369446043676) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 120960776315028) (lf 208915598884956)) (node (node (lf 82209907429036952849055752) (lf 123158187999296) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751733905) (lf 51132995575837) (lf 3490077)) (node (node (lf 1286173) (lf 16644964464) (lf 1286173) (lf 1286173)) (lf 106115691421881) (lf 15705358498) (lf 3178833)) (node (lf 2885984291) (lf 6241755205) (lf 1135037413930401964) (lf 3391869))) (node (node (node (lf 1368199) (lf 94569274638376) (lf 1368199) (lf 1368199)) (lf 8707709976289488437388) (lf 122060287959190) (lf 140203773386943)) (node (node (lf 1946329107) (lf 13422420040) (lf 1946329107) (lf 1946329107)) (lf 136902151184537) (lf 121510330736797) (lf 3309867)) (node (lf 8117288054694580748428) (lf 5704851525) (lf 1071984270166769830) (lf 3359067)) (node (lf 3020234789) (lf 647239) (lf 140203773485287) (lf 10470088732))) (node (node (node (lf 24740957921293) (lf 105564659515436) (lf 24740957921293) (lf 24740957921293)) (lf 8781505959783715651750) (lf 136903762026697) (lf 3416479)) (node (node (lf 10256777031044682629126) (lf 15435874383) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 106115557187757) (lf 123710025195735) (lf 3522871)) (node (lf 14966579355) (lf 963883583378350214) (lf 7315742763) (lf 3539301)) (node (lf 3154436131) (lf 101553901283135817486237712) (lf 1657386792527724592) (lf 14228185172))) (node (node (node (lf 1433745) (lf 12482895930) (lf 1433745) (lf 1433745)) (lf 91880723694654925561987088) (lf 14967070875) (lf 3293455)) (node (node (lf 7969714099905612644488) (lf 139652204838996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 140200686117039) (lf 1585320401457348640) (lf 3342663)) (node (lf 106113677910169) (lf 8560262138234951729288) (lf 68727060930637) (lf 3408241)) (node (lf 1333088032240467976) (lf 5704933395) (lf 136904768684216) (lf 11275534376)))) (node (node (node (node (lf 2483101701) (lf 10469531676) (lf 2483101701) (lf 2483101701)) (lf 59926403915789) (lf 1761367) (lf 16980476092)) (node (node (lf 11879456905) (lf 138551351017536) (lf 11879456905) (lf 11879456905)) (lf 8855234388183685070992) (lf 123709890978005) (lf 3359011)) (node (node (lf 15944730714125) (lf 17047683198) (lf 15944730714125) (lf 15944730714125)) (lf 7121298999747529801888) (lf 195720318058532) (lf 3375445)) (node (lf 11476967587) (lf 7315496973) (lf 69826572574823) (lf 3506557))) (node (node (node (lf 40134926016521) (lf 109962437656616) (lf 40134926016521) (lf 40134926016521)) (lf 7449485359) (lf 123709622509781) (lf 140203706269886)) (node (node (lf 5704491029) (lf 123158724870216) (lf 5704491029) (lf 5704491029)) (lf 136352328261784) (lf 8265136760400524181660) (lf 3309873)) (node (lf 1302559) (lf 5167947781) (lf 136904835915977) (lf 3375457)) (node (lf 2751766533) (lf 1695943) (lf 8855513644349823500462) (lf 11543830572))) (node (node (node (lf 9887797112474236461060) (lf 13892943916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35737416622121) (lf 123709622395033) (lf 3514795)) (node (node (lf 88520954929301) (lf 2031695) (lf 88520954929301) (lf 88520954929301)) (lf 139100906021037) (lf 140202699612375) (lf 3522875)) (node (lf 1318945) (lf 44535120453701) (lf 1941739) (lf 3457383)) (node (lf 96218610196643) (lf 132506252353741) (lf 132506789224625) (lf 15033491552))) (node (node (node (lf 1695903) (lf 123157785346106) (lf 1695903) (lf 1695903)) (lf 97318524526761) (lf 68725987057755) (lf 3178773)) (node (node (lf 7969822190145161560200) (lf 16644751446) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 864796144299262110) (lf 123710025212121) (lf 3457353)) (node (lf 106113677893785) (lf 12175328519692063703106) (lf 7315497005) (lf 3506545)) (node (lf 6789194545579406164104) (lf 1744981) (lf 8389615723) (lf 1245251)))) (node (node (node (node (lf 2483200005) (lf 116558702215196) (lf 2483200005) (lf 2483200005)) (lf 130304812884139) (lf 1540282755446358086) (lf 139104060407996)) (node (node (lf 14027202705) (lf 14227767363) (lf 14027202705) (lf 14027202705)) (lf 20669825044) (lf 139103053766813) (lf 3309863)) (node (lf 10478164982626875817996) (lf 869299194036617376) (lf 1892455) (lf 3490133)) (node (lf 1400995) (lf 15906513101) (lf 69826438291503) (lf 3408255))) (node (node (node (lf 92919001391241) (lf 117659019165736) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 136904298930391) (lf 3227907)) (node (node (lf 10470228117) (lf 138551887888456) (lf 10470228117) (lf 10470228117)) (lf 172631513325610) (lf 53332690034775) (lf 3473717)) (node (lf 2080595991) (lf 13691846853) (lf 136905372803241) (lf 3490145)) (node (lf 303109) (lf 53331750395977) (lf 62129856946257) (lf 12886007872))) (node (node (node (lf 112711552966797) (lf 126455380754476) (lf 112711552966797) (lf 112711552966797)) (lf 62125695672361) (lf 1794139) (lf 3227913)) (node (node (lf 101715094462601) (lf 17046683727) (lf 101715094462601) (lf 101715094462601)) (lf 139101174472861) (lf 9371954918371161129118) (lf 3440961)) (node (lf 53328528777233) (lf 1477224663142154248) (lf 68727060930667) (lf 3539307)) (node (lf 1035920284480454790) (lf 123709085524113) (lf 1085498367650955440) (lf 16107233392))) (node (node (node (lf 1140957193) (lf 138550948364346) (lf 1140957193) (lf 1140957193)) (lf 132503030849705) (lf 68725718605853) (lf 3293463)) (node (node (lf 50031738724379) (lf 131956428636256) (lf 50031738724379) (lf 50031738724379)) (lf 1144019321196232862) (lf 1013431976714764496) (lf 3195211)) (node (lf 123708011454621) (lf 1794255) (lf 132507057873069) (lf 3424627)) (node (lf 8560118009301034123400) (lf 1531274456545771588) (lf 8523833435) (lf 14228324436)))) (node (node (node (node (lf 319495) (lf 131951865233436) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 12617996332616565440534) (lf 210015244730478)) (node (node (lf 5570207763) (lf 16107044931) (lf 5570207763) (lf 5570207763)) (lf 2539542) (lf 139103322218701) (lf 3457321)) (node (lf 121506572230805) (lf 680003) (lf 196819494158374) (lf 3424599)) (node (lf 2751766563) (lf 15906611405) (lf 140203907735787) (lf 3539327))) (node (node (node (lf 756688309946753158) (lf 16644374568) (lf 756688309946753158) (lf 756688309946753158)) (lf 16040452267) (lf 136903762043033) (lf 3293443)) (node (node (lf 2080563219) (lf 14362001487) (lf 2080563219) (lf 2080563219)) (lf 104466222637226) (lf 53332690001951) (lf 3408183)) (node (lf 10805829783) (lf 98530627489893313900199942) (lf 1080992019110232232) (lf 3391845)) (node (lf 2751782947) (lf 53331750363153) (lf 1657386792662171696) (lf 1695751))) (node (node (node (lf 385055) (lf 139649520484396) (lf 385055) (lf 385055)) (lf 35737416572945) (lf 8255135771) (lf 3162383)) (node (node (lf 101715631349897) (lf 126458065109076) (lf 101715631349897) (lf 101715631349897)) (lf 1135012671898615964) (lf 53332689952801) (lf 3547567)) (node (lf 10625756950164884652048) (lf 128107668971721) (lf 68726792478765) (lf 3285391)) (node (lf 22542605918217) (lf 8855378520966094717072) (lf 136904835801273) (lf 16912539772))) (node (node (node (lf 5435957257) (lf 12885549120) (lf 5435957257) (lf 5435957257)) (lf 132503030833321) (lf 68725987057741) (lf 3244315)) (node (node (lf 102815008792731) (lf 131956831289446) (lf 102815008792731) (lf 102815008792731)) (lf 21475368992) (lf 1013430876934635680) (lf 3342667)) (node (lf 123708011454609) (lf 1679437) (lf 132507057627309) (lf 3449251)) (node (lf 58827831877675) (lf 1531274456545656852) (lf 2072701) (lf 16107372656))))) (node (node (node (node (node (lf 1327238) (lf 94568469331996) (lf 1327238) (lf 1327238)) (lf 129204227498147) (lf 118761551593620) (lf 1711436586065690716)) (node (node (lf 10805715085) (lf 126456722931776) (lf 10805715085) (lf 10805715085)) (lf 132504104607913) (lf 68725718556701) (lf 3522845)) (node (node (lf 18143888236565) (lf 138554572243056) (lf 18143888236565) (lf 18143888236565)) (lf 106115691421857) (lf 7315431461) (lf 3342673)) (node (lf 2886000675) (lf 7315497029) (lf 1957999) (lf 3416479))) (node (node (node (lf 1630343) (lf 102265856147496) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 118761685827734) (lf 17114710238)) (node (node (lf 46731190509587) (lf 13893173320) (lf 46731190509587) (lf 46731190509587)) (lf 136901614182553) (lf 139103053717661) (lf 3457325)) (node (lf 8117414157133615939732) (lf 4899512325) (lf 136905372803303) (lf 3277149)) (node (lf 3020234789) (lf 778319) (lf 140203773485231) (lf 11274616839))) (node (node (node (lf 24740957888517) (lf 11543273516) (lf 24740957888517) (lf 24740957888517)) (lf 1450033) (lf 119311307448473) (lf 3449251)) (node (node (lf 118208171548823) (lf 15436734566) (lf 118208171548823) (lf 118208171548823)) (lf 106115557187741) (lf 140202833862875) (lf 3359035)) (node (lf 12819095703) (lf 1035941177416278150) (lf 7449960491) (lf 3359079)) (node (lf 6912532515) (lf 101553901350691461298487312) (lf 132507192107241) (lf 14362001415))) (node (node (node (lf 1302663) (lf 13893058618) (lf 1302663) (lf 1302663)) (lf 91882494649641645491191848) (lf 122060556427418) (lf 3326223)) (node (node (lf 7969822190145161576596) (lf 123159664394326) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 140200686117023) (lf 12986944728738600452128) (lf 3375433)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 68727060930605) (lf 3441009)) (node (lf 1333091880732508168) (lf 6107619411) (lf 136904768684216) (lf 11543969836)))) (node (node (node (node (lf 4630585349) (lf 109961632350236) (lf 4630585349) (lf 4630585349)) (lf 11068532859376786292772) (lf 52232641470487) (lf 16980345020)) (node (node (lf 14026940553) (lf 139650862661696) (lf 14026940553) (lf 14026940553)) (lf 20669825044) (lf 139103322218715) (lf 3391779)) (node (node (lf 51129237069845) (lf 139654889193596) (lf 51129237069845) (lf 51129237069845)) (lf 869299194305118384) (lf 23891312676) (lf 3391829)) (node (lf 1351843) (lf 100344827939109294114897932) (lf 62129856897071) (lf 3539325))) (node (node (node (lf 9740061023700435124228) (lf 11274936360) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3154468903) (lf 136903762043093) (lf 3162371)) (node (node (lf 5704425477) (lf 126457259802696) (lf 5704425477) (lf 5704425477)) (lf 136351858360472) (lf 9298167940976811278492) (lf 3375413)) (node (lf 2214846491) (lf 5704818693) (lf 136904835915945) (lf 3408225)) (node (lf 3020201989) (lf 1827023) (lf 9372026984762365821102) (lf 12482723847))) (node (node (node (lf 9887797121270329483268) (lf 116559775957036) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695688745) (lf 136904298930329) (lf 3547567)) (node (node (lf 84122774184073) (lf 2031823) (lf 84122774184073) (lf 84122774184073)) (lf 139100906021021) (lf 140202699612319) (lf 3350935)) (node (lf 35736342749213) (lf 40136939708425) (lf 1958123) (lf 3506535)) (node (lf 127004935774371) (lf 123709085556881) (lf 1085498367919587536) (lf 15435874311))) (node (node (node (lf 1695919) (lf 126456320278586) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 53332555816989) (lf 3211543)) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 1144019871287689390) (lf 123710025212113) (lf 3490121)) (node (lf 123705863938201) (lf 1695949) (lf 68726792233005) (lf 3539313)) (node (lf 8560118009301034123428) (lf 51132995624981) (lf 8389615707) (lf 13423018056)))) (node (node (node (node (lf 78582687194285503361908741) (lf 117658213859356) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 130303739125901) (lf 1540282755446358038) (lf 2089087)) (node (node (lf 7674638256168252833928) (lf 14362001475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 20669825044) (lf 123709890928845) (lf 3375401)) (node (lf 10478164980977407000588) (lf 869298094524989600) (lf 61029808136231) (lf 3539285)) (node (lf 1351717) (lf 14832738501) (lf 110620845065368920025317422) (lf 3441023))) (node (node (node (lf 110511187435657) (lf 123156577386536) (lf 110511187435657) (lf 110511187435657)) (lf 16040468655) (lf 123709622509721) (lf 3252619)) (node (node (lf 14228324501) (lf 139651399532616) (lf 14228324501) (lf 14228324501)) (lf 172631513325594) (lf 69825498701915) (lf 3506485)) (node (lf 6375596059) (lf 14228750533) (lf 132506789159081) (lf 3514795)) (node (lf 95119098552483) (lf 62128917192781) (lf 62129856946225) (lf 1105987))) (node (node (node (lf 112160656195725) (lf 131952938975276) (lf 112160656195725) (lf 112160656195725)) (lf 35737416605713) (lf 6376104027) (lf 3326217)) (node (node (lf 101715631349909) (lf 17047347326) (lf 101715631349909) (lf 101715631349909)) (lf 139100905906333) (lf 1843297) (lf 3473729)) (node (lf 53330676293661) (lf 1477224663142137864) (lf 62129722712109) (lf 3195245)) (node (lf 1035923583015338118) (lf 132505178546321) (lf 1085497268139327664) (lf 2031623))) (node (node (node (lf 3288473613) (lf 139650460008506) (lf 3288473613) (lf 3288473613)) (lf 132504104607919) (lf 53332555767885) (lf 3326231)) (node (node (lf 10404368998033204142098) (lf 16644833376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1581121) (lf 1013431976714764448) (lf 3244363)) (node (lf 106113677861009) (lf 1925327) (lf 139104127639725) (lf 3506547)) (node (lf 8560118009301034107016) (lf 1531274456545771540) (lf 8523833403) (lf 14362542166)))) (node (node (node (node (lf 581639) (lf 16644276252) (lf 581639) (lf 581639)) (lf 8707655931444491223180) (lf 122610110881991) (lf 210015244730462)) (node (node (lf 1812127763) (lf 2031683) (lf 1812127763) (lf 1812127763)) (lf 20804059158) (lf 123709890863261) (lf 3522857)) (node (lf 121506840682637) (lf 1613893) (lf 1612349146650951718) (lf 3473751)) (node (lf 3020202019) (lf 14832738445) (lf 140203907735783) (lf 1245191))) (node (node (node (lf 900812294115631238) (lf 138549740404776) (lf 900812294115631238) (lf 900812294115631238)) (lf 12819226791) (lf 123709622493385) (lf 3318163)) (node (node (lf 47830836371475) (lf 14362992726) (lf 47830836371475) (lf 47830836371475)) (lf 104466222637210) (lf 69825498701855) (lf 3424567)) (node (lf 12819112095) (lf 98531217785703672605851654) (lf 1117020816129196200) (lf 3424613)) (node (lf 56627600613411) (lf 62127843385361) (lf 13577312605488510795824) (lf 1105999))) (node (node (node (lf 9961593105864873607174) (lf 105565599039546) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446953) (lf 104576584825608357357961242) (lf 3211535)) (node (node (lf 119307817394313) (lf 131955623329876) (lf 119307817394313) (lf 119307817394313)) (lf 106115691405487) (lf 53332555735073) (lf 3227973)) (node (lf 88521357631641) (lf 8560262142083443769540) (lf 8389533805) (lf 3309935)) (node (lf 26940786663433) (lf 8855446076609906966672) (lf 16712007896) (lf 17046683655))) (node (node (node (lf 3288604689) (lf 13893107776) (lf 3288604689) (lf 3288604689)) (lf 106114751766673) (lf 53332555702301) (lf 3277083)) (node (node (lf 120409073885339) (lf 16644882534) (lf 120409073885339) (lf 120409073885339)) (lf 175926222913568) (lf 1925351) (lf 3391821)) (node (lf 8264866511433774596240) (lf 5436448837) (lf 139104127393965) (lf 3187075)) (node (lf 10994736874783114616866) (lf 121510330671253) (lf 68727732019293) (lf 2031768))))) (node (node (node (node (node (lf 872488965) (lf 102265050841116) (lf 872488965) (lf 872488965)) (lf 1053944579064422562) (lf 120960574849172) (lf 208915598770268)) (node (node (lf 14026940557) (lf 131954281152576) (lf 14026940557) (lf 14026940557)) (lf 132503030800529) (lf 68725718491165) (lf 3408159)) (node (node (lf 18143888236557) (lf 139654083887216) (lf 18143888236557) (lf 18143888236557)) (lf 106115691389105) (lf 23891640388) (lf 3195219)) (node (lf 1306066984232058915) (lf 5167947789) (lf 62129856929895) (lf 3441021))) (node (node (node (lf 1122313) (lf 105564391079976) (lf 1122313) (lf 1122313)) (lf 3288719403) (lf 999917878962077846) (lf 17114710206)) (node (node (lf 5704425491) (lf 116561655005256) (lf 5704425491) (lf 5704425491)) (lf 105565532782744) (lf 139103053652125) (lf 3178801)) (node (lf 8117414157133615939724) (lf 5704884293) (lf 132506789404873) (lf 3318163)) (node (lf 2751766533) (lf 909391) (lf 140203773452463) (lf 11275395112))) (node (node (node (lf 42333143932933) (lf 109962706092076) (lf 42333143932933) (lf 42333143932933)) (lf 35737416622125) (lf 136903762026649) (lf 3457285)) (node (node (lf 86871620378758) (lf 16107044943) (lf 86871620378758) (lf 86871620378758)) (lf 139101174472891) (lf 140202833862871) (lf 3391803)) (node (lf 14966579351) (lf 1035945575865442438) (lf 13355992209000642732074) (lf 3408231)) (node (lf 6912598055) (lf 123709085556937) (lf 132507192107217) (lf 14362402902))) (node (node (node (lf 1433735) (lf 116560715481146) (lf 1433735) (lf 1433735)) (lf 91882494582086001678942224) (lf 1810525) (lf 3490065)) (node (node (lf 7969822186296669536392) (lf 126458199326806) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 140200551866543) (lf 1585320401457250336) (lf 3408201)) (node (lf 123708011454623) (lf 8560262142083443753096) (lf 8389501005) (lf 3457393)) (node (lf 1333091880732491784) (lf 5839151123) (lf 136904768684216) (lf 12483493946)))) (node (node (node (node (lf 1409392645) (lf 10469629980) (lf 1409392645) (lf 1409392645)) (lf 11068532859376786243596) (lf 47834326425623) (lf 139104060407996)) (node (node (lf 11879587985) (lf 13422362691) (lf 11879587985) (lf 11879587985)) (lf 2523172) (lf 123709890977949) (lf 3211559)) (node (lf 51129505521685) (lf 869299194305118368) (lf 195720318058532) (lf 3424597)) (node (lf 11476983971) (lf 14027432133) (lf 69826572574767) (lf 3359103))) (node (node (node (lf 9740205138888510980100) (lf 13892911144) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449468971) (lf 119311441764505) (lf 3187075)) (node (node (lf 10182981046450943836164) (lf 131954818023496) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1531963) (lf 9298154428528259072156) (lf 3391797)) (node (lf 2214846487) (lf 97926090784102505085681668) (lf 128108608430249) (lf 3440993)) (node (lf 368677) (lf 1958095) (lf 9372022478413690945710) (lf 12483354682))) (node (node (node (lf 95118293082253) (lf 117659287601196) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446959) (lf 136903761928345) (lf 3178761)) (node (node (lf 101715094462613) (lf 16912449615) (lf 101715094462613) (lf 101715094462613)) (lf 106115557073053) (lf 140202699579551) (lf 3375425)) (node (lf 53330676293663) (lf 1477224663142154308) (lf 1941613) (lf 3539303)) (node (lf 127005338443943) (lf 132505178579089) (lf 1085498367919587504) (lf 15436144742))) (node (node (node (lf 927837191354318982) (lf 131953878499386) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849709) (lf 68725718605909) (lf 3227927)) (node (node (lf 32437673631771) (lf 139652339056726) (lf 32437673631771) (lf 32437673631771)) (lf 1144019871287689374) (lf 123710025113761) (lf 3539273)) (node (lf 106113677893777) (lf 1794253) (lf 110016824881924623630434348) (lf 3359091)) (node (lf 8560081976655523119240) (lf 46734814781461) (lf 8389615675) (lf 1245263)))) (node (node (node (node (lf 73735) (lf 123155772080156) (lf 73735) (lf 73735)) (lf 130304812884133) (lf 1540278906820018198) (lf 69827243663455)) (node (node (lf 1543675923) (lf 15033172035) (lf 1543675923) (lf 1543675923)) (lf 20669825044) (lf 139103322218709) (lf 3408169)) (node (lf 10478164982626875768844) (lf 565315) (lf 196819964190790) (lf 3359063)) (node (lf 24741763391523) (lf 15906480325) (lf 110621361578709332567638062) (lf 3473791))) (node (node (node (lf 110512261177481) (lf 126455112319016) (lf 110512261177481) (lf 110512261177481)) (lf 11745452199) (lf 136903762043081) (lf 3260675)) (node (node (lf 14228357269) (lf 14227767375) (lf 14228357269) (lf 14228357269)) (lf 105016045559963) (lf 53332690034719) (lf 3522869)) (node (lf 6375596055) (lf 1630279) (lf 136904835670185) (lf 3539297)) (node (lf 11544076450) (lf 53331750395921) (lf 62129856716849) (lf 13422362631))) (node (node (node (lf 112161729937549) (lf 16644407340) (lf 112161729937549) (lf 112161729937549)) (lf 62126769446957) (lf 8255168603) (lf 3178765)) (node (node (lf 101715094446217) (lf 117661971955796) (lf 101715094446217) (lf 101715094446217)) (lf 864795044787617948) (lf 53332690051153) (lf 3506497)) (node (lf 53330676293649) (lf 110514274869385) (lf 8389501035) (lf 3211631)) (node (lf 1384489) (lf 132506252353681) (lf 1007699) (lf 2031751))) (node (node (node (lf 2214731785) (lf 12885450816) (lf 2214731785) (lf 2214731785)) (lf 106114751766697) (lf 68725987057749) (lf 3162395)) (node (node (lf 10404369013426501156891) (lf 138553498501216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 175926222913568) (lf 1013431976714698912) (lf 3260747)) (node (lf 123705863905425) (lf 1925339) (lf 139104396091597) (lf 3539315)) (node (lf 1400875) (lf 1531270608053633044) (lf 8255266875) (lf 15033630816)))) (node (node (node (node (lf 1122439) (lf 138548935098396) (lf 1122439) (lf 1122439)) (lf 8707709976289488486540) (lf 122060287959238) (lf 210015244632158)) (node (node (lf 10109185061857406386195) (lf 16912449603) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 106115288604825) (lf 139103322218653) (lf 3195179)) (node (lf 121508719730837) (lf 46734412161093) (lf 15638257831) (lf 3490135)) (node (lf 3020202019) (lf 1695823) (lf 132507192058031) (lf 1245319))) (node (node (node (lf 1155085) (lf 139649252048936) (lf 1155085) (lf 1155085)) (lf 16040452263) (lf 136904298930389) (lf 3326211)) (node (node (lf 5838659603) (lf 15033172047) (lf 5838659603) (lf 5838659603)) (lf 855787295844155546) (lf 105784551419033653416149022) (lf 3473719)) (node (lf 14966595743) (lf 98531217821735768159698950) (lf 1925227) (lf 3457381)) (node (lf 3154452519) (lf 62128917192721) (lf 13577312605488510795824) (lf 1695879))) (node (node (node (lf 1187975) (lf 12482797626) (lf 1187975) (lf 1187975)) (lf 62125695639569) (lf 14967087323) (lf 3244303)) (node (node (lf 119309428007049) (lf 16644735060) (lf 119309428007049) (lf 119309428007049)) (lf 106115691405471) (lf 1585320401457348688) (lf 3211591)) (node (lf 106113677910173) (lf 7969930299079227113608) (lf 7584194637) (lf 3342703)) (node (lf 26940786647049) (lf 5839167571) (lf 16712007864) (lf 17046757502))) (node (node (node (lf 5436088337) (lf 116561118134336) (lf 5436088337) (lf 5436088337)) (lf 132504104607917) (lf 68725987057693) (lf 3326235)) (node (node (lf 102265185861787) (lf 138553901154406) (lf 102265185861787) (lf 102265185861787)) (lf 175926222913568) (lf 1892515) (lf 3440973)) (node (lf 1335331) (lf 6241787981) (lf 1135039063399416012) (lf 3219847)) (node (lf 10994736881380318601250) (lf 120960776315076) (lf 1711436586065690716) (lf 16912679036))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b9e3008a118a0e1cfe508873e95cb1cbc5694ae38aba180232ec65d00b92b8619c851695bf0a8c4a54add854a252a56dc6d30d7a2ae256cc52b0bb92b5e02982208e771584321c6430da11926324869a8c87190c39d46998ef61a6256ac9a709d124fe49f86e895a70ee427446f58dea0daa568c9f90d2d2b3e1ef83f712ba1c2c3c8876e959b0c8c2884acb815611e45634ac98ac21422270c4b109c127a619189e8958f0c8c1fd4ac584ae0c02561c2a3158310ec2f04abf889a178255ec2d10c1d1c9629a85d48def1c9431cc36b0c721bda55dc1bf053125ee0b2897a9573070414c4ab78bde18044a782f8956b006400d829c8e771cec2844ab383820782558c1c103c52abe24884068813125c21f84088e2f1e4438b4aad82ea0a0c14f83128cd704fc047806e815f0004057862d0efa19aa555c59d0ba62a6c17284c90c552aa62cd8aa78ae21732552c4c50c492a8e0ca828e9307260c362478f8f1e1e443564aa184e601ba54fc7a3153b13fc0024a9b851209d40374a9985c6189a54bc571152b15dc1bc4a9387ae13e2548c80d151f0d0420f46f1811e08d4037462f8c5e1bc41b54a8d8b1612e430f4a8b85360a6405f81c7038a24f2544c261077e170a543c5e90c012a1614a8a8392aa1802540c77b0f0d29fe2c5891894fb0f7c20a4a7b86a201ec1a74a798bea0aca53bc9310a1929d62d082730ba5284e0b5816d11051c3e3c3864b8ef61c3a322c6b10d6a191432587870e26284a531c27714c529ce10182ba94e308f40f94a6f8b1616e2536c54f0c2129ae379836a94d3153c30446838c961a0a533c2e705d201ba532c4c70c51298e0da81ea94c303ec1604a3984060b0216fc0b114710b7616e82de94bf12e430e497392e60aea52ec26b00dd296e2528a59859a183252bc2e70575295615286728e7b191439e850c94a705ac0704a518162038a527c5310bb9293624f860c9497288419a4a49878e13ea523c2d30c1929164ca878094870c3c520c2e305ca01ba51fc1f3031207d23b0c7610e8928f651a83f6947726041fb4a39894a100a51bc50106f128d64c08294946710944194a31889e28be15185e0945b15e44f24a2b85a21832514c39506691a063c28680944f113c2ee46138af2184a512c54f08ce1822511c27b0af21752510c397072a182250fc4490bb926762ce86268d5f26743574a1d820602da50dc34108492676321899c943317a42b48600942f252428d4a158bde180a509c3f90bae180a505ca0b13dd28463b48788839706d413581cb03dd283e3a18a0d93120a4a505c36506c60cc41ee4a0982f2113407442df85be01ba503c73f0ed21c42502c7350f15280e119813d00dd280605b80e093ff1924359468587520eac1b2464d8c9a1a12352c7690d4927f6138806e93f71d8c4fcc7850e7527de0fa81f3031206da4fac51113e71cec32187630b8527c6321872d09d119ce22789ce8c7b18f433949ef86ca0d8c1c7833493db191439749eb889e0a8c2f149e987be0fda4f3c5790c152796168860a93c7121430246798cda1dfc33c49e18fa600124cfc7d700091c364cf870c93bf119c201495192a21cea4eec9d90525276e4ed827704f6221a4edc843050a21524ecc6b30c921cfc28649d785ee0a3614689d5923e1b423d5c7ab00091a7e3bf869e93a7113c2f349d18886273e29b85e6939b0f441b249cb889e111446f49c9854a0a7c44449c78f8622e403749c587a213ea4e1c7b3000927063bd873c8f5f1ebc00246a18cfa1d6c35049bf850a07ca4dec6450e7a143a4ddc44f087223aa4dcc4c70c4926de4ca872a936b0a7434ac6b90d2926ce1ca8332936310b42f047618f221d824d7c05d06d619743bf86f2895b0ddc25649ad894a18324d5c94f060126a627189a78dae1cce39a8732934b111c2f149a389c626863c1899f8f0a1cb24cec6d10601266e4a68762933326543b049978c36262e4c5878e8e931dec3a446c38c9a1b0a4cac7910f1d264e3a4877b0f2926463ca86bd8ef61af24c7c795131b1dec38d45bd876216f24c5c7910d9d262632686b6930f171c27b49858bb2180c3b789838f221e024c0c2070d6925fe242860292fb06540fa497b82ee01ba4bcc2a30bbd25de3b785d892eb0a140b1831292e7080c00246658dc6190602e86410cc925c623f84e292df068c147496d809e02524b5c1af051d063e0c781d492d3059c0bd806e92cf20ac4b2c2a11281258e0e0851912c31d2c32486bf0531257e0d4828e92bb0f7c2ec495b887622a24acc60512af0a444aac9230f0d081e32587128317088c10f818b040d254e4a782fa92a31e14368494f8da225363c287829297111c2f049498e72251e3c88744928b0a644a1c6cf0d731e4435c49418a66177a49fc77b0da524f6000805d0c621dfc32e4635800218ce31a86329277142435989398ed21cfa49bc6430d5e0a4249ac1af12671424498c73f0c921acc14746d98c9a1b62497c0b9053524b63c2870c9257018403182ea925300041b586330ef21bd2493c4970c1124961bb84ae9247191435849218bde180231fc0010c8218fa48fc7850d5d099e02e82670d4f196c3be86a6923b1684313491b90c2219c19183f29233070428c49178926129c1bc458d838e163428c491581820a6a489c3b508fa13a2488c46d0966138a487c25705f1) (ReplayFast.packedGroup 6 0x14ac5e8c4370bb92f3e02e875d0b2924fe49f8354979b1fe427f875a97970b543064bc9876a26ba5e3c545178b000435181fc978714942ef467981ea19e40614bc18a9e170a5dfc25105f12ef62fa897685df11641774bbb834a14225dcc1a5161519961d18665067d2ede0d28ac8976b095c2e14bb38a9e14225d8c5250bb90a2e179806105152ebe05c8a0896eb20b4414893c950b0f5c27d4a6b849e154c4d747cb85360a4405c8b748f8709dc14f830a8f7f0a6c14887a3923e1aea3c8c03507aa0252136c2c304da09f415c4785896a12e431c83e912ed1dfe2ae883885730b7415c806e8efb181c3008473090e17ac37a477b88c20b023bcc0eb01c210bc06447778352200a3bac6350ace1bd23b9c21f0ae60de239dc1a50e751dc62f78a848ed31f2c00247678fb600123adc79f00091d563e180048ea71f1c00247518f4600123a5c7df00091cd63d380048e4f1ee400247238f7e0de238fc7bd00091c2601280048e0f1ed4002418f8046063a1a3c3ab068d0d0e1d58342868b0eac1a246cd8f7e001219fc3a3067d0cf61d1833c86770e8c19d433f86320cfa19ec31906790cee18c833a8cff1b3433f46758d9a19d232ac6cd0ca90dae393836a80bb1c9c02e40018e4e000231bc75b0c6d1a463bc86908cdf1de433746e18ef21b82333c77f0ccd1c063bf8a6a8c631dfc31846db8efe1d5232cc77f0cb1191e3be86468cef1df433b469d8db61a72345c77b0d151ba63bd86e88d0f1e14343465f8f0a197a32dc7850cb51b1e3c286c681071cd404146ff8e6a1c7a376c7350dd9198e3b48662802b1da400a46fd8ed21d9a37cc7690e951bae3b486ea88bb1e4422e41878f22061a04fc791013d17663ba85d88d1b1ddc2ec468b8ee61762343c7710bb1151e3a885468cd31d4c2a3445d8e4611721f4c70907d1199e38383e8871b1bfc1c646638e020e3232fc6fd07190dae37c836a830f1a2c0c3465b8d1a061a09cc6870271027e334809e8107199c041405d8cc60172323c65b00b918ee32f805c802b191c00a40018c76000231bc63700012d2e5a08b4a8de70e9c3794975853e25d2504c43714351bc61518a088393006c0e443e986360fa22cbc3a70b2d0f0e1d083c28b2b0e9c2ca44bf874a12fa260c3a509810cbe18b832e805f005c0174031802e00c2016c01700590cfe00e833e867b007419e433b803a0cea1e0c3a107810f161d083c481870064061466b875e1bc21eec3ad0cd500f600f803c8077007c01d43db87520f6a1ecc3a907b108de1d483dc8193008406440c78042031a0c7c237031d16ae1d785aa83a3008c0e841d580460752269c3ad09a516a61d785a88b5b0ebc2d644d1875a13422d7c3af0b5d074e01181d2975b0f4c0374bab95ee180a5d4c6710cc3198402e4b35890a2cd25d3c2cf062118c63188000974b1b1c3c28792974707dc2a7821a97430c8c1a84b9f817210925cec5b90b86162412f89ae973716141214b9986460d3a5cbc9390a212e5650a80ed0f1a0ad4365c6db0d95280e15a86ad0d8b1e44362408f811e280a5c9c4c50c512e4626383d1086213ca137c28104de01ba5c7c6ad12ef1e444bb4b8d814e24f24aec03512b918ce05682ef81ea0004319867a85db0bbc03482ec8de70dac2ca86f30efe1d5a5c5c45f0c512e261cd839d043d2806010801f14012bce57986028e8b1e443a28516970f00e40754b858b36189a5c1c1a90fc52e061c8839b0ba12dfe10c854f032a14225bec2e105752dee1f0892896f32d4c1f94b7396e601725bbc4df0696104a5bac0a101c5056602e815916e7196c3be868896e3018c03082f2966b02ac59a4b6f875a0ea427c4b6d8b1614625b5c5e90c052da60dc8298884f0d0421346618eb619825b3c1b916cb16142914b6382420e7402b496d90d621d425c886892bb0f544b6476f8f221dbc4ae4b618a4e16742e94b5f81562c5a5aec59b16b715cc2e84b59853e0c525abc93b05252d56149869b03c11ade36d86b705212d4e1f7850c96a30f7c1fa4b4f875e0eac2914b4d8f9e0012358c5e90d612d2e2e985d5073615241bc4b4988be107a1cac39507220d725a3c4c7083d2d1605587e093fb0a0c4fe4b4380660252492c37112492d061d783a90ba528160d785088e271c4c5028606967f180c59ec5d707e52cee1ef841696730ee42e14b37804e078a59ac6b105212cce05c84229503008401284288d631ac45408602966302e4597c4b108452cb60da820304312cae1f284b308252ca62f4861c964f013c0b481288c5b1df431680008dbb1de436e4b2584520a62591c2290b752c860a584e8963f00e40f946538ef2194a58ec44f0a6e00e41b34b1b867227b61a784130e2e1b9238dc9ed0e3527c62bb86088f0727c43c14b1984ee0c3258bc29113020fd22f3c5330bcd2c5636c82fa962717bc588c47f0c051bee37d836a961f1e1c50a4b0d92860bea50fc531143d2c2e5598ad10a112c260d481e6960f0a842f34b0589221192581c3bb06a52bf657e870f0c052c061ef832307ee281c2834aff889e14dc01c836295fb11dc1fa4afb8a622be622485e495ef175c1fa4af583520a524ffc3230a0d1a6e4ff869a95e71c3c1fa4af188661782577c5330aba241a576c60115d7266c2e142b981f60ae2574c3390a351a9e13e826d00dd098e13186a700b9)) (q (ReplayFast.packedGroup 6 0x1d8c4fc89fe9a2724b41fa484190821f9a3b0c7610a2d33d6233860c99ab06bc2b08b5693cb0b8c2d5484199aa209467a8d1f10da14944378d130e2224e40d485090a9e15844f288409a2728bc2238867089e3474434886510d6338423384791a25347e517844710ce113c430832319aa209468e886907be0ce468f87198826076e38c871d13f21bac37c850d06a2076c28d4d1f99aa28bc2278cf50a2614ec68e886910c20ce4223886707be2194258896d0c4a16142e285170c121d1c48dc467125a246a66acd1d10d228bc223886707be113c4308cf510ca21ac299852d10de21b419183b906720d3c58d86e5096233544b64c998a2e1d343a486ff0f2a104c2eb8c989a3b2b0c3f34d1b82de346614183149a2f0a4468accdb0d5933d667a85de9a27291c4034d1183521432687c4791a070f7c1fa841319d724b438c486599d617844328cf585461f9a671c43f0bb921964328ce299db09042d54bb984a22ee25ddc50716ab281c1f9486599da2d542a78d0310ce21945dd82d5100e02ac67a88251a1b06a45ab4bbb9a06219c5aa854f10822eec684c7431a0b26244b54bbb9082141c19188610a6e2eec41248658c1a340c4338b550a9e219424d849f091a201c1bc85710aea21bc4208d0510c20c8c6848d0b8e86141a684ccf713120694683c0ab052d341629b852b104a32a44364d038bb62d5468185371a0a0e5c1994d05892e0ffa681c49716aa176c2a7882503520a3c680c6b31272144467fc31d07fd33f62ba8378972f2e5c3594b5596aa249c4334b5590ba338c676860b16aa21b42968525104a21bc67dc1a919f309745ec828e96ab2d5467bc82519eb0a943f34b5583522d54437853110c233ce1918a7696ab09745aa880719520b544204b55815607045aa4cf1854a2094677c1a914ed2e3e5c7828e99db1784675c44d0fcd33a6152882519cf06a40e08ce585321e8e3d1828e99c7337c3f34ce187be0fac48d4cdf889a177256dc25d15b60be266ec43f0bc1336e35c8ab8994f0ce4653454d8a9a189a66cc6eb0e6126ce4d9840299af28841994cd5928e334e64e862499a3251c28d4ccf8d161e1a666c14f05f5332e4c082909993170c663c6fd0da925164a282fa998b1ae414c4cc3885a107a660c323158e281c288429383660a4a006c00b001a28f265fc0ab0f7d2a861438aa0997b1774292853106892d1e2198b4696ab06a45aa4cbb86761b8437a4cb9864606a44ee4cb78276031a65ac3d106cd32ce05884028a3b070455c851d19631be435f4caf86660ffa5d6c4f509f613245d64cad8916131427a4cab87ca0f9c49440bd935e1bd425d8635017a29f2654c1a504a615845854ca78382146c3a786c3157126ae4d58606994b26642dc4ca38b4a189a650c9390f12181a64fc55d0c0d32762c28516974f09fc5d34c9b92721e243004c99897218624cdc601133616e264bc55d03521804614c955051d2fe61fd8c29063e26ba0d5c4770c061e1c4e0864b0f020c8c56389ff19160fcc2b3855707c62d4c37d8bf9035618fa64ac569177519fe1e8844909f5150e15a809d05660ad42a180f50cfe1bea645c3e108de322c3014c9393321702648c851059e205a647c6eb0e212b9e1918ae6991b2ae44c88c00989b03cc6264c8b8f0e192c1f94c8987c60fda643c12f026e138a642c2fb025a0ad2641c22b0de532062cd862498ff1e8440589ae98fb1a7c32e4c7b8356143263cc541135d31de2ab86008d571aac1344c7587c20fca37bc7dd114226ba244c6f7091131ce09982b498e30c6c18b83f298df0e841d385b898db161c28b4197832e06ec0f04c6b84ba0be2634c8b906f1319e2bc857d18cb23241bc4c6389621892630c15309d116ee2e185bb077e197262fc15505f531761f1868698b71b6417c4c5987420e9c2e04c5787420e942734c55876a11d426f4c5387ea0e0c1fb4c4f8c621a3a22ec3e101e611c4627845c98a3092c17c4c4f87c211541fa4c4d87c211a425a845c989717d409b861c98930e9c1d28618988f0c6c4bb4c458bea310e25e861c97f3066c5a989768b77170c2dd83b517f131062fa858f0c3530fe615850d064e1c0261ec82f06f130ee3458794986f1c4449c8c369873157c37a4c3794d2141a61ac1b30a1930ce19189dc986306bc14a476b8ed61702617c58b0c3130b627385b70c3d30ae2a8850898530f8423483f4984f170426d861e984b16242a885ba984713fc4cf4c21834615844994c1f93aa0a3a60ec30118371b4448f895e98331acc49c8bec982330441484c178352142260ac69b03cd304e35782909823275417d470385aa1842317c6f90d650f0e1e1862f0e0530166028696981f301c1a84c0d93f21b9a605c5130a7530264fd85ba94db29b4284476b8e661daa603c6e7180b27e42864c038bea297a600c5f517e927d61298561077227d25ffc46908ea1bea5fec5f505f2262c5fa4bfb82ae06640d38b8c95ab2b5417e4bf98b121c025fbc4370a56178a5fac58b0c352fce31d86e106792fc62988bd097df06a45f6c3230a192fae4c48af497d30b443094be7896a12f44d74be589fe23f254ac84b152a21525f1c3e307e92f864cc85c297bf06fc2c782991322186a5eec61312052f6e21985dc97b3247c36882f897af2efc368891f12dd1a8607a86a103f92f562b08acc97a7) (ReplayFast.packedGroup 6 0xb8c0af4e1386460ee46478ac69c0f0dc47034e118dfe1d02707c58518c5284650886049c1b0ce43fa47618ec216e2705c6270c4a0524268478388fe05543c14b3f925a253459f47ad880a100c18e84670f5926ce4d984049c130ce41a74d1382aa11e46894b078a6e11245834e0786ee12aa702c5f51876300a4dec9bd0f0d380e1b083970669379e10387871bcd36d62ae8db51bf93806185824302bd37fe171891c9bfb15742844c4398861972689cd1309c537ee51f81d49bf300e40fa4df786360c5c1fc422782ae0acc0c18227127937d601e80e88a4314841a24df3938214225d5c6b51246081c3c38baa9be302ac3f949a388fe268a588c5e9162137be45a8acb11c537b60108a9c902320441bc4deb8e1a137a64cc3390972326254bc8cd152d37a61d783ad0c49271621e89c49bcf2bdc2ff4c778bd631da236c46d096a138a6f2c1b903d5378e1dc84de9bc318442a785069bbf355c1ff4ddd885e10926cac561140911ce2398d949bb7153c233860e9533169c54c4dd9811603aa09dc0eb0276039a6ebc4971bab100c1ff80a1063a27726e9c22b045214626e8c1a1036618c46e7c0a3052137360d086349b9706a42884dc9894e15dc30849b98b3a26e20afc16f02be01ba5b1cb630249371e2b8860a9b8b05ac5ac49e588be2e2c4f2862490e302f44384dc38b3a18940a4862680f701ec03b84e68f071e0c3034dc1885a178a6dfc27b0b9d36f6361829a9b7718c40c0828e9b7310b4201455b8bd6156c3004db7850609c41508a41061e0f743144db58e7e2a1a6d9c5330bb936c60df81bb1279106638b84189aeb0a446ba86029b5f35bc6d6ccdb0e7136ae34387469b530ce414e8cb19962146a6bdcd7b0e39369e292823c935715744d54da58aba141a01dc44907a20d9401d8089011619fc27c845f169508f62ce899d0a4613fc11e81d0936f18744db84e29b1f10b46a7419b8aae066c49441e5936a0792695c55d13fd21be361829890c321043c6860290831b644c486c31b1e0be205ecd2b0fce02f4430844f108221cc2ae8a4f10dd34ae69588251b4706a46d0c93b12bd367e05884009aff06a45854d2b817a34ac4304ce1854a274a05ec7e71afe02f44124c0d8a0e30341a748698aba218e19184770f5b284430340bd854a252c4338349108221cc3d6885f10c617846708d3308761134385871110da21a44358717128e1bac49c80bc9b3b281c4ff4d9b854a177a670c2a519c217826ccc52d0bc53386420887308761134223886910d633844334d9788d636562f686029b27158c3034d918c0618041c4846b0de9363e14c81d9051d362e2f48d8d0532076414786ad124626543c38d8a9b1b17a435d86bd129a1e546c5c60309b22ca26bfcd7f0fcd362637683529b0f170c62d876c9b0b1d1c6c0c92d07e535fe42088730352257c35686b3128e192449c8d7f088e143449d855d10de36046c1c1c115620d3428d4d81976221b26bfcbed10cd34ee12d8d3a9afb009c0a580e09af71be428d471b8e36137a259c4bb096626ba6bcc6f90e2135de4a38cd38962334a670c47719c135d605089de9ae7110c5274d718da227e46b7c55d182d2bae57586069adb159430340bd86460ce44ff850d165629ec28b851b0ace155c0d981a1046202f26b5c1a903c1154e2a98d6a94d7093c53589af1ad717ac3004d698b1e16244d74afd87be11dc57e49a39346180a6b3c989051d359627e85ac9ac70ee45374d618a5a148a647cc8f06a9344e689872c9abf0ee4576c55d15d9273e21b89ce934326843034b778e662ddc1f94d5d9342137a38dc71b08252b862c58ae0994332842844d0d8aba34326adc55d150d35661af8d57863a141a6aac3b909cd353e2128d4f083d354e2be86109aa3187c4cc8d289a9f051c0634d4d8b16145a6a5c717131a1cac3ca8c2c8b771b4c39787650f2a0bfc30f8a5f029e055c2c785890be626bc2dd8bc90712137a432c6c10d7a1bfc3ca88649a930d1c21b83449a8f09841804c938b1e093c649861e863f11d418f8c550e1b1c341f94d358be234d26a2c6e30c82163c30f4d4387be104a6a0c34f0a2e251c3724d3f849e0bfa61cc55118711dae1df876a9a7b14142e14d3b82ae0c023b5c15704c21dac2734d398b162fd430f85f117cd34de4fd85069a6b17cc4d74b3396660a6a696c491080518662f9861899ef0cdc28b4bc9877e2f224bec97d0a19210642087e699e306bc5664ce98e8a1ce258dc25105ed289e2ea85cd046a16ba432c4150bae297a420c84110de2194430896d8a62289a432c84110de219443685251762177c22382a510ce209448dc32319dd2196432886719d2252a432c32319e20c8c4328349108221bc2ef85e1128210ec412886906720f7c0ed8413096225b431285850b8a145c304894708ce1c2c670484190ca21ac42088251a5a21841dc8cf71a66178443687e7129610ec433886906460ce41ef834f16361b9c48d8841104a33dc69985b110ca21ac25884b91a6933de4208cf69a6b21d431286290c1215246764d338a5a177a698c2ff1287250c14d4d2f8c4a12c427389a7934e0bfa696c841104a34ae52a87e69a530ee42e04d2782aa02ac60949d593aa0a42420c84119f621725eccbd912bd1abe4af81550d5d3496248860c9a47110c56c4d218b02347e1cd860c9a3b))) (q (q (ReplayFast.packedGroup 6 0x365415c873904b209244ca8d3893ab0a8413642f18ee627541668a370c22129c6d0861505ea01ac03682f10b5229cc4254a37946e0b34036806b06ea0db430a82f50b620bc453985809b4314040c949f3877227ca604c2570571064e166837901fa064c16049d5961603ec4ea4b7d961628de1668d1f0c1a124c51b4b0b875e0eb452ec62511a927563b982cd0b62347c30585010b010ae62b082b88ee7234407d88590b5334246ca42b998123652136c2c51a360b74710418d959a27043b283b90b7103ee27f805281af3a0428440539d060dc4530811b0592000c101805301f609b45be8b2d043e08645c4854f0af60e4c0ca85a901ae0b740b780950252028405a8035031a2bd435686b30d7224e455c851111b60c8c45640d784060b24029800304da08640c48e83043e0e4c5c4811b1c02090c15c815f012a04a406b80b4831b20fc41885e90a121ce43a189c112ee26243c385ff07da0a5207dce830592000c10180531d122c2c047818d036a297411080fb1d4506360018e890592014c74187731616023c41382c916160914101818d04420e6c09480a113aa0be2585c2031d211dce3b982c90406014c10f82190a9e06546d047739b5e075c74182c90406014c12287730442153c2bd88fb1d422c2a3b9c2451b5e06543b98e969b5f06a46d74e49838239247274daf94c233e46d74e839d0628da74bc69511f5265e2f4899718d52dfe3c9861a94c30b2410180531d220b24741820300a62dfc67e8e9714c13a8e1cd81269d2f09140d484ff0d2a23fa749c98115e93a3635c899505362cc430e462d8c5a193a613c6d30eca309c17f469595661a5455c4b7f8406014c1648e9294c320f45308a5c823713fc164811b14e529760018b2d04f22972321cb7f043d046e02982c904063a4474682c90006080c029811b04da1dcc0c682210a9e3a8c3214e8d80a60b240018b2d04f208cc7468e969d4706a441d4ea1835220e274fc9030aba2422321c88911fa20ec74289028947190c635411b8236110c2514daf9b5e221274ec9951d1d3a6e67388fa8edb0d9c1af852b068d046e3b6843f023535c66b88c6a8edb1db4223811a8ee7080c16482bb0582050402980031d0609bc3b9476d85921db45394e99906a0974479476d8592014c101876d1d2706341104e8f8bd2297a3b6c0030a9e3a4c74b814104de08cc0378279040609b4122876d1d1e3a523b6c76d11053a3e17c86d50dfa1fec59c8e8e8edb1db43fd4e9784060b24160476d8eda3a3a74ac83517b2220a747ce8f10551db61dc85c30eda1b6417c87e89d27014c10182c91d23063410c4e8f99f621e2029ce8300a53a360a0806e9d17220c4438879111a32644424cfd8afa33f2742c25d1615014e0298a368ee7087c2bd877295af20d441588331d0a20da251ce830236128c51b411b84060b244d98ad707fe046c1604ad784060b241998397031a2b5a744c2c914e5128e19884a307fd3a1e21d844f0685347e68f860a960700ac5814e859072326441f44ad86e212b2741c2c901fa28e2740c58b181139fe19189f49cfb174c1c985ce9cf7248c3c38a189ce311dc7384e7981fa049a73bc5710c1d1d7602e875c9ceb0c541878289148139ce2b48a109cbf10b46c78d731cbd39c62b481af12ab17bc14a89550c0939be52788dc9cdb159c23d86069cd717a463b8a870c06159c23589ae9cd3247c1474e67834e066431a4a998a4613fc54c81d096e72dcc0ad4e618bba149447f8533107a14c44598e61017239960d481c1053a1aec35f89f90c921be46c1cd830a1939865278e609cc7070457a862f8c5e146a730c4251cbf2ec41a24e5d88f202ac72dc3df162d396622682a50bcd37de248860881c30a7c01980e08f0b311c3c249f5834a27d265dc319197531be23b85e90c061e044ca8a5e8f0b0e943c245bb897216ea535c26114d52e766378b9c97f337dc5fc4e1b862e386a4f2c37713c935a61d38d6897930e845e444b3874a12ca6d8c01b1b610036056800c975b2dbc5d6445d8bf211725f3c3a517cd282e3428a0a99770e9465d4cab863632aa37bc8d30ded31fe4078c7e85730b1415c4b758f4a2dd201dc531007532f60128cbc991717b46454c4d8bf23132332c01d0cc92a5654a8c678aea319a72bc84b06f1395646683788a43008c2904d49804a35221a3c025068d0d1601283449ca7055c31d4e5187c20f8c31f86e30df60cec6364e4f84ba0782726c6c30d19392e23383f29c931a6c1474d7987be0ce4191851b1af20fda723c33907be0c8c28687390e821c5c3768207082e0d441fb8e458172009c05080e69c8725dc39c4e418e7214326c0cd810dcd04ee09d80c89c7f15d43054e3d87720d3a71dc69b156538e62ae893a9c6f25543034e3580c200cc06480e8986b0c9461a44c18e521302719c8d506f138c661188fc9c5f0aec101899e994b329430f4e2d83da38ae0da899e997712e425a8cba9c53008401284249c4f1d243ca8c0093f715846ca89fb14dd0d0e0128342991f323c1f94e2585a6388e253860e96330b4458c4e21861a0c3c138815e9933162c64c4e1f8776055c2744e1d8776139a70dc321064a24a270cc4b914be175c2094e178b9e174c1c9809107b128461918a108cb707140fc819f0a36196c3a345878dfe17622a3c58703f6151a70ac315061a) (ReplayFast.packedGroup 6 0x2f0c44383b9063e06a41918deb08ce11a4308854f031a2b342c787390e82270438b87330eca29f46aa812f17393d164278f4381f61d4a7a0c8a91236235a79ac8df18de3cd279fcc5f1317262c6014f3d87be344a798cf311e77207479cc155182302ac6084f378bd22cd2798cf311e6b2424799c2d517ae215a798c7d5113a232c79981a3034e215c79882c910e13cce2f484771852180a798c5e908ee180c3c689890db21e0436282fb051e0a4417c8e53814e089a639c5f5056a1b2436286c712461b3c3c9828f18a20bec6228e671ca5150e63985429e5f0d4453d802c9a2702ac6894bef93f22fba796c4fd06f13cae16f88169e5329843a94f278cca0d4a792c3d516c13c8e4388f2190ae0ebc40e4f1f82ea058c0374c9b8aba326a6dfc5291b7d3c7642b857b0ae63952771cee310393c6e0a482ea9c5738ac42b4f198646303278bc42f05bd3c5627e8ee29e270a9421d85e4818b039407580c5006601ba788c16900dd3c3e37e8f009e1b0b2c3054ec590063b144114f0b9e062142069c0d313dd2b465688bec9b3f12946cf495d850205a44ae4f098a023952783c5cd0126173a782c4951ca93c0e2ba8378844f053c1134f0184ba34a277fc2a51b313bf6296853706893bee03c8be69df3286c4584ef782aa30425b2c1b9066e2d9277ac2d5177e215a779c4ff13853bc663b8c829ddf029c7334eed94c21d6a711c57d1c453bae0d0863e9dd329d40374ee78aea39521d4c3a911e13b96530899e9dc7124c2538e549dc312841bc4edf86620de276ec31d1db7153c6064a49892a10f45244ed9886213e276bc11b00093b563068d1f09223952769c59d0a4e1732768c11b0ecd3b3e2d0806e9d9b0d1420f4ead92de3ab43594ecb916a14dc41f4ec98c1a15d42498c689d8f22cc4f388469d8b124c761c57518793b0664b88349d7f132c2144ebd89260de2534ca691b453aee24888cc9d73125c4664eb785aa26b275ac1af0352208a759c46709c93ac63c68989052202843d64eaf81f61cd2756c93919293aae1ff857d06653aa64838e398352245e71c895e80d701ac48b426d80d609b207dc06b01f5014e035805293fb01ac4fe4cfd80d633f270ac06b1c2939d60358e7494c301ac530411b80d6046a710c06b1c4136de0358db682bf01ac0af4aa180d62a82353c06b0d4d0de60358378811f01ac0474a6780d6299a520c06b148109be035826e953701ac54d497b80d625ea4b4c06b12d12aae0358aaa948701ac52142dd80d60b72037c06b00dd3a9e03580fb000938b603580fb1385375612782f899af01ac07d876697bb240427f874a849b09343324b5783421dd2585ce2d10ad234624884a11ca9233666b83fe918b0b2c30648c189fe1d5245ec551135d22e6046809303e52296296852b10551ac6358828e8fe315745ab46cd8a6217921d7c06b01f6267a1d6c1a91ba90eae27f89e0875313fc3b4439f9cc224121bfc8df103a129448442f189c60dfc27342b992122f7442b406d91fa14cc47d406b919a01ac1d588c10fe20e7c4688b0b057201b41d483ad054a11341788d3309e622944628467092e0ce445c8d4d06460f7c6c243ab85720eac1d788bd0d9a2312752c52d054a2692432c4b910c922f60358b0b00da326445287f105e30ae429b844f05e101ae1d583ad117a01ac21d841e9d470ee468ecd1d0b7101ae03588bc9193232417f4e97932a2a32748c2cb0c213a2619c8e3c9d07186c2da85069a8f055c6a34c61877e3182740c63f0dc538060b587c294bb1ae45b4439f873e233243ec3df06d90e7e15c839f10fa0a8452e8d33118929761d683af14ba01b46f4c55d1b5f17a45438da18f0220be4ca8bf48d9b1b346b042b9857220ba46ac3390825224623b83df13090e7e6f488d50bd201b457185e900da1e043c686b9132a1b644c482990c360be41478291046209841cf47bb887610821cfc01311221eec1cf82fb05360a6404b812f198f060449e4c1d864e141a5bec31d0a212dbe2b184870c0d0ae615c88cc9423040c0804811814e0a42387c0a115e90dd60aa825d18390dce3ca8c2686db0c8c2ae83f30e1e17fa15cc36d057221f456187f086db22f450888c10fe20ae443e82a3161601b41b688a513a614ac4628ab913222a321b6c2a3097201b41b9837506da0ee44a588b907be0c8c6f5846708f211dc4088a4711a1284615c8a1110f9232666385c0857333ec036c3a9075e232415c88cd16de1fc4152882f00da06a446285d1048a1a52508c7f1089a28425b7c8cd057223241d483af16de14cc2e6471986460f7c25c83390e312dbe41788cd11920ebc1d482b90b9a14944628531114a329c45e85e108761fc2036c8cd1192149403643f187e214325a7c25115652d060ab8640946f26244af40c7885e107a035c3ab00d60eb4063842883c306940f04a17858e182a508c17916dd0ae615c81d18a9e368a036c06d169e13fc0e849d58352078a425c339142e27fa3b9c47714210ae6464882f057209ec466853316811b360e686cc8d0b025c14e42f180721a1215cc24910950966380824704aa1972124c54f1269064e17c894f150d04662d884ff0ee60b34178819306da0dd443e82a10c1618342c0820304ee0b0408c831483272df400189d5110a162c1668a4d110621dc43d87b101f6210c280819306f6)) (q (ReplayFast.packedGroup 6 0xb34438898b1de90636217844711d501de5fd818d11062634227843b11ca236445588350f9222fc0818ce711e22f0c74c81a90646143439c87430d721b6434e829b05320bfc58480c1037e01da4c6c8f5031b36b4227843b17f60634418888f105620c44198fad107a0c8c5e18839077212e41ef8b7719ea37aa447c82b10663eb456b883c831b36b4227843b17f6223c43f888110f212e40c68a7d111506366d6844f17f6223c21d8879110221fc0c68719110906364408b9d0319223e743844f0876223c7a08fbb07be12e46378fc5113e233c459871911fe2d9c5f785250d761a5c3c989050532245452f825d063e2c240df802b1a69223e227843b111e1f0444988b711ae229c65388db1786237412e85bb03521a6435e81e7122a00ac0148fa6911f223c16682d5017a2634601879b0f321b6437f8bbf1ed63eda4c6cbd7109d223e5e083df17ae3f145dd888f1146211c4f381a9115e09742dd86950d32248c4c68b091ad62bd47a8800d0376029c7404fc58032219455a4fc3874e231c12e8d5097832f5c42788a913ce23a412e83b917de182c3b18bc09e1f2ae42c58f0f0d7d3f0675788229b5b36b441d4fbf87e22bd26d6c8891b5a3efc46f89bb1e6a31bc78a89089d033a0419e4f159e2a18327dfc8df08a22764798c90910c317a423b886093b3102c4ec43519c3e321c3328351069e07741d982ff1a6a136c30e49d99e6222c40d4832317de1aec396829b053206ec4ec87d5113a2bd405380ad0c6e18343388467190e030a7cfc61f0be21bca6d6cdad06923e7c7afc8df09720f7c465889d0faa23f455c8cdb0d7a2194367870b0e561e540608a5f151a187c2f885f30b260f0c1bec1570c8234d45ff84df06fa0fca6d6c1a911fa36b44584bfb97f6220c154843b089e239446c83df115620d41918fbd11ee2d5416a8f5f17b13ef62f488410d192d56305860d0a9e119c5aa8dca9f670e242884f6181fa3d827b2c5f50d0d2fee154843b089e3a1c2ed8bfb110221fc25c8879104e1c645b3888497f72fec418883307be31bc41e8f65059a0b5405e8eb50bea2e3a7b2cbbb10552b5e415883315ae20dc19c8f51131a1e5460180bd059a183468f860b092615c461e4bfb97f6235c5eb884d1f663eec1648f649f772384420879b1d1d3ece05e8c031f2721043cd4f659e1a15f47644bfb9f263d947d987b7111e228c5fd80bd17ae3ee67d188469f6f0b3416a80bd0f5221245fd4fb5859a02f27d9c4b916cd3eb625c8a7d88ee29f47474b6797de1aec3c9829916ce187a5ddc32307be183430584670a9e2eea7b2c8a917de1b4435d87630f263d9414c81b90a4616147808f5d1eea23a27c9cfad1f263ec667388ac9f5f1ab44af4f938972329c3e6889911863dc45fd8bef017a1b4439682cd1f2618344f384671bc623ea7d6c8e711523eae55c8bef0d753ea61ef8e049f4f0a6414d80bf1b613e96196850c9f4703ec39341df86460d3c1a884db09ae0bfc0ef8b789f430c8c4234f9f937622c26d6c8df064636b42864f9d8a2a17027cdc4d7069d3e6605089e895cb05545724f979dfa178a7b1c55d11e530262c58c089abf007c0734d3798de2202689c819103632644064c7f84ba357a612c4b91a6e0f7c1918d1310363d8c12e83b9063e1b9c39687631bd60d5464984e7184a11a403d814f18fd3e5664c88d6851b068c1468bbe9f272efc4294f9190a6014e0298b4c9ccf3e446e7cdcf1ccd3e466288f5b05f53e3e1788911135d3e364a98b109f17242463788ea9f130ebc42b4f87894a1c0a597cb2f11d5344618e8d109ca71b644c486cb1ca60bea5fdcc030f361b644c482fb18a233345fd828e9f0b1a2c3644f83983e0bea7c0c58b0e893dfe1f38097082d3df60da81eb04d609e40374f7b89720f7c69b8d131932206a687c0ab1a1d2b9623c8ae515953de617d82f900fa091c5b94f11802602ba0aec15d1e21185e30b85189eef0c8c5aa850c96ff16443438b7e9eeb0b544f34f738ae23af20edc32303b53dc663788fe9edf207422388129edb23ac22388d69ed70c6418d88950972104a7b4c0530ecd3d9e69a897688530d14214407780ee2dca719c4a71c652c6e0aa8b1a87870bfc17884e704b60f0a7b2cbbf109d3d8e4098bef10193d8624981249ebf094442849a382aa268a7aec61b0c3e17a425c88ec9c3b11e40558b5098fb31f40fe4153812e02ba07bc1531c39027e07b809e9eb705340a8863a9ccf399c1474f5984b600ac5844f5781562bd27aac0fb0ed13d4e5f98f518972350a5f9c3a317e53d2e7a5884c9e9f265438b83191c3222527a6c019003a2cec3e24807902a300c403487391da300c439411b82361d2a7a5c0fb0ea93d264ca8c029ca70a3c14882f9034e394a5fdcbfb05213d1e11382f896f30c8c4fc892d16f22b1a74ec14f09c52f8619183b91bd526b647a890b1112240c1dc89ad0aba2a1c74e8780935b240c48489ad05aa0b3442b887104ae15845f08c02935b26b44844ae58c962b9251ec0ab03520c8c51e4d37915234dc4064f3d906620c44018d3789723cf25cec88d1102209c441887f10f231bc44582d51786210c73f888696ef20cc4158831107a0b541668bc3104602f441c81af18061e4c4fc8bd4959b34dc2e14a7d87be1e4c3cc892d0dfe2dda0c6c87f07be12e443c87b110ee) (ReplayFast.packedGroup 6 0x20b42ee853110560d14191888f0c26109c23a84dd0dde1ab43728739051e0a441aa8c350342029c316802c8ddf1ae44bb8299038e34d2213c4270e160fca309c5d7084a187405c8dbd0f35109e0ab814f0d72265414c861d038e175c69a83b31bd50d462ee853110560c8c0f284671f063ad419fc2d50c2507964db84e30bae1c32006c00d0333306c62f407b82820402006c07700f6204c0cc800c83bf077c55c4199896212e440a880b0f42211440c83511521003603d83c300ee204c405880f0f4221845fd8bd7103e02f440282cb13ce206c0cc88150eee00320ccc81317ae2014407880b0f422fec05e8861103e0b2c4f3881b1b5a206420581e51bda203203dc07700f6066447085e91f262ca4747861b11ae12c447085e9116e224c3e08ce71082236c377878d150e2dac2a0847b09b2364417d89450dc21b3c0df833f084e2f9c58188a6833301ec1e189d90972218447688610fb2227c25e84b5096201dc0cc88ff06a22a3c4594351897212f41d2832317de1b4435d86e70e5a1e4c14d8299037e0d420cccbd710b22ae435e879519ae02f42fa81990c35276603d89d8932317d414c89910c39276630b8bd710b20f0c46787d9113e2fec4c7ccd70179185e420879b16510d2e7b888e680f70f0c03b807b0c2e02f42fa898f0f36187460184b111ae276446e8e6f17620d2c46d49d993b231aa4c7c6d90d86230655c88db176231ac46e461780f6185a350c60d1a3e182c249857118d1185e5eb8f4a83bf1af43ca86bf0df2070430b8bf480f701ec25c84bd096a0e941e181df017a17d4420879b0c36066455a829b0d1a0c6c1f1867918e506662fa8bd70d761ae448f86c70d9e0a4414782b50566314405381990a8a1a82288c5f517ae31ac67c8bdf0b121b3c0cc81a70d721b146238ab505360ad4159809d1789077e5eb84b9078601dc16681df0a2223a44f3884e8a230b345eb84b10a222114547885313ce23ea422c1a903822ae435d86bf123e27e437c8af50c2e2d4a288cbd70bf6144476388ae8a2306a419188450d7627e45bc8ddb0a212116191834b097212f41d284b1156a0a6c14c80b9037e10841a28bb111362fbc36886e70e5a1e4c1a8c8c106a10d2e25885131d99077e5eb84b91e8a12c403b8845151e2f5c7dc834b04ba12e425e84b116661aec35f86b90d7a1bac3678795184e0bfc2c781570cca077a422c34b17ae3e421b9c0fb0e110d2e12e8ab90b161af41b9407b878601ec05e85f51f261872069c4691ad101ee1e1807701a60b3403d80fb13ce16ec34c834b13c11ea614c8f5116ca187a34cc3a3074e22ec7a8898f0c3d16ee7e287c486973d0c0d4800d062e3d3c720407b97ae0b3475a88450f522124427800d10aa183430584930ae22a52006c3df04ba31ec2dd869912461af46b58b0915ea24540df81bb001a01ec5c640d3859a0d2c07d89e713c236b4166840b13ce079407d8fa30e122d345fb852b01a6286a0f2cfc303ca226c3e8832317de1b4435d86e70e5a1e4c55c829b0532187430f81bf0be217cc2c9835083cb09745fc8019002e006c0f24bf99e1e262c0ab814f0772324c332825d1aa216247e18bf914fa119c5ff8611062e3b6a1a5c40b17ae3ad442287a91092394c423834b10a637b66f68a1a9ca72f5c42487a9108a0c8c5f786d10d761b9c396879315720a6c14c861d10a606fc2f88bb106a221545ff8a7d131536b66d68ab897f33f0c12e898b0772378c6a8814f02ae324c395872d0b12198435c892d0ce20a6c5fc80a7018536b62c586bd0f2a187a65dcbef06460ee4373876306aa17041a7802b0b1e162c3324c7b8e561cdc39689950db227e430e861f05fe17cc2c78157187e053c32e4c2587c62c5a5fdc5f50c3a394c3cd4bc1951e21e21e1c3c311112d4e5a9868687870f0c5ddc1551822237a1e1c3c310392e767c4887096ef17d443849d98d9e1ae459944278d7224bc21348c189b2135c17f825b03ba3c9a1e1c83b0786237c4758f3518de242478a88eb11fa329c7af459388ea1bca1e1c83b07863cc446f43c390763ccc465889d0faa237c0d483c306920d2c78a88fc8697070455c86bb0d7e1b0435c86bd125a27e437c87330d9e1e5460b850d0a3614641a58541064e32ea1e1c9d911bd0df646088da8697187430f85d70be217cc2c9858b0786053c1be40778696111c03b88f4934f124477040778696111c03b888888db070457440778696111c41d834b088e10bc222807707d611b47b7498b84ba269c6aa446d916223ac25c8ca702aa21044a287210e6e1e6c0df8f6b1aaa11b41788f9f14bd0d2e03b834b102e262c22788d9087623941ef88ab106a28f446c498b91ea0d2e03b834b1012222421d888110fe209c70e80ab1d250d2e03b834b107610ec79e434b80ee0d2c4c5498d9ede207c40a8fad10190d2e227843b131a055479c8893116e235c45384b918be1b3c36886d70d721c5c4ca89f90e66245470c80f709ce3e9c1a58c7a96cf1b445a0c91f15af02ac148498d9d0e113c21d898d1edd29f60a78b40931b203440a84b9194e2064612852516cd262e03b818d9e76237a03bc18d00ee111c47a418d80ee111c4448077088e262c41d8447031a232c44e87d512123a3c3cd87930db21b0c4a6891515760be412d8e6a931701dc223883b00ee111c252860d031a)))) (q (q (q (ReplayFast.packedGroup 6 0x339445883230faa232c14786b51246081c3698ccd05f20bec11481570a811c3e3d1829a8cc30e9c1d2861e8b2b237c00688571112165422885bb119622744dd84b90e1a030405f86f30d721c5c4ca86ef05323d4430f852f0cc11bce35686cf05220a3c17c80ad033a0954123893c8ddf12e435c8717132a137414c8f510c3e198628a88fc8b2b10e4458840b11961f540d78323051e1ab435a89230d72081c369829b0532333417c8255045215063308671018618b405383f68a23136459e44db859a3d82244c1691c6911f60d784558ac2095c4f98bd486d31a1c61a8b7a86af136469a861c85830674147429784ba15740c940778ae20de2006c2c107d6003444188350f92225c45f807711ee17a4673861710821e343cd8a8716d6186c2a0838908aa1bd42448dcf12461b4c6358c510de501de14b800d110620d403b836911e220d41ab888286d31f2444b88bf01a62ae447986bb0d72247c3678bbf10a23dd473388168583003416088d911ee17a44418835112e2104673878d0f362a1c5b5861b0a820e24237836919062f621b4c883106a097474a42c1852e003446c888300ee20d45eb8851058223c41abcbb11d322f62160c1c101a6211447989910af23c344354297801a23d2126c1a90d6100f63cb86f915d1003601e8077001a209c779888515721aec48f89f90e1e344420241538972378a01ec153007a20f4126825f100509360a9803d107a093400683eb02060a5c4198e8f0f36262436187a510520aee147829b05320a440c080bf1e210a5e058883d0bd201dc6dc81a788ce066674687810c05054e01e81531836317c160881e82a70aec0068103007a09341f581990d9e1b4435c891f156a0a6c14c81bb03b20a3c14881a702a5076644f85e9188d06660818bbf05821f6446788ed033212e405e88730bea264462882fb05f233343cd81bb03b2055c4c486c30d960a5c330805d05360acc15a80970cfa1a8c07a836903f90b0617c8d8b05f506667688198857700341268077007a0aec16080bd0bea3a347d742c19c523b5a15dc1990d9e1b44746891f0bd225bc42c4199977e0be417d8d8b10b100f60cc800d049a01dc01e883309721e94414882d05be200c0aa8c5f128a1b3c36886d70d72265448f87330536297c30f80bf018217c42f98231051e0a440c080130c6a2dd437a847d076e139201ec2df007a200a0ccc357049a003403b819905be02f42fa88410f36300c403861b02aa14444a288e903822ec4473419985be136c0cc82cb13ce205440d84b91b5a165203dc2bb00f60b0226dcbd7100a055475a8f8286af01dc006824d05be136c377803d82aa0bec36786d10d72247c14d82910172028421284231b72101422f84d300c204fc071835700791bbe16f8595953e206226dcab90d761ae448f86cf18be1ddc14743c3846214541a8cbc90b2a1bcc3af83b70c810cf635c899505362cc4594425f82aa3e32126c24d1076339c48485e90c2e21041d284b5097a1e343cd8a8716d6186c2a0847b09b2251444e87d5037e1bcc5358bd8849b20ec0cc800d00ee077e16f881c81a7077c6d6400d80ee0f0c006824d067a034c43c86ef001a01dc1e1824d09b5034e43f882706a221fc41387b110ee0ee45f783230d761b9c396879306aa0a6c6f18c550c3e00ac09780d2849b21fc41384b10972220412f81df049a2f04442425f910e2ec44228884849b21fc41381df077212e425e8bef064632ec373834f04be0932386c8650535137635c8717132a1ea219ec3c3001a21fc4138077067a21e426e86ef949e221a26ec00d09b7209c3d98dad153a221219ec33d06a3221c5d88fab11090cf66aa8bef0e59003600688311e720034418833d107a11dc2f486030f021e343c386b9132a1b644c4864b05360a6430d82fb199a0a3c11881570302137219ec00d10060f0c03b833d096212e4419883106a21c3426d886110562a3c41c88370dde1ae435e86cf0f2a243c60088231d5e02f2377c4d902ae12e425e87a5105a0a6c14c81c7038a29f426e86e30e16251c377486190622ccc35f86eb083e0cdc5cc4799864636041a7470d896212e45868b3310650dce6b48d350c350d465d885dd0a623b3219ec3c3001a200c418807706a220dc5d88373029e055c41c87a51052218419e86c10d7a1ccc3ca8c5511790cf641b88a5105620e43d28829105a0a6438681b910660cf43958c55117a1e6437f8f51066e2fcc29182251ac90cf638b89951ea2351419e48bd8c3e18742f98d6890c320e43d28829105a0ee443087990e6631546f18469111f35a464988bd1949218630f861d0b1e175c18f8d3486e7003403b83c306a20dcc418470d975e0a6a1b9c837176220e438688a506e611d423488610d821ae435e87330d9e1e5461682fe90c320ac41b87a510520a6c05c8a091066030443086cf0dae2654399861f09ce0efc6b4486185fe34fc6a582611ea50dce4db84e30bea1cac39b80bd0d72265436c82990c3e243c0dc858510460dcc291470d9aaa2c5439b4351801a20c41e187a5105220b403b83511072162c30f879b0f261e6436c86c30e660a6c14c81c705f6053c0ab863b0cde18b462a8d350d0d1bbe19d8d4c8c5b0f7c1f180c289bb1e94416863b0cde109c5ba80c3015a2d42213c0a717c50d46418835102ae053c28987a51052) (ReplayFast.packedGroup 6 0x1c3464c80b9114e00e429b8aff02d20d92002c18d1026003402c82a50bce366446d88dd10fe273c2f188a7077227ec426800503d10da643f88b711261f0421d844f11ae229c25c870d017e03041b4881301ef055462f89450d9e1b5c4ca873314be187c07b85f104623e3a1b4c43b11ae21fc45b88930f820da405e8489980613643cd81b308ab1b644c486cb0f510da615283690bf604643aa436992822372176c9cf10f10636176818d001a016415285e71b320da444083471d1600e429b8aff06ca0e3c049c23700c6024c6fd88b886d306340068059054a179c4438d99110a162c3d88877139e21e41dc8d1d13f615442af884306d2202423c80ab1596384c38587110c96251c37e872f0b1a170477d8de286d3003415285e71b3222144e78879110e1ec443b887b000a21744e185f502fe2fd43c989f918ba0da2176c18d001a0164152843b089e22044a08ef31d15063679c818d001a016415282ed1b32122422a4169871e08dc0b480e888ab0a942f3831f1f6a1152244c00d00b2063417682a50bc6179c0f482cd0596206c2d4880483d3102c15281e885db10ec2278e8705d90d462b083b917690bb62dd831f017a0b34165880f1016205440281f786a207920c6cf39001a01640c6800d00b20a942f38d9903ee115417684dc88ab0d1c152881510321c347bd80b9007214dc57f80e906ca02441c7823685db003402c82a50bce36641a382ed007214dc57f8365071e122411b42ed854a179c176834308aa22a423e88e885db0a941a185e70bf6164c35d86c1125a1ccc17684b90e1a19e405c8a610d321c9a2c9c3430bf60a6c14c80b903720bb433c8a610e4e12e415285e70b261c2c39586999f3203940a58d5513c1164e25c8717132a3d4430f83390b0a1d7a176c2a50bce17ec47481190ea507de02c800d054a102c2f1859303d30bb405e85f506ae1ab4367829105f60be4050814b048a03ac072801f03d202e4062829b0d761af436387950566186c0fb8b9a8b27003402c82a50bc63bf429689cf0bce164c3d0880f1016203440d88190772162c68e854f0abe1844233842501720a6c35f86c10d7a1be439987950b1a387c69c4593854a178c77e852d139e179c21280b905361aec48f800512d6164a002c2a50bc63bf421280210bf6298400245938d7a1e5435c8fa110aa214c5fa85d70de5063621d818d09bb02f418fcfa90bea16ec45d889506ae1ab4367872b05220a3c17d8ccd05f202b40538157044e1b2436386bd0f260a6c0e18298831b3a1c227843b054a063425c870d0172115433c831f13ce20347bd881b10320ee429684dd0dca1c2c395832313d2139c1aa80a11af911561a886ad12d50d4638680c109721a641ef85bb0d721c5c4ca8f4f05323d4452f861f037217c42f98585046214546b08351115a06bc19184550b2637aa18fc70d018210ec25c869907be16ec743844f0bf619e453089e7108a1cac383872713c20ee418f81531aaa11a40ab888e908b17ec53084b91d0e1ae438b899505323d4430f81b90b0a14543afcd61169919e61ef88471f421bcc35c8b690cf11bce385873907e6119c6f0467989721c5c4ca8f510c3e0ce42c28d6110a5063621d85bb1176205444a867905361ae40c681e5109d19e6227843b115222ec0c6884f035e0c8c14785958d6a248c10386d300b616520c6c5fb1e51016646f888900b2003433c82d5031919e633c8479119622743ea8857103a0b3443886ef8bea07944ca8a5f06ad19e617f86ef0e1a030433c88568ddf2eec42b881d035e0b34147887106ae1ab202cc00d119622743ea8bbb103a016447583df0e1a02fc060867910ae1e8c37786ad0d9e144442288708ddf2654601875e8cf312e43ea889d11961bcc35c8717132a1bbc14c8f510c3e145447e852f0a5222c423e890286af17d435c86c5132a0a6c15a8c450c3a027422c867883cb1ab43678291199a029c379405983ca0d5c67a8058908b17d47c287a88f4702b41968a3b0a81109e2eb8e8c80b3215c2058bbb103a1f5444e88cb0e1e016435686cf0e161cac21388070f461aec36385110f5221c23d1c29b0f460a62403c4bd1d391ea62fa82fb1e8e0a3a02cc70f10ae102c5dd881d0d72265414d829900b21cdc3968989125a109c3d18c450ebd1e8e3ea889d018636ec336475f8a2221c202cc6b905320a6c4ca870f05fe0162387c0ad065a15044c083fa80b3321c05c840b0faa227446580590386071470f8ef911f90d5e20587d5113a232c0d7828f0d5a1ad449186b9132a081c369829b05f20bec666859504aa091c05383e3084e314c1ab459585f2333412a82471752030a17fc0a71849070e02c80c303862ea2040c15705fe02042744541815a0a4a0f2c1e511bd11460a584da83cb0794444405b814e322202cc63f0c6e18c433880c300b601646438c430be22ffa0f2c59503ca11444dd8bbb07be20742888e0510e114462fd8ee489b30a3c1fbc78f1805079620584390a8206840d9851111620c8c3ea889d1196079414886ad0d6a248c4ca82070da62b1c1fb82fb09b2175c30e41e5814e18fc31b8671018612f4666814f03ca1b4c1f68bff0be21a2a288c1b3034222c419187d5113a232c14d86bb0d721af449686cf0f2a1efc66682f905f6029c0ab86350c7608ac30f85110c35150621c840b0e1e)) (q (ReplayFast.packedGroup 6 0x3b747c342df888e20fc16f8907176235cc4808345116a0da6732895f01721ab4212894708da23ba16fc83f088e223412e82df0d5e20821a5c0050126223447c88d311421f7447183690696075c15285e70bc636644838ecb12020ee41918a770366016c0d083c30772093c130840c80b7029c665805a881b18d431886510c7600b449f8ccc87870be436786d30daa1ae437486fd05323e741a7434b91c6223447c883f07860d2c41080ab05221ad4103840d120e17742988dee881b0974693434b869622321e1c83f111a216c4b789230da61acc32481a304a22acc4808bb1121e241a1b4c8e3111a10ec22788ef116a39744108369054a250448383b90786216c16a8bdd06460f7c19c87991bb630321e1c369054a250412f890686d310ec1b4437f8382393a1b4c83f11c623bc72e882117ae216c1a5c2d513ce33ec48341e5805636c2049c0051215020617c82fb053201f41148cc6801b111c040400583ca001404988f70bd2003447a8447054a26c4472831f835a0bc62f486b9132a25dc14d840d165107960068005012623d415288f711b217842f487c9112e22fc21d844f11ca22ac1ef89850d1a1764345846f09022624103878718ee0c8c3d186fb051e016c77541198bd22dfc4bb86ad0f020a3c1488a8716d6004c053846f0eea0604437868c8127046400288830f92225c45f800d03ca111c1528ea50bce3e5c0c688f111e6024c47288ab06723e0435686cf1e5607a617c82fb1baa01f40a68058839b06d40e681ee823300340f481e5054a179c6cc800511e223cc46c88830f9222fc08c886b02d317d46008bfd0f36098412786d913121b2c17d8291190a05a208cc0051106236400681e903ca0a9408c8817197e304405c814b016e039208cc2a50bce23cc2fd81190ed10bb639c850685733d9436841e9800a220c0f282b903d221aa15dc6b5040e27a215cc8d9087623941ef85f50572205c0558c11162e0a440848a02857317d446c843b11ca0f7c22788ab02060ae44288f7511e60c8c34389770da21e4c39c8e8305f10ae62fa87c9117e25ac35689230d8a1b4c6428f7883d3001444188d903ca10ec47283df0f92225c45f81e9102e02ac65f8c11162e0a44060815109061ab449186b90da60a6417c82291ecd07a60028883059a3d54428860d0926129c1bc81e904bf243c0fbc6d1123e25aa0f4cdc711e5079600288f482d302ac5b9408194aa26ca002c00d000a020444489c913a20014040800d111227244d888811d4a05a474541df9cf625aa0e1c9950c3906660d78a76810300340028add010105a629989a481030204002819907d622743ea890902d223aa0ccc00501020664484833d0bd206b635687811ae9066621783eb0b7622744848f6d02d3097c0b44081800a00340408447054a3a942f38f97031a024c0d6819902aa317c4a286cf0da21b5c00d86b9132a247c399829b038612e452f80bf0be217cc7c18291030202a44ca86611e9e0bc449441c398be1b3c4ca86610daa1bf4368891f0036179c44a88e711d222a40e3858b0772187c2e084bd04c201620ccc447054a179c7528d13033106b622382de8333111c16f881481270a9422380390a6e2bfc1b28331012506367cb89cf198610940a38ebb09a502060408005031a16ec465889d11d612e438680c103be055462f89450d9e1b5c38b89950e66297c70c861f1222139c2f883c2831b102c16f889d0faa20740aa894518be1b3c35c829b0dae1ccc368891f051e0a440c080130142028c31884030cda119c40380c2810300141f5842f0b76232c44e8f6d088a22c407b8f6f0e1a02fc04082cd05aa21c442b8c0309b206b40ce879b015e1ada07bc70d018212e407b4081800a0fac2178f6d0e1a02fc22288b1113a232c2dd85fb1ede0dfc05889ad0102122443840818b6217ec15c8611035e2a5c2288f8280b319746e8828e800b016443f800511c2224c3e0825f0102235c0b4ce8f0f36262436182ba8103016443f800511c2237c45b88930f8210ec04086cf0f020be417d8ccd02ae36345928e6a81030cf44704059800a02044458d37001a001402c8081111605a458887870c962b2c52a887882d302040068059054a0bb40408809000a01640b4888b08ee0c8c0c68e2d10ba28543c087870c96109c1f9418d9116210c0d78569137a28620b4c88b087634da040c00500b200340b48f39031a17a423b81990101063600288cf0fb2227c02c800d103e063418f88ed017a335c42c81e50d721c5c4ca82991ea23d740dc83370b0a14546b0834a831b001402c800d02d22954152840b103e1f6c46787d9113e22cc191818d19ae02f41ab86ad0d9e1c2c14785410522333417d805b034202840a581570c620314112865c831b233c3ec889f10b207940d786b9051e165414d41699e72113c21d898d02d2020623b8c6f0b760bfc45d889516d61e043c6878b0d72265436c89890e660a6c14c8081199a0a4405681c282d33a1c227843b063e263c42c88ed119e1f6444f81f680b300144448f391f16102c40e8059075e24242f484770c0621c41ab878080b3242423b86b1035e215a002c18d10fe016400682a506d2179c46e8d9911b6162c0028c5f0d9e1ae44ca829b0c3e2a3405c84b111ae3e5c2104005831a003402c82a506d2179c6cc88db11ba204c00288d7068e) (ReplayFast.packedGroup 6 0x248c36982f905f60984127814d135e0c9c24183f882131b644c481e8820f37a42ae85e9007601dc26a8a870f021c5c4ca8c49020e36642198f4d1e6e1a02083c5e90aba2a1c3c08995189201dc26a87cd01b72cd434040d197ea264c570403b807601dc06887e3089a0fac08385b1197a036c415832314ee06bc75a85bb017a042440182d509c904262fa803b00ee113465f80ab01720a44356897707be28ca083c03b00ee03443f1844d105a20a43d284d510721b7405e8169106e2b6441583230dde208c08386f71005041e2fa8c11015605440a682910d5a1acc49186c5132a1b4c15a8c410c360be4079810702120dcc2da85b70cc51bbe0d78bd512a2243a36ec8390326200c055829112461b4c2dd890f104516ee1658f0d0dde15d4306848d187900ee03b85bb08920fac38186dd00751c0e03b85bb08922b640d48cf9051e345447d46f7893e2f2a379ccfd108d1bbe24d8d528b7701dc2dd86ef089a2ec448d8fb08ddf1ba43f646af8c16183468f8571091a0de2309c49f0e0516ee2dd8cfb115d16ee67d8ea119e506fe4af86ad0d720a640df8bd90c3a186c12d8137179d08d63f08193893e2962068c0d10ffe01dc0c982350a62337a11ac0d100ee064c41e88b3089a39844768ca7176223fa068c0d100ee064c1f587e30c2614c41e880db004a08d42dd878d10061b64357461380ee1f8c2268bb100ee1f8c226882d10521e9441b834502320f7c419841f0962184a068c19301a2287c03b46dd997a036a11ac3d10a622a1c5b5854f08ce17542e6867f046a25ea06dc3d1089214c457d835d06ca036c19a83950cfd034606881928c2f3a3435640d180ee1b742198bdb197a14947d8807715e210cc37481a906461bbc23380d10962185a068c42101a213d2377c5e90c061cf43c346e9970633ca36ec91b11520f7c7de46c18bd21a1c4c2868b0da21e4c240878705f23bc430d403b889232f401d46af85f61abc0a5848f0cfd1abe1e8853105f20bec122814b169619fa2ddc5e9090a25fc2dd878d048a316a2b1c13116e5064e0c9890519f620f20c9c1930ac60eaa350c299056606140e44699862e141a2b1c5e90d3220b412e85628d3301dc26a82970f4a3cdc340877f150d1a062f487810f1a265436c861b16520be417d858f026209845b945639892266462c4193832620f44828adb11fd064e2f481930f4a20a44168839106e2fd43cd86d913121b0c147829b05f60a44097808083273a6c2f4825d15b61f344618899108231ac4cb81930f1a1b442c485630c06247c237828f05223bbc37a467b8ba617542b885ae8cf3126c3044671866a0dc4513466d806603aa32ac5351399194e18c85168c6f0f7c46a45e388de180a0c4c189133d17662a1829a80ef0bd430a83eb00ed16ee2f485d30baa16142a785bb0c35170607d875a8b7729142ff4595937a17fa11dcb89073a2e0411d818a8b273f04401450584c20efc56a44e59046279c41c417f82fe267a26ecbf10fd9079e01581e689b714dc5e84077800a01dc3f444898caa1c1203bc0050fe601dc00287ef0fd61e743fb87ff0bd211dc5b587810f1a1ae44ca86d91312187425e841880ef001403b87f288ab0b34350432f8dba0cba03bc00500ee1fda228cf55102d0d5e2498e7882270c9c1fd407780ee001408982d50911044e03b800502261f9c22887e106ae279c3fd43578206136c0d0845506ae0a4222ac79d0fd61fbc05680a70c6e18d433884550f36300c6228c41018618ec0ab82611a61136e147835786ae1ab2089c005091200140898077800a1f9479c87e100ee0b3426d43579e920d5a03bc0050fca3ce403b84db8fce1e743f587ef0ddd01de002807709131f84228cdf11ded01de3f283c30ff6243c3688077126d0f0e6e4838b8c1a3dcc30540778fca06bc0508f830296136c0c687fb0c16372403b418d983e243a08dc7e5022717ec77640f98be612d430e409387063eca002c005111a242c1e18add107e024c420878c8127024c002890b0786243444688f909ba03e423f8451104103e644684dd10b622843ee8a150c06181c43a85eb0bda122441f818d07020e2c08d882102aa317c36886d70d02247c49b87330226373c05184e5026a19ec07c418d983633340c644dd91a622843ee855b09ba11ec23581f704b3333412c44dd8c0e12245eb883e88a30014049890b0786111c05889df08a112ee223840288a3243450a845110e906360c682f889130a9457789a488a3046c42d43c38126001448688e311f211dc485888d07861b4448f894d167e0a3c213c5050c0d0f0e46988a10fba33341e187810f1a1ae44c48419851e020414843c3999a11dc38782ff11a622843ee8c770c06181c2eb85ed0ace2c5c37d82f9014218fc0d0828f14ee1ad418e83230e6622d4227818d107e0a9458e803907622c84075418d84b6063212cc25905f10d2e4b585691c6d0206009829b012e020216fc09b12ed063612586f68127001444688f911a622843ee80930696111c16f81d7054a179c752818d134a241c48088ef1d960ce41dc85a910b60f0c4108155081a093c13084270366106431d80590ca61ad40168d888833333406084bb08321b3a213c28f14ee1ab435983210d721c5c49c8915165630ac4d7440d87720c0436886d30daa247c37486fd051e34f471e43c39b3e))) (q (q (ReplayFast.packedGroup 6 0x17d414980a101aa0a4427a86ad0962070a149cd2d08122884761892683cb208c75a818c837f0bd430a80d119f6185417a8005037e2ec447f8497075906fe0d48dd7120906b6128825b18f9069e01481e482b703dc007811b0c2a0bd400280d102b6339c41c883d092e069c493860d0aee15e42b88c3d05ae02c469641a7892e16ec75a8927051e153c680415b85ea003c07b8615000a13546048adb105a1e94414883d104616ec4388c010f361b64084870681ef003c08d861505ea001407b8e591d4a13540d3815b11f5069e30a82f5000a39642f480d11bd2069c18f88e881ef003c30a82f501a206b40df8bb1106e1f3446180f6837f185417a800509aa06fc41687a5105220e43bf80f581ea2a1a0dfc1a91b6a0eac47d41ad801e046c2f4861505ea034467381a7063e20ca067c0cf0849046e007803b05ea18540688893116e1f0400284d5023620c41528e591b32185c57888dd11b6229c46b858b15c21d3c3a486d902121e546ea85630c3d046e01d895f0d5a248c35c86d3118103de2f4895f052e2104356878d0f361ae463b81bf053503462268004801f06b43ff80f702361f8c00787f9012714b42ee400f80761fcc3f787eb0f3a03443fb84550fea003c3fd83c30fc2055479f8f830fce06bc24187e4801f12e42c58a8d0f361e4c3cb89890d8627e437c829b1a9a1634060840f0ed6155434386ef0be634d40d98293001e2f242af80930656197a22acd8f1dfa1772068c03b0fe6125c30684550fea177429b85330fda1fec60480d10fca17d416587e688ab2f6c77e8d4e834f17a40d38458835b046c3f180f700761fcc22a85e90e1a1fd474681ac88b317a46dc80a10b6d115622c8db30ff503de3d887ff0f3a1fac3f7803b0fe610fc3fb842d0fea110c3f680f70fc20f0c3fd803b0fe610fc3fb87a917990f0e01d845507861f9c16a84d9035e1f923d8c03b0fe610fc3fb842d0fea1c363f787eb0f3a1c3474780c10f361b644c486c30831046e0eb82f5054e17840eb82f5054e046a2e0c5c10fcd046e01d87f302361fec5e187b10ff1046e0eb8b8300761fcc21687f5087e1fdc26c87e70972110c3f6880b0ffe262c5eb81550235202e2f48c7e900f34b454b89268fbb393455c47b1885a110c3fa8ca70fd91ea621684430fea32643f647a1803a006c28d475f8ace141a31ecbf51c6112fe42f85f5188d0bbe64d850680ef12fc31e80770d9e1b443628995123e0bba03bc03b00ee135425f863d0d211cf60978b728d230bec17c8dd500fa1c0a31ec4bf007620741d7825f10ad046e08d87e0825f04bc14d40c38bea0a6c62086a118961a4c31e82b5013a030a330c6b90d8a265455a86611eb61a4460086a18bea1a8225fcb67097d1ca635c8aba897f0be417d8c6b029a093c13080ab00ee135401d87d5119632fc1488f5b0cba190435686b3131219bc34887290d7224e43168299132a232c44e84bf0392060461f85f30d1912fe35c858b097e2fd2177c811007621c43ea889d0bea0a44147861d05660ad4056818305dd1c0e17d88710faa232c381470785f20bec6358261049e20b43d288250e072dcc2b185f50c3a2e9464242ef826a0bba2b1c2fb05f201f42b146f787be3942282c1570a0915562f88b7e894706a425145478aaa151a377cab51515151e2fb854688ab296c22a46dd80063df2360c39b1d891a2616a8e2286af0b341ab4681803a2fca070c17501c10cce1cc83328cef00cc0f5404d8abe3072008c011009916d613081510601164e7178856897f187c7c085f30536104425f40f581ea1e3215cc593104905a624085670bfd036e35682908077036c0b482b90075120e2bc8f0c807701dc01d853317b616d472c848307be0aec05587e10786064c16a80bd0fca17d40d78b8e85770aec14842b980ee036c01d81690a662f6c72c82b9143e1fb215cc3230fea29dc19c81af0fca15e413d8a230b9e0ec42c28d4082d3036c0b482b90b6b01dc01d85b5089a0a9452a8d99115916d63fc81070fd90ae603b803b0d020ae45ed8af10a5a0a943fc42b980ee00ec24183df0cee16d40c980bd0572293448782d50fc91a0647d87fb054a34ca33bc681089a0a946cc88c30f9a226440c80ab0ced1a061f5879d0fd61fbc3f08df10cef042438a89e88907239c24187f482d305a406d4373973e0a6a0b4c077007616d40b44235854a17820b4c4d50ff61e743f587ef02d202f41b982348cc7152c28146178a6e2be22dac2a5157d036e03b803b01b639643ff85b501b516de30b82908b6b01dc01d8e590fde1fac3ce85330b622f6c3fa83df0232287c3f6832319161b0222cc5e90aba2a1c3c0899518921e343ce87eb01e9056e2f4855d150e1e044ca8c490f1a1f3444c80f582121a0206dc0db120a00ec03b87fb089a0a946cc88fb00ee1fec22685e91136231c3e8811907be23a474686ad0f020a441f68b6a81b7036c05e803b00ee135407a87d9119e1ffc22682a502d2366447f40f58bea01dc26a855d0c021e043c686c5132a1b644c48b2905f20bec09882610522029c05582b502b6116407a86770d11120e2268efe820f112456c40db807601dc26a8107054a1ffc3ce87ef0bd2157406d8a86820f00ec03b81070fb2227c46787ff089a366447f8c0910b23da440f83738156042438a879b17ea175c2f885f30522) (ReplayFast.packedGroup 6 0x209c0d487e90a1a10ec3a181c103c5107620e834283c72624361869d052a0a7472281e2939b08f444249c595a22ac24dec3c9144d26e622184491c0d26de0d485dd136e21e4317888108761fa24dbc5dd089e1fa2317c339038218bc147414394ce1ea43148143057926b66748c16935314cc6cd434d95ea1acc49c86490352398c558834d0a1926965e18886933317ac2ab85fe932f0f542e949938a9e377a4c8c1f103e609ec0db45c18fca17043f04135856a04d430e498f84c2093c5b9498d954a33b45c9498b88e60be417d814d14d50c060aa830085bf0b7c0574987801e20024bfc55d1265255e159822f0c35254e216834292a310b41ff458386de0ddc2c14807940e27a20f0c25303c104ee0aa8479100e2b4a073c13b01cd253e0108d5e826f04dc14d44079aae101a3aec3a70eba165a3a2c7450e55250e4958b8a927f0b543448ec90c1524f666886e4923b1e3430349118a2a16e2469c57d1dcd2306589894f18bd22f64ab8a1488ab10b422a48a19b8e3b52447c8d9085a239243dc4c7172232040e1487792461b4c62f4875838a18d2439c6f50bda3642437c93b12d521962b48a0490c315a449a485f92860bea42ec1b31b9921162e484f29017319c54a857110a9201e5bc872c8f973bf421247b18aba2c023d4c06f14ce24723cdc9a905f51c1e673882a8a970f5439244658a963952214ca4b06c10ade53284c70c4a09044dc82b70e7a0bac383814508510ade2b684c7190229941bc848d08ca0adc30645e389263c2a23ac025168d0b36166860b0ae201aa089c4750225058624f86090326178c2b8879b06f205842628b9305d61684312479b893e18242f1857106f213144c386248ed7152c1bc473d827a0baa39dc03706c11c361bc84cd0c511c1e1e884c71db11c0e22485dd0bc214dc15346a18a62177a348c7430a1519e625881db1a8519c64a986008cc339542b988568cbf0f0c1d68a6a8c3f126c2be86088c2f15dc1bc46138bee25da2f9c44907a613ea2f1c577094e18222ddc54906f116de2fc86868adb15dc33c411188f204422b1c9e919d618da2aac3ad1251144655084e78a66175226cc6290c4e1324767448194e61da2237c4810ada181a207c3ad18ee103c4d744598ace0c9c287440f890210262b38606878712046c943ad8bda178a1b9c1f914f1066e1b9850d0336141a160c2c10c690eae4c48ad686e711bc63a43538a6a174a19ec1a5169d0cae280899e863f183471f88d085e33c244cf4297934e1832149c5370bb907a612f885283cf1cec63541e5835230544af41cb835e30a20dfc0a11365046638b88d48187139c66c835280ef0c84677400f8c2a0bd400787fd000a01dc08c80c3120606fc0d481e5035e20ec1e888570a6a288a0dfc00f121204643fe861505ea001403b844107d6135446587d5113a06fc35c899505362ca417880b9165d06fe0d081b30bd21ab4367878105220bec301810f037e02bc04dc09b0d0d070e2458f0481eb032407140c38232003c3fe861505ea001403b84410fae030c4cf81a9107600e40d7885701ea23f429781cd039609144bd82f90d9e1b4435c891f0f9503d600786150ffa01dc07a811905ea00140d78857038621c426a88cb0faa22746008bfd0f36098412786d902121c0a0e1c2f5000a110424b88cb0faa22742888e91103a153c08487431bbd030e08c800f0ffa185417a800500ee110446587d5113a06a40d781b30342215c07a84971d563e1c40e8e9110e204243cd8c011882070c35c86c50536030c35080bf189d070e35686cf03d103d600785b10ffa185417a800509aa232c3ea889d12123a7c07a4119801e1ff430a82f5000a01dc22087d70386125c08c81e70072267c14b8903100e27140b280d505250a5e007811903ae185417a87fd000a135414b8871051e3e0c3568923132a1b4c62086610d210a5e0e1800f00ee185417a87fd000a125c14786b3124624e4369890f10ae0b2c5364119801e1ff403b861505ea00140e184970882079c4cf883b052e240c1e88807138a339c050814b11fa149c08c89d6852f003c56d8be4852714d45508a3e83cf070c00780770c2a0bd43fe800503cb110475c41c3801e185417a87fd000a135446587d5113a24242f4828f0d621ab4491891f0d7226543698787037e0a6430d82fb150e05440a68473090e08c463c41bf8da21aec17c82fb053201f4114873c8237096c0f34077801e01dc7184119848a09442ea857910ad01de00788df00ee240c30a82f50ffa0014289811b023224240e181bf007214d41e88cb514460c7442b81af051e1acc49c850f0a9e19c20dfc615001e1ff446f80771206144c0e182f5000a22c41a28323037e29dc47581af10ae15e40f286ad052202ac309881c83cb1ae41b941c385ea001446f844b086a22c447581bf864629dc15d81af0156215c40e815b8af2184a08cc00f0236237c03b89030c2a0bd43fe800511961f5444e811907be23ac21a815b007214d432a8cb5066e0c7453b8195035e215c13d81ef037232c414c415b801e185417a87fd000a232c44e87d502320f7c475843507c60f842f488b1067a0c8c57386ad14ee155c2a08b568237003c07bcce71075003e007861505ea034411a800f023603dc30a82f5000a03440ad81bf107a20dc24b8bb1157e20e40f285bb10e2)) (q (ReplayFast.packedGroup 6 0x1b4442815f11fe0e2e16984190715057e1f8883703520a3c359893900da22140af885304fe0b3c3fc816b05460c520afc3f1192a20da09cc2c5081205bc0af82dd027110261878409062910662bb8e2488130a2416e43af85460eba201c29f05510fc647e806d12ca2212166c42f080501b647e82cd11b6050c41b81a900da206443b828e870f06a414789230da62c6a166c06d02473ce440c40778da2317a036c06d00ee236c3fc88fd0bbe1774152843b089e20dc473895f0d6a1acc103893907be22b441b81a90646048c15d406d80ee236c47e85b100da14c4166883682470fc41f9407789aa23f400789010ff2111c05880770bba23fc69684a50c123c5c2e28e0a80ef048c43685ef11fa050c41b8d73115a040c4618899035221044af807712761e343568a150d721b1423585d8824723f40918a5b11fe050c1abc83703520a3c49d85691f21050e56e87f8824723f42d888db0ff2050c52c88ff08ee048c4b688ad06ae20dc0368f1311ce0c8c1ef83f30c961e1c303854f0ad2175413d885286af23f446d87f912da0b3648d88ac82471fe447e812312da22b2091c8db06460ec446d800f1202050c52c88ff08ee1f3c1668b3f09621cb43148c8109d2299c0a583cf010e048c1bc42cd88ee137c59f872c824703f41ab812311fe028413ac47702bb2eac148414382860b2416688ff11b617cc429414389aa0b3413a88ff08ce236c0ae84a907221f3c0078901070e01840a143878ff2003c48088fd0f9e1ea428888370696246c429895d11590576007890111fa0b3413a88ff08ce1fe43e7846117160b9c53382e902ba01c41c386ad12461ae436987870532333417c8603045210221c3c7cf0522028409080871f2214444b7883684eb23fc23388c311321f342a786070f021e3435c86d91312333420c420f836a2d32106c5f50c3907fe3e7897283c32b044734197900e2f5209cc275061902ee4c68378810321f447340738c12153c285404b999a0202017c2b513061802003c8370692214c46188990f9a0a8c442896d04a2068c47d896f0ac21ab4359891f0d7219243528939161207840cb820d041e30ac1c38073000e08b401786510c9e196434f86310c8e012c0ff80f10176053409b81388be711dc1a5456d906e14dc67087f888131f3446185eb113217b44d7847b12461e1c2044555902215522adc1e3111111be2ad846f075a1bd2067c0d9019d0e661cc8334894711fc6b642a9862a0c340ba82dc830306041548adf09451536292859d1531128e41882a3075e229c4bc852511b60d147328ca70172235c21ec43b08490ebe29889d286a705d418a432f93f21a1c61a818285532b7c46e418195ba06020c1c3e707ca32ac70d875e83032374151894081eb0c3418a8f1f0482385a009c957002629e415a861b0a8a060c04c8bc48167255c009829b053229e430d809703022f1a01ac331087a00d405080f5065e338c29b82a915be02cc24c8173195a29242f984fb06f20ebc1a987d30fb634343d343af94820e0e001875a81670cc401a80f5065e338c29b82a915be02ca154ccdd1a4602841a482a701620fac154888b110e38e441342a987060a4435989230c9224e43c382a9120a20f447f81a906fd0aa62518839105a20a43bf85071bfa2dbc15443839006206c40f8777103220242ae8e84865f0cc401a80f5065d0d4e3148ca309da2eb2065c0cb196d0cbe465889d121202841a483eb05221acc49189390f0e1ff474f80b10c0e24ec283881d07060aa60d9832f0ef9070e28386b70e8503d601a80a1087a0f446b9887b01ea23f41a381c30a6a20ec0e08cef15ea06a418e86b306be192459b41c39ae60f4421e87d706ba0d9418e83fd19de13ec279883b0112132477440f59ae6308a01ac43d006a0f446b987d701ea070c5b08527011e08cc55584f909922a8403787fd055237620e1c0351ae621ec21e88fd068e339c3fe883b0072195207ac03501ea2e140e140f58fae0f4421e840109e60c7426284c919de3b7c41d859b15420d4a01ac0351726153421e8edf080900d6198803501ea15b421e84d51212222448187d7113a1f544658e9f0e061ff4083887105ce25ec1d78bad103a0424233891c820f17bc55b8ae30f021e3436286d9021232144c782fa81eb00d407a8107006a10f44b4883d19ce23fa4b4c4a30ed71dfc3d644a3894635c474d44a399ce221207ac88912063a7c251883a806b00d4583810715be1f8c67387f8806b0b94171843d0fae29044b483d309f2131c3fe803501e90cc621e84970662100a381c8570b52240a2b6cadd0e050cc62b68497124e10f41ff83310ed515b624b843d06ee0dbc2b689270c1a153c2c082cb1d6e26942628cad160a02cc0b280fe934b242c1a48ce31b463b2a2b6c43d124e15b42b883791a5a028421e849707a2249c2bc854f09e613141ff885b063a06bc5cb8294870f15ac10783870a151a766b3874e8bb717d430d41e38d3a209c0f18887054e26942ee85db01a126962928531110a21e40d4895f0d5a1acc4a386491272360a2edc69d104e078c44385db1d0e26dc4e6469d83c6104e4e487e883c7221c4a0869d0bc221e44d28885104e078c44087e9067206a4223844d10fe220c1ef832303b62fbc7bb84130dce3e6a34ec9a5110a209c4438531136d078e4d8887f0646) (ReplayFast.packedGroup 6 0x7c001802102471bc43ad411b8542179a05dc44d0eb502d623a87d6810315c43044053891a126c391400b93da383c6a04007800e221400587f9145e23f2005c7f9001623c422688fc806b0a7c16382a9061e0a0c16e4007800e23fc01a886d0bde230c3e68053106e257c0d489330d5a248c2ab86b90d8a1b4c6428c5117b20a6415981bb0359014e10788fd000e236c3fc88ff006a21b42f7800b11e2014c0408e59054a23ec5788ae311ce1dbc3c04081915a001c47f803510da17bc46188990f9a20dc4af81a90d5a1acc49186c50c921b4c3c38c8518a2046c2074053801623c43fc800711fe00d443685ef11b62cd440c816d14aa12a405a828f0cfe248c2338b0e806b1fe400588f100a600d472c88fc806b00d4003835711fd014e0f48053006b02ec17a8007006a0b6c40c88ff0ff2002c47888c311321f3c3e688fd001e113448082e914ce020447d804b106e29540a188ad11b6040624280ab15ae0c8c3224081801623c43fc81770f9e09bc1eb8081150a2d7431184c517020de205dc2f5000e00d416d87f9001623c43e780bb11fa003c2268e59120220dc0d484d91726189c4af81770502166c3598a8506f224e41ce84950f22236c5f688ac817723ec00388ff1032230c44c87cd009620dc00388ff11fa050c46d84850bb1012e4208c6b0f1a1b44239855316de247c0254035806a214c003886111fd00d601a81ff06de003c48082e9169a040451c408182ee2a4a01ac7f9001623c447e800f1202020456e8ce3006a14ec00588f10ff211343e780bb06f2166c64086270992299c13783d716b502ee2458aa5098a2112040c81911b602ac00388ff090a0572003c00b11e2020400388530596003c4808d1f13ce02ec7818f0c800f001c00588f1092e1fe4220800f06622332003c20901021fe400588f111b623f422685e103260a940038819106e22b456b81a3183102ee1bb898c810321b4040820905ea1fe400588f111fa003c22685e11202177415280070a761abc0b082d68103003c480800b11e2214c04081230aea15f405d4123801623c449388db010223ec42987f9118622643e688fd157e0a94304861f106e119c246849f04ba0de440c853f01562b5c3df86ad0d6a248c35c86c5040e1b4c14c8abb05ee06ec0a681511eb61974337869f0c5a07f41fc82b3056217e404e89af065236c2040c00f1202002c478885305ea056c2bc8819124e236c05588fd143e0adc45682bb11cd01b612085ae8097373c37a400b801620dc03688fb009633ec442404b810223f43fc804b0546048c50b81e10736102c0e5412380da23fc00580b48103002c04088ff00da02d2040c8fd0ff2020444282a303c2102c005804b00da0d4446d8e5d103205ac1698493094e0c3c18a83790466182c072812305150d4647e87f901022b7c4424081801620dc0368cfb11f500b62fa80b28017002c47e40138bea004a005c20f11b6020447f81d70ff2012c233806d11f622643e787cd054a078452a83df115a0bfc1dc832307e6323c38a87110c961b6449c872f0a1a36540a9800b0342214c48086310ca200b40388d47110a290458c420f8ff22b7447e40818096119c03688fb041e21b42f787f911fa0d44223844f0876236c04088ac86a3012c233820f10da28543c389c1117a17bc050806d11f6012c23389851b4a0fbc18e840511b5083e3fc820f14aa23f2107c8ad00da23ec107804b08ce214c2b286070f121bf43c389c10ff20d4467888da86a323f403688fb15be0d44442420f841e1fe426a800500da23ec02584670aba181c3c4878b0dfa1ccc47e8427095222b41dc85b90b0a318c26f442780da25fc47d420f8ff2109c107827705860a7c3e7821b04023c7c3e1818f0cee0b72213c5fb009601b426a839b00a612b42bf41cb824624040f084b900da23ec02584671296178446d844f07be2f844564123809601b426a89e50b76382a072c2d11c7d012e02587f8816b23ec2ae850a809723f405a804b0976236a025c8fd01ca23fc02582a303c2291c72e881881cb11dc03688fb009623f405a85d91032048c0e58c6f11ce1aec151816b087624bc07241cb85461f3c480842710a615940e58606884f05ac1678b271485048e23b806d11f625342b6860710da15947c8404b80da23ec46188990f9a221409188ff08ee057430189230d7a0a3c02586d1129a109c59f404b918622643e6804a8c071b4c3c38ccd0cbe0be22ecc0ab17562b5a091c8850c1a176416a81228bb3221403681e983d223ea2b6c4771429142e6d18836895306a42b6441984ba0c02204c039053e07d21f8c85d0de909d60978d54816b23f41f8827501690a3618a830f04fa0b7213ac3f111b60284146827511fd0a36204883707e2236c050806d11f610640f082a3110a09743068d2710320a3416a88528833102441b83f111b60f7c050860d08322214146885305aa206423c8b1688330fc446d80a105a60b4440c88531c3a068c51a4409854a078452a88ad07e2236c050840911fe295445683f111b60c8c0508c3713d1102603687b111f50fc647e80a100da23ec1f88885028620dc12e87f9182602c40aa881887e31fe456f88fc82bf0b1c306406d80da221447e815f115a0ebc3fc415f91fa0fc441b81a902be206414786b5040e01b44428acb0ff22b7c46d415f91fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac14a800b8d6a248c6f340038006002c3ad401f8e721454662400b8006014c3b4801f03261f5c01085370e4e0ee4011806700ca017c012843b088e1d4c4e38c9906720c8c1ef800b0e95009600f82350fad008600f80030041008e00f80030fae0d44010c1f10eb5007e001875b00061f5c02980b515be270c010872708861cd4011805f004a007c26c8d7313c208dc0d4835f06fe0c746024021800602d401087530e6a1f5c01280b713c2056c00180b50fae003c091415b8e96329c25441238396270a05dc5ef192d02de00180b7138602d40e587d6816f000c0298769077202d439a800f04ba02dc3a58d2f0b0a2322010c7d7004a00842168424816f000c02987690fae007c010814b02aa1d443ad844714a102d602987d70046017c012801f00061d6c05b8727089e0cd405a40b780be019c03289c700061d6c3eb80b70546014c00289c30e6a00940ad87530176278409184a881771ed43de825d17de1aec34b8915017635ac58480a7034d056e3eb8025004210f205bc0030eb6017c0338065138e02dc393800312361cd2091cbef0e8e11b205dce9313d102de3eb8023089e0cd405b40b5816a27ba05bc0530fae008c02f8025003e179405ac35f0a6208da029c7d7000602ec3eb800300a60adc05b40538fae007c00180210246000c39a87d7004a007c029872702b6278405a833109b227ba0adc3d102b502d600189c315b61cd2029c0031386144c4f0825d0692008c02f83db001e1d2c05a8753194e078439184c509e613e42338053029626ac3b345138006270c007874b016a1d4c3eb8ca708e9064e0c987d280db144c03640079e5a001a29ec54d000d024e04980068a77144c33d4539951e001a297cad9000d14b628986628a57366400341cd839a001a294ca9d000d149e5e180068a4b3c9400345239b7e001a28fced3000d142e45280068a073a9400344ff8a26279227ec5131a9108f611e800689b3348c00344d3933a001a25dcd33000d12b66e180068953369c00344759762001a213cbd3000d103e5b08006839f073c00343418682001a1e3c59f000d0e762d38006872f168c00343838b32001a1b6c4ff000d0d5e294800686a314b400343478a5e001a1a2c5130a790cc629580068653149c003418f8a26063a16dc5130b55075628981d48503148c003420f8b3a001a0ffc51f000d07a6289850283c313f400341d38a260d1a0dbc51303a5058628985388287144c1a2413b8a4a001a011c0230fae000c05d802302760e4c1cd80030286270c27d81b70eaa02dc0b087a6836f04ec0d6c39707360ffa0b0c0230006003c3a580b50f8e05843dc83df0f3e05b451e87508287050c0114161804604ec1c983970fae009400f844906bd008e3cf800300461e9c0b08755035a246c3dc41ad82760e4c1cb87d7004a007c227835e82c3008c3d380030ed204ec1c983970736153c3eb801f088e2544200876d01621ee43a88161138600140d687d307720974664841882c32b7c3eb402382760e4c1cb87d7163a1ee40c987d306e20dbc0338025004605840f481610fae064c152837106de019c10782db0501058600187d703260a941b8836f00ce270c0f8800f0a5a07fc3a5413b86e20dbc3eb80670006058409d87a703c206dc4e1800f0e961e7c15281f10a5a07fe2d581ff0bc107c66cd87d6836f04ec3d387d706521ee429b8023003e1f5c15081f304ee07c400181b6865307841b78065065213443e3813b0f4e1f5c15080030ed205841b8806706620b6c2d5862486631f4c3eb8067004a008c3ef85ad19320cc20f4c5ad03d20cc66b087ce86531f5c3cf843b041d0b6e69987d683c304ec3d387d70006078415bcadd0eb50a2e15085e083c31f5c00180bb016f1f5c00f80210f3e0a94074894f02da02da09dc1610fae007c00181e11386003c3a5813b0f3e113c14580b5078e1db418e8cee85171f5c3cf844f06e2019c02f8025003e0084505852b0b5610941b7828a827705843e987b9027638e43ed413b800607844e181610fa60dc430484a700a612843a887690eaa06a409d428b8006270c0078e0b0e9507863eb81e10f3e083c227843b0f721f5c010801f0de20dbc03284d10f8e000c3b48adf0eaa0a8c0b087d30c520b843d7828b0fb6347c712830514010a2e1ef84770bde0db2140c5ab03ff10ec70541e182c21f4c1b787d7000607840ff87cf0a561ee43ad87d70fbe019400f800300421bc43b484d307722a043e384b9041e111c3aa83231cfe0f7c6f587ab08ce11dc55e87da841f28bc3eb41ff81a61f7a0f4c7df0fae0194012801f00060084378876909a632643dd87c683c3019c0b083710b5a00940118523000e1f7c06987d282c31f5c02f806700ca05844e381ad0fbe003c3d9800303972b7c3ad4161835a1f7c00787b30fae000c0b087cf17860a8c3ad41618fae06b43ef800f0f66144c0f087b902c202843cf82a3039505860b0834d0f4d07861b885311379072e3ef800f0f6605843d381c10fae000c00f80210de2253c3b4843b0f8e0ce46bd8f50835b1f5c00181ad0f720f240ad844f0eb506b601287d70326369c00387a7000606b43eb802500420e0c2238425194e1f1a0d6c91b0ea9064e3eb8023003e000c299879f054a26420b0c7d70a66008c00f82a1137d056e3eb8025003e14c41b241438fae) (ReplayFast.packedGroup 6 0xf5e1eb8004892f13bc00243d387a600121e8c3d1000912562768004890313240024451898a0012226c4c700090f2e1e58004889312540024441893a001221fc49b000910ce24c800482db05b4002417182e200121d4c49f00090e9e2758004874b110400243a3892e00121d0c44d00090db62198004855310fc002417382e6001213cc383154d09ae163828508050406080836d0e3d043e2248004820304041d383a3074209ac46587ef021e20b415281010a6617941d283a30742111c21d844d116e22ec002847707be1c6a135c8c70aba1d82080c8cb021e20b40808a550fdd040608088b711460e9c1d183a106463502087c3a707461472080c8cb119e0e9c1d183a10202001421f84970c12153c4d68761105a36cc4634101821e0404395410f919e043c08086ac821f0e941d084df18ae09ac407810f052109ae4b58eb7109104a6142861c8203251c1d183a70a2d03d626c89530bb9012e71c890c80770b0c15440058752040441a803b1156050c47a81a91cca02e4317800507d623944478424807723d401d88f31ae6001201dc101106a38e401d4005820220d4327803b117e225c3e4800511e603d443581291106012c228412981ea21ac09488f90c9e0b0c1708480825304a446c803b020220d424280ab16d62fac3c6412981ea19ec43540f5807617bc00288f302023b02002c8f502521fdc080883519ce193c104813b000a09fc64882a3075e03d2002c1010b560012094c8d90fee2b5c47a8101106a06a435989390d5a1ae42868101106a0c8c4558ab90b59041e13c826b00cd040632c88ab020e220c47a82a10252205c01d85a711ca26c408088d88b4f23d401d8107110604a440b805f0b4e236232cc8f5020e220c1508129102e00ec29b89d10bca236421b865e87570a8418a41298fee193c0838883059e040c13b803b14263804228886b0bde04a40508769052206d435689230d8a1e1c1598ba3124104a601d85ef0c9e0b3c10488970f9204a4027819311f202cc233812501da050401782b500ce153c364823912462a8c10d40b38bde285445e86b10f021ae43628995016504a62f781290242119c5ca4107820e196447a881707561fdc01d867711e622fc44b87c9088e157449981b3034219fc084878c8cff00ec2ae88bf112e1f242a9847316de181c494846701460a44359893919fe36921d5c03b11b219fc34b881700ca0eac3c646978cb2041a33fc03b1ec619de33b88f48cf7196440b467793521fda083c7f711ea0a944a0886b007622fc44b87c9020e23ca096c5ef156e00bc338812d131d041e2ae81068cdb14d46fc466b85220a3c331c0a310b9197e02f88e48cb33d54327465582ea19b215bc2b7061a05d40c9464f90a2218401d461f9c86142230ec29f163d186e1918ace8c0706945ea45e782c602da2f1c20f0c4917661ab82808b7700cc074456396460a6227fc20f06ae0cf201dc03b11e90cf631386250b9e3c1c0a481cb04660baa15ec06f0579079616384028077079446c88f709fe00ec47c87f7067a16ec40b80ab0ac620d43fb81a91a0e1ab435986b912722ae42d68bed1155158e1528a55158212ec45588e5067227a42b18d770e1516ee42882d50d1218342f1860a867b079446c84ff0fee0cf441a82a5128216a4479433d92d606bc01d88f90d6624e432481d70fee0cf42d588f317aa22ac2d6c44f0a5d16ae23a8e8709510dfe0d1896f0d360dfa27fc1e511b223dc44185ad11f21fdc15185e11582113c47288ab07be13fc42882a30bc2113c4558323035e16ac233860d0c120b4c2a788170a0e02ac50744ff85a2279c072860d1a3e0de419184ff16aa168c41a45ad910623643fb82a3158223942d68a311156183416882d310a2205c2d7c1af015628d44f445ad85462b0447283df08ce16ac42882d1055202f42fa85ad1156113c1d78a550a5e23cc41a8dab14fd16b623385ab10a20a8c16882a9017a2b0447283df06460fcc5de870a8b570a8c56088e507be06bc2d58f77115516ae22783af14aa14bc4798ca91069169e56f87f68b470a8425d41e591ee07943fb429785a2039414b41e595be111c56e8883106a079442882510346308447984751c7625aa0f2cadd106a111c0f288f30b3f339c23a41e592963adc40b85a311562b7c441859f017a082456e88350f92225c45f825d12be06a40f286ad0d66248c014802b0d721b1449c86d305322aec61582f703763d6c0a686350cba03c434f81fd0561168e152883519ce13622cfc209118a12842488f0b1e19167615287fa8b330ce459d8e1113fd0a2e14584470ff515fe21687cb1b8115be68a82948a9b20e44af854d0d59159636d856e8a9b336c41c42a9851a0aa40b181f084070a0c5a1407b840603ec03d403583021fea001c00300690a36001828c8273000c09c44038006100a154c003055103d600180f48a53000c3d445118006144228ac0031d4d144e0018528887b000c78f40c580060312136c00304d90f7600189fc85bb000c70a42b7800639d2137c0031c4108de0018db6846b000c55041f180061a9a047c003011d072e0018a668327000c520415b800609ba091c0030cd502de0018a9a816b000c1ee406f80060b72033c00300dd0196242860680bf02ac2428e5a80a7157446e40258a6a0f5439d40238b420b8c3154021890a)) (q (ReplayFast.packedGroup 6 0xce419186cb0431186619183270db5165e15485e0896b0c3c18a82e507b9122638b83e512ee115c46a43c5878a12247974157896a18620a7c14f02ae1972234c46907e512de1f183e10de90a263d0851b0a2e08c45f385970eba1d5c25b869e8417166c1448c80836317d415a83730ee9067e19183fb0e2a1c44326893917da27fc0d8819f0ad6082c3ba8114908f16a446e484395823e52411c8890b52078a402c1b905391f3e0f08d210c15000e3e780028c3b073c30e4697928e16322f6cc870535101e4fc82910142101a144c6270292131a04bc0af012e0a6a04ac17505120252016c02d051d15561e185530aa917ae2f585ed0d2d1da6011876909891f962508608847b07046b7894916d903d609d80f504791e660e887ba8e7721ec447884f10ae211c3f2843b0bba21dc42688831086216c3cc8823112e1824442880515ae248c36984190e762152442c7e50f32208c4428846912f1f943cc81d11045223e3f287991046211c43b884d07be29a45af8805110b129c2498e5719ce0782441c877109a1f9442b8ac3109e0f7c5188799104621ec7d083f3146e1c5243dc8470fca1e64411846714d121ce0ed8637096218942c28d410a2e135c6c2485b8fca211c3cc882319ce074430481e1091a10fc72b4859874228ba423c7e5108e21cc42c484790ae1f9443d844f0876213c42c8877109a0e8423b8e8710aa1e64411885b07be211c7d08d8508d9216e3f2879910ae12a442d800f108621f6151852690f7215442b8877109a1f943cc85dd0a623e8475a8a7690ef1f9442b844710ee215423a879919ce208a43bc7e50f32208c43b885910f6210c75a81d10c1237dc2508e571c92078243dcadf10ad21de3f288738f3238e4411479990ae0a9425d8a55108e2b744268fa1054a250456085e110aa213c1d0886906720f7c1dc88590f321b2e5128c0c8cd3043c29741fb8b2207ec33486cb14f121b6215841e90d706bc4ee48538aae159c1f848518d6624e4283473f8e7e24822c1caaf0b051d7e29a875e909309ec336475f8072112c3af4845806605dc07442ef8aba17bc1774013851e004c14848378462165a41ac9bb12b622c2416c039089603a240cc8dd1026238440bc55d08fe181a407c45f098d201e565881e8ff302ac0cb4385870a0e041a747f7874a10cc659473d82ee0594033419d851e33340ce863504aa0be238fc4350e3e189427d873d09850b5e10482d68fdf1894314873d8396090439e47df82ee1f6e1e980048faf0f4c24e425584aa091c31d47d3827a019a03ec9230da61ab435c829b0532030417c82fb045201f413345cd88962e1a0acc3d10b9901fe03f815909c51f3e138843c80ff01fc27147cd80721114075407f80fe137a3e5c17906250a3619889ea84330f7c19c879883ff0c9c37a408585860a3413b8b1900de0214044821903d607d40c781fe83330c8c0cc47c9892638ca3e3c47f134225c23dec0a30d7916ce1d885b31ab111be29a83d106cd0b06160846e81c7051c07147bb874618221b2c365071e0d8a3dcc44d06da107a3dac46709891ece22885e28f63123421f8c688f5f14d453a47ab8466328a3d4c535050a2d2a3d3c5770f3f10fc304477d8a6e043c2f2477787ba0c4a3bac0f101e61bd2392c27b0e49088e10785228437088c10d8085047304f411c476d82b617423b4c16702f6019a3afc3d106c91d6e1eb80048eab26d44ea47538b621d460c087f28e9716144b1820e8e77339c09d47278bde2562391c173091e131211cc23900cd1c7e22686288e37120431182350ba51c0e1d085e48d6311fc358443185860a34186817b00dd0f1e21f837886bb12741e58cae866b0f44194843106820f1c1ae849d072a0cd21e3c17b02ce0f1a102c2050aea086a073c2cd01cd1c0622883788c5f1fb431787f48203040443943f182020fc2096c1010259060e08081828aab04042aa446f820211ba37dc10118710cbe080832e8def04044c5419b8202066a37ac101125104260808108834f04040d3405982020162133c10104cd096608082588de304047d3415982020562377c1011eb51b6e08086f684c7040413142278202089a35ec1011c351ade0808bfe8d5f040462145438202150a353c101195506ae08081aa8d4b04044d7436b82020daa31cc1010c711a7e08087008d37040437d46418202190232ec1010cb90176080805c8c8f0404323469782021bd231dc1010c7519fe08087748cf704043be467782021bba32fc3cb09390c26184849c8cb30f4c1af4655889a10d420f464f85ca1204315435d868210c41ae45a78892127228ec3d7032513ee2618091093d13e62268c8089ef10fc27844f586da1782279c3a10bc113c6246837889df10fc246800689db113431244eb8746183209fc49f093a04fc0bd83c780ce02dc1e385d289b3112c0bc849c805f17bc01744d58bea255a09ac5f5026913462b08cf0825314d409444c9853e1952101c175040505f626a817c8957135425543d989aa0f62263c4d509a1001627c8004898b13dc00244c389ea001224fc4f30009127627d800482ef05dc002417b82f600120b2c1650009059e0b380048937130c002448f891e0012246c48d0009122e245800482f305e4002442b8856001221ac435000910c621880048897112c002449989e200121e6c3cd0009) (ReplayFast.packedGroup 6 0x62c39d422184421cea10ec21d0e75087e10f873a80a3014439d45738afa1cea16cc20905b1150e2b9873a896f15ec39d43fb8af21cea10bc2170e750b2e165873a836b06d439d427b84f61cea13ec27d0e750b3e167873a85930b2439d43db806a240a01dc03b0e750e0621a84c285b7090416d40358ff600d456e88dc85170c8c23b82ff10c6322c4298a7685130ce41ef847706460fcc38587110c961c5c4a386eb12721e1c31b8a7b069e27fc4cc8381051100d613680350a861fec2ce84bb14aa2b042f088af11d20e841ef832308ee09be1f988830e1509b601a85430ff61674482894b0976295456088dd115e23a41ef87830646153c44186090e16392a01ac2f505161fec01a82711035050624283fb0e2a262425b8294806b1fec0c08035058a21c41698905059e1cec3fd8a55115e17bc2b481af0646187c43583ed1ce500d63fd80350b3a05041374237814e18ca0a0c237120e05ac17a859d04da346c6e28a5510e209dc1ee89db115e05040a48b6301420b4473889050b462b0c4748339097233d468142d187420014261839107b509c644387e712060a8c13882d11c3a23a4565843b115e179429b854d06610b46055870b0e2a1c5c4c48ac311d212e41688af510710b4656188e914aa168c31b88ae84e309c43f38903054638745658835115e179429b854d051909c64838903054602ac44d87d10e2a262457a883904e20a540d7873b05a200ec48284b710e1205e2b480208fcf216448144b78c961e1c38581a1036617bc4f189770aae159c25b47d38d5a1ae43d3c8ad05310a2e14587508d9b389c5b64201853e01a40b180c483cb080439d400380060792355c1a103662f1234dc1eb03da00e40b0423184620a6233ac3190a35186e1f0862d0cea1a6a2e2c43d0625017602e86aa8adf0ee412e815508321b5436b86fd0e663c0459c85850a9e189430484b11d6514ee6a384d1999a0be4127863a867f0cfc0d7873a84f3126c26141c382361ff20cbc4c309f61fba08dc1970fd2003c400811b0e76070c13c86090aea15f41bc84510c52189426184fb04821f4a13cc1970386178423383a907461f843f98df105221ad41038b1707f60f7c19187f50fda136c15341c385521fcc1b687f507be043c3f6832302361cec13c86090c1a153c16a87e11be2070a13cc46707522d1458b411b823616a43fd41a38f721fd20cfcd0909a1065e0d188570346067c154836d0fea043c3f6811b0ff61fcc30682d3035e1f846f881968347067c15487f3021e1fb4191836d0fea0f7c08d87fb08ce0fcc3ae8d9c833f067c306811b0ff60ea41d184f70fc2039439d8df119a9067e2f082d10e76046c3fd82a118421f8a08dc5c51002003c3f4819f03460b4c3f087fd04f2046c15087e30b3e1fb41b682a90fea1fcc6f882ba82371714400800f0fd2067c0d187fd04f21fb416387e70bea0b4c3f0811b06da0aa43fa87f31be2186a08dc52702360c2667387e284f30f4408783090d99068e306819f8ffa067c27b857107460ea43f085c51002003c3f48a2d0e7637c413c81a30fc61444299828500d214ea0d1c1a30add09e609d82788cc72d0435d419f87a21fb427b85710a7e0e8c3f983a90fc2119c2e28801001e1fa43ce87eb142e03943f3873b1be2067a2e2c5c50cc613dc554849519011e0e4ff867991061ce2331c6090b62198a2e2c6790c1215dc2b885c506f211443124679874613dc3f984f90fea1e0c3f687fd0a6604ec64087e3067219e23c1c5310ff91c6e27b86088cc71fec27fc57904921cea1c9c5f70ee9001e26985e306ae1c6c22884ff0726001a216c7a706f1107e226862a882315743fd85690e76153c13d84e70ff9040623f81550f0613a42b385570e6e1cb44c4894d126e0a3c331810085fb12c4007880102aa317c42f86cf082218942f189471939046623f82f50fc6205c3fd87fd001e107c400842d0fea03d408c82fd0ace0ecc3c1411988fe055408c481784ba0ee42ae8aea85fb11fc0aa846d0f3a1fac3a787470db225344cc84b304960bf208cc9a309c6175c08c872a883f107c3f4479b82121e3220fc47f02aa1fac62f879b0d9e1b4436b84b1128e2534399860709d20e0440b87fb149e1fb423a8e1f0286266420f8e0d0511170e35c86c5053208b4158422b8b8608ac2dc471f87a2225a161c44d0e3d09fe13f82c3062122fe26c845f0009145628a873a8a87241c00781e281670a3c059846b0a8513661e884d891770e0c72a476f8ede23aa45cc48d087e39523dac7b50c09150e49187870d5a1b1435c85e9142a248414d847b0a8522de72e87e086b30f4422584510ba63954047839b09390c1e254820f0d42293c2d6862706b2174c18382a6915b070428948ab869220d43fa48a5987630ba046c5d31cfa0f6445c8063011a075651f81d49147228c4b287fa914731bc3fa82a1139e21a43f648999dfa370244bc73d0009223e35e850c910b24f45d045ff88ee17fa441c3390e2e251c669863690f7157459c487784fe1cea439c3df06460ce4439485b894227c242bca2b0e752156161873a828f01840b181471be9213e2a78561109b3c3439d44b59baa1a5c36742338b42174c119862684e30a7c25a843d05c609c418642dd801e261c2d6890a846f0a8411b82dc8ebb153c2b087578c161b2e168873a8cbb))) (q (q (ReplayFast.packedGroup 6 0x1ffc23b82ff0fd61e7443885ef0ada22f43c0878d0f1602b436286d913121ccc147819d04f6046427383b109d2089c17c411b82b6043c07a87ff000e1fcc23b84b1099e046c11a88710ada1e2c39984df076204ac273415b81ea1fcc3f581010b62001c08787ff00d61fb414487f48237046c2cd812b0996133c1bc8529079e1442095c10f01ea1fcc00387ff00d604643f6411b811a043c07a87ff000e1fcc03587ed0a660cf408cc54f10c504060468007021e03d43ff820f02760cf425685e30a9e12c408082350fe6174c23b83b11aba181a080c5e3027601ac254841d0bb903d6035808d0202397c1a18119041e04ec07a84d282330404438808d0b62078c08780071cbe0fac035879d0fda1fac3ff87f511820c240eb83390bde218403e828f052206cc0d080af1efe0f9c2c34101821e001c72f837702021ffc5e6886101f607a2080c06b0fda001c72f87f50b6202340f187e102aa043c3ff87eb0f3a04041d883bb02320bf420887c6821f043c05e84830256046c1248df6823704ac0ad86170235056e09580071cbe082a095c06b0fda043c05e8483035e33cc3f9411b9bee1f941bc410f800e043c72f8377023503d625680f50502073c175411b934e13fc304410f855e1fcc03587ed0dd2023403587ed000e14cc0cc83fb119215f430482d5072212ac4a183d880d7001c6b9896d021e04ac5f883770fea1fcc72e87e100d6182419f854f1265043e08783c907aa02f40e5811a825735cc4b687ff0bde001c5278437115622443f9411b970a189c31483790b421334033410f92da35cc08d87ff021e068c003410f821e056c2a184b70256072c3868528825725b443886a10236056c25b85430a9e35cc08785310ffe0de42f78453124208cc3c0878d00ce1b14623898902560a3c148895f034237c426e87f3046e0ad20adc6a10e4a02344b682a6823714c404685df0bba113c08d857d054d046e08785310466019c2ee844f0bbe2fc44558aa91ae6001c08d86090fe601ac45b411b895a16c404681e30a9e15dc1bc8453099a18a41748871177213743f587f307be06bc4b587a3171e1ab435985f70d7224e414d82990a1e02fc0e281fe821f14c40308a4f021e046c0ad83890a9e0c1c20784fd06c20c740d78d090a1d0c1e52783890a6235cc0878287060e13f470143898a62046c0878a4f1ae6147c27e842882b7056c1fd85d4823735cc527844f021e10dc45580610a62001c1c4815b081e175427e854f06c20c7408d4389800e35cc527844f0ffe068e2f987f282371ffc3f9847707be1c4c1f9410f949e113c04686a1006e0a9a003c10f0236023400381d7054e0e8423a8ce7000f046c003882b054a1fb2003c0070236068c1c482a5074220c42ee83c5170a189c31485010b42114439e85a718790f161e285010a4a189400285a10e7914962288623187a11240d6849d011e1742280c5c9079618942288c3c878b140439a43898fe61f8c1548db2800f023423a83a1000e1f8a0d1c11b02860e240d182a50f7220ca1c4c5b10b8a06cc19183390336220c3c183890dca29ec1e2834e89bb1e7415287a48237046c2f044d783521a7457443af83520ada08dc5270b2e0e841b687eb0f3a1fb408d87f50fe61ffc01481f392821f8a087c10f149d02360f9808d12ce14c42ef83af011a0a843f1408d8e96189c1728193016e135c04683d70ba614cc09d81f30e0d0236313819305ca02dc26b81f309ba20ac1508533011a149a26ec62703260b9405b81d719ce137429244d78a62265a15bcbed0e821bb439c871706460ce472383df0c6e0e841a784d71eed07ce1a481f306860adc0eb853d194e1fd40f982b706920d0c0eb853d0cf2329c1a680a11cca02e40d48adf0ea6271441cc0ab004e294c40a4679869207cc1a182b703ae14f41518ca70fe907ce4b284dc83ab07540f946199596260456b42b792ca0d241a1853d10661f8c56f82b70ea621dc0d785c58cf22fb215bc83306920d0c29e8adf054617143a982b70bc20e8430c883d05a6066c23c880289bb2b0c26e473b8156050226ec4dd1cbe1ba43a945c59bfe0a8c2e24619832614946738619075e1f8a30cc82b105220cc0c985250b621f8c14481808a4b14f4292834286ef0ddc105458387b620e2236c3fd145102961f180a507e90cb6623870b18e109be196861883b715d41bc419b87be0c8c1374029864607042368339109635e43a3888503b6159c7bf892d13f200a40cd4297852e1cea13fc27f0e75082610485828f9f08243e7484990921cea11dc23b0e751db63b6873a919f354c39d443188621cea392c7250e750816102873a810b021439d448389061cea111c2230e75086e10d873a80f701ec39d4107820e1cea0e6c1cd0e750396072873a918b231439d45238a461cea466ca2d0e750c7e18f873a9197234c39d48c993ce1cea463c93f0e75230e748873a8d131a2439d46dd8dba1cea456cf870e75225e75b873a81f703ec39d488799fa1cea321c6430e7521ae539873a90a72c6439d47e7974e1cea3e1c7c30e7507c60f8873a8dd72fa439d4633965a1cea0adc15b0e7516765ae873a8b03298c39d457d94461cea2bdc20913ed013e027873a842b085439d421384261cea2bac5750e750846108873a8af308242c042d585aa1cea13bc2770e75015e10480568317) (ReplayFast.packedGroup 6 0x2b7c446419d9216034456e88e2828f1b4c3c38b6f0ded04ae06888e31216165c095883f054a2002095c0d111c604ac48582a90bba24343dd8007120e051c41f85371d7616a444341478f322432068c90b100203441d081470bc20a9448d883e83370b3c0364147916a0344400890b14aa19a4673883e825704ac48540d19002242c003890701a2051c45a8e3914aa20fa0a3c0d11216001c434890681a32004485890d03362234068890b000e241c2f082a5107e0974693806d028e0dfc0ce82dd11690676485800708fa241a0cdc90b000e241c1518a31158222d447783b903363974036419b87be242c169860d08ce0c8c10c8b55097620fa0ccc32310a100f6150803c8303123413c40fb81f601b20b9c1a110ba18fc318863b0dc61a3c2f6891505321adc19d8c6d0391057601c857a82b700e429a857a828f0b54306860b0aea1f220a2c43300d905062eb8a830521012e0368897009504ee3fb806c8257001c75441218352001c5648906823705cc0364119887e233a087c51500db01b440e41018462158a07ac535132d02b61d2829f0b7501f61eb876c80db03d42f0806d101a113c3f0406d800e03d42ef806d00fa0d24605407d81ea01b440180071036177c03e8331102620345f786d1015a31ac40440ad815a207c07a85df0662203403e8813064617840368803000e206c3f08ac1074220541ef89f50d962d5203ec07d01eb1f841518809000e206c0368cfb1005033e120873c815b01b440180071c72206a036c06d054a1f82036c06d0975023642e863a80db01b403ec94b0fc101b603687e1102601f4339880c80fb001c40d83b910d2207c560865d102901b627987e0807b09dc21840298966350c20a8c870d010026215848b195d001e2d880070012200400781e300520a8403587e2805300a427a80090b6201b40f1802913621d443f5879d011a01f42f480ad12ca06ac3f140298a4e01f400487f5011a00a405689410fc6070401e8e8e8053002401485970fe500a600489410fc61fd404680ad0a4e1fac3ce8028817b050443840ad8d4200243f6408d811a00240e180090ffd02464ff8bed0a9e06540d7821a811b023400481f2811b16c403681e300121ffc1c58527119a1f840d286a10fda021c3f989b10c5d021e5f68741040e2b2a03ec009000e2002036c007130e00264d4896d001101ae3e9895e8013001c2d8806b00da0a8c03e808710e2024400488b3011a20f448681810e32149a004c2a30b62002443b831502d602b2048c08710e201f4036806b0b62024400482cf015902be191873a815b06042b6878d0f0e2624325895f10562b2c40140918b6222cc046883d194e21f2004c5690bde077c00388b50ee60022043c07d00da0a8c03580070b6204e401d80870ea2024441f890d0352205c4104091835e024441e8817100502464af86b5040e077c40388b2810f2b7c036407d80da2b7c2d8806d0ea22b0c151852700d6001c03e8087116a22a41ef8091017a04e472e880c812317d43ee408783520a8c1d78e65069a271405c80a1107101f61518833107e20ac25c8339056e343c0d78803059e1392036c0070b62078c00788b5107e01b448d88e280db003c00388b5088e01b423a406b800e16c41d0806b03c6003c41f84750b62078c003800f116a01b60a1836880d70e8400382a302f2179409d806b0f960c5456f807d07ae2dc4002849d02720b1c22f8925095e01b45c0407d85460e842f2806b0f9605e403e8df51586032203ec061028a37d2035c179016e172c0a3800480132b7c3a94007801201ac00380ad00fa021c415832314ee06bc46482d50c32200a043cce70122021a056c08700d602bc06780ad106a167c41540ad819e002400385b1010e02bc04680f50123024405640f588ee0c8c59f874701ea040433a40f588ee0c8c59f87470f420a2a067c5b1000e021c057808d001201ac2998f1311521f1444a828a815f01f4035840b068602b40048007015e11dc0cd8706815f22cc439883c815b021c29382a509510236476843b073d01f64d480868013021c056844708ea2b740358707015a0024043807d088e167a03ec06b010e111c23a814312962b7441980cf136500260568087088e11d456e806b000e102c19c837700122ba43a787470e9a26244fc894d0dfe30d4595808d10521e9403e8da912d602fc07a828f052220f40d0885d0cfe19ec057408d810e111c23a84d70013001c2058377010e111c23a8009038201f603e81af0ab221ba03ec08715ba111c03580f5107a155c7588c768013021c223806b0b6202340f18009035206bc03e81bf052101f600d807c81eb0fec75d87e5187900260438add088e11d408081c50672001c2d88615001203d41f380bf082e359c3904101838220a207ac01b067218d407a87590a121ce44a3810080130c9461a8c0f0e86002450640f580360ce431a80f50eb22cac38e86f9020320dc28b40f58dea1af46038384815b021c4d48831010e339c2d540919d0e11d2043c0f50fe6021c3f1806b12361fb2043c06b0202050c003810f01ea1ffc3f6879d0fd61fcc23b82ff02b6046c640812b0c520ba40e5823502ba02846f880ad0fc2021c08c84e6810f0f3c048808706f203f475f812101720b2414d86bb123e2534160412b81ea16c404681e30fe6043c03587ed000e)) (q (ReplayFast.packedGroup 6 0x9744af86ad0d661ae4324829b122a0a6458480bf034d00be46f800711ba003c02587f3077200bc4708627118e189403684b1029205542b78831054a12ec08385e115823db44078d5506721834304872b0186085c4a380271bca2ba2017c8df000e23741dc88df000e23742fd805311261f044998d870366068412781fd1e9621c42f78921005e19c43c6814f131218c404c829083fb237444987c100da1e6c40c41dd91be001c46e88e100a60ee42dc899b0ec617bc4a688711e9620620e5c5ef188d06f66678600832f11340254193850a07e20c3ce1d159620d20b6c04b12061ecc78e407b80f6267a0b4c90300c2012c1eb876d0baa0d141074139890a3c82096c2f904961a92092c663053103de03682cf024902ce0d486b100da1f5444e80b31739036e249806c805b00b414840d985421dda023c5fb0faa2274444808f12063a7c05e887104be011a05ec9210f3604b2023c889011e240c2fd8e9f0faa2274023878d1f1201b40a3867b124619aa023c7d5113a0424790404185660ad40fe80f303b9008e0c3828e802b001c047887707a222c402b89090046012c2f487d5113a125c189827f0fce21c403687fd053e20ec0d4895f0d5a1acc35c86c505360a6455d8a79056a04cc04e81bb034e2f1407980a9064a005402080470d49008e04780070c9e02f41e583d700ce064c0118451170a395205ec08f0c9e02dc2e8854f017a0b8443880d901b624d425b40db800e092433040d9800e015c48484510e461da4036846709161c9c05588de817b023c32780b70ba2153c003862b08a202f472a89350b3902f6003808f0c9e02dc2e880571212218425b408f800e086402580bd014a036427c8435089a39541e58005093e1cf41cd85a10ba2023c20f40d981ee074c05e800701b639541e5837b11d6029402b89090432012c3ea889d19ce20ec3af88b10672218413d84b70ba2161428b85a10e9e1d1c39e8989051e1b0c4fc8c35129a03640e28915053602fc42e86770bd601c419780670aae12043da40f7817a001c06d8e550796029444482190096083c07b86ad0d661ae432489390bc6134c09c832906b2147a09cc2990372001c4758915113a22c41a185d9107630d47ac86f081ef001c4af896b107612dc11140db800e0caa06cc96115d102f600380bd0ffa0f44003821900961ecc228844b0e3e1ebc07b40bd800e086402584510102237c24580a5074a065a052c0070ff9020600388b10646020435686e501b602843fe80ab00da05b424780a511d602f426283b101b208640258e090f650366003896b051e0b3c43b81a903f220ea05ec48f08a2118c0258125043225ac16740a589360e02040c00711620c8c02b89090faa22743fe8081091e01b405580d9014a012c10c81390179029600388b10ffa1ecc0a18655014904e6003803b053e32e441d40d98ad206bc5cb81ca8103001c3fe8717010221c40b48179037a01b407e8139058a0af409283d701b212720dec00700ae24240de84b1093623ac31b8e30837b13141eb806f03be09fa0b4c0070432012c3d982c3014b220c4754081800e1ff402b89090bde020410c804b05861dba040c0070ffa02044b58291051e21dc05581a900da20ec1678dc48103001c3fe8057121217bc36286b9064622744918787183206a441d8169035e0a1449187870d6a081c2f781f9059e01b415a829b090a02ac4f180ef07f2155c30d4057838602942468081148e015c21a80a5091a020426c8007037a08cc3754057800e029424680810dd606f40bc84d90302130c1b7849d07ae118c02b823380da23ac45885af11bd015e1698057024d06f604080a5091a070c26c83a51d75029605280818102012c0038218818b1cf421a80c4814b10b40de80a500d907e60bc8b58837b0ea41698e76814b10b42b880a5142e21c20c3c6ad0d8a29e2052c42d0ae21eec00388df01561f5444e853f0c12039423381af052a30cc35686b50d6622c4103893907a23e9422e850d014a2d4419388eb0dea0cd40fc81870f5206f441d42278ab21422045c3a30f61020604082270aee1c04119808b0ed214743144233844e15dc04084f0844f020438d408b844e1e7c04542278aee022e045808106f2114424681968117020404584510c2e022c1d386088117022c24c86250b8e1822045c08b0102070c0bb84f70989022e04084f70fde1312040c59b0c4a15c43dd859b09f2001c2408227155217443d5823500ce022c04083a703c2074c1a28a2906bd089e2b884950c11086e2c1883d106221a44154219801e2222105c83b03ff001c2c141f388ee181a0f4c4d30095077e0d7881683bb0dac35141cf835224c430141cb815630c20a9c2a3007502462c5800f17ea1e4c3cb879513f21be46ca809107be1a2a048c15311020a8c36589191066295442982771152024418a415395862b041528919104d04de61a86f480572fbc3a38a7f17de1b9c19183b906aa00ac1a7872d0d76072c2c78589026e190433286b702a504de09b827483972fbc373832307720d543b186bb1a52077414c41bf9d7a01b20d5c6cb0347039408c84f10c19067670e8e970e1504ae4f580d30661048613b86cb0629034644c8cc2816302c4036404b900204ac06888e31216001c483819d107e068c1ba895f0d6624e44858007120e048402541a39216) (ReplayFast.packedGroup 6 0x30440a58151029a06042c686ef0cde18b434686130bf2013435241818742177428582bb03320784419854f03020a9a0ccc1990521046616588c5109a046424683c38aea30f2032c1ff000e1e94414877f0f3601921d7c2cb09d50dfe225833106861cf403388b90fad0c265f6827884a3097446584ef0c1101a60348308819f065c1cb84c3019e0d62039c25100e61f8a1bdc1c30ffd0ae649085c084a301cc0e181bd8ffe069671c8248828b0b542754073857201cc41d808f8b5207fa039c381037a023c15c8073005e0e940a2831d034a1eec2a7837a834b06944828d050ac21a42039c07312d61acc49c8bb71206339c334407384a2069462d8cfb0e86241413c8371064601ca15cc1bd057209d441e42b9837a023c1c08cfb05710bbe13a88b28573241413ac37106fd06f604781bd04ea20ea0dec86103c6023c09d82b9005d05062f7855d05de06f41f7814085730ae41d783bd85d616b21d7ce390aba20a43d280bd104a027c4198197072e0d6416e80a784820ba4033409f87be25fc0d081b3075e1ab449186b90f0e24541d683c30aa618e437a867d014e02fc04f43af83660684408885d0aaa1e043c686b90db224546ea863b04c20be215cc2b9058233cc45742b99c72157441487a5017a0ae2173c2e1155a25d403382d785ce0b5a07ac0f5075d0e2e1c584d882b30a843be413f87a20ca40ac8369027d0c261a28308870b0a842cb421582360b84162830e8423066c0b582a3062a07c618782e503e103fe1ac8311068a07c207ec4c302ca03fa06ac0d5098501b607e838500da01bc10a82be810b1b2c04282110ef50d4e0f8831485570dc415540b7816e0d4a1ddc17b1a310a0e1418394874f012c1d385e0843f182c3068d1f0aea06fa02ac055043d0ebe1ca81e887532b7c470439f8c3a10f21cec057000e24221cdc19710d90e5e0cb804a86d30e6c003846500ae001c484848b11be0da42a78467001702ac0058ad6872b0b9417180668717112c01c85cd08da11ba0aec29f02b90dce5a4839505b10ab61868311087a0ab2113c5f50d5a1acc3628939056a0dcc11380f101e6223a1c4c28500ae001c46f83fb010e0b4c1b387fc810f06bc0434367853e05ac18a42ab85a6183a07ac329132d00de0af81e2804b0ba411a800705ce019c1ea803701ea0b242be820f0a9e07540d7803707aa0aac4b586b31272143c18e802506ce10e40e94385809e01b20acc32902b10e060f1888886f706a44988dca828b02c40a2840083c7078c017837b0a2506b60d68cae86ff0b54306429388860a4a1bdcce7104e1fa44e4894a83c7078c41387e906f616b448d887886f7078c673882686ef33dc21041e38826078c56087e883c70ddc43c81e311021fa41bf837b1115023615b83390b32212c78c80bf0182071c1de808c86ff0ddc43c87e903c60a2425d83b90cb90dee434828886ef29543f440138f021e344c4801285b7012c16d835885af0cbc1a7410382060b5a0bec10302f90b6608184aa824f040c16c40558206015207fc10301fd01b6093806c85ab0b54036417182e201b21b8c3a900d90dae220806c86d3123c036404f809e01b208ec11d00d9047e08f806c82df05bc036416b82d601b21b0c4a500d90b16162806c85a70b4c036435f894e01b207ec0fd00d90bce30a82f28097189402543598c52012a1a7c62700950d36315804a868b12040254343872e012a19fc5a500950b9e173804a85d30ba402542e585ca012a171c2e300950cf6265804a866b133c0254331873a012a170c2e100950cbe2d0804a8657166c025420f841e012a192c623009507ee2fb81fa863706bc355423b86e208ea168c00705a102b60bc80ac8613112c38f43078636186a17ec3e108d10bae1ed854c850f215c01740f5850e03d216ec44b0fbd0b3e00388a085930a1c2a542c3800e3c72160c3db1d410af60038a96855f1d44017426d800e09b201ac007006900be017887e854f0f1c3044289854a13ca140c48501562b5c4918645062e051a117c22f178d09e64588007115d09d671c890284d31f5400387d0825b31dc666812c84bb11440254237912e01b20edc1db0922070c30682d50c1201b42a78c5f0da2247c20341db83b60de42b987e483b7076c11b42498ffa001c3fd423780da15d43dd81550ffa001c3fd860908ce317c36886d7123e1ccc4af87e315a61fb44dc829284672274003889a8453128446741db915a1a240ed412d9cda365c09642238152028c37a41fd84d215943544013932a1b1400941f788960f440bc88be83bb07dc003890f177e160a04cc0990095041e43a863a81872ad414c8229029d00be01788df000e211a04cc1e514ad00be46f87f3005e229c227800711ba29542978adb106100be46f80070fe6003c0258349005e161404c88e1118e01b4061854f0c12119c08383a109e6022c2ee82a518160e5a083c00f0096237c00388dd077205542b78831054a12ec2f08ac11eda13a419c87448187003c02585850692237c00388dd01860ee42b78831054a12ec2f08ac10ec20ce47b640c38b0a001c46e800f00960e8427985dd054a20c4605825d12be0e741cb86b30e7a022c37e85bd09390266017858511be001c46e87f30bf638e441882a503ba13ca017c8df0fe600bc1d0800711ba003c02588930bc213b415288d71062)))) (q (q (q (ReplayFast.packedGroup 6 0x3352028c3bb072a0142030c00500160184365805700d20014005885903850186002801100c20146028834e80c30014005839502f6004418a827d00c2015c034c83b1842240a030c0110016015c3068061074d0046005805700220f6c2d4800b03560012030c60b1a3e0182008c00b0022070a030c5490af10046008800502f2002c42c806100ae20ec48182530ac235fc067804706b20d3c45888b9068a09741988e5500ce0f3424e83a5039e237a030c00b000a1b2c07f401180220014005805706061f3c02b85a905d50046002800b0606068a005c0050022002c0348909054213d4476815911660e14470803500fa0534484815902360364030834505a21ffa03ec2a104ee0c4c0bc87fe80d3242415084f5072a01f43ff4051861e0c340b381228017002c0288358801700141708871072a05ec00882e507ba014403487fd053e07e404f88eb00be0e9446f800b07be001417088710bde066c2b481af0c3d027e002801100a201a41ca82dd11620b941ee81f900660a7c17088710bde0b8c21a80c5013e13ec1ed8e9f08ce047c3028787138234ac4cf88df147e0e6c09385210b0101a6034835880fb05ec1d0805e80d30b8443882a1072a0eec0bd82e509ea05641c28069001637c43fa87f305761fb2034c0350b52066a032c85d0a190146008886100a1017e14f8e348017002c71a83a50742237c44e87d5015e22c2028c00500a20d141ee825d0b620b0c124829f0f960e54192807c80a300141a283dd032e014403280ed01ee05e43fe838500be1fca028c3db0aba065c00282e1072a0b8c438817b00d2024c35d8071000a0d141ee825d032e0a6c05c80c100a2074c05687fd0fd60e1433b87f307be1e8a056c3dd053e00cc05680c9108a07541d0816080a305ec0f085a306f21ff41e68051168503de1ee80d906260a7c3fe40ed8fea23ac0bc80d8812717bc48f86c7129a0a4415a8605014203b4086846701ed01a60eb87f511d622543e2821115ba024c46b40658236066c188404786860d3a010c4490cbd0046008802100c900562458e548023008448480110ffa0e9441d80470a9e15742ab8e9f19ce001443b820f027e17440b48395002a0d32023cda310750086010800500222b7c1bd40218022001456f82490fc62e0c48b40118022008448488df107606a405381df0ffa240c002895f0d6624e418484d907a201a41b4876d0b0a258c107402180420dec42c80048043011c0088569035e3ab40108830808f004402388e1107a00440558af50d5a1ae400287ff01fa2ae414640fd800a22cc56182bb11d902f605382710491029e0d4855d0041011e0038005008e20a43d288310efe1f8c049c0ab090a001c2c182a302a61c0c43885ef12aa278c0d081b30f021e1c4a389c11a56013428586db12ed011e003800505ea38e4124827111b90046008804710c22422023c005008e004456f87e31d5a1ffa023c011008e019641d8ead1211011e0038011000a011c41e88e106f62414654828d033e22ca023c569008e368c3f140478ad206bc00282a3042a21c428485ef0e721d0c4e0897713121e1c4af8c310c0a0fb44184011802206f43f14011800a066c08d8211107600442d8887706220b841ca82e319ce013c0b681e10315004674f8da2800b019400880050702015c1ed85a90f7605141d785750ae6076c1bc825d01fa2c12008c0a702ee0014032801108aa1ff2008c177000a0e04032804706f61fac3ce82490fea0aa4149855d01261fb405e8339126606842e081470212248c4e087490f1a0a446d28c6d08e61ef2002c065000a060400840cf86b20d3c1a2837e802301941c0802f00220012064c03908961cf403383d30cb20e645a1401183860a2413a80ab15ae1ab44a38011032e10d41cb80cf0b0a22e43df834301720dda008c1c304ea0a243ea889d0156015c1ed88eb057622c40648ad70d5a0f7c4bb86970d72245449186d30b6a004432084570981004656b86ad07be25dc34b86b9122a02ac15d89230da61acc37e89390d6a081c34187170b6a1904323863b0e0a195c0a885510abe1a94238845b022a00441fc415187be1424283885d064e02fc1e0841b12220a72064c44b05120944025837f0686059445c84c2800b0014053c0650b5200d4023400b819220b2002c38100ca002c0bb802f06f609242ae87fd06da1e743f58197017a0a0443880a7072e05c40a88585000a1fb41d88d1c82ef01941448046813f05dc3ad400b80161fd404f802e83330a3c4088c77075a0fc204fc79d0fd60dec124855d017a0a0404f400b805e011c003803514aa0664055800b11da0aec459400b890a15740054047808e24220ccc3db03ae06643ec889f11da24241ef82a5074229542f282ef06a20c8c19c82b7011a016c3d181a10aa2157c31886f50ca212243728f2e83330a24023418180ae16a41ed415182e21f6a0a6c1af0ff1029e0cb8397014e0d6208cc1b90d0903f61d183a501f901ce107852280cb01940358073107a015c06ac5a90b0501ce430806580d620ec035882700e6001c0ff87e3074201940178597023220f41d187bb0aea15cc61e825d01aa34b208cc7a510521dfc0a38df30212248c0d0878d05222dbc2a984730445019603588270fc607fc3d2882900e602ac032883d05221ab43598989128e24e408c88710f7e) (ReplayFast.packedGroup 6 0x2344195834f00960ba414d880f0172377200fcadd0072111429a801f004a074c1b18365063a143c2a78df70c1239541fe832b0b9e0d341398235016a038a01ac513015611e40d781550b520a3c1ed8035046609a435686b51246021c72e86b90d061b4c13c88eb0222045c0228043003e21c417b829901de03c41238106803f14d401282d700b60d62006c3810016003412f8248801b002c0d7800d0002001400f896b0d6624e40238361016218242a782bd16fa0822023c381000e25ac35686b9053602e414c86b3127216c41348233035e00bc02383490a6a144c0e381c500b223ac41a8051065e108c02dc33d066a0af4164806680b325ac35686b90536248c36983df122a02fc3d186350c6209540a782f680a30d3c0258149046a2ecc2e740478b620c2200fc381001600040eb825f0b0500360058001000a0e040068019806a08cc134890912d6248c1a586d30f0e11ec2358c7704b1003600581af031a0e02005c001000a002c1c0800d00220f6c1fd807304f617ec13681d704d200641658871008e00bc30484a111a20cac2e785d10a6a007a023c15508f22b5c05586ad0d6a248c35c86830da60a64088811705ee071c077807504cd006646483da801b0e04002800b0002011c02882cb10e205546088c5f10be251401786cf0da21b5400c81db15ba1ae4362891f0dfa2274148828f014202a405181a110ba016c46882cd11d624540068059049e08c42e1822d0b7e0acc1da839280b7055442f801918be1b4448f828f128a14fc02d81c703c1016e62f86d1123e0a44051885d0daa1bf436786c506360ac407980ef0df60166544805880a30e0400280470016000402881db005e1ff45728e5d0fda136c3fa405187020014023800b00023ce40178add063d011e00582d5043d00a60e6899e803f0f64495834e801b15442af86fb0d4e16da005c00b12120e043ff8001003e00a40028155054a274445980350a06227c3ec84b502121cdc3a7800d06723554489840d18da0984259400d854a23b400680d10afe0cd43b380cd03221b72014c9090162003200fc38100160004002802f12121ffc01a889f0fb200a400f80511165007e19183b900b629dc42e801f00c21b6429d401f93fe3c6400f8d1c805324241528035113e1f641a8805111660c8c023805b00c21b644c48d470051018619187150e860bf403286fa80a32954484404786460ee402382451599011e191889f0fb2342c36c80510a75002e1c08001000a002c023405193121b0c148828f032a217408c81ec808f011c03e85670aae09a4119806108d617f402885670aae247c734829101360fc2028c69f0da21aec028406180fa00d403b87810f1a1ae436c8989051e0a440d981a100c101de2b3855704d208cc6cb808f00ee24dc73481a10445023e50a8f2280fb24cc0d981a100fa181c3c0878d0d721b644c4829100c3317c030407d834206cc01a847f00fa1e043c686b913120184148407d88fe2484791406184d208cc04b404784d208cc12483db04f60a2c13c80390a6a011c2ab856700c21e043c686b913120a3c0ca8b6903dd018613482330332365c35689230d3e1ae4369805185f2030c17d404788ee24cc30381950f0229740f74029851e2174268400b800a0e04005855d08fe181c3c389c10d321e343c086b9156a0422005c0050aba002c1f580290fd61e7402885c080530014000800b0aba24cc0d081b307d6011c43889210f02251c0e58029003a006c3ea851b0a05011e058855d01f6267c22387ac8017157401781f30f1a262456b802f021e0504438400180c220ec04780611076209c002800b00fa05543f1809f005e07fc05682cb10e2251441487a502121cdc2238c5f0d9e1b44362891f05220a3c05080a30152068469680010d26030430484a1187a14fc02384b506360ac44898774808f07241a18047044a3c6c02540c18ae60f0a056c2290c1634941e1409f9e7201f616a860b0d821832030c38100c201f41c3800480fb002c534800b070201840f3835f01b601f40038e5512d61ab435c806880fb07744814061801601840178381046e002c017800506ea257c35686b903a237dc30484a100fa001c178407d83a218242508df718ca01a655c81e080c30e04005800500c23d5c35a8923040e1b4c5658e1d083209e4124818707d601a448188eb19ce0fec194834106e61822034c007077901861c0800b19f6004616a860b0c1a036c405400b80220e04002883d0f4a20a441d800703fe1dfc005847f0f36181a005c00b002220ec3f18447016220f4003876a80a324cc0d981a1005317bc49087810f1a262416f829080230e040088909000e33ec48240118702001471c823304d20042005c00500162224484883b113a1f54008c95f12461b4c3c38d3b0259002e017800503c6001c00580110b06339c48d842704f100460038cfb043620f43bf81f30f021e3435c86d913120a642138ccd1baa351c2a08811038a2dd2005c00b19f620a43d2821b107a1dfc1a4847703e6141438782ff0f021e243c586b9128e1bf43998933020205ca005c583046609a448288e90582246c673847707be21045ec87210e6e1d0c3c6824b04b6116463b8028800b0014005801100c2070c02882d302f20484144806911be0e941d184c3068a065c07b805f072901a602b83db0156)) (q (ReplayFast.packedGroup 6 0x79419782428067000c00c895f12461e1c35686c50d72001423f889d0bde2aec30285570ace0a640dd8040805f00640018001033605ac01780bb1e4500be3ea889d0032000c00082f5120621dc188895f05c20e5435686b319ce21c403886b90d8a192403b85ef15760ad414d829904f2027409981a700ba2c2200fc019000a010c23f800300020bd4024801f0fe61e743f187fd04920a4c2ae86070fda1e243c583b90dfa1ccc63084df04562bac274813104c5007e0248001011e00640018005003e00bc41d8adf106100be0018001005e21c41708855007d00be00c85ef0002000c13b800508fe1574303878b0e661e2437e87810d8a00bc56f8a550f82229c1dc803315d900be00c85ef0002000c13b800508fe1574303878b0e661e2437e878713821e044a386c50d7217ec3ea802f1162017c1dc8033845616e42c2803306260d340a584e080670bd41ca82b500e203bc131402f84ee00e44e5802f029605d421e839500660d1c1cf40339bfa06540f581b9047e146c28c834d066e16cc270402f84ee38ac017401f811e07fc2c1820b11be21dc00f803b10e200cc0ba843d02c60c14197834d009a0d5c29a814300c2153c2e883d907220dbc1c784c7085e1094065840080c317bc23f86050f0e2704284819508fe17bc30287810d720184393404d8b9e174c73e821710920f62019c03b10e2007c43b88df04d208cc1898395006601cc29a827910ee007c1898395006601cc1ab82e50bde11fc02685570ace01f414880a10ef101f635686b30d721b1449c8299056a30d40e28774809b1c9c04980a10d7624bc07040498002023c00c800500921f8c3fe824910d21fb429b85e51cba10dc3fa404980060004024803b10e101260558019000a11fc2fd8003000217bc04c85830aba07cc3b887810f0e06844a381cb1382013441d87a500922bcc1378506809b02642c18277015615743b8819510d207cc3c389c10f1a19343c081cb128e1ae42f78afd106a06840d9847f005e052c088804d00fa22c43db85e50a161dd436d861280fb295403e87d50db62bca017c313072a00cc0f5802f01d102662d8800710ee007c105823304d202bc45880390a6a19b403b821703aa0cbc2e74073801a07d410b8072812f013c101404380060004047819b011a010c13b87e2811f011c3f182a10ff90236021816b03e101f61a3840880c302845b4829f003e09dc0f58033072a0c4c21e80dd065e090c10985d107b20e3c5c08400807f1f0c04c843c8033006401f8001008b242456f87fe807f000c14b80008033000c000800500c2006447087ff0156242402c815310e200fc41e81a9052a1ad41038acb146222ca01fc2a308f202ac44f87d904ee29544598acb1c2630cc38a8711004e06540d981a10c9a24e40fa81eb06a2063c4ff854f0abe154410e8775007e045200cc01900c2144c002800300021b2c3fe80070c1615cc2ba860d05b2117c16d401980c2144c02281d70002012c46f8a310031012e0558d16808b000c00086cb008e01f441d80450c160064060860d08be012c1ac833105ca10f41a9407d8242214c0ba839480ef083c43b80f480eb066c13b836680cb036c634406180060004030890904221ffa030c0030002016e0cd80e51a3e06fc30640599212001c4824051800e09c41574049800e00040028adf051a086a023c29f054620ea001c0030a25010e186831502de0e52001cce70006029406a40358c16183406d82bc803f010c18685e7061d000e6738002803300040038050800700640008005009236543a089c1040e1e1c00f84a3000622cc4848acb0751000e02485b10032000402c80010092007c6ca89c10e821bb439c800310e233542a380a10156028c000829f128e1e8400c8005008e2b7c2f088a7087600d47b64047928e1e8446f8019116200144d9842f11d600d619c8e890912196c35e401f9b2a27043c385610b6200640008005003e00d414f816b1b2a27043b287870ac2016c0238adf114e238443d8921048a21c41708312808f36544e0876511622424023824510f5017e458887b1211016e14f816b1b2a1ce44a387a113821e1c3a086ed0ac206bc0f988b31212227c1dc8323011a0d544768027087603ac05089dc803f000400f805990760146605897880930064000800504f2082c0ff8583050a011c02489090ad2219423f89c10f0e18142f782e710e101260028001050a011c04388df035e216c68485090a9e37dc1784047803e0d9c48482c50ad2219439f887080870b9405b83948033000400c804319520116518883a8087339c1054035907620f456f81f3106100be05c8804804b05d402f401983ae00942c180050002295400c8039053e06bc6ca8743138226243c3829509460284055890911be272c3e684c901ce10f41ca88d1067e0d3a012c00100720a7c142853503aa28fc197852d0b9d006600f81d7053e00e40b580190b0629544848561035e36544e087f10f0e02840f987cd11bd007e0b5829f05a60c3c141836680330a1429a800d0625002e02483b30719000600580011045003653881d4800300340058005035e00041248257183e0c02000c00d00160004002801f0b52006200fc1af02aa0a3c49186d3158a00d40178add07b60b3c0818e3107b606bc56e828f0d6624e435686b9003e050c284854f0c12) (ReplayFast.packedGroup 6 0x1e1c6ad8248804709dc1d5402180023cdc1bd401d800217d4001812514f208b4020400b87a217442ea858512320ca2004c0010052002409d8036801300dc56f80090006007471c890312be1ab435c80211572002a010c009000600dc56f801d074a05e471c895f0d5a1ae44818021000217a444e81a9116200d4011848b00d23952020c1850081008e4af86ad132a1b1435c80010bd2000c261849d09620f5c021887100460a6455d8621030a151402040358ace00d2021c06f04fd00de12480091c720dea016c00307fe06b4199822080130004004802d001e209a017c29501e20c6a016c009005a2b7c41d402d80121f8a014c00f0701004e0098920803b00a44844009803a0024144821900010026004801d0512000c0008179053e04844848d5b0f022654000800302f20a7c0908289121217a431e401d8002003c00e837a80531b2c275401d8702000c00480011ab61e043c68989002a00f43fe40158d722ad44ca86c50002000c43884bf0059002610581ff000208640018583003a07fc01783a502f2008401b823304d209e40048029002a0122004c00300ea0a7c01d8871006e05e400083a5004217a40a1800911d6010c39c8781186a012423386050aae159c0268ae90e8e1a1c0bf8182809b071c0e280410d4e3e12024c3a5195d010e19c80010bd2000c362894712ee29e4574851707ce0f942a281c7038a08bc18d86bd01522772004c037074a05e4010829f000609ec189803b00120b0c1ae80c7000600040a4849505e609043b64037853e05e41c540298a8600a2017c1ff0ff900a61c18522803b0e742c1400d801a1f8c00e8001001a003c1c080270fe6228c0004027801a1f8c000800f0702007415084bb003a07fc00687ff0002003c1c082a10006214c09080e5029604f4013828708ce00bc0be802915a61cc437e875d1ac500a6000800f005100be1af8064804f000400783810542000c4298121027a162c013817d00c60bcc014884f1d4500a61508003024202240318853027a09dc00081d505e614dc50b8037010a1bca013c2a10006048442986cb000209dc017816f10e208e4600879313f2190c08e860c803b1ff4006c001001e0e0400685fb0bd20074105883b106216c42ae85ff04361e04417828c803b0004006800f0702011c00e81ff004e0df42ae80010bd221a42ff8781132a000452f88350a55009e006801d03fe15746d78000803b0004006800f11be144c23b87d5113a00042f48027003a0c8c4318b6b130a322c2ab85670f0e0f8c4e083f117d9009e00085e90aba36842ff401d9162000c1c08277008e160c09481890cd900360018001001e0e04006883b1062054c56188711f5220ca006c513001a00040078381008e007446f884303fd00760068001001e0e040238323004e07fc1dc858b1a3a35042a7855f0aa2007418c8029008611e4565870b0c96251c397858d18c22f9c26f4043800609dc0cd816b0616010c438806f009e18cc3b34043864600042c583b91a820c6400e8d1d0aa2157c2fa86cd0bb607143c9892d13f2317417e81368053000c3ab4027801a0c8c000800f0702000c13b8349008e2424014858302c201d405584791596384c3888027127225f2014c0030002003c1c086cb04ee0e24375826b047601d4429812102ea08e402a400d8002003c1c080030086003441d883d106220ac024828c801b00040078381008e01340068029097622c2014c003009a0034000800f070209dc01c8347051a00a2026c8df14aa229a006c0030002003c1c08043001a22c445980498122054c5bb400d8002003c1c0800304ee010c02380390092113c4dd890907be12e40ce86cb114a05ac2fa830b10e20034037835b012d012652a8001001e0e04023804908f2000c0558277008616c40ce88eb009a065434d81b916da1d1c3a4892d0f2a2bdc5fa404d8002003c1c080470092000c021858b007e153c026853712121b2c0288871143a0804264806700de079415f861108c22842028c2950f1e176a026c0390002003c1c0800304ee27bc51f8708807f00042c5850901ae1ce44e08947132a1d946a686530f42374c0ab8a6f06760ed41df803e80930e0400180748087011c2c1820b00b209e443b85350d96144c01c800d0619000e2d48002807f1b7c371869f0c8217c425e8c2e806b121c1908594805f0c54186816f00dd007e01f855a80170e940bc802103ee22ec09f400390c20004007855b003e000c1578adf0491000e2898ce700b20004007855b003e0064163887111be0924000800f0ab6240c10582850bea144c02b8003035e09a4119829f02b609e41138295014202a4005856b0ab206c436489c10d16143418e8405085e23ac19c865b0d4d002e00085f503f6142439c89c10d8a0ad40d8810d0642002a00fc0590006000400783eb003e0144124401f8006144c025890300ae000c000800f0ab6021c458820b049214d4142815c8033240c16788de800b0abc46f400380d6000c430805880070004007855b0b060b4c01a4001803e006401781a503520064002800308fe0004019c55d19410006001800105ea00cc01fcadf00a100ce0198003800600040cd808c805f007c00c81a5003e00640008005054600bc23f895f12461e1c64f803383ae000c000890310ee00cc43882e110aa21ac0f482ad036e))) (q (q (ReplayFast.packedGroup 5 0x240008b110f1a26243fe8781132a1b143c5847f0bd2144c4c2883b0faa003c00380030692004c43884d514f2300c2ed8bf5056a03e42c880f10cce0fa401786510d521abc31c80a9020a042c0188265076e020a009c0010052000c13b8855080500160028029000100460008317113e07642ae82ec800b008428980050ffe00042f48003049215746d082b8800b144c0028adf0006001c005801100ea20ea008c0090002000c0084005800e238400380090002001411e800c80232b7c059400b808a2382003c00b0002003c0018013000e00544828011003e092200ac00907d6002c01381a9003a02ac00a8871052a1acc49c8c2b00021ab44ca8c410d8a04d435a8733040e31342fa8479065a044c1fa8c610d4a0c1c00b801b0ea9005600083eb001e0e04009801500060074055800908f2002c01381a902a6213c660804b15ea1fb421386b50fea081c70e40218006016a00ec0030002003c1c0805b002b004c00483eb0016009c000800f07021f6444f87ff003a04ac4594013801600241f580270026012c289401380020fac00783810006002400580270352242400989030dd6144c77181c10a7e1a5455c86bb0d7e27e432486f9182e14344ea8dd3064e01e40fe4013800600041f580090016009c0d487d5113a007400a8f2110e23234009891f13f23efa009c0010f26004c106401580120fac0058027113a1f5400a801d801200ac000401580120fac005802703521f54000800f051e1ab435a86b90e521ccc55c801309c604bc03f401391621ff40048001096212e447588350a71002e00583eb001a0022005c00908ee0934000400980060004004800f0702002c00988e1050e039404540138016002400188df0002003c1c0800700a6004c418803d10ce24843c0878d13120052009c0090016237c71c82ae801700040078381004221640018001001e0e0401081790026002c00e803b0046240c43b8043009e0f5c6738791012a078404080df1caa0dac24e40238026000c0108001001e0e040bc800b0066242409c8023003900ce42a8371055601b4465400b800600740d48001001e0e040558af50d5a1acc491894712721e1c01985e9017a029c4f188770612153c00540338006000400783810026242401980e5117100ce000800f02be0e0200ec003004200040078381002605e4023883b024224242f48b351e41004e438801312be1ab435c87a700271f5444e800300420004007838102f2011c41d8121121200740cd81931d3e004a00ec0ab15ae121435687270d8a155c2b3801c804706a401940218006000400783810042066c08d87fd00460dec3f1895f1246) (ReplayFast.packedGroup 3 0xa40038009000620ec13b800f0d960064167808f0ffa004c4588161193223ac217899f036a2c2c102818f11a200b2009c7fd000200a404785130006003c3658007003220ec01c801310e21b340dc8581133d004e00389cb0006000401486cb059e144c009802500de164a009c003000200a43658349000e006420580130e720054248807a802b000c00389cb1326230a009c0010b160024014800304ee251c4ca8d4d16da055c19d81b90dc21a6c37d8195007d003e41d87d50a2600040028007001224242f48b110f021b144ca87fd001e22c4009887109aa29e42ed820d056a1644078831b006a1e12007c0051212)) (q (ReplayFast.packedGroup 2 0xa5c00280110465001600380050fe6001c46f80010006002400680291586054c46b895f07ee21c2002c513000200a4001800f15be001414b81bc800b00040148003052e07fc000800900520014003800b0bd23684588400f8a2600040148005000e0024001800f03521ac448486cb01a60062007c5130002) (ReplayFast.packedGroup 0 0x10006001c01480051126))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h26 h27 h28 h30 h31 h44 h50 h52 h58 h59 h60 h64 h66 h73 h113 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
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
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3959 u12 12),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1051,(R Z2165 u105 105),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4071,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1224,Z2346,Z3452⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4161,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 (R u113 Z2532 113) 121),Z3675⟩,⟨(R u1 Z814 1),(R u37 Z1908 37),(R Z2802 u114 114),Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3979,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1127,(R Z2218 u105 105),(R (R Z3237 u31 31) u59 59)⟩,⟨⟨Z440,Z4101,Z440,Z440⟩,Z1438,Z2372,Z3522⟩,⟨Z699,(R u50 Z1724 50),Z2630,Z3724⟩,⟨(R u50 (R u26 Z873 26) 50),(R u37 (R u7 Z1962 7) 37),Z2841,Z3897⟩⟩,⟨⟨⟨Z258,Z4001,Z258,Z258⟩,(R u71 Z1175 71),Z2262,Z3328⟩,⟨⟨(R u27 Z512 27),Z4119,(R u27 Z512 27),(R u27 Z512 27)⟩,(R (R Z1498 u89 89) u125 125),Z2406,Z3578⟩,⟨(R u71 Z745 71),Z1799,(R u37 Z2703 37),Z3782⟩,⟨(R u27 Z926 27),Z2033,(R (R Z2884 u52 52) u64 64),Z3921⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4053,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1202,(R u101 Z2311 101),Z3386⟩,⟨⟨Z593,Z4138,Z593,Z593⟩,Z1583,(R Z2457 u44 44),Z3645⟩,⟨Z788,Z1867,(R u50 Z2766 50),Z3826⟩,⟨(R (R Z992 u28 28) u52 52),(R u57 Z2070 57),(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z3939 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3965,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,(R Z2169 u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z365 71),(R Z4076 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1228,Z2351,Z3469⟩,⟨⟨Z656,(R Z4165 u60 60),Z656,Z656⟩,Z1644,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3703⟩,⟨(R u65 Z840 65),(R u37 Z1913 37),Z2808,Z3877⟩⟩,⟨⟨⟨Z157,Z3985,Z157,Z157⟩,(R u7 Z1135 7),(R (R Z2222 u105 105) u123 123),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u26 Z457 26),Z4106,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R Z1442 u90 90) u91 91),Z2376,Z3546⟩,⟨Z704,Z1730,Z2680,Z3757⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 (R u71 Z1988 71) 101),Z2853,Z3901⟩⟩,⟨⟨⟨Z267,Z4006,Z267,Z267⟩,Z1186,Z2266,Z3335⟩,⟨⟨(R (R Z545 u73 73) u91 91),Z4125,(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,Z1534,Z2418,Z3593⟩,⟨(R u71 Z751 71),Z1818,(R u101 Z2729 101),Z3787⟩,⟨Z940,Z2049,Z2891,Z3925⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4057,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1206,Z2330,Z3401⟩,⟨⟨Z597,Z4143,Z597,Z597⟩,Z1595,(R (R Z2461 u44 44) u64 64),Z3654⟩,⟨Z795,(R u37 Z1885 37),(R u50 Z2771 50),Z3830⟩,⟨Z1006,Z2086,(R u57 Z3106 57),(R Z3945 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3970,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1109,Z2188,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z369 71),Z4082,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2361,Z3501⟩,⟨(R Z675 u30 30),(R Z1656 u128 128),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3712⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 Z1933 101),Z2817,Z3881⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3990,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u7 Z1148 7),Z2254,Z3319⟩,⟨⟨Z479,(R Z4111 u60 60),Z479,Z479⟩,(R (R (R Z1468 u25 25) u30 30) u31 31),Z2382,Z3566⟩,⟨(R u7 Z714 7),Z1749,Z2690,Z3761⟩,⟨(R u50 Z883 50),Z2011,Z2859,Z3909⟩⟩,⟨⟨⟨Z289,Z4010,Z289,Z289⟩,Z1193,Z2270,Z3352⟩,⟨⟨Z578,Z4129,Z578,Z578⟩,Z1541,Z2430,Z3615⟩,⟨Z772,(R (R Z1842 u44 44) u52 52),(R u50 Z2754 50),Z3805⟩,⟨(R Z964 u91 91),Z2054,(R Z2909 u128 128),Z3931⟩⟩,⟨⟨⟨Z334,(R Z4062 u60 60),Z334,Z334⟩,Z1213,Z2336,Z3427⟩,⟨⟨Z605,Z4148,Z605,Z605⟩,(R Z1604 u91 91),Z2472,Z3661⟩,⟨Z799,(R u101 Z1892 101),Z2781,Z3835⟩,⟨Z1020,Z2135,(R u57 Z3116 57),(R Z3950 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3975,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1123,(R (R Z2195 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4093,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31) u59 59),Z2368,Z3510⟩,⟨Z682,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3718⟩,⟨(R u26 Z866 26),(R u101 Z1938 101),Z2833,Z3885⟩⟩,⟨⟨⟨Z187,Z3995,Z187,Z187⟩,(R u71 Z1169 71),Z2258,Z3324⟩,⟨⟨Z493,Z4115,Z493,Z493⟩,(R Z1494 u89 89),Z2388,Z3572⟩,⟨(R Z728 u31 31),Z1773,(R Z2694 u114 114),Z3775⟩,⟨Z917,Z2028,(R (R Z2880 u52 52) u64 64),Z3916⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4015,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1198,(R u37 Z2291 37),Z3373⟩,⟨⟨Z588,Z4133,Z588,Z588⟩,(R Z1551 u90 90),Z2439,Z3619⟩,⟨(R Z779 u12 12),Z1849,(R u50 Z2760 50),Z3821⟩,⟨Z971,Z2059,(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59),Z3935⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4067,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1220,Z2342,Z3443⟩,⟨⟨(R Z625 u5 5),Z4152,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z2486 u128 128),Z3668⟩,⟨Z803,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2794,Z3854⟩,⟨Z1028,(R Z2142 u58 58),(R u57 Z3124 57),(R Z3955 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3960,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1054,(R (R Z2166 u105 105) u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z360,Z4072,Z360,Z360⟩,Z1225,Z2347,Z3456⟩,⟨⟨Z652,(R Z4162 u60 60),Z652,Z652⟩,Z1633,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3689⟩,⟨(R u1 Z817 1),(R u37 Z1910 37),(R Z2804 u114 114),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3980,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1128,(R (R Z2219 u105 105) u123 123),Z3257⟩,⟨⟨(R u26 Z446 26),Z4103,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1439,Z2373,Z3524⟩,⟨Z700,(R u50 Z1726 50),(R Z2645 u123 123),Z3733⟩,⟨(R u26 Z875 26),(R u37 (R u7 Z1971 7) 37),Z2843,Z3898⟩⟩,⟨⟨⟨Z261,Z4002,Z261,Z261⟩,Z1177,Z2263,Z3331⟩,⟨⟨(R Z515 u12 12),Z4122,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1528,Z2409,Z3579⟩,⟨(R u71 Z746 71),(R Z1813 u97 97),(R u37 Z2710 37),Z3783⟩,⟨(R u27 Z928 27),Z2034,(R (R Z2885 u52 52) u64 64),Z3922⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4054,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1203,(R u101 Z2317 101),Z3388⟩,⟨⟨Z594,Z4139,Z594,Z594⟩,Z1588,(R (R Z2458 u44 44) u64 64),Z3651⟩,⟨Z790,Z1868,Z2767,Z3827⟩,⟨(R (R Z994 u28 28) u52 52),(R u57 Z2074 57),(R (R Z3102 u122 122) u123 123),(R Z3940 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3966,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1095,Z2170,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z366 71),Z4077,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1231,Z2356,Z3477⟩,⟨⟨Z657,(R Z4166 u60 60),Z657,Z657⟩,Z1653,(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3707⟩,⟨(R u65 Z843 65),(R u37 Z1915 37),Z2811,Z3878⟩⟩,⟨⟨⟨Z160,Z3987,Z160,Z160⟩,(R u7 Z1139 7),Z2250,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u26 Z459 26),Z4107,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R Z1443 u90 90) u91 91),Z2377,Z3550⟩,⟨Z705,(R u50 Z1731 50),Z2681,Z3758⟩,⟨(R u50 Z880 50),(R u101 (R u71 Z1997 71) 101),Z2855,Z3902⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4007,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1187,Z2267,Z3337⟩,⟨⟨Z573,(R Z4126 u60 60),Z573,Z573⟩,Z1535,Z2420,Z3596⟩,⟨Z758,Z1819,(R u113 (R u101 Z2732 101) 113),Z3789⟩,⟨Z944,Z2051,Z2904,Z3926⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4058,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1209,Z2332,Z3412⟩,⟨⟨Z598,(R Z4144 u60 60),Z598,Z598⟩,(R Z1600 u91 91),Z2462,Z3656⟩,⟨Z796,(R u37 (R Z1888 u5 5) 37),(R u50 Z2772 50),Z3831⟩,⟨Z1017,Z2117,(R u57 Z3110 57),(R Z3946 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3971,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1111,(R (R Z2191 u44 44) u59 59),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u71 Z370 71),Z4085,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2365,Z3505⟩,⟨(R Z676 u30 30),(R Z1657 u128 128),Z2594,Z3713⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1934 101),Z2824,Z3882⟩⟩,⟨⟨⟨Z184,Z3991,Z184,Z184⟩,(R u71 Z1163 71),Z2255,Z3321⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u90 90),Z4112,(R (R (R Z487 u66 66) u73 73) u90 90),(R (R (R Z487 u66 66) u73 73) u90 90)⟩,(R (R (R Z1469 u25 25) u30 30) u31 31),Z2383,Z3568⟩,⟨(R u7 Z716 7),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2691,Z3762⟩,⟨(R u50 (R u26 Z884 26) 50),Z2022,Z2862,Z3910⟩⟩,⟨⟨⟨Z293,Z4012,Z293,Z293⟩,Z1195,Z2276,Z3353⟩,⟨⟨Z580,Z4130,Z580,Z580⟩,Z1542,Z2432,Z3616⟩,⟨Z773,(R (R Z1843 u44 44) u52 52),Z2755,Z3809⟩,⟨(R Z967 u91 91),Z2055,(R Z2910 u128 128),Z3932⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4063,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1215,Z2339,Z3428⟩,⟨⟨Z609,Z4149,Z609,Z609⟩,(R Z1605 u91 91),(R Z2482 u128 128),Z3663⟩,⟨Z800,(R u101 Z1895 101),Z2783,Z3837⟩,⟨Z1021,(R (R Z2138 u44 44) u58 58),(R u57 Z3117 57),(R Z3951 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3976,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1124,(R Z2196 u59 59),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨(R u1 Z396 1),Z4095,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31) u59 59),Z2369,Z3512⟩,⟨Z685,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3719⟩,⟨(R u50 Z868 50),(R u101 Z1939 101),Z2834,Z3886⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3996 u60 60),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u71 Z1171 71),Z2259,Z3325⟩,⟨⟨(R u27 Z505 27),Z4116,(R u27 Z505 27),(R u27 Z505 27)⟩,(R (R Z1495 u89 89) u125 125),Z2389,Z3574⟩,⟨(R u71 Z736 71),Z1787,(R Z2696 u114 114),Z3776⟩,⟨(R u27 Z919 27),Z2029,(R (R Z2881 u52 52) u64 64),Z3918⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4016,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1199,(R u37 Z2296 37),Z3382⟩,⟨⟨Z589,Z4135,Z589,Z589⟩,(R Z1552 u90 90),Z2444,Z3620⟩,⟨(R Z780 u12 12),Z1861,Z2762,Z3823⟩,⟨Z973,Z2060,Z3098,Z3936⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4068,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1221,Z2343,Z3445⟩,⟨⟨Z628,Z4158,Z628,Z628⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z2487 u128 128),Z3670⟩,⟨Z804,Z1905,Z2795,Z3861⟩,⟨Z1032,(R (R Z2143 u44 44) u58 58),Z3158,(R Z3956 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3961,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1056,(R (R Z2167 u105 105) u122 122),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z362 71),Z4074,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1226,Z2348,Z3458⟩,⟨⟨Z653,Z4163,Z653,Z653⟩,Z1635,(R u50 Z2560 50),Z3696⟩,⟨(R u1 Z823 1),(R u37 Z1911 37),Z2806,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3983,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1129,(R (R Z2220 u105 105) u123 123),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z447,Z4104,Z447,Z447⟩,Z1440,Z2374,Z3531⟩,⟨Z701,(R u50 Z1728 50),Z2678,Z3746⟩,⟨(R u50 Z877 50),(R u37 (R u7 Z1973 7) 37),Z2847,Z3899⟩⟩,⟨⟨⟨Z264,Z4003,Z264,Z264⟩,Z1182,Z2264,Z3333⟩,⟨⟨Z526,Z4123,Z526,Z526⟩,Z1529,Z2411,Z3589⟩,⟨(R u71 Z748 71),(R Z1814 u97 97),(R u37 Z2716 37),Z3784⟩,⟨(R u27 Z932 27),Z2035,Z2886,Z3923⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4055,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1204,(R (R Z2325 u105 105) u125 125),Z3390⟩,⟨⟨Z595,Z4140,Z595,Z595⟩,Z1589,(R Z2459 u64 64),Z3652⟩,⟨Z791,Z1869,Z2768,Z3828⟩,⟨(R (R Z995 u28 28) u52 52),(R u57 Z2076 57),(R (R Z3103 u123 123) u128 128),(R Z3941 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3968,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1098 u30 30),Z2183,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z367 71),Z4078,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),Z2358,Z3479⟩,⟨⟨Z659,Z4167,Z659,Z659⟩,(R Z1654 u128 128),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3708⟩,⟨(R u113 (R u65 Z847 65) 113),Z1931,Z2813,Z3879⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3988,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u7 Z1141 7),Z2252,Z3317⟩,⟨⟨(R u26 Z460 26),Z4109,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R Z1444 u90 90) u91 91),Z2379,Z3563⟩,⟨(R u7 Z707 7),(R u50 Z1732 50),Z2682,Z3759⟩,⟨(R u26 Z881 26),(R u101 (R u71 Z1999 71) 101),Z2856,Z3907⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4008,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1189,Z2268,Z3339⟩,⟨⟨Z574,(R Z4127 u60 60),Z574,Z574⟩,Z1536,Z2424,Z3613⟩,⟨Z761,Z1822,(R u113 (R u101 Z2738 101) 113),Z3791⟩,⟨Z947,Z2052,(R Z2906 u128 128),Z3929⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4060,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1210,Z2333,Z3424⟩,⟨⟨Z599,Z4145,Z599,Z599⟩,(R Z1601 u91 91),Z2463,Z3658⟩,⟨Z797,(R u101 Z1889 101),Z2773,Z3832⟩,⟨Z1018,Z2124,(R u57 Z3111 57),(R Z3948 u12 12)⟩⟩⟩,⟨⟨⟨⟨Z61,Z3972,Z61,Z61⟩,Z1112,(R (R Z2193 u44 44) u59 59),Z3211⟩,⟨⟨Z386,Z4087,Z386,Z386⟩,(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),Z2366,Z3508⟩,⟨(R Z677 u30 30),(R Z1658 u128 128),Z2613,Z3715⟩,⟨Z864,(R u101 Z1936 101),Z2829,Z3883⟩⟩,⟨⟨⟨Z185,Z3992,Z185,Z185⟩,(R u71 Z1165 71),Z2256,Z3322⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u90 90),Z4113,(R (R (R Z490 u66 66) u73 73) u90 90),(R (R (R Z490 u66 66) u73 73) u90 90)⟩,(R (R (R Z1470 u25 25) u30 30) u31 31),Z2385,Z3569⟩,⟨(R u7 Z720 7),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2692,Z3763⟩,⟨Z891,Z2025,Z2863,Z3913⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4013,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1196,(R u37 Z2278 37),Z3359⟩,⟨⟨Z584,Z4131,Z584,Z584⟩,Z1546,Z2435,Z3617⟩,⟨Z774,(R (R Z1844 u44 44) u52 52),Z2757,Z3811⟩,⟨(R Z969 u91 91),Z2056,(R Z2911 u128 128),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4064,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1217,Z2340,Z3430⟩,⟨⟨(R Z621 u5 5),(R Z4150 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1606,(R Z2484 u128 128),Z3665⟩,⟨Z801,(R u101 Z1896 101),Z2788,Z3840⟩,⟨Z1022,(R (R Z2140 u44 44) u58 58),(R u57 Z3118 57),(R Z3952 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3977 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1125,Z2201,(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4097 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2370,Z3515⟩,⟨Z693,Z1712,(R (R Z2619 u52 52) u59 59),Z3721⟩,⟨(R u26 Z869 26),(R u101 Z1940 101),Z2837,(R Z3895 u12 12)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3997,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u71 Z1172 71),Z2260,Z3326⟩,⟨⟨Z506,Z4117,Z506,Z506⟩,(R (R Z1496 u89 89) u125 125),Z2392,Z3575⟩,⟨(R u71 Z739 71),Z1788,(R Z2697 u114 114),Z3778⟩,⟨Z921,Z2030,(R Z2882 u52 52),Z3919⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4050,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1200,Z2299,Z3384⟩,⟨⟨Z590,Z4136,Z590,Z590⟩,Z1581,Z2450,Z3635⟩,⟨Z785,Z1865,(R u50 Z2764 50),Z3824⟩,⟨Z976,Z2061,(R (R (R Z3099 u122 122) u123 123) u128 128),Z3937⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4069,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1222,Z2344,Z3446⟩,⟨⟨Z635,(R Z4159 u60 60),Z635,Z635⟩,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u121 (R u113 Z2525 113) 121),Z3672⟩,⟨Z806,(R u37 Z1906 37),Z2799,Z3866⟩,⟨(R Z1046 u5 5),Z2161,Z3166,(R (R Z3957 u12 12) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3964,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1075 u69 69),(R (R Z2168 u105 105) u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4075,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1227,Z2349,Z3462⟩,⟨⟨Z654,Z4164,Z654,Z654⟩,Z1637,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3699⟩,⟨(R (R Z833 u25 25) u49 49),(R u37 Z1912 37),Z2807,Z3876⟩⟩,⟨⟨⟨Z141,Z3984,Z141,Z141⟩,(R u7 Z1132 7),(R Z2221 u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u26 Z450 26),Z4105,(R u26 Z450 26),(R u26 Z450 26)⟩,(R (R Z1441 u90 90) u91 91),Z2375,Z3545⟩,⟨Z702,(R u50 Z1729 50),Z2679,Z3756⟩,⟨(R u26 Z878 26),(R u37 (R u7 Z1974 7) 37),Z2850,Z3900⟩⟩,⟨⟨⟨Z265,Z4005,Z265,Z265⟩,Z1184,Z2265,Z3334⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z4124,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,Z1530,Z2414,Z3591⟩,⟨(R u71 Z749 71),(R Z1817 u97 97),(R Z2722 u49 49),Z3786⟩,⟨(R u27 Z935 27),Z2048,Z2888,Z3924⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4056,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1205,Z2329,Z3397⟩,⟨⟨Z596,Z4142,Z596,Z596⟩,Z1594,(R (R Z2460 u44 44) u64 64),Z3653⟩,⟨Z794,Z1870,(R u50 Z2770 50),Z3829⟩,⟨(R (R Z996 u28 28) u52 52),(R u57 Z2080 57),(R (R Z3104 u122 122) u128 128),(R Z3944 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3969,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1102 u30 30),Z2185,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u71 Z368 71),Z4079,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2359,Z3500⟩,⟨Z665,(R Z1655 u128 128),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3710⟩,⟨(R u65 Z849 65),(R u101 Z1932 101),Z2815,Z3880⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3989,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u7 Z1145 7),Z2253,Z3318⟩,⟨⟨(R Z462 u12 12),Z4110,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1447,Z2380,Z3564⟩,⟨(R u7 Z710 7),Z1734,Z2683,Z3760⟩,⟨(R u50 (R u26 Z882 26) 50),(R u101 (R u71 Z2000 71) 101),Z2858,Z3908⟩⟩,⟨⟨⟨Z287,Z4009,Z287,Z287⟩,Z1191,Z2269,Z3351⟩,⟨⟨Z575,Z4128,Z575,Z575⟩,Z1540,Z2427,Z3614⟩,⟨Z768,(R (R Z1839 u44 44) u52 52),Z2753,Z3792⟩,⟨Z950,Z2053,(R Z2907 u128 128),Z3930⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4061,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1212,Z2335,Z3425⟩,⟨⟨Z602,Z4146,Z602,Z602⟩,(R Z1602 u91 91),Z2470,Z3660⟩,⟨Z798,(R u101 Z1891 101),Z2777,Z3833⟩,⟨Z1019,Z2126,(R u57 Z3112 57),(R Z3949 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3973,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1120,(R (R Z2194 u44 44) u59 59),Z3225⟩,⟨⟨(R u1 Z389 1),Z4089,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2367,Z3509⟩,⟨(R Z678 u30 30),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3716⟩,⟨Z865,(R u101 Z1937 101),Z2830,Z3884⟩⟩,⟨⟨⟨Z186,Z3994,Z186,Z186⟩,(R u71 Z1167 71),Z2257,Z3323⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z4114,(R (R (R Z491 u66 66) u73 73) u90 90),(R (R (R Z491 u66 66) u73 73) u90 90)⟩,Z1476,Z2386,Z3570⟩,⟨(R u7 Z723 7),Z1765,Z2693,Z3764⟩,⟨(R (R (R Z915 u66 66) u90 90) u114 114),Z2026,Z2869,Z3915⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4014 u60 60),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1197,(R u37 Z2290 37),Z3372⟩,⟨⟨Z586,Z4132,Z586,Z586⟩,(R Z1547 u90 90),Z2437,Z3618⟩,⟨Z778,Z1848,(R u50 Z2758 50),Z3820⟩,⟨Z970,Z2057,(R u57 Z2924 57),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4065,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1219,Z2341,Z3441⟩,⟨⟨(R Z623 u5 5),Z4151,(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),(R Z2485 u128 128),Z3666⟩,⟨Z802,(R u101 Z1901 101),Z2793,Z3841⟩,⟨Z1023,(R (R Z2141 u44 44) u58 58),(R u57 Z3123 57),(R Z3953 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3978,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1126,(R (R Z2217 u105 105) u123 123),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨(R Z410 u25 25),Z4099,(R Z410 u25 25),(R Z410 u25 25)⟩,Z1437,Z2371,Z3519⟩,⟨Z697,Z1723,(R u113 Z2624 113),Z3722⟩,⟨(R u50 Z871 50),Z1958,Z2839,(R Z3896 u12 12)⟩⟩,⟨⟨⟨Z247,Z3998,Z247,Z247⟩,(R u71 Z1174 71),Z2261,Z3327⟩,⟨⟨(R u27 Z509 27),Z4118,(R u27 Z509 27),(R u27 Z509 27)⟩,(R Z1497 u125 125),Z2404,Z3577⟩,⟨(R u71 Z740 71),Z1791,Z2700,Z3780⟩,⟨(R u27 Z922 27),Z2031,(R Z2883 u64 64),Z3920⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4051,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1201,(R u101 Z2304 101),Z3385⟩,⟨⟨Z592,(R Z4137 u60 60),Z592,Z592⟩,Z1582,(R (R Z2456 u44 44) u64 64),Z3644⟩,⟨Z787,Z1866,(R u50 Z2765 50),Z3825⟩,⟨Z982,(R u57 Z2067 57),(R (R (R Z3100 u122 122) u123 123) u128 128),Z3938⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4070,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1223,Z2345,Z3449⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4160,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u121 (R u113 Z2529 113) 121),Z3674⟩,⟨Z811,(R u37 Z1907 37),(R Z2800 u114 114),Z3868⟩,⟨(R Z1049 u5 5),(R (R Z2164 u105 105) u122 122),(R (R Z3179 u58 58) u64 64),(R Z3958 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
