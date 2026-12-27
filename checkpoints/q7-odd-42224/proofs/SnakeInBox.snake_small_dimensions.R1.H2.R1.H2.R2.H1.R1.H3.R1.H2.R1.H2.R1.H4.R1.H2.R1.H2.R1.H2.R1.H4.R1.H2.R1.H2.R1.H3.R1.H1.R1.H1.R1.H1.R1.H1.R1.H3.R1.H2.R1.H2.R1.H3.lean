import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2133730 : Store4 := (node (node (node (node (node (lf 286725) (lf 1477224663142154308) (lf 2105561) (lf 109962706092076)) (node (lf 46732801155093) (lf 1794259) (lf 3547567) (lf 15436734566)) (node (lf 24741763391493) (lf 139103322218653) (lf 3490121) (lf 24741763391493)) (node (lf 4362477613) (lf 16040960235) (lf 3408255) (lf 4362477613))) (node (node (lf 13221601413) (lf 1925325) (lf 17114816731) (lf 15033172020)) (node (lf 50031738740763) (lf 14564368585) (lf 3244315) (lf 50031738740763)) (node (lf 26940786663433) (lf 1144037465621479630) (lf 3244381) (lf 26940786663433)) (node (lf 11585104749883086422042) (lf 8389501005) (lf 327704) (lf 11585104749883086422042))) (node (node (lf 9664798852) (lf 14832738501) (lf 139105000063196) (lf 1597504)) (node (lf 990879889489035404) (lf 14832853147) (lf 3522857) (lf 990879889489035404)) (node (lf 129205167055019) (lf 876643) (lf 3506533) (lf 129205167055019)) (node (lf 175926223028256) (lf 69826438324327) (lf 94568469331996) (lf 175926223028256))) (node (node (lf 5436088337) (lf 6510223437) (lf 17249067233) (lf 15436636262)) (node (lf 53330676293657) (lf 68725718556749) (lf 3350935) (lf 53330676293657)) (node (lf 4228243499) (lf 13208400242012121219110) (lf 3539313) (lf 4228243499)) (node (lf 5704818693) (lf 974931) (lf 12482723880) (lf 5704818693)))) (node (node (node (lf 1597603) (lf 128107132035271) (lf 8523849851) (lf 123156845821996)) (node (lf 117108525670533) (lf 1531274456545771540) (lf 3195149) (lf 17047347326)) (node (lf 2751766533) (lf 139103053652125) (lf 3244363) (lf 2751766533)) (node (lf 4362477585) (lf 16040943787) (lf 327687) (lf 4362477585))) (node (node (lf 7231862348606289805445) (lf 1925315) (lf 9372081034554964132026) (lf 12482773050)) (node (lf 14631010459) (lf 15101272277) (lf 3490077) (lf 14631010459)) (node (lf 1333091880732508168) (lf 1585320401457348688) (lf 3342687) (lf 1333091880732508168)) (node (lf 137451504222362) (lf 8389500973) (lf 524312) (lf 137451504222362))) (node (node (lf 95118293082253) (lf 14832738445) (lf 69826975096895) (lf 14227767360)) (node (lf 6375596059) (lf 53332555817045) (lf 3391789) (lf 6375596059)) (node (lf 11068262641749675245580) (lf 15772475619) (lf 3424615) (lf 11068262641749675245580)) (node (lf 581699) (lf 140203773452463) (lf 10469531676) (lf 581699))) (node (node (lf 3422724115) (lf 6510223377) (lf 3187075) (lf 17047249022)) (node (lf 15033704592) (lf 105180088500219139439820828) (lf 3473729) (lf 15033704592)) (node (lf 11879702699) (lf 128108608643271) (lf 3449251) (lf 11879702699)) (node (lf 117111478853765) (lf 1007667) (lf 13422362664) (lf 117111478853765)))) (node (node (node (lf 1409359877) (lf 8560262138234951729288) (lf 8523833451) (lf 12482723892)) (node (lf 1261025489527668744) (lf 121510330785941) (lf 3260687) (lf 139652204838996)) (node (lf 11544076450) (lf 53332690034719) (lf 3178833) (lf 11544076450)) (node (lf 3959840787) (lf 8389501035) (lf 524295) (lf 3959840787))) (node (node (lf 1122313) (lf 6241787981) (lf 208915598884956) (lf 12482895930)) (node (lf 10477894764999764770828) (lf 6376104027) (lf 3211559) (lf 10477894764999764770828)) (node (lf 58827831877675) (lf 1585320401323032608) (lf 3473761) (lf 58827831877675)) (node (lf 69823350956079) (lf 138554371817676) (lf 647192) (lf 69823350956079))) (node (node (lf 9961593105864873607174) (lf 647239) (lf 14093884496544902398014) (lf 17046683712)) (node (lf 35736342749209) (lf 51133398294557) (lf 3391797) (lf 35736342749209)) (node (lf 130303739125901) (lf 7315677253) (lf 3391851) (lf 130303739125901)) (node (lf 1630403) (lf 7315529777) (lf 13892812828) (lf 1630403))) (node (node (lf 46730922074131) (lf 123709085524113) (lf 3285391) (lf 123158724870216)) (node (lf 15235113123) (lf 139103053766869) (lf 3178821) (lf 15235113123)) (node (lf 1450033) (lf 127558852821190) (lf 3391869) (lf 1450033)) (node (lf 954875284410613892) (lf 13651140118577370775602) (lf 15033172008) (lf 954875284410613892)))) (node (node (node (lf 4630618117) (lf 12175328519692063703106) (lf 16980599019) (lf 13422362676)) (node (lf 1261025489527668744) (lf 990909030104334484) (lf 3424537) (lf 138553901154406)) (node (lf 56628003282983) (lf 15101321435) (lf 3490133) (lf 56628003282983)) (node (lf 169328347742228) (lf 68726792478765) (lf 15435874311) (lf 169328347742228))) (node (node (lf 40134926082057) (lf 5167947789) (lf 141304224768221) (lf 126456320278586)) (node (lf 121506572230805) (lf 6376087579) (lf 3408169) (lf 121506572230805)) (node (lf 102816082665643) (lf 9445746397716005126304) (lf 3375461) (lf 102816082665643)) (node (lf 11732417495893935505438) (lf 8523735147) (lf 15435874328) (lf 11732417495893935505438))) (node (node (lf 1140957193) (lf 1695943) (lf 140754603163870) (lf 14228676692)) (node (lf 35736342732817) (lf 53332555767837) (lf 3522869) (lf 35736342732817)) (node (lf 1062944631225090188) (lf 195719646969892) (lf 3441009) (lf 1062944631225090188)) (node (lf 46734412161093) (lf 202317522141232) (lf 138548935098396) (lf 46734412161093))) (node (node (lf 29139004497941) (lf 5704933395) (lf 3416479) (lf 14228774996)) (node (lf 2751766563) (lf 139103322218709) (lf 3227975) (lf 2751766563)) (node (lf 4362477615) (lf 1925227) (lf 3506557) (lf 4362477615)) (node (lf 15503794375) (lf 16779067602) (lf 11543150636) (lf 15503794375))))) (node (node (node (node (lf 9518817198302440767492) (lf 1477220814650114056) (lf 1908953) (lf 11543371820)) (node (lf 29139004465157) (lf 1744981) (lf 3178761) (lf 16912449615)) (node (lf 3020234789) (lf 139103053717709) (lf 3539273) (lf 3020234789)) (node (lf 35737416572945) (lf 15906726115) (lf 3539327) (lf 35737416572945))) (node (node (lf 11074183301) (lf 1794255) (lf 17114816699) (lf 15435874356)) (node (lf 10404224882845128286226) (lf 1777877) (lf 3326235) (lf 10404224882845128286226)) (node (lf 26940786647049) (lf 1843297) (lf 3277149) (lf 26940786647049)) (node (lf 16778748074) (lf 8389500973) (lf 11543085080) (lf 16778748074))) (node (node (lf 24740957921293) (lf 15906480325) (lf 140754468831452) (lf 13422362688)) (node (lf 2214846491) (lf 14967070875) (lf 3195179) (lf 2214846491)) (node (lf 129205167022243) (lf 811043) (lf 3539301) (lf 129205167022243)) (node (lf 1441187619047604256) (lf 69826438291503) (lf 10469408796) (lf 1441187619047604256))) (node (node (lf 14026940553) (lf 5436448785) (lf 17249050849) (lf 16912449603)) (node (lf 53330676293649) (lf 51132995575837) (lf 3375425) (lf 53330676293649)) (node (lf 4228243495) (lf 13208364209366475784230) (lf 3359091) (lf 4228243495)) (node (lf 97926090784102505085681668) (lf 974899) (lf 524328) (lf 97926090784102505085681668)))) (node (node (node (lf 13020446852) (lf 128107132035269) (lf 8389615723) (lf 126455380754476)) (node (lf 10470203524) (lf 1531270608053633044) (lf 3162383) (lf 123159530176596)) (node (lf 29140078338053) (lf 9298167940976811344076) (lf 3260747) (lf 29140078338053)) (node (lf 3959857203) (lf 15772442795) (lf 11543085063) (lf 3959857203))) (node (node (lf 73735) (lf 1925339) (lf 2072701) (lf 12482797626)) (node (lf 14631256219) (lf 14564368585) (lf 3522845) (lf 14631256219)) (node (lf 1333091880732491784) (lf 1585320401457348640) (lf 3375457) (lf 1333091880732491784)) (node (lf 35738356244527) (lf 7315497005) (lf 548888) (lf 35738356244527))) (node (node (lf 112710479126669) (lf 15906480269) (lf 69826438225983) (lf 15033172032)) (node (lf 6375858207) (lf 68725987057755) (lf 3457325) (lf 6375858207)) (node (lf 11068532859376786292772) (lf 15504007331) (lf 3457383) (lf 11068532859376786292772)) (node (lf 680003) (lf 1144045712696983758) (lf 13087506460) (lf 680003))) (node (node (lf 10109185075051814354963) (lf 101553310987325458780586000) (lf 3195139) (lf 13422420040)) (node (lf 2617548835) (lf 105181121531399715726917660) (lf 3506497) (lf 2617548835)) (node (lf 16040468655) (lf 131407277777095) (lf 3187075) (lf 16040468655)) (node (lf 117111747289221) (lf 811091) (lf 647208) (lf 117111747289221)))) (node (node (node (lf 2483101701) (lf 8560262142083443769480) (lf 8523833435) (lf 524340)) (node (lf 153933775577108) (lf 990910679573217476) (lf 3326223) (lf 126458870415456)) (node (lf 11074289796) (lf 69825498701855) (lf 3391829) (lf 11074289796)) (node (lf 169328347856932) (lf 7315742765) (lf 1695751) (lf 169328347856932))) (node (node (lf 22541666164741) (lf 7315529805) (lf 1711436586065690716) (lf 13893058618)) (node (lf 85837127537679366701088780) (lf 6241869907) (lf 3227943) (lf 85837127537679366701088780)) (node (lf 10994520702001000833058) (lf 141302345474257) (lf 3490145) (lf 10994520702001000833058)) (node (lf 69823350956063) (lf 130307833036972) (lf 1695768) (lf 69823350956063))) (node (node (lf 1695889) (lf 778319) (lf 14093884496544365527102) (lf 1695811)) (node (lf 53328528793625) (lf 68725718605853) (lf 3424565) (lf 53328528793625)) (node (lf 130304007577765) (lf 7315431461) (lf 3285391) (lf 130304007577765)) (node (lf 1728707) (lf 202317522370640) (lf 116558702215196) (lf 1728707))) (node (node (lf 29139004465171) (lf 1008921229322190992) (lf 3293443) (lf 138551887888456)) (node (lf 124256223789219) (lf 121510733455517) (lf 3227973) (lf 124256223789219)) (node (lf 35737416622125) (lf 130857454854342) (lf 3416479) (lf 35737416622125)) (node (lf 1630279) (lf 2056419) (lf 15435874344) (lf 1630279)))) (node (node (node (lf 4630683653) (lf 1695949) (lf 16980599003) (lf 647220)) (node (lf 1269787) (lf 990910679573102740) (lf 3473689) (lf 139653412798566)) (node (lf 10846892702916925472774) (lf 140202833862875) (lf 3539285) (lf 10846892702916925472774)) (node (lf 1531963) (lf 1024109) (lf 16912449543) (lf 1531963))) (node (node (lf 79791760533807327459983364) (lf 7315628109) (lf 1153060609606910172) (lf 138550948364346)) (node (lf 720662262378037388) (lf 104576584825608357357961242) (lf 3424553) (lf 720662262378037388)) (node (lf 102815948431523) (lf 9445746396616225063072) (lf 3391845) (lf 102815948431523)) (node (lf 11732696719070832476190) (lf 8523735143) (lf 16912449560) (lf 11732696719070832476190))) (node (node (lf 3288473613) (lf 1827023) (lf 140754603065566) (lf 15033172035)) (node (lf 53330676293661) (lf 68725987057741) (lf 3359035) (lf 53330676293661)) (node (lf 1062946280693858444) (lf 195720318058532) (lf 3457393) (lf 1062946280693858444)) (node (lf 5167980613) (lf 202317387923504) (lf 139648446742556) (lf 5167980613))) (node (node (lf 46731190542357) (lf 6107586579) (lf 3449251) (lf 15033172047)) (node (lf 29140078338083) (lf 123709890928797) (lf 3342663) (lf 29140078338083)) (node (lf 35737416605737) (lf 7449976939) (lf 3539325) (lf 35737416605737)) (node (lf 1035941177416278210) (lf 8523800679) (lf 102266124582956) (lf 1035941177416278210))))) (node (node (node (node (lf 1335429) (lf 1477224663142154248) (lf 17181769944) (lf 13892943916)) (node (lf 46732801187861) (lf 51132995510293) (lf 3227913) (lf 16913129596)) (node (lf 29139809902597) (lf 121510330736797) (lf 3162443) (lf 29139809902597)) (node (lf 4362477609) (lf 15906726059) (lf 196615) (lf 4362477609))) (node (node (lf 13221666949) (lf 1925327) (lf 16846250171) (lf 16912449588)) (node (lf 10404368998033204142098) (lf 1843417) (lf 3391773) (lf 10404368998033204142098)) (node (lf 1333091880732508196) (lf 53332690051153) (lf 3277151) (lf 1333091880732508196)) (node (lf 16778748058) (lf 7315497005) (lf 426008) (lf 16778748058))) (node (node (lf 9887797112474236461060) (lf 13758931085) (lf 2089087) (lf 647232)) (node (lf 4228128799) (lf 9224371956933029675162) (lf 3244331) (lf 4228128799)) (node (lf 1053937981860438178) (lf 7181492323) (lf 3359079) (lf 1053937981860438178)) (node (lf 175926222913568) (lf 140203773485287) (lf 102265050841116) (lf 175926222913568))) (node (node (lf 11879587985) (lf 6510223433) (lf 141304291885280) (lf 16913031292)) (node (lf 87046200935750735069642768) (lf 68725718556701) (lf 3408193) (lf 87046200935750735069642768)) (node (lf 7449468967) (lf 13208400238163494748198) (lf 3228023) (lf 7449468967)) (node (lf 117111747322053) (lf 1007715) (lf 548904) (lf 117111747322053)))) (node (node (node (lf 1089541) (lf 8560262142083443769540) (lf 8389615707) (lf 138550008840236)) (node (lf 14228299908) (lf 12544200348022960848916) (lf 3211535) (lf 126458065109076)) (node (lf 3557138469) (lf 1826911) (lf 3293515) (lf 3557138469)) (node (lf 3557187619) (lf 1941613) (lf 425991) (lf 3557187619))) (node (node (lf 319495) (lf 1053962173398220994) (lf 1711436586065690716) (lf 13087752250)) (node (lf 1286173) (lf 15101272265) (lf 3178785) (lf 1286173)) (node (lf 1400875) (lf 12986944728738600452128) (lf 3408225) (lf 1400875)) (node (lf 35738356244511) (lf 139104127639725) (lf 1597464) (lf 35738356244511))) (node (node (lf 95118293049477) (lf 1695823) (lf 14093884496544902529118) (lf 15435874368)) (node (lf 1318945) (lf 53332555816989) (lf 3522861) (lf 1318945)) (node (lf 11068532859376786243596) (lf 15772442787) (lf 3539303) (lf 11068532859376786243596)) (node (lf 811075) (lf 1144045712696787118) (lf 109961632350236) (lf 811075))) (node (node (lf 1220629) (lf 123709085556937) (lf 3227907) (lf 13893173320)) (node (lf 11476967587) (lf 139103322218715) (lf 3522881) (lf 11476967587)) (node (lf 16040452267) (lf 1071984270166999238) (lf 3219847) (lf 16040452267)) (node (lf 954875284611965122) (lf 811059) (lf 1695784) (lf 954875284611965122)))) (node (node (node (lf 4630585349) (lf 8560262142083443753096) (lf 8523833403) (lf 548916)) (node (lf 153933305774088) (lf 990910679573217428) (lf 3490067) (lf 138553498501216)) (node (lf 11544076420) (lf 12913153249393756454942) (lf 3424597) (lf 11544076420)) (node (lf 169328347856916) (lf 8389501035) (lf 14227767303) (lf 169328347856916))) (node (node (lf 40133852209157) (lf 6241755205) (lf 208915598770268) (lf 116560715481146)) (node (lf 10478164982626875818004) (lf 6241869851) (lf 3309863) (lf 10478164982626875818004)) (node (lf 10994736874783114616866) (lf 9445746397716005191888) (lf 3514795) (lf 10994736874783114616866)) (node (lf 69823216705583) (lf 1957999) (lf 14227767320) (lf 69823216705583))) (node (node (lf 13825851536) (lf 909391) (lf 14093884494345342271550) (lf 1695939)) (node (lf 35736342732825) (lf 53332555767885) (lf 3473717) (lf 35736342732825)) (node (lf 792728653582860428) (lf 195720318304324) (lf 3375473) (lf 792728653582860428)) (node (lf 1859779) (lf 202317522370608) (lf 123155772080156) (lf 1859779))) (node (node (lf 46732801122323) (lf 1728595) (lf 3326211) (lf 139651399532616)) (node (lf 1351717) (lf 139103053766813) (lf 3293509) (lf 1351717)) (node (lf 35737416622121) (lf 15638257865) (lf 3441021) (lf 35737416622121)) (node (lf 12027628456416746422278) (lf 2056403) (lf 16912449576) (lf 12027628456416746422278)))) (node (node (node (lf 4630814725) (lf 1679555) (lf 16980598971) (lf 1695796)) (node (lf 50029859676187) (lf 122060287918278) (lf 3490073) (lf 139654889193596)) (node (lf 10847144907794593103878) (lf 17114603743) (lf 3359067) (lf 10847144907794593103878)) (node (lf 11585104751532957909034) (lf 893005) (lf 17046683655) (lf 11585104751532957909034))) (node (node (lf 79791760605864921497911300) (lf 14027432133) (lf 140754468946156) (lf 139650460008506)) (node (lf 990879889489084556) (lf 14967087323) (lf 3457321) (lf 990879889489084556)) (node (lf 129205167038635) (lf 1859683) (lf 3424613) (lf 129205167038635)) (node (lf 1441187619047604256) (lf 7449927727) (lf 17046683672) (lf 1441187619047604256))) (node (node (lf 2214731785) (lf 1958095) (lf 17249067261) (lf 15033983072)) (node (lf 35736342700049) (lf 53332555702301) (lf 3391803) (lf 35736342700049)) (node (lf 4228259887) (lf 1892455) (lf 3482023) (lf 4228259887)) (node (lf 5704851525) (lf 1007735) (lf 11543085096) (lf 5704851525))) (node (node (lf 29138736029701) (lf 1745107) (lf 3482023) (lf 15034081376)) (node (lf 3557072931) (lf 139103322218701) (lf 3408201) (lf 3557072931)) (node (lf 3288703017) (lf 7315742763) (lf 3359103) (lf 3288703017)) (node (lf 1646665) (lf 205617131085926) (lf 11543248940) (lf 1646665))))) (node (node (node (node (lf 1597573) (lf 1477224663142137864) (lf 2056315) (lf 116559775957036)) (node (lf 46732801122309) (lf 1531274456545771588) (lf 3178765) (lf 17046683727)) (node (lf 3557105701) (lf 139103053717661) (lf 3195211) (lf 3557105701)) (node (lf 3288670225) (lf 16040943843) (lf 10469212167) (lf 3288670225))) (node (node (lf 13221798021) (lf 1794243) (lf 16846119099) (lf 17046683700)) (node (lf 120409073885339) (lf 1777865) (lf 3440925) (lf 120409073885339)) (node (lf 10920688686960707141640) (lf 53332689952801) (lf 3318163) (lf 10920688686960707141640)) (node (lf 137451504222362) (lf 8389501005) (lf 12482723864) (lf 137451504222362))) (node (node (lf 9887797121270329483268) (lf 15906611405) (lf 69826975227967) (lf 1695808)) (node (lf 4228112411) (lf 1810525) (lf 3309867) (lf 4228112411)) (node (lf 1417261) (lf 6913024035) (lf 3408231) (lf 1417261)) (node (lf 565315) (lf 140203773485231) (lf 10469507100) (lf 565315))) (node (node (lf 14027071633) (lf 5436416017) (lf 3162371) (lf 17046683715)) (node (lf 123705863938193) (lf 68725718491165) (lf 3440961) (lf 123705863938193)) (node (lf 7449600047) (lf 13208400242012120989734) (lf 3252619) (lf 7449600047)) (node (lf 112713432342661) (lf 1007699) (lf 1597480) (lf 112713432342661)))) (node (node (node (lf 872488965) (lf 7969930299079227113608) (lf 8389615675) (lf 139649520484396)) (node (lf 18143619751945) (lf 1531274456545656852) (lf 3244303) (lf 138552693194836)) (node (lf 3557072901) (lf 69825498701915) (lf 3342667) (lf 3557072901)) (node (lf 3557187603) (lf 893035) (lf 12482723847) (lf 3557187603))) (node (node (lf 581639) (lf 5436448837) (lf 208915598884972) (lf 109963645616186)) (node (lf 51129505521685) (lf 1794139) (lf 3162407) (lf 51129505521685)) (node (lf 32438747504683) (lf 1585320401457250336) (lf 3440993) (lf 32438747504683)) (node (lf 69823350956091) (lf 139104127393965) (lf 13422362648) (lf 69823350956091))) (node (node (lf 112711552966797) (lf 663631) (lf 14093884496544902529086) (lf 16912449600)) (node (lf 35736342749213) (lf 68725718605909) (lf 3375413) (lf 35736342749213)) (node (lf 130303739125925) (lf 1053968771877191842) (lf 3359083) (lf 130303739125925)) (node (lf 1614019) (lf 7449976913) (lf 10469629980) (lf 1614019))) (node (node (lf 29138736029715) (lf 123709085556881) (lf 3252619) (lf 116561655005256)) (node (lf 15235063971) (lf 123709890977949) (lf 3547567) (lf 15235063971)) (node (lf 130853696299178) (lf 130857454854370) (lf 3375485) (lf 130853696299178)) (node (lf 918844288368394372) (lf 679987) (lf 14227767336) (lf 918844288368394372)))) (node (node (node (lf 2483134469) (lf 745549) (lf 17114833147) (lf 1597492)) (node (lf 153933775577096) (lf 972894631594852500) (lf 3408153) (lf 139653010145376)) (node (lf 56627600613411) (lf 12913288357382577569822) (lf 3473749) (lf 56627600613411)) (node (lf 1387137825643986964) (lf 7315742765) (lf 15033171975) (lf 1387137825643986964))) (node (node (lf 22541666230281) (lf 7315497029) (lf 141304224768237) (lf 123157785346106)) (node (lf 10478164982626875768844) (lf 6376087635) (lf 3375401) (lf 10478164982626875768844)) (node (lf 10994736881380318601250) (lf 9445746397716005191840) (lf 3539297) (lf 10994736881380318601250)) (node (lf 69823216705567) (lf 7449960551) (lf 15033171992) (lf 69823216705567))) (node (node (lf 1187857) (lf 1712335) (lf 140754603163886) (lf 14227767363)) (node (lf 53328528777241) (lf 68725987057749) (lf 3506485) (lf 53328528777241)) (node (lf 1062946280693907596) (lf 195720318304292) (lf 3408241) (lf 1062946280693907596)) (node (lf 1613893) (lf 1657385143260282928) (lf 126454307012636) (lf 1613893))) (node (node (lf 15944596496389) (lf 6107603027) (lf 3350935) (lf 14227767375)) (node (lf 29139809902627) (lf 123709890928845) (lf 3162439) (lf 29139809902627)) (node (lf 3288719401) (lf 15638249672) (lf 3473789) (lf 3288719401)) (node (lf 12027736546106338197510) (lf 1859795) (lf 17046683688) (lf 12027736546106338197510)))) (node (node (node (lf 10000343173) (lf 1794253) (lf 17114816747) (lf 14227767348)) (node (lf 50029859659795) (lf 15101272277) (lf 3522841) (lf 50029859659795)) (node (lf 26940786663461) (lf 17114587355) (lf 3473755) (lf 26940786663461)) (node (lf 11585104751532957909018) (lf 892973) (lf 10469212184) (lf 11585104751532957909018))) (node (node (lf 110510650499205) (lf 15906513101) (lf 140754468946140) (lf 548928)) (node (lf 990878240020267148) (lf 16846135515) (lf 3506473) (lf 990878240020267148)) (node (lf 102816082649251) (lf 843875) (lf 3457381) (lf 102816082649251)) (node (lf 175926223028272) (lf 8523735087) (lf 10469310492) (lf 175926223028272))) (node (node (lf 5435957257) (lf 1712209) (lf 141304359002337) (lf 15435874371)) (node (lf 53328528744465) (lf 68725987057693) (lf 3277119) (lf 53328528744465)) (node (lf 3154468903) (lf 13208400242012121219142) (lf 3506545) (lf 3154468903)) (node (lf 5704884293) (lf 974947) (lf 426024) (lf 5704884293))) (node (node (lf 46730922074117) (lf 14698586323) (lf 3514795) (lf 15435874383)) (node (lf 29140078370853) (lf 123709890863261) (lf 3424585) (lf 29140078370853)) (node (lf 35737416605713) (lf 109412288176133265261609002) (lf 3383707) (lf 35737416605713)) (node (lf 44535120437257) (lf 2105577) (lf 13087637548) (lf 44535120437257))))))
set_option maxRecDepth 524288 in
private def p2133730 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x96c16147db87760cfc1b047d9863a0cda1b6c1f906d9124624880508633063c0c6810508dd06e622783d502ee11341ea80cb030e0c640dc47d781021b22235c46b0005136e2bf84da8fab0fb41ab47d387da065a1f8c57f07e11f4609d81a2894310940d1446d800611b425047cf87ee0dba3e6c30d05391f2e24b8092857f0afc15e84588e871d0c0ca4249848e09240ab47c988621f1e36581988e571cac21847c5884a04f40d147c3820e16823e0c3b507a512b6028848b0ad612b21e2c3c508ad1efe20484308aa71414278431986320142248c55309211ef615f82c1034907c60e781f08f7707e414e47b9832e12f409247b784ba09641b9438988120e2236fc3b50dbd1ed60eb820c8f6715d421847b188620f9c143474d87c60f843d644d3832a0e26269874d086105161c481448f5f102422844678ad6119c00144f38ace13ca242c56709091eb60ca85638ac60a223d5c2df0861143e28782188f5309f414b46d181021b423d3c107025514ee2b9853a8da3026436881948f4b0e3422047a38a5e0cc23d0c4d106ad1e7e16b82888f3b065c3a1c3ef05111c3e08a84bd8e1e12f2395c74305111c6621786eb07b514fe21684d18e3214fa24fc39b085d12662b4849888f3105c31384170d5e118c34b8651083a18f40c5806d032a134423c84970ed216f2240c481093d1c261518294891b123402846af882e1a2420c866903421a44357872b07ea1c24121879c8e13105c0d086910cd21a24384479d85460a4a3cdc6a709f91e6619f835e8f2f038434b479586ea10123c9c04f02b11e4606681c488fb11f425e478f80a214442b5848a8f1b1aec09544bb8ad212ea3c5c4630d2d1e2609581c30d771aec25d478784ca038410381c30f0b1aec27f478384ca0cc2284c50904311e0606a81c08eff026425e855d09351db61ad86ad8e1612e20d0c4170c4e19a4344872b03420e3421b83af0eda183c26a810d08fa14fc35186750ef20dd435683568d4707741ad41a1834211e43bf44dd806204aa0d0c4170d4610e420e863d0cd21a2439586270316101c26884dd0d62065407a810d00da021430781a10bb51dfe20b86270ca21a8c2318697092e16f43bec0810ed3038404946ad867e1a6a351c4170c4e1da420b84190cd21a2435686a30bb51dde19f839f06ad1ab620b841d0c7a19a4344862703160654268847909ca19443bb86ad0d2d1dee1ac83eb05151dde06d87768ef30a9c20247778bee1dd60c281c48d471a8c221477381ae1dba3b8c2a508091dbe01c80988edb107420b863d031619a4344872b075e1b34307476b81020a2a3b4c0810b79068602780bf02b2026c09681a08ecf0ebc2214101820204aa285c52308e30864238850a8ecb013c0ad449d8a6a12720dec093037a1d8e35d84988ec304f40ac475f84ca0812356c443087a1064356475d86b61d6e0868571820e177229dc53b0ae21d661ab83e5085d1bfe1f483e30dfd1d5e07086f3085d0456040819882230444002811489bf0b04054446980c20494095816300a2122c23484ad0a22039401c826a837701440dd83198922154c26f428186320a0414e475584fe0a4a282c4690a0a08623a9c33f06ad1d460c4826907b51d3e204842e8e9b15a42ba474b87020f340b681a288ab0fdc1b842c385860c82229c45507ba114a3a4c3e307d211423a3c3e507d20d643a2c6b503251d0e2ba85158ad214523a0c3e908611cfe02a813903451cf613b82cf0519141e1dd83d28953141c10c447f88fe12a239dc45d087d1ce622f8737863a116239ac1f90c451cce09d81a68e630c1c13e82948e5f0eec1ec472d87ee0a52395c419083608b237ec6e70add151637e85448e53158c145472788ba1012392c703038912962b984a48e47071438181988e43090c120843a8e3f105c21d471d88120ea4217471b881e10c238cc55d0aed1c5e26c81968e2b073c0e882108e27065c388c6b506b11c3e23e84d48957120425544cb8aba132a386c5570e1715cc29d423d8426084411e81f08e1310f422184190d5d1c1e16f80b68e0b07e41b844c98ae61322362c6c50a751c0e35384e4898715b426146598cb2002a380c67900a914f62b4853c8c5b18b400546ff8dae06fa37ec57f0aa91bee0288219091a15b428346f989da071237bc2fb05291bd6183843e8de71b040e246f189d614ce29a85328ddf0cac376c5710ae614b2375c6bf0aad1ba637385548daf113c2bec6d70af915262b485488dcf15fc2be46e5883a0fe2371c3bb07a91b8606a81c48dbf0c3422646dd860e110236dc27f07f11b661c6843c8daf15fc27146d5832a136624084d88da709f414e46d189a215cc24b45638a32135a241c2e508610fc62b183f0807b014401e848b0ad6120a249c4fb08ef014423b84928d9f03fc0c946cd821a064a365c47b0ae9146623f85188d93062c0ca46c381c21b0a363c6c103811b162b984e48d87070421886c189ca1afe2b985708d7b15fc2a246bb8ad2139a35cc00300a211ac2b6848c88df000c236c46f08d91ade1ab86b589aa1ace2ae853e8d63062c0c944ed890213b2357c2f1060608b2289c5730a251ab617682fd04591aae001821908da159c28446a985f210ea23dc47b09a51a9e2b984d08d4b039c02a42298452002a351c2f5061208b2350c26105ba0cc234fc181037d) (ReplayFast.packedGroup 6 0xfec40f83d9089a0fc40db825f061a200c13c83390afd20fe36481af0e5d1f8e38181be8a4f001c29347978cca02040c2883b01c203543cb858f020e1d8c2fd8115073e1354353847d09961acc28684e5029a1d741ed81bf047208b204ac02b01291e5e0c280810d921354353850d09ca06fc0d781a108760e341ea83b508ae1f8c3cb483d80721e9a41dc1070e4520e625e812a906f1c943644829835e1b24070872f8e060702332c081105219943fd85910c7e1914314841503161cbc0bb81871072041c0cb84cf09ae135437385190d661dec0ee81df0c860dd4326833f07760fec41b48398e5e05f42fe818702ee062c0408107032e135c26a85190d661dec0eb81e103ba190c0c58197099e1b9c3fd84150c8a18fc2c88463054e20ec3268809107206dc239483b83f2084440d820d00c611041d7825690730cfc1dd83fb105d1cbe0c587fb082a1994322863f0b2202043978107032e1ee426784d709aa1b9c24e851908fa1acc40087a70ef600e40ef864306ea193419f83bb07f6046441bc357089a0e3c401472f83161fec0408107032e135c26a851908fa1acc28687a70ef600c401c81d70c860a9c108821503f2097c397864c906b135c419c49d012520a622e8463010206143cb8637105218f2418c4e30dce114a417c4f70ada07d40cb835f092a1352416c0ff0e4520a607086310c56163c0c280810efe00cc01b88290ada20ac41081c2905706c40d9847290530204083819709ae12743b4477f8efe1e9a3cbc6c90d4e13940df81c5035e1e5a27ec70b09f91fce35983588abf157c30987f30c21209e07081c48fe71fcc40747f98c3a1fe2412c10306ad1f8e15287e286ef0d741bb481981c203542ea47f3830a110c21f838d0d5e06bc3f285f90fbe204427486230a1a1fa430c87e107b6188412f82a506751f9630e843f0836106422187e5075e1fca3f0c18501c21f840e1455f90321842142c26507b215842ac855f09020a1240cc8190c251c3638683d490470c8414e481d80f60b641444819901e206440e482189ce12643b4481f882a202240ec18508ba189c408862290330614231862101c207143f0861906ea20623f0c4eb0a66139c27f84990fc120660c2845d08c607e4310862701c206bc0e184e90a1a20641c6844110370fcc1b8481987aa0ed41b94817825600c41b88211067a075c1ac480f8b4e169440785a8902b07741ac481385920b54287480f901e06143e186b109aa1a9c28684e5037e06bc2de81a10876115c1c683b507a9204620a81af037e15f4404480f88ba16a42de81af030a06fc27286a70f861ac2406c3b90951202e0eb81f3040120261fd83bb089d201e27f85588c5b001c316480586ea0dba401c30f06261bea400c03701be02623ffc03902551d8633c87e50ec113e600384f88ffb05f4095479b832e1e6c10347fb88ba19423fcc009000e152a3fbc2a70c851fd600480070a9d1fce004854a8fe310fc20d8443075e0eb432387e50012153a3b1c6330ec51fbe3ef87ed89ca1a9c36747eb810206523f4c3750ef11e1e01c81850f0d1d8e3f287628fcf098437d47e5887e110c20c841b075e001a142c4ff0a660a123f1c38d0676097c1ed47e181c20a1227cc00909f10a1601c82650ede081c14283308fbf05ec0df47a3801215423b1c43f0886106420d83af0c5b002431645278012149a3afc0390ebd1d8621f84430832106c1d7874b8012196235cc52504e519a618684588ccb118c325466182061d4a32ec0d70ee6099424c87a28cab05f41ed41f784a2124c0fb464186ea175a30bc38d06ad17fe3b180988bcf0b7c06d80b48b9717ac2f286b88b5b0fd414a457f8cb619ec2cb86b88ae705e41c886fa8763009c1d8815a858b04ec250800882a3109c162414f82a2053c014456d831a063c237456b8846068a2b4c34307e1159e21a842f05a60b9c20585088acb0fd414b44e1820e16fa14cc1cf053104e609c813b09c201522aec46f074e1422234c647027a001c09d854e845b031423441fb84b207ea0fbc25103ed07d612881f483ef07240fb41f5839207d2004c0090459001e003822c80171974005455b8cca002a2a8c5ad0015153e320800a8a97185c00545358cc2002a293c5cb0015147e334800a8a3b179c00544f98bfe002a270c6550015089e113800a83a3074400541d383a6002a10ec21d0015073e0e7800a83ab0754005447589c211d2251c4e10945086629382188007149c00144f58a4e13d21fec56707f912ce2b384b289ef159c27c44a98ada12a2235c56d08d512262b6848880a315ac02844af8ad612ba277c56b09ed130627784c0899b13bc26644ff8ad213fa247c573091d01ae29a806a8a0314d4280450d8aba156a24ac55d0a950dfe2bf837e891715fc24543fd8aca0ff21bfc54f06fd123e2a8837e8577147c15d448b8a3a0aea10cc50d043101ae24a806a80a3122c0284473891e0142001c473000511d623a800288d3093c234471584ba1d2a11ec715047900f6015803c862f0eb43b0411d805a047208dc02d02350c56129831684e7094c18a41e3838e078a01dc02b007507de01781f683eb00bc0fa426b849e09aa12bc25704e50c8612d832083db073c0f641ef839e07ba1e5c25d07950f3612e83cc869f07541a741fb83a207ea0a2c16d02891f7605c84de8587)) (q (ReplayFast.packedGroup 6 0x1064316823f0676060406681c509ca13a4385850d0eba210c0ee88b091bf239431a88dd071a18a431982fd06020bb42e2862d075a17ec473862f03ba237c2a1875d8eba184246fc8df0bc123a6040810d0331237e24088de91cf0dd42f0863902060cfc1ab85a70a8601ec26c81990c21239623182f911ba100c21f863307ea106c20c8293048618b246ec46311b91416040850491c7118c3b848e187e2133a46fc8ad0b4d2376319843d0886106c20c82fd0c59236e20c862c91b30c344614433887a110c20c843291af03840c2803904ca026424d84990a1a139c29783d90386112c19748d5804a0752219c63305e210ca469c3b511a3117422b48cf85f2118c21f48cd830a1ffa465c8c70389232615182968f1b1e340e24433860618b21ebc4330dd60f5a463c50d09d123160e087030fad230e15186d2918301f439181c5002617fa41ac8350be912560e1849509d11ca6456849909ce1b82282c1070a0a0fb41f58729032d20d603d86250c9e041c06a8835022922fe35a8114911703e44454505820e1412249c36106be046424981f4917b0a4c14a88a3804a07ba2b2c565048216b203bc03300ee02621cbc39711451bce37984349177113437483d2878f0f1c22b48b98e9e22de37583d482cf0e6c083811509aa1a9c23d850d09ca15d40b348b5893214ba459c4e50d7e0e6c21a48b18c5e0dd431c48af833a0ea4454c6b30aee10ba251c42f0dd60f4a1bec39b020e10bc3658192851f0e6c45441d9851e21240ec86fa833b0ea441240a5833a067c1be80a50946143a456c07b01aa1dba3ecc461054a1f62370c1850dc122ae30c83750c451b0e16b86c29153103c0c28756914f07e433848a582f61d5a451c3411049030e0d681c10186067a450c17b104d227e0ba81b1037d13de28484f703e92276261848c91370d2c1b74167830a0f5444c842f086a07140df840b081a0b8406881670df506460c8819c9133060c285c0dd03890ba628582e8912f0b841d0842c90f3072c0e3828686870d0c43c4095812a218c37d43b7876e0d7a080c0330201225606881c091270374239489180660424095488f825603ac09441238246025a446c11d025108b6425822d073a12a2445c39d071e0d4c287847504f201c41454191832211ba3c7c78f04d522263428009000e156a443c0e1038122160d78883830a06fa440c4f308e51d2e33c874a8f47106c20c85b3000e1e8a43fc41908361fd23f8c7f10bf921f60be81850bf921ee2b6850890f303e41ab4877831a063c082846f10551e8e2d9841908361e8a3a6c3db0e9a09a4246452390c20a2411a85228fbf06bc3ef4875883602aa439c2c9065521c6127825507b108c6118822f051d21be3b4849d09d60702436c1d303aa0fe2435c17702c6059c092835307a921a60bb83d907b605941a9812490cf093c129832e846b0a2411a828a8a4711c429182ea90cb12c408e48638396071c14546b981a206b40e0449189221ae2430c27705620a2241bc27705920c3c245480d84aa094c22647c1839607341f8474d87b60f54130880c836b10540da83bf089d08b6425835b03be12a201ec22d007a17d215ac5ed05691b46040883e807b178401e85de866f0e74284403d8bde00f42d042b5800e002428e403d8102178c43085e50b1217ac01e85e910c617c41528337061a0ad418e85f6856b020436486a709ca135c28c84cf0dce136c0c58415035e20fc0df845108a6067c06880dd02f20f843a683b9056a123414581d9095100f604085e310c21b2426a850d099e1b9c2f581fd054e10141ba85f3007a17c419d825f0da217dc0d0843b08ae0e343e046d1835e207a01ec0810d921a9c27284d50d66135c28c818b01c220dc36881c1031205e40d6803d002a043c3bd486381021b2426b853301c2099441f832f0bee0684334486188c611742f888290bed21661cf83da845b08b442c485f81c207042738499012d2176152869490b318ec2dd868f0c4a020442c864f030a1b2441b84d50d4e038423e84e5037e06bc34e8695020e1ffc33982ad0fb121662dd868f0c4a020431d88590d3a1184327869510b70614070883690b316ec3478625010218ec32787e3830a1b240d787e290af0014046485589660472428c8510329214e1dd83fb0899214626b80d71065213e41a8196909b0234060484b871e0d041ab484984ee0b24144484787720e3c1ea484580f6024a420c533097d19961ab833d06dd0ce637483d4845b0ce431a85b50c3e19943248635045a16d2407c70303251d2e003874a8ec306bc3c0422d8c3e062c2ca81850ec2181c07f839f0d9e1354353847d09961acc28684e5029a0d6c1ed81c5037e08e407080d504591ee61da84568f2f01e406a88368ccb118c324868b030a03840e284e50d4e157e08386b08aa7154c0f143398672157a282c3590a86150426c8519032e0fbc3b54131829a052c02281310a0a121a19cc80f0f2e1ee419c817d0bf90ce640780810cca1e5c3dc81070332135428686b308fa133c42087ff067217ec317839f06ae0dd419f86389087110c21f838d0dc61aba420c5fd01fe05f408a84d508fa1ffc3bc86428feb191c3fa47b98cca1fc219cc6e7020e062c322863f0b2202043dc87a7006600e401b864306ea193419f8119022e0d5c1c6839d071e10ec20386af0776) (ReplayFast.packedGroup 6 0x24a608383e9032611ec273862a9207041c32b86770b2a23cc272862a91f3102447b874f08620e9c16586fa91e71a9c35f81990326240c4a244ad820a03dc23740e5895a039246fc3b909ed218e35686a2906f19cc42185ba82a3029c0a84523806e20da27bc8630a450ec60f583b08393072427b41b9901a06e2146c18911f1076614681d8906f09a446f452384a6148a1d8c0210761200e12a88f28fcf093c3f3463384a6200a27bc25309ed18161fb88d488cf071c23345cb8b12172a0fbc413106d00be01781f689f3181427c462d8c6618b2405c425125113ee0df81c50356038c23943b78d12001c405427984ee09e423a84fb0a1e07d41db494f897a064a4a6c13d034d252e1d6843c90171a24004851e8e8f0e6c3a346ed89be1102145c08103ba0a2a27fc7a507a913de18784f6892b0994204839b085a1bb42ba85770af20c4c27f850d0a660f4c19883b9077e037c24a432183fa0a8c13e832110160a4a190c2a30641235614988d505291dde08687769293230c411821f057a22f24a3c2a30b69251647b862e92870f7421745458a8a0f4a3d8c5130d7e1ec22e2c297052a075c16385c506a91bae1c383f88dbf0e6c16b83d50dd610b21b6c1f906da1b7c14e43c387f606c41e1844e84af08fc12b494181b6167a19cc40907360ce249fc39b117124f6163843e83e3090c0f8493b8c1a117430749398c92060430349378736244c499493583f20842499c39b0ea524c61fd87da851b072c0e3828c925f0c6c496c42108b11cbe3978198914f229c2db868b108617c2054c0a9034d1eae04280790b69174620487aa8a4f1744293492b84fa0a7c17c88bc925310742138888924f041c0c7806f032d18ee1dd836085a70b4c31d4925821a0ea40c983e9085d1f4e149829503ae01b43e9835888cf119c27881e292470d641ab823703c51c4614a829300da075c388819892430c7414e491f81fa043c2b6846b123b01cc0ca491b832624661f68358922f041c1ad491583f20dca384c27d0e110e662058399085d14962308404862b149418a491389a21d3a2b9c189074215ca46fc0df030e237a483c195120e10c2488c1d700620842487c0e105ae0caa486c2cf0df5201e1ed8807040d242e0368090867320241dd833892131afc25c44fd86aa13f4100463b881a10c2317c431085e08ec1658508864f0c9c3084549836622a2193c5e10c52169c193863b0a92061431780390fa9241e03682c7052924160cc8193120701f42b648a9891a11cc235883d8ada01bc0ca47d58736041c3d384b90d4e1dd638586358faa064a2a4c8a90c6a1dd441e86370bc218a4193863b0ec6152431c483d8c5217840c285a7064e18ec45486350eea03840e284e50e1620f431787630c7224061cd88ec907b061407081c509ce12ec41e456385ae158a454c5a711520c9c31d89010ac702042b1857b0aea136428a87428ac702043a084310fd60f9c2b1490185ae0a9431b48a98eea10142d386290bc222a431c83270c76041c19f811509aa1acc1cd835691530dd431781070e1d1d1e083835b0e8e22a247fc107033123f6083812491f706c40d986fa91ef0e4447b48f982f215cc37d88f7881610ba479c3bf07721bea377c6ef086110a610f8221069610a41fc47758eea18a240bc39b0e311e660ca831903311c3e38788cc8eeb169c3ba863701c20c9c31d839b0c2217840c28107038a1d5c27283e90d4e064a3bac3270c760e6c230863d08121d3c30885750bc214f408387d506f91bf61cd86fd0e9d1bb621686ed06511bc61fd83bb0f3115261cd854884d707141ed80dd04d518ae07087748b8b134421a458f87361d3a2a4c33f030a152429e8357020e18422a4c5750ab20f541da83bb0c7a1184217840708ad10ce19f88ae865f099419744039196221a193c4030c5210cc22e8327080218f431b85e10c22169c46b806d010201e431a87310b890c9e31484030c6e17840c285a701c20c9c27381c4864f18a420186370866117431e83270b4e03840d881b30c5e17840c2858f0c5618c425d853d0a921bc431c83bb038a138c27486e70a1a0f641fd83bb04d2098424983e5068a200c22643278c5210cc31785e1030a117431e84030c6e163c31885a711b6138c27284e709d21b9c38584bb0a1a1bc431c83bb07f6202422983d907ca0c4c19346f18c5210cc0c2840107fe07e440b8611020e1782243c6f1065d0116028848700890c8613e88c3052a0a4c1908025043e07ba208c41111e50cde1c783368df31be429b48f584fa0a4a479c4130df51c5e281806d0e2d125640181f703b60802193c18504d20c9c24a849291e30d241fc48ef85e20a523f3c2690fcd1dce03c877291db041c3a9443388661782475c6f10385239e13283d891971c0c0ca48b1873e0f523b1c2ab0f2917ee3b185fa886710cc2d3483b80f20662219c629080618dc07088cb071a061421988b10c6a171403d883b0c21232e31484030c6e232c2d388e70ef218ba465c5a70c520614201863701c2239c31783750c72232c1ea83b5077618f4357845691cf03840c288e584ca00e446fc3db11bb1584240809691b703840e145458a8a0d7a458c633088610f417a830911b5100e23184030ee1210e0ee85048ebb1c0c3f5440391be239431a840311ba0e3431484630c661d8c21f85fb0836))) (q (q (ReplayFast.packedGroup 6 0x20409c822304ba061407088d708ca1b443368327054e107441183f704ea1da4402849709361a04289850d077606ec27f455588ba118434285630cf90e9620e8440844b03840c286f9065d086e16387be8273086c11182250a4e18743238185020e04e2008c61d0022191a0f6c62f00de12b2008c25b04ba004422d8688802300440f6818507760fec36b8685043620440df832709ca202c1d244b78dfe1fb40df41ed80220eec0c2821b035e0c9c0f68685101612dc36c83d4896f06bc193801103da1a1410d880b0aae0e96385843d071a23b2158c3a50a7507b6008814f8776061449f405f881215542ab86e70d7e1134158843080a7231c1ec4011830a194c2c9824d00a610243a3839b0faa0df438c8011002a15b402f882a80a71a0408381850446089410d8685002206bc0d881b3064e202c0298527027325ac2d94053830a194c2c9824d00a6089410d86f502de06940d1843d087e19e433e809b0fba0e341d98139029e12dc25d81f70ab21d320a7c18504361e9c018814f0f6e0dd40f64011820e06143298593037e139427386a70976064c0cc87a711fa06340c786ff002211ac1df88648a1f0e74287431986320452386c0ff03311b8e18084428d4b12b431746a3819a024a2bbc1af038115ae3a283568a7705ec07f814a87971b043a743398d6a1ac2124c1070e8a23b2110c30905ea00220ddc2c7060e258c33c416f88c60c0421f41598302054e1cf870d0eed03ce0df86c10e3903160a98159027615ac4b9816f02e20ce43e884070aca066c29d80f304920b1c11083cb018a10c42bd857709b21304286819902560494438808f005601740b181bb126e16e2079c13b0fa20fcc07a80f28a7717dc4c385f2849305c4215897f000a023411080cd0181088612482208797188c313839b058b257c3a94249838a139435f849e8443193432887330c2505be09d8973058a1f4420382210ad60f2c0ac842b0aca055412480f512fe05bc42b80c1019a1a9409d815501ea055c1c6853b0c92184c2d487cd0c9514ee09d8157071a0614379853b05ae1b8c30f453b8276055c1c686e30c410ce64b9813b0ad6056419c839b0a750ce607a815502e220dc19c86a28a7710ac4bf853b1099218e48988ec909b24cc326483782e225f2399c39b047d0b1639982c48d47041c30943398a7e240419c86268a7f041c311416b89aa11ec35985750eb1054e1a5898f027614fc1a580f302a6159407a856b02b205ac35146d788121b5c44146a387361a8a29fc1590aca25cc41b813b0ad60d2c07980f502ae0e3429f86a38bde17dc2f489130d4520de1a5898e8f9b020416b842d0af615d426c85150f3914fe1c6898f0a7e1b8e09d87d1080e10bc1be857507da14f44c1453f8c26187c30c86a30a86130446685a482d7159409d897302b2055c1cd853f0c3e04ec2b5817106ba03d43e2816b11360dd4455886312e914fe07a839b0fa2101c217837d06df15d41f6853d06ad07c6163853e82b31ccc0ac8971027618942fa838d0c9e06140f886990ad608fc34e41f183e21ccc0ac8971027625cc37181550c4a03bc2fa85650d1e15ac38a836f06ea20da11fc95f11d907c6002813b12e61b8c2b2880b049221342b280050e6605644b8813b0dc6108c405823f084a17d431281f10d1e0e342dd88430ce61f3435280e7055a05bc020820f03f20f2a3e6c5f50c4a108c327869508ca16ec421867301021da43f484970d321c2c47646e38e6605644b8838d02a617d40b886250276041c4c4853d01e615641a586990ad61b8c34e41598aca04ec4b9815902ae03d40b8898b0d1e166c34186630c4a17d4327898d0d3215ac34e83bb13221f441fa84070b7602044218673054e264c25b86f18d7a1b9c378885303e61f324c9c3fb067e04ac4488037105e20aa4c8c13b12e6055c0b8864f1322138c0df4991827615ac34e86e71012101c0d1498d92e604ec0ac80ef131a263e1ba8704931b262c2fa86250aca20dc347416b82d60f324c5c13b083a068a4c4c357067a03ca42ac855105514ee441853b09c9261e0b88985877624fa4c1c15702aa0e3407a8356926724cc32889010c4d260620e86f49267102440485810e1624ca4bfc5f50bee24dc2f9497d8bee0ce42f9490191061394385890092f706142ef497984ca205a4bbc1850be125d62d286190ffe177a2b2c27d054615924b9c733009e012400484250e7d25c61d783ad00111596399856512de00241a6842507f11db6404862281730a4c05c82968acb04ec39987d1058a10742b28305009e01b414981d704861e4c0ab80f502e21db44b885f50b7619cc31288cd09721a9c38587d292e325cc2ef89710d6a06624b9c9730e8e16924b9c973097223343a3861892e71c2c4b8c39b06b51db62d486430c9e178c1cd876d0ffd25be0f28305052525b60f48089052d25ae03c80d50e4525a622e8417048f10f4123843e92cf1944230864a8a4b189c29286208e831a9c35f874103292596041856c8e67029c213873292c702041444961830e05dc31943cf88260c3c22683cf0651257e1dd870c92bb09d4144495b80da1c224acc10b0ad9254e0a1895292af029c05e49558a261e724a9c425034d128621380a703490e161c284a0925309f446188230586109c36d82bd035203c430249039252240a4a8c4d91209) (ReplayFast.packedGroup 6 0x105c0e28977030a060435485dd125e0eb41d782b48403041c466416d81c2030c11083e302da06540c9807909c207d430e85f483eb105c37a416d81c20a0c0618221099e135c26a847b0d7a14cc359850d09ce07140c2817902da10141ef85f5082e234422c83b5061a08041e9835506ae0984132801d01fa0e240f185f309e213bc25781f502360d8a100c38d07a210ec163832c82db0aac2fa85e9082e19a419740c38442118422e80c302da07b434a85270be107b60f6820082db05b41f083dd12ce193c1e68648840317d42b185ee83db0f741f180e10402158c0c286770b2a195c3ab88270aaa0e4427286a70d7e07b40ca42018d1e061410040c3844211741ee83e30186178c1d8c37d0c9d030e1108461080211741ee83e30b2617ac2f285890be217d41cd8757128605c40c4818102f215bc2bd85dd09b613b426c8195032601b403e807909c203f445480c3064e108c06287c5034a147405383b1000e0c1414d45938442118422e85930a4e1a5223cc30708820a0414983af03dd08860b685f70c8211e4110466d87360922110c16d0d5e088223cc64102da17dc20082210873068423c84390b5a1a42110c5270d3900460088220818b00440624653802225c22b2c0110ac9001e008800680130044004464780221cfa02ac01100a919060b686410d3a149c2fb464182da19442fb864102da118c2c986968c830f7c1f1843d071a041c2b545e1875a0eda0f5c08903d60a6a269c0110f7a134a27ec0110f8a134e003886c892b007c14d42818526009414a41a985260a5439088a282db05b415281a902da0a041f083dd0be217d415185ef079b020416b872a83530a042f8828102da0a9c15185ef0bc60a0407083cd0da20b1c0d485e087ef0604100c7250fd505b614083fb0be60a040b681e7040217bc2f483e107c619f4145416d850208042f785f102da0b1c2f183cd87c2258c28d84810ef905b614085f1040217bc04083e107be05b41c483750516077428b86b306aa0e6c2fa81a90bc620a42f0416d850217c410085ef0102111420285e308ca038441f85e1083a05b40d4c5e9083a0f841ef828b03ba145c35987a506a905b60fc870507ee0d2414e82c306e606a40b683cc84030804163828107ba0f8c24a82f905f617d426985be892b11141fd82810c820804163828107f60f8c2f585e50b1217c424a85f5060e16fc10fc07910a10806100844507f60a04384864103fa01b427e83e3043d13f613e829308c6194a10fc5f507360654365874e84030fec14085f307f60a04384827d05260094222864103fa07bc10f882303e6090c0eb806d07be191c1b485f107f2099410084fd0a060e6c26c85f5083a1b242f0464785021c240368445080a11942f185f101c220fc1d285e08c8317cc32081e70bd119061c4825d0bd10e261ba85e8870f0e240c94321854609f4177c3df07c61c24149806d03ae1c4a140c28105de07c61ef83dd020e12f41cd806d06ae07c438442ef85de0a04190844507f619341c381fd0c9e192c13e82a308c6137617c865305250c8622282ef05020fec326838704ca0c8c1f1864f020e0c8418385c700f2035c427432187c60c8438b8708870f190c26e87630646118c1c344dd8c860dd412e864289a701e426944bd87be0f8c083839b0d6e065a1c3c1e70d290a0617783fb07c20f7c1f1864d0c9202040838843032e190c26b84d506ea07e40f385190d66206c325879f06ae193c1c68963058e1102136c6a30079079e00882a503f20a041ba837306e20e1c1a581d5000e079c136820c85df149c2c983fb07be0f8c17784dd0d3221740c281070936065c25e84d50ce611f435981f906ea1e9c4888358893701b4040849a89bb0bbc1fd84dd0c82164c349846307be0f8c083819709aa11ec35984e706ae0e3421d841d110a0c9a320c06d010216ca26ec59307c6190433688f50c8e1a2c4bb8081114e041c42181970ce213541ba821108fa1372323c6410b2619b447a84630fd2191a25ec3e3032e12f4466464788c60f7c1f181070d0219bc0408647032e173426a86b306ae0e343714681820e00e40c286788cdb0a9415182a70cda1a2a33ec51b09b21faa320c1d707be0f8c3208081020e1c4a336c8430ce119060eb859307be190423187e90ca619bc0c28039020e1e9c35683588ca724ac12184428c831a2c13e870900da0094005834b07f210743f1863685df0bbc163859307c20f8c15282a30ca50bbe1fd866d0c821a6432385d905f60bfc177868f11120d24421898f0ce5190618083fb08c6101433e86470c82173233ec039030a19e432384e08cf30f8c4a7812a8cdb0b1c2c983e107c61a5432385d5060e194e34580810f59191e1f1807911961b8230ec185020e15522f6c709011207444944593820e164a2d9c7090d19164e07081850aab0f8c40781c48a4f0f741f1837c84bb0974382450b8d1e176418282f3111113fe18382f10606149a24dc7090d1d0af61ef892284bb0d2c1fb81f905421b4c41182bd0c09014e02981c284b712cc41542598312142a071c0e303120712126c1791151004600885ec84470e841738434837725940cc4139895a15b403a81948023187400886530b260964126825b118619e42d981390cfa118c34281670c8d04e632385b304b2096c46186790646004430e85550d12)) (q (ReplayFast.packedGroup 6 0x54a2b2c56d01f6064a0f5c56507ea09fc0e981a303d604f4003472184860eca104c0db05be0822363c45308a2104c40143c18776061418981c300a6138c132826904c21af4373849307ca0f02262c185077620c40e1413988120b5c218857b09da227c26c8473027201a211ec4c50a1204dc1584027847a009c10840bb821202ea340c2f10d010b060c288eb065d082636387be804300840f740bb83c20d62014c04d018202ec01482c1041118060ee860082b30eec0ac42e585ca1be42bd87be8da7062c369456b87d20f942b547178c9e22bc2fe47138ada2512382c18512f11c0e0c28810857b0bc415e46f989da136435446f58d321bd42bd85d08deb136427685990cbe19fc35444ff85060e2427f82948d531aa4351c6a3031e2472354c89f0d4a070435481c4833b0cfc0ce46ef846e119a27fc4ff0ba51b8e18788728aef202c0d24449889215da36cc2d90bb51b563bb860e8533074c14c43c1889e0f0c1e086328da72384358457d8afa15da35bc83f064d1ad635385130e851ab60bd81bf09c6139437386a70e921b3a354c18310551a9606780d908e51a8e25681bb8376064a344c41d0879149e385891a89df2214224c7030d61054613f8150888f05ec41643fd81fe0ff2034c40905ae10c42bd84d90ade1b9c0c9819900d20634043846b08de123441583130f5d0ff635887030fbd0f8e07083dd05ae1b0c22486ee878b0bcc18287f887131064478430b86960dc2142c0e10186177c4bd87e1088e0a12025c04b01810a7e00380090aa1092620f83c484831e84217420984820c2a0f8c20903f5079e02e81288187079c061829f08c213ba061c1e70712092406183dd07c616842db85bb0f86064c0f8847b07fa16d2124c0c307c6117420b85a1049216e21fec2d70f650e2606185a903ce0ff41ba829f08ba0e221fec1e7088a0d741fe852701860f741f185b10b5616dc2dd87c303261b2c4a2452781860f8c22e8779080a0a8c3e185af0b6a064c35a85268713105c06183e30b4216dc3e185af0326061413283888d0b22dc2174555830a239a293c3df10290c860d78326853f030c2d085270b75079e14f832101860f7c1f185a10aaa16ec0f385af0f86064c0f88684853f0c8406183df07c615540f385af0f860a7c0c986858b6a13540ee87f28643030c2aa83210b7a1fa42d785a90b6e16841f181850f86064c26a847b0a1a139c4738447110515562de83fb0b7111e613e84788643119406185bd07f616e42d485b70b0a16ac2d885a107fe10041ef8185064216d42aa847d0d661f0c3d383590062075c0ee89350b5d15561f184e909aa220c0718195032620ac03a84ac8643030c2d081850b6e1f0c1908555060e2502340c303001513f605384fc854309f4150896e85df0c0c17883b6853f0be413e829f05dd002e0038009001519f647b86a48cf300240e7466d800e14d2334c29b0c8307a40e741eb860a07aa2e2c45f0b8918760b581928b8b105c17c843e8b2712d408e44bd88460fe2257c2a51241121e1ee849e87a71abc37a43cd8d160c042e9428b8d2e0c042ed4221838223cc27241ed8cf6196c0b3416382c61e2c34e416388ba118434a40c383da058c1f083e30186178c2f787eb09ae146414585e9055a0f4c2f840c383da0f3406188430fed030e1e680c3010212f2061c3e107c60f3404087ad058e1fac26a86b308f6139c0f68163018608840c28827095e0ab424344af87be1a5408386170e3d0f360f681630c920f3415289030d150f361f18163020e064c23d84e70c9207b40618221030a121c41382ad0d15087e0c0882683db030c202816304420f841ef83e303da19242f187eb09ae135428c86b31086041c321835706ea0e34257821f0c9d07b6061840502c608841f083dd07c607b42f787eb09ae11ec28c8575051617a41e985f1063a0f341048335058e13bc21885f489df105c39b43d387c61fac26b849d0ef907b629381ec879b0c7414e83f50e6d087e10f871e83db030c20284ef0186058c11083d307c61fac26b849d0102030c0b1822107c21eb41638593079a07b434a43cd89aa14340c283cd0e3d164e35187d887a70f8c34783d30d19092636c8248879b0e341e644ef82c6030c11083dd07c60dd41be8487830a121c01c81070cf1121e1f083df07c619bc33987eb020e105c26b84d50a321acc1ab838d0876087e163896282c70a8c0b185e302c6087c24384af87c619b432644878186087c0b1822107c6193432783d38492105c36c42bd86061fd210fc27d07a609f4061840506ea08841f182bd0bea105c0d4830705f216fc10f85f0857b041c061840506ea0d740b1822107c6064c26a86b30c860af4243449b85f206a2243c3df0c96193c1ab8417071a1aa215ec3e300720af406f80d3020e064c33c84d702ee1404017875e857b00e41f1810703260af426b41638546058c13e83d387be0f8c1cd89430b8a15ec03686d48713135428683638f720f6215ec49d012d05b607084870381058e0b680c304420f8c0b18195032601e415e86950bb20bec24d42bd83ea13820b1c16d0506030c11084d508f611f4359850d09ce0d8c2cd86830bea18740c288991106041c44888fd01a2233415e816311010d8e20b836301aa0e241c683cd030a07d42df43cd882e234c1ea438988761aa4183881886c7) (ReplayFast.packedGroup 6 0xfb41f581e110d60254284846f018e01aa085c3b90a11034e001800d0c92178c2d4864b01021d0c24b88010b02155c29684b90b2218fc322850503c2077c43580d30a36145c26c86b3032e212c1f6856d06ae0f3c28440d38102164431f864510921e7426b84d50d6608b441980d309190036001800d01f7041c2f1400d8006003432440f7883a10fa06fc64d0fd2190a006c5e30c9616a4040811509ae14cc26786e70a32003416a82c710921354359849d0b2218fc400801107ca105431486170749003642485910c7e191414483e708a2113c18983bf077200343f386430662037c0ec4011889e0044228400d851209d41f3845110120a9c18687bb0c99000e00680030b6a1a2c34780f7081219dc32b859501f617bc0c28105104e1d5c27283910d4e1afc317883d095903ee0d881b3081219dc32b859501f60624415890508f615d447c40fb904e1d5c27283910d4e1afc482862e81ef221c04cc4e50d7e163a046c409099e11ec37384e70aea113c0e0889f11321d3c3df80d1091a08ec1bd82cf095101a624b877c806700cc04c400d800600340d981b1011a01a434a85970cb619ec2f8897701eb02c407b810501ea1d3c2bd84ed09b2226445440f581020e841c880b509ca226445486fb08f60b3c2ba87be816b1a9c3a08195059e21ea058c40901020454391847b01ba15d43df889711ee2432046c003001a06cc0d880690102158c331859b0d0617d40708185104e1c8c46084e509ce03dc3538499100222a2034c5b10b5616142db85bb05ae1efc2bd84ed0b42038c034810502710036001800d016a003434a80578be2165c0f6400d8b6e16ec16b87bf0af613b444185a08007000c00685d30b6a17bc0c2810712d5010e1e084c4801b003402181af02ca0c9a024c10709dd010e00185b50d16221c274850d09ce12ec272870b0d4e138c37385ef030a041c0cc807d119a19bc33b8657108e010c404844f0d1a0ed41ba891480870f94209835906ae0e742a9401f89e6078a006c0030b6a181c49c800d035e06cc0d88327083a06940d180a70bde04b4345821f09ca132405680e10cee165407f84470a760ac40a4807d071a01141d2805706121c040a0874a801b000c303800d064e0ff42f7400d8336000c2da85ef0c0e1a2c10f84e50d4e132449c86770cae165407f84b707720efc3f786ad120a0634187823c8007000c2db800d035e0c9c20e81a50346026c096801f02ca175440c80810b2e196c33d87cb0102129435386b501621fac08a82c705a20b8c00b83e907da06340c7844108de0e34046401f835e0c9c20e81a5013606c40d980810c12060400f85d5103225ac1fb81c501f6042c0c784e50afe129402180b0803f18240c081af064e10740d280a70c12068c09680810b2e196c33d801f09ca071406e882b0092135c26a8519099603d40058309088217c41c6853a81eb10740d1838507160e941fc82c712b901263f589590229007e35388e8801b000c2db85970cf6007c00686370fae231420a818b099e037406884db0dce067c0da84510572124200fc819038213943538115020e17c2006c0ad083a10ac00f86090ed2012424b85810019012605680810b2e196c21586a70a261ad43f5811507de06340c780f50ed608d409f801d055e11bc29082ea803f02040c0869f09c6139437386a70a261fac1f7874911be1bfa006c5d5083a1da406280810b2e196c215864700ae012404980cd01a2007c005813f06f208a407a800d0be214140ef86c70286135c28c84f710c20f9c3a24143832e249c1f4818d089e0efc2bf413f818a002c18b804d0451007e17a89568007000c07086d1064e020400f873f083a020435385130d6a1fac08a81cb10920b1c16c82d507d20fb41f784410b0e173c0d1876b071a04b400e856d011b0234284401f8006020439f80030102007c410821e818311dc3a688470a1d007e00180e10da20c9c00f81650b15007e00180e10da20c9c09f85130396050c02b8165003d02361dc848e803f03a43ad841d034a029c28986a701021d0c0cb82c707de10fc220876b070a095c0eb84f904961804060840107fe023400f8214828703843688327036206cc0a18165883a1da406284fd0349050e07086d1064e1074040860308ee068c09685710a2621243538743032e0b1c16a881307d20fb42208803071a123a09fc003016b0384040886e80970b54130833080230c4c4014003800606bc193841d0b0a16ac2d881a5013600443e2804b0b3e1eac06d82d9016a129c252847b09ca1aa42d0404b883a1da4053829e802306bc193841d034a026c2d180110b3e1eac06d82d9016a12942728181038900462d181af064e168420e81a5014e02b404d81a3025a16142d585b102ca0034043808d0aa2111c0a1813f019a004414f804b00a9059607f818102ca038c27184e503ee1324353814b0562064c1c9887a82cb03fc0c081b1036620ac2b686cf09aa132c0a482b10089000e2c285ab0b421f0c441818509c6139427386e70d4e12ec0cc819311fa021c03a83e9031a1bfc0b280031012164a1a0c4110df6200c1a0848e8ed30c243a3c3af08811d16401844e8e871a9c4aa473f892e1da2399c4ad0ada064a0e5c1cb038e195c3b585aa819f033c0dd472b84fe23ba0ddc48d08e6247c0dd472584aa094c22941538776)))) (q (q (q (ReplayFast.packedGroup 6 0x107421e805d071a05ec08182c501bb22ac20240b1820a003400980dd0162041c08a847b09ce118c0c2888512d60c9c04685cc820b02c4006801301ca037207ac30100790396231842b05061c3c39480ff09c20c0407b8077007a033436840dd8c3202c400980b50019030617e8766816b118c4bd803908560a0c39485c3060203dc01e80cd0f1a040c3f285f88163003400985a508c616142d585b10b5e1f0c27783270162150c37c808d0b3d02c60ee891701330e34344405d8bf2066c20e868900ee091c1d6805c811b0c0407b405d85da1fe2009c05d0bea023404c8013010d017e068889280270264046805d0bea017c00940a3911e223202fc6830cc6166c1ae8107036606c40408185022a017c05884cf09aa150c415848d08fa12cc11688fd1122104c13b811d0ada15a204cc05d0c49023e274850d09ca1c2c08180c1073e0ed4332408d80ba16ea02fc4ed0169017602e805f0bbe02342f585e50b1210241cd874f0ade15ec37384ed09b2113c0e087eb022a0efc06880dd031a043c454408d836606c41cd874f0af613b426c87eb022a06340c7810f04b2172a02fc409030a04dc02f4087910613943538107022901d60e381cd06a9017e02f805d00260034191835d00c30e6c0c28409085e15ec27681c5113215d429e8515098206cc0d883430e320184094802d10a90186015808f046204fa02ec5b10b42017402fc185013206fa02ec585036606c40c284090026003419185a50b560b9402e82e107421bcc07280610e3101762d5835d020a021c03a805d059e03d435386bf11ee1ccc284405d801a0c8c04682e5036606bc0c28409086215bc2bd86bf09da130407a805f038a09dc225805d0916223c23680a2820b16ac204835d02360b3c07a86a7024e04140cc40f5801a0c8c04681b1030a139425c80f500be07141dc805d0952223c432411b886215ec26c87c3033103d627284b903ce0712046c2e50812046c27286bf086223dc16788fa8027004c2fa859b0cc61a0c34c86250b760eec0c2808d037e1bfc3ae408d81020eec0c280b1105603d426a850d07aa0f64119808c81eb0c643f540b181ba226401b85fe811b00341918185077602040d881b3020e06643538138802700341918409011a16242f285eb0be60eec2ef85a10102004c40485830b0213b426c86bf0e8206fc0e087d7112e0b3c0bc80d101e9004e20481b10366004c0c4882b08ee14a405885730e9e15bc373827310a503d62b98189091a130c0c0828d095215bc2bd834506fe1364099818d0fd502c604082cf01ea1f22009c1b3036202041dd84090026085c17083a10e820f5c2c082630922214a009c1b3036202c4040814101ba071427284e7024e12640098090828306cc0d880b10776102441580f511f60e4445c40f581020b3c218857b0aea136428a87eb0e7a00742b640b589b222643f5887702290236204814f0b3219fc32f86230b72020407a808d0dae220c08a83b909ca041435f8897016903d60c281b1036603d209fc03700721e3a09cc4b90aae1ffc09583d9006e1e3a09bc80d0dd221c202fc18511720e841c882e5001a0c8c0e2811b00c201741ec85610aae017c2608509025604142568075024d04b62ef85f3077617d420485eb0bca1624222839b12fe22e43a7810f01fa06240bc856f0af61b9c26c85491011049e35f88f70169048e37086c10905046e0c2889f110607140d980e481d3096c08d40c1830222c203dc2cf086101c6081839f0589010e08183970686049c0a5813700562272006c00d0506000c310401181ba1232006c2830006177c141800301d218942d2800d0086038430d86150b1a25ec46d84e709d2004424c850d006603e4423881308ea01c40de40438b4a177c08181af0c2210740d2809b036606c430d86150b1a17e40b285c312f601ec021852b0a6e14c40fb84810a1a2004060404380f60b640d981b101c2186c30a858d0dc6012c19882690fce123424480430ac2211a074c2830006169400685df01c20b5c3df857b09da12040918826801b11141418003001a03a2019c07f006503a607486250b4a25ec06940e98c4a102436185a481a70b5c204839b085a1b7c2bc844b0a66243a022c06501d1003e007804480ef10fc20e85fa808712042558077008e02ca006c0030bbe0034001862101c2010c2e182d912f6034c00881af064e10740d282c3054e04b41ba81f908aa0a72096c41d034a188c162838d0dd9004600180110c41010e00680030c42186c30a858d12f604e416382d50592010c0d781b303620c9c20e83a5071a068c09685230e9a0d042ab404392f6038430d86150b1a236c3f084e30c321b9c0218623115607e41b983b500a60c9422941398006188400680e101a607f44bd8011035e0c9c20e81a502ca068c16185f9073e0b1431188ab01f70a9c0fc830b053a05143e740d392f618644ba88410f0500464bd80e10c3618542c688db0fc2138c27284eb0c321b9c28985330dc60cc4195825f04c209a41e080110c4622ac1f382a703f21ed4143400d8b4a000e00185a90c96192400685630c9d0036006800301f502561d787f4801b000c2f180030b521924325811509aa1434359847d09ae127406982c905aa0b1c006842b010209b42d480810c96127440085190b2218fc32283a5071a0d5c282884b0686) (ReplayFast.packedGroup 6 0x233409385d7097213fc02f86a700da1e62016c41d0bbe186c2c6813f007217e437287d102ca1f141a785c312f60d7437084e7093212ec0164035814a030c001800108c602342f785d3020e00d20a4c96b0b9904fe09f80e10bbe00e4093413f8bbe188401c8463024e023406a85c281e71c7408680f30af605cc09f84ed112904e609c8132828b06c40d9871d021a15ec09f84ed09b20714482805e824f040c093403f8192062c061840909c61f0401f4143884e0fe2064c0d500f220fa01fc18b035e030c20484e309ca136c37386a70d7e067c3d786c90e9e1c6c06482b900de00fa0a0c0c3000504de27684d9113220ac48284ad00de1e62069c0270bdd00d601381850dc219bc35d87fe801b00d42fa800d006a19cc02580d3007204dc34a80e1020e06143c64137820e012c154827d030a23344b584b90bb21a9c38582fb0fa5046e0d78105064d01d60d981b1115100d606982a304fa1024006804b00ce01d408d85eb0b1217942f485f1110e217c27280350d4e1afc38989068237003409b80d3001a01d403382a30812030c02584450dfa114418688c303f616242f2875b023616fc392813880eb019c03a804a827f1c740bf857b12a211ca03ac5e9026e03f40878074827303f408780d500f2070427286a70d7e06543a788f705a6063c2ae4075836206cc20480c307361d3c2b7857b0aea1b9c26c853d101a01d409c8589115104e60c48267102d04de1cd874f06de1872082c1eb020904ce06a80790e5d04a629a80c50c1500360068624824f05ec3c64105818a0412091c1850ebe1e1446d40cf8546031413e8105019e1f141e2410585f6025e1498281039d00362ef86190096003420480d3088a0a8c08285c30c46025c08185f902361c14310411b84fa0bec47a8281039e07bc0628428812f025c025410587360f2c370400d87f6003207dc2a304fa252207ac281011503ae20480330f7e075c2bd82970902242a069c0a50186000434780670bdd03461f7861d070e0e5415982e8819b187c312862107c60002058c3a911490296013861e812f0e6c04b88cc814706c442a4083882a02c2039c3b5100901c613e81a880cf041c051404b8b42169403880a50b76030c00085b500e6012c18182f1053e09f41c4404b8f8601cc27785a7083a061402585b7018600042da85b10b56161422280830b5e0dd4066859f08821c5444d80670cd1033606d86f9038a1c8c2a184e500da1a9c14d819303ae2462041c4ef0b4e10740c285b704ca11041c683db0ac2155c26c877480e71f0c02585b7018600042da85b10b5616142dc833f019a0c1c2cf86f90a8615342b088ed06b208dc06d8185077624c43918555022e01cc0418466819b1f0c0c284ef058a169c1c683a48097030c00085b508c60be402540a5814a1692060c37504b902963e180a388120df41cd83ed0f421d3a04bc9090e9d01c62d280c30002251a033c0890aa101863298440809710fc22183f50f46090c149403f84760292019c33f06b213442184027809600041fd862307be163430d8615007e01c44bd85df004e1884070828511b622ac30c84e509ce13a427582a703f2144c3858499097614342998032804f177c00083fb004e01c447180b5115500fe190803f004e107403884450002030c1fd85c30c4605940d181a502de0b0c310828501821862025c0c3000100fe025802700e213942738513093200041f080c307f620742ef8621115a00fa025c07101aa0004061897b038900fe45588e2807b0e2c078834e806700cc02586e3108e12a4258803d06aa222c1ac403d83ae0844106803104be21a4051402f819a00f2016c097014612cc02f4029800e002443640278002030c2ef8001018618940c28027064e06bc0df84e50d7e121a013c001018601c41ee86250246170c030802d0bf203141fd862305060e6c01788ab0c320a9c0fc881b0a96191c01f8213004e08441388067004a00a2017c071030a0fec1ef8039005d01860008071030a030c30d862507f6034c030402f83ba0d5440385430a8214f413384ed0a0215640e1820307aa03441df802e80e3000406185a4805705f4038400f8056003a02ec41700b903a61f0827881bb030c41740d9904e09aa067c2a30bd903061ba80fa8163030c369400f80b2003a042c2f90d01017621c86ae804309140104049831e0652023c019008d00ee06a8844805b0604079400d877624fc0c2800c80230344008401389da13640df81c1031205e4067400d87760e6c204874f126e2614251856f031205e412786bd0dce1f6c227802d01d603a2000c001001a004c02485df00ba11ec273846308560a0c01d83270da21d8406680f50b7d00ee046803b0b7e17743ad818112d5017623187d7022a0c9c01d875a809300042d0403b883a1a2406083ad087e0bb415a400180ba0004024832680030034009805d0002118c05882ad0f2a0034231808d030a00ec29f896b0bad00ee006846300750176009800d01620ab40fe805d064e003423182ad03fa0372000c013001a118c05882ad0f2a07f4000832708c60ab43ca81048003118c046805d0002175c01dc689030a0e3411f4001820e02140cc847b09ce135428686b308fa06143d388fd0e4621c444f802b01b21a9424284b30076000405d833f0239041638185b881bb1c0c06e405d88c6)) (q (ReplayFast.packedGroup 6 0x1084009841f11120fd40218695007e20d417f85d88083004c020804380860384009804b0932139c0e281850be9012e04080928053115c21f82bf048e10f41c080288087009c02181a10e72188422e8459061a038401381a112f6209c2758533127a0caa023c1030249010e0098624808300cc34a4013804e004c31386670d0e16740b385f6802700d4009802d8ac6015a009c0350c420b5c070861b004e0104065897b038a139435f802d00260c52020c90f0a6e13b44bd8826806b00d401983f5080e108c19387d708f615d421882c7007f118418e82a50ee212bc22d833506d607c201ec74109c900d6019840708c20c7422d897b076a0e6c342403388c21cda016c6bf0026144c21884350f6221e4205823708e1004e206807a802310944a6400d817e013c2bb40058aca11ba001c0f50e550006006800300020aac008804b088a030400985f10be6038413e8003005a0014193857d103d004e025801100060004006827d055600b40098005064e10540c288db09c6139437386a70abe1db2002c27d0dca001418382a1074a025c1c180c50765001620e8033069e0014078808b0e5602a2019c22b071602a2016c1af064e1074372803d0345004e02589770d26188411f8107071a13bc4b583270baa0c1c1d2400d801a0046000800300960c8c15684630f2a00440698027014a1a34083818502b21c0c4b583cd00ed004615682f9119e0fd420c841b05020a4c005c1e50cf1000600584450006004431280c300021a3c02580c10d321a54070827d0bea0a9c00980ad12da0cfc08387110892142c193842500c5004e00584450006004431280c300021a3c02580c10d321a54070827d0bea166c3318683054e176403c8447067e041c47f86f90e2225ac09984d70a860b1c0ba8183036611fc4768359091a02dc11b8489008d004600586250186000434780110be9002e0018445005a00d4060804b000600b401a827d054e0104150896d001617ac2c485e50be2177c009888701e600fc2ee8327018a1472009c5e50b1217ac02581af028a0c9c2ee87c509420ad2005c00305420a9c13e82830096010c005888709c6139426d86e70d4e1c2c35f87bf058e1c2447a809700da075c3df82cb05b61c94204800303fa012c05888f711fe163430a86230bf2142410c833f0786031427984c706b20c9c0848012801702b414184090cb619ec3108693020e218c219833f074e182438880d1058e0bcc041803300160c9c0eb8425027a02e40d3404384fa000c153896d054210240258445035e0c9c49484a100a6010a031c3f9069a21b2029c4a104fa02c4094833f00a6041c38882c7006607440eb80090172254a029c0cf0bf1010e2cb865b0cf6188400581450f8a1822020c04b005a206402085eb0b1217942f885df0b7e04e42e882df00f2014c3a0857b01fa043c27284d9095601d4413805b016d0106025802d1032000c01a827d08120a9c02085c30baa17242e7858709c2028c1104041806a09f400182a7009611140208209035e0c9c49481f30082174416f856f0af61af4276882700861bd4311404387f60cfc1b2811f024203aa020c5970cb619ec31086930df2041c19f808c806b012c01a800101860332017c0c50a6900b6001802f005a0a9c1ba876303f201041858640805b012c017802d00ce04b2017c04b005e0292008c1850b36198c3418003055a07f4025810709de25ac19385d9020a18341cf81590d320dd40478899113e06fc0e281b30022014402185110a86158406c835b045e0f6a020c211041a018c02083330929028e08385d70b0e0cfc09b808d8e2215ec10d40538ba201e43e34043820e13642608927032604040c6846a805f102406180010cae19dc2ca849f0af617bc2768137110500b63128003055a102424f85750a7a15ec26084cd09da0e6c2c6861b0096177c4bd86e11132227c4c281bf0b860d0c0d781b30236028c02185f88027078c1ac80f9026a0642006c0270069000e025800d005a00bc02985df0186000c15185e90be203842f285890bd6099400985bf0e62049c03686b68027030c07080790266004c0b68403021e14dc2c1830f07d215b4350810b089d014e23182a50bbe030c00080b50bdd00d630f80c3029d00be025802d001a00bc0468327006a014c30c8671020e0522029c2a3030a00e4029873100da235c0648620811b00d41518127011a014e40c8185038613ac299805302460cbc0f988d880a704fc310403582de00e401381850b2a195c34588db01c209943c384e90f120b0402981db06a61434189830f0ea2200a017c00d0096118c1528035064e00bc05ac27d09b900be191802f02de039405a403588c611140b9803482df009c337414f8006187a064c1071072157a017c42b0c3e032408383cd005e11220a4c0e10891023630c85cd020e04ca016c00d009606bc193802d0bd218640618107000219bc1518127030a0522016c1b1006a0a8c093827d005a02340a7412784fa10741838479024d053e20e82a304fa053c09f816e82e71074151827d029e101407d86e506d207ea0b7c41d054609f42ee87d10dca069426f8604827f061409f414f88c6126a09fc0391032041c3c6408d854609f420e8147011a0c1c093c097088223d4372834d0e41023613e82a3021a06044b585bf0b0e17242e780390056) (ReplayFast.packedGroup 6 0x1cc404b806d032a133c37880a8801b171c2d480d700f2062c0ca84d7093a024c2d4400380ea000c006807c8007014c02580750ca2019405882f10005014e029807d8bfa019602385e280a701d436e8052809709f403a403b80ea17f4183865101621b741fa887f0106013c14a80230eca1e4c0b4803b00aa019405e400d860e10ac02583a5001a01f2001c0830005014e03a83a505e20c0c234805305790096012864a804f0e6c083808e804b009c2f880250c6e188420780c0804b17c4013867b0cb6165c00086210d2e02142ea802509ca0312042c423010a02b41518042804b1afc01240c58dc216da060c18b06f902b631080270c120e8c086808e803f06141cd86e10de6139427382e70e161afc25d83550ace224400f408b81821b6c0454027804e1882054c0c107f1009e01380858d16192c00985b6804f009c000864a805b03fc386803909aa11f43fe40278d2a1a5c0b186af004e252c04280b8804f1a5c34a8163015a0c9c2db86090c96009c054802d019502a607f817b0ce21ffc05484b90baa1a9c183895b033102b634b80ad0c1226042ea85b70c9602a401340ad8d1202e41d68084815301e407f870d09aa11f435988cd0ce21ddc065404383d6010a045c13b018a02a201fc551006b004c32c803f0ab6074c0e780010a3e00d4183808b119100fe2a580130cb20a8c000851f002619640e981d5043a073c1138229052e02b403682c7007e12f4316403588ba153c0098659053207d40454005806a001206ac7950009034e1c4800481a3092400240cf900a0012066c36d0009032e3b18004819307e400240c787920012060c34b000902fe1ba800480f70dcc002407386e20012037c3490009015e1ae81fa804b0b4c47b82230d4e0092017c0ff107500963518508800b001402b8698800b16e400286930c9a004c000868d0b8a1a6a002c5b900e61a6400280c10bad001601280730d32188c2b1868d060a188c33f865f0b32193400280bf005e182c272807b00de18e2039c0250c461934009868d060e175c00080bf030a01cc4b540c1804a0b1c3118079018101ee20786a70d7e012433e86b080af0e6c03d4025804a015c2d9407b8c4617cc29f808e80e714fc03d4063830a018a012c0250d1a015e2dc80130c99009601286390c9a01b4000869b0c4616e442d8072805f18ac05f40258b720094305806d0c4619340708447017d0096017808b004a015a060c6230c9a02fc3a084e50dc100be044802e817f000400b869a80f71a6c039c0170b7101be06287c5094219b2019c6bf0e16040c0194047873e05f42d480ff028e164431f806f104a150c26c84cd0982249c023810100e60fa40c6846b09621c5c1cf807b02961fec0af8153023901ce1cf806f104a150c26080ff0b5205f43ff864309b214f42ac80bf032e01b4022808101721924328808300560f5439680730c9901be1cf80ff07da01bc05fc61d0c9d01be19f864d067a05f42d480ff00de135423e87ff131e190a037c3ed0b5203fc0cb806d008a02043848648809301bc02440a78186062c20a83f0801b029c00640b9882e1cea05bc41f0dd6115a005c1e9001502d620f83c6816301f42fe40ad8012001c0e781d3052502ae1d5814d04720d6a052c0170bed028e08e81e309ea12d204ac0390191020e2228082811f18742b583ed048102361de811906cd021e231845d00e9020e15182a500e901f61d6809480f7064c0cc818b008a03dc314407582821942034c18702ee1bea033c18b0d99018e06d81c480970314025405f860e110a02dc0010d22004c2de4045810201e432483070b8d008e2f186130046044408980ed01de022c062805b080e017c20c841b0ca60c1c3fa8443009e118c0ab80ab008a02f202fc62903160ec202dc62903160fe436d829100c2193c207837c80af0a8c47a4053884a02a2023c17d008d012e044854e808300042fe403b883a21d2019c3a90eb1005e0138017002617bc22e841712d210f421f83ad05e20ad2014c4170051005e2fa8017064e103c2c485e50bd60104151827d093e15ec27684d90d7200cc2df80d50f0207140d581890376177a019c40f093e15ec27686b909b216242f285eb0bbe062c364819300da01f403780fd0dee11bc2f884fb01c6093200bc4230bea16242f285eb0082009c151827d006617c407085df0736010c2df807905be00ec21a86f3002e15ea021c0c50f8a025c18284d2802f057403c84d9095606640ca87070bce063400b805b018e22a2020c0130bdd00fe38d86cb0d9100f61328362804f009c20b8040805b043419c8776804f17742fa85df0eb6177c1d485890bca17ac0c0816b021a0ea449289050af613b426681c5037e052c0b0805e800b0e8c0c0821f0eae13941f4840d0d4e1afc0ca807d073210bc21a83e905b614240ca806f0009004e01680270026189c04385f6807700f40e0403580aa0f2422b402d805a1174013802d034200a2016c02d0c4a17d40098086805b00d401680130c42038416b88b30381004e01380130076058c01f869d0c4e020403486a70d6a1f5c08a863d0db20594086860e807700fc01380130d3a06843138081007601a449e86b48077009c01f80130d3a068421f803f004e004c34e82c70516009c01f862701021ad424b803a807f009c01f81a100831174014403f8082))) (q (q (ReplayFast.packedGroup 6 0x17dc3138041003616f4025818500261a4401486670b3a00ec1cf80eb060e003c02480f70c79012e00986910c4e00a401d83d3009611ec273862b0091012e313855f0c7a128420e804a8083006c01480410d3a009c31340418ff60f4c03e401b8c4e006c01d401d81b6111a00dc07d0856006c26a847b08fa1acc28684e7003a0104050806302c50076313810702fa0e7c06080ed00ea01ec3d38357076a07fc19e80cf0ce9006e313801d0506189c083842b0b3a0104050805b02c6006c3628062803b007438640e98abe0c9a068c3f501a100d60328058805303a40798035000600a407740f38b3e171c00185bf0b0e03ae08380e100260614315878d09ca00e435380ea81df16fc01385d881d3176c00085c680ff078403f877a81cf02dc15e40e58f0622d43b740d184fe0a4403040af828e02ba060c14701cd01060608040818f1d1c02040a181420102045c08b0081012e025804080c30184020401180220102062c769008102f63e28040816f0eb4020404d809a0102027c04f008102961d78040812b056c020408f82aa0102046c6af087901c6046845d00e102362d48001005216f203dc17d116101d61cf865480e316f400085a880bb075c06a404380ea110201ec3bb04ca09a41308313018a0d1431981c9011900ce08180e4804b005c2d04005868e045c31d400380861694309807b00ba000c30985df000a00f421184170c220a3c3124005800607f43098013080a0ddc4bd861f00660e6c0688005080e10843fc849f0e32023c2bd825f09da1e440124005800607f43098013080a0ddc4bd803301a20e6c2ef861f00e2115c3fc83b5018e001404780a507aa00942b0805509da1b842e1407b854603bc30f4071812e116201ec5df01c225ec04a803c806700cc31281fd0c26000435785a5002601c430f405d80ba000c2d2861300660e6c07085df12f6239202ec0350087184c00086268067189422e86130002016a001c6130002189c00188ab0e4e1864292897b0bbe1694312839b0c5613a428683d5076a1cd403d40038c260004313805d08ba189401a85df0c2a0cfc05b84230b4a004c070861f0006170c02180410066228205bc6130002189c02e845d0c4a00d42ef8611051e169202ec6190c26000431385df0b4a004c30f805d0c4a02dc1fa8423083e1084308800b0ff20a3c05e40b78c260004313897b00ba18941cd85a50026187c2ef8457076a0f542b0855709da1c2c370819d0b86010402180e90c21017602e861300021694009861f0c4e09f405b405d8c26000402e85a50026187c30c862708b20c7c00587f9060623d2077c0130b4903b6086835a8107020c01240af815e110c1fa84190e420a4a075c70b003502f604782928037064c48d8635031a063c00d86ee8083177407585a3085601042fe80bd0002181c2ee85f910fa1d6c4b583d30b8103ae30680270bf1035617887548083010449d405780ae0352074c40f0d09039e36a862680b71a740b185f700b6189a04ac03911b9016e200805b00ba1fec04a85bc815b1a9c2934095820e0614112896b012a039c18685db0c7a183c056804a80b7016c3fd407180be01c2060c7fb01431abc4a582ef087d01f602d8650803b01e42de401b803a006c0cc407180ea01c202cc0750875015603e8054806700cc272401581261162007c1070ad6157c0c584cf09aa136c23e84cb0d661e9c0a5814d122e02ac00a812f001e01640d680c10142067a073c0ff01cb05f413287ff0976156442c402d80f200b201fc1e309e600fa00fc05f00921012001c003003d038e001833680d3000c03440d980061aaa007c003001d034e00180e8818b000c24940c1800604c2028c00300a100fe00185088013000c23940078012001c01f40bd8b46004c2fe40038006186a057c075087d02b61798150804b0cec01240a985da0092052c26f0049025e18d802481270c74012408f85ee0092042c2fd0049020e17d802480fb039c012407585f20092032c45f0049017e15480248093118c012403588c20092001c0350bd616c40018645002619dc065866b0072012428184c104010126128824f0409000e02480030d06009c2f54057855a0092029c981064d00d601a80c304aa0944127839b00ad012623080530d0d00d601a86770092191201ac68304aa094412780c3006a009423182f900a61a1c38f838d00af0cfc2a240538002191201ac0530a561af4061803480a71a0c191800304a6093c19482c700ae014c0c580f7064d015e06184cf0d7a00d619f803480a7094c127832910ce0c8c00182c700a6173c057819480a7094c12a824f018603dc31883d300be10541c688ba800711740014049802616c201ac25104aa0d7a001c003000200d401385f6806b000c000869d0092016c2de827d05460174054803505020c0c17880d3076d012e36e87690bc10126001800100b6014c02580250b7a119402481850bed012633a82ab00ba0384141859d038a139427486a70e1614340248057071a1b742ed807911fe17da02bc33f07b60d543a98261003a03f423340538006016c0fe805701f5012e00180010b7a0294001800100b616f4083818512d6176c1e9803b804e1a72001c0030c9e003601385e2800701940128003083a0c9c006841b0075000e012865100ea000c193818b082a0034183827d0546) (ReplayFast.packedGroup 5 0xdc32182ab041e075c0f2835910fe150c35984d9124e065c23780d900860fa41f78009013a0c4416682ba8077151c2d4833f01860d84011839d071e0e342c0852d0c7e16441e88121007600f404c83a500920b1c06b8961065900f6061833f0c7e164431480e90316105440f84cf07e2214c0db82b700d100ee03c8497000a001c3fd801700b2035c0484023800a001c2d480790aae01ec2c0810701861644476854309b203a4358819707d206e43fd8077002b02f415e400f800a001c155829303ca21fc1fc40058b52178c3098107050618fc2c880811086190c011839b073a193c0438099007618a40c58197099e00f4025833f0176003c35e80a7000a0052007c063002e003a01ec5e30c26041c04080230736193c1418087013218a40c5819709ae146401d838d108618fc2c888490a0a01fc0718351007a03741dd808c807b0a0c309808701bd00ee04085430a82136428c8197031618a407b82c70f39008e30985e31086190c083802311da0d5c05f80c9067a01ca011c5e30c26041c45f401d8c26008c04387f100fa007401d40238c2600d43f88401004600fc2d680b10881008e01a87f1007a008c2a78095011e03c4068843707f100fe04384010e5500a60268028807b02240144035860e00a2017c04f005100761848028801f1164007401b88ae003a00bc417001d00561f580d280270fec01e400587f60012005c0010089001e00a86488003002c000800f0036019400380170026005400e84d5005e157c0298028803b000400780170036002c0098015082e00d41c6800702f603fc23e84cb0d66224409288cd0a7602ac33089170686057c051401b81c20004007800b000e005c0bd80ff0e4601b4009801500360c1c384401b8002003c00b800b000e00a403c801c8017002c000800f004e005a005c001001e005c00980150b36198c0c280eb020e017c0b1800b003601b40cc84d709aa11f435988fd119a04ac448884b0ce600dc065833f0ea6046408b8359073a078c233803f09e2063c13d8051013e01aa00dc0130f520052005c0010b36003c00b80eb02c6041c0eb805b001619cc02b88cc8017075c000800f002e004c00a805f080a041c065800b04160cfc05a83590a8613640cc80790052015403a40078026005420b8001001e001c17880b8800f001c00d8327005201c4000800f002e06143cb4007804a02f400340258606031a00dc6dd018a006a00ac5b50002003c2ca8003004a009c075868f02c6105c00a407d85ea00a203ac05f0105018e049800e80b7025c4964057815a12e2025c04900ad01063f88085015200ee43f80b10879006e05b8006801f)) (q (ReplayFast.packedGroup 4 0x4400280070c7e164401c80170016006400d801d02e21ffc25f84bb0a02156410383db06a2008a00dc005000e1fc42008029005e008443f88bd01aa01840e940198072041c03c80d70ee61dfc072849709320b74385852f1096258419740138c26001400380bf0bc6190c2d48017002602c405282f104fe22f420087f0802f00b4019803500be01240574013802601240204013817e190c2f18005000e16a401c8613020e099400583a50c52062c151870911ea01b40eb879a80170b1c01a800b0cb9004630985e3008e005c3fd8005000e1fc4073843c8013178c0028007020e0cfc2c8801300121294353870b01d20d5c3bb8359013210741c6839d03ae10040248025003603543fa82c70b5201e449380d7032e03940c6801108ce026c00c80b280270cfc01188ed0a7a15642a184d90a721b9c35e8005000e00d408380c30c7e164400d802b0fe202c420080490ff61cac1dd850700da004c0cb83e9089900ae19f802311da150c26c8005000e00d4033802b0c521fec07b401b820e0cfc002801b000d008e0028007006a041c1c6801b8882110c1fa84010e21002600483b507761fec00b801a8013155c25c8547020e030c19f8005000e18fc2c8835f06c207cc08b811900460e341c7839d0b5201e401d83d90f4e22443ff825f0062) (q (ReplayFast.packedGroup 2 0x5431484150c26002c0238013000a001c32182ab0186005c26784d50dce1acc00c800f057a01bc13e80cc801f003c2204019871a02c402e8916801f0fcc1fa800e802f03a430940158c26002c0238005000e190c155841d011600541d280b104fe23540a14015800a0054003400b8b5209940fe8613020e) (ReplayFast.packedGroup 1 0x1400080710006000400240038b4216ec0138002800300040014005800a193c0068612800b184c0048005000e004c00f85e30022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2133730 : (runProg 6 (evenMask 217) (s2133730,get4 s2133730 0) p2133730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h52 h56 h58 h60 h64 h75 h91 h92 h94 h107 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u89 := (R u92 (R u91 (R u75 Z1370 75) 91) 92)
  have u95 := (R u92 (R u91 (R u75 Z1373 75) 91) 92)
  have u83 := (R u92 (R u91 (R u75 Z1375 75) 91) 92)
  have u123 := (R u92 (R u91 (R u75 Z1377 75) 91) 92)
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2133730 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1839 u44 44) u52 52),(R u124 (R u92 Z3097 92) 124),Z4005⟩,⟨Z456,(R u121 (R u107 Z2102 107) 121),Z3339,Z4123⟩,⟨Z876,Z2371,Z3658,Z876⟩,⟨(R u56 Z1197 56),(R u101 Z2729 101),Z3882,(R u56 Z1197 56)⟩⟩,⟨⟨(R u65 Z68 65),(R u101 Z1892 101),(R u121 Z3143 121),(R Z4027 u90 90)⟩,⟨Z615,(R u107 Z2251 107),Z3445,Z615⟩,⟨Z976,(R Z2432 u79 79),Z3745,Z976⟩,⟨(R Z1472 u30 30),(R u56 Z2767 56),(R (R Z3940 u76 76) u84 84),(R Z1472 u30 30)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R u101 Z1936 101),(R (R Z3209 u94 94) u122 122),(R Z4066 u96 96)⟩,⟨(R Z704 u94 94),(R u101 Z2311 101),Z3515,(R Z704 u94 94)⟩,⟨Z1064,(R u57 (R u50 Z2493 50) 57),Z3782,Z1064⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z2817,Z3961,(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R u56 Z2025 56),(R u124 Z3296 124),Z4094⟩,⟨Z777,Z2346,Z3613,Z777⟩,⟨(R u7 Z1143 7),(R Z2616 u52 52),Z3832,(R u7 Z1143 7)⟩,⟨(R u50 Z1732 50),(R u57 Z2921 57),(R Z3983 u84 84),(R u50 Z1732 50)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1850,(R u57 Z3106 57),Z4010⟩,⟨Z484,(R (R Z2140 u44 44) u58 58),Z3373,Z4131⟩,⟨(R u50 Z880 50),Z2375,Z3665,(R u50 Z880 50)⟩,⟨(R u56 Z1202 56),(R u101 Z2742 101),(R Z3899 u84 84),(R u56 Z1202 56)⟩⟩,⟨⟨Z87,(R u101 Z1899 101),Z3155,(R Z4050 u96 96)⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u124 Z2261 124),Z3456,(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z2456 u44 44) u64 64),Z3757,(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z1499 u89 89) u95 95),(R u50 Z2771 50),(R (R Z3945 u76 76) u96 96),(R (R Z1499 u89 89) u95 95)⟩⟩,⟨⟨Z287,(R u101 Z1940 101),Z3230,(R Z4070 u96 96)⟩,⟨(R u7 Z720 7),Z2330,Z3528,(R u7 Z720 7)⟩,⟨(R Z1097 u30 30),(R u121 Z2525 121),Z3787,(R Z1097 u30 30)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2850,Z3966,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u1 Z395 1),(R u56 Z2031 56),Z3318,Z4102⟩,⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z2351,Z3617,(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R u71 Z1158 71),Z2623,Z3861,(R u71 Z1158 71)⟩,⟨Z1753,(R u57 Z2925 57),(R Z3987 u84 84),Z1753⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1868,(R u57 Z3116 57),(R Z4018 u90 90)⟩,⟨(R (R Z567 u11 11) u28 28),Z2150,Z3386,Z4139⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z2386,Z3689,(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u57 Z1254 57),(R u56 Z2755 56),(R Z3909 u96 96),(R u57 Z1254 57)⟩⟩,⟨⟨Z141,(R u37 Z1907 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4054⟩,⟨(R Z673 u30 30),(R u37 Z2278 37),Z3500,(R Z673 u30 30)⟩,⟨Z1032,(R (R Z2461 u44 44) u64 64),Z3761,Z1032⟩,⟨Z1562,(R (R Z2800 u114 114) u120 120),(R Z3949 u76 76),Z1562⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R u7 Z1971 7) 37),(R Z3234 u64 64),(R Z4078 u96 96)⟩,⟨Z764,Z2336,Z3564,Z764⟩,⟨Z1112,(R u50 Z2547 50),Z3803,Z1112⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u56 Z2875 56),Z3970,(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z444,Z2055,Z3324,Z4107⟩,⟨(R u65 Z856 65),Z2361,Z3632,(R u65 Z856 65)⟩,⟨Z1182,(R (R Z2644 u83 83) u123 123),Z3874,Z1182⟩,⟨(R Z1763 u114 114),(R (R u57 Z2929 57) u58 58),(R Z3992 u84 84),(R Z1763 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u37 (R Z1888 u5 5) 37),(R u121 Z3136 121),(R Z4022 u90 90)⟩,⟨(R (R Z572 u28 28) u44 44),(R Z2168 u122 122),Z3434,Z4160⟩,⟨Z924,(R u107 Z2409 107),Z3713,Z924⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2762,Z3929,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z161,(R u37 Z1912 37),Z3187,Z4060⟩,⟨Z685,(R u37 Z2291 37),Z3509,Z685⟩,⟨Z1051,Z2485,Z3775,Z1051⟩,⟨(R Z1574 u27 27),(R u56 Z2808 56),(R Z3955 u76 76),(R Z1574 u27 27)⟩⟩,⟨⟨(R u7 Z335 7),(R u101 (R u71 Z1997 71) 101),(R (R Z3260 u95 95) u123 123),Z4086⟩,⟨Z772,Z2342,Z3570,Z772⟩,⟨(R Z1127 u94 94),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3828,(R Z1127 u94 94)⟩,⟨Z1723,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3978,Z1723⟩⟩,⟨⟨Z452,(R u57 Z2074 57),Z3331,Z4115⟩,⟨(R u50 Z868 50),Z2367,Z3645,(R u50 Z868 50)⟩,⟨(R u56 Z1191 56),Z2700,Z3878,(R u56 Z1191 56)⟩,⟨(R u107 Z1799 107),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z3999 u90 90),(R u107 Z1799 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1842 u44 44) u52 52),(R u124 (R u92 Z3098 92) 124),Z4006⟩,⟨Z457,Z2117,Z3351,Z4128⟩,⟨(R u50 Z877 50),Z2372,Z3660,(R u50 Z877 50)⟩,⟨Z1199,(R u101 Z2732 101),Z3886,Z1199⟩⟩,⟨⟨(R u65 Z69 65),(R u101 Z1895 101),(R u121 Z3144 121),(R Z4029 u90 90)⟩,⟨(R Z620 u5 5),(R u124 (R u107 Z2252 107) 124),Z3449,(R Z620 u5 5)⟩,⟨Z982,Z2435,Z3746,Z982⟩,⟨(R (R (R Z1495 u89 89) u94 94) u95 95),(R u56 Z2768 56),(R Z3941 u76 76),(R (R (R Z1495 u89 89) u94 94) u95 95)⟩⟩,⟨⟨Z261,(R u101 Z1937 101),(R (R Z3210 u94 94) u122 122),(R Z4067 u96 96)⟩,⟨(R u7 Z707 7),(R u101 Z2317 101),Z3519,(R u7 Z707 7)⟩,⟨Z1067,(R u57 (R u50 Z2497 50) 57),Z3783,Z1067⟩,⟨(R (R Z1631 u28 28) u64 64),Z2824,(R Z3962 u90 90),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R u56 Z2027 56),(R u124 Z3302 124),Z4099⟩,⟨Z778,Z2347,Z3614,Z778⟩,⟨(R u7 Z1146 7),(R Z2617 u52 52),Z3833,(R u7 Z1146 7)⟩,⟨Z1734,(R u57 Z2922 57),(R (R Z3984 u84 84) u96 96),Z1734⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1856,(R u57 Z3110 57),Z4012⟩,⟨(R (R (R Z487 u73 73) u76 76) u90 90),(R (R Z2141 u44 44) u58 58),Z3382,Z4133⟩,⟨Z881,Z2376,Z3666,Z881⟩,⟨(R u57 Z1242 57),(R u101 Z2745 101),Z3901,(R u57 Z1242 57)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u101 Z1901 101),Z3158,Z4051⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u124 Z2263 124),Z3458,(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z2458 u44 44) u64 64),Z3758,(R (R Z996 u28 28) u52 52)⟩,⟨Z1555,(R u50 Z2772 50),(R Z3946 u76 76),Z1555⟩⟩,⟨⟨Z288,(R u101 Z1941 101),Z3231,(R Z4072 u96 96)⟩,⟨(R u7 Z725 7),Z2332,Z3531,(R u7 Z725 7)⟩,⟨(R Z1098 u30 30),(R u121 Z2529 121),Z3789,(R Z1098 u30 30)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z2853 u120 120),Z3967,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R Z410 u11 11),Z2033,Z3319,Z4103⟩,⟨(R u1 Z814 1),Z2353,Z3618,(R u1 Z814 1)⟩,⟨(R u71 Z1165 71),Z2626,Z3866,(R u71 Z1165 71)⟩,⟨Z1756,(R u57 Z2926 57),(R Z3988 u84 84),Z1756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1869,(R u57 Z3117 57),(R (R Z4019 u90 90) u96 96)⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R Z2164 u122 122),Z3390,Z4148⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z2392,Z3708,(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u56 Z2757 56),Z3918,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z155,(R u37 Z1908 37),(R (R Z3182 u30 30) u64 64),Z4055⟩,⟨Z674,(R u37 Z2281 37),Z3501,Z674⟩,⟨(R Z1044 u5 5),Z2475,Z3762,(R Z1044 u5 5)⟩,⟨Z1563,(R (R Z2802 u114 114) u120 120),(R Z3950 u76 76),Z1563⟩⟩,⟨⟨(R u71 Z322 71),(R u37 (R u7 Z1973 7) 37),(R Z3235 u64 64),Z4082⟩,⟨Z765,Z2339,Z3566,Z765⟩,⟨Z1115,(R u50 Z2560 50),Z3823,Z1115⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3971,(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z446,(R Z2061 u120 120),Z3325,Z4112⟩,⟨(R (R Z859 u83 83) u89 89),Z2362,Z3635,(R (R Z859 u83 83) u89 89)⟩,⟨Z1184,(R (R Z2645 u83 83) u123 123),Z3875,Z1184⟩,⟨Z1765,(R u121 Z2939 121),(R Z3994 u84 84),Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u101 Z1889 101),(R u121 Z3137 121),(R Z4023 u90 90)⟩,⟨Z599,(R Z2169 u122 122),Z3436,Z4161⟩,⟨(R Z938 u27 27),Z2411,Z3715,(R Z938 u27 27)⟩,⟨Z1447,(R u56 (R u50 Z2764 50) 56),Z3935,Z1447⟩⟩,⟨⟨Z163,(R u37 Z1913 37),(R Z3205 u122 122),Z4063⟩,⟨(R Z699 u94 94),Z2299,Z3510,(R Z699 u94 94)⟩,⟨Z1054,Z2487,Z3776,Z1054⟩,⟨(R Z1579 u27 27),(R u56 Z2811 56),(R Z3958 u76 76),(R Z1579 u27 27)⟩⟩,⟨⟨(R u7 Z337 7),(R u101 (R u71 Z1999 71) 101),(R (R Z3262 u95 95) u123 123),Z4089⟩,⟨Z774,Z2343,Z3589,Z774⟩,⟨(R Z1128 u94 94),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3829,(R Z1128 u94 94)⟩,⟨(R u50 Z1724 50),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3979,(R u50 Z1724 50)⟩⟩,⟨⟨Z453,(R u57 Z2083 57),Z3333,Z4118⟩,⟨Z869,Z2368,Z3651,Z869⟩,⟨Z1193,(R u37 Z2703 37),Z3879,Z1193⟩,⟨(R Z1814 u67 67),(R u57 Z3010 57),Z4001,(R Z1814 u67 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1843 u44 44) u52 52),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4007⟩,⟨Z459,Z2135,Z3353,Z4129⟩,⟨Z878,Z2373,Z3661,Z878⟩,⟨(R u56 Z1200 56),(R u101 Z2736 101),(R Z3895 u76 76),(R u56 Z1200 56)⟩⟩,⟨⟨(R u65 Z70 65),(R u101 Z1896 101),(R u121 Z3149 121),(R Z4032 u90 90)⟩,⟨(R Z621 u5 5),(R u124 (R u107 Z2255 107) 124),Z3452,(R Z621 u5 5)⟩,⟨(R (R Z992 u28 28) u52 52),Z2437,Z3754,(R (R Z992 u28 28) u52 52)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u95 95),(R u56 Z2769 56),(R (R Z3942 u76 76) u90 90),(R (R (R Z1496 u89 89) u94 94) u95 95)⟩⟩,⟨⟨(R Z269 u5 5),(R u101 Z1938 101),Z3211,(R Z4068 u96 96)⟩,⟨(R u7 Z713 7),Z2325,Z3521,(R u7 Z713 7)⟩,⟨(R Z1072 u69 69),(R u57 Z2499 57),Z3784,(R Z1072 u69 69)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z2843,Z3964,(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R u56 Z2028 56),(R (R Z3314 u96 96) u120 120),Z4100⟩,⟨Z780,Z2348,Z3615,Z780⟩,⟨(R u7 Z1148 7),(R Z2618 u52 52),Z3853,(R u7 Z1148 7)⟩,⟨Z1749,(R u57 Z2923 57),(R Z3985 u84 84),Z1749⟩⟩⟩,⟨⟨⟨Z35,Z1865,(R u57 Z3111 57),Z4015⟩,⟨(R (R (R Z490 u73 73) u76 76) u90 90),(R Z2142 u58 58),Z3384,Z4135⟩,⟨(R u50 Z882 50),Z2382,Z3668,(R u50 Z882 50)⟩,⟨(R u57 Z1244 57),Z2753,(R Z3903 u90 90),(R u57 Z1244 57)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 (R Z1904 u69 69) 101),(R (R Z3179 u58 58) u64 64),Z4052⟩,⟨Z652,(R u124 Z2266 124),Z3469,Z652⟩,⟨Z1023,(R Z2459 u64 64),Z3759,Z1023⟩,⟨Z1556,Z2788,(R Z3947 u76 76),Z1556⟩⟩,⟨⟨Z290,Z1958,(R Z3232 u64 64),(R Z4074 u96 96)⟩,⟨Z758,Z2333,Z3534,Z758⟩,⟨(R Z1102 u30 30),(R u121 Z2532 121),Z3792,(R Z1102 u30 30)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z2856 u120 120),Z3968,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z440,Z2048,Z3321,Z4104⟩,⟨(R u65 Z843 65),Z2358,Z3619,(R u65 Z843 65)⟩,⟨(R u71 Z1171 71),(R Z2641 u123 123),Z3868,(R u71 Z1171 71)⟩,⟨(R Z1759 u114 114),(R u57 Z2927 57),(R Z3989 u84 84),(R Z1759 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1870,(R u57 Z3118 57),(R Z4020 u90 90)⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R Z2166 u122 122),Z3408,Z4151⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z2404 u43 43),Z3710,(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u50 Z2758 50),Z3921,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z156,(R u37 Z1910 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4056⟩,⟨(R Z675 u30 30),(R u37 Z2285 37),Z3505,(R Z675 u30 30)⟩,⟨(R Z1046 u5 5),Z2482,Z3763,(R Z1046 u5 5)⟩,⟨Z1568,Z2806,(R Z3951 u76 76),Z1568⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R u37 (R u7 Z1974 7) 37),(R Z3236 u64 64),Z4084⟩,⟨Z770,Z2340,Z3568,Z770⟩,⟨(R Z1123 u94 94),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3826,(R Z1123 u94 94)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3973,(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z450,Z2064,Z3327,Z4113⟩,⟨Z864,Z2365,Z3639,Z864⟩,⟨Z1187,(R u124 Z2681 124),Z3876,Z1187⟩,⟨(R Z1787 u43 43),(R u121 Z2940 121),(R Z3997 u84 84),(R Z1787 u43 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u101 Z1890 101),(R u121 Z3138 121),(R Z4024 u90 90)⟩,⟨Z603,(R (R u107 Z2217 107) u123 123),Z3437,Z4167⟩,⟨(R Z943 u27 27),(R u107 Z2414 107),Z3733,(R Z943 u27 27)⟩,⟨(R Z1469 u30 30),(R u56 (R u50 Z2765 50) 56),Z3937,(R Z1469 u30 30)⟩⟩,⟨⟨Z164,(R u101 Z1932 101),(R (R Z3206 u94 94) u122 122),Z4064⟩,⟨(R Z702 u94 94),(R u101 Z2304 101),Z3512,(R Z702 u94 94)⟩,⟨Z1058,Z2488,Z3778,Z1058⟩,⟨(R (R Z1627 u28 28) u30 30),(R u56 Z2813 56),(R Z3959 u76 76),(R (R Z1627 u28 28) u30 30)⟩⟩,⟨⟨(R u7 Z339 7),(R u101 (R u71 Z2000 71) 101),(R u124 Z3291 124),Z4090⟩,⟨Z775,Z2344,Z3591,Z775⟩,⟨(R u7 Z1137 7),Z2594,Z3830,(R u7 Z1137 7)⟩,⟨(R u50 Z1726 50),(R u57 Z2919 57),(R Z3980 u84 84),(R u50 Z1726 50)⟩⟩,⟨⟨Z454,(R u121 (R u107 Z2093 107) 121),Z3335,Z4119⟩,⟨(R u50 Z873 50),Z2369,Z3653,(R u50 Z873 50)⟩,⟨(R u56 Z1195 56),(R u37 Z2710 37),Z3880,(R u56 Z1195 56)⟩,⟨Z1818,(R (R (R Z3024 u27 27) u43 43) u60 60),(R Z4002 u96 96),Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z1844 u44 44) u52 52),Z3105,Z4008⟩,⟨Z460,(R (R Z2138 u44 44) u58 58),Z3372,Z4130⟩,⟨(R u50 Z879 50),Z2374,Z3663,(R u50 Z879 50)⟩,⟨(R u56 Z1201 56),(R u101 Z2738 101),Z3897,(R u56 Z1201 56)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1898 101),(R u121 Z3150 121),(R Z4033 u90 90)⟩,⟨Z635,(R u124 (R u107 Z2257 107) 124),Z3454,Z635⟩,⟨(R Z993 u52 52),Z2444,Z3756,(R Z993 u52 52)⟩,⟨(R (R Z1498 u89 89) u94 94),(R u50 Z2770 50),(R Z3944 u76 76),(R (R Z1498 u89 89) u94 94)⟩⟩,⟨⟨(R Z270 u5 5),(R u101 Z1939 101),Z3229,(R Z4069 u96 96)⟩,⟨(R u7 Z719 7),Z2329,Z3524,(R u7 Z719 7)⟩,⟨Z1076,(R u57 Z2503 57),Z3786,Z1076⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2847,(R Z3965 u96 96),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u71 Z369 71),(R u56 Z2030 56),Z3317,Z4101⟩,⟨Z799,Z2349,Z3616,Z799⟩,⟨(R u7 Z1149 7),(R Z2619 u52 52),Z3854,(R u7 Z1149 7)⟩,⟨Z1751,(R u57 Z2924 57),(R Z3986 u84 84),Z1751⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1866,(R u57 Z3112 57),Z4016⟩,⟨Z557,(R (R Z2143 u44 44) u58 58),Z3385,Z4138⟩,⟨(R u50 Z884 50),Z2385,Z3670,(R u50 Z884 50)⟩,⟨(R u57 Z1245 57),(R u56 (R u50 Z2754 50) 56),Z3907,(R u57 Z1245 57)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 Z1906 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4053⟩,⟨Z665,Z2276,Z3498,Z665⟩,⟨Z1025,(R (R Z2460 u44 44) u64 64),Z3760,Z1025⟩,⟨Z1557,Z2799,(R Z3948 u76 76),Z1557⟩⟩,⟨⟨Z293,(R u37 (R u7 Z1962 7) 37),(R Z3233 u64 64),(R Z4077 u96 96)⟩,⟨Z761,Z2335,Z3563,Z761⟩,⟨Z1109,(R Z2537 u114 114),Z3801,Z1109⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u56 Z2862 56),Z3969,(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z443,Z2052,Z3322,Z4105⟩,⟨(R u65 Z847 65),Z2359,Z3620,(R u65 Z847 65)⟩,⟨(R (R Z1177 u83 83) u95 95),(R (R Z2642 u83 83) u123 123),Z3873,(R (R Z1177 u83 83) u95 95)⟩,⟨(R Z1761 u114 114),(R u57 Z2928 57),(R Z3990 u84 84),(R Z1761 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u37 Z1875 37),(R u121 Z3132 121),(R Z4021 u90 90)⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R Z2167 u122 122),Z3433,Z4152⟩,⟨Z921,(R Z2408 u43 43),Z3712,Z921⟩,⟨(R (R Z1312 u28 28) u58 58),(R u50 Z2760 50),Z3925,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z158,(R u37 Z1911 37),Z3186,Z4058⟩,⟨(R Z678 u30 30),(R u37 Z2287 37),Z3508,(R Z678 u30 30)⟩,⟨(R Z1049 u5 5),Z2484,Z3764,(R Z1049 u5 5)⟩,⟨Z1569,(R u56 Z2807 56),(R Z3953 u76 76),Z1569⟩⟩,⟨⟨Z334,(R u101 (R u71 Z1988 71) 101),(R (R Z3259 u95 95) u123 123),Z4085⟩,⟨Z771,Z2341,Z3569,Z771⟩,⟨(R Z1126 u94 94),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3827,(R Z1126 u94 94)⟩,⟨Z1712,(R (R u56 Z2883 56) u64 64),Z3975,Z1712⟩⟩,⟨⟨Z451,(R u57 Z2070 57),Z3328,Z4114⟩,⟨Z866,Z2366,Z3642,Z866⟩,⟨(R u56 Z1189 56),(R (R (R Z2696 u84 84) u114 114) u120 120),Z3877,(R u56 Z1189 56)⟩,⟨(R Z1791 u43 43),(R u121 Z2942 121),(R Z3998 u84 84),(R Z1791 u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1891 101),(R u121 Z3142 121),(R Z4025 u90 90)⟩,⟨Z612,(R u107 Z2250 107),Z3439,Z612⟩,⟨Z971,(R u107 Z2420 107),Z3738,Z971⟩,⟨(R Z1470 u30 30),(R u56 (R u50 Z2766 50) 56),(R Z3939 u76 76),(R Z1470 u30 30)⟩⟩,⟨⟨Z180,(R u101 Z1934 101),(R (R Z3207 u94 94) u122 122),(R Z4065 u96 96)⟩,⟨(R Z703 u94 94),(R u101 Z2310 101),Z3514,(R Z703 u94 94)⟩,⟨Z1060,(R u57 (R u50 Z2490 50) 57),Z3780,Z1060⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2815 56),(R Z3960 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z2011,Z3293,Z4093⟩,⟨Z776,Z2345,Z3610,Z776⟩,⟨(R u7 Z1141 7),(R Z2615 u52 52),Z3831,(R u7 Z1141 7)⟩,⟨(R u50 Z1729 50),(R u57 Z2920 57),(R (R Z3981 u84 84) u90 90),(R u50 Z1729 50)⟩⟩,⟨⟨Z455,(R u121 Z2096 121),Z3337,Z4122⟩,⟨Z875,Z2370,Z3654,Z875⟩,⟨Z1196,Z2722,Z3881,Z1196⟩,⟨Z1831,(R u124 (R u92 Z3096 92) 124),Z4004,Z1831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2133730 ok2133730)
