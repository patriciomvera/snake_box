import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3293455) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1335331) (lf 1135012671898730652) (lf 6510338135)) (node (node (lf 918820095555379332) (lf 3277185) (lf 918820095555379332) (lf 918820095555379332)) (lf 57727649128487) (lf 125908377182341) (lf 4353927054535982596134)) (node (node (lf 117108257235077) (lf 100066832859176) (lf 117108257235077) (lf 117108257235077)) (lf 3154468903) (lf 663631) (lf 13429720636300764741676)) (node (node (lf 3394471143134332141588) (lf 126456722931776) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 531454995955236886) (lf 9076798001593970114710) (lf 16712130775))) (node (node (node (lf 11074084997) (lf 3326247) (lf 11074084997) (lf 11074084997)) (lf 55528088969251) (lf 106115691405495) (lf 6510338081)) (node (node (lf 3288473613) (lf 1695879) (lf 3288473613) (lf 3288473613)) (lf 8560081976655523119240) (lf 48933166964745) (lf 57731273498697)) (node (node (lf 84023517438318590189256710) (lf 102266124582956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 26941189365801) (lf 14027432081) (lf 130307497500845)) (node (node (lf 4228128799) (lf 2031811) (lf 4228128799) (lf 4228128799)) (lf 16711491737) (lf 136904298930391) (lf 1007707))) (node (node (node (lf 1122313) (lf 3162443) (lf 1122313) (lf 1122313)) (lf 125905692598437) (lf 12953575601) (lf 7181492323)) (node (node (lf 1543675923) (lf 94568200896536) (lf 1543675923) (lf 1543675923)) (lf 129205167055019) (lf 7969930299079227113608) (lf 15638241481)) (node (node (lf 396334361072533512) (lf 109963377180726) (lf 396334361072533512) (lf 396334361072533512)) (lf 97318390276241) (lf 14430134419) (lf 130857723101360)) (node (node (lf 35736342749213) (lf 15033172047) (lf 35736342749213) (lf 35736342749213)) (lf 7010609527555859234970) (lf 9150593986187843240088) (lf 139105000063164))) (node (node (node (lf 7379382255801213173892) (lf 3195235) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 88859811084653856798556166) (lf 55531042054213) (lf 468429893160960036)) (node (node (lf 5704425491) (lf 92369446043676) (lf 5704425491) (lf 5704425491)) (lf 130304007577771) (lf 1679437) (lf 15906726115)) (node (node (lf 10404369013426501148690) (lf 116560715481146) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3691405347) (lf 117112082825364) (lf 2023603)) (node (node (lf 106113677910173) (lf 123159664394326) (lf 106113677910173) (lf 106113677910173)) (lf 8389140541) (lf 68725718605909) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 1597573) (lf 1597573)) (lf 3615787041520735256611) (lf 35738356244535) (lf 6376054815)) (node (node (lf 1187975) (lf 10470088732) (lf 1187975) (lf 1187975)) (lf 468400752277372964) (lf 1630279) (lf 131407277777095)) (node (node (lf 954846693886673028) (lf 13087604776) (lf 954846693886673028) (lf 954846693886673028)) (lf 4058562945784431853606) (lf 1712335) (lf 15906726061)) (node (node (lf 86322065875085) (lf 13423370312) (lf 86322065875085) (lf 86322065875085)) (lf 12819292311) (lf 48934106603545) (lf 16577650871))) (node (node (node (lf 13221601413) (lf 3326251) (lf 13221601413) (lf 13221601413)) (lf 24741763391493) (lf 106115691372703) (lf 123710025179345)) (node (node (lf 5436088337) (lf 14362402902) (lf 5436088337) (lf 5436088337)) (lf 32438613270563) (lf 3837319128084159971396) (lf 1621353597059760200)) (node (node (lf 100615985488019) (lf 13892943916) (lf 100615985488019) (lf 100615985488019)) (lf 26941055115281) (lf 8265082710607389065360) (lf 7449927727)) (node (node (lf 6375858207) (lf 13893173320) (lf 6375858207) (lf 6375858207)) (lf 136352328122520) (lf 136903762043033) (lf 16980599019))) (node (node (node (lf 40134925950981) (lf 3293515) (lf 40134925950981) (lf 40134925950981)) (lf 1026915284316102818) (lf 869299194305052832) (lf 15772459235)) (node (node (lf 3025491222364862709779) (lf 10201096216) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1053944579064430763) (lf 8560262142083443753096) (lf 128108474212521)) (node (node (lf 10805780629) (lf 117659958689846) (lf 10805780629) (lf 10805780629)) (lf 11879686289) (lf 51132995625029) (lf 974947)) (node (node (lf 35736342732825) (lf 15435874383) (lf 35736342732825) (lf 35736342732825)) (lf 9224218816401005428890) (lf 6241869851) (lf 1007679))) (node (node (node (lf 24740957921293) (lf 3211625) (lf 24740957921293) (lf 24740957921293)) (lf 100617059377319) (lf 55531042021381) (lf 130307497435301)) (node (node (lf 1677893637) (lf 105563585773596) (lf 1677893637) (lf 1677893637)) (lf 130304812884133) (lf 7315497029) (lf 16040943787)) (node (node (lf 102814874558611) (lf 126456320278586) (lf 102814874558611) (lf 102814874558611)) (lf 12282388643) (lf 47834326425623) (lf 1859795)) (node (node (lf 123708011454623) (lf 138552827412566) (lf 123708011454623) (lf 123708011454623)) (lf 68723570745373) (lf 68725987057749) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3244315) (lf 1597587) (lf 1597587)) (lf 15235063971) (lf 4362592287) (lf 123710025162911)) (node (node (lf 1302663) (lf 12214255623) (lf 1302663) (lf 1302663)) (lf 97318121824421) (lf 98531217821735768159698950) (lf 131407143297191)) (node (node (lf 30238247673875) (lf 116559507521576) (lf 30238247673875) (lf 30238247673875)) (lf 11745452199) (lf 1712209) (lf 16980484325)) (node (node (lf 6936696433977169445004) (lf 14362894422) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12953510041) (lf 53332287332425) (lf 16712016089))) (node (node (node (lf 73735) (lf 3178821) (lf 73735) (lf 73735)) (lf 55528088969221) (lf 864796144030826654) (lf 1013431976446263456)) (node (node (lf 14026940557) (lf 15301927012) (lf 14026940557) (lf 14026940557)) (lf 58827831861283) (lf 3837319128084159971336) (lf 128108608659625)) (node (node (lf 7895918115861830975622) (lf 125355869110316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11215908654132681342992) (lf 5704933395) (lf 16040911023)) (node (node (lf 14966595743) (lf 125357748158536) (lf 14966595743) (lf 14966595743)) (lf 4501275802401721630746) (lf 136903762026697) (lf 16846119099))) (node (node (node (lf 40134926082057) (lf 3227987) (lf 40134926082057) (lf 40134926082057)) (lf 1368103) (lf 811075) (lf 15772442787)) (node (node (lf 14161191059) (lf 13892780056) (lf 14161191059) (lf 14161191059)) (lf 59926672416811) (lf 1794253) (lf 136904835670185)) (node (node (lf 14563877001) (lf 16644489270) (lf 14563877001) (lf 14563877001)) (lf 12953460881) (lf 396363501956268052) (lf 1007699)) (node (node (lf 35736342700049) (lf 16912449615) (lf 35736342700049) (lf 35736342700049)) (lf 4094124077) (lf 14967070931) (lf 8255299647))) (node (node (node (lf 9887797121271134814221) (lf 3342701) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 127005338427555) (lf 125907840344261) (lf 1062975421309026468)) (node (node (lf 46731190509573) (lf 116558702215196) (lf 46731190509573) (lf 46731190509573)) (lf 8707655931444491223180) (lf 3984911095072614285324) (lf 1941613)) (node (node (lf 120409073901723) (lf 13087801408) (lf 120409073901723) (lf 120409073901723)) (lf 837769598262853778) (lf 4353854988144777674774) (lf 2023543)) (node (node (lf 106113677893777) (lf 138553498501216) (lf 106113677893777) (lf 106113677893777)) (lf 103916399599773) (lf 68725718556749) (lf 3178761)))) (node (node (node (node (lf 872488965) (lf 3178785) (lf 872488965) (lf 872488965)) (lf 8338730055520019054755) (lf 4228341807) (lf 1004422578034032798)) (node (node (lf 927837191354318982) (lf 12886007872) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879653541) (lf 8486466157489704943750) (lf 9076843046387410583718)) (node (node (lf 47832447000599) (lf 126455112319016) (lf 47832447000599) (lf 47832447000599)) (lf 16040452263) (lf 12396644407632502292496) (lf 16980484269)) (node (node (lf 846764701413179532) (lf 15302418532) (lf 846764701413179532) (lf 846764701413179532)) (lf 16711606425) (lf 123709622509781) (lf 8389615723))) (node (node (node (lf 1122439) (lf 3162439) (lf 1122439) (lf 1122439)) (lf 95119098552483) (lf 4362592289) (lf 1859683)) (node (node (lf 11879587985) (lf 2031751) (lf 11879587985) (lf 11879587985)) (lf 102816082665643) (lf 119311039013063) (lf 136904835915977)) (node (node (lf 144128933447761928) (lf 102266795671606) (lf 144128933447761928) (lf 144128933447761928)) (lf 106114751783081) (lf 14430150867) (lf 15906709713)) (node (node (lf 14966579351) (lf 14227767375) (lf 14966579351) (lf 14966579351)) (lf 138001394393259) (lf 123709622395033) (lf 68726792364093))) (node (node (node (lf 110511187435657) (lf 3244383) (lf 110511187435657) (lf 110511187435657)) (lf 56628003282983) (lf 1859779) (lf 59930162520133)) (node (node (lf 1220629) (lf 125354526933016) (lf 1220629) (lf 1220629)) (lf 3984766962290204688420) (lf 1794243) (lf 7449960491)) (node (node (lf 32437673631771) (lf 13087752250) (lf 32437673631771) (lf 32437673631771)) (lf 483379) (lf 119311307415701) (lf 549504032302579762)) (node (node (lf 87046200935750735069642768) (lf 125358553464916) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860077) (lf 16846119067) (lf 1024065))) (node (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (lf 8486322024707295297670) (lf 125907571875973) (lf 57731273252903)) (node (node (lf 117108257235091) (lf 126454307012636) (lf 117108257235091) (lf 117108257235091)) (lf 3288719403) (lf 15906480325) (lf 68726792429645)) (node (node (lf 1286173) (lf 116561118134336) (lf 1286173) (lf 1286173)) (lf 65424633159703) (lf 8191327264458147414166) (lf 7986798679)) (node (node (lf 123705863905425) (lf 16644882534) (lf 123705863905425) (lf 123705863905425)) (lf 139101174472877) (lf 105180088500219139439820828) (lf 3162383))))) (node (node (node (node (node (lf 1106053) (lf 3326223) (lf 1106053) (lf 1106053)) (lf 2886000675) (lf 1135011022429847708) (lf 6510338079)) (node (node (lf 918828891648401540) (lf 10200743943) (lf 918828891648401540) (lf 918828891648401540)) (lf 57727112241161) (lf 7822338331541218279556) (lf 4353900032388126785574)) (node (node (lf 117108525670533) (lf 102265856147496) (lf 117108525670533) (lf 117108525670533)) (lf 4228243495) (lf 647239) (lf 13429788191944845393964)) (node (node (lf 3394471143134332092428) (lf 16644571200) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 531458844581478422) (lf 1777753) (lf 16712130743))) (node (node (node (lf 13221568645) (lf 3195179) (lf 13221568645) (lf 13221568645)) (lf 3020202019) (lf 106115691405487) (lf 53332555735073)) (node (node (lf 2214731785) (lf 14227767303) (lf 2214731785) (lf 2214731785)) (lf 1400875) (lf 57730333745221) (lf 57731273498665)) (node (node (lf 84023517546408279781031942) (lf 105564659515436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416622125) (lf 15101206729) (lf 139104127393965)) (node (node (lf 2080595991) (lf 16912449603) (lf 2080595991) (lf 2080595991)) (lf 105565331456152) (lf 123709622509721) (lf 1007675))) (node (node (node (lf 40133315338245) (lf 3195211) (lf 40133315338245) (lf 40133315338245)) (lf 125905424130181) (lf 12953559217) (lf 6913024035)) (node (node (lf 1812127763) (lf 100065759117336) (lf 1812127763) (lf 1812127763)) (lf 129205167022243) (lf 8560226109437932765320) (lf 15638241449)) (node (node (lf 88520954929301) (lf 12214460470) (lf 88520954929301) (lf 88520954929301)) (lf 11879686313) (lf 14698569875) (lf 130857454665904)) (node (node (lf 35736342749209) (lf 15034081376) (lf 35736342749209) (lf 35736342749209)) (lf 9224227824150620029098) (lf 9150562459341049888920) (lf 16980590780))) (node (node (node (lf 7379454317793297612932) (lf 3228003) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 88859811120685952352403462) (lf 46734143692805) (lf 486444291670442020)) (node (node (lf 15944596496389) (lf 94568469331996) (lf 15944596496389) (lf 15944596496389)) (lf 103915728511141) (lf 5436448837) (lf 15906726059)) (node (node (lf 87421711769747) (lf 117660227125306) (lf 87421711769747) (lf 87421711769747)) (lf 3691405331) (lf 118761551593620) (lf 2056419)) (node (node (lf 123705863954589) (lf 125358687682646) (lf 123705863954589) (lf 123705863954589)) (lf 4094009373) (lf 51133398294557) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3326231) (lf 1204359) (lf 1204359)) (lf 11208532131) (lf 4362592315) (lf 105784551419033653416149022)) (node (node (lf 1302673) (lf 11274616839) (lf 1302673) (lf 1302673)) (lf 468396903785332744) (lf 56630687899719) (lf 131407143526599)) (node (node (lf 954848893111279748) (lf 109962437656616) (lf 954848893111279748) (lf 954848893111279748)) (lf 11879702695) (lf 1695943) (lf 139104127639781)) (node (node (lf 103914386186389) (lf 14227767363) (lf 103914386186389) (lf 103914386186389)) (lf 12282290327) (lf 53332287348809) (lf 1117028512710705334))) (node (node (node (lf 11074183301) (lf 3178801) (lf 11074183301) (lf 11074183301)) (lf 55528357437477) (lf 105015911309487) (lf 123710025113761)) (node (node (lf 2951695242168969035784) (lf 15033171975) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 58826892337187) (lf 3246987285079943315464) (lf 15638257893)) (node (node (lf 118209782145171) (lf 116559775957036) (lf 118209782145171) (lf 118209782145171)) (lf 35737416605713) (lf 1728595) (lf 13503516619794991923246)) (node (node (lf 3468267126628559306774) (lf 116561655005256) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 1531963) (lf 123709622493385) (lf 16980599003))) (node (node (node (lf 22541666230281) (lf 3342667) (lf 22541666230281) (lf 22541666230281)) (lf 1026913085091496068) (lf 565315) (lf 15369789603)) (node (node (lf 10134659219) (lf 13087473688) (lf 10134659219) (lf 10134659219)) (lf 1053944578930204834) (lf 12175328519692063703106) (lf 16712016073)) (node (node (lf 10268876937) (lf 123157516910646) (lf 10268876937) (lf 10268876937)) (lf 106114751733905) (lf 51133264076869) (lf 974931)) (node (node (lf 53328528777241) (lf 15436734566) (lf 53328528777241) (lf 53328528777241)) (lf 9224227823600260169882) (lf 6376087579) (lf 974911))) (node (node (node (lf 24740957888517) (lf 3228009) (lf 24740957888517) (lf 24740957888517)) (lf 127005338443943) (lf 97926090784102505085681668) (lf 1062977070778040516)) (node (node (lf 46730922074117) (lf 13087506460) (lf 46730922074117) (lf 46730922074117)) (lf 130303739076749) (lf 7315628109) (lf 15772442795)) (node (node (lf 120407060603027) (lf 16644522042) (lf 120407060603027) (lf 120407060603027)) (lf 12282388627) (lf 4353854988144777773126) (lf 1859763)) (node (node (lf 88521223381137) (lf 125359358771296) (lf 88521223381137) (lf 88521223381137)) (lf 106115557187757) (lf 53332555767837) (lf 3293443)))) (node (node (node (node (lf 1597603) (lf 3277083) (lf 1597603) (lf 1597603)) (lf 11476983971) (lf 34638576148527) (lf 122610245099679)) (node (node (lf 1433735) (lf 12214919222) (lf 1433735) (lf 1433735)) (lf 11879653543) (lf 127008023060679) (lf 9076870068535266394310)) (node (node (lf 47830433718291) (lf 117659019165736) (lf 47830433718291) (lf 47830433718291)) (lf 12819226795) (lf 53331750395977) (lf 15906676941)) (node (node (lf 720662262378037388) (lf 15033172035) (lf 720662262378037388) (lf 720662262378037388)) (lf 16711688375) (lf 53332287332377) (lf 136905708339416))) (node (node (node (lf 188423) (lf 3195205) (lf 188423) (lf 188423)) (lf 3020201989) (lf 860289795624386718) (lf 123709958062240)) (node (node (lf 10805715081) (lf 15435874311) (lf 10805715081) (lf 10805715081)) (lf 10994736874783114616866) (lf 3837319128084159954952) (lf 16712016103)) (node (node (lf 7896026205551489900678) (lf 126455380754476) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 97318524526761) (lf 6107619411) (lf 1076488969238724782)) (node (node (lf 10671579287) (lf 126457259802696) (lf 10671579287) (lf 10671579287)) (lf 4501284809600976371738) (lf 119311307448473) (lf 1135045110511911098))) (node (node (node (lf 79791760533807327459983364) (lf 3342675) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 30239321546787) (lf 1614019) (lf 8634112179769926238370)) (node (node (lf 10403111059) (lf 116558433779736) (lf 10403111059) (lf 10403111059)) (lf 59926403964941) (lf 1925325) (lf 1925227)) (node (node (lf 7969714099905612644488) (lf 138550679928886) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7084346957107568115856) (lf 414377900465750036) (lf 811091)) (node (node (lf 53328528744465) (lf 16913129596) (lf 53328528744465) (lf 53328528744465)) (lf 4094124061) (lf 16846151899) (lf 7449862207))) (node (node (node (lf 86321394720901) (lf 3211631) (lf 86321394720901) (lf 86321394720901)) (lf 127005875298467) (lf 112713432342661) (lf 1062977070777794724)) (node (node (lf 5704491029) (lf 117658213859356) (lf 5704491029) (lf 5704491029)) (lf 8707709976289488486540) (lf 14027432133) (lf 68726792478821)) (node (node (lf 120409073868947) (lf 109964048269376) (lf 120409073868947) (lf 120409073868947)) (lf 1499191) (lf 119311441748167) (lf 974951)) (node (node (lf 123705863938193) (lf 126459138850916) (lf 123705863938193) (lf 123705863938193)) (lf 139100906021037) (lf 51132995575837) (lf 3227913)))) (node (node (node (node (lf 4630585349) (lf 3277089) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 4228341791) (lf 1843297)) (node (node (lf 1187857) (lf 1597575) (lf 1187857) (lf 1187857)) (lf 11342749833) (lf 1646665) (lf 9076870068535266164902)) (node (node (lf 47832446984211) (lf 16644374568) (lf 47832446984211) (lf 47832446984211)) (lf 16040583343) (lf 123709085556937) (lf 15906480301)) (node (node (lf 1302559) (lf 15435874371) (lf 1302559) (lf 1302559)) (lf 12953395353) (lf 119311441764553) (lf 8389615707))) (node (node (node (lf 1237127) (lf 3211591) (lf 1237127) (lf 1237127)) (lf 125905424130211) (lf 4362477601) (lf 6913040483)) (node (node (lf 14027071633) (lf 16912539772) (lf 14027071633) (lf 14027071633)) (lf 102815948431523) (lf 119311039013061) (lf 136904835915945)) (node (node (lf 396334361072549908) (lf 105565330604086) (lf 396334361072549908) (lf 396334361072549908)) (lf 11879702697) (lf 14698586323) (lf 130857723298000)) (node (node (lf 14966841503) (lf 14228774996) (lf 14966841503) (lf 14966841503)) (lf 105015911276699) (lf 136904298930329) (lf 563017030879117372))) (node (node (node (lf 110512261177481) (lf 3277151) (lf 110512261177481) (lf 110512261177481)) (lf 56628540153895) (lf 1613893) (lf 59930430971973)) (node (node (lf 1677893651) (lf 126454038577176) (lf 1677893651) (lf 1677893651)) (lf 3984766960640735870988) (lf 1925315) (lf 7181459499)) (node (node (lf 32437539397651) (lf 109963645616186) (lf 32437539397651) (lf 32437539397651)) (lf 417827) (lf 118761551708356) (lf 2056439)) (node (node (lf 87046201075363972919820304) (lf 126458065109076) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570860061) (lf 1126021967331868826) (lf 794689))) (node (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (lf 1384489) (lf 125908377247941) (lf 56631493189671)) (node (node (lf 117108525670547) (lf 16644276252) (lf 117108525670547) (lf 117108525670547)) (lf 3288719399) (lf 13758931085) (lf 68726792429613)) (node (node (lf 51129505521685) (lf 117660629778496) (lf 51129505521685) (lf 51129505521685)) (lf 279253416822489110) (lf 9076798002144061571222) (lf 7986798647)) (node (node (lf 123708011454617) (lf 138553901154406) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472861) (lf 105181121531399715726917660) (lf 3211535))))) (node (node (node (node (node (lf 1204357) (lf 3211543) (lf 1204357) (lf 1204357)) (lf 6644097059) (lf 1135012671898615964) (lf 6376087639)) (node (node (lf 918828892453707908) (lf 10201653272) (lf 918828892453707908) (lf 918828892453707908)) (lf 57727649128457) (lf 8412634141899923931268) (lf 4353927054535982366758)) (node (node (lf 702645114753925252) (lf 105564391079976) (lf 702645114753925252) (lf 702645114753925252)) (lf 7449468967) (lf 778319) (lf 15906726117)) (node (node (lf 88521223397525) (lf 138551351017536) (lf 88521223397525) (lf 88521223397525)) (lf 12282388647) (lf 53332287348821) (lf 16577781975))) (node (node (node (lf 10000375941) (lf 3244331) (lf 10000375941) (lf 10000375941)) (lf 6778298403) (lf 106115691405471) (lf 6510321697)) (node (node (lf 3288473609) (lf 14228185172) (lf 3288473609) (lf 3288473609)) (lf 32438747504683) (lf 57729259970569) (lf 57731273269289)) (node (node (lf 118208171548823) (lf 13087637548) (lf 118208171548823) (lf 118208171548823)) (lf 35737416622121) (lf 14027399313) (lf 9298226494919463764140)) (node (node (lf 4228112407) (lf 16913031292) (lf 4228112407) (lf 4228112407)) (lf 136352328237208) (lf 136903762043081) (lf 8255266875))) (node (node (node (lf 22541666164741) (lf 3244363) (lf 22541666164741) (lf 22541666164741)) (lf 125905692565637) (lf 12953559201) (lf 106993846205060452603936802)) (node (node (lf 5570224147) (lf 102264782405656) (lf 5570224147) (lf 5570224147)) (lf 837765199746654370) (lf 8560262138234951729288) (lf 136904835899593)) (node (node (lf 10268893333) (lf 13893025846) (lf 10268893333) (lf 10268893333)) (lf 106114751766673) (lf 1744981) (lf 129757943038128)) (node (node (lf 53328528793625) (lf 15301640271) (lf 53328528793625) (lf 53328528793625)) (lf 9224227824150620029082) (lf 1794139) (lf 139105000063164))) (node (node (node (lf 1155085) (lf 3260771) (lf 1155085) (lf 1155085)) (lf 96218610196643) (lf 55530236715013) (lf 486445941139210276)) (node (node (lf 1946361877) (lf 100066027552796) (lf 1946361877) (lf 1946361877)) (lf 97318390243469) (lf 7315529805) (lf 16040943843)) (node (node (lf 102815008792731) (lf 123157785346106) (lf 102815008792731) (lf 102815008792731)) (lf 3959840803) (lf 1761367) (lf 2056403)) (node (node (lf 106113677910169) (lf 126458199326806) (lf 106113677910169) (lf 106113677910169)) (lf 8389107757) (lf 68725718605853) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3162395) (lf 1335431) (lf 1335431)) (lf 11476967587) (lf 4362592311) (lf 123710025195735)) (node (node (lf 1433745) (lf 11275395112) (lf 1433745) (lf 1433745)) (lf 468400752277372936) (lf 98530627489893313900199942) (lf 131407143526567)) (node (node (lf 1237015) (lf 11274936360) (lf 1237015) (lf 1237015)) (lf 12819243183) (lf 1827023) (lf 130307900350637)) (node (node (lf 103914654638229) (lf 14228676692) (lf 103914654638229) (lf 103914654638229)) (lf 9076653868811560468630) (lf 53332287348761) (lf 16712130793))) (node (node (node (lf 13221666949) (lf 3309873) (lf 13221666949) (lf 13221666949)) (lf 2751766533) (lf 105015911309471) (lf 123709622460577)) (node (node (lf 9731940489) (lf 15033491552) (lf 9731940489) (lf 9731940489)) (lf 58827831877675) (lf 3837283095438648967176) (lf 136904835916005)) (node (node (lf 118209782210711) (lf 117659287601196) (lf 118209782210711) (lf 118209782210711)) (lf 35737416572945) (lf 5839167571) (lf 16040943847)) (node (node (lf 10805829783) (lf 117661166649416) (lf 10805829783) (lf 10805829783)) (lf 4501284810151336230954) (lf 136904298930389) (lf 16980598971))) (node (node (node (lf 40133852274697) (lf 3178833) (lf 40133852274697) (lf 40133852274697)) (lf 1026915284114751620) (lf 581699) (lf 15772475619)) (node (node (lf 10403094675) (lf 109961363914776) (lf 10403094675) (lf 10403094675)) (lf 1053944579064422562) (lf 1695949) (lf 16712016041)) (node (node (lf 14563877013) (lf 125356540198966) (lf 14563877013) (lf 14563877013)) (lf 12953460905) (lf 414379549934633028) (lf 974899)) (node (node (lf 35736342732817) (lf 2031695) (lf 35736342732817) (lf 35736342732817)) (lf 1548349) (lf 6107586587) (lf 909375))) (node (node (node (lf 42334217805837) (lf 3244397) (lf 42334217805837) (lf 42334217805837)) (lf 127005875314855) (lf 97926681079912863791333380) (lf 1062977070778040484)) (node (node (lf 5704458261) (lf 109961632350236) (lf 5704458261) (lf 5704458261)) (lf 6936768500368374268044) (lf 6241755149) (lf 16846250155)) (node (node (lf 120409073885339) (lf 138550948364346) (lf 120409073885339) (lf 120409073885339)) (lf 12550824099) (lf 4353854988144777773078) (lf 1728691)) (node (node (lf 106113677893785) (lf 126458870415456) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187741) (lf 53332555702301) (lf 3326211)))) (node (node (node (node (lf 873787397950718084) (lf 3293467) (lf 873787397950718084) (lf 873787397950718084)) (lf 12013854883) (lf 34638576148511) (lf 1008928926708908190)) (node (node (lf 1433759) (lf 12483354682) (lf 1433759) (lf 1433759)) (lf 11342766217) (lf 7896134315035445444742) (lf 9076870068535266394278)) (node (node (lf 30238650343447) (lf 123156577386536) (lf 30238650343447) (lf 30238650343447)) (lf 16040452267) (lf 53331750395921) (lf 15906676909)) (node (node (lf 846764701413228692) (lf 15033983072) (lf 846764701413228692) (lf 846764701413228692)) (lf 12282306713) (lf 48933972287513) (lf 2056315))) (node (node (node (lf 319495) (lf 3227973) (lf 319495) (lf 319495)) (lf 6778363941) (lf 1581121) (lf 123709957996704)) (node (node (lf 11879456905) (lf 15436144742) (lf 11879456905) (lf 11879456905)) (lf 10994736881380318601250) (lf 114912455614661) (lf 15638257865)) (node (node (lf 1253401) (lf 16644407340) (lf 1253401) (lf 1253401)) (lf 106114751783085) (lf 5839151123) (lf 16040960209)) (node (node (lf 12819095707) (lf 16644636744) (lf 12819095707) (lf 12819095707)) (lf 105016045559979) (lf 136903762026649) (lf 2072701))) (node (node (node (lf 79791760605864921497911300) (lf 3277149) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56627600613411) (lf 1630403) (lf 1876069)) (node (node (lf 12013723795) (lf 117657945423896) (lf 12013723795) (lf 12013723795)) (lf 59926672416781) (lf 1794255) (lf 7449976939)) (node (node (lf 1269787) (lf 105565599039546) (lf 1269787) (lf 1269787)) (lf 1466419) (lf 414379549934518292) (lf 811059)) (node (node (lf 53330676293657) (lf 117661971955796) (lf 53330676293657) (lf 53330676293657)) (lf 8389107771) (lf 14967070875) (lf 549504033107984446))) (node (node (node (lf 95118293082253) (lf 3285391) (lf 95118293082253) (lf 95118293082253)) (lf 127005875364007) (lf 125908377215173) (lf 1892455)) (node (node (lf 5704425477) (lf 123155772080156) (lf 5704425477) (lf 5704425477)) (lf 8707709976289488437388) (lf 15906513101) (lf 59930565189677)) (node (node (lf 981871590655615122) (lf 12885549120) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307680279) (lf 122610110881991) (lf 974935)) (node (node (lf 123708011454621) (lf 16644866148) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021021) (lf 68725718556701) (lf 3178765)))) (node (node (node (node (lf 2508919334607006007301) (lf 3211559) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 24741763391523) (lf 4228309039) (lf 6510338141)) (node (node (lf 1140957193) (lf 13422362631) (lf 1140957193) (lf 1140957193)) (lf 15637749925) (lf 40136939708425) (lf 9076870067985174806694)) (node (node (lf 47832447049751) (lf 138549740404776) (lf 47832447049751) (lf 47832447049751)) (lf 8781505959783715651750) (lf 14027432137) (lf 139104127590605)) (node (node (lf 2214846491) (lf 15436636262) (lf 2214846491) (lf 2214846491)) (lf 16711688361) (lf 136903762043093) (lf 8389615675))) (node (node (node (lf 1368199) (lf 3227975) (lf 1368199) (lf 1368199)) (lf 125905692565667) (lf 292768064666468384) (lf 7181475939)) (node (node (lf 7674638256168252833928) (lf 85772107743256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167038635) (lf 128107132035269) (lf 128108608430249)) (node (node (lf 396330512580509704) (lf 12214362166) (lf 396330512580509704) (lf 396330512580509704)) (lf 12953460911) (lf 14295916691) (lf 130857723297968)) (node (node (lf 1318945) (lf 14362001487) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 136903761928345) (lf 139105067180221))) (node (node (node (lf 110512261243017) (lf 3318163) (lf 110512261243017) (lf 110512261243017)) (lf 56628540137507) (lf 46734412161093) (lf 486445941139456068)) (node (node (lf 46730922074131) (lf 16644243480) (lf 46730922074131) (lf 46730922074131)) (lf 3984766962290204639244) (lf 1925339) (lf 4501501009324950700074)) (node (node (lf 50031738724379) (lf 12482895930) (lf 50031738724379) (lf 50031738724379)) (lf 417811) (lf 118761551708308) (lf 2023651)) (node (node (lf 87046201075363972919787536) (lf 16644735060) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 4362575917) (lf 53332555817045) (lf 211114554818624))) (node (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (lf 57727112241189) (lf 117111747289221) (lf 61029808136231)) (node (node (lf 86321931657349) (lf 138548935098396) (lf 86321931657349) (lf 86321931657349)) (lf 4228259887) (lf 15906480269) (lf 59930162339885)) (node (node (lf 51129505521677) (lf 123158187999296) (lf 51129505521677) (lf 51129505521677)) (lf 531458844581576742) (lf 9076770979996205891734) (lf 7986667575)) (node (node (lf 123708011454609) (lf 16913465468) (lf 123708011454609) (lf 123708011454609)) (lf 139100905906333) (lf 1826911) (lf 3244303))))) (node (node (node (node (node (lf 1335429) (lf 3227927) (lf 1335429) (lf 1335429)) (lf 6644129827) (lf 1564735) (lf 52232909938719)) (node (node (lf 9961593105864873607174) (lf 10469212167) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 216195324652584968) (lf 8412670172895966150788) (lf 4353927053985891008550)) (node (node (lf 954848893111279762) (lf 11274838056) (lf 954848893111279762) (lf 954848893111279762)) (lf 7449600047) (lf 909391) (lf 16980484331)) (node (node (lf 88521223397517) (lf 13422362691) (lf 88521223397517) (lf 88521223397517)) (lf 12819292327) (lf 48934106603593) (lf 16577781943))) (node (node (node (lf 11074117765) (lf 3309867) (lf 11074117765) (lf 11074117765)) (lf 3020234789) (lf 106115691372719) (lf 3579091739248066953248)) (node (node (lf 3288604689) (lf 14362001415) (lf 3288604689) (lf 3288604689)) (lf 58827026571307) (lf 57730333745161) (lf 57731139051561)) (node (node (lf 118209782161559) (lf 109962706092076) (lf 118209782161559) (lf 118209782161559)) (lf 35737416605737) (lf 15101206673) (lf 1957999)) (node (node (lf 6375596055) (lf 13422420040) (lf 6375596055) (lf 6375596055)) (lf 136351657033880) (lf 119311441666201) (lf 8255135803))) (node (node (node (lf 40133852209157) (lf 3260747) (lf 40133852209157) (lf 40133852209157)) (lf 774711505958748292) (lf 106115557105825) (lf 15504023779)) (node (node (lf 5570256915) (lf 105563317338136) (lf 5570256915) (lf 5570256915)) (lf 1053937981860438178) (lf 8560262142083443769480) (lf 136904835899561)) (node (node (lf 88520954912905) (lf 116560447045686) (lf 88520954912905) (lf 88520954912905)) (lf 12953460909) (lf 48933972369477) (lf 1007735)) (node (node (lf 18143888220177) (lf 15302516836) (lf 18143888220177) (lf 18143888220177)) (lf 9224227824150619963546) (lf 6376104027) (lf 16980476092))) (node (node (node (lf 24740152582149) (lf 3178857) (lf 24740152582149) (lf 24740152582149)) (lf 127004935774371) (lf 55531042086981) (lf 128108474179749)) (node (node (lf 46731190542357) (lf 102265050841116) (lf 46731190542357) (lf 46731190542357)) (lf 103915460010125) (lf 6241755205) (lf 16846282987)) (node (node (lf 120407194837147) (lf 125356808634426) (lf 120407194837147) (lf 120407194837147)) (lf 12550856883) (lf 52232641470487) (lf 2056371)) (node (node (lf 123705863954585) (lf 16644751446) (lf 123705863954585) (lf 123705863954585)) (lf 8389107741) (lf 53332555767885) (lf 3260675)))) (node (node (node (node (lf 1335443) (lf 3195163) (lf 1335443) (lf 1335443)) (lf 12013838499) (lf 4362592303) (lf 123710025195679)) (node (node (lf 1695889) (lf 11543830572) (lf 1695889) (lf 1695889)) (lf 468400752277356552) (lf 98531217785703672605851654) (lf 135805726941383)) (node (node (lf 17044108140563) (lf 13892911144) (lf 17044108140563) (lf 17044108140563)) (lf 16040468655) (lf 1958095) (lf 139104127639725)) (node (node (lf 103914386137229) (lf 14362001475) (lf 103914386137229) (lf 103914386137229)) (lf 12953510057) (lf 48934106505241) (lf 16712130777))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (lf 6778331173) (lf 864796144299262110) (lf 123709958062288)) (node (node (lf 11879456909) (lf 15301640199) (lf 11879456909) (lf 11879456909)) (lf 32438747488291) (lf 3837319124235667931144) (lf 128108608659657)) (node (node (lf 6715326495144419672198) (lf 123156845821996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11215841098488869093392) (lf 6107603027) (lf 16040943791)) (node (node (lf 12819112095) (lf 123158724870216) (lf 12819112095) (lf 12819112095)) (lf 4501284810151336230938) (lf 123709622493337) (lf 16846250171))) (node (node (node (lf 40134926016521) (lf 3342673) (lf 40134926016521) (lf 40134926016521)) (lf 1026915284316102788) (lf 680003) (lf 15504007331)) (node (node (lf 12013707411) (lf 10201194520) (lf 12013707411) (lf 12013707411)) (lf 1417261) (lf 1679555) (lf 15638012073)) (node (node (lf 10805780617) (lf 126456051843126) (lf 10805780617) (lf 10805780617)) (lf 11879653521) (lf 414379549934632980) (lf 1007715)) (node (node (lf 53328528777233) (lf 2031823) (lf 53328528777233) (lf 53328528777233)) (lf 4362575931) (lf 4501428942933745877018) (lf 778303))) (node (node (node (lf 9887797112474236461060) (lf 3309933) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 100617059360931) (lf 117111747322053) (lf 1044961022799544484)) (node (node (lf 1946329093) (lf 13892812828) (lf 1946329093) (lf 1946329093)) (lf 8707709976289488486564) (lf 7315496973) (lf 9224444023324234498218)) (node (node (lf 120407194820755) (lf 12885450816) (lf 120407194820755) (lf 120407194820755)) (lf 12550824083) (lf 4353827965996922093590) (lf 1126035161941164210)) (node (node (lf 123705863938201) (lf 16644833376) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472891) (lf 68725987057693) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3326235) (lf 1089541) (lf 1089541)) (lf 15235113123) (lf 4228341815) (lf 1008928926440472734)) (node (node (lf 1695919) (lf 12885426183) (lf 1695919) (lf 1695919)) (lf 15637749927) (lf 8486430125394151096454) (lf 8781695141208057757862)) (node (node (lf 47830836387863) (lf 125355600674856) (lf 47830836387863) (lf 47830836387863)) (lf 12819226791) (lf 53331750363153) (lf 16980484301)) (node (node (lf 846764701413228684) (lf 15301640259) (lf 846764701413228684) (lf 846764701413228684)) (lf 16711606441) (lf 53332287234073) (lf 1024123))) (node (node (node (lf 581639) (lf 3342661) (lf 581639) (lf 581639)) (lf 6778298373) (lf 4362592305) (lf 123709555343520)) (node (node (lf 14026940553) (lf 2031623) (lf 14026940553) (lf 14026940553)) (lf 96218878664867) (lf 119310502125765) (lf 15638257833)) (node (node (lf 18143619768329) (lf 138550008840236) (lf 18143619768329) (lf 18143619768329)) (lf 11879702701) (lf 102157552558725185994768402) (lf 16040960177)) (node (node (lf 14966579355) (lf 138551887888456) (lf 14966579355) (lf 14966579355)) (lf 103916399648939) (lf 136904298930377) (lf 8389501021))) (node (node (node (lf 110512261111941) (lf 3342685) (lf 110512261111941) (lf 110512261111941)) (lf 30239724216359) (lf 1728707) (lf 57731139264581)) (node (node (lf 7748434236364146507923) (lf 123155503644696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 2213825486369090469900) (lf 1925327) (lf 7315742763)) (node (node (lf 17044376608787) (lf 12482797626) (lf 17044376608787) (lf 17044376608787)) (lf 450611) (lf 119311307530437) (lf 679987)) (node (node (lf 87045020344130017658339344) (lf 123159530176596) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064438813) (lf 14698569883) (lf 1024097))) (node (node (node (lf 112710479126669) (lf 3342703) (lf 112710479126669) (lf 112710479126669)) (lf 6715398561535624495238) (lf 117111478853765) (lf 57731273482311)) (node (node (lf 86321931657363) (lf 125354795368476) (lf 86321931657363) (lf 86321931657363)) (lf 1433647) (lf 14027432077) (lf 68726792478765)) (node (node (lf 981886983952621714) (lf 13893107776) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638307581975) (lf 9076798002144061571270) (lf 974903)) (node (node (lf 106113677861009) (lf 138553766936676) (lf 106113677861009) (lf 106113677861009)) (lf 106115557073053) (lf 68725718491165) (lf 3195149)))) (node (node (node (node (lf 10000343173) (lf 3227943) (lf 10000343173) (lf 10000343173)) (lf 2751766563) (lf 4228309023) (lf 53332690051105)) (node (node (lf 2214731789) (lf 13422878792) (lf 2214731789) (lf 2214731789)) (lf 11879653513) (lf 44535120453641) (lf 1908841)) (node (node (lf 84022336846697872777953286) (lf 100067101294636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1450033) (lf 15101206733) (lf 139104127590573)) (node (node (lf 2214846487) (lf 2031683) (lf 2214846487) (lf 2214846487)) (lf 16711688345) (lf 123709622509769) (lf 1007723))) (node (node (node (lf 1630343) (lf 3342663) (lf 1630343) (lf 1630343)) (lf 95119098552453) (lf 12953575613) (lf 6778806307)) (node (node (lf 1204243) (lf 92369177608216) (lf 1204243) (lf 1204243)) (lf 102816082649251) (lf 8560262142083443769540) (lf 16712016101)) (node (node (lf 396334361072549896) (lf 13087719478) (lf 396334361072549896) (lf 396334361072549896)) (lf 106114751766697) (lf 14698602707) (lf 1071986469257216176)) (node (node (lf 18144022470681) (lf 14362992726) (lf 18144022470681) (lf 18144022470681)) (lf 138001260044443) (lf 8265118743802991411352) (lf 16980590828))) (node (node (node (lf 6198790635083801870468) (lf 3342687) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 56628540203047) (lf 55530505183301) (lf 486445941139456036)) (node (node (lf 46731190509587) (lf 138548666662936) (lf 46731190509587) (lf 46731190509587)) (lf 97318390292621) (lf 1053962173398220994) (lf 16040960235)) (node (node (lf 10404368998033204142098) (lf 13893058618) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959873587) (lf 972894631594852500) (lf 2023635)) (node (node (lf 88521357631641) (lf 138552693194836) (lf 88521357631641) (lf 88521357631641)) (lf 4362575901) (lf 53332555816989) (lf 3187075))) (node (node (node (lf 774704907479523460) (lf 3211649) (lf 774704907479523460) (lf 774704907479523460)) (lf 26940786663433) (lf 125907840311429) (lf 4353927054535982596166)) (node (node (lf 117108525703317) (lf 94569274638376) (lf 117108525703317) (lf 117108525703317)) (lf 7449485359) (lf 1062963875027648652) (lf 68726792233005)) (node (node (lf 2213753419977885646860) (lf 125357211287616) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 531458844581576726) (lf 9076798002144061472918) (lf 16712130791)) (node (lf 7084274890716363292816) (lf 864795044787617948) (lf 6510338139) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x123a246c037091914662808518824700cc091412180660482567c50f168d14362868ace94eb115453a448388a6120a02fc03900bd018601c80608a5314242944131807604c2097c03b025d04ce01d8132943b0c4450e4277807a09da13cc03d04f118562868614890b114c242465388b2194a30cc50d0c31185e28686168933115424c449588aa1252399c50f0e65125e22a849680c700e40314b45862a2d120a3c039028d2ad62868ab4944f00ec5134b8d8c761a025c5c78509261a4a5c4c52d023215b21e3c3c7010d2ade090880580022adc4024b8782320e025c2c11912c51f863f080009707096c1454b81821a15f20d7c0b9035d2dfe1a4833701312df6128838090e71ebc1e147e382be00043f188109087132c395884310fa21ca5bdc3bd05d92dde1b383f116ed2de61b38b778f5e0af41e14b75917e08bc46c4b738e2a19ca5b8c2150edd2dbe1f383d511cd2db65b6808683af021c0eb8b6d8ff221ec40c4a298f0a28a25b5c715048219ca5b4c08d011610ca2bfc1250c2215e62bc875f0afd1ffe128837c878f21d43ff43c1878e1d9c1e04b67845e24c25b2c35715b52d8e38d8740890f114c2434b61880e11225afc1bd08912d76296854e96b710a4213809896b30fb44724b57846a089c48b433986960ce25a4cb490cc52d5628785090e852d4e1b383ed07892d46296856e969f191c3494b4d8d8219aa5a5c74b0a9d2d2622d84c8968f191c3248732968b1ba41634b43848619b25a0c23905760bb20f5c07503d6066241ac87910692cfe08c813c8fe721e43f94b3d8eca1f0a59dc75b16731c5c3df41478166007c0a3805e966f16742bd484b9096132a59ac59301da0502599c35707012cc63af855a965f145c2584b2d8a5a161c595c4610aa12ca6320864314052c9e2f4854e964b1d442a74b23822a04445024b2182321df41bf4b1f89161a0a19ac345066a0262500ca01010d2bee2cb8afa8ff71fec0434b1d89e61d1258dc48b0c7619fa58bc765162d2c663b2855b029a158258bc63709e6156a58ac1b702ed2c4e35c8792962313d43e34b0f8d5619b2586c0e715f5211642284ca96171d943ad8b09824e15f230fc61f02752c1e07985eb16012c163308b038ea61542580c59115f92bfe2308a6095fb11842aa4afb83962bc257cc2410cd92bde2db8af58d8a1e4a579c59515e301440a04aef87f21f1a576c0ed0aa12bae1a6874495d311cc01284fe95cf11ec338484790aa1fa626587e9108d2b9612b841306f92b8e3b187be95c311e43374adf8f761d3c32f4abf8c8e1ac455f41f983ce07e256ec6470f0a124c357869895b71dec12d837c95b31a7c32e86650c7608d411789330d7623fa56bc033006a0e0256ac6a315a7096c1444ad184b61a94145424f8b5a158a124c249000e093a567c1b101720262566c47b0ab52b2e29d85609593191c23a86af0cdd2b1e306862e958b1cb432686929587183429f8576958314ec2ad4abf847619b219dc33b01312af638286490cd52aee080855e957311bc2ad484186a20cf404c47df8fbe21042654ab790fa1f82547c7c70f861c1c38b8a8e956b06dc2ea8614956714b42b64ab18f460eb2557c74f0cc12ab611789f495571ddc20b837e95532a8404c8165085a0f12550c2b915412a9e23a866a954b124c2c04aa39086132a550c42b078510261e78408953f24e41e8891e953b1c444bf4a9b85760f2254cc5390ab929a62118a6883170f0c0c583ca856b0b5c16e86d705692a5e3658792952b1f6c48a4a9388ea158a548c51b0c6d2a3e3d584de951b0fec3e14a8b83de2a2629185b90c6d2a1e3ec89fc950b1f6c4f74a838c8e19aa540c7110cd929fe1a187190e8929f63178637036207fa53dc4f90f7d29e63ed88d68813102421e4a7789261e142be4a758efe1e0424c4a738eba19b2538c75b078929be23a866e94db114c22a84c494d70bb417784fd010129a62128098835f0c340d7809886730ce404c4a678e321f02532c53b0ab9298e26384c509e6121a524c7690c9629242af4a618a5a154252fc3e70bea1eea52ec805101f21f44074a5b873a237252cc39f1235295e38f87c094ab0f7c21e482390fa208a4c6c98d0029294e29184c694a316f42dc89ee949f293448d839f120929361d0839b130526ee45289bb0131292e2918636949303e400a49598a7a035a44ac959112a0052523c34d0e7929162de85a713cd290e1a6874294831dfc3568792947f06dc0ba4a3d810e132c3fd887d108528ee29c845b0abd155e3b485570cdd28e635f8792946f158427c87c6946b16b42ae4a338f5a1f0a518c7db135d28be29c857c945b04644d64a2b8f5a1dba514c6470d621a52513c1b301a604ba512c53b0edd288e29c85768cf30e0433c856e94431cd431a47f181f214f42ae41f983f2026202ac08700aa1fe443d87f0943f01d417a4803907e1fbe04387ef100528761098278943707a40fe8098942f1afc50b4a1988b6154250bc7150cd928562d489ac9427160c2d0854f0a5a26b2508c2f505e608341664a0f8a4e18d2506c5430edd282e31d8a098456197a503c183030201ac0ad8159140b000404387e110fa1fea3f2c0010fc71f943f14a038002132c3f18879108928063fc887b105507ce1f883bd05e5078e0f981e30131136e10682c709b600524ffc4750ab5) (q (ReplayFast.packedGroup 6 0x2a9262fc37d173a0dfa62ec1d10fd5316e325867098b30114118828e98af1d443d287a71876212a62ac4670e05314e181838098a310541bf4c4f93a6004c004801111492e9e3d587a911a200245d34c4d8e221efa5e0c7111781312e194828e98931c5c5de4c478096071c0a04bc1938e1c5c009800917813116291863498871c444984c41883e10743fd42218442197a61fc04b03a205025d3c8d10f521eac5d34c3d987630e24c8c6430d0520c622b84590edd1f7e42587df0fda20c41b2899108d930ee2a784e70aa130e63f488550bf530de3f0881c8b9f14bc0ae85e3185e173a61acc2f0c1530ce227844b0aa130c60e181a7027530be29785c70a9d30b62968531100b20140914c2b8ff21fec41887e10a62153c2a884e708d930a65b681da984f113c2288758984b06dc30c4c23921e0024009801110c13086076822f1819307e0038108983b207c1314c1b819a04222eec52f0bba153a5a6c4711699306623886af0cd5305e3ba89e6982b0fec4784c11844e2f0c16e82d900da01ac60846598de219643df87950eea1d62609c10d07193046076835905520a94156884510961f943f7853102b6043c0644c0f92460e4c48f4bbd92ee2ef2606c59517c12e8e0048ba296cf089c5b34c0b8a3e1d12604c033006204f25fbcbf70af9301e3b98c05907a123433f4c03881e10443f54c018c761a8c32f4bff8f8e2ff63e187070e2e1eac5fd41d583aa072447a4bfb928a004c004801110f52fe63c08bb897ef04b430a857697eb164c0738bf38bd6153a5f8c05112e52fbe23c866a97db11843304beb8bba179c4254be98fd620f42474be78ef6096c3518be48c3f046429685930c3d2f9631d86828c3f22b430f854e97c7169457a4be18d4e2f7e2308b0497bb1c545edc6bf0e792256004889497b3160c2ca87930d72256a5ebc9cf0f8e1c1c38b8ba117ab1eac3e14bd3836a06ec2ed4bd187f22f3e38c87c6974300245d04603939e180a5d5c6f10f8d180e5d88baa8bff17fc3018a3c979b012c0e98140978f1df42c48119178e0e0409e827f05b92f2e154864304112f26022828a978f162429681190a9e05f409d4bc58a6204440644bc3865201a416e4bad92521c5c0048bac978300444314bbf88c21a9c3324bbd802600440048878977716843c94ba592be2e925dcc6b9176f16943c94ba597622e925dac5790af600fc29f85410026115a000c0011767209c1594bb18f861f1c3d487ab0e4600225d7c77f16252eb6008801310b92eae3e187c70f521eac3918ba09753105c3bb835f15562e741be4ba7802600444424ba58f861f1c3d487ab0e462256009801111292e8e009801110c92e7612b8b9c9743004c008887c973f0a945024b9d84a62c8a5cdc4630aa92e66129821d0515200e281880308992e5e3bf878113c92e563568647172719bc33684f909052e461548ab097131dfc28bc6b30f2502ae034851701552d4e115828e968f1ddc1be4907921a241c5024b2987e201d41764aa98eca157250fc3f1143d2a8e15d8873002529d63d885da94e315e42bd878509212876324876e934b0dbc1b684d8934305b43d88b5286bb0d6c1ae87e4933b13e42b0493f8f6224fc1e249998c7a1d624cac76114e1264631f8758931b29a404c8165078126261b683c892e30d5c1bf469b86ae0df234bc6970eba1a6a49fc17309b12496229856092130bcc17687090e2a004c004824a91d725dc15e800912ee0aec15e801110f1232e1f88aa8915b1df45c44015915a0052452c8bb11d5221644288ca90fb22e443e487b912621ea43cc89910f12226452898c90eb22a443a486b916a21aa432c88910c9218e458886290c32234430485d911e2172417c89f105d22863d58b4689bf228426f4455807e115244dc50b14e9126601e8a1c892f142c24c44958a161252248c50b092d1136281844c891f140c247448d8a061232226c44d0921123e226848e891b113424644df9136137a009c01309bd002600484de8023004426f4015932a0052475c9a50029232e465801490fb268400a487b927e005243cc971002921d64c8801490d7267400a486591d60052431c99900292186484801490bb249400a482f9312005226cc4d90029115622a801488af115c00a44cf899e0052229c4530029116622c80148fdb20bc3f64829905e20a2410c82f1041205e4178816901720bc40544cb90ba132a043c85d010d000642e8000902b217440a484990ea21223f3c8750fcd191643c86448a6f21e429b485390f221aa40fc879103d201e43c8806907b21e441e480190fa2002428c87d15451f8643e87e0906721f441947f790fa1fda3fcc87b0ff1203643d880c907321ec41c464590c61912424c8650c89200643086448a6f214429b47fd90a614da265c8490995021e40080868ff31fe404347eb8ffa021a000c7eb00011f9e3f380008fdb1fb40004a0787ae281a591c03316452aa61b38aa8942716dc50948438a0e210a586c45116512a3e2c88b0c94db114c5474a4988b22922531ca6d14c52e3e3518a0a80ab00c402a4b898b122e225a9c42116a52d1e29d85da95430d9c5504aab86be2aaa131c03504c5047e019811e84c300d41304537889e14da322c4510c8911b6225846c8e57141c395460b8a0a182a235c44b08d5014e0188052892300dc248448f806e) (ReplayFast.packedGroup 6 0x96c3bd83570b621e4c3c08ad9970e258a549c39312720d5c1cf839d118a240c12d8ad912c62a4c3c08961177316743c94a9392b60e7c462839d120601441c9893904b619644b2859706ae2a4c0768a8f0282239c0de83fb15b62d841464ad98ef62e1a549ca93177225a4676895a95272a4c1c989390cb225941cf88c515b216c42d28cea95b30e4c49c8357177225a43bd8793073a1e0456c89029527331c4b380d919de256c1cf88c501da25842d88a9299df2ee44b48ced8d4a282a5dcccc712ce257c1cf88c5177203946764bb9998e259c1ce8903072624e41cf88c5148219644b2895f1772256c57d8ced91ce0fec6664bb98efe2ee42d88ceb92c6187c4b04cc7872624e432c8965198e25a43bf8793073e0e7446289030d4e256c5dc85b112c6258466fc0ed0c3d331e3518a0b873a240a32cccc712c2282c1cf839d07262314481893901da337c1fc89210cb2256c2ca8051184204f464c8967023225a44b18bc78d5a2eea32cca0b073e23141ce8903072624e41ab85b70cb2259c3628a4115ee2eec4b4877115b11966505839d1206337c1fc8921044e0fec47383cd198e25841cf88c5072624e41ab80ed0d962eec4b1852d191219645e34cdf8f86257c3d587a9112a337c674c7170f8d337e4af87ab0f522254663896114160fec47380f3073e0e741c98445118a240c49c8ca10b0616842db896312b6337608c8cd980a204f2663ca0b12be16b466387ab0f52336444a87c7088a2c5a663c5ad198e1e4c50587bf0f86111466e4cc794160e74481839312720e7c46283570ee21dfc3c0896915b3258c12d8b86941725545058bbb12c62b644b085ad0f261dc43c1877f127225a42068cde95b3282c56c89690efe1e4c2dd85b7118a256c6748939072e240c663896717b31a9c3bf846117b133a65058ad912d21dfc3c985bb118a2eec4b1895519971df46564cc78e22331a56ccce90b6e256c66386f119961a8456c4ce994161e4c4aa8783127210345dd89630ef2337e66f88c519cf04644b84ccb8e22259a56cc63b08c21972505ccc70e22331c38c8ccb12c2259c66386f112421a7c56c846112b61b4435c8903141625a2672c7c30f561ea438b88949997259c3c8869f198e1bc4665839707421b4435d8939118a256c4b4863b19ca116c32e4ce58ef6156c295853912c604642c7848b0add332e663879119b2332c3e14cd992be1d943d587a90ab613e444a4ccb9206259c11787910d3e331c378895f19961c8c38788950a76156c22d866499971e4466383ff19b2332c66ec7390c6d332e663895f031a28d429d8cca99b313e427a824f031a18da663c95f198e1f1c66c89610b5a1efc3b2875b0f561ea4554855b0f26225423e84fb09e62c5c0a4818d14fa04141ff808d0172003c16682f1053a092a66cccc712ce33746728cd897b32f64581c0ed1605339667286cd1205339631d869f045e1b2c5f6895a99c718bc670c1b10c3133764b38cdd12b616dc3c9875b0f7d337e1d0890304b61a6a66ecbbb12c614b42308cdb118a0e842dd839912061e4c49c86a7045e1dfc557835712d218ec3b8875899b7161c230852d15d933663598968998f2554663896119b2240c3638bbb12c61efc3ad87930eea16ec1cb88c5127232b608c8cac998f2b8c2d687bf0eca1d6c663855b0cce1e4a66ccae30d7e19ac5dd845b12c614b466c878307321e4c462858315d9336613d895512720d5c1d185bb148225a42068ada99af1b143354cd58b6e1e4a669c7110cd5331e4af87ab0f52331c573889499a31f6c4b24ccf839604ea5b1c48b16c5333638887c114da1d8c3354ccb8e0e2252664c7ab1899331e4af870b0e3a2252662c6bf0cd9330e323869899831db42ae4cbf8f521dba540c6c3150132f649c879d12a532ee28e84fe869f0c441a7401b8036154265cc77719590d3e10982c686770d3c19d4cb78f261acc3658490996b1654659c0e7039204ea656c357081a0dfa581cb03195932c61c98952995f118431d8cad845e1982655c1ad025d32a629184c8994f156c652c55d194700b42424ca18a3e18da071c04501c6050263cc6f518f114ce29985351405181e2b785710a6a1f943034c9f86d20dac2294607908a181c3f54c9d822e044c502436186c20d8c3f04b638d4a2d8c3aa8ada96c71dec12d86828a430d242908b628abf11d433787690abd326e352848b0ef212bc258845b0a2219ac39d86390e4e19fa64cc22715a1325e1a38b9987ee1122114c0510d4a1dec12d8ad117320e04146822906522c8a504c6fb141132563bf86990d26324e18c827697771e045dd4c918a4616dc31b4c8f875e030c1d683af0dae057c40b884a991b24bc1fb88f4991704ac2a08a76991316245304c878b122d72642c159037e0602641c0d90aa132062c98b26882b105420987ea98ff1c9c39d4c7d935e124c4f04c7b8a62154263cc63d141131a617d8c68860b0c1417f828898ef067c09e4c7585fe210a5b0c31f16c131ce31e865c95cb0d7c5724c5186be04546284c71908a18fc3f24c6f8c9219c2411c8230ff531b635a8c6b8f0e193c13986948767105c1d94c69810e20b641683308e031c04437c4cb10dd319e407815e908f071408a813e8bf3211c2fc4c6583460eba56bcad71121088631f822098c730246198a3c98c301340a04aa58f0a))) (q (q (ReplayFast.packedGroup 6 0x25325b6c7130e0a313a0eccb6d03b12d4e3538b529ae335cc366891d0d6627ec6b8810d1aee254c1cc8d749aef0d5c3bd825b0701339667286609aeb35cc366891d0d7e1acc36589b70d3e27dc46f8c2113be14e411789fb0c76344a6b9c7810f2535c63c08a971ae10cae1958b229ae31e044db8d71145e15f44ef852b0f261a7c35f86b30d9a27dc4fd891d0c76118461088df0732254c3bd8357045e2abc3ac4d718f02145c2484d6f8e361c246274d558bd603cc29685850a9d32de0b68a74974b1c4c5d2498d889e26325e2c89b196d037606e8bc482e7002c0b94d338a7234ca6a3c03d007e1a5a619c50b0a1e1a5a3efc44b0fbd30ae6198c2a98230f8c6084d018efa0e02672c6a51a0132762258d4692b700d44ad47a78066327200dc0f50035173e3d385ce8bff14142ff4c2d8ef233925fbc7691aa9240e35589028a67113c299498d806630b20e7c78917ed02ae0e780aa920f0fb44c6488b9116241a551c36d15452e8e3588ba299eb161c67a4d098d96342265bc03f196d2f2e1b28bca978b0d8c5e241738f6205ca5eec34717b92c263c48b08961f191c5874c198c8e30625a6c7131699200e01b8802975b1c645d64d4b8f12352a593c6b5164d33663888cd898871c646214be38f022f8a5d0c9cf1741226e01f889a892f00fc24b4491807e1242189c75b0eba0c4c18d86ee9adb1d6c6264d6b8eba2e4a5f9c0f317e529be3ae86c514dd062e3ad8761031535a638787c09acf04642c68cce9acb096c6854a05809e01245024d0d8ebe156c68686369ac7119411b86609ac3163c09d4d5f93ba14e44f34d3f8c761a8432f493f88460f2410682c682e705cc1b7800f000a137449f8d3f07913396672856e9abb0dac43e4d5b820621f26acc6c90cd5355e3588cc2859b0b341784495807e12526aac55b0aba00b406584589aa70fec3e34d518ebe255a6a7c64f04ce1a525f2c6a117c9353615686dc9a97150409585809a932b3c3354b1f8d4218ec58f45298a52234a6a3c45f08ca280a6a2c7db127514a62d68a7881771cf43a184f5017614a269cc7451a721d0a6a1cc710eb104c6039819081a7034c0984d418fb6252a69fc313058d34f63eb897c9a771f5c4a54d398dbe1cca69bcd371a72275c2c689d49a73164c2c489e09a6f234c46b858511a929b63888a6d0f821d8c3384131836604c269ac0e9008e0502699c5990ab934c601184869a5f17d46434d2d800a003c1254d2b81e603944694ba38c8e090c11d84550d3123be4778ba29a5314e42cc8ca69a4f0d643ce83ae9a4b273c385871d1741348e4e787170e0e2e82690c0510b2e050268fc313062e086268ec3d7075d34560098d149a37150c06685da9a33004400481049a2f247c11389009a2b004400484df06e220c2525c5ab149519762a887530cb931c631e8c709a27156c688c45b0cc133e640f87ea85ff0bfc17d868099ef01742634cf1844a1f9266cc6ab15052f66117866492db07c44b64b278e5a19345c54af98e5a193434a496b821625aa4b6c1e10131240e323871515f10a363a787ba843f06f40a0410b8216240c146821f12d925a61a1873c92cf162408c80ed0279087e3ec839d12a9042e10f89690d66042a4adc25704a62812085c10b12c2087c4b4877f19f216b43c9410b99ee24e40858cf10232087c4b4877f051a25b42c480ed17b2259c593896515ee33644ad4b2781da16242968b2697b333c410f89690efe042c67b893919be25943c98bd90b6e256a097c1b9025d33c610f89690d6633c2687c55d03ea156c31b81031a1b13cc2424cf192c633c45dd896495b30d1c38a866b0cda1d1412284f30905255e22d855a843f33dc49c835704b61dec0858ad9153233dc49c825b0216256c0288d0b12c61e0410f87930d7e259c1178ad0843f33dc49c810b04b6256c3528d0b12c616844b2859d12c2255c4ae80ed043d342e3bd81190b1e122c6834d098b6e148c25f84c70046017c0598c909a0f0e04682c7570add340e29c859d0f02257c2ae4cf58ef604642458b5086c30d841c0410b851a25b40858cf49a031dec12d8ad1093a1a0a67fc7cd0d0933f607281c9028133ee2d88a9699f333c44b24cf7851a25b41c98cf58fb22552679c40f082228f2060c0c1023d33c614687d712d933563658cd499df1dfc3c9495f8afa15dc0dc80cb025d1fd64af866a80df1fe43fa806e99db14b42b54ceb8a72156a672c7530cfd3346326876e998f11dc55d4c0181da2bca5d2c6bf0cd613cc589c7450e760c3c3994a998d962eda549c0e515f519661178c00851b0a344aa865919a1282e53d895f805e120a490c48b0cfd239e3bf85b1162522565d28920851b0a344af8ce50f8d0a361cf88c5112a19644b283fb11ce039436686cb12062bec4ad410b873e2312083c107000a042a116c59d1531087e1ab859704b61dec028838115b62f34568828d043e08b417e8b22912b19644b2895f141625a43bf8793073e0e744628903112a258c2d2859d12b625845ec8967199a2a3c1fd88e6912b282c4b4877f073a240c1cf88c50f26160c1c9893912be046454989610b62256c028813d01b2039447383fb0f8e1f0c3b287ab0f52267444a4a938cb233aa505ca93176e258c6638a0a976f1e045db4cc795260e7c4628659072624e4663896119d703b430f8964998f) (ReplayFast.packedGroup 6 0x135c284850f169e271c5e0871516da1afc4e989291396023c4a2825b0fb225dc1138743063e0a2435287d7135236244e1408f8d7e09ec04b808f072632f25a7c4cd0de22d3c61986b31a1d30ce494822b04f6025c04785090a1e1d0c18f83530726251460e8ad51395307628580970a1e1dfc3498c330c9e09da5a7c4cd04f6142c26a80970a1e1c646b78c0d13961acc3bf86931866193c5a78276981b1bc432c4b55845e0a2a5a7c7d9072625da266c90f099a0d0c6064b478f12288a266c90f139e1334366829316a9274e285850f0efe2d3a4dfc357081a2d1a266c929137e274c26b84cd0e4a31bc60e49bf9a1a272c26a84d717821bc431d82350cbe1424287869f0d42290c4e789a912ee0e5c1d08bb7128a234466589be997b14242878cbc9a1f19644e54d0d8d6e30ca65ec3530e8531be361834d16a930763ec8976981b273c284850f0d9a1d0a602c3f514652da62db85a109290e0e0d2813a86f708bc4f9431787061d341bd42eb8fae27ba0d7c2eb05760034003831707e22da41798b7f02ca0f040d7819697ff1f6c4f84bfd8ee618ec147804b180a300a5eec0ed11b92da654d8d6e968330746014aa38fb2260a175c00d000e0c5c1f8807d05d62a8a597c2f305da1bc410d865e95cf09ec1d34a9f8fae2472484c7d713d110c615d800d000e0c5c1f8843115460f0403e816516fe2d044844721847a1c8457344318862003417581af153e06d45bf4a9f87e2065a4c4c357164110c617582bb001a001c18b83f1153e2422175c2bb001a001c18b83f106da01f403a801314d219444c487af036a232c2188d1f06360bac3774a9f85760034003831707e20db411c8b41165201f400986511312347c0da809895371c8c387801292130bcc38d8908941f16a42de849490f7013c59744f7882e2d1a18bc3f102da1ec44d28a9a842303b42a741f38fc22074131416788460f02039c07303ea252c0b3894b17fa058a0cec74309ea1cf20b3c7c702c71f5c4a9407380e6325c0b18073068e224c4a28a6900ea065c0f9816d0e361c245fd416380e62f444a98347127232f41ac83d502c606540aa8449080e0eba0b1c95100e62f444a98939197a0d641ea816700ea0d1c224807d004a0e741cf890111861f5c4a58c911282058c0ce8947090630844a68bdd0e2a1afc18d8d48833b324444989450b5a18cc5e281bb01320c5c18d8bdd129a343c68686590ed21a744a7416392820f541ac80d90892101c1d682a302f2224c4a28943127a1bc43db82ef033a251c07d85ad10f618cc11e82110376343c04c87650ba20c6c0b1419d80a20d641d785951802153c2aa813d033a14bc2748c8e82cf065c0aa83af080e325a0b1c6ef17f501de1ec8d2680e7058c039819900ee06541a8816712a636442248bfb02da2da20b3c16300e606640588195011634ec50786370baa18642d0895080e72ffc4a9816306a211245b48073032e03341de83bb02ce149c69d416786a202f40b3814b003e2534084887b09ee0e9c03185b119f61d7c4ff44f78c9608ec14a821880e7058c5ff895300e602c41a8844916d2022c3eb894b12a2283c31b839f0b5a168408481730c31059e3eb894b12a218dc1ce839f192216b448088c3128230844a3416382c62ffc4a941639b2624e448f83d902ce1e8c220840702c60d641d78155032e009404184d309fa13dc3a087451afe1ccc359895082cf247c0b18d931272224c4a28449063e0d344208901153e003c003816712a6303468b894d18de361c07f8a4b11860e9c4a085ad00a2290414786a5129d31be2248a9f128a224c420800702ce31ba6c3c109073e2542606c449069a24044a2889310820c7c6068065032e06dc69d8633188a05344a088c300a22d4a606c6fb08920d34480822b07b20c7c16e41678f8e364438b8bfb0106059c0cb4a9f869a24044a2889310820c7c48f81631b2624e406c8d95073e230c68b8d99153e25346cd887b020600944a38197181a059c4a08c911296361c4a987c71b221c5c5fd4d878bd2361a6cdc163123e0014066819700ca020c16e84fd0df6354c4a94d998d7e366443d8247019a065c04184fb09fa19ca6ccc02b005a009433981970e0a1c4c0b38bfa9b2b365443d80fd074d365607b83a69b27058c48f8893128a29a451989531b2625346ca84489b2f05b40cb4d9590820cf40b28907032e009404184d309f613f4163864b041a19c26c9c94511261bec53483e5046a112418f833d05b20a8c4834c6f9a76254a0b1c195112625140b18a6902ca2104224416398de066427e8d5312a6247c49c83d9033231bc27b84fd00f613ec0328195123e364c0b181b510f6112418f834d12a2345c16e86fb129a1afc325866a9b27224c4a28841013211246bfc31b0e8131be0ca81550332224c4a2808318de2104224840714d224e46bf87a306b20eba637c1990052009c0ca806502ca059c0da8d7f17f6247c224831f069a36444a98d1705ba1bc437d8c6f1299364638387c69b1f074c025813e9b1b1ebc21182c10785362e610894c9b130e7c6844d8787ca1bec6c049898f5e26226c2c6fb0f2e1eea6c1c7050cd936063ce87ba90e71ec40b683c48dc71b8c4394d7f9afe254c1ea89389aff0f345198d7d0e322a7a6bec3cd0f8d35ee3838bfa9af31c1c3e04d75878e20240914c4f881a)) (q (ReplayFast.packedGroup 6 0x1dd44f3877712a233e421789b50b2a1d2c3a3874d071e260c28d896b08160f3c1d78aed1396055422d89f50d622a0c692860d0a7e1eac2ed451b8a2e0bac48d877712a20c343b8877313f21dd44f38cf9085e26d42ca874b06ce1eb457689cb08b627d4358864715061dbc29f8d24885f09b435e859f1916124c56186990c9a193c5d0851b10f90c3628b877513ce277467c85990ee21dcc3bb87b5169e126c6af895113f20bac48d81350e8e1d341c78983139e328c4b5840b075a0a8c1868767189a31a2186cbd70b32328c35b8d450ab634cc1368ba3025603ec2bd838d07fe1844217871906360c3439e4ba38b3221f46b7864f1746086267cc51713de1ddc4a882eb19f2246a6a2c55b005a157267cc38f197f1f6c4c14ca386ce1eb43b7864718d3156c2ae8a7b1945145e3bb8c690a2e1dd44a485a112960bac480839d1a8931a628b82eb0eea31a42d08397122531a61cb82eb122a0e4c3ed89049437164c2ca89ae8a2f0bac3bb87730ee231a417587730a2e286a634c94f12022fde35d879294370e5c48c49a187e62fda175ca1b134227d43b882eb19f21dcc4fc877513ce1ddc4a885451abe362c4da86a7197e2ab445b89cd0e9232042c1859913de31a406c8d119a221582634c6a700a21d245e6813d02820a3c1458a09033e31a26c5c59b164e322c2498a77144600ec2ae855b005a11bc64f887d1742193c6a3c5d30edd32fe4d08a1b13ea2ab43ba82eb0a8a357c4f38cf913061ddc3b9877113fa2d3c3538c8117ae16641fd89ef152623ea640c7491a252d3e4fe85451abe25444f389f9136a166c5a78cbf0ab526861758cf90eee1dcc6408d8b0eee1dd44d0859d0a2f1dc428b4c818eea1dcc3b8898112f6167428b4a1b811e1dd417585451902357c3bb895113ce1dcc4fc8cf9130604d43b88d99136a01446ca89ef0b3233ac2ae848101b2351c0de81f503fa04e4082810d00160dac50d8b5b04ea0e326cac7d71b2936662cd89fe9b2b32044fe8c810ee627e41758cd9189a11ec6bfc7a90f562e8269dc10d0279320667c87731902260417587751a7625ea640c7710ee61ddc3ba8c8105d534ee2ce8a4099030e4c4a789490d5a2ee25a5c39312950bae1758cf90eea1dcc3a58d3b130225ec4bc8b890b0616842d2897d12e630844bf8c8116962612640c0ed0e96320269dc2eb0eee1dcc6c587730eee1dd41758d7f072634ea6c3c9ad13aa30844f14d3b92a625243598bbb1a7535fe6c58d7f1342361c1c983fb128223943598bbb1526252a6c5c393129d361e0478d7f072625044a386b3199a362a6bfcbf913430e4c4a442eb99f21d2c4c189dd05d627f44d089ef17ea23ec5bbc3fb17ad0efe1df893493430bac4fe877712a21dd44f3877313f21d2c3b889a113ea2a442ca8b4b95da116c66c4a9193ea279c4fc89b515ba124c2cf86af04e62b0c645887d1a4a11e454149a184f604d43b88c21152226d21dfc3f90c050bae67c898316960f341ea83e707ca25ac47d8935068e1ddc4a882eb011e10845bb89a1174201f421881f50332065c066887d000600ac00f82ed05ea0efc27a80bd11952d2e04780ed0eee25443ba89e70ee627e467c898304f604d43a587470e9a1dc464089ef0f962a444da805118421654579813d13ea2d2c57681bd033e04342f085f508b623ec6bf8a5d075e25ac21083ed06ce325c224838d069e0c2c1a8803d120d2976061815f14ba048a6bfc6ab0e0a1cb457c86730e7a094410d831f050d351e04786ab0c6618dc308860d0a3e2e84382872d1a8e210439e4a918926167c35a8b270a462b0c6938ba1098e11cc54880b300bd33e63ec8cf89a931afc5dd46b98d722eea28dc4730a3612fa67cc7db0eea33e44fe8d1793d2345c6b84cf98fb61dd43b98d491afe27944f68bbb19f21afc4f94cf98ee61dd46bf87db13da27945dd869f0b421d243b8822f0cc2116c67589db184233e26bfc7db0eea35fc6c38b889b271bc426b896a9b0f361c4f085ad0b6e27544d68c2119b2278a6c3c5a10b3a16944eb89af184233644f54d7f8fb61d2c22d8b890b0635fc2d0859d15da275a6bfc5830eea1d2c4f085ad15da27526b7cd331a5200b427c8a7b162e04140c687c69a9310d413d8135075132fe699802d1916124c237887d15862e841b4864f197d349e35a8523097d347e1e683cf07ba25ac49a87ad14ad345e4fe89f10b4227a2687cd7113d134362ca89b499f32e2466a89b2969f27e44f389511abe27744da8a7709262d3c01d8a23039e174c3b7855b197b15740168c9e9887310c38a893698df279411689da9867204c0af4c1d94ce24aa56ec9f913ce26d456e89f497ef1eb43e24b4f8c9e1da42cd8a7713a700ec5fb49cf879a0f841e789fd146625aa4e5c46115d9271e36689f893870fbc3e049a98fda20fa4a2c0db01d21fb249fc48b0ad524a649f83c4921f33e413148d18fe6014a287c63f0411142606c813c89ef084c13b408f8a12143c04789cf09ee271c4d488d107420e644878945125208bc4e58741063e2b524d4c4f7138e273c04785090a1e1cec3a0869f0d9a1b2c18f890f135201444bbc22f051d24a64e786b31839142e086857089ef273c04785090a1e1afc39d40238046017a26bc3f50f8d135602987f30fd5133612d8316812f0d7c27b408f939e133413d850b09aa) (ReplayFast.packedGroup 6 0x1f445c64b819bfa32fc3ed8905069224ec0eb85390f021e4c36586b3092226045c08d76861b10c41f8876d0eca14ec29e845707860c3415e80088f8b0fcc3d6876d0a7614f40ba82bd0f8a1c8c4774175878605d41e445158e56210c43b85150fdd1396272886e9bfb075c1a48cbf0fb624ec48289791bfa105c4aa87d7130a2e243d689811bfe25ec7008a671bee1f04491897f0de22e3a700c3f51aaa23a26ffc78117121e4c4c0869f0d7e1b2c4bf8caf12e537f63ed8905069232fc0eb8dfb971226045b2893a9bf314b4298812082eb06d40ba4df581ea11a42a84a0d86de28326f8c495192537be298854e971b096c5c64de584b6025a6e2c2311bc9283e24987850d5e191c1988dc490df21bc38141d783ae16d450789ee96bb096c58f4a0f9bde075e0eb858306922d744a5897d13ae23d42068df10b5216f450789e10a5a37d26fbc6bf139d37d64d789151296275c0798b2b13d6324c6f9cb6513d937c64f78b5d83ae160c3ed88e9130616a44bd8b5d12f1075e0eb85b513de075c6f7c5b5197d37b623d85609bd300a424245c789d6171c6384c938efe1ab46f449a99352123a36ec6a51369075e0bc8349026a075c4e088ab129624544be840d0dba16a42de8a0f0f1e1e444f089af0fb227c46e4892f064e0f744b88b650d3610f408e89ed04ae07646f4804f16a627aa415cdc9125d1b760eb89ee8c4f05b40ca43318d321a4c1058c9283af05e42c18349026a32fc2d485bd141e1e3c3c887db12ea25bc44b893b120a25e44bd89730c0237b420f841d1bde26046f4897f045e1a9c5598dc302360ddc144828b009e012424f81d718821fbc3fc86270fc220ac3e487cd17d618fc19886f505561b726f7c48b1b8537b64bc860112e6241449d8b65130237a44bf822f0d4e118434d82510d2e1c9c55787d49bd71c3c0088009105d37a63238c950d32001c1058b949bcf0df41bf811b12b5379623486609bc7095c4214de1881a102c49c4ddf8b0a27726eec4750d9213126edc6cf1ba93766080887c9baf0d643ac434987320d226eac525098d077e0b281de9ba718ec3518a089ba311d436084be9b9f03f407b80149b9b1f5c4fe492588ae24926e5c63b17d937261fe8bce83bf077c0c84dc7806600dc2b846b980721ae26e2c7110d8219b25aec5eb01e62d72411c823056507060e081cd0fd5370e3008cec97d3140c5f44dc1806600dc5a888a680f701ec0cc4dbf99b21c44241802f161d36f610282629b771f644f84c8f8fae2612632cc65191d10be1b58541025610bc06b4cd18f52334235ec64f0d792d3e010802f0985295e1fc8a56943f00240098a1e921f00d44874abb89022aea175c0f311f507ae1758b4f11ba07ac3bb8d4187222542122c481048a19c2693c1f703ca02625a7c1eb05d62d3a68fc77712a532f63ba89e099031dd44f44b4f873e0e4c28649698d6e25a2561c9350e361c245d04a918e261c145d04a79848608ec43e4a1f802222123b8c0090022004c4314749879a1f0a35ec2730d311ae602c809883d707ac35c877712a11ae63b886b30e921af45dd86b88ee31dcc3bb894e8e931ddc49d46bd8eee350235cc7770eea2522286c777118507ae17581eb072e0e5446e41eb8d72260c48d86bd150e0bac46e877513ce1dcc4fc83730ee214344fa8aad143e27740f58a79136907ae3a481ea94f3168c2498b271586349c5858a7b1741287e3da877513ce1dcc3b88c810d4e2d3a286c2eb11ba1dd44f385a30ee627e445c87710caa191c5488a1f09361c4466c86ab161e00bc241851f0e8a18dc317873b061e143250fccbd19d61ea43d5847a8d7b1ae41a4ca85130507ae3538bec835f1ed445c83cd07be0f741e788fb126a25ac0d787190f5a1af41a48a1f1a3e07ac07e824a8d7329e41758749073236ec3ba88d50d722eec466869f0d5a23645ba8c8117da234a53cc2eb073229e44634dbb8ee6236a6adc0fb1ab5258e4f483d512c536e64bc83cf12c136de0d18a5c9b6b157425b85609b6705b46d54db188f619ba640c5390b3232026d7c3d311f936b60048011002621d265ec5390b321dbc65e8cea9b5700440048013002936a628887409b4f0024123447b890211ec6d2c4df1b470044009845290d70044009800910d536865a68ba09b3f032c0824d9d8a2212c26cdc013105d35761b48d5c98931c1c6244d998e2e147439d4d959b2a16946b84d95923a26dc6c5c9f71842277a6b7c9d7139627aa6afc9b714ce249a68cc1a5027d34561058276939716544e54cf992f61de44c04ccd969625f2651c9b30b1e27925dac4a50cbd2ec65d1890b0d4224625d1c6a70d4626ca5bfc25504112d9e0868a2e96b714ec6114ab596ae2d9c47f412f825e15da19cc6ed0431023e04783389537023c54d41af811e06ba218c08f086129b60478a6c9547023c68c4a69811e34524b6c08f12d9273e0478ccc8677023c19d4009811e0022008c08f0021241e0478bb0866b023c19a48cb811e2ed2420c08f120d004e04780128e9b023c5ad474b811e2dfa3a3c08f108107e604781f88d7b023c465451b811e29a204cc08f0131078e04781e28a2f191c38a8aa687c327ec1f0898088fb24ec3be897a885f2ad42bd430d820611f42b142eb8a2e0c344fe82eb12361ddc4a8838f15450c3618685170ee20bac48d877313f2)))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c2308aaf081a0d5c33087530c7e18f465c89bf17b2095c37881d9104a24ca0ecc461064e2d4c37e843d009e067c0ec8a3d01e6310a657ccaf1c4710345b24caf8d4a32bc4a64e218a8a37cc5b18ba51c4223325d2cdf70d7e1c446a48ae3092a19b4335802f0906134c28f8ba516761d146f882e30d7a091a710c8cf1192220c6f988d916ea1a9c2308aaf17b2198431c87530c76236c3bf8b890d66160c5b48b810a9a37d434c86930b8e09443938289086e1f52500c3fd0f8d1d261e78a010e9120964d0810b075a0ebc15981a30186209440387e50242161c6fa4c438bc6154a5e3cbc71be12d8e6f98b631c3237cc3ec8cef0aca2d8c46f891d0a8a26dc6c58c4312a637c46b289fa988715144db8d8b0d7e01446108df319de159424a80ed0f063884323869904a2388c644828708b60c9c6218a829c47086c1138a17126d38864fd8df319de122c35285451b161afc02885891a2e086c113893716e6116c2574d1780a2300421d828e99df186c68b4b638fb237cc5b185bb1ae2386c24b86cb0b7633ba5b1c7d91be624744db839912a616ec6b889e916c62e244fd4b63881a2d8a70fc4d3174938765e28e1b8a4616dc36584c7029e324270cc5b7178a342270bcd65129938562dd879298bb070c62e4e0d8a5a16242b58c3b0c0a3832709c3ad04060982708c1e3032d383e12882869c1b17ec643860a9c171d4c3404e098e861d143838732997f1d6c3ae86c30e22297453d8cbe9c0f27e424d869f0d4227d43888a5d15c62d0c24184d30a3e2c4a52ec6c30e222972702c6cf14a5380e352891a927f14b42c3893e9c031c445718a809bff03341e54dfd803e00b46544df3886a15141024dbb83a21fea6bac029090535be0198d749a871c543a24c3d85460b622a4cc3d164901be2a486628033006403748958f861eb444a4bf1862a1cca500c7ad02151f063e1842f99d22e9a16ac789085d081616a897d040a323a30ec3030d01081630e87fd05aa25f4463897901da08144828983072e24ec66f841712f6255454c87ad0f8217ac41bcc0511d11f064b9897d160237f2102c2d50c3a1ff44be8979118e164c076889712de25d43e088e9180a25543d18359082e106420d8bcd0bba260c3f787eb106e201c50085e70c4a348409d814112e6011454c897b0a5a32240898204940303b40708c87024625ec09e8a9917e11f0607685eb15f625cc4c18a99190e25ea30ec2d512f21ff4463897d0b2603b44b78975130628042ee87c10c4a17ac30e813b11d230144aa87a306b22ac41d787d50db2068c0618df28f831ff44638a0112fa164c0768555190e116c4bd8a9912e61f04230890512fe2a743668a5d8cd61d8c62647c18b2603b42aa8c8712f62a644b984630a9e1d443ab85dd12de25d45e68a8f1802014447481c5027a317c3e08a5d075e2552500c3cd0e921eac62487c68f831eb41fa8df70f8225fc3788659184226045fc897285ab0b541adc7db1b750cae128804105410b560b087db13ad058654287fd0fb6235c4c988ab14020f340b08dc907e61c6447a81d512ca1e8c205835915620ebc21e815902ba056c18f82d5122a1b341cb873d12961c9c673837d0faa2784101860b0f022edc42c8793135e1f942c18d3485ab0be446b80ed132627041968af3135e1b2c5db8d3713c204ec071852d0f4e081c6eb416191ae0f3407688ab13262704497832b11ea07541ff83ab0f5a0584206840f12960e5c48a8c010f9226bc3658bb71a6e2784071813b187e14b46438c890f4e044c6018c3b0bc60d6c41a82059a8611b20b0cbcf122a1b341cb894b06ae25c467389e10f022edc3c9837d087a0c8c2c189af01da045408888ab132627040a08d35009a2c8c1e38223040a204c62689eb1ade1184297866302c20b540bf4bcf864e10f2195c3cd11ae03b44558993138205e41fa8e0112ca1afc3d1840b06b22ac41d782a9054a2f3c4a5897119ce31444f08781176e28e44d785830656074459183c708c6204c5d58aec8657102469a832a979f1ed445589c10f060e5c51c89150b060c9c61f843d03861fbc1e3885710262eac6ff854e975714bc298815e94031ff43ed8a8514022f3c4974a019bee235c70081d51402102c519810a940328044f58235087a0c9c48a86cd072e252c67389e1176e26bc6b784610ea62eac3314e0182f230144b2840b06b21e8c46b8a0113d60ebc55882a51c0624546108e01135e2a6469b4e0386b227ac11a899313821b341cb894b12e2339c4f08bb7135e35bc23087530a5e198c37e8c649c03280407688ab13821ed41938c21187e10f44d781c30d961fbc5db885713c214b46438dff987617242fd4a0187be0f74415c82b11e90cbe500832e9bf7119c2aa44eb889e112c4c58aed1191139e27384eb0cc937b63b287b10f5e37b21a4c6bb0c9e0d226f7c04f12b51ff66f787fc997f2d0c24147fd997e27ba3f6c7ed0ff932966528cea9be7057c40b8bea997f32fc6f7c3a103ad31ee07a84690aa903860708dee9703038463d462787ea189a1a4c2670d31075e6fd8b8112fa24541a4894b081a075c5c48df29bf727bc5c0c7db191e32fc0eb8b890fb60d2449d81d7197e2e046fd841712aa0d5c4bd89051302096c6ff87d197ce1f442b4c569070137fe3d68dfd989a25fa6fdcdfb12091f46351863b0eb2) (ReplayFast.packedGroup 6 0x1ff43d08b8913f627244cd894f0f5a30140a2840d06ae1efc47c89e50de21c64499878717860c9c08e82dd00d62d8a4abc7d90a522f140f584350ffa2fa431d839917f624744ab8c1d0f7e1f0c38b87190e0e308c1ff80ff14c930763d487ab1552308c0a48ca0956b171c2958d1292af0d4c3d68ab50f7e1bc438b8707184614ec4ab866297f710d431d8be9045e1a8c60e86a3045e18ec5b28bfb12d6344c3d1852b0b8d30be38b8d7a983b10346f08bfb92a61eb43df8d130e2e1c1c29d8bfa981b1e7c0c9414f9512148c0a784c6828b1e046998145145d2f1629481eb00b210d45f48399128e2f1420681eb00b22d945c489da97fb1f644ef4be98b762dd60f587fc8a532dd445f85290fb2237c5f486c71ada1e4a5f4cb75117e14a43ec88df11b22fa446d8bf78efe2fda5f4c63b03d6016446986cd0f261d7c3ad855b0f7e116c3788663046a1c644604b75886a09ec29487d911be0e8c3c187930d3e28e40f5805911a62dd45c488da96eb236413d8b750c76344c3b28c0d0f7d14a60f580590a512f3e07d810311092f161d08910972f29945548d230f7d15263c1854890ef208443b4b2982d20ef4084802b16512e360d180c31add1bae37582170ca520c6004801310612db61af87a31c26025a228c50508a12c7e3508dca803300c400c4aff8ef62c7a2c2c58515fd2da63518bfc96c71df46f342258f2e089228ac5070a292d761ee8bce8b8f07ac6eb445188a2171a272cc1d13bd027628084e48033027400c4b3388a231c258fc6a317192bfe3ba8dc294271df45ae49c38fb235c24b8c1eb166524fe1fa8d9691671de449f48af806e2fa244ec5b3198d21c602d8dda90bf1de458f48578b4235c228bc6ab0a2d20661ce8d888e43192c390478783d625c234dc1eb0d3515fe2d1857e86931dfc1a446bd8f0e1af23ffc7ad13851fce3888b6c8f432da45e2479f89f637a227bc31109ed1aee3a985528a931e1c4fc435d807604b404c4053903e1fcc1ae80530eb236f41434411986230bc63142258f3e1e843a8854880b337cc2a28059044a1b1c2088d49072e2064700871114ba090c42f849b0906147c14cc2990e89104611280591be6151433a8d49092e2064700871114ba090c5718e1f090616dc14d8e04844b01646f985451032089420889f307421b341cb88d9177625344f18497095233d44d84411844a37cc02c86bb17760e841cb89e311b225346278ce6844b37cc40c80590d9a0e5c5dd822510be126c2308495082203b43ff840d06ae2cb41be89e5172e094434c86390ec61efc37887190cc608d449647ff81da165457f8948882337cc02c86cd17760e5c42f849b092a0e8444e88db10e210341ab877f0a5a2cb407988bd180a042c3d18dd70c721ffc34c42259be6206402c86cd17760e5c1d085450cea125c11284a908222332254c6cd10ad089631d86a108c212a42ca80ed1b8222bc206835719ea25c4330837d170226f44c78237044a097c3f28b2318ba3182457cb2d129112a623086a10c762354330848b0b0e08d44608a7f0a2212a242fcdf300b20e8442f84110b6e2ebc4f28cad129d217e46d885f119922761d088c290e327945cb88d50d76385242fc5b7175d215e2db85231c0a335425f875b14f634c240ccdf300b2204e1d087d911be203667783971996254a208c941195a26b21bdc15f101a2062071c1c31b7501666f98545086a2d8c07180591c322e9202cc6bf0e222b8c3368df70b762f145d2852300b1038e0718df316c6245c1bd813501da3864485859508c2272c57f852b12261e042d08bbb178a1a7c2be865d160a04343788ab5196a1f1c1fe88e086f7038c6f98b63117e16ec48b8b89178a246470d863b12162ec42308661156a0d4c08587a301c637cc1cc890106ae16ec65c810d0eb214ac29689130f0215f21a9c7ad07e61f0a192c1351c310166263873b0e8a0164171830f06a5038e6f980e30b6e387470c42b18c76098a071cdf316c615145d288af16c60dec61f810b01c623b4158892707fa22ca158cdf30e9226c43d1840b06b20eb41d7889d134e03b43da861b0a8a2f3c15281c303a21fbc1e3885f10ae204c5d58dd70c7626cc5f48b891c1a16846c340e39be62d8c3a4837b115e26c461f810b0f46102c1ac83ad075e22744c389a701da1ed40e4815b02ba05642088a55064a0cb43f787fb10e231545c485831426038c2f987e10562318a62ac22f13662ec431d86590cc21b5c62a4c3f915e2d8c1bd87b50f5a301447681c90822357c1f98926882322bc6f98b6306f626c43a4889d01da15141938bcf081e10443e787cd18b219d45c485830b4230fc6c38be919d93166207822f113a261c4d389b317623164147828917fa012c12a852d0b121e9c2b648af9be62d8c1bd80ed0a8a16546108051174a05040e488f71b920dec6f98b630e9203b40288595184215145d28d9102160d640a0843b0f46102c1d689c5115e2ad44988d17050e0a94154869f0d4a31745dd881f1b0e2c841314d91980a33f447b48b38f6a357c49387a90f5622cc657c0110012366a5d6c7c71b221eac5d64c438f521eac5e087c6937f249c54d8dea91df1ea43d588ee91671c8c3e348258e462fea1bdcdf316c615145d28e210b760e645c4837b1282388c4d9437b8e92186c65788b31392266c4f9837b129e)) (q (ReplayFast.packedGroup 6 0x148c3a2873b061e07e4544409d828a1f644fe804f03d610d446e87fd0e222b8c04e86c31c0229745a18cbf0906134c28f87450e762c4c14880c1024e355a04ec14511ba07ac21a87fd0fb227f4027871115c6246c04e811f12a22d944fc86ab1b7e2c3c626851f0eb61cec19880c1024f168c24a411f813a05144da88dd03d610d43fe89dd0fb227f41ee804f0e22195430d89cd133e0dcc0d787550e9e06743df87650f521eac3d68127174225ac4f384e1075e0eb42c385c90db6081c42287e9100e191442a88b3091617ec3048b5102b6047a0cec74f136a27740f581c113ce067409341c18ea6273445b858701c2153422d845d08c633644fc88b30c0a2c320d7c09d028a23740f584350ffa27743ec89fd009e1c443df87650f2a1eb4093896b13ce14b4411419d8eca3132093c5a3024e1e243888b090af612442fe86ab1b7e1f5428f8c7e813b05143ec89fd009e102c4b5805d8f5a3132027c14503d610d446e87fd117201744fc804f12361adc04e85b90a4603043a1833b03ce2a2204ec14503d610d446e87fd13ba014c02e89f9009e246c35b89f5117226d404e8235126a1c6453f89690a4e147c396873101322e840fc860f0f8e18cc1fe85a311f6279c0cdc0f3165902760a288dd03d610d43fe805d009e246c1ca8951081a014c4fc86b711721a6c128819b013a18e43a7819d0f0a1a5439387310faa07e42fe8632833b125434b869901821d6c39a87be813b066c0a288dd03d610d43fe89dd00a60174027891b072a254465c810d081a1a6c128835713ea26d423089f90d6e198c378809d13ce1e1457c819d0eb21e543df419d917214ac3a88a710bfa183430887d517420cec393819c813b05144ee89f5136a11842968b2d013a0baa0cdc14503d6277446e84350ffa0174027891b072a254420680530d3609444fa89b508c227e435b88b90b46279c24a852d165a1a5c07987270e6223ec0fc809d0c721d3c34c87d50eb617f451087be813b051402989f50cc6208c6c94053828a2a1a027c14500ba27e44fa89dd03d610d446e87fd1172273445b899f045e1f644fe83dd009e26d42dc85230d6a0274060873b0de2348c38c8935151218bc16e81bd03de07e4306843d11f60bdc4f387c9178601ac2968c03081a014a060c8b90e6207e431b409d863e0c9c3a287191269013e0a288dd03d610d43fe89dd13ea08bc3ec89fd07ba186c4e688b7133e1a9c2308aaf0cca198437887550ea618f431f804f12a2103434d8cb904ae076449a89a112d60ebc1d680c303462d8a027c14513ea23740f584350ffa277435387d913fa08bc1ee84610cc218fc31e87550cca1bc4557805d1172273445b899f06e606bc060804f126a26844b5840b075e066c244867d0c7a1d4c230822f0d4e1994079815d02b6154c04e84e7095a0124599404f8d4e0c9c5a98289009e070421e81bd0c6e18cc29385fd0c2202643ea82f70e5621dc13141c1881e2d020cdcb0b0f7d030631f863d0ea6118433281eb139a22dc46e899f13ce161c5968b810a9a37d407987e50fce139c22888fb108a202455981ef0b8a0304319819b0c3106be46e86a713fa08bc1ee84610cc218fc31e87530cca07ac45b899f0b06168c5c085510a9a37d44f387e50fce139c228886d10122acc38180c1064e06940cf843c80bb05144fa81eb086a23743fe88b90cea18ec0d787d913fa07044a883df094201743678523195229fc22d8935046a32e4331810d0de21cec58984d30e5e121c0fc8dfd02a512860a288dd03d6277433a863b035e0f7c21a87fd117226d42488e0708c214a433089e7046a15fc49a833b094119f650088fa894305144ee871903d610d446e87fd081a1a6c65c810d0af217f44e4867f0faa1d443d184a112d603cc26b88fa894319f42508550939315e430687270e82147c4abcba111a31ea43df467d8e3207ac468867d0faa1e8c4ab48d18cfe12b43938da887bf07ac21a87fd13ba16e42d189b513ce381c29443dd879e0f741ef896b126a23ec38c84d68a5311843308b2d046a03cc0e6c9351b9223ea0e0c14511ba27d41ca81af828a246c0d78e2312a106be0a288dd03d610d43fe89dd123608bc29486a30c7619d43ec89fd035e371432c86610de2116c2338461136a2724545814511ba049c3c4814511f61bc44fe89cd133e2f5c0e082cf134225ac20587a306b20ebc1d6815d0dae21ba0e0c8fb139a22dc21a893507fe0c9c1b3828f0512094412c838d080e10f40e688d1038127260a281eb086a23743fe89dd0a46279c24b852d098201041478327126a208c4abc9a112d5208e3d185c68a531a8c31d85b917da26d20a2c529074205142948823086a2fa45c487d907c227ea411c529028a10d45f483e10a521f6448e83991c46254a3a4c7650f5e1ec4204c47b0ab50f866b68a38828b14a40a283e10742245a1f0c1450a5210d45f483e1171227ca1f0c529028a0e644a68c4f16c9051629483a10a522f143ec843517d2255c1cc8145171224620a2c43517d205143a48b8907c105160f584350ffa05144b58de10f460d6456b83af075a2e244a7869b0f0e030c0d1882317460a0454481bd0811208e129822f03d62b945c489c906b2309c55a863d1046102414781bd133632444d94b6393360a3c411c327065a208a4cdc0491bdd051611781eb086a) (ReplayFast.packedGroup 6 0xe543c080c70293167451c40c781720e5421a8d49039d02e6063804f00a60e5454a8135086a16840f5805901722442063c395009e04d421a80c7059a16745c483a309220522166c0c7009e0b343ed830d93d630844eb40c780a60e540278135086a16845dd8b890d3e07ac02c80c70173181405c40c7809e0a440298435059a0144186896b0f46276445189b913b608bc6dc83590c7619644118ab1075e0a2c33086d7018e17341018c9c861b01443da87ad03d601644ec830d12560fcc27242cd935607ac02c40b98a7234cc6948c691a8a156c2698b1709f21e7c27987c7031a041453e83ff001e34b404680b905990e560298395092a10d40f585fb040a1c0e39c87db0e051ce635f877f19b22b14664847a8e071c443df87630f521eac70f8daa88131d943d487ab081117ee5d283e18b5a0f821cac29100a6013c2fd896b0f4607ac02c8703121626c44d5822f0fb626bc2d681af13662ec41ca470383d6016439c8911152a186c2d687030f521eac3e28c228e73014439c81450fb627ac3e48cfd064e20aa39cc05103d601643d185fb0e9e16b40d787390b1e1dc40de843b0c6e14443e489f30d4a122c25847c9845e1a9c14747718f4607ac02c874f0b5a06bc39c858f00a21f243b880d902811dc62d6824f1552299453d87bf0e0e1dc23e4c051045e1a9c1868141156a036431d8aa912661c643df47c58a3e338c58b474f80a210d44ec89d51372262c6dc8359045e1a9c2c783ad051e0a2c17c832d0876080c69a87a7027d1ce64f189e5045e1a9c1ca472b91e623946b288f88e431f6c65e805913ad17ee2fd8605146217ec3028c0503aa05143ed891511ea1826028867c8c0b1eb409a85ad180a1efc634853d0a761c5c38384df1546002400989248bf707ac02c860913550a460278053081625ac02e8290881b07ac02c85b88523103414881eb00b21eb43ed85b90bf60e5c4a545fb8b5a31a43af86cd0f2516e61cb894685230a442fd81eb00b216e44d545fb85221f2c21b85b900b22764488822f0d4e014414745b98f5a167429c8c6885231eb42068135086a1f6c3e58059052226ac4a089af180a1e0c2d687bf0f2631a439c853b14fa18bc045861885231f2c02c84390fb6102c1488605180a014430485b90bf6163c33ec0e502810a463ed87cb00b210dc21c87ad081a1824602870300a219f42c7814101ca23941b382908e0724542d687bf18d21c5c3838b5a85231e0c028867d0b1e050407288f711ea0a440d788f88cfb01445a989e28c1324444ea80510b1e301467e88f08c0b0d4c47f45fb8f5a238c47a87c50b5a31a22dcc92d07e62252029c053150d15fe2c08a270bb5153638986728a531bfc37b884a8a171ebc50e44e78f3e1582148c58f0d4e0a42250c7f9109a1462148c407091618ec42f867f04a21f4c285838c80a71f645ff87d90942277c2d689c30fb2014c25089df009e27a40d789fb072e254c4db858f081a347c245820680a71f6425089df0b5a013c02989c312a60a4448e40538fb212844ef85ad00a61e0c51c44a180b2215c64044518b3a35ca216c7130cd505160a289af028a16344d6440f8efe1ab4323869306623254336866f0aae0db4207442b935e27844a58d6513d9103e36f876f07bf1ec423d430f8f0228ba103c119040d073e0f5820480a71f645ff87d900a62474406804e80a71f644fb89b700a62ffc2d68d0f0b5a1a9c027805104f604d421a858f19fa23f418783df039e0e8a1efc5ad045e25ac3d181af13f60e5631d8ab4839f22ec0e7843107e210b421581c103c6026429e8075114a040c0cc430f926e0c361938b5285d706f465041cf861a073a15bc0fb02060052148c9b713d235940d789fa84731e7c2b142079a0a2c820e7c431038315742ad8d4501f6114a0d7c5ad171105262ce8539039e134465241458b2e163c4f0405383d601645fe404f886a051446e81eb0ffa013c0a48053035e27d455681c1046a246c29181f9926a1b3c53f41c18b5e2e5c0ce8101043622e44fa8aad024e08d448d87650f521eac49a855b17420d0c58b81c1056e07e20f3c6491b050766128869a83831e7c24284f905e1067607c8dd8823f047c3f8887c8293051446e81eb086a1ff402785af00a606740a481d8833b06740a288dd009e07ac21a87fd0382014a0ecc145033a07644a88357081a237402781eb086a1ff402985af0fe22e5c1ee8bd7024e03fc08087650f5a1ef443e855b12d60ffc11c879f06862ac415182f0835f31343d681ae83b3051446e8395033907062d787f1023e21f411d8e00833b014c0ce814511ba013c0f584350ffa16bc0a4cb970292292a0d7c5af0fe2047c0e0887c833b051446e804f03d610d43fe80530b5e1fc40ce811f10fa06bc0e0cb9717ae313407f83ff0f521eac3908ba0835f014c02e819c823f120408f419d828a26d448d804f03d610d446e87fd00a61ed42d789cd133e27d435381af033a25ac3d183cf06b22ad431e8b9717ae049c07f83ff0eca1ea43d583af11f60b3c2ad8ba102ba116c270886f0cc906760298145009e07ac21a88dd0ffa16bc0ce41af828a013c0f5843511ba1ff42d7840b12d606763d6812798d21efc29d8d22823f04042b140c18c8e1aac587866b0d7a02760178452809f05143ec89fd009e07ac21a88dd0ffa1c4445c809d0d82))) (q (q (ReplayFast.packedGroup 6 0x18dc3178935037a17f45ae843d12360c7c0ff86cf1a461d0c306872713ce1f542c4822481c7013c05c89dd03d610d40c7816107ba014c29181e301da07440fc837313ea27340e4843d063e09a44f3878901c627e431d829119fa04e4086826d126a1c643a2869f0d9e0bfc330891b0a960cb45c6818084db148c5ae81ff04da246c69187170e0e015c30688ca852318ec18f81eb008209b449a87190e8a1d0434f86cf0e4e1a0413f891a84db2d740ff891b0de21b3c5a44269809e162413641ff863e0c9c3a286cf1235074602780530172063c4ee81f9080e102c4b581eb086a0584076852303c60d9c0e888fb0f9e1f3421b81c913ea22e44e688b7093604d4134858913ce038c0ff89f9021a04b431d8b690272246c02086cf067613243a2845b0de2198a134c9dd01da07ac09a843519fa32cc020810d03fe279c6448ced08b6084624484c083ff1e24071838d07520a5c13482931c1107e605c89dd13ea063c4e688b7133e014c24d804f0b061f6c4f785230b3e279c60b852d03f2078c07683dd04222bb461d846904da23ec1128dc9126a07fc0de843b188a17f42b68113052225ac1ac8823075e1724599429189ae1bc469182dd00ca24fa0ffc141027610f408b81fe84db14b40278aed08d208440768c3b0172063c4e688b700a6126c0e48cfd1966178c21e8113022e2ccc411896b052207fe0528b5d064601520fcc0b913ba014c3ed89ef0b3e279c2968c170a46160c0278135086a10e43e780ed028201046768aed0912116c26186cf0751078e4fa8aad046a07e448d41d187ea135c4398d22838716ac3b489fe831f02e454340e38926322c35a86bd097e131c43e84731a6102e602980b90da22edc02980e311ce070a071c0e30386063c0e880530b6207fc05c418f86b6014c0e185b1092e02e40f18ddd031e16c40ffc6d10f25078e0e180530b62125c05c86d101c6148c66a8e0510e212fc3ae87610ebe00e402b8295053e0a6c23787450e861b7c3998725062a08640e08a6a8387070c390805301721b4407185b70f2607463ad87c2817310d402781350746014c05c878319f502e60298a9901721c820e6cd450ab611bc6d240a18142060a05bc5b10d8a02dc44d8af4816f11d426284bf016e017c010801f0abd070e3ec81c281c7014c54c80e3009e07343ed89e11996252a0e6c053039a16c43c187930d96014a0e6c0e30e41070e4ef8c8100b1063e14d8a6e824f1e0c1d140e380a6013c09a80e3024e1b142918e190e220a64700412780a616dc0718baf01721b445dd8793092e1d7c0938a35031e0634648418f80a6013c09a84350a4621c453e41278b6e2ebc3688bbb092e12a2071c8130173013c19280538172014c5eb80b9150a063c07180530b32049c2048c4c824f038c0c78d330a7216642ad812712d61e8c205804f03d604d421a8d2909e618bc65085fd0c2206340ff87d507fe1c9c2904127824e017402941278172014c3d680e3031e2a142cc812681c70f3402780b903d626d44e688b700a610d44ee82050b2a03b4071891b038625ac20587a306b20ebc1d681cd126a0ff447d81c902b2050421e804d05f20cba0e6c96b0c36277407689b50b2a27344cf87b5059e0ab41ff8179039a27d452e8e0108b600bc5768555090614bc2708c38839b03b42ca823508c2272c2aa87530a5e198c37e8c38838702e4071891b00a627744da89cd116e267c02787ad07e60fd449a88fb038627d452e8a0b1c01070e0e480ed0b2a07ac11a846119fa01344e58555160a1d443a9852f0be61a8433186f519e629541918c7508221f52071c0b9009e277407689b50b2a0f340f5818f0aca273445b899f00a6014461081cd12d6102c3d18359028207240e181d111f60eb41d7813d07fa030c49a82ad054a0aa40718d6f0452203c4008bab0eb107361fa8cfd11f5063e05c80530fb627bc5eb80b900a60734027818f126a1c7c1fe88fb0392039457181e30f7e1ea43d58ba108f6147c33882e709fd078e05c89b5009e279c2c7826d0282014448d418f83c6014c0e680b9009e04d421a82cf07fe1c4462687650f521eac5d0851f031e170c3178ce10c6d063e23d84ff031e1582136c0b9039a26d402789e70b1e014c4ee852d01da286452e41e380a61eb462681cd81722a1405c805317ae014c05c804f136a279c4fa839512d61e8c20581cd182e078c1a187190f7e1ea43d58ba10a3e29fc3a0869f0d6e271c3938b1a83c726d44f389f512d6336c4ee8359079e125445c89cd116e10d449a83ff16420eb41d78951055a0aa40aa840d13f2152435b826d0d7a1a5c34c8d5b0e621da42b081e31819103611a863b0d4234fc2e38d630dfa14ca1cac0b913ea279c02987ad072a27743e180530f5a013c05c89b50b1e0fcc1fa893511f608d40e480e519fa04ec08c895106ce1efc3788d231a7e14ec2a48a2b0c722ed43314395809e02e466d89b485230d4c49a41cd80a602e44da804f123601444fa89e70b1e1f2467e83270399031e3d386068173013c09a80b9018e0a442ce83971a060b365fb84908523031c029849505221c0c14880c707c2014a148c0b90522013c16683970fb627844c4894a859b031c05c80530b5a1b343c9875f0eb631a2063c0b9086a031c2068777040a1b345dd40c7817207ac02c804f13aa332c2dc40b98172) (ReplayFast.packedGroup 6 0x4044bf86bf0cde35243ae864712f628e44c08cf90b0616ec2d688c712f20af448286a500a204dc0a042bd9a9225ec1cb8cf5127504061f989850caa007c01682cd12fa11444b980250056005c00380d9080a25e42d68103020206bc47488c713021a842e3878d0d9a24141d1822f00a20a2c14786591ba6094418f86f112460bd41788401076e0ed41dc82bd071a194c0868a2502720bac47545c7835e26042d681eb112e25d44b7879317761e0c4bd893b0232163c14c848b1a161e1c0e3825d0ade310429a87e088a316dc2284405859a25f406c8405045e241421ec6cd165a2eec4bd440581b211841f98985165a25ec20287531396154c46385f501fa23a2202c2cd12fa198434f8bba87e70b344be802d003e00ac06c83e107e625e42028b89130218ec21e845112e61184350866088a31b2c654443d846a08bc49189051b920e8408344058b6e16844b98b2d12f50fce2d685c7189214ec6a242cd8c3607ac3fe861b07e623a406c88c7020e072c1ef82cc87e7040c0e742cd9276231c06c88e9020e359c166897a87c325fc54e86bf0ce50b3654c859d1a060b341d143df8f060e5c67d89051a4225ca174c545039d0b8e2a2861b039d0b0e35f8b728537192c50b424d8f5e0f7a125c5250e8509263008570840b089c56941c994820e4c2d68bc6831b0fc44b682b902cd062e32a8a9d0d7e326c39c8980824f15140f5820515ee2e9207cc2c3078503464c180d101f2062c4bf8127130a31340c687a90f5611ec66c418d989a1d8c3d487ab1c3e2ef207cc18b12fe0a6c0f5802b01f203fc43c823d0ffa0f84202418b81a2241414d81eb0056086c32a8249049634b417182e9031a062c3fe81af17760e643a2898112f624ec2918be7091625ca0c6c0d100561954125829b049234b410d890503d6062c3fe85ad035e1e843658399130225cc49d8be71aee122c086830f12f5062e08283fd08a1034614e898301a208ec007829b00560e84082818d031625f42d681c8831703441d0800f031507264be8c9119421e4c2428b3081a300ac43c80fb0536260c0688985080a090417182e912fe07ac36687d712fa1cf43a28523035e2eec3938973130210f44bd40d193060a6c015887901f2231c06880cb03d6072417182e907e625541ac86cd0f460e5c39e893b0e4e105c3ea8b210bfa25ec3c08b3683930a6c015887901f60724126429b8bf625fc0f5802b04360a6c4828249049634b42f98451020a075c4c18399035e24ec4c08b650f9a2bfa228c98501fe10c44aa87d703d625f44c185ad035e38644c08bb10c76344c29583368537260c1d086cd0bf625fc0f588c70bc625f42d68bbb035e0e5c3d0897b130224ec14d81191c0a25cc2c7848b0d4226242b887d31859062e463802b10f20414100820d0d9a0e5c49d818b08a225ea0c5c35703d6036444b897512de16343008119131215b45558381027604f42038303083e14d44aa81d303161fac67d87e5008e25ca2fdc02b0bf6181411d8879019a03e446389831bee26143eb897d072e16b45dd8a39127625ec08c89891556101c4ca89548c0b260c6fb8985120a07ac015812701f216d443c820d041e1ff40d78a39073226043ad893b16ca101c20b83c312a9049e3eb897d0b5a049c51c45fb8d7e260a2f9c7c30f8e1eac54d45e78b3a12522f1c7d70b9a26122e9c4d109ba1c922e6c7c70f861eac62445c78b5a1efc3b2855a8b7303ec43c454d8d4e28222a5c6c31a851486296858901da0a7c4c489670a9e068405185f503b505de29e853b02ed13fe0d3878689cb1b046ea44d783423462262c7130e8912a608c8d6088e70dbc6ff442d88f610b221ec63b0d42248221dc9d70b3a278221cc6fb086f08d469f44118c76116c3314237846e33c2206c5d30c31078e17181e28817174430c440981ce34ba1eec9270e4626fa1e7c18309de1eea1d4c9eb135e308448a43a58bce37ea1cac35706b224e21c1c2a506110d6e3be82068677016c26143378f3a375a09bc48b0a5a06f4459856f0bfa04dc6ce8634865f06f424588b3096217f42888634865b29ec38e8a82864b137c19243278a5e153a192c0111061087610e832384aa2f2a18ac5890aca3702173c1a905cd0be60d0838285cf06942b642e5933e22dc4e68ba109c228f214fc0ed0b120a6608c813a852f361c48941ff867607fa14acd491be2387a149c5d5147d0a462fe88ac84db30ec51e426996661982132c365172108963d5801083ff016c05e41f984ca08620f1c2e5066e38420e8c4fb1ae9070e605818f8fea19b20b0c4710a99038e00580031109014e1be837f04be0974591404f81722a1405c81c312a2063c0718053009e16ac0e88cb902321efc4f3852302c1070e05c8435009e04d4029818f01c6078c54284750b56070c4ff853b1a4a35641d441e381722a140c780e30172078c47d805303a21f0c02980e30b56063c05c8b97031a292a0f1c0b9150a05e405c89f5031e038c45c8053086a16ac0e8852317ae1efc3788d230e3214ec2ad8d4508b6327c0f183ff0cc618e431d8549145507462d58765157235fa071c0530172038c0c7871115c62d346bf8c4c839301741ff40e381c602e40278135086a0e920b0cac71a45038e05c89dd031e27344cf8053009e10d40fc81d103d6058407683dd0c36148c07188fb1b92)) (q (ReplayFast.packedGroup 6 0x32aa0d0c47708de368a0c5c293078105165b78dae824f137c00980090022114c22b855a8203036407288e7020223cc08c812707de2aac08541278f861d9451b88ee82030fec3e187c701a31d943d587a90ac226740048484818f01744c140b584b21a1202ec05d120a031c4bf86bf028a160c3c780b512f233ec2da85ad0b3a25cc463897d12f612540c58c8e816b031c4bf805d120a1afc08089810c8e05143c785830342225c4ba80b50732231c17180ed12fa16dc3d08d4912e61a644bd812700a230041288c871912261409e819f050e17d422d80a7150630a438a83211245031e02e8905016a0e6446380c712f23084171897312fa1b2c2db8144818f017448281a1016a0e64463878301a233ec4b980510d4e0a2c12880c70f221674080849513021a6431c87691a21031e05a8399118e1e0c67d897300ba24140d086a7049e25f42cb80d1112e25d44b78b89130218ec0638200849f03440d789810c76198422d824e84db1e743ac42018cc228ec4bd41a1845e25fc35f82010202191c4c0414b8b1e122c25740b580ba241449d83a3016a2fa40a240b58d3e1afc35986cb12fe2604136897280bb29343668397118e02d449d878f00ba25cc1738cd50b6225ec4be8cdf12f1017652686cd016a0e5c49d88c7029625ec02e89851a7a04641ab858303d6225c4ba861b0b5a25e4076813b0f0e259c29080a30342206c62983c680bb293446383971276052c4bd81190d9a02d42c1805d12f216b44be82b101ca23a46028aab12a90ac609d87870396105c158405d92f6231c0768989165a105c4bf805d12a9052e52686cd029602d2175c0e51acd0ba62ba849485cf1b2c2d28144859b1b044e7420781d62e6a0e7c51d1625053e38387be820305140a78101045e25fc10d822712460b0c22d8145040e0b344b985b1039d0b360a28101043608bc4bf822712460b0c22d85830d4a122c16689790b6a04dc46342cd828a040410d822f12fe089c49182c308b60ba4103c5830b6e16ec4b988c70d4a122c09bc051095d04060a2810112e6053c10385bb0b5a231c09b8978840f05145f4897d020225cc0a2814f0aca160c44b897512de231c2df820712fe031e31d805109161a940f58be50cfe21ec2588d3f1ac6095412c86d50a26031a158c83712a9081e0808973028a053c2c180d100a2122c3528c9b0e0a1c4c2578bbd08b62b2a0c5c0510315053e4bd814b8b4216740e741018202051644b897512de02d41cc83a1127624140a2814b12fe352452087a10f2625ec4c0875d0402074c0a789728403086c1138a171245074e24586a504b60d5c0f58adb07021a0c568841f083a046c3218a04829702d40a2839912760d5c0f583a1120a2eec5c4897b1302096c3e88ada816b034405a814b12e6231c0688bbb17121e4c4bd89810ebe1e0c49d855d19ea25e20a5c0d1029625e446381d30b122a644bd41d383a625e446380ed0a461e845dd84bf12f6116c53041d381a2073c0a5ccfb0ebe15720a2c0d1016b1e4c3af855d039d023605a808d0a4a34e2068c0d112e61b2c0a281d3118e052c100889b14a62dd2100c0d112e61b2c0a2879283a703444b98a9901a225cc06c897b03a625f40e7858d19f61e0c49d811902761e1c0e5841711d225546028c8e83a725ec0e9897901a225cc29186cb028a335444d8783098e24ec020896683a703444b9852312f61b2c0a280d919f61e843c184c71276010408c8637037a04e20e1c119155505160688973020316c42db81ce81a3070c4be849b020225fc35f81d301a229043c9898109221e0c0a240d181a215641f08c8e820304040e9c1c3039d04061038783038625f424d80d907320e5c46389050b2e0144080859d0a722e242488d3b0af904061038399118e0e5c48280510d4e070c4be859706e6040406c889712ea25bc4bd822f07be07140e581d311d203ec09e8977051621e417d82010fd61e9c40f82b11ac50af6681859d17121242103c49b040e2604248814583d624ec0e1897d09362dd40e78d03118e25ec0a2848b02320922103c0d90386081c0f5893b12fa126c08087fd118e073c5c4859d12f612546b383490b7223a2103cb750745070e0e1897f040e0e842dd8905073224ec14a8b8913010a56353826d845e18ec6724207840e25e446381c312fe308448280d90879081e46381c312fe186c06c889712ea16b40d789810c761a841038397120a08bc136897b0a72344a136c48b0b1e014411781eb0d4218ec0a0867f027a12bc258811708be02a418284a0840f06bc4c087a11276340c23e820712f5070e6a4897b038625e42d681af1472260467c87831276081e2458207118e0e8448286a504b633fc5b242078b1e04640f1c2070f9e15c20e1cd4912f6186c06c889712ea1514296858703860e841cb8775118e041c49d811902f20d5c4b38299131201341738c531851070e4828d4912f6161c29685450f421afc24d810101b2225c4ba896f0eea070c49d8c9306ae26043528d6504b63404463811d0b7628e45d2875d1ad6261414a821b0f2e063c14487150e0a248c5de875906420ca42e2864104d9070e2a286bf0936040444c83990212041c00780cd057a2e5432382470e2a078c0e142bd8732231c4828d4912f6260409bc6a500a2161c1978c0082030364015801f005a0b344be845112e6) (ReplayFast.packedGroup 6 0x3400580031172013c43c803d073e221201ec00d0016000c02788790112229401c803d007621d445c8861076a00fc0288d6502321ce4080813c8113002c0068003035e12f201dc8b9007e00ec2ce830e807b0034001800b035e005445c803f0076160c2c5830f10e900e645c800d0006002c01c8885073e0e6201cc00d0016000c27a88750112024c04889bb10c222e401f8039007a218c610882f0b4a1b2c531403d8016000c00688b909ea21d443083b506e600fc5f187c9001a000c005887511722f8c4178051001a000c00588b917c620bc1da8ad10436089c42e8003007a22e45f18483058513d6006800b000602240498091137606bc00a8cdf076906be28483b506e622e40498091011200fc006800300162184290839f110a2064417867510c606bc43a8d03184226ea0d7c00d0006002c290803f11722064417839f110a21841da8d65035e13d233ac00d0006002c01f88b9103220bc1cf888510c20ed46a481c91aca21d218dc67506351bae33a8bf0845b19d4375408d8cea0232080c101045907260e4822c865b0cb4116442b8cea10aa395c6750e551f66514822c881f103c11647398e7208b23e9cac5045906be0d7822c8183030411647d19a9e08b23e6cbaf04590cc6198822c8f9737c411647c9992608b23e2ca0f04591e866df822c8f1f3344116478d8cea2ec235ec6bd0459145e28b822c8f172a9411647859aae08b23bfc67516251dc6481822c8e9f2e2c116473b950608b2399cb2704591cc657c822c8e5b2c3c116472191ce08b2389ccd904591c0e33a8e1e8dab325411646d198fa08b2366cc1904591b16636822c8d6f31ac11646b5971208b2359cbf904591ac655f822c8d5f2b2411646ad94ee08b2355ca41045909c6138822c84eb09d4116426b84d608b2348c6910459099e133822c84e709cc1164493892608b234ec73104591a66396822c8d171a2c116464f8c9e08b2344c68904591a5e356822c8d2b1e1411646938efe08b2347c6b704591a36358822c8d031abc116467d8d6a08b224cc675093109e633a82788ce71a7411646538d2e08b2326c6950459191e34c822c8c871a4c11646098d1e08b2303c68d0459181633a86528b77193411644f98c8e08b224bc675092d130633a8732892319d4248447d8d5608b20e7c6b30459038e33a878a807b0034001800b0a122234071803d0731038e00681cf117216ec071800b000616b444485a11152130423e889e89eb003400580031112013c44c88b9073a223423ec60508f900f6005809109a2073c01e84f5117218dc0fa8003001a21940de803b073e038c31784c1113e00fc02886190f0228bc444859501ce0502260c1cf007a13d427c88b9007e00e42db84c0839f00f400680030016073c00a4605893622e41da8373007e09ec6b28c931169073e38b87d7117500f645c83b5001a000c00581cf0a12223401e889f0a3a18142d285bd0b6216dc45480e31112337c00a4509801a000c0058607073100f634f88b9007e00f435286a7116a22c43bf8cc2839f22e404980910112190c4dd8509039e227c027889911720e7c02788990c0e2234304822c8a1322e404480930122190c4dd804f1132181c446800d076a00fc01e877f11ce1acc34c8b89073e227c3b486470b0616740718051116222a408c86730e8a13cc28485608ce7181c446831f12ed190e02788990c0e223445c800d007e00f401c8643116a1dfc35986990c8e2e244588583073e038c6108b03113e116c28e84c28c8722e4027889909a6024c33a8733039e227c303888d076a096c45c82950c862f6c45841cf89a61b2c0e74643863e0d1c44782270511182645c83b506e600fc00680e31a0635944544607873a22e2302c8b9007e00e436584c68bf71c1439d45e3869a1b0c3a245c788920cfc1d343278bc20c9a0bdc17b027d16e60288b828a430034005800307310ed6449804f076a226225ec7d7002911f661088b0876b0e4c45c4399809e21e2066c0cd05c508b6027898108fa08b44fc431b86361cca116c22d1232013c1ce8980820f06640838348845b0e6413d88db076a27b411689db097a38644d944bd876a27b4610805113e635241c989e512ce253a116c399045a09ec46d83b513da0e4c70c894f1366014415e89e519462cfa116c39911b603b44ed80d9076a27b407288f90b5a15743af87930a5608b4637856303d607d41c986370c66253c25e85fd0232328c2b64513814612c226fc42106ce0f0a202c3f91ad106260f58185873e1ff2083c107030a03340b2818902120cd40158b7b089106160c2818c88031eb41f787c2876b0ed447c804f130227e420089b3073e2a641c988db13ca0bac4a7440193f2101448c83b5080223e21dac04f13021f5c4fd83fb090e0ed43e144878e2e354a23ec39f13f110160278405130111be4b6818d0572061c179445186b20ec221ec7111aa510161ce89f88803013c4c0839f1526236a1f9c5970c110f860aa895881bb2b943f587e502b603721efc48f115e20ec12b8360877304540df813a876f010c00e43b58f561ea44354399809e26021a4c3f1031a065a197c56d0ad6044c4d442e7839619f2171c5d5162900a601484fb090d0ac61fd8a6c85271e8c1d78ab102b2056c5cf424f8fae277a100c3f914cd04861c0837d034a04820a1c1430196))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f40cf8d6e858727840c2854508761e0451c41d788ea16cc16141a78ef206240c2870b13de069c05b839f03ad069e4f78565030a1c2c48a81a70b6a235c26b842a834f06244f7870b122a28e4027878312fa10ac3a341898e1624544f58189135e12444f78679129635dc0868a13030a15144f0843b061d06264f5818913dd06360078007020906263858915002a061467d8a990f061e5c4f08569129506164f7818913ae1c2c00d88d7009e25f40c689ef039e06141c98431037a0ea44a5829f0d6627820c2c18d00360b3c0c2804f12fa32341a3870b122a073c1c984490862252c203837e831b006c1678185009e25f4646834711ea27bc1c9894b034e25940c683490891069e3858de5122906164eb818511ae27bc18681a714362edc69b430d8e161b2c35f83a8834f12ec1a089d7002a061446b89ef0036013c4be834703d61c2c48a81a707261c544a5873d04b61c9c70583de834f1c2c48a89c1115627ac186822f057e069a25dc9d7002a061446b89ef009e25f4385801b039e10c41d486b3081227821a0c9d701e600542fa818511ae27bc027897d00361a7c1a0843113d6003432d855488630d1c38a84f90d561cec3a284bb15b10d06027897d03d61c2c48a86a30d4a27ac4d7839317c6252c4f08357086106160f5818513dd0cce1a0833301311c2634a849312bd063600d83f708de063438d87091b651c2e027874a82ff01940bf426d86be09b2185c30b1a29006e00d86d1834e27ba33cc9ef09af0e4c38541a7809e333200dc92f034e006c4f744318a5a046433c42c18582026200dc43116ea006a218c39f00350f7e07985f50a9d006e1ef86bf0efa195446b835703d627044558915044e10c44eb80ed09ae126c5f189e11a6e0464296896705f225c400d804b0606094c61544d781da013c00a82271382264c45589af1436300402884d7064e04f41bb828706520c843f78c290a520032218c91511ae151405b89af00a22b4434984f90d56167421d849502322df432343df91ae0dcc00a89eb0efa24546e98693039e0f7c39089af057a1a9c2a68051092a18e45aa82510c8d0f7e4f588d7002a1df448a8dd313ae0c341d486b501da07ac4c988ab0b06169417c89e1023214b45a8829912ce37d405183de834f013c4f7897d073a005449781a713d627bc48a8dd3073e0dfe1b988d71312278435989af057a0c320d3c9ef08622454113835715b61a5c34d82510d2613e432687270c8e094c12b81eb06fe00544e0899311561e5c3ea81a70d560e7c2c188d71312044421d86d101da2bcc4cd8c3510b2216c3f283c708c6027c00e474b92fa10c61ce89ee869323d419d8075086207c41f681990692373c15b8b288ad318ec1ab81eb04b62f9c2b487588e17013c4be46758b361ab200ac01513dd17ce23a87128b7b1ea42dd86990ddd1356347834d0e0e1a6439e448d84ca06ba1b4c64f06d1098604b8aab04c2044461b43698a920da43b742258f9e22b202cc33b0789005611289d703d6016400a44058b7a1f3200ac22513e2275c00a897d073e235c20289af01da27ac0f588ab132633341ce8357122a2a644f08d370a5a04645908df512e204f45a8841f04b6012c1ef440592fa126c1ce83a885fb0fbc6fb401593ae31344be840102161d8c3d587a91b56005438e8d53125e23d417e847119ad0bf64be8747135e25f41ce8915044e03cc4c989c11436014417e8c470d2e33343358ba908b601ac00e422593e2013c4be8405002a24bc112839f11ae0e7405b89af189a1d8c3d58dab08f61c7433584d50d2d08964f5804f12fa1234027897d080a005449782250cb21bc43df875b19f60e7c4d784d511ad0896027897d0802042c2a2839f0cea235a00ac3f90be6241c57787c3002a1c8c1124675809e1ad421d81c319991016027897d0f521014497874d135e1efc38589eb0efa24543a58693073e235c02886748e972454027897d0e962d2a3bec04f073a25f23a6c04f12fa1c841c9894b091a1d2e3d4804f12fa2d9420b8d7907de25aa3a3c39f11ad19d611a86a7051609440e7873089ab013c17e448d873a245217ec97d073a2454113805115a2333207acb8101ea2cca052c25b06ae07ac1c08b65034a2b545aa82fd014a135215fc25b0c7607ac4b88be70512046408a848d107e0bfc5aa804b0fdd07e61b682bf03f105d600782bb086205d22c5c5490719041e29c86950edd000e001810688df000c237434980060d220c6c0030319068600181a0813b000c04e41c1800607020ffc00303fd030600180c08a43000c693408f8006023a28dc00312d914260018c9e89eb000c4d2433580060cd2229c00308a5136600184d888af000c22b44cf8006133a26dc003108112f60018a7088b3000c3a643b580061d2a1ccc0030e8d0cee001851a8587000c524409980060262149c00309b506be1eb8292825f12344c8410184ce194a049c3fb18862a32019c033100901ce49d807311c902460728cce8113010409c403f8d9e149419d403d825e15f201dc0030f46105c1af845708b2115404b8aab15b62c84128810d0ce621d42c08727007317f43ea400d8bea03cc1f3800b964a1eea001c50911720034001800b007200f4417872100060034005804f10f222e41cf83b506ae000c006800b10c2096c01c803b10ea1df45c38884807b) (ReplayFast.packedGroup 6 0x35ba00cc18900311f6e0c48c9c8f4f06245f547838312256a3bec18918c914ce0c485328ef706243d34229831208a23bcc18918ad10560c484148eeb0624614474d8312317a3a5c18918551d1e0c48c408e3f0624608471d831228f238dc1890fbd1c060c487008bf306242fc47138312318a265c18909951c2e0c487e88da3062442846cd8312212a342c1890fdd0f1e0c483c68d0306243fd40878312021a33cc1890ff119c60c48b9c8cb70624422463783121faa31ac189175118ce0c48b0c8c630624591405583120152317c189140d18b65ee89dc85cb183c17287c688e3105c2c883d301e617ac6aa878701c2025c1d78a930aaa094c0ac8463156d0b96238827b031a183c158821b0f561ea43d68795079a0fec1fc85d909c225ac4ee893511f60d64079862d12a2379420b86cd075e26d40ad82e48c5b063415883fb11f6277407983f90f521eac238827b0bb2185c307862d0d9a26d41c888dd15e62a3c0de83490182147c17485028c5b0e440c682b104360fec47d89dd07f21ea43d5847104f6176421a87630f6a23745a6818901e622dc4da86dd15e6014454787dd037e071c145888104b20f1a315c38b0a3d18a61a4850288e311c448d4617800a003c12344719afe185c1fc83fb079a13840c6860f0562086c3d587a90f5a1e543b182430476133c05f847112d6277449a88fb136a0d6407982e5082e0e3c4a842e5831222dc4cf83af075a09940ac815d054a0ab41728a0300d2118c1db447188e2356230bc7c70c1f1ea43d5865517810ac63d587a90caa2f043e382b10ec61ef4662430d888a140a158c60f0f5a25ac027818d0f561d8c4ee8d251afe260c48d867108b611c44da86170832105c4a882b111f6186c0c480f30b2a01446448c4717020c3230dc39111b9185e3d58d251afa35fc3b187ab1a4a19c423889b508b613840c6860f123627743d6896b0f2a1f1c0c4804f130622dc4cf835907f60fe447d893501e6089c68e83ad04ca05740ad82ad140601ac024801c8c1f1d8c54045e7812e0e045c288c4831b179c027818d1305179e35f860f0f521eac23d85e68c2b00ac2b04611809e2ef2307c7a90f5611ec3b186c319a518360bc8104831b1ea43d5847b0ec619545e0866b0d86183409a843d0f521eac23d87650ec61c44338856117a200ac0c682468c1b1eac3d4847b0bce1afc46e87a90f5611ec58c45e78f561ea43b1866b0cde1c7438f85d98026369a001c003192e01d419d45d78ba2351a2e0c5d70bb21dba2dfc04f124506260c489cc8b730ea425f45b78a7232922dac3490a090eae34084f9154d053e1d581c9029d16be1d487448363141428181b103fa16b604c83990d3a1d0a2d5ca510b4707ec281448d87ae123215fc6a3057d00ee3bb803a80a71dec02945a1882e2db22cfc6a50b7110b6268842c866f07ac19b43ab85860732124c775049107fe04581fe83930b0c0e44145875605122ccc6c316d515c630d85c08ad3186c2df45278c361852291c61b0c2d005631880148a3f18d400a45078c660052282c62f0029140e31b801483fb07f400a41e983d20052280c60d002907ee0fd801489b7166400a44d78b46005225dc59f002910ee3148014886318b400a442b8a4e00521f0c62b00290ea629180148717184400a437f8c1e00521a4c51f002907be0f78014868316bc00a430f8b42005216ac5ad002907d60fa8014858716ac00a41d7812a022c26d41d5869a11220e4c7650f521eac0e641b58d2a124c323418983aa06240da82c3121a075c46789a705aa26e461089c5039200542ca80510a061404255845b0e261f5c4e842d587260b544de81890b3a1ad216ac1d7119e0b0c4d389430a0a140c0f5858f023215c2161c1d7119e0624282850303d61c844dc86b3137a162467642b78b6e00520c4c2b703120b0c3eb801485872734283850303d607541c9894305862eec1ce869f121a096c34242c3873a233c4de8497121a359468489a6856f27340ebc39f03ab013c4ba41b5809e0e744ba4189831227420d3c7ff12d506264e685050a0e07ac027897508020e4c4ae8943030b1e8c20b87d482ef1b040eb8aa681771c842f387928037013c0634015831206142a2870b122a006c4f781cf0e421ad44d78583087616d446b80510da20dcc08c813d074603941a388f5002a146c34e80ba802b06140c489ef0e421ad42da88d70a8a10ec3688119135e1c2c48a8051002a160c09e80e511ea006c1678373074632341a381a7192e06640ca83490f3e06d40bb8560834f27bc06c8189030a15143858915039e1c8435a89af0b06167421d814d092a235c0288141027a04644a58ccd0d7a0adc0ea40158312061400d871508fa1cec0d380150ab20b543ad8a3913dd005600a81a7803606240c285170ec21c2c38a872d08fa13e411e873b013a0dac19884950aca0b0a00ac1850036062438a847d0e760b541268965002a252c0d3818500361c540c4847d0e7609344b2801512961d6c396823d013a13e428b84950c8e1f4c23d85d90716256216ac1850036062438a872d047a11f439d809d0a7a13e43b7869313dd069e00d818503121c54396823d08fa1cec04e82d50b3a27ba00ac015003606240c287150e5a0d641ea879d047a11f439d809d1556105c08683e1075d06260c481a705870b0c4f7430d8282)) (q (ReplayFast.packedGroup 6 0x34412785b10399093e4858659136103461fd872101a2040c07d84cf105d07161278978807700ec4ee803b045225e201dc03b07f6031a01dc0c7093600ec068c87b0f8e0344546403b818e0b8c5eb8401021621ec3e38a8d0eb61ea43d581c50075133e54687c70f521eac0e2c717002500ee37885bf01f6040c07f80d9179e133c4318597046a0e74611803b171e01443538d21179a0a2c5a98221038a0bec3f845cd8c42254227ec2350cc90b8e2e681f50f8628cc3b287a90f560b8c0098011024e002416a887c85c71f1c588899d09fa147c07d82e3032d1c262ee87ea81f31ebc1b680f880ab015420e80528847108c1e245278a721c2453286950a4d16e616185b88abb14e426d855c8c1f0b0c30746278c4e03f427a40e387da038a442ca27097907de0fb8351017921ee05c87c28a4f14e42cd852690f3136c67548758bfa18041618505875214123e6c2370cb5149e24986ad144606e429345bf8b7e24dc3eb87cc8b7f16fc21a8935181e21d447183fb175a2a3243ac875126a1f3443c88ff15260bac4938a99125921e61ce89348f9b24d43e6892d0f020c3c3c989350b7e24b4187839d11fe1e0451c81cf0d961244493892d0b7e24c443a8135126a0e4c6818c2112551f3649a85bf0f9a0e7447f47cd8aca24d42df843510ea04d413d887912621afc1c98c0f10f6249c15b83a9110a1f3243dc27b0aca126c6b286ab05aa1f2a43cc93510ea21e448f887b111230846b2892b0d260ffa444c879123e21ec2b289350b7e249c15b83a90362249c13d8875026a221624b802290f721d449a81cf0d9635944934879926a0e4c2df48778f5614ec6344875918224d41cf85be90e30adc3e64537818a046429b41af80d601a41af81ae899313242cd849683ff14940ff486f89b628ba436cd451b3e1572328c7d705850ce632883390edd21ae0d985da8c4321ac48d413f8f4607ac3ea8621027d21ae027838f1305219624a867290432084366486182ba056438e485d8fae23f2412ca45142a26d20d7c265035d06760ce89dc805b00b4284453d8de21cea22bc53d08ad186628f85070752170a206c2c3042f0ea4281421389a20d2428f81bb0c31038e07181f504260e640b2819501fe0e9a109c1f508920cec215850306820e9a071c1f5069a0754412833b0856147c30c840d09ba05b40ca819701f6040c03a80ad09b213d449483c9042e084c2eb82a101c61a3a42cc3a910af16b428f485586521dd2428c1710781213627c86530c863454539483d8a6a046c2b647d9832a00940cb466d89f219b21bac75706ea15b2346c2ad054a1c721cbc13b072e04f2241c349090518c634681fd0b5a07a41d480990d3a09ac32987d9092904be08c81150c6e18c441e812e81e303c423486bb1b89212e4238782908b0cec224484189ea016241bc0bd013108c61188bc8906b09443984831875207bc52885028b971b3c1d484c88b5f1b2c2d743b3882e1e8c1af80010fca0ecc55888110b960f4c0af482b8d8e0adc3e443c386760f0a412c1e1084a112240cc1e907160052409c09b00a520360ad815d0fd51fd64ee82290fe9202625d8504876b0ed43a0480583d207f404c47f5809e25e23f7c5010a091bae3fa8c4c849f2774114c1eb073e0e4c1ce88d3128e24441ab824f04b637945b2838112c2107408c89d5045224ac1a383eb153226ac02886a50b3e2d5410d89d90d7e1c540f3873d0dd60bba114c781131608a44d585a5152d0fce1d48023897e131c0468022849f0fcc127839f11a60e4c4a38357039e105c3498b2113aa1f861878792849f093c3f08bd112551f8635a85830726251c1f98417073e234c3f089ab0d6626244ea47e187a20e7448882270726251c20b8357073e234c4c580510fde27643538ab116a60ca4168863508ca19921f9c39d12220e4c4a3839f11a625843f086b50b0620144ef8c0511e234ac0e5829907e6275435989aa900b1f5c3f0c1cf0d260e4c1ce839f11a61f843c94801821a0ddc01c857a8ff70fb40fa84488fc3251c1ab89111146262c2c182b70d8e0c3c4d587c913aa01444ec81190d4e04f406d80e916aa094c3f08b21027e25dc05387468fdf0e7c4698df705ce30523d3c6cf0b5d016e02d82a08d8f0adc18784948bb302e4626451789f211d430786af0a2e2d3455e85d88d2f0ea433e84bb036116b60fe81e90b5918460f38db08c1f14ec4ff45fb8d3217ea235c46b106a196a209c70f10490ffe16a879287431f9431b429f83d60d64628861f16420a7c4b38413072f028c3ba42b18a5a161c2a7418d8cd6116c2aa40b98f6a1d8c3ad87950f5a1ea43d5818d0562183c3fa80b902161a5c120839d0d8e18444bc896f124619ac1ac84e107a2116c1cb83a10f261f1c49d88c70b060ffc20b878701da05e408a83ad075e2bb42aa82ad0a5e2eac3f788170f4d1a5e3fa80b900ba1a5c3fa83f91bed1c0e46688831192230c0e988d48d2f0ac43d487ab0bb21fec30787f50ec61c0c34b866b09e61ff63e384430e891fee3fa87f9817201723fac2e5091b013c4c141898312123207ac18901e902960c480a4857f062415f40dd831203720e9c18903a51fc60c4890e835f06240d747ef831230e2294c1890a511fae0c48a02894306242504269831209a2029c18900a51fa60c48b8c8fcf06244cd47df8312) (ReplayFast.packedGroup 6 0x14cc276842f02e204d41418257006a050409e8847179a13ac0888783045219e4433820708c61aa2103c6250aa901c629984ed02e20214141825b04ae01c44cb89d9049e164c4f18141027a211c5e686b30222200c3c18207136101c613e84ed085e05c409a80850506095c01a82290b2617740a0813d074a13ac4238bcd0396044438986810f0618f43fb84690cc6007437a80708a6713b42178171010a14cc2b3c0ed045114ce13d837304b6021427684fb02e20a0c34f853313b2093c3f089e28a6705c404282830d4e14cc2c182b7061e28b409e4533810a096c349869f0f2513ee41586aa840f081c2318623095513b612d80850d261a7c1ff808504b61a4c34f8bb909da0214217843502e2096c349869f04a2125432384f90f26160c29981190ace13ec2ce87d705d6120a2cec28304b6094c01a86a7027a123c4a2883e8acf265c35389868a6726b435389e289f7046412444ed810a096c390442f8ff202120b8c0850ff2096c34f8085073e1a4c1b9817111be1ad427d842f0e4202ec466873909d910be34f839f045210bc46a8bb7119a1764276442f9aaa22f41fd842f0b3913ee13d86c7056e0b543e488cd09db1a9c46c4171810a096c34f86930f26094412d869f010a0e7c464869304a600d42c1817109f2236435388cd153233ec43888d5045218042f48c7b09d905c634986470fae1b1a042c27b009e260c04289f50d4e26d40b885bf09f623745e884ef13f913ee1b98135074d13be3eb84e8856b1f5c34b41b597ae27f20b8c08513ea1a9c4da828104fa1a7c12d8251006a05c44fe82b513ce06d43b1804f1306267c5eb87bf079a0fec1f786f111f625ac20b87f28767193c3b4859b13a619d215ac25b0d3e02144fa86a7136a05c44fe8357059e013c4c18777133e0a0413e8257006a0ad44ee80d117ae21d447d83cd07de25ac20b87a3075a1f5468e81af055a057416e86fd10850ad60278983010a27d412d86a7136a267c1418253006a151429682b5076637d4274860109db1ddc2c2883d135113a61d485aa8767160c6ef83a90b450ad62a288dd0c5a093e08c8589027905c602789830fae0ea42d6840d0a06147c4ee869714a203be2fe89e7115a2372071c3eb0f6207d40b681970fb201d442040858a2e13ec12d804f13060a0413e869f04a6095c128803506e609ec3c880ef12d602142df8715068e0fac3a283a7085607ec422408592d61e5c02789830d3e0dcc16782b502e2018c4ee808503ea297c47d408587ca0b7452f80650765018e27c860f0a76018c24086150cdd018e3d884d109ea041c24a80e30ca6021434e87370e6a2014281851f06820dfc031883682e31ec427c83e505b20a8c39d866d005e13d41ec83a90856093c19d8107079612540b886530d3a02621ecc5ad0e8a147c1bf8398876723ec0b683ed032d0ad64b587970b8a19543bb899f0d3e0dcc37885290dee1bfc414865b10a61914354849b06ae0f943ac82b50f62134427c804f13061cec336818f005e13d408389e701c614cc03588fa81df105c1af804f13061e4428b879709f6171412d86550eee267c141828104fa1a7c1298257006a2aac1ec85bf0e2a0d1c39e83d50e4e2ac41d787d50186068c27687bb0dae1c0415983b309d213bc413801d102a03bc0af44ed8f2e013c4c185bf0e2a0d1c39e87270faa17f434e88050e8a0ea427c85c50caa267c28384ed0db6208c2b389e709b62b62276c1a301861e5c159860b104e17dc40a815e87b32aac20b835f0f2e171432a8777133e0f6455883af055a068c30586ff05ba13b43dd460b8cb6210c38586450faa216c41185670c151fce0d782dc8b5313e45488aa70b5113ee27d87918fae145e37589fc89f7096c28b804f13061a7c548879117420d243a283990b5a17644fe89dd0e76116c27d851f0a060e2c0db858313ce14b41ef88fb1906064a3c8c4f909a617ec1d4818e8a2f1a7c12d825104f6145c54885a98e7611ec2d2c7310d321a5424a86528a2f0b0c28b423d847a16fa22ac0130012004422a459d8f860fec6aa88bc86eb0dd448e804f130a03a44db8a99004503a64fb8135009e261424d8597057a03a44f44375809e0e4c4c24023996226dc2d88c8113d204d448e8721092e1b2c0118375075115d65f189b681d31a9c02889a30726254c08c813d16aa03a406d8d8f109515ce2ce89df0b52237c0768573037a34822b9c59d13be16a446f804f130a1e440768d8b0726254c028827b0b4a160c4328863044e17ac47e8af30b3e188c3e484890aea15cc2558cb708b61fcc39d486591be013c4c285bf07d62a4c00188fc90c7013c4c289a300a20e4c4a981eb06ae03b41138a93027a2f3410388fd0ce21d341f68b61050d090612085be8a2702a4289482f86be105c558414f87521fbc0a747e18f021f823f5cb730b7d0d863bb841f0e8e1e0c1b044b380a21a9c2ca84610965187618f828e899f0d1c2df44cd8b1e15b2202c3eb0b7d0dd6300858d0232096c1c0837509990c4666f8d55117a101447d42c5968a0b14188864c87f30fe42df448392fe27dc04988f6860f1bd437e86d085c70c1c30e427387ae1e8c68e82651019093e1d48482839b193c13985490d8a21920e2c7650f521eac0d0856081a303445bb898281a3071401d805d07f60e74546887b0f8e1d943d487ab0de2))) (q (q (ReplayFast.packedGroup 6 0x42c1cf86a500a21c942c7848b1aca3084257822908b60b5443b855b185e1d943df472b8d6a0c3c2da8871021616bc1d18495052e16d4114810b0b5e21c40768693039e0e4c0f185890a5a0894200896b104618e43238251012e25345958940844b26dc66d89f683c7078c08583a30b5e16d4027805d04520e4c0e788710fc208944d88917129a278c0288966844b1f2c4d68941044a26222dac2d50d69078e0f183a3873a1fe20f1c1e307261fe20f1c5af02160e7c1d185b50d961f3411482bd0e56242c48981e312011f365ab87cd1ba626c42cf894c8b6b1f841cf83a3021616bc24b83f30fe608a41ff82d50b691fce5ab872b0f9b242c58f89168e571dc46e987248b5f0e7c35f87e1009e01741c9839d09f6125c1f985d90b5e1c8e2d1891c89f71a4c1ff84fa8b5f013c02e839d07261afc3f0810b092e16bc48083f31216244c0f1c58f091604640f581e28b5f1afc3f0849704f60fcc08583930b5e1dc21f9c39f07e516be1c98435044e07ac35f87e102161a940288c99129222442c7848b0a1a08a46008b51033e144c204828b0aa709643ba450d82160e4c35f87e11292163c02882d507fe122c3528d51095d042e1cf88831192013c02e8393073a230c45f810b11a60b5435a850d11b21afc05b87e1119a23542a9822703a5154e1cf810b11a60b5435a804f00ba0e7428688d9016e233435f87e111aa22fc51c875d0726230c46488830e46086c0e9450d873e042c46982d50d6a013c02e839d117e0c3446f86590e560e7c027805d073a22fc08588d305aa1ad4351863b045e0e4c461825b0a1a196437885af0d062d54330849d1199042e1cf804f00ba0c3446f85450fe61f3446c8553079a0f541f3810b117a07d400147cd873e013c02e87f3099e15141c9839d117e143435f84fb068e1f842d7873d11aa2334387872709161a9431c867e8aa70e7c027805d0fe6133c18688df073a22fc1c988c3045e0a342a988bd03ea1c342038b650d361e1c0e7869304a200d439887f717b211843e688cc8fef101c1cf804f00ba0e4c4618357061a237c3cb88c90de21d1421583490676287c4b585c50ef9154e1cf830d11be013c02e839d117e08bc14687f3099e1e5c46488830bea03cc52f86f10de616bc46684610d4e13fc21785528fe715141cf830d11be013c02e87970fee236437d87f314be07d445e47f7873e013c02e839d117e089c1c988c31192220c35f84fb0fc2125c46a81d3119a0fce15b83f28fe70e7c18688df009e01741ce88bf044e1bec3e68bbf11991f3615b821680df01bc3ac40f581ea208a2dac75f166212166a2848509a20d242da8ce10a051f2e37d8461046a272c3a9866288cf014435282270282191c1288287027a0ca4190819f0ee90a7e076829e851b1be423385f1051a198a3e4c6fb00190e7e1cf87f8853708f414d47c18d7e0d1c391809d0cd51dfe12e825512011dc64a089ad023235da39fc72513611cae37d84ce8e4b278c70b88d8857f2f9c01b822f057d0a6607282988a631b0c0f340df8a62037c2a740eb88d203ac58245a392a6168c46f45bf91da1cac45e45a393d235944db45478b4616fa167c5470b7d05c60b885be81c7038c2df4063859e018a162c2cf058900ee167803a81a30b3c0684413882616fa1dac3b50b7d091612285be86a70d4c2df4003800616fa0bac1750b7d0cce19985be8c2f0b3c30b446f88de16fa2e3c5c70b7d174e16785d285370a6c2df454b8a9616fa100c2010b7d16662cc85be8e47285c2df47198ee216fa38acb2f0b7d05ce16781728e1f2b642df434f859e0d3a386cc970b7d0cd619a85be8e172f442df46038c0616fa381c2cf16891c065bc85be8db72a842df46d794d616fa03ac0750b7d0b7e16f85be85c30b842df46c78e1e16fa33cc70d0b7d1916167872480f301e42df42bb857616fa1fec3fd0b7d0cfe19f85be848f0b3c123407f859e01fa041c2cf01050b1e16782c685930b3c1644293859e0a4a312ca110b7d0bc617885be85e70bcc2df407d80fa16fa311c7230b7d0b2e16782ca85df0bbc2df42f585ea16fa201c2cf08050fde38c85be847f08fc2df4343868616fa1a2c3450b7d0fc61fb85be87070fc42df43058096312a171c3050642096417183828c17101c409833a8b57135c28345a38172295a27fc0f317c10ae615c85be835306a427f42ed85da16fa2cec8bd023223ca2b3c52f1bf2202c3664547866a2e62243c3a90d821d12043c0871059053e29c814e83b31d6c0ec431184a2194a0eccbd10b7e1eb446285331186105c05c88d90ec60c44469823511ba0e7467d88bf057a1c0c24a81cf03b2191a188c8dd061a121c45e85eb0172236418888cd01e62c02188cba70e2e121c29988c30f520c343658a990a3a23543bf8310890f121c5d3453391ba013c1c988c689db1404283442f8ea6151c298852f0f9a1982186c04f118e1f041fd83ef117a231446e830d07260e7446188bf082e10bc5b286b4885f22fc466804f118e0c3c16a88d511a634ac596842f0f962362186c3a9056e0c32273c3a90cfa16b2217c3931bca230a1f5c4e703310d1e38a85be84fb03940e58298849f1d6c3b0875d0d26041c4f341dd878e206c0ee4207884a21420b8c34707d61122038c3510e7d00d6276842f02e202142b3808504b601c435585830caa) (ReplayFast.packedGroup 6 0x163466e4149892a00ec0f58005073e08bc0a288831192235446680d50c0210044b581d30f46105c0e787d50d361c9c188414581ca0bac57d89ac827f039466e410b80060e7c1c980310076001445e88e511ee23cc2ce858d012616fc4768495039e01443538b5504a2194c39387d711fa10044b58417027d024e001803b1aee1c82018ca990579000e01d8393000a0e7c11480310292000c45e809311ee308466f82bf11da1acc47940938062000c085800505fa2172001c10b000a0e4c11480310292051407680930ffe187c0d387d7000607620d3c0050fae00141c98229006205240a280ed0216024c30f87ff073a069a049c229000a051407683930062052430f80810006024c38881d98aea27a2049c081028a0e7404981a79b2a27a2049c0810006051408583ed000a0e4c01d803102921c5c383809317aa0afc6d686b3195d000e114814502160e7c0028393007600c40a4849b1842000c113859f0d6a15a40498572800700ec0a2810b06a6000c6c54145800a0e7c0d34003899e042c1f6839f068e11bc001410b873e00144b581450216069e06a818d873e0764546410b92d60e7c0028393007608a40188149021607ac0768593031a2b5c5728c51179a177427586810d0a203c3bc841715560ebc088815e831b25ac1e883d50726001401d8031021605241ce841716421c2c4b18d950d7e2f8c3878de509f105161cf8005072600ec1148031021605243d18417031a05141e8870a831b22f42c980ed110e07ac3c38111022a2b941d78bcd0bba057c4078680829310d403988e507f6058a085c43506ae0e545ac8072806300143eb8229000a00c40858d5513d1042e1cf80050062035401d839d1b2a2f8c54989b681ab1f5c46f4031873e34ac11480050bd600ec1c980311106232446183571aaa235454c88cd1602164446c8b250e2211c40d34031873e34ac114800501aa10046aa80050396164c2f5803b03d60e741c9896b072a0f4c2a78b350ea21d4c0188045009604ec0c08c8501ba1c2c5ab82a9075a082412983030fd1037622780dd1319035600281cb0452164c1cf8d2b0bd600ec32a86bf0a8e1c444e78a93044e0f8c3ff844305ce06344b5873d0062011402584f9159e355409d82f703023214275874b0fd219c45e5403b873a00ec04085d9123901be20786aa807b1e040a4403b873a001454f839d00de08a401e839f07260af448988bf000a242c2cb890104fa10d4470803b0e1501be1ce8917073e22fc002803d1216165c1c9890106ae07ac0768081123a2c045838b2b11c21d443a9870b07f62d5c3e386f100dd02063eb8004807b126c1ce839312020e7c45f8435000a00f42a28cfb15321d6c48980810fae008c06882eb11c102061ce800504022a7a01ec39d072624041cf800504522a6445f8cdf122500161d180050d960adc01e8871000900f61f9889b0f250016040803d03c60e7c3fc83930746001435f84fb0fc2176439184cf068e1cf43a282290e1e18e43ae864914720c6c218817112d60cdc2968de51291020601e81e30ff20e4c1d180050d7e13ec3f0834702160ffc539821b010235dc2cf8a2c8103001435f87f9007a0e4c1d184fb0a1a250201ec0050d7e078c3fc84cf068e1d142888393074613ec3f0829b0216240448589130232163c245803d07fe1d7433587c108b602fc1ad8971083a107c255877f008e0134445403d8746242c3fc80050d7e0e4c27d87e11226122c085858f120204640f58b510451003e07685f50aa900160f183a30ff20e4c12b89011216245c112830f0f020b541cf86b50922102c2be8577007a043406a838b0a0200140078d2d01021dbc11681fd080a1fca178c41712d507f617881fd0b5f10ac28142f1899e026436b82b90dda308c67487b2845b0e8c3fc83931202078c0fa870d0163101c3c34081899e08b430286e10dca0bc426982ef0e8202c41f8808088171fe4114810b0a56272a12bc225061e1e0408581e30ff20b54114839303d60e8c12b894d13620d5c2ca86b50922096c1c0810d0afa14ac3b282011b2a0f7c47b81f50e1a0a5e2038b6484af0894187810b0ff20b5411483931842250415f86b4844b042c3fc82d504520e8c14b8225122e336c48542258216078c3fc839305aa08a40f580ed07460a5c18a852d0b1210d42058c21130e25043858357023204f41128df512e2012c1ef82570e9a107c1cb440b82161fe41c982d5045203b41d182970b12253466e89b085ab1fe41c983a3073e16d415e82d50f1a1cfc48b42d5873e1fe41c983a30b6a0af416a81eb0216102c480890b1226163c24581190ade14ac242c4850ab5102e1cf87f9072616d415e810b0ee20e7c3fc83930b6a0af439281e3045e16d431d810b05aa1fe41c981eb073e344c295840b0b7e039414a893d1292217c2c7848b04b209546b1856f188e1dea205c1f50a0e1c340dd840a83c71fe41d1872b03c61b2c1f98a99092d078e39583930b5e042c35287cd0d4a078c1c985af02160e7c3fb894d12920af461082288fef1a9439583a30b5e2d5c2cf810a8d4b078c39583a30b5e2d5c1c9839f122e242c48982bd163e08a20f1c72b07460e4c0f1810b073e159439186a51202046420087f3955625aa352c39f07260e8c39581e30aca1c8c2d7810b0d4a1dc23e6c9b1057e2502352c5650726)) (q (ReplayFast.packedGroup 6 0x1a743238003152219bc24081fd0a1207ba0fec27b04ee08540f7c5d70fae215a0c6c003136a1a9c4fa41438006145a038c52500e104fe0188349073216b431540fd8716026207ac501110a176a075c2b9100a171a071c3ad075e0acc0ae818c8003101c00d8003012627f42dd86990f2e038c19d896b00f60a8c00086ef0d361d6c41a40e388560d443a0407b87aa20ba000c0030cfa26d434f86990b7608bc1ab86d303d622dc4cf82a30dde1d6c3d7896b07aa1a6c3c38ae5075e094412981a3018619cc3f38489051e0c7c3a08511095a119407e800080cb14042d5401d800626d4001801d11ba01944b587b1003607ec07180e900f605b41f68059032a10ac0a6850281c7000c04989fd01e6038c2808b2d13cd038e28f85070856160c19d87c902e10196001848d0006007446e81fb0caa0194556839b12350196001809313fa0f5423085c5116e0a3403285070a02279c2968b2d0b0e03d2032c461116e160c26b89e70a5a03d4596401d88c217140f58003012627f445b899f0f96013c0768c210b2a260c310895106ae003c07481f501c61c341f8896b080e0f543ce8c51075e1a6c1d68b8102aa057c101819710221f940328237008e0072049c0030f6a03ac2e286eb003610d4385899f13ea024c0f7830710fe1f72049c143061a04fc00189dd01d6006c0fe896b0f4618b437589f50b8a0ea404984e70c76208c296814f13cd024e24d835903d622dc281851f0b0612ec2fe89e70a5a32245598113187637d4049871a83fb03ac00d83ef17a907be00d8143061a000c09f862d0e161bac4fa823513ba26d42308595038719740d38662835b1a7439e419b85960c720a7c5011011050e07587ab00362a340a184d7003613a4001813f0dd6053a0a1c0eb003613a40fd8003027e1c2c37584d109da140c283842b0baa050c0a7c0e913ea279c4da819b13b9050e1fd81970fb2020a09fc01b000603ac375813f09d20d0443b413f8286006c07587ab0f860fbc54680e90f7e1bc438580030dd60c344fa896b13ce08d409f89b505861034560841109cd04fe07282350006163c21b814f123601445788c47027e1a9c5a9828b037e088419087f0829f000c13d81c30b99050e00180eb0dd6134426d814f0b6d03ae00180eb091904ce0d681430aba04ca080c7d102021a5424a41c988361f52075c00301d61a7c69181c9069a1d141a48d7f0f7d07260018d2301d61a7c48d85d913ea1a9c4da83a90ff904c620d813083230d343d340eb81d61c1c46840eb8006348c5d08d530dd61c2c07489f5046a03ac0fd84e90c5226d42c1834113ba03cc5ef40eb80061bac4fa87c707de25ac1ac870b046a354c07484e1116e267c18680e5038206444ee81c901d6173c13986d1082e106420d89510d02311c31041c98e16000c37589f5046a070427088b7133e160c2ca842f0c5226d4411863b09cd06463e383ef12d6354c07483cd0e16000c3758b3b0692138421a87bf03921d944da81910b0618a4242886d088e28bc3a2874109221a220c8c30d01ca06440efc1c718c1064600186eb13ea08d41ac81c10f4622dc4cf87b50262106c0c841c18c7a1bd432f41918f4604c420c83c711021f72098c3ad1a3a0a94430407b86de0db403d800310f903f63f38c4b0f0501ee07e81c10262189c1fa807b00121d9c6bc41318006013c0c881c101fa260c4fe83ed02620f942248a4d063e373448d82270046075c0ef82a300ca0b5a098c3ed02620cea0f6c76b0cd611fc0c74131877604c20c8c38300f203f40ef81c103220eec0278003059e260a0ecc333047e0bb20e0c1ed003502be001891a80ff02bc03f41a78ea6195c2a8418d8996209a0c2c1ef01d103fe07f80e882c703a422b81c082930fc4074414586320a82097c2c309ce085a085c1f501d3000c47d40d5900a05c2068c40518b60aec1b6824d07860d1417740b78a7219d2049c7a51331020602780030e16260a039c00317ad01be2108170807b140c28f85010b8500ee34c8a4680630d24262402387321fea002c4db0b6d000e3fc80230e160204039803b01aa05e421a8003007a120c01183f1073e00141c9839d00de00c44f4858d0232024c24a89b70b461a9c02881cf0d2604f45aa80d904a2194c323869d0ed2146c1f5407381aa0e7c0c688de804700143eb80d50006151421a80d1073e0e4c01e803100760e7400288df01d2008a037c179086a230c03983fb0fae0dd201ec39301aa001421e8163000600f406a843d000a2424001803d073a0e7c05b849501aa10f435f803b03d60e4c00286010102168c34984f900de190c4b5872703090356001803b073a0e4c002839f021602dc01e849501aa16fc39c885c81ab000c085839d073e02dc01d8393000a069c001810b007a0e741cf80b7007600140a28003007a0e741cf80b7092a00ec1c98005025e1ce406a412f86ae07ac12d85e708021f5c2d1410b800600ec002839f0216052439081d9025e035420081e39bca25aa097c03b0006052439081d904b633ec3ad849b073e0e4c01881eb000a0bac453898f13c608bc31d86a30fae024c14489e904020bfc1188305025d076600181490b620e4c3908cfb0ebe00ec4a6822f0c761a8c6894149873e0e4c01d80050292069e4618a9312810526001839f072600c401d8005029223644f189b101ca) (ReplayFast.packedGroup 6 0x6602789830032254430d869f004201fc36e89dd136a1654076802f0bea00340428554805f1a7c010807f0dba013c4c1801912a200bc3cb89dd136a165407683cd09f21c3c5788051044e04f40cf8327037a1f5c09a8549116e267c07483ed12d60d6423384950aca03046db86f1152201dc1d887bb007a106415685f10e6a1c7432683291c1d00be00c8951004201fc02789830dba1a7c4e789fd0a9213e44ee89b507222374028859501da00bc38782270fae04f4083810d01ee35741c281ed0e6e1932083c549089200c422c838708561cc401e8ba081ef0c7c220828704a2162a017c1bd15e5006603f804f13061b74010869f006a041c4e789fd003203dc1f489dd0bea1e5c01786f10f7500be00c812507320c7c4e789fd01ee05e427c89b504f61cb439d818f043600bc279813f11ba07941238617012e1f5c106896b0182147c109818a827f0144143412589f21cec58e818e8033006407bc4f90e1d006627c80e913ba273c4fe837304f6025c4b589710d360694203841d003217a40fa87fb00460cf41d3816503ae06543ec80f705262e4a00cc22707ca03a43cb87bb0fae1bfc3fd8023063e075c14382a300320b5a083c035009e260c08380e907da083a083c021006a277403f804f130622dc4cf86dd136a1a7c079809712d60fbc20289fd044e25c434d87d70f2e17d40d2841d14be1bc437b86ff020e0494143831f06521cf438e86990b8a2e82092c051094e159c2a741078d3e0d2401885ad063e140c1438583094a1552060c4f9027e063a042c45b0a7901fe001807f009e260c04284f909361954010869f04f61aa44338839091e030408389e715ba2094249874f0e660c6468a8161174214fc35681250d72139404c410793ba161427440c1810a000c03f8951009e260c46e80c1011a279a060c27b0f8a0ad44fe407f82861a7c0428003020e1524027898309f2126c32a80210d5221a4419807f0c861af4060873510fa2d3c570407f89f22d344f3817700fe17440e6871113fa1f5c27383a90a3d073639d84b50f220f620bbca9108aa19b439d8699039a027203fc54900fe024c27489fd02ee1d9c0f7417793ba23742c4852d0a9213e424d86550ede357400b862d0a9e17c423681c480ff152427c81fd0ede01fc3888dcc8287000c34f80850a92013c4c184f906d605dc0a184f9169a2a44008873b096a17ea0fec2e51b9907be27c8b4d075217ec0f4cba10bae215a0e2c9dd11ba18b4644417786d6000c0428549009e260c34f84f9169a1f4c5d081438a86175c3b782e513fa1f5c42c41078a9213e4249874f0d7a041c43e8d5d0a82352c3b785d70dce3682083c4f90e9e124c23c873b0cde1cd45a7408580060212046c035023225c200ac4bb0a020052042c04f018e145c277802113ba013c06387730d3e23743168085092e279c29685890fae02344b5833707be19dc074856b03ea17f430c408d8b1209ec1d4808d07320d440f48409191203a422d83ed02ca130c3ec805e811b0ea424387430de21c14260831b012a003401180e8810b1f5c25d83a910320e643a287ef152101fe3b58bef1ab9018e46e85930121008634f8063000601fc35189f5010a145c23a810704f60234010805f02ee050c5484021803e0084328855e820f13242614085800601fc35189f500c61e441d4407f8006018c03f804f025e260a03fc0031b9a07bc02780031306018c34f8bd7079a0fe41f783fb12d603a403f8b390be6071412880850e6225445d081070a76357444e847703fa23720e2c00300c617cc02789830d3e2f5c1fc83fb00fe2ce407483ef12d60f340f781c5012e1dac3b6895106d23574162889d08ee23740fe8d230b7a2e820fec0e50396089c45b899f0b8a2b043df85830b361bc40a08c47012207f44f341c5809e000c4c1806317ae0fbc4b581ef012e2544083c69f17ae0fe41fd807f020e06744f341078766041a03fcbd70f521eac3de8d7f0342071428e8cbb15d201fc3a2419d97ae0fec07483ef12d60fe41e6869f167206743b4853b1a460c9434c85bd0d6e0b120cec9f5044e22dc4cf85450f1e0da43b78ba10c7217143df86f11786198c22d8acb0ab603640ce858311ba072c0a0809103fb0a1408b81fc83df013c001898300c607bc2a48951006a04bc3eb89fd17ae0fbc107c09712d507be3ae800300c61a7c35189f5154e1c4454889fd02871f5c30741298cf20912031c18d0286013c34f827b0006031c36e80630fae1cec240866d09f2035c39e81ef099e125412386950416193206bc73b090213e434e8699100a11ec29d83d9085602641bf85070682136c2ac84950402152428480c10252170406b420180060e9a0f7c73d0ca6190c2a4830a820b13dc3774063831a000c36e804f018e050c34f81050ec21d6c2a4824f12a200d4001895115220d1c13d8971012e1a6c08c896b080e1f5c46e8063068207ec27b85070baa0f2a082c18d00062a441a386dd09f2013c06381430d3e07bc24a82010bae083c337848100062a4429d87d709b6157425e8507019607ec0fa8104841f19a43eb88788403063436e84f90d3e09ec100866f041e14ec30a824684030d540c684810a1213d44a881eb12d600d420b837c83fb0b7416c806d0d1907be0018a9109f209ec32186470e6a07f4198838503dd07f627c86430e6a)))) (q (q (q (ReplayFast.packedGroup 6 0x67432f401f8c261e2a00bc0730452024c0018158801306e4435400780861a64003851d0e6a08340018ba0800f1a640398229008619f40498003040e1c5c3de802100520214048859b000e002400b801f13ce062c1758950803f152435e84570ac2068428480d30ede181c21f838c802f166c2ac860d0986004468d805f0116148a004c4770012130c00f8aca800f010c0108003012619f403982290d32081c38b87bd00520214048859b0b061bc42ec83f907de0f3424484550c121a2c25b853b15961dbc06c8355019e1834003801706e214cc025c1cb0282267c45b89f512d6279c48d804b0312092406084190ef502460938a65158214ec23b860d1a36032c06780b70a46022c5e9805f098e0e9c3048691071902160148021040e01cc38b86f10d3217641f78043000616cc0938ac108b60e444fa896b123625440488bd88053008403982070f7a1c5c11483ef008619f4014803f0b6633da01fc043071e024c01f859b0a4d00fe13d80730452024c00189e70b9a0bac0c54029871e1a6422a86090d1614ec1cd8db50ede033c306800706e1008603982290086024c0018269008600841c7820700e61ef438b869d0d3217641f7867d0126000c0e18029073615c40e0869514d100a601f8445005207fa010c0730006081c39b87bd0e2e1bc434e86990e4e176411480430cfa024c5d085c504be026c14181c30b06008411483f907de024c001899f116e27d44ee896b1236062c079814303d61c7c0e58b3504fe0e9404240218116148435c802101790a0e0018093008601cc134822884bf097c134c49302b1097e0e181c10b4e05620e0c0990ae21a5429f8613038215fa106c7ab0f7d081e021867d0ff906b619e81ac812b137404a82c7040d070e25f8d31098d07061ae878a82b7193c5b8415993ba35544f340ab92d6025c4a840438bb2070c049800303d6267c45b89f5136a01cc1e683ef07f208a44b5823506b2010c34f818d1236173405581c10f561efc37885c5082e1e8c4178d1d035e099415682a502aa056c0ac82dd0fb622842fe87d518ea14542f684f08383000c26a807307de25ac20b834d06b21e8c1fc823504520f3445b899f03d6024c0e28ba104fa1cf427084f30e4e158406c882f1a3a06bc13287d5055a0a940ad815d101a17fc3ed83b68087000c2ec89f5136a010c4a880730452024c2e68a930c3502ae3b2853b038a1efa021c07307de25ac1ac83f9046a08a41e68003116e267c04984170f4620bc68e826503820a940ad815902ba1f6c33286fd05a209a412f80430155070e0d2820d038509de26e816d02e601641e481f1058e307c0ca41c38006176404989f513ba246c13b8093000627742c8846103860e6c31641c387ee08d437881c2841b06942ec818d041906d63da8229036908360018093050609cc4ee8591041a27d2141c6f1000627d44ee828188c22f6213ec68f15d509de583827384521f1a12fc6810e3a0c1c639424b8cfa092a069c0d3114206e4291405d8802017212bc4010919093603a80e8848b03a416f83c0847f08bc56f423d84be1dd211bc0ff0ac508c62c78b3e842b16540288c7715e5065e20e821482f305e420140e9832e03a20c9c19301d106560ca80e8845b0ff407441e183c203a203ac07501d101e603c80e88207040c07441f183e203a2115c3ed01d108a61fd80e881f703ec074407d80fa03a20b6c16d01d105960b280e8830f061c074416b82d603a20b4c16901d1029611780a4844b371c197421786f2200210acc09072d06be1eb81ae8427013c14f420f80061862106c22f09fd08261ea8d80820f17ac08340d1847a03420fec44b08d507d661082be836b000c0da41ef8f6228320bac36d02e9079623e85fa8177226c05d41d78686152a094c649025107360018ac28393000c54841c58006348a0d3c75f0876329a0d2c0031369067e2fb83ce8333000c45b412d8f1204b41c5857a8317000c46e41778006267a0b0c00313f9050e3a983fb17e603a2098c35903d6000c5eb83cd0126267c45b88dd01ca072c19186eb13ea1a8c31d8c790cb21bf418282e30de218bc3df85df0f2a04c438e413f8c7634fc32f8663136a1a7c22d85b8824b0f946c2410781ce072c0c140f789a610b2076c60f058611d41d486c11ba22af422a842d0ed22b3206ec1eb0f3a0d6461340c1845618fc15483650442082414082d8811b21cc074407f833203a2010c0290985006604680e9000601fc46e801913ea1a8c01089dd009e260c0c6849b03d60e444a8803506ae025c4b58381021a13a43eb8d5513fa279c41283ef167a1ab2048c035012d0236001807f11ba013c4c18019031a20c43eb8b7713f901fe09a8019000627d4351802113ba013c4c1818d045e01fc27380930d2e27f44f3852d011a16244a8809112d60cdc32b81c4812310840b883e50df61f24011c0e90ff6008c18f8c3d03ad01fe001804f13061f5c4fe8b7701d2000c01089dd1aaa01fc4f340858f460214048871d0bfe0722048c321054a106418440858dea353203fc021000627742c9801913ea08bc09a862d03d6013c4c188b70aca1f5c4fe802f06e610044b587a306b22f340d3875916ee03a42f5809103960f4c63d81410302321406e82830fd20abc287402f84f6080200cc00300fe1b74010869f003227f405c832d0f41) (ReplayFast.packedGroup 6 0x125c08c8089098d001646e819902ee002c1a181a500d601cc00289e70b1e0302002c68f000901ce347808513ce001626d8073000903262d28ba080d70d5c46e877700160d0c3cb80b70a8a18ec35084910192279c06d806b07ce03943ac8d6301a625ac30581d501d606f41e0871502aa05fa069c4171556025c06983ae81b702dc350863b06ae1e5c00583cd029210144b58337082e1e1c34d83af1ac6034e088825d02ba1fb2064c00b0b1e0214060c08b0372101c4c4408b853206744c4408580161014178898880d714e426d806a8103024c4fe4073869206c2035c10b010a18a42838503034e257a034c1fd0f5603fc1394055800627f4005808080970a9c15583a080470be40cb40218bee1eea00fc10b0819002e00180230f2e02dc37d801f07c608d40cc8177009e031c005822d0fae00840c58bc30f76297c2f285f713ba04bc0d2818d00a2088463c84fd05162d4c3ed865b0642207c38e8263037e107c0d4811502ae06aa010c04f018e007c011800b0fae08b43cb819902ee02dc0fd8391038a012c4ee812f068206343cb80b70df60f8c11a81eb047e17942fb8507178631e42fe86d10e8e1a6c6f187d48017008c3cb80b70df61ed400f8235033205dc02780c7015e173402589dd001600dc0c587d7024a17942fb812f034a01543a980210cbd0156097868f03d601a40d880550692201413581ad0b4a1912034c1eb0b06136c4f3898902321f3c2b64055825e18a428385fd0b6e279c08c84cc804303941ab83e3046a07ac3ac8663094a128c1dc8141027a071c0be85370c6e0b6c153865a801702dc00f80230f2e17341ab804b13ba02bc37d87b5046a07ac02780c70c760e6c005818b03fe0394161802103221d6439386df0ba614ac09f81a1081a2cc424484970b9606f434382170111012e37d8a5e8047000c0b0801f016e08d402780c700e6001c1f7896b004604c46f283910389008e0b0804f018e008c03983ef12d60d643d180b7000e18ec049801f07c606640bb85cd082e00dc0c580e503961e1c411882f035e0ebc156818302ba17b429b865a806f013c527402382c2000c00f83e3016e08d40cc8177009e031c04980070bd618ec01186a3171e03c463c86fd006e062c2c9810717ea01ac169875716fd00de09a8391006e0712011c0b70126007c02780c7000e2c1c2f580f307c605dc05785cd06ae0e6c0c585930772041c63d82e700d2015200fc003003e068c05b86fb011606640bb804f018e27743eb810b081a06940c6802303162b9c1b98dd300961d542a6404b87ca1bec0258051046a2f64232845f060a0a2c5a9854d18f2088419087530bf21fc40f985c9021e036c0644023816e0d040698236803f000c0d1808b0472013c06380ef038a1f5c08583e5016e1bec11a801f12d61084011401f809e031c2a280b703d605dc0608143093613a434b818b0c5a279c00f820f191214b42fe8469044908e604581a3045b374c05b40ef8a8a02dc37d804f018e1f5c0a18659021613a434b80ef041d068e116816082cb11241e281650731022e02780c7000602bc2e6834d045a058411c810b048a277420681a5034625ac0d9839b080e0cec0c5842b1312022c28141a3882e0f9405b8125087201ec03b85c9054a1684555881d0186068c6334245847208b40b080030b9a02bc02780c702160d3405b8177024a17842f8824512d606cc1cd84070676062c21587cb1312140c4da84bb13cd091620b8aab00f601dc15680c30346057c40b86cc8473005c116c04f036a031a0c3c1870781040e081887c8427037c52d88be814b0cac4b840378d460a545f3803701e20292103cc070cb506762038b5e81bf0e6c52c406d86be1054029406b8bd6039c06f870880170f8c11a863b13fa237437d84390bde072c07281830016198c3dd806b00da15140ce41ff936a10e44fe400b8c5a27742c985e9001503fe31180fe83fb08b43e141c5800625420e1c96b13ce254409389dc8383093460d807e83730cfc0cd40cd80ea0934066807e8367042c1158448833b1e6c3cc81fc8337042c0a4844882f70464118858f02f506260c081550781050e05b89b5031a0a0209bccb113f9049e0f58315042503fe3638c2281a7116c5ec40cf816e06340d284610d761982065c30d11bd02f60b2824480bf0d0407f805e816f000c4fa40ab835e041a048c05902ca0262045c4db13cd021626d810b047201fa02fc2370f3e01fa025c23515bd010e0018d0d031500fe001818b123627d44da8461026d002600180088053024c0b040218d9e0ea4521401f8006279c2c4818a802f000c6e6400993ea26d448d84b30315001e021867d000e36640048003038a255a004c00700e608a41fc83ef008619f400184dd00120e6412587430132005c010805f003d008633e809300060564249801f8ca60944055401784ea1b14213819a80131eac03982290126000c00b81b903660024450853f02b1005e00f853b0a7e005a00fc7ab000e1764039822907f20fbc1e680430cfa007c00b87bf0de200a401084891b6a036401f8093000625ac4f3891b03160d642c682e7008a012a02fc4b509722b0201fc5b3158212d4221874280530e6c01f4021800e010c33e865304a21eac00f80170f7e1bc42ec807307f20fbc049800313ea279c48d82350156152432186390ed6)) (q (ReplayFast.packedGroup 6 0x279c127864d09b61cd40d840a5824a040c0988107136a0d3409f80a513ce136c27640a5823202940bd401f82fe25441d38125020602f40378131003e03ec46e8107069a060c08082670d3a1cd41508061016602b40c282c904321f5c3b081b110ae0ba40874185845605b40744183824a040c05e806f02620d5c229806b02e625ac20b87d70aba2c844f34173845605ca0bfc9fd01fe1f5c00e40018bb2000207bc0f7000104a6094800081db03b400040d781ae00020bbc1ed00010346068800082eb178c00041618a620002018c03100010576120800082af07240004155890e00020a8c5a90001051e53c800082870eac00040b98172000209fc631000104de426800082631844000412f83ca0002093c2cd0001049627c8000823f1ac4000410f8f0a0002083c6af0001040e23e800081ff1c6400040fb8e5a0002078cded000103be0eb800081d7166400040e78a160002071c18f0001037608f800081b71d2400040d58aae0002069cabb0001033e23d8000802b005456e40cd8e1e0002065c9cf000103265a68000818f005442440c18fd6000205ec66f000102de11d8000815f090c00040878d82000203fc479000101e6334800080e7199c000406f89020002034c66b0001017e325800080bb19240004055868e0002027c6c3000100fe3888000806f11d400040298d92000200fc00108fa079a00ec00101da11f41a384cf01ae1cf200ac6550001002e02484ae801305240104005829207840f883350676026415c818705e5000602a87d7000200143fa40018006002c02780c7001207ec0008015010e01d421581f702a2140a00ac00b001200a4556804f018e0e444a880b701e600543cb85f514be133c06786f1003d005600089fd009e031c00584050c050006004804f018e3504005804f018e00540a4800912d600a455683590f46267c0fd80b7082e00dc4fe83d500f637941518aab051a133c224801d0f761bc43be800105e6171402f401d816e25ac004803713fa0f540148aad051a2aac20b801506b21e8c4cf804f018e1784274801d028500de005804f018e00540a48602802b00244b5804f018e35044cf8015010100a601b8008802b02dc2fa82090de61be403940098006013c06380090216002c00a895100de00a2017c149017a0cd2014c01512a2173446e804f018e0024085800b029202dc61089b5099e0ea4224851f019a116200ac37315ce0052010c07f032a01f403c816902da2e84057887c803b1ee43be4015800a013c06380090216002c0a4891b037200544b5833b084a01d412681c1077a076200ac8dd1236013c06380090216002c01080b707aa049c4f38097105e09441518029039a00741d480148053013c063800b02920cfc05b819105de0bcc4da801d04360a7403e8b1f01910086005804f018e00240a4802101020e4c09b82730f861eac20940218196002c02780c70012042c05b8021073a00a461081f5005e26dc15b86b30a0e0a444f4402f829209cc43887c30f560f72014c06912390086005804f018e00240a480c08013000c00480210bea013c063800b0052101446e895101ce10841f380d502e20ae40de81888013000c46e8021001601740e680090752053c20489e680130174005802f11ba073400280e704f60024021818d136a00fc288849f043e00f202ec02f009e031c00580b7099e007c46e80e7004217d405b804315fa26d2017c0210006237448d8797016e013c0638a5f0de2064402189b508c2003a010c04f018e002c014802f00420e4c02e8952804310144fe89510f5a008421084df100a112417087c6805f00a4017827b06e60802017c04f018e00bc1ce805d123900be12b89fc805302dc02780c712d600bc01485f507b608240bb818b0de21bcc37c8c2101a610240e28393034a013c0638177016e002c4f384cf0d2e0ea431d86a30e82208c393852f040d034e1af84170eee1e8c0058ae5012e094c07140c18c0627f2017c0b7005e17d410486f30df2037400180730b9900be02780c7012600ba039c35907a61e8c0058417012e20bc18080da805f01cc48e40218f5a1b6a00fc3a90e821d143938aff0cf9001600d802f000a13a400f4005805e0e4405b8005001600bc00180c1068207ec0e2879707ce267c01080d281b7080c07140d386ae1e5c1f381eb0016141c28185fd0856021c4b5841700f6025c57287d504061b6407140218df20082043c33b02e100be005802f000a02dc26783a9045e07ac161827b025e103431d86a30cb21984378845b0e82158c3938147042219fa017c00b010e0524085802f099e112421080a188b210ac066851e810f02dc002822f031a034c3cb843500160f9c0bb819903160694072805112ee0a2c12882fb005e0dcc06d896b010e17dc2f280a10c7634fc12a8d630de620342658bb308a102862f285f7016e08bc3db865f044218f44108262810f321404381c70141036e202842106ce05c406a81bd0db604e43ad8c12805f00bc00240d38016000c060c3bf13f902be3d7817481130e0418b836306c102162ea8c2480e70e744fe406b81f6040a02fc07d174100b6660802d19d5001600280ae803f002c0a4801e800b000c002848c803f061402f40058736002c01480030b9a188446e80050752007c16186cf0322141407281cd025e103428081bd13ce) (ReplayFast.packedGroup 6 0x8740318c85006500860da80148033049c00a40178016005401f808701961c2c3ff83cd045222dc4cf88dd12a227744b584170155002e01b8015010e02e401f8b3900d208340054015800627f400a801709d100563cb8019002e005446e89dd0752102452f89e70de212ec40c839902a9006600b80ec802b000c6e684e91b9a27f401388dd0032089c0f5810b01da0ea44ee862d15ce00544b583590f3a001c45b85030a3e160c25d85fd064e279c6768ab30a5a044c3ac8c3b0c6619dc33d8bc8802b021c00a8367004200940118ba08033188448d810b01da0ea40c881570a3e140400c81c2803f108400f4027810e01e2011c763019100862108367045603e43d78d8d0dc6137c048870300e100660b98019016e02bc26c4019800e05b40b984dd005208ac00c809509b2023c02b82a104f20d3c0b3401982da1ec426e80290456017c0fc836d01220d2c02d834f0791002e3ae87630ed60174192400780061234003848d1b9a27f40118021004e10d41f2800b0c42089c4da801913ba267c45b837311ba18b42ca80511802085409e8327021a040c3cb800d005e00e41438407084200d44b586ff06b21df2006c5f5001a102407085291016048a01cc00b0c4222dc00c802f050e09442c580351aba1bc40bb403585b20b74180809f0ee900be190885480430084246402b86f6076a010c02300b1007e0858149002a1c045618ba100fa03a4017801f0041009e1c8800a804b10841158164804727f43eb800b0032123433e89dd024a00d46ae802500fe17d405e810b004e00ac0118192806b27f43eb848d0cfa002c2a481250752032409781e8804b35741b3807f12d601a4378820880470ea433e81b110ae12ec042401f85ea00ac0b48108802b0d9c210822b0119002e00f809313fa00ec012803d12d6246c0058951082e123400a848d003e040c0ab81ad0f2e25443bb8023092a04dc393869917420d2401c8856802b007c274400b92a2105c1ea83570f2e1ddc00c89dd133e23743168787131204540888ae5012e0ebc1288035002a1654579832700161134401883b188e319a005c5950016144c31a403d804a00644ee848d003e040c0ab83a7007a26d40328ba1069200c41cc804b0bea03cc15889e709ae2062025c03d0456012a032c103024a1a642d287af0209012e00f810302ae06b44028023092a04dc34c8ba1069218a40188857029a0e640db81948047201426b8022807b007c09283a9025e03245d04025804a25ac268801913ba123400f81250206012c27480650bea00f41044065803e123427481fb12a225ac20b85c5003227743bb806513ce14b402c807b00ee09b415482ad1556031c08e811b1865016608180828097254420b891b091a00644ee899f003e237431689890f0e279c086811502221a5434b85010a7e160404b89b5008612243f3803515e6002c25880a90c690096268879700322774246801f024a040c1d384e9004a297c01ec6f101c500960fd81030f6208ac0c2816d032a00940a684f5036210ac02c403b891a00f4347801f069a00c45d08157007500f64a8848d009625ac20b827b007a1a544f38989042500f6246804b12d627f400f809d01160f9409f827b0736254420b89b5003227744cf88b7003e2374021803d13121e1c28889e7021a140429f8581105e099424482a504c2118c02384aa809727f404e808b003227743d8839b11ba028c3b0869513ce102402540a393fa027400f813f0d1e00644ee812503de051c1cd80bd11ba010c22d81d1001e061204ec34d003e1a3c4a8801913ba0ea40aa84e902ae237442b814f0bfa22b44f3401d80aa0072045c68f0107006409280cc8017118c00540798752133c02a8744803f007c6e6404b845609dc0b68422803b03040e882f48033000c000848d003a0e4400c401d933e007200cc01b009602e400c8693039e04941ce83930f2602ec19886d50c8e03540ad404b8032073c349801707fd006600f804b0a920dcc4fe85cd091a237404187d700f2089c00c8125020603b44da80510516094432686470e6a125426d81b080f30dcc2e6827b091a050c092810301ae01e407d408382fe123203cc0690d6e185c04e404b933e007400fc0070919007600d89fd003e1f5c0818125068207ec076804b003a01e4041849506621d7c06982470416194c06b87350a05020e0258341020614e40698247041601940a84079886a293200ec0ff0039012e07683410206049407d813101ba140c283806508561cd41bf8495013209c4329401f803e27f2011c1030362141c21580fc803f05fc3cb83e5003e086c45b895111ba029401189b50fae020c378807902ae1eec43c85c50a7617dc4f385611312163c0bd82990056183420e841f0146011c0be80bf0e3a012c16d4083936a040c10d80ad020606b4402812500d201bc08f8a4704fa0d340a384570d3210ac067809906fe05bc2838a750b06136c0bc808b13cd008e4a88357086a02944da87d7010601e40ab88790a76279c2b081190b1e2c8406c8022810726d4081821b010602b648d80d70032014430e873c8107040c092806900de042c07b811f148e09f40a3806b0d3210ac067808302d6064a052c7d701d9007e0bf879712a2237400f87d701ca041c4da83e5024a040c07d86f10f76029448d8019044e0144145823104a2))) (q (q (ReplayFast.packedGroup 5 0x138c12c84a08023001c2c7848b01ca01440f58055099e05040df81c7029612c428884e30e82128439380b48013001c000800b09221e2426d8539168e21bc314812d0a0204ac1cc8ba1002200240bc838908910046094860d0ab9001600388dd001626d431080510dba22dc0008435000a277431680430022089c0a08215005e0a3a008c00100aa133c0a48021003e109c2148459085601d41da82f30dd21892002c007001626d431080510dba267c45b84350022279c245858f000a089c0098141027a144c14581170aa5004e00382270b1e122c085805101b2004c4b5821d128a052c2588305109e138c28c401386ce03c4012400582160524010800501410046003810b001612443c484db0a7221e42ae8b47005a140c314812d00d614042158099073209bc009815706721cbc039873c801f000404083a7000e25441ab88dd03d6002c4da899f0002124400881bd0216039425489e7002a005c4ee8043001e0f7c0a08d350276077c3a984a5093a014c1bb8682802f136c0998578802b14041f0815702e9004600387970f6a25441ab88dd001626d44cf88b7002a039400c89e700222774021800f14be0c9c1dc81df08b6118c22e80eb00a61bdc20e87128023001c1a68001009e00c44a8800b0922005c26d801112d605e455581d5021a21bc2bc81bb0a0210cc0ab83131741006600380e503d6122c08c858f131208c4683856f0772077c20e804704ba14d41d040118002136c00885af06750046000834d0062002c29c84db0aba140c06d85071a8a183421580f5071611cc1608010802f0d34027800b02ba015407580ef148e10ac00e401584f60d343cb895106ae23740f5800b136a267c45b8001086a00541f2801913ba18b40218327004625ac20b8aab002e31441d782650222057c01587e3102e019c05382330a520b72011c00706ae10d40d984070676182c3c3869b013634d408a823c8033013c00c89e702321fcc1a680b103650086267819a803b001c037816100c20514260401989b614e46a2850702c6140402f80b702610056077842b009e0e6c0dc814908b2005200bc0070b9a0d5c46e899f116e04ec0a08111009a011c03680530fca0ddc1118bca802b0054005834d002d00261b380e6800300046e6400580aa0014068806b0011005e0ae804f00390056003834d0016052402a80eb02ba0bd403782ef00ea126403082a08017000c00a8391001500560038951001600541cd803f12361ffc0f1400b8016024c00a400b8016005c0ac8020802f002c2b2801706e614cc31089dd0c5a008400385eb0396164c4cf8015007e006438587ff079a25ac0708141008a) (ReplayFast.packedGroup 3 0x67c09080c3018a06043ac85e50c821b32006c00712a207ec1cd891b001a25ac14b8170801b379400340098012037c003895100161b74102831f16ca101c0d981e28013001c4a8839b00420a5c48d40058002020400388dd001626d4007862100a21b741b9899f116e000400280e5001227740218215027a0044193800c8023001c02880e503be04f410a85f501c20dcc0f580110fbe153c39482591c150026003800511ba039400589b50c4201442488009037a05042c1858f13ce04e43c48b668013001c00288dd01ca00043da800b136a188402886dd116e00244f3848b0b1e00441138141037e071c0a584b10516)) (q (ReplayFast.packedGroup 1 0x267c45b8435012627f43cb83e7001a0e6c48d8e0304b608141138c9906520c840e980410092279c0448b6509ae043420f81530c6e077434280d9100e) (ReplayFast.packedGroup 0 0xd8003000a0e440038001000a00244a8835703f604d40f5800b136a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h26 h58 h60 h63 h64 h90 h92 h110 h120 h122 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u154 := posOk (f:=f) (i:=154) ((endpointIff z 25 (by decide)).mpr h154)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3334 u211 211)
  have u136 := (R Z3393 u208 208)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3388,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z811,(R Z1549 u90 90),(R u63 Z2388 63)⟩,⟨⟨(R Z295 u69 69),Z3890,(R Z295 u69 69),(R Z295 u69 69)⟩,Z977,Z1758,(R Z2616 u179 179)⟩,⟨⟨Z481,Z3982,Z481,Z481⟩,(R u7 Z1141 7),(R u37 (R u7 Z1962 7) 37),(R Z2776 u56 56)⟩,⟨⟨(R Z675 u142 142),Z4074,(R Z675 u142 142),(R Z675 u142 142)⟩,(R (R Z1365 u28 28) u155 155),Z2222,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R u65 Z64 65),(R u65 Z64 65)⟩,Z868,Z1580,(R u64 Z2445 64)⟩,⟨⟨(R u7 Z337 7),Z3920,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1019,Z1827,Z2650⟩,⟨⟨Z515,Z4001,Z515,Z515⟩,Z1183,(R u120 Z2053 120),Z2798⟩,⟨⟨(R u7 Z713 7),(R Z4098 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u92 Z1440 92),Z2255,(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨Z141,Z3661,Z141,Z141⟩,Z903,(R u92 Z1637 92),(R u57 Z2499 57)⟩,⟨⟨(R u1 Z389 1),Z3941,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1064,Z1866,(R u120 Z2685 120)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4038,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1220,(R u121 Z2106 121),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z761,Z4118,Z761,Z761⟩,Z1494,Z2272,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨Z189,Z3767,Z189,Z189⟩,Z940,Z1726,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u26 Z450 26),Z3960,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1106,Z1905,(R u101 Z2732 101)⟩,⟨⟨(R Z625 u5 5),Z4056,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1250 57),(R (R Z2168 u110 110) u122 122),(R u121 Z2938 121)⟩,⟨⟨Z787,Z4140,Z787,Z787⟩,(R u26 Z1513 26),Z2335,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z833 u145 145),Z1554,(R u63 Z2401 63)⟩,⟨⟨(R u71 Z319 71),Z3898,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z992 u28 28) u148 148),Z1765,Z2626⟩,⟨⟨(R Z490 u90 90),Z3986,(R Z490 u90 90),(R Z490 u90 90)⟩,(R Z1151 u151 151),(R u101 (R u71 Z1988 71) 101),(R u120 Z2783 120)⟩,⟨⟨Z683,Z4080,Z683,Z683⟩,(R u92 Z1373 92),Z2227,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3525,(R u65 Z68 65),(R u65 Z68 65)⟩,Z876,Z1585,Z2466⟩,⟨⟨(R u7 Z343 7),Z3924,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1028,(R Z1839 u164 164),(R (R Z2668 u56 56) u60 60)⟩,⟨⟨Z531,Z4007,Z531,Z531⟩,Z1194,Z2059,(R u63 Z2824 63)⟩,⟨⟨(R u7 Z725 7),Z4104,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u92 (R Z1446 u90 90) 92),Z2259,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z157,Z3668,Z157,Z157⟩,(R Z912 u90 90),(R Z1656 u128 128),(R u121 Z2519 121)⟩,⟨⟨(R Z410 u137 137),Z3946,(R Z410 u137 137),(R Z410 u137 137)⟩,(R Z1073 u69 69),Z1870,Z2689⟩,⟨⟨(R u92 Z584 92),Z4042,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u120 Z1224 120),Z2122,(R u57 Z2920 57)⟩,⟨⟨Z770,Z4122,Z770,Z770⟩,Z1498,(R u37 Z2285 37),(R u64 (R u63 Z3215 63) 64)⟩⟩,⟨⟨⟨Z261,Z3794,Z261,Z261⟩,Z948,Z1732,Z2586⟩,⟨⟨(R u26 Z454 26),Z3965,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1120,(R u37 Z1911 37),(R u101 Z2742 101)⟩,⟨⟨Z631,Z4060,Z631,Z631⟩,(R u121 Z1276 121),Z2185,(R u121 Z2942 121)⟩,⟨⟨Z794,Z4145,Z794,Z794⟩,Z1520,Z2341,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3445,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z847 65),(R u63 Z1563 63),Z2415⟩,⟨⟨(R u71 Z327 71),Z3905,(R u71 Z327 71),(R u71 Z327 71)⟩,Z997,Z1791,Z2639⟩,⟨⟨Z496,Z3990,Z496,Z496⟩,(R u71 Z1167 71),Z2011,(R u120 Z2790 120)⟩,⟨⟨Z699,Z4088,Z699,Z699⟩,(R u92 Z1426 92),Z2234,(R u92 Z3098 92)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3632,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z880,(R Z1604 u127 127),(R Z2483 u110 110)⟩,⟨⟨(R u71 Z364 71),Z3928,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1041,(R Z1843 u164 164),Z2677⟩,⟨⟨Z541,Z4011,Z541,Z541⟩,(R Z1206 u56 56),(R u57 Z2074 57),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z740 71),Z4108,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1472 u157 157),Z2263,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z161,Z3701,Z161,Z161⟩,Z917,(R u37 (R u1 Z1678 1) 37),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z422 65),Z3950,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1080,(R u101 Z1891 101),Z2693⟩,⟨⟨(R u92 Z592 92),(R Z4047 u60 60),(R u92 Z592 92),(R u92 Z592 92)⟩,(R u120 Z1228 120),(R (R Z2141 u58 58) u170 170),(R u57 Z2924 57)⟩,⟨⟨Z775,Z4128,Z775,Z775⟩,(R u26 Z1505 26),(R u101 Z2313 101),(R u63 Z3226 63)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3817,(R Z271 u5 5),(R Z271 u5 5)⟩,Z956,Z1750,(R Z2592 u122 122)⟩,⟨⟨Z458,Z3971,Z458,Z458⟩,Z1125,(R Z1931 u166 166),Z2753⟩,⟨⟨Z641,Z4066,Z641,Z641⟩,(R Z1282 u90 90),(R Z2195 u171 171),Z2999⟩,⟨⟨Z798,Z4151,Z798,Z798⟩,Z1534,Z2346,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3469,(R u1 Z36 1),(R u1 Z36 1)⟩,Z859,(R u63 Z1568 63),(R Z2434 u127 127)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3910,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u92 Z1007 92),Z1817,Z2644⟩,⟨⟨Z503,Z3994,Z503,Z503⟩,(R u71 Z1174 71),(R Z2035 u56 56),(R u120 Z2794 120)⟩,⟨⟨(R Z704 u110 110),Z4092,(R Z704 u110 110),(R Z704 u110 110)⟩,(R u92 Z1430 92),Z2250,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3642,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z891,(R u64 Z1616 64),Z2488⟩,⟨⟨(R u71 Z368 71),(R Z3934 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1051,Z1849,Z2681⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4034,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1213,(R u121 Z2093 121),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z749 71),Z4114,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1482,Z2267,Z3178⟩⟩,⟨⟨⟨Z185,Z3753,Z185,Z185⟩,Z924,(R u101 (R u65 Z1704 65) 101),Z2547⟩,⟨⟨Z440,Z3954,Z440,Z440⟩,(R Z1098 u150 150),(R u101 Z1898 101),(R u37 Z2716 37)⟩,⟨⟨Z602,Z4052,Z602,Z602⟩,(R u57 (R u26 Z1242 26) 57),Z2158,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z780,Z4134,Z780,Z780⟩,Z1509,(R u101 Z2322 101),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨⟨Z290,Z3854,Z290,Z290⟩,Z969,Z1754,Z2604⟩,⟨⟨Z470,Z3975,Z470,Z470⟩,(R u7 Z1132 7),(R u101 Z1937 101),Z2770⟩,⟨⟨Z652,Z4070,Z652,Z652⟩,Z1361,Z2218,(R u57 Z3013 57)⟩,⟨⟨Z802,(R Z4159 u60 60),Z802,Z802⟩,Z1541,Z2351,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3390,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z823 1),(R Z1551 u90 90),(R u63 Z2392 63)⟩,⟨⟨(R Z296 u69 69),Z3895,(R Z296 u69 69),(R Z296 u69 69)⟩,Z980,Z1760,(R Z2618 u179 179)⟩,⟨⟨Z484,Z3983,Z484,Z484⟩,(R u7 Z1146 7),(R u37 (R u7 Z1971 7) 37),(R Z2777 u56 56)⟩,⟨⟨(R Z678 u142 142),(R Z4076 u60 60),(R Z678 u142 142),(R Z678 u142 142)⟩,(R (R Z1366 u28 28) u155 155),Z2223,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3519,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 Z869 26),Z1581,Z2450⟩,⟨⟨(R u7 Z339 7),Z3921,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1023,Z1832,Z2651⟩,⟨⟨Z519,Z4002,Z519,Z519⟩,Z1184,(R u120 Z2054 120),Z2799⟩,⟨⟨(R u7 Z716 7),Z4099,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u92 (R Z1441 u90 90) 92),Z2256,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨Z154,Z3663,Z154,Z154⟩,Z906,(R u92 Z1643 92),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z398 1),Z3943,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1067,Z1867,(R u120 Z2686 120)⟩,⟨⟨Z573,Z4039,Z573,Z573⟩,(R u120 Z1221 120),(R u121 Z2109 121),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z764,Z4119,Z764,Z764⟩,Z1495,Z2273,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨Z191,Z3769,Z191,Z191⟩,Z943,Z1727,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z451,Z3961,Z451,Z451⟩,Z1113,(R u37 Z1906 37),(R u101 Z2736 101)⟩,⟨⟨Z626,Z4057,Z626,Z626⟩,(R u57 Z1251 57),(R (R Z2169 u110 110) u122 122),(R u121 Z2939 121)⟩,⟨⟨Z788,Z4141,Z788,Z788⟩,(R u26 Z1517 26),Z2336,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3430,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z840 65),(R u63 Z1557 63),Z2404⟩,⟨⟨(R u71 Z320 71),Z3899,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z994 u28 28) u148 148),Z1773,Z2632⟩,⟨⟨(R Z492 u90 90),Z3987,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u71 Z1161 71),(R u101 (R u71 Z1997 71) 101),Z2784⟩,⟨⟨Z684,Z4085,Z684,Z684⟩,(R u92 Z1375 92),Z2228,(R Z3050 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R u65 Z69 65),(R u65 Z69 65)⟩,Z877,Z1590,Z2470⟩,⟨⟨(R Z360 u136 136),Z3925,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1030,(R Z1840 u164 164),(R u120 Z2674 120)⟩,⟨⟨Z535,Z4008,Z535,Z535⟩,Z1196,Z2064,(R Z2829 u56 56)⟩,⟨⟨(R Z728 u143 143),Z4105,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1447,Z2260,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z158,Z3670,Z158,Z158⟩,(R Z914 u90 90),(R u37 (R u1 Z1666 1) 37),(R u121 Z2523 121)⟩,⟨⟨(R u65 Z415 65),Z3947,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1074 u69 69),(R u37 (R Z1888 u5 5) 37),(R u120 Z2690 120)⟩,⟨⟨(R u92 Z586 92),Z4043,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1225,Z2128,(R u57 Z2921 57)⟩,⟨⟨Z771,Z4123,Z771,Z771⟩,Z1499,(R u37 Z2291 37),(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨⟨Z264,Z3795,Z264,Z264⟩,Z950,Z1734,(R Z2588 u122 122)⟩,⟨⟨Z455,Z3967,Z455,Z455⟩,Z1121,(R u37 Z1913 37),(R u101 Z2745 101)⟩,⟨⟨Z632,(R Z4062 u60 60),Z632,Z632⟩,(R u121 Z1277 121),(R Z2191 u171 171),(R u121 Z2943 121)⟩,⟨⟨Z795,Z4147,Z795,Z795⟩,Z1528,Z2342,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3446,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z849 65),Z1564,Z2421⟩,⟨⟨(R u71 Z328 71),Z3906,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u92 Z1001 92),Z1799,Z2641⟩,⟨⟨Z497,Z3991,Z497,Z497⟩,(R u71 Z1169 71),Z2022,(R u120 Z2791 120)⟩,⟨⟨(R Z700 u110 110),Z4089,(R Z700 u110 110),(R Z700 u110 110)⟩,(R u92 Z1427 92),Z2236,(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3633,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u26 Z881 26),(R Z1605 u127 127),(R (R Z2484 u110 110) u128 128)⟩,⟨⟨(R u71 Z365 71),Z3929,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1046 u5 5),(R Z1844 u164 164),(R u120 Z2678 120)⟩,⟨⟨Z544,Z4012,Z544,Z544⟩,Z1209,(R u57 Z2076 57),(R Z2858 u127 127)⟩,⟨⟨(R u71 Z742 71),Z4109,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1473 u157 157),Z2264,(R Z3155 u127 127)⟩⟩,⟨⟨⟨Z163,Z3706,Z163,Z163⟩,Z919,(R u101 (R u65 Z1692 65) 101),Z2537⟩,⟨⟨(R u65 Z424 65),Z3951,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1086,(R u101 Z1892 101),Z2700⟩,⟨⟨Z594,Z4048,Z594,Z594⟩,Z1229,(R (R Z2142 u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨Z776,Z4129,Z776,Z776⟩,(R u26 Z1506 26),(R u101 Z2316 101),(R u63 Z3231 63)⟩⟩,⟨⟨⟨Z284,Z3820,Z284,Z284⟩,Z958,Z1751,(R Z2593 u122 122)⟩,⟨⟨(R u26 Z459 26),Z3972,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1126,(R u101 Z1932 101),Z2758⟩,⟨⟨Z644,Z4067,Z644,Z644⟩,Z1341,Z2198,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z799,Z4153,Z799,Z799⟩,Z1535,Z2347,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3472,(R u1 Z39 1),(R u1 Z39 1)⟩,Z864,(R u63 Z1569 63),Z2435⟩,⟨⟨Z334,Z3914,Z334,Z334⟩,(R u92 Z1010 92),Z1818,Z2645⟩,⟨⟨Z509,(R Z3996 u60 60),Z509,Z509⟩,(R u71 Z1175 71),Z2048,(R u120 Z2795 120)⟩,⟨⟨Z705,Z4093,Z705,Z705⟩,(R u92 Z1437 92),Z2251,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3644,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z894,(R u64 Z1626 64),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z369 71),Z3936,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1054,Z1855,Z2682⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4035,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R u120 Z1215 120),(R u121 Z2096 121),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u71 Z751 71),Z4115,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1485,Z2268,(R (R Z3183 u58 58) u190 190)⟩⟩,⟨⟨⟨Z186,Z3754,Z186,Z186⟩,Z926,Z1712,Z2553⟩,⟨⟨(R u26 Z443 26),Z3955,(R u26 Z443 26),(R u26 Z443 26)⟩,(R Z1101 u150 150),(R u101 Z1899 101),(R u37 Z2719 37)⟩,⟨⟨Z605,Z4053,Z605,Z605⟩,(R u57 (R u26 Z1244 26) 57),(R (R Z2164 u110 110) u122 122),(R u121 Z2935 121)⟩,⟨⟨Z782,Z4135,Z782,Z782⟩,Z1510,(R Z2325 u110 110),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨⟨Z291,Z3866,Z291,Z291⟩,Z970,Z1755,Z2610⟩,⟨⟨Z473,(R Z3977 u60 60),Z473,Z473⟩,(R u7 Z1135 7),(R u101 Z1938 101),Z2771⟩,⟨⟨Z665,Z4071,Z665,Z665⟩,(R (R Z1362 u28 28) u155 155),Z2219,(R u57 Z3014 57)⟩,⟨⟨Z803,Z4160,Z803,Z803⟩,Z1542,Z2353,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z827 1),(R Z1552 u90 90),(R u63 Z2394 63)⟩,⟨⟨(R Z298 u69 69),Z3896,(R Z298 u69 69),(R Z298 u69 69)⟩,Z989,Z1761,(R Z2619 u179 179)⟩,⟨⟨(R Z487 u90 90),Z3984,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1973 7) 37),(R u120 Z2780 120)⟩,⟨⟨Z679,Z4077,Z679,Z679⟩,(R u92 Z1369 92),Z2224,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z873 26),Z1582,(R u64 Z2451 64)⟩,⟨⟨(R u7 Z340 7),Z3922,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1025,Z1834,Z2657⟩,⟨⟨Z526,Z4004,Z526,Z526⟩,Z1187,(R u120 Z2056 120),Z2804⟩,⟨⟨(R u7 Z722 7),Z4100,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u92 (R Z1443 u90 90) 92),Z2257,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z155,Z3665,Z155,Z155⟩,Z909,(R u92 Z1644 92),Z2511⟩,⟨⟨(R u1 Z402 1),Z3944,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1070 u69 69),Z1868,Z2687⟩,⟨⟨(R u92 Z575 92),Z4040,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1222,Z2117,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z765,Z4120,Z765,Z765⟩,Z1496,Z2276,(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨⟨Z247,Z3771,Z247,Z247⟩,Z944,Z1728,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u26 Z452 26),Z3963,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1114,(R u37 Z1908 37),(R u101 Z2738 101)⟩,⟨⟨Z628,Z4058,Z628,Z628⟩,(R u57 Z1253 57),Z2170,(R u121 Z2940 121)⟩,⟨⟨Z790,Z4142,Z790,Z790⟩,(R u26 Z1518 26),Z2339,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3441,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z843 65),(R u63 Z1560 63),Z2409⟩,⟨⟨(R u71 Z321 71),Z3900,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z995 u28 28) u148 148),Z1787,Z2633⟩,⟨⟨Z493,Z3988,Z493,Z493⟩,(R u71 Z1163 71),(R u101 (R u71 Z1999 71) 101),Z2786⟩,⟨⟨Z690,Z4086,Z690,Z690⟩,Z1393,Z2230,(R u92 Z3087 92)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3550,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u26 Z878 26),Z1591,Z2479⟩,⟨⟨(R u71 Z361 71),Z3926,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1032,(R Z1841 u164 164),Z2675⟩,⟨⟨Z538,Z4009,Z538,Z538⟩,Z1199,(R u57 Z2067 57),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z736 71),Z4106,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1469 u157 157),Z2261,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z159,Z3689,Z159,Z159⟩,(R Z915 u90 90),(R u37 (R u1 Z1672 1) 37),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z418 65),Z3948,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1075 u69 69),(R u101 Z1889 101),(R u120 Z2691 120)⟩,⟨⟨(R u92 Z588 92),Z4044,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u120 Z1226 120),(R (R Z2138 u58 58) u170 170),(R u57 Z2922 57)⟩,⟨⟨Z772,(R Z4126 u60 60),Z772,Z772⟩,Z1500,(R u37 Z2294 37),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨⟨Z267,Z3813,Z267,Z267⟩,Z952,Z1735,(R Z2589 u122 122)⟩,⟨⟨(R u26 Z456 26),Z3968,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1123,(R u37 Z1914 37),(R u101 Z2746 101)⟩,⟨⟨Z635,Z4063,Z635,Z635⟩,(R u121 Z1279 121),(R Z2193 u171 171),(R u121 Z2944 121)⟩,⟨⟨Z796,Z4148,Z796,Z796⟩,Z1529,Z2344,Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3447,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z851 65),Z1565,(R Z2432 u127 127)⟩,⟨⟨(R u71 Z330 71),Z3908,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u92 Z1004 92),Z1813,Z2642⟩,⟨⟨Z499,Z3992,Z499,Z499⟩,(R u71 Z1171 71),Z2026,(R u120 Z2792 120)⟩,⟨⟨(R Z701 u110 110),Z4090,(R Z701 u110 110),(R Z701 u110 110)⟩,(R u92 Z1428 92),Z2238,Z3105⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3635,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u26 Z882 26),Z1606,(R (R Z2485 u110 110) u128 128)⟩,⟨⟨(R u71 Z366 71),Z3930,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1049 u5 5),Z1845,(R u120 Z2679 120)⟩,⟨⟨Z546,(R Z4014 u60 60),Z546,Z546⟩,Z1210,(R u57 Z2080 57),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z745 71),(R Z4111 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1475,Z2265,Z3158⟩⟩,⟨⟨⟨Z164,Z3746,Z164,Z164⟩,Z921,(R u101 (R u65 Z1698 65) 101),Z2541⟩,⟨⟨(R u65 Z427 65),Z3952,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1092,(R u101 Z1895 101),(R u37 Z2703 37)⟩,⟨⟨Z599,Z4050,Z599,Z599⟩,Z1235,(R (R Z2143 u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨Z777,Z4132,Z777,Z777⟩,(R u26 Z1507 26),(R u101 Z2317 101),(R (R u63 Z3237 63) u191 191)⟩⟩,⟨⟨⟨Z287,Z3823,Z287,Z287⟩,Z961,Z1752,Z2594⟩,⟨⟨(R u26 Z460 26),Z3973,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1128,(R u101 Z1934 101),Z2760⟩,⟨⟨(R Z647 u69 69),Z4068,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1353,Z2201,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z800,(R Z4155 u60 60),Z800,Z800⟩,Z1536,Z2348,Z3372⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3500,(R Z61 u130 130),(R Z61 u130 130)⟩,Z865,(R u63 Z1571 63),(R u64 Z2438 64)⟩,⟨⟨(R u7 Z335 7),Z3915,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u92 Z1011 92),Z1822,Z2646⟩,⟨⟨Z512,Z3997,Z512,Z512⟩,Z1177,(R u120 Z2049 120),Z2796⟩,⟨⟨(R u7 Z707 7),Z4094,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u92 Z1438 92),Z2252,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3645,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z897,(R (R Z1627 u28 28) u160 160),(R u57 Z2493 57)⟩,⟨⟨Z386,Z3939,Z386,Z386⟩,Z1058,Z1856,Z2683⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4036,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R u120 Z1217 120),(R u121 Z2100 121),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z758,Z4116,Z758,Z758⟩,Z1487,Z2269,Z3193⟩⟩,⟨⟨⟨Z187,Z3756,Z187,Z187⟩,Z932,Z1723,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z444,(R Z3957 u60 60),Z444,Z444⟩,(R Z1102 u150 150),(R u101 Z1901 101),(R Z2722 u181 181)⟩,⟨⟨Z609,Z4054,Z609,Z609⟩,(R u57 (R u26 Z1245 26) 57),(R (R Z2166 u110 110) u122 122),(R u121 Z2936 121)⟩,⟨⟨Z783,(R Z4137 u60 60),Z783,Z783⟩,(R u26 Z1511 26),Z2330,(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩⟩,⟨⟨⟨Z293,Z3868,Z293,Z293⟩,Z974,Z1756,Z2613⟩,⟨⟨Z477,Z3978,Z477,Z477⟩,(R u7 Z1137 7),(R u101 Z1941 101),Z2772⟩,⟨⟨Z667,Z4072,Z667,Z667⟩,(R (R Z1363 u28 28) u155 155),Z2220,(R u57 Z3015 57)⟩,⟨⟨Z804,(R Z4165 u60 60),Z804,Z804⟩,Z1546,Z2382,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3425,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z830 1),Z1553,Z2395⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3897,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z991 u28 28) u148 148),Z1763,(R Z2620 u179 179)⟩,⟨⟨(R Z489 u90 90),Z3985,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u7 Z1149 7),(R u37 (R u7 Z1974 7) 37),(R u120 Z2781 120)⟩,⟨⟨Z680,Z4079,Z680,Z680⟩,(R u92 Z1372 92),Z2225,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u26 Z875 26),Z1584,(R Z2457 u176 176)⟩,⟨⟨(R u7 Z342 7),Z3923,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1027,Z1838,Z2663⟩,⟨⟨Z529,Z4005,Z529,Z529⟩,Z1193,(R u120 Z2057 120),Z2806⟩,⟨⟨(R u7 Z723 7),Z4103,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u92 (R Z1444 u90 90) 92),Z2258,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z156,Z3666,Z156,Z156⟩,(R Z911 u90 90),Z1646,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z405 1),Z3945,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1072 u69 69),Z1869,Z2688⟩,⟨⟨Z583,Z4041,Z583,Z583⟩,(R u120 Z1223 120),Z2119,(R u57 Z2919 57)⟩,⟨⟨Z769,Z4121,Z769,Z769⟩,Z1497,(R u37 Z2278 37),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨Z259,Z3793,Z259,Z259⟩,Z947,Z1729,Z2583⟩,⟨⟨Z453,Z3964,Z453,Z453⟩,Z1119,(R u37 Z1910 37),(R u101 Z2740 101)⟩,⟨⟨Z629,Z4059,Z629,Z629⟩,(R u121 Z1274 121),Z2183,(R u121 Z2941 121)⟩,⟨⟨Z791,(R Z4144 u60 60),Z791,Z791⟩,(R u26 Z1519 26),Z2340,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3443,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z845 65),(R u63 Z1562 63),Z2412⟩,⟨⟨(R u71 Z322 71),Z3902,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z996 u28 28) u148 148),Z1788,Z2637⟩,⟨⟨Z494,Z3989,Z494,Z494⟩,(R u71 Z1165 71),(R u101 (R u71 Z2000 71) 101),Z2788⟩,⟨⟨Z695,Z4087,Z695,Z695⟩,(R u92 Z1425 92),Z2232,(R u92 Z3088 92)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u26 Z879 26),(R Z1603 u127 127),(R (R Z2482 u110 110) u128 128)⟩,⟨⟨(R u71 Z363 71),Z3927,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1034,(R Z1842 u164 164),Z2676⟩,⟨⟨Z540,Z4010,Z540,Z540⟩,(R Z1205 u56 56),(R u57 Z2070 57),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z739 71),Z4107,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1470 u157 157),Z2262,(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z160,Z3696,Z160,Z160⟩,(R Z916 u90 90),(R u37 (R u1 Z1677 1) 37),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z421 65),Z3949,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1076,(R u101 Z1890 101),(R u120 Z2692 120)⟩,⟨⟨(R u92 Z589 92),Z4045,(R u92 Z589 92),(R u92 Z589 92)⟩,(R u120 Z1227 120),(R (R Z2140 u58 58) u170 170),(R u57 Z2923 57)⟩,⟨⟨Z773,(R Z4127 u60 60),Z773,Z773⟩,(R u26 Z1501 26),(R Z2299 u173 173),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3816,(R Z269 u5 5),(R Z269 u5 5)⟩,Z954,Z1749,(R Z2591 u122 122)⟩,⟨⟨(R u26 Z457 26),Z3970,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1124,(R u37 Z1915 37),Z2748⟩,⟨⟨Z638,Z4065,Z638,Z638⟩,(R u121 Z1280 121),(R Z2194 u171 171),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z797,(R Z4150 u60 60),Z797,Z797⟩,Z1530,Z2345,Z3328⟩⟩⟩,⟨⟨⟨⟨Z35,Z3449,Z35,Z35⟩,(R u65 Z856 65),(R u63 Z1566 63),(R Z2433 u127 127)⟩,⟨⟨(R u71 Z332 71),Z3909,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u92 Z1005 92),Z1814,Z2643⟩,⟨⟨Z500,Z3993,Z500,Z500⟩,(R u71 Z1172 71),Z2029,(R u120 Z2793 120)⟩,⟨⟨(R Z702 u110 110),Z4091,(R Z702 u110 110),(R Z702 u110 110)⟩,(R u92 Z1429 92),Z2241,(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3641,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u26 Z884 26),(R u64 Z1615 64),(R (R Z2487 u110 110) u128 128)⟩,⟨⟨(R u71 Z367 71),(R Z3933 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1050,Z1846,(R u120 Z2680 120)⟩,⟨⟨Z551,Z4015,Z551,Z551⟩,(R u120 Z1212 120),Z2086,(R u120 Z2889 120)⟩,⟨⟨(R u71 Z746 71),Z4112,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1478,Z2266,(R u64 Z3172 64)⟩⟩,⟨⟨⟨Z183,Z3749,Z183,Z183⟩,Z922,(R u101 (R u65 Z1703 65) 101),Z2544⟩,⟨⟨Z436,Z3953,Z436,Z436⟩,(R Z1097 u150 150),(R u101 Z1896 101),(R u37 Z2710 37)⟩,⟨⟨Z600,Z4051,Z600,Z600⟩,(R u57 (R u26 Z1239 26) 57),Z2145,(R u57 Z2928 57)⟩,⟨⟨Z779,Z4133,Z779,Z779⟩,Z1508,(R u101 Z2320 101),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨⟨Z288,Z3825,Z288,Z288⟩,Z964,Z1753,Z2597⟩,⟨⟨Z467,Z3974,Z467,Z467⟩,Z1129,(R u101 Z1935 101),Z2762⟩,⟨⟨(R Z651 u69 69),Z4069,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1358,Z2217,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z801,Z4156,Z801,Z801⟩,Z1540,Z2349,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3501,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z866 26),(R u63 Z1572 63),Z2439⟩,⟨⟨(R u7 Z336 7),Z3916,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u92 Z1013 92),Z1825,Z2647⟩,⟨⟨Z514,Z4000,Z514,Z514⟩,Z1182,(R u120 Z2051 120),Z2797⟩,⟨⟨(R u7 Z710 7),(R Z4097 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u92 Z1439 92),Z2254,(R u63 (R u57 Z3116 57) 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3651,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z902,(R u92 Z1633 92),(R u57 Z2497 57)⟩,⟨⟨Z387,Z3940,Z387,Z387⟩,Z1060,Z1865,(R u120 Z2684 120)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4037,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1219,(R u121 Z2102 121),(R u120 Z2908 120)⟩,⟨⟨Z759,Z4117,Z759,Z759⟩,Z1493,Z2271,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨Z188,Z3757,Z188,Z188⟩,Z935,Z1724,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z447,Z3958,Z447,Z447⟩,Z1105,(R u101 (R Z1904 u69 69) 101),(R u101 Z2729 101)⟩,⟨⟨(R Z621 u5 5),Z4055,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1248 57),(R Z2167 u122 122),(R u121 Z2937 121)⟩,⟨⟨Z785,Z4138,Z785,Z785⟩,(R u26 Z1512 26),Z2333,Z3318⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3888,(R Z294 u69 69),(R Z294 u69 69)⟩,Z976,Z1757,(R Z2615 u179 179)⟩,⟨⟨Z479,Z3980,Z479,Z479⟩,(R u7 Z1139 7),(R Z1957 u110 110),Z2773⟩,⟨⟨(R Z673 u142 142),Z4073,(R Z673 u142 142),(R Z673 u142 142)⟩,(R (R Z1364 u28 28) u155 155),Z2221,(R u121 Z3027 121)⟩,⟨Z805,(R Z1547 u90 90),(R u63 Z2385 63),Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
