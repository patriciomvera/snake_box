import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2472846 : Store4 := (node (node (node (node (node (lf 155653) (lf 4228259887) (lf 977398781112287384) (lf 1148555360443678910)) (node (lf 927837191354318982) (lf 101717107875993) (lf 1013431976714764448) (lf 3162443)) (node (lf 4228128799) (lf 55531042054213) (lf 128108474212521) (lf 139648446742556)) (node (lf 125905692565637) (lf 909391) (lf 679987) (lf 14228676692))) (node (node (lf 1122437) (lf 11215908654132681342992) (lf 6510321749) (lf 3211535)) (node (lf 5570224147) (lf 532509) (lf 57731139264549) (lf 3178861)) (node (lf 18143888220177) (lf 8412670172895966150788) (lf 7315693645) (lf 117659287601196)) (node (lf 100617059377319) (lf 123709085524113) (lf 1728691) (lf 126458199326806))) (node (node (lf 1122313) (lf 12953460881) (lf 69825498701911) (lf 3260709)) (node (lf 47832447000599) (lf 96111964126363120197550110) (lf 61029942616135) (lf 12214919222)) (node (lf 106113677861009) (lf 468414498119122952) (lf 13503584176538449985582) (lf 12214288438)) (node (lf 97318121824421) (lf 14430134419) (lf 17114783959) (lf 97318121824421))) (node (node (lf 110512261177481) (lf 34638307581975) (lf 9371954918370892693662) (lf 3309885)) (node (lf 1677901832) (lf 106115624272048) (lf 57731273498665) (lf 100065759117336)) (node (lf 55528894275619) (lf 1053962173398220994) (lf 15638077617) (lf 14362001466)) (node (lf 96218878664867) (lf 8191327264458147414166) (lf 1007709) (lf 96218878664867)))) (node (node (node (lf 1106053) (lf 7449468967) (lf 4501428942933745877018) (lf 3162371)) (node (lf 5435957257) (lf 4228341803) (lf 1859683) (lf 3293515)) (node (lf 4228112407) (lf 55531042021381) (lf 7449960547) (lf 105564391079976)) (node (lf 30239321546787) (lf 1958095) (lf 2007267) (lf 17047249022))) (node (node (lf 13221601413) (lf 106114751783081) (lf 6241820701) (lf 3326223)) (node (lf 14295441555) (lf 11658630516849915559964) (lf 486445941139456068) (lf 3309935)) (node (lf 53328528744465) (lf 98531217785703672605851654) (lf 15906726061) (lf 12885426228)) (node (lf 127005875298467) (lf 1728595) (lf 2023543) (lf 139653278580836))) (node (node (lf 22541666230281) (lf 3557187603) (lf 69825364418591) (lf 3309863)) (node (lf 84023517546408279781031942) (lf 140200686117047) (lf 4353927054535982596134) (lf 1597575)) (node (lf 2617548835) (lf 119311039013063) (lf 17114718439) (lf 13893025846)) (node (lf 128104984289445) (lf 5704925252) (lf 16577650871) (lf 128104984289445))) (node (node (lf 9887797121271134789636) (lf 531454995955236886) (lf 53332690051105) (lf 3277119)) (node (lf 14564139161) (lf 106115221553312) (lf 7047258185) (lf 13087473688)) (node (lf 29139809902597) (lf 7315497029) (lf 130857723101360) (lf 17046683706)) (node (lf 3288703013) (lf 9076798001593970114710) (lf 69827243663423) (lf 3288703013)))) (node (node (node (lf 1335431) (lf 16040452267) (lf 16846151899) (lf 3252619)) (node (lf 2951695242168969035784) (lf 532539) (lf 7181492323) (lf 3342673)) (node (lf 12819095707) (lf 117111747322053) (lf 16040960235) (lf 116559507521576)) (node (lf 56628540153895) (lf 53331750363153) (lf 2023651) (lf 126457259802696))) (node (node (lf 73735) (lf 97318390276241) (lf 123709890928845) (lf 3326231)) (node (lf 14295441541) (lf 69823350956087) (lf 486445941139210276) (lf 3219847)) (node (lf 123705863954589) (lf 8486430125394151096454) (lf 15906480301) (lf 647220)) (node (lf 8486322024707295297670) (lf 6107619411) (lf 974903) (lf 8486322024707295297670))) (node (node (lf 79790579942186610048679940) (lf 12282388643) (lf 140202833862875) (lf 3178801)) (node (lf 118209782161559) (lf 140200551833759) (lf 9076870068535266394278) (lf 14228185172)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 140203773452463) (lf 139650191573046)) (node (lf 8560118009301034123428) (lf 1761367) (lf 1007675) (lf 8560118009301034123428))) (node (node (lf 918820095555379332) (lf 7010591510958326464662) (lf 53332622835744) (lf 3195205)) (node (lf 119857371898002) (lf 811075) (lf 15638257893) (lf 10469408796)) (node (lf 55528894275589) (lf 15906513101) (lf 974947) (lf 116561118134336)) (node (lf 792728653582860428) (lf 123709622509769) (lf 572024230804963390) (lf 792728653582860428)))) (node (node (node (lf 873787397950718084) (lf 1450033) (lf 1810525) (lf 3178761)) (node (lf 14027202705) (lf 483357) (lf 15369789603) (lf 3211615)) (node (lf 8191210140627843104918) (lf 125907571875973) (lf 9224444023324234498218) (lf 11543199788)) (node (lf 88859811084653856798556166) (lf 15101206733) (lf 2056403) (lf 125358553464916))) (node (node (lf 1122439) (lf 11879686289) (lf 1826911) (lf 3178785)) (node (lf 30238247673875) (lf 69823216705583) (lf 8707908163813707907236) (lf 11275395112)) (node (lf 123705863938201) (lf 40136939708425) (lf 69826438324327) (lf 15033172020)) (node (lf 468400752277372964) (lf 14430150867) (lf 7986798679) (lf 468400752277372964))) (node (node (lf 110511187370117) (lf 3557179428) (lf 140202833862815) (lf 3178813)) (node (lf 7895918115861830975622) (lf 4362592289) (lf 9076870067985174806694) (lf 17046757502)) (node (lf 1351717) (lf 1794253) (lf 16040960177) (lf 13422362682)) (node (lf 8560118009301034107016) (lf 531476438915366934) (lf 8255266875) (lf 8560118009301034107016))) (node (node (lf 9961593105864873607174) (lf 9076653869361651826838) (lf 123710025212065) (lf 3211591)) (node (lf 14832345229) (lf 1859779) (lf 15638257833) (lf 109961632350236)) (node (lf 125905692565667) (lf 14832738445) (lf 1007699) (lf 139650862661696)) (node (lf 1062944631225090188) (lf 123709622493337) (lf 140204578693311) (lf 1062944631225090188))))) (node (node (node (node (lf 286725) (lf 7449485359) (lf 1008925627905540248) (lf 1148555360443547838)) (node (lf 1187857) (lf 106115288604825) (lf 1013431976714698912) (lf 3195211)) (node (lf 6375612447) (lf 46734143692805) (lf 15638012073) (lf 11274715176)) (node (lf 774711505958748292) (lf 1712335) (lf 549504032302579762) (lf 14362001475))) (node (node (lf 11074084997) (lf 97318524526761) (lf 6510321741) (lf 3244303)) (node (lf 1269907) (lf 434221) (lf 59930162520133) (lf 3211631)) (node (lf 53328528777241) (lf 1630279) (lf 7315693613) (lf 139649520484396)) (node (lf 127005338443943) (lf 14027399313) (lf 9224480056518695862450) (lf 139652339056726))) (node (node (lf 22541666164741) (lf 3691421747) (lf 53332690001951) (lf 3326245)) (node (lf 47832446984211) (lf 96114251527134608856825886) (lf 61029808365639) (lf 475143)) (node (lf 123705863905425) (lf 468418346611163144) (lf 16040943847) (lf 12214362166)) (node (lf 92919941079177) (lf 1744981) (lf 17114783927) (lf 92919941079177))) (node (node (lf 110512261243017) (lf 279253416822489110) (lf 9371950412022486253726) (lf 3326269)) (node (lf 17593863946248) (lf 106115624272032) (lf 7047274569) (lf 10201022488)) (node (lf 29140078370853) (lf 5436448837) (lf 130857723298000) (lf 15033172026)) (node (lf 129204227498147) (lf 9076798002144061571222) (lf 893021) (lf 129204227498147)))) (node (node (node (lf 1335429) (lf 7449600047) (lf 14967087323) (lf 3187075)) (node (lf 3288604689) (lf 4501284809600976371738) (lf 6913040483) (lf 3342667)) (node (lf 6375596055) (lf 97926090784102505085681668) (lf 8255299691) (lf 13087604776)) (node (lf 56627600613411) (lf 1712209) (lf 2007251) (lf 116561655005256))) (node (node (lf 1351813) (lf 11879702697) (lf 123709890978005) (lf 3211543)) (node (lf 14295474323) (lf 1564735) (lf 486445941139456036) (lf 3342703)) (node (lf 87045020344130017658339344) (lf 98531217821735768159698950) (lf 130307900350637) (lf 548916)) (node (lf 127005875364007) (lf 5839167571) (lf 1040503) (lf 127005875364007))) (node (node (lf 40133852274697) (lf 3959873587) (lf 105784551419033653416149022) (lf 3326247)) (node (lf 100615582834835) (lf 140200686117039) (lf 4353900032388126785574) (lf 13422878792)) (node (lf 3422855203) (lf 114912455614601) (lf 16040911023) (lf 116560447045686)) (node (lf 101716168319113) (lf 6174711876) (lf 1040507) (lf 101716168319113))) (node (node (lf 95118293082253) (lf 531458844581478422) (lf 53332689952801) (lf 3326271)) (node (lf 7969822190145161576584) (lf 565315) (lf 7047258153) (lf 139648178307096)) (node (lf 55528894308389) (lf 3984911095072614285324) (lf 130857454665904) (lf 13087801408)) (node (lf 3288702989) (lf 123709622509781) (lf 69826438225983) (lf 3288702989)))) (node (node (node (lf 1335443) (lf 12819226791) (lf 14967070875) (lf 3285391)) (node (lf 11879456905) (lf 3959857181) (lf 6913024035) (lf 3227987)) (node (lf 14966579355) (lf 125907840344261) (lf 16846266603) (lf 117659019165736)) (node (lf 56628540137507) (lf 12396576851988690042896) (lf 2023635) (lf 139651399532616))) (node (node (lf 188423) (lf 11879686313) (lf 123709890928797) (lf 3195163)) (node (lf 14295474309) (lf 34638576148527) (lf 134705812644005) (lf 10201653272)) (node (lf 106113677910169) (lf 8486466157489704943750) (lf 130307497500845) (lf 1695796)) (node (lf 1384489) (lf 5839151123) (lf 8523800679) (lf 1384489))) (node (node (lf 79791760605864921497911300) (lf 12282388627) (lf 123710025195679) (lf 3211569)) (node (lf 118209782145171) (lf 1144019320927797406) (lf 8781695141208057757862) (lf 14362402902)) (node (lf 11476967587) (lf 8560262138234951729288) (lf 9372022478413690945710) (lf 12885426234)) (node (lf 8560081976655523119240) (lf 47834326425623) (lf 8523833451) (lf 8560081976655523119240))) (node (node (lf 918828892453707908) (lf 9076653869361651925158) (lf 53332488618016) (lf 3227973)) (node (lf 1286173) (lf 1614019) (lf 128108608659657) (lf 10469457948)) (node (lf 88253503491431971867082756) (lf 15906480325) (lf 974931) (lf 117660629778496)) (node (lf 1062946280693907620) (lf 123709622509721) (lf 572024230268092478) (lf 1062946280693907620)))) (node (node (node (lf 2483101701) (lf 26941189365801) (lf 53332555817045) (lf 3326217)) (node (lf 7674638256168252833928) (lf 4362510381) (lf 15772475619) (lf 3244383)) (node (lf 1318945) (lf 125908377247941) (lf 1941613) (lf 105564659515436)) (node (lf 88859811120685952352403462) (lf 123709085556881) (lf 2056371) (lf 126458065109076))) (node (node (lf 1237127) (lf 106114751733905) (lf 53332690034775) (lf 3293473)) (node (lf 47830433718291) (lf 69823216705567) (lf 9003056068993060733092) (lf 425991)) (node (lf 106113677893777) (lf 44535120453641) (lf 69826438324271) (lf 15301640244)) (node (lf 468396903785332744) (lf 14698586323) (lf 7986798647) (lf 468396903785332744))) (node (node (lf 110512261111941) (lf 1499191) (lf 140202699612375) (lf 3195197)) (node (lf 1253401) (lf 35738356162593) (lf 1908841) (lf 85772107743256)) (node (lf 24741763391523) (lf 1925325) (lf 16040927441) (lf 647226)) (node (lf 1400875) (lf 531472590289027094) (lf 17114816747) (lf 1400875))) (node (node (lf 1302673) (lf 9076653868811560468630) (lf 123710025179297) (lf 3227975)) (node (lf 990879889489084556) (lf 1613893) (lf 128108608430249) (lf 116558702215196)) (node (lf 95119098552453) (lf 663631) (lf 1007667) (lf 13422362691)) (node (lf 1062946280693858444) (lf 119311307448473) (lf 140204310257855) (lf 1062946280693858444))))) (node (node (node (node (lf 286739) (lf 4228243499) (lf 1008925627771322520) (lf 1148555359906676926)) (node (lf 2214731785) (lf 101717040758936) (lf 1013431976446263456) (lf 3244363)) (node (lf 2080595991) (lf 55530236715013) (lf 1049465172316979368) (lf 100066832859176)) (node (lf 1026913085091496068) (lf 1695943) (lf 2023669) (lf 14362894422))) (node (node (lf 13221568645) (lf 106114751783085) (lf 6510321693) (lf 3260687)) (node (lf 12013723795) (lf 434205) (lf 59930430971941) (lf 3244399)) (node (lf 53328528777233) (lf 56630687899719) (lf 13429720636300764741676) (lf 12214255668)) (node (lf 127005875314855) (lf 15101206673) (lf 16443547861) (lf 125359358771296))) (node (node (lf 40133852209157) (lf 3959857203) (lf 69825498701855) (lf 3211559)) (node (lf 47832447049751) (lf 106115691372719) (lf 61029808136231) (lf 1105978)) (node (lf 123708011454617) (lf 468418346611146760) (lf 17114718443) (lf 13087719478)) (node (lf 128104447402149) (lf 50583239802948) (lf 16577781975) (lf 128104447402149))) (node (node (lf 6198790635083801870468) (lf 531458844581576742) (lf 1843297) (lf 3162431)) (node (lf 2147688456) (lf 106115624206496) (lf 7047274537) (lf 105563317338136)) (node (lf 24741763391493) (lf 6241787981) (lf 130857723297968) (lf 15301640250)) (node (lf 128654538793122) (lf 9076770979996205891734) (lf 8188166236) (lf 128654538793122)))) (node (node (node (lf 1597573) (lf 11745452199) (lf 16846135515) (lf 3195139)) (node (lf 5436088337) (lf 4362559541) (lf 7181475939) (lf 3178833)) (node (lf 6375858207) (lf 97926681079912863791333380) (lf 7449960491) (lf 109962437656616)) (node (lf 30239724216359) (lf 53331750395977) (lf 2007219) (lf 117661166649416))) (node (node (lf 1613957) (lf 12953460911) (lf 123709890977949) (lf 3227927)) (node (lf 10537345157) (lf 35738356244535) (lf 468429893160960036) (lf 3252619)) (node (lf 87046201075363972919820304) (lf 127008023060679) (lf 15906676941) (lf 1597492)) (node (lf 6715398561535624495238) (lf 6107603027) (lf 974951) (lf 6715398561535624495238))) (node (node (lf 40134926016521) (lf 3691405347) (lf 105785658223678075989245982) (lf 3195179)) (node (lf 118207768879251) (lf 140200686117023) (lf 4353927054535982366758) (lf 1695879)) (node (lf 2886000675) (lf 8560262142083443769540) (lf 17114718383) (lf 117659958689846)) (node (lf 128105521160357) (lf 14564368581) (lf 1007723) (lf 128105521160357))) (node (node (lf 95118293049477) (lf 105015642841255) (lf 53332622934096) (lf 3350935)) (node (lf 1269787) (lf 581699) (lf 57731139051561) (lf 92369446043676)) (node (lf 55528088969221) (lf 14027432133) (lf 129757943038128) (lf 109964048269376)) (node (lf 7315267629) (lf 119311441764553) (lf 572024230805094494) (lf 7315267629)))) (node (node (node (lf 1597587) (lf 16040452263) (lf 16846119067) (lf 3326211)) (node (lf 14026940553) (lf 483381) (lf 15504023779) (lf 3277139)) (node (lf 12819095703) (lf 125908377215173) (lf 15906726059) (lf 126455112319016)) (node (lf 56628540203047) (lf 123709085556937) (lf 2023603) (lf 14228774996))) (node (node (lf 319495) (lf 106114751766673) (lf 123709890863261) (lf 3244315)) (node (lf 116558434287748) (lf 34638576148511) (lf 9003074085041039229124) (lf 10469212167)) (node (lf 123708011454623) (lf 1646665) (lf 1067481769849749676) (lf 14227767348)) (node (lf 22542605918217) (lf 6107586579) (lf 8523800663) (lf 22542605918217))) (node (node (lf 92918464454789) (lf 100067571941522) (lf 140202833862871) (lf 3244337)) (node (lf 118209782210711) (lf 1581121) (lf 9076843046387410583718) (lf 15301640199)) (node (lf 11476983971) (lf 8560262142083443769480) (lf 16040960233) (lf 548922)) (node (lf 8560118005452542083208) (lf 52232641372183) (lf 8523833435) (lf 8560118005452542083208))) (node (node (lf 139271) (lf 9076653869361651925142) (lf 123710025212121) (lf 3260741)) (node (lf 2214830107) (lf 1630403) (lf 128108608659625) (lf 105563585773596)) (node (lf 95119098552483) (lf 13758931085) (lf 974899) (lf 125357211287616)) (node (lf 8707655931444491223180) (lf 119311441666201) (lf 572022031244836926) (lf 8707655931444491223180)))) (node (node (node (lf 4630585349) (lf 26941055115281) (lf 6510321755) (lf 3178765)) (node (lf 1204243) (lf 532533) (lf 15504007331) (lf 3277151)) (node (lf 35736342749209) (lf 125908377182341) (lf 7315742821) (lf 109962706092076)) (node (lf 100616656707747) (lf 14027432081) (lf 1859795) (lf 139652204838996))) (node (node (lf 1368199) (lf 12953460905) (lf 69825498701915) (lf 3326241)) (node (lf 30238650343447) (lf 69823216672815) (lf 9003074085041038983332) (lf 1105972)) (node (lf 123705863938193) (lf 44535120437257) (lf 69826438291503) (lf 15435874356)) (node (lf 468400752277372936) (lf 14295916691) (lf 7986667575) (lf 468400752277372936))) (node (node (lf 92919001391241) (lf 34638307680279) (lf 8265145767599913156766) (lf 3244349)) (node (lf 18143619768329) (lf 106115691389089) (lf 7047274597) (lf 92369177608216)) (node (lf 29139809902627) (lf 1794243) (lf 16040730801) (lf 1695802)) (node (lf 10994736874783114616866) (lf 531476438915268630) (lf 17114816731) (lf 10994736874783114616866))) (node (node (lf 1433745) (lf 106115288719529) (lf 123710025113761) (lf 3260743)) (node (lf 1302559) (lf 46734412161093) (lf 15638241481) (lf 117658213859356)) (node (lf 125905692598437) (lf 647239) (lf 811091) (lf 13423370312)) (node (lf 1433647) (lf 123709622395033) (lf 140203773386943) (lf 1433647))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228243495) (lf 6376104027) (lf 1148553160883421374)) (node (lf 3288473609) (lf 4228341811) (lf 1013430876934635680) (lf 3260747)) (node (lf 6375596059) (lf 55531042086981) (lf 7449976939) (lf 11274764328)) (node (lf 1368103) (lf 1827023) (lf 2056437) (lf 15302418532))) (node (node (lf 1155205) (lf 11879702701) (lf 6241820749) (lf 3293455)) (node (lf 10537345171) (lf 368669) (lf 59930162274341) (lf 3285391)) (node (lf 35736342700049) (lf 98530627489893313900199942) (lf 15906726117) (lf 475188)) (node (lf 100617059360931) (lf 8265082710607389065360) (lf 16443539668) (lf 139653010145376))) (node (node (lf 40134925950981) (lf 3557187619) (lf 69825364451415) (lf 3227943)) (node (lf 84023517438318590189256710) (lf 106115691372703) (lf 4353927054535982596166) (lf 12886007872)) (node (lf 123708011454609) (lf 110514274869385) (lf 16040943791) (lf 109963377180726)) (node (lf 97318121808009) (lf 6174711890) (lf 16577781943) (lf 97318121808009))) (node (node (lf 7379382255801213173892) (lf 531458844581576726) (lf 53332690051153) (lf 3211583)) (node (lf 88520954929289) (lf 869299194036617376) (lf 57731273269289) (lf 10201096216)) (node (lf 55528357437477) (lf 6241755205) (lf 1071986469257216176) (lf 15435874362)) (node (lf 1417261) (lf 9076798002144061472918) (lf 2089087) (lf 1417261)))) (node (node (node (lf 1204359) (lf 12819226795) (lf 14967070931) (lf 3227907)) (node (lf 5436219409) (lf 4362559533) (lf 6778806307) (lf 3244369)) (node (lf 3468267126628559306774) (lf 97926681115943859833552900) (lf 4501501009324950700074) (lf 13892911144)) (node (lf 56628003282983) (lf 53331750395921) (lf 2056439) (lf 125357748158536))) (node (node (lf 13221798021) (lf 106114751766697) (lf 121510733455517) (lf 3277079)) (node (lf 14295474329) (lf 35738356211759) (lf 486444291670442020) (lf 3187075)) (node (lf 106113677910173) (lf 7896134315035445444742) (lf 15906676909) (lf 13422362676)) (node (lf 8486285992611741450374) (lf 5704933395) (lf 974935) (lf 8486285992611741450374))) (node (node (lf 40134926082057) (lf 3691405331) (lf 123710025195735) (lf 3326251)) (node (lf 100615985504407) (lf 140200551833775) (lf 9076870068535266394310) (lf 14227767303)) (node (lf 3615787041520735256611) (lf 7969930299079227113608) (lf 140203773485287) (lf 126456051843126)) (node (lf 6789194545579406164104) (lf 9003002018649834406084) (lf 1007707) (lf 6789194545579406164104))) (node (node (lf 112711552966797) (lf 105015642742935) (lf 53332622934048) (lf 3178821)) (node (lf 10404368998033204142098) (lf 680003) (lf 7047028777) (lf 94568469331996)) (node (lf 55528894341157) (lf 14832771277) (lf 1007735) (lf 13893107776)) (node (lf 7315234853) (lf 119311441764505) (lf 572024230805094462) (lf 7315234853)))) (node (node (node (lf 1597603) (lf 16040583343) (lf 9224371956933029675162) (lf 3350935)) (node (lf 14027071633) (lf 483373) (lf 15772459235) (lf 3342675)) (node (lf 14966841503) (lf 117111478853765) (lf 16040943787) (lf 11543150636)) (node (lf 88858040197222780681601030) (lf 14027432137) (lf 2056419) (lf 117661971955796))) (node (node (lf 581639) (lf 12953460909) (lf 121510330736797) (lf 3326235)) (node (lf 1237015) (lf 69823216705591) (lf 9003074085041039229092) (lf 11274616839)) (node (lf 106113677893785) (lf 44535120453701) (lf 1957999) (lf 14362001460)) (node (lf 26940786647049) (lf 102157552558725185994768402) (lf 8523800631) (lf 26940786647049))) (node (node (lf 92919001325701) (lf 3557187621) (lf 123710025162911) (lf 3309873)) (node (lf 6715326495144419672198) (lf 4362592305) (lf 9076870068535266164902) (lf 15301927012)) (node (lf 8338730055520019054755) (lf 12175328519692063703106) (lf 16040960209) (lf 1597498)) (node (lf 8560118009301034123400) (lf 531476438915366982) (lf 8523833403) (lf 8560118009301034123400))) (node (node (lf 385031) (lf 9076626847213796245654) (lf 123710025212113) (lf 3342661)) (node (lf 88521223397517) (lf 1728707) (lf 15638257865) (lf 10469531676)) (node (lf 125905424130211) (lf 15906611405) (lf 1007715) (lf 126456722931776)) (node (lf 1062946280693907596) (lf 123709622493385) (lf 140204578824415) (lf 1062946280693907596)))) (node (node (node (lf 4630814725) (lf 35737416572945) (lf 6241869909) (lf 3162383)) (node (lf 3422740499) (lf 532525) (lf 1876069) (lf 3318163)) (node (lf 53328528793625) (lf 7822338331541218279556) (lf 59930565189677) (lf 116559775957036)) (node (lf 127004935774371) (lf 15101206729) (lf 1859763) (lf 125358687682646))) (node (node (lf 1630343) (lf 11879653521) (lf 53332690034719) (lf 3227941)) (node (lf 47830836387863) (lf 69823216672799) (lf 1892455) (lf 12214255623)) (node (lf 123708011454621) (lf 468418346611163204) (lf 13503516619794991923246) (lf 17046683700)) (node (lf 468400752277356552) (lf 14698602707) (lf 17114783975) (lf 468400752277356552))) (node (node (lf 110511187435657) (lf 30239992635415) (lf 9371954918371161129118) (lf 3277117)) (node (lf 2147688470) (lf 869299194036617376) (lf 57731273498697) (lf 10200973336)) (node (lf 55528088969251) (lf 1925339) (lf 15906709681) (lf 14227767354)) (node (lf 10994736881380318609451) (lf 9076798002144061571270) (lf 139654822969562) (lf 10994736881380318609451))) (node (node (lf 1433759) (lf 106115288719513) (lf 1013431976714764496) (lf 3342663)) (node (lf 2214846487) (lf 55530505183301) (lf 15638241449) (lf 125354795368476)) (node (lf 125905424130181) (lf 778319) (lf 811059) (lf 14227767363)) (node (lf 3288719399) (lf 1008925627905638600) (lf 1148555360443678942) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x99a3d5c315079d 0x9923d6c3d90b02 0x1ebe0c884c90afe 0x1ec627c81a503ad) (w 0x185600386170c29 0xd5c30786ad0d09 0x184430747b3800e 0x18823dac0070c23)) (q (w 0x1c03c860d0d62 0x1ee60b384aa8f6f 0xe9424147bb8916 0x7dc0a981e48f7b) (w 0x16ec3d7415383f6 0x1efe0c882648f5f 0x1f0609a81470101 0x2023e1c23705c9))) (q (q (w 0x5540d847c58276 0x1c76151871c8f8f 0x1d623e4c42508dd 0x185c31447cb852a) (w 0x15fc134461780f2 0x1862314c5bb0992 0x1e4029861f0d5e 0xeac21483c68f9b)) (q (w 0x1e4627287908f9f 0x13223e8c3b907bd 0xee41f147d38322 0x1f5e21c85ec8fab) (w 0x1a0a3ecc3b907c9 0x1e41ab86210d62 0x1f7615b85f08fb7 0x1cea3efc23d0ad5)))) (q (q (q (w 0x8f42b247e189fa 0x1dd40a287a48fc7 0x1d5c36280188f4b 0x122c26e84ac8eaf) (w 0x1e063c080188fcb 0x74a326c6b10c99 0x1c6a3f3c17d0a02 0x18ca3f4c233047a)) (q (w 0x17041f146338d62 0xd4c1b683208fd7 0x8a404047ed86aa 0x8a40d081d68fdf) (w 0x1fce16282708fe3 0xb143fac59504f1 0x9923f9c1a10fe6 0xd4a3fbc5b10486))) (q (q (w 0x643fcc2f305ea 0xb242e186008ff7 0x1ffe12182588ffb 0x20060ce825104ed) (w 0x200e2d283150975 0x201619685c507c9 0x12d233ec6a70cf9 0x5f40ec4807892a)) (q (w 0x68404048098466 0x75c0a881d89017 0xb2c1668080901b 0xa6c1468718901f) (w 0xe7c1fe8486851b 0xe561ca84868537 0x1de2408c4410be1 0x17043014813856e))))) (q (q (q (q (w 0xa8c38d481588aa 0x20662e18274902f 0xfa240dc68306ad 0xc5425a481d865a) (w 0x84e10981d6903f 0x20862db82b704cd 0x208e2ba857b0be1 0x15be2fa856f0be5)) (q (w 0x17ce1a08089067d 0x12a22fac3ab07b1 0x65a412c5070a12 0x12aa413c1b50292) (w 0xcb41f248298916 0x1a041ab482b81a2 0xe8c040460b8c16 0x9041168080905b))) (q (q (w 0x16418b8352845b 0x149c24b84b480b3 0x8ae1158080862f 0x12ea417c0cf0101) (w 0x20c62d2817f063a 0x125418a84f30975 0x20d618d83ce9067 0x19a241bc17f03a9)) (q (w 0xb9a334c6250d4e 0x20e60a0823b0506 0x20ee019803504d1 0xb8417482cd0f89) (w 0x1efe2dd87be8f8b 0x171419684f309a9 0x34413b483d892a 0xdcc012831e907f)))) (q (q (q (w 0x5fc0ea84b70976 0x13c07040259062 0x8340aa81e49083 0xc441f683ce9087) (w 0x992188c5990b0e 0x1a1a159c18d0566 0x6fa309c3570c26 0x140c2b6468782ca)) (q (w 0x211e07381ce908b 0x962424c4f5096d 0x13c072484b82b2 0x9d2427c123109b) (w 0xc041e5485181a2 0x12b42be83c890a7 0x215e23480de90ab 0xf1242cc0d107c9))) (q (q (w 0x1a141ab485b8756 0x1d462d887508d0b 0x12da42ec0d304ed 0xeac1e3485f89e2) (w 0x218e0d2827290c3 0xf3a089c11301e1 0x16642c3848706da 0x219e05180f090cb)) (q (w 0x1e2434c48b098d 0x30406f46218c42 0x8d4112808090d7 0x21b619284ca846b) (w 0x21be06085bd04cd 0x21c612c8581078d 0x1eda439c16b0ffd 0xf1a43ac0bd0172)))))) (q (q (q (q (q (w 0x10841e348778af2 0x21ee031835290f3 0x37a43ec58f04e5 0xe441a1487f816e) (w 0x220e2c983ce9103 0x1da2442c24304d1 0x1a2c1ab4887852a 0x1fce13e87f28d17)) (q (w 0x22262df8549099d 0x11ca445c06303ad 0x1ab4339488d8236 0x1abc30480068ce7) (w 0x223e2e585f08c13 0x10ee1d8843b07ad 0x8fc448c06103ad 0x225614a87529127))) (q (q (w 0x222244bc23d05cd 0x16c41b4889892a 0x20de27e84b480b7 0x12e244cc3ab07b5) (w 0xf1225ec4bd0b12 0xe0c2b5489b8af2 0xa54383489d8712 0x181c2c78604913f)) (q (w 0x181602e809a8b1f 0x181e1d5832507b5 0x202450c0d101d5 0x1fba167c2cf05a2) (w 0x1e4438642d18476 0xbcc17a834c8f23 0x13bc27187148fdf 0xaac3df47158f22)))) (q (q (q (w 0xb1c16280808f23 0x229629b87d69147 0x229e15585370bdd 0x15b41bb851106c1) (w 0x68413948a98ad6 0x22b627f84bc9157 0x9d413980cf1015 0x5f424a84b89017)) (q (w 0x129c2bc85e48973 0x22be3ff83cb078e 0xb92458c28305d1 0x15242b548b38236) (w 0xaac17248b589ee 0xc861798320916f 0x1da23f7c7ef1151 0x15a2454c2ab111e))) (q (q (w 0xa5437948b98a62 0x16c43a648bb854a 0x90c3df474d8b5e 0x1d043838767117b) (w 0xa5438c48bf852a 0xa5443087609183 0x1d462d587509187 0x17bc0c3853709ad)) (q (w 0x1da412182650b96 0xcb42e282950e82 0x1d4446188bf09ee 0x7ec28d85e49187) (w 0x21c41e381590af2 0x132a07cc41901f2 0x1a9c31248c587aa 0x19a633480788c4b))))) (q (q (q (q (w 0x164c1f348c78586 0x153c30043e187c2 0x14bc0be84bc87cf 0x187c35786389193) (w 0x232e03c812b0c73 0x159231cc63900f1 0xa543a048cd8a92 0x112422387da919f)) (q (w 0x8dc07c88ba91a3 0xa1417440f9912a 0x230246ac4ff11a7 0x12f207cc2a301f2) (w 0x170c13d48c18a5e 0x235e01d803d0db2 0x23662e480d504e9 0x1ca46dc27f05c5))) (q (q (w 0x9e3028379004e 0x1a8a1bcc0e90901 0xd5c29f86830d62 0x1c30886348c0b) (w 0x89c040461181de 0x14e40cc42278472 0x1a0c003835702d2 0x1ab4358860f0c8e)) (q (w 0x109c225869b0d32 0x183e1048149083e 0x1a0435786a10a49 0x34c13a452586ae) (w 0x1a0e2e585e48d03 0x55a350c57f0955 0x108443841578932 0xa54297876491bb)))) (q (q (q (w 0x237e46e889f02d6 0xba2470c2950ec5 0x22c446f88e106f2 0x3c41af841302a6) (w 0x1ec03580fb014e 0x83c169437980fa 0x44607d81f70222 0x159a107c4ff0ec9)) (q (w 0x22bc1d3876509e2 0x146c3a088bf1186 0x172c2f785370d06 0x1d4421082950ed2) (w 0x1a0c28d811100de 0x3e421082950ed2 0x203c169c8e10556 0x3e444a88b106f2))) (q (q (w 0x22fe18084b0915f 0x1d943ac816b09d6 0x146c297829b0e0e 0xcfa461c8b1052a) (w 0x1d843b283d50602 0x15941f9838b09e2 0x10e429b84810906 0x1efc45485ef0ece)) (q (w 0x90c2e584ef04ce 0x1d043b487070eb2 0xa5414d87510556 0xde440788b11186) (w 0xa6e44a80f9115e 0x1da21bcc4210bc9 0x238421082950d06 0x1da60f181f28ea3))))))) (q (q (q (q (q (q (w 0xafc133810b111d 0x22be0c881ba9153 0xa6e44a829b05c9 0x225414d827f05d1) (w 0x230e14a875c8537 0x83c2b2429b8536 0x108446e83cb094e 0x14dc14a851b0ec6)) (q (w 0x221c3a885cb0bde 0x7c2107c5b10556 0xd7c00588df83ca 0x237407880b502b2) (w 0x3ec14a80a30ec6 0x203c16682cb00d6 0xb4c10788e38786 0x1d4428d811100d6))) (q (q (w 0x3e444a829b11c6 0x129c45687648223 0x15e417d83790a36 0x237443c83cb02b2) (w 0xa1414a87630842 0x2254467811105be 0x23542b241118536 0x1a0c180851b0eca)) (q (w 0x2e43ff860f0796 0x11943aa86e30eb2 0x16c412188a91076 0xf4414a83810a6e) (w 0x1204241839f0802 0x172c2f7888f0872 0xf0c1328267110e 0x83e15582430b62)))) (q (q (q (w 0xd7c005817b11bd 0x3ec05180f1016a 0x203c16682cb00d6 0x1a107c3c3041e) (w 0xb9444a40078c1a 0xa6c44a80f9041e 0xa6c44a88d30222 0x3041344111919e)) (q (w 0x4464618110841f 0x7ec051802b0169 0x1d44035851b01f6 0xb941e182c91146) (w 0x44414d889501f2 0x3ec20988668537 0xb1c451806b0f7a 0xd7c46f42d385ca))) (q (q (w 0x2d4078800b0056 0x228c03580fb0146 0xb02078c2c5058e 0xb4c14d460d8cd2) (w 0x230c088889501f2 0xa6e31280788223 0xf62169c32d10f5 0x133a307c3ab0182)) (q (w 0x1202312c5c5065a 0x122c264466988aa 0x1d8e16482e68ea3 0xcc2088c1111175) (w 0xe242a9433185ea 0xcbe17a832e8713 0x1182199c2f50665 0xe1c22e4461870e))))) (q (q (q (q (w 0x118e1c3846288bb 0x6c21c3c38708bd 0xf40d641b1807a 0x6be01e81ae835b) (w 0x35a22fc20d0f8d 0xec06c40d78076 0xe0e1c183a681b3 0x192033c03900cd)) (q (w 0xbcc18f40658072 0xe9e2d28832863f 0x322063c033018d 0xdc19340c98066) (w 0xca601b8328864f 0x142195c0370655 0xc402940518062 0xc2e175830a80a7))) (q (q (w 0x112a187c2eb061d 0xdfc226444b86fe 0x14fe1c0853e889b 0xe4a186c2eb0619) (w 0xe042a0439386f6 0xede17783b68a83 0x65a0ccc0350331 0xd40cd4197806a)) (q (w 0x154e13e87f08337 0x20823e3c4ff1011 0x137441447f18496 0x208601888269013) (w 0x12e202cc3fb00b1 0x140c44944b989ea 0x20a62188864904f 0x1eea3e6c0310f99)))) (q (q (q (w 0x1fe43f647bb89c2 0x18161c086048fdb 0x21d2012c00d0049 0x22743f747f98066) (w 0x202e140880a8fdf 0x1e2311c62300f1 0x189c03c461f8c3e 0xd5e344835680f3)) (q (w 0xeda313c695076d 0x1a4c1db46898d2e 0x19963578664876f 0x196a30fc6af0c3d) (w 0x1ac4338465b8d62 0x1e35880068ce3 0x19ea349c6b11035 0x1ab4316467b8d5a))) (q (q (w 0x18fe356863e8c5b 0xeda323c6ad0c8d 0x1a9c32043b78d5a 0x19d635386748c83) (w 0x1e231dc69f0c75 0x1a7c1ab40798d3e 0x186e336861a86af 0x18da318c66d0c61)) (q (w 0x19b431e46378cda 0x190e33686428c7b 0x193a325c66d0c95 0x19b4331464f8cda) (w 0x19ae336866a8cc7 0x6217cc2f90031 0xbdc00c42f385e6 0xbd617a801885ef)))))) (q (q (q (q (q (w 0x621aec35d0031 0x1c2c00c466d8efa 0x1a5e3c480188d2b 0x6234fc7870031) (w 0x1cb400c46a78f0a 0x1abe3b580188d5b 0x62358c7450031 0x541b040198dd2)) (q (w 0x360068360802b 0xd8200bc01706c1 0xbb419343618d92 0xca61768328864f) (w 0xc9a195c2ed0655 0xdf4194432786fa 0xcae1be832a8653 0xcba198c3850661))) (q (q (w 0xe14199432f870a 0xe1601e845e8667 0xd8217ac03f05e9 0x1b2c33643618d9a) (w 0x19b635c869488bf 0x1a7a34ac6d90d2d 0x1b4c35346978dae 0x1a9e36887808d3f)) (q (w 0x1aba356c6bd0d59 0x1b0435846af8d8e 0x6635980188d63 0x612307c5bd0c1d) (w 0x14a42978017001a 0x1a9a0c2c1f703e2 0x164426b46b3802a 0x90c13344d389a6)))) (q (q (q (w 0x1bb40b586fe89af 0x185424785828d73 0x110434586130c4e 0x12342c146c7887a) (w 0x91c12487b48d93 0x1b2e2d287aa848f 0x1b3602f83a30135 0x1b462d284970b45)) (q (w 0xf841f185c50661 0x1b5e2db82648da7 0x1b660c4815b0375 0x1fe2181c3030795) (w 0x18d407746e98312 0x1ba60c686e88c6b 0x1d5a359c0170d65 0x14fa385c017002a))) (q (q (w 0x1aba396c0790d52 0x1d1600b8015001a 0x5c00a800d0d59 0x1df61d783c68ed7) (w 0x3923c0c0430375 0x1f6a3c2c0490252 0x1c2a3c3c43d088a 0xc0442a470b801a)) (q (w 0x1eae24584ca8f13 0x206e2dd819109c2 0x20ce311867b0651 0x1e1a408c5b51021) (w 0x204242ac391071a 0x5435848658bae 0x1ac63a48017001a 0x3823a4c3010689))))) (q (q (q (q (w 0x1ccc3b54867816e 0xe4c305868c8ed7 0xc8c29b84ce90eb 0xcc01880e090f7) (w 0x1d163b787449127 0x1dbe0c380b704f5 0x20da359c00d0d65 0xaec2f848378626)) (q (w 0xeb420d83c68577 0x2d600580b4912b 0x3400b80150cd9 0x227629b84d08cdb) (w 0xaea336c70f0cd9 0x160a15dc5d7088a 0x4b2387c2ef05e2 0x40c2f8412d8c72))) (q (q (w 0x101c1e341038202 0xbac1e44639875a 0x18e422548a985de 0x10c00f81be8c73) (w 0x230e1b483ca915b 0x23561bd837f08e1 0x237e17b82f90b45 0x238e1b283630795)) (q (w 0x38a472c39308e5 0x132a473c0330062 0x106c23748e98926 0x1c3c125874291d7) (w 0x23b602781ba8e87 0x23be0dc801b0379 0x37a478c12508e5 0x57c25548f38212)))) (q (q (q (w 0xafc15e862091eb 0x17d62d785f491ef 0x486024812101c9 0x99a359c7950d65) (w 0x5240de4795856a 0x5b40df48f9837e 0x49c31148fb8086 0x9943748266824f)) (q (w 0x1a1e02186868dd3 0x12da40ec5c51039 0x23d247ec49509e6 0x20ec35f48f5891e) (w 0xbbc17583c491ff 0xdec1bf846c9203 0x240e027834286f7 0xd0240cc2c91031))) (q (q (w 0x2f40714905809e 0xeb41e24907823e 0x242e04580e49213 0xa2a486c6570441) (w 0xadc2f7490f856e 0x244e12587be9223 0x245614882950e51 0x243a48bc0c901c5)) (q (w 0xa5436f49198496 0x12740d484d09237 0x247e27b891d8b8e 0x442490c2610379) (w 0xa8c38c8923846e 0x1a1424787b4924b 0x15142ed85fe924f 0x24ae1d683c69253)))))))) (q (q (q (q (q (q (q (w 0x2132496c57d0995 0x1e52497c84101fe 0xaca3cac24b017a 0x123425442b38496) (w 0x82410181b89263 0x1934351853e9267 0x3fc085846e926b 0xba407882848217)) (q (w 0x1ccc378823705ca 0xa5c14a87170d7a 0x1ee2078c299122a 0x1b144924937891a) (w 0x1d7c393829d0ea6 0xfc424340f181e2 0x1e9c3c987a3073e 0x14b4293870a8d8b))) (q (q (w 0x1e9e15b88648f47 0x160a432c3ab10f1 0x15f41e249258a12 0x6b249dc4a91273) (w 0x148c3dc493d842a 0xf5c43d85ec8f73 0x11042f6487b8b6a 0x6440de493f8b6a)) (q (w 0x8e41ce88b89283 0x93412780068473 0x94412982f2873b 0xec41d987b29173) (w 0x147e28f89369287 0x9cc13a81ab105d 0x17ba417c27f1146 0x114424049378af6)))) (q (q (q (w 0x19ec34249458856 0x8fc1154947864e 0x25260b882588457 0x252e0038679064d) (w 0xa744a6c2910e4d 0x2dc21c86d2929f 0x254624a84d48da7 0x19da4a9c23b05d1)) (q (w 0xc9426349558c2a 0x2566017831e92af 0xf624adc32307b9 0x2576060886f0b02) (w 0x131a4afc5d50bd9 0x2dc1f049618afa 0x258e2ea87da87c3 0x258a4b2c3ab07ad))) (q (q (w 0x256425a49638ba6 0x259e21c847092b3 0x1d5a4b4c1230f91 0x25ae37980ab0166) (w 0x25b6155811b05bd 0x38a4b7c41d0d09 0x30430349219242 0x57c3d946078b76)) (q (w 0x16041ed49718a3a 0xf6c2c0826892e7 0x25d62dd80c1064a 0x6360c681890f6d) (w 0x15923dbc32507b9 0x1d743d149778466 0x25e649683d68f47 0x25ee044808508e1))))) (q (q (q (q (w 0x16fc2ff81170c01 0x169440f497d8a92 0x22262788888903f 0x20b645a897d1059) (w 0xc7a4bfc2a30e4d 0x7ec01485a506ea 0x14bc0be84b9096e 0x24f43124981892a)) (q (w 0x2024c1c495107a 0x1ed24c2c13b025e 0x434311498782c2 0x804239846f011e) (w 0xa0406780ea821b 0x154416586009313 0x1824337830a8aa3 0x20be2e3882e8c13))) (q (q (w 0x1f622a8c5bf0aa1 0x1f6606885c907de 0x228c04080cf04f1 0x9e6141823b0452) (w 0x962493c48d124d 0x1792124c16b0492 0x95446f487790ee 0x5c00a800d06c2)) (q (w 0x237e14c870084ab 0x1352138c7f504e1 0x12540bf817705ea 0x2176129885c8feb) (w 0x262e0e8809303a9 0x3aa4c6c25105e9 0x6a413b40218042 0x1774301498f84a2)))) (q (q (q (w 0x114072499188a2 0x265603081d89327 0x17c24cbc06303b1 0x15343004999888a) (w 0x1a341c9499b8596 0x267e0bf81d8933b 0x268614a82970e2d 0x762496c92d07b5)) (q (w 0x8c0eb417b82f6 0x109423949a383a2 0xf413b49a58246 0xb2c4c249a78076) (w 0x17b24d4c2e905c2 0xc143d949ab8b96 0x122c43642ff85fe 0xe44238486d89be))) (q (q (w 0xf0406983e8935b 0x1eae26f87aa935f 0x15611d805503b1 0x7564c5806703a9) (w 0x236645188d90101 0x262e03e80670aa5 0x742197c03f065d 0x684114898b0046)) (q (w 0x13d44a840238aa6 0x2cc05586ac92a3 0x16e280805a9317 0x251e220843d128d) (w 0x254211dc23b1329 0x12da4cac1a50b8e 0xf6a2c8c5910b0a 0x137c255496192c2)))))) (q (q (q (q (q (w 0x5c425649b18916 0x10c400b49b3860a 0x6444ba49b58856 0x244e156891292eb) (w 0x1923c9c3250f25 0x5540d74065812a 0x1da60bc8768936f 0xcca198c03f0661)) (q (w 0x1d743854333807e 0x26be2e489ae8e17 0x20da42ec5c910b9 0x125442f48378a5a) (w 0x21662e4885890bf 0x260a3b4c52b0ed1 0xa5c4bf498389e6 0x8e13e802292ff))) (q (q (w 0x20aa3fac4f50fe9 0x16c012482b87ea 0x16e1778942804b 0x2602304c2eb0c11) (w 0xdfc4a3494389e2 0x25862dc8960928f 0x23423c3c37f0f0d 0x16f44ae48d186fe)) (q (w 0x63601a818c92bb 0x21523d6c5bd0f59 0xbac17f485586fe 0x43646a810c85ff) (w 0x1c2a1bfc37f0d8d 0x20aa363c5db0bba 0x8cc4a1482b8b92 0x251e17689469287)))) (q (q (q (w 0xdfa4c0c04b1101 0x61c44e437f8e1e 0x16ec0c88268913b 0x208c3df49b98486) (w 0x9d613f82749377 0x12743fe85510359 0x16fc26984cf0b2e 0x5a40ae87b48aa3)) (q (w 0x26fe27087b8937b 0x1d024e0c527096d 0x1e435449c3852e 0x4a402480e2938b) (w 0x17c410585ec938f 0x272e21083ca9393 0x223a4e6c2950e49 0x1d024e7c4390556))) (q (q (w 0xdc42b249cd939a 0x166c4cd43718ad6 0x1c322819a93a3 0x191635082588337) (w 0xf5a36bc2b70dad 0x132c266857d0bd6 0x64419285bd0f7e 0x13444049d389ce)) (q (w 0x275629980169103 0x6160fb85310309 0x27524ebc24310dd 0x172c408452b8a56) (w 0x5e429581f893ab 0x14ae1b3860483f3 0x27662bf857104c9 0x276e38884eb0f31))))) (q (q (q (q (w 0x98a4eec0f90ee1 0x1b5a131c26b0aea 0xa54399426b8496 0x2e413446d78eba) (w 0xa443854733849e 0x277e0c8826a8ebb 0x1c2a29ac1e70a69 0x25b423749e1852e)) (q (w 0x132a4b6c4411022 0x108442943d387a6 0x27960c8826293c7 0xf72428c5c910a1) (w 0x5540d649e7816e 0x27a6247814e82ab 0x19124f5c9bd0d09 0xc941eb49ed82d6))) (q (q (w 0x27c6117811093df 0xd96237836508e1 0x27ce0b5857504b1 0x75a208c4110b45) (w 0x75204cc0950132 0x75624a87f5004a 0x752016c02d079d 0xa7437a41d589ea)) (q (w 0xa7440b47f5854a 0x1254297881e902f 0x20636b808093eb 0x1f023e2c6d70f89) (w 0x1b5c11647c18dae 0x89e36b8226845b 0x203a405c6d71015 0x1b5c167480f8dae)))) (q (q (q (w 0x228e36b88a2859f 0x8d200bc6d7002d 0x1b5c00a42358dae 0x3636b800c802b) (w 0x20ba115c6d70455 0x1b5c4c2482f8dae 0x20b636b882c930b 0x95246cc6d711b1)) (q (w 0x1b5c13c42558dae 0x7e636b81f884f3 0x26a24dac6d71369 0x1b5c0c249a98dae) (w 0xb4636b82d0830b 0x113623984070899 0x9c20d6c1510359 0x38a36bc1870556))) (q (q (w 0xf413849f78212 0xfc1f2403d8076 0x5c22f403f8076 0xd34059806493f3) (w 0x13cc1f6832d06a6 0x24543a94065862a 0x38a4fec29d13f7 0xe2c1a149ff816e)) (q (w 0x13c444485630646 0x22243d04a018a92 0x13dc2a84889865e 0x12f2501c32d0a92) (w 0x168a299c31b0a66 0x27cc3d445a38932 0x281e2d58886940b 0x1d82504c5490ff9))))))) (q (q (q (q (q (q (w 0x16bc0328a0b852a 0x5400b82f280cb 0xc6e18e831b06c2 0x11b21b0ca090e99) (w 0x28244fe4a0d8726 0x283e50385b1139a 0x283c3b3c2950ecd 0x340c14a0f8b5a)) (q (w 0x1524296852f123a 0x284626d84bb096a 0x1d643d1804f1401 0x161c2cb8a11052a) (w 0x233c2ed85dd0636 0x283c2d880db00ca 0x1962d68767140e 0x280627784eb0f1d))) (q (q (w 0x27cc507c2950ec9 0x1d7a032c8bb00ca 0x1960328a11852a 0x194470857310f1) (w 0x5400b869e80cb 0x26442a78573801a 0x1d343d082c90ffa 0x1ff62d785ad0b52)) (q (w 0x202414c3eb1051 0x10c412a4a138356 0x29433489450da2 0xb3416580d70f82) (w 0xfc2d288150592 0xfe1f584550fd6 0xe6c1978a1309b1 0x121c1ca84590bee)))) (q (q (q (w 0xfa2052c5970902 0xd843d0439590ce 0xd862d785ad102a 0xfe3a583b9007d) (w 0x27f40328361140d 0x1f043de808086c3 0xb2c3a686c108aa 0x281c1b082c9059a)) (q (w 0xd862d889fd00ca 0x1ff42fbc4310f2d 0xb2401f46698b5e 0xd8407c8669102a) (w 0x281c16a80db0b52 0xfe2d889fd00ca 0xc6c1e783f71111 0x29441b840086c3))) (q (q (w 0xd8415286fd027e 0x27f403280db0b52 0x1d342cc85870b2e 0x176c2b985ad0f42) (w 0x16bc503803f0bba 0x29407c85f6814b 0x16ac3a6857311ae 0x16bc03289fd05aa)) (q (w 0xfc2ee85db0b36 0x15243b340a5940e 0x29422a858f0b5a 0x163a052c065140e) (w 0x120a1b0c4550a92 0x20a41cd874b01f2 0x1b0435880810f82 0xb2416682cb0e9a))))) (q (q (q (q (w 0x176c2ee80a50bf2 0xb5450385b1007e 0x281201fc06513fa 0x1e7a052c03f0b56) (w 0xd841cdc5af13e6 0x1d9c03280a5007e 0x1ef440743618b5a 0x1d3436084550f82)) (q (w 0xd8416482cb0b62 0xd864fe8065014a 0x3400a82f50fa1 0x15ce21883eb136a) (w 0x176c2b985490f35 0xe6c22a88150b1e 0x3e42d685a91322 0x153c2ff439b85aa))) (q (q (w 0x115421585730bb6 0xb243a6874f0e96 0x16b42d880f90736 0x19401f80a506c2) (w 0x227c4fe82d50b52 0x196129898c807f 0x202052c31b0975 0x1944a843618342)) (q (w 0x268c032439b834a 0x12ee2cf81a509aa 0x9f4139859b1411 0xfc2d481a50592) (w 0x16c44fe8a07139a 0x15ce2d68766807f 0x58430a403f807e 0x19a605386ae8bef)))) (q (q (q (w 0x202012c4f50049 0xb3c40544f580be 0x6a426a42cf934e 0x5400b86968d5f) (w 0x116c2ff4697801a 0x13e44bb46c18bba 0x50409980808da3 0xf9e2ed83e68283)) (q (w 0xcfa13cc1a504f1 0xbec2b3833f8716 0x1d3e04a85668e9b 0x1e6e2ed85dd002d) (w 0xfc3d0c2950dc5 0x27f45048a06807f 0x282c06882750b36 0xb2401f85af0b52))) (q (q (w 0x273201fca0713fa 0xfe01f85a98b62 0x167c0d280250735 0x2c417a40258b1a) (w 0x15ca2c6c7d90737 0x1274357403f807e 0x272430285ec8ae7 0x1c9c14787168d5f)) (q (w 0x171c4c7428d851a 0x1c5e1c383e8851f 0x25921bec37d1065 0x4944d647bd8882) (w 0x1f0605686ac824b 0x17d23f5c5cb0bdd 0xe427a47fd8882 0xcc01b83dc8073)))))) (q (q (q (q (q (w 0x202e261858289eb 0x11041eb4815927e 0x1e0e17682ef0f06 0x7ea414c20d136d) (w 0x9c2419c52f044e 0x19a201ec03d06c2 0x1b5c2654361815a 0xf5c2bc857d0be2)) (q (w 0x88c11880808cd3 0x132a0e7c175039e 0x19442c42238292 0x10f447542318b42) (w 0x222604784708daf 0xd32148c2910ebd 0x26fa46bc31509fa 0x25ec0de48eb8916))) (q (q (w 0x19a64f38668928b 0x18c18a850106a5 0x138c192866892a3 0xe6e054839a8cd3) (w 0x17a62c185e90991 0x1cb24bbc3090959 0x61c269472d8702 0xa5c3a9498d8a6e)) (q (w 0x22c444471b8e36 0x27944ec88c49113 0x23160c884e51376 0x135426781511279) (w 0x1d4e15b8752927b 0x263e019803504c5 0x26461e383af1379 0xd4a4bbc16d12ed)))) (q (q (q (w 0x132a1a9c7ed005e 0x24dc13247ed8646 0x1d424d1c1ff0406 0xc8c1f047518322) (w 0x64427284cd0c52 0xeac1d780c687c3 0x1aac1c78616934f 0x1c3a1c7c53f0c0a)) (q (w 0x1b4c2f8470f8b96 0x10261d884088da7 0x25e6273832512f1 0x6624dac17d0b21) (w 0x137443449b78292 0x26ee05786f090d3 0x6324dfc6150d11 0x10f42f849e5809a))) (q (q (w 0x25ec07149e78baa 0x14c30d869093e7 0x224471833d0726 0x14e1e5847301ca) (w 0x132219ec5370acd 0x1a44506461b840e 0x27aa348c6170f0e 0x14a471c8950efa)) (q (w 0xa2a4f5c0e5003a 0x8440a941db83b6 0x281e29085e4940b 0x6fa504c51d0bc9) (w 0x15b2506c04f09de 0x6044194a138a5e 0xc7e014831e9067 0x2276135889d0bdd))))) (q (q (q (q (w 0x27ba431c5c710c5 0xbc42634a158756 0x29c3e04a1785da 0x286602781bc8f83) (w 0x1ed208ec11d024d 0x27e2093c16502b6 0x20fa4fcc015001a 0x109c503483f8b92)) (q (w 0x1dbe3b780e2940f 0x20250dc39d04cd 0x55201dc03b01aa 0x171c2b94155841a) (w 0xf9e2df83e6841b 0x135a2b9c5c10d81 0x13c44fa44d7807e 0x962ca80248d83))) (q (q (w 0xdf2436c5b910d9 0x16e450a437d806e 0x221601f888493eb 0x12ea169c3f505a5) (w 0x171c13c44bb8b2a 0xb3e14082ce84f3 0x1ef20e7c011039d 0x13843a845958b6a)) (q (w 0x1d46004883289c3 0x249a078c1b301e1 0x16e44bc47bd85e2 0x23162da88c49067) (w 0x1a421c7c381071d 0x13ec169437b86f6 0xb3e2e182ce85a7 0x22fa270c5bb09c1)))) (q (q (q (w 0x16ec1f0469189d2 0x414411826687c3 0x15ec1334105820e 0xd3a07fc0ff0206) (w 0x24dc43740398072 0x3b40ed41078b6e 0x1d542eb874281db 0xd3e29084a883b7)) (q (w 0x15ee01b80350995 0x22fe27184dd0f1d 0xbca493c04713c9 0x12d41068937805e) (w 0x25e624a84f110be 0x98a24bc4971381 0x41e0608107131a 0xf62131c4a70681))) (q (q (w 0x2ac179498d8762 0x21ba016c3cf005a 0x1b4c3f8497392e6 0x16dc44e46d38bae) (w 0x25ce0608972913b 0x11c24e0c52d0969 0x25724cec365133a 0x64c3fc495d8882)) (q (w 0x27961328267032a 0x242250ac5030ad5 0xcb439b4909883e 0xcf42f64a1d8e7a) (w 0x12de4ac84b6867b 0x213218fc375063d 0x25c425449598236 0x25c648487bd095a))))))))) (q (q (q (q (q (q (q (q (w 0x27a250fc0610135 0x16bc4b241df83be 0x287e1158a1e93d3 0x158a479c10111e5) (w 0xd42510c52d09fa 0x16f44b9406180c2 0x90c122874092e7 0x28961d188449447)) (q (w 0x27ae21089eb0795 0x261a131c32b04c5 0x5bc4d8417182e2 0x5dc0e849878a46) (w 0x270618d89c09363 0x15b2340c2530d01 0x27142a04a278a5a 0xd9c25443818702))) (q (q (w 0x27de08089f6938b 0x16bc19284e30995 0x28ae16c88ca9453 0x284a146c28d0e35) (w 0x6740e7471b89fe 0x284e27687b8839f 0xf641eb80c506f9 0x28be22083dc945b)) (q (w 0x2822518c3a30ad5 0x139c50c45cd8b9a 0x12c09480e29413 0x1ede21c87b69433) (w 0x2442519c5d10b05 0xadc36949118bae 0x6d60da89b6946b 0x1c243bb87bb0ee9)))) (q (q (q (w 0xfc2d787368eef 0x22ec14c86f0936f 0x220e2c28882946f 0x9a41328109018d) (w 0x16c17f834e818f 0xd0a02dc3b30762 0x18841c68007008e 0xf92440c8810fb6)) (q (w 0x218a066c3c1019a 0x1521e0c4f90976 0x175c2c1405582fe 0xc820bfc03f048a) (w 0x44a122c02906ea 0x20041cd41138826 0xa042e480d10fb2 0xdd624a88488643))) (q (q (w 0xe6e43885e30c89 0x9a410580c31101 0x15fc249849113b2 0x28a421d84cd0886) (w 0x16bc0c883251066 0x23c0df43e589de 0x104e094804908e6 0x10ee0f681ef1419)) (q (w 0x32221c39108d9 0x7722d7c5270a5a 0xa2c2f7850d126a 0x92c2e5826b0312) (w 0xb42145c2b70b6e 0x20ce17482e3058e 0x1a0a424c39108e5 0x24d620c88818a36))))) (q (q (q (q (w 0xe2c2b088b308e1 0x15942b4858f0872 0x158617289850a9a 0x108c23981290c2d) (w 0x10f4222838f0c0a 0x1f72355c53f0d56 0x10742f247dd8bae 0x8dc2b045cf8b9e)) (q (w 0x22ce0ce89b08ac3 0xb3a4c2c057133d 0x170c41c814113a2 0xb3e13e823d0ec6) (w 0x1a123b1c3f51141 0xa0c0ec483982e2 0xfec4a841d980c6 0x1d8c3f981409143))) (q (q (w 0x1cf24a8c06301a2 0x28c089473d8ece 0x79600b81e48147 0x37a35ec2950d79) (w 0x11ca3b3c0bd023e 0x1314134499f8252 0x202400f84a89363 0x27ce09489f293a3)) (q (w 0x6ea457c04f115d 0x2182043c1b9010e 0x1af43ab4a398832 0x260088009001e) (w 0xa12007c41f1255 0x4617282e3045e 0x107e11e84ff0ad9 0x1cf235ec5270ac5)))) (q (q (q (w 0x1ec439e44f189e2 0xcc625f83308f63 0xcca1c4c4bf0711 0x125439e4333897e) (w 0x126e24d873c892b 0x1cf22a4c5490e79 0x135439e44cf899e 0x1346268873c89ab)) (q (w 0x1cf2269c4d30e79 0x12fc0d844d989b2 0x6be25f81ae8363 0x1cf21c2c4bf0709) (w 0x13cc39e44f789ee 0x171e2e3873c89e7 0x1cf2282c4bf0a09 0x13e439e44fb89f6))) (q (q (w 0x17162e2873c89f3 0x1cf22dfc5bf0e79 0x127439e41a5834a 0x150e2a1873c893b) (w 0x1cf22a7c54f0e79 0xcb439e454b8a96 0x6a60d4873c865b 0x1cf20cfc19f0e79)) (q (w 0x6ac39e41a38346 0x2016402873c8357 0x1cf241ec83d0e79 0x22d439e43a7874e) (w 0x12e625c873c916b 0x1cf238ac4bf0e29 0x247c39e491d923a 0x2336466873c923f)))))) (q (q (q (q (q (w 0x1cf247ec8fd0e79 0x21ec39e482f905e 0x24ae4be873c90f7 0x1cf242fc85f0e79) (w 0x189439e497d9306 0x20b6416873c8c4b 0x1cf24a1c9430e79 0x207439e482b9056)) (q (w 0x15462a8873c903b 0x1cf20eac1d50e79 0x12fc41446c18d82 0xb4e169873c9053) (w 0x1cf2106c20d0e79 0x201c39e49839406 0xf9e1f3873c900f 0x1cf2368c6d10e79))) (q (q (w 0x9439e44bb8976 0x9e613c873c804b 0x1cf2147c28f0e79 0x265439e493d927a) (w 0x218e431873c932b 0x1cf24bcc9790e79 0x227439e4107820e 0xf061e0873c913b)) (q (w 0x1cf225fc4bf0eed 0xe8c030437586ea 0xfcc38b40618a06 0x1c5e2e4885901a2) (w 0x11ba39ec3ed07bd 0x23a2081c4450206 0x9fc0104777864e 0x1a42010c23101a2)))) (q (q (q (w 0x24040423182ce 0x1a4600487c48103 0x89a116c0090459 0x2440742278012) (w 0x203e00488a28f8b 0xbda088c0090221 0x243fd42f78012 0xd76004835c8ff7)) (q (w 0xbca17cc00905f1 0x2411a42f38012 0x8ae004822a846b 0x22e2417c009105d) (w 0x2441648598012 0x228e00488d8905b 0xb4245cc0091351 0x240a042d18012))) (q (q (w 0x9e600482788283 0x287a46cc00912f1 0x2436948e98012 0xb6004802c8da7) (w 0x24da4bcc00913e1 0x2451a49378012 0x158600485609353 0x2542167c009059d)) (q (w 0x2441949518012 0x2600489229067 0xea419a8403079d 0xf741ec89f306fa) (w 0x257406082bd057e 0x6f21d4c44108ca 0x3820f4c1bb03d2 0x229c13949238176))))) (q (q (q (q (w 0x1fc248ec1a9123a 0x33c13849f18182 0xba4120880e9407 0xb3a50fc27f05c6) (w 0x17440742cf8592 0xb140a04a358782 0x219a51dca1f05c2 0x12ec3d882770082)) (q (w 0x3aa13bc1a50b8e 0xfb440244bb8282 0x219e27c84d2900b 0x33251ec5490bfd) (w 0x4cc11640cd865a 0x152430041339476 0xa0c4454a3b8b7e 0x209c40783c09117))) (q (q (w 0xf060d2827d047a 0x266c495822d1059 0x20b61258a32904f 0x200a495c53709b1) (w 0x140c4cb499b89fa 0x1ce64708738932f 0x1fca3d8ca350f61 0x211e0a081a1108e)) (q (w 0x882470c32309a9 0x4760458655023a 0x149232ac2b71139 0x23cc4cc48399072) (w 0xe342118472913b 0x434211896e91e7 0x8f4445410d91aa 0x1d6e14a875a9117)))) (q (q (q (w 0xdd246ac4ef1205 0x1352481c5a502fa 0x1ce24b7c5c5065a 0x4fc39c43f787ee) (w 0xfe61fc8738827f 0x1ce223ac4750e71 0x4e439c413d827a 0x10ce21987388273)) (q (w 0x1ce221ac4350e71 0xe6439c44318862 0x115622a87388733 0x1ce2228c4510e71) (w 0x116439c445388a6 0x115e22b873888b3 0x1ce223bc4770e71 0xe7c39c447988f2))) (q (q (w 0xe861d08738873f 0x1ce223ec47d0e71 0xff439c43a5874a 0xfc61f8873887fb) (w 0x1ce21f9c3f30e71 0x11ec39c43eb87d6 0x5160a2873888f7 0x1ce2215c42b0e71)) (q (w 0x113c39c442d885a 0x4d609a8738889f 0x1ce2098c1310e71 0x50c39c4147828e) (w 0x121e24387388287 0x1ce223fc47f0e71 0x120c39c44818902 0x121624287388907))))))) (q (q (q (q (q (q (w 0x1172230c46508c1 0x11941c3445d88ca 0xe0e2328382870f 0x1012201c4650805) (w 0x11941ff440588ca 0x119627f88c887ff 0x20ca1cbc3971441 0x9fc4a8473984fa)) (q (w 0x1f762db87dc9067 0x332464c5b71221 0x140c44540cd87ea 0x1ee03d88e89117) (w 0x27ba474c5b5145d 0x9fc09949118b72 0x1ec614187b08267 0x412423c283108d))) (q (q (w 0xd644e041058b6e 0x22be27388ae92a3 0x25e207fc10101fd 0x404515497985aa) (w 0x2616a80088203 0x19a22dec5bd1459 0x16dc36946698b66 0x16ee2dd89e48da7)) (q (w 0x121a13bc4f904ed 0x15aa4ccc3fd028a 0x2706040822d0a96 0x11fa4f2c39f0ad9) (w 0x1cf204bc481012e 0x1d6c398473d865a 0x103e20784108e63 0xb8c17482c70469)))) (q (q (q (w 0x15fc12f84ca8823 0x4ce0998a1e84bf 0xcba3adc80f04e9 0x287e4ca81a510ba) (w 0x1c5e42882c70e2d 0x1fe23e6c7310f99 0x1cc431147f98e62 0x1a1639886848c47)) (q (w 0x1e230fc7310c3d 0x1cc431040798e62 0xa6e398829a8c43 0x1a2a30bc7310c2d) (w 0x1cc4349468b8e62 0x184e39886128d27 0xd5a305c7310c15 0x1cc429243578e62))) (q (q (w 0x1f6e39887da8a4b 0x1ba247bc73111ed 0x1cc409646e98e62 0x231e39888c6825b) (w 0xbfa0c6c7310319 0x1cc446542ff8e62 0x1836398860c9197 0x258a3dec7310f79)) (q (w 0x1cc447149638e62 0x249e398892691c7 0x1eca2ddc7310b75 0x1cc44b847b38e62) (w 0x21d6398887492e3 0x16a080c7310201 0x1cc41f2405b8e62 0x1aae39886aa87cb))))) (q (q (q (q (w 0x20e208ec7310239 0x21409647318e62 0x19c6338830a825b 0xc2c41cc6730d09) (w 0x17141dc873c9443 0x28ae14b87068e7b 0x1af2516c5bf1479 0x19f434e46bd8a86)) (q (w 0xeec21586ca8cfb 0x169424b80a4945f 0x51c09a89c0814b 0x1a96352853e9383) (w 0x15aa148c2910ee1 0x11543014a338456 0x140c4f24a358b82 0x14c429486b293cb))) (q (q (w 0x28fe09f82e4947b 0x1fe238fc2a30e3d 0x1b640b2821b043a 0x64402788af1412) (w 0x8761d284848437 0x202457c39f06a9 0x15a2520c135028e 0x3043144a43844e)) (q (w 0x7da522c19109ca 0xe2c4b34a05940a 0x2116119884492cf 0x291e40781470e71) (w 0x16ea334c4410cd1 0x203c1704a498106 0x12d41b685629497 0x2936271895686db)))) (q (q (q (w 0x228a1e5c4290795 0x10a62e4880f1156 0xe7c09c83fd090d 0x1e060b687808273) (w 0xc26184893912ed 0x99405c8189000d 0x1dda451c39d1436 0x2f431187f90cf6)) (q (w 0x5a43ff47778182 0x24e6309869c9157 0x4b606f812d01c1 0x9f411e8a4705c1) (w 0x250610f89409437 0xb9a523c4411111 0x50416f4a4f828a 0x8f427c84d30346))) (q (q (w 0x25120d1c5370506 0x8824a2c441148e 0xcec0de81bb024e 0x187c31184710ca2) (w 0x1bb427789451196 0xf6406182610346 0x36c16a89ef07ae 0x1bdc19a83d1065e)) (q (w 0x16ac22089c90d6a 0x204415f82ab127e 0x6f40f48220824f 0x56c4de82a88347) (w 0x68c02387b5029e 0x49c29f857d0a1a 0x19443548963127e 0x1e431183650cbe)))))) (q (q (q (q (q (w 0x2514465829b0c3e 0x30c12e82610db6 0x13bc3d384410182 0xafc35a86f707ca) (w 0x11e15886f5057a 0x13c40df816d0dfd 0x147c37f41278442 0x1aa429f812709e2)) (q (w 0x187c03c818d0ca2 0x49e37b89270d6a 0xc3c0b587b90551 0x1ed430a865d0cee) (w 0xd140df8367003e 0x49c1c88a470886 0x624493853709a6 0xecc134893f030e))) (q (q (w 0x17d42c085790afa 0xafc15e804707b2 0x1e9c22085b10562 0x1ad437b83e509de) (w 0x11e1e88335065e 0x11b4093c52b0689 0x9941048927071e 0x17542e980c50186)) (q (w 0x20443d6856f1046 0x1bdc27783e5008e 0x11e22085b10d6a 0xf5c194867b0d49) (w 0x20442b785790ba6 0x234236414f8882 0x53c4bd812682b7 0x14dc19184d309b6)))) (q (q (q (w 0x13141c7846d030e 0x994104857907ae 0x174c3d680c51046 0x263c1e887830ade) (w 0x11042d888110baa 0x1440018198824f 0x19241b38345124e 0x1e42de89630c32)) (q (w 0x136c23681270c3e 0xc8c26284d3071e 0x9941eb81870412 0x15e42ea85d30a6e) (w 0x15bc41180c50186 0x263c3c187ad1022 0x257422083d10b62 0x1cbc450873a80a3))) (q (q (w 0x31639a86df0e06 0x49e2bb84c3127d 0xf5a0a7c3d30bd1 0x49e220857d024e) (w 0xf620a7c14f04d1 0x1a0c6c58104ba 0x6dc11081650db2 0x9844ad84d282cb)) (q (w 0x56c23741b7830e 0x6fe1fd86ca82b7 0x1bc405783a90dbd 0x207c28d8683084a) (w 0xf442d8849509e6 0x53a110c3150b4a 0x6442728127031a 0x97602884410b62))))) (q (q (q (q (w 0x6341ee89b1127d 0xccc12e80c50182 0x14422083d10b62 0x24d440f40c58b96) (w 0x31424a84f30442 0x31624f83350786 0x20544f4815b06f9 0xeac210818d0b2a)) (q (w 0xaf415f84410b62 0xdea110c5cb00a2 0x1734341815b0a42 0xe3e05786de8653) (w 0x13dc0db82690182 0xea629b818d0a72 0x53c13084c507b9 0x1440c6812709ba))) (q (q (w 0x1812130c5b10882 0x98439582bd0752 0x109420e84230de2 0x11042d8893f0652) (w 0x172c02882bd057e 0x88439a80c50e76 0x31639586bb066a 0x1f6a114c2290281)) (q (w 0x3d4283838d0812 0x1f24092868308da 0x3d62e58441084a 0xe34060898d0fb5) (w 0x56c23685071196 0x11042d8868308de 0x14415e82bf0562 0x1c0c509873a824b)))) (q (q (q (w 0x6dc15484f909e2 0x304284853904d2 0x23dc46587db0cb6 0xaf415f82b70562) (w 0x14dc0c686bb0e56 0x6dc094838e836f 0x108c20e86f10882 0x3d409284210e6a)) (q (w 0x24fc02882bf057a 0x31439785b10b96 0x1b7a0dbc72b0d76 0x1bc40db80af10d6) (w 0x3d409284210e6a 0x24fc02882bf057a 0x1aec062872f0b96 0x11c37640c58e56))) (q (q (w 0x494210875e808f 0x53a07ac051056e 0xdf409384c1098a 0x11040c682bd057e) (w 0x110406089f307ba 0x53e33d8684824b 0x38447b8045000d 0xf641d989f3024a)) (q (w 0x52444240458882 0x1ffc37180c1008a 0x23fc3878051056e 0x11044d5825b0486) (w 0x3d2022c0c50b62 0x96c12188ff0e1e 0xa942d884411356 0x8843af40f5818a)))))))) (q (q (q (q (q (q (q (w 0x3d602882b701ea 0x11ba092c283112d 0x3d20a4c15b1196 0x1b020c6c045015e) (w 0x1bb435c86f904ba 0x4940c686ef008e 0xa9402280f50546 0x1ffc02882ab018a)) (q (w 0x11e06289fd018a 0x3d602882b10ea5 0x11c07a81370de5 0xa9402882b7008a) (w 0xe7c2b14045818a 0x14645d86f0808f 0x121a07ac3990905 0x6de1fb818d873e))) (q (q (w 0x67e24e819f12dd 0x8860a183a10909 0x1ec212ec3bd05ed 0x19a434a426184f2) (w 0x1f64054869f08be 0x10e44d742798662 0x17440782de8653 0xe362d6892c86fb)) (q (w 0x211a1c7c32509c6 0x1cea114c7390452 0x203c13843a189fe 0x8a414081c300ba) (w 0xea63f984ba8387 0x2a422f81750e39 0x1e2c39782290056 0xef615187208767)))) (q (q (q (w 0x19a21e9c02b0451 0x121a1ebc2610502 0x293c40783a5004e 0x8a40e4828102ea) (w 0x8744074027828a 0x118c1ecc145149e 0x2624057802706ba 0xa041eb814507f2)) (q (w 0xcc43ec82290392 0x9e2f380a904c2 0x1a7c39b81750779 0x1f641d98229004e) (w 0xf4c05482610662 0x1ea44c3873e804f 0x5d40bb82cf0e46 0x1a520e4c2610452))) (q (q (w 0xf4c01381c9059e 0x286a013c3b30152 0x20643cb879d0cd2 0xa0412980cb10ba) (w 0x5d438f41c984c2 0xac11487350d4e 0x7141d980270392 0xa041d440278452)) (q (w 0x9e281802682eb 0x26243fd82d11019 0x50414083fb00b2 0xc8419980a90aa6) (w 0x61c1c7405984c2 0x20340eb845f0d3e 0x5d44c480b705a2 0xc842a981410502))))) (q (q (q (q (w 0x71602c80a904c2 0x98414082cf04f1 0x16602c81c507f2 0xb440e2c2c71405) (w 0x8a41408151101a 0x8a4015805882a3 0xa0416f405982a2 0x1d7a13cc1c10393)) (q (w 0x1cd405386fb0526 0x54402c83d30d4e 0x50413c4027804e 0x1c9a02cc2290342) (w 0x6743e08151946e 0x286c03083fe84f3 0xbd41ae82f70e2e 0x9e445d80a7126e))) (q (q (w 0x16440782c904da 0x8a414080eb0056 0x5040ce80270786 0x5040e440598342) (w 0x70402c826f0342 0xffc50d40598452 0x16401383c31116 0x203c1d2848680c3)) (q (w 0xf6452784630816 0x7141688145059e 0x3ae03080590502 0x6763cf87890f19) (w 0x67444c87fd0f25 0x9842d68159059e 0x71416881d709b6 0x5d405b80590502)))) (q (q (q (w 0x5dc01380eb00c2 0xb440eb85030452 0x5de02c8281038a 0x5dc01588650d3d) (w 0x1840ba80cb01d6 0xe1a013c0270452 0xac1f982c906ba 0x9c440085a107d2)) (q (w 0x20fc42e833102ea 0x9c41980d10b92 0x9841408059038a 0x39c1be40278452) (w 0x9c0e382810386 0x15c0bd40278452 0x9c4a787728057 0x9c1b087f480af))) (q (q (w 0xa042e480d11002 0x253c0138729129e 0x262c378405780ae 0x2c405486ac80b3) (w 0x18c1fe88ae80c3 0x39e17d833e8197 0x265a075c32f09b1 0x140c06541758466)) (q (w 0x203c16888908197 0x12120bbc27d058e 0xe8c03d417b8872 0x67652082e680f7) (w 0x70605080c1076d 0x70e1d5844110f5 0x232a0bdc17b13e9 0x1b5c4e4815b0206)))))) (q (q (q (q (q (w 0x67a0e3c43d0baa 0xe7c23f419f89f6 0x127427b896e8393 0x8240cb42298352) (w 0xc9c0cbc4c70996 0x9b64d0871884c3 0x5da137c2510b45 0x3920bbc1a509f6)) (q (w 0x13bc47642718236 0xa0611682e484f3 0xa4e2f1899110e1 0x1ba2167c4271185) (w 0x13943e9432191ee 0x8640de433f8b62 0xd8611688b686bb 0x24421a7c34f12e1))) (q (q (w 0x45c22e437d8872 0x191c31143878c02 0x1a220dac1b5071f 0x1ef42c184ab0bee) (w 0xe8e2e586830846 0x17342f285210d15 0x1f6c29c89aa8753 0x178c1d143b388d2)) (q (w 0x7407243a3883a 0x1114087401d8616 0x77a1dbc0bd020a 0x188c326800702e2) (w 0x22143fb81090c42 0x142c49241df8486 0xf4e1fb8a2e877b 0x16a190c0070641)))) (q (q (q (w 0x21c3bb405b8afa 0xe74105815f04d2 0xc9c33c88a3000e 0x644270881b0e66) (w 0xeda1cec4eb0b62 0x195208fc11f057e 0x172413743b78bae 0x1c94062873687af)) (q (w 0xf663dd8702818b 0x6a42e3891f01d5 0xfac4d440eb893a 0x15141c389288353) (w 0x1a8c21f8692870f 0x8243c385410702 0x122c2bd87ab098e 0xffe105861a87f7))) (q (q (w 0xf6a1e2c41b0789 0x101c238409f813e 0x101e21e895e87b7 0x1a4a1edc3db08e5) (w 0xfac3e84409877a 0xec405f87da8837 0x2fe192891107ba 0x12c1a1808d01c5)) (q (w 0xbac41c830e811b 0x6a61dc81a88763 0xdee0ad89c906f5 0x9b20c2c2270309) (w 0x13b43a44227846e 0x6940ea4237809e 0x230413641a5943e 0x27240ad862083ab))))) (q (q (q (q (w 0x16ac22485f0887f 0x3c49c86388887 0x1a2c33582c088bf 0x1cec274872e893b) (w 0x130614f87288977 0x6c2012c02510c5 0x1f404a84c3901a 0x15ac1b883830132)) (q (w 0x2660be826c812b 0x5c006801505e9 0x5e60bc826c85eb 0x15b424184530459) (w 0xe7c4cc44c59382 0x134c205848489a7 0x13b61cf83fd1382 0x1cd2284c8870e7d))) (q (q (w 0x16fc413450b8546 0x41407f810e8a3f 0x3fe22282bf0216 0x416280817d03b1) (w 0x21a2085c4ff1369 0x10ac3b5410f8b5a 0x14ae297826c82fb 0xc1e183889b140d)) (q (w 0x163a2a0c2990dc5 0x8e4136455388aa 0xdb6296836c8473 0x24aa012c1770049) (w 0x5de13585ef030e 0xf822bcc3ff0c19 0x6e22cac5cb0fae 0x1b8a0f7c1ef03da)))) (q (q (q (w 0x23bc4a545a19236 0x1e448645a39412 0x174e045884c8b7b 0x174c2de82db1099) (w 0x2f401984e50436 0x10c48545d38402 0x19e433f80070c2e 0x80405e85d3064e)) (q (w 0x13940c880330b46 0xcfc26687af0926 0x16c43998629142e 0x29142d0819109ca) (w 0x283c39d40bd8b42 0xf822e9c4e10b47 0x10e4508876107de 0x2444380451356))) (q (q (w 0x2f42d881370ac2 0xa5427287af0556 0x27ec45d85d30a5e 0x1cfc4ef872687df) (w 0x1ebc15581510ac2 0x174c136852f09ca 0x54613683ef0e52 0x1cd21aec04106b9)) (q (w 0x21e415383ef9376 0x58c19f857d017a 0xa5c463416382a2 0x54431481090066) (w 0x58c0dc8201010e 0x174e27287af0322 0x215419c842306d5 0x101c2f683270d16))))))) (q (q (q (q (q (q (w 0x185c33f85d3008a 0x21c10081ed03d6 0x5440f481630372 0xcc2d884cd142e) (w 0x1ebc0c886290212 0xcfc248857709ca 0x5462268470810f 0x1340a8867d064d)) (q (w 0x6f2026c9410112 0x544193833b05ae 0xa6c30b869d0cfe 0x64427282d9009a) (w 0xabc15881090066 0x64431485b1099a 0x13627287af010e 0x6f43da897b0c45))) (q (q (w 0x187c4ce408991de 0xf54044821f05b6 0xabc02683e50186 0xcc0848493010e) (w 0x285c19f84cd0f5e 0x64427285b10c52 0x21e27287ae809b 0x1332044ca110e69)) (q (w 0x1cdc39780c3864a 0x1bd409c876c82c7 0x5143e1413981f2 0xa9414e81390373) (w 0x644061804d017a 0x16c427288bd0556 0x15b209cc2a304da 0xe7c27e835506ba)))) (q (q (q (w 0x14bc09c878b07fa 0x13405e82a304da 0x16c427281910186 0x7ac09c879883d7) (w 0x1f0a09cc33f0916 0x13405e87750f4a 0x22f427082ab053a 0x2f41fe839f11ae)) (q (w 0xaac3e141eb809a 0xa743b68145117a 0x16c427281910186 0x4e40f580bd009a) (w 0x30c151826c8187 0xa740dc87728187 0x13405e88bd0556 0xccc06182a304da))) (q (q (w 0x1cea09cc7370187 0x1cd20dcc0c309c2 0x235c20c82fb10b6 0xff41cf84d3069a) (w 0x6e424f81630fc2 0x2f40c884e50b62 0x4e40618333009a 0x58e4a787288273)) (q (w 0xa02061c1390186 0x17b414e8779028a 0x15dc21c845508ae 0x21c155833f07c2) (w 0x13406183f30b62 0x244c3934139817a 0x16c42ca41b98272 0x2f402680c307e6))))) (q (q (q (q (w 0x17741b7876a83d7 0x28d424084850bb6 0xaac0f5873f08aa 0x4e406183f3010e) (w 0x1ca405e804d028a 0x204a043c1390372 0xa5439f40bd855a 0xb92061c19104d6)) (q (w 0x163c22c89a1046a 0x259209cc915028a 0x1dcc21c83ab1016 0x6e629b85530b1e) (w 0xeb44d386310d15 0x14dc09c80c283d7 0x92c3df82ab010e 0x1b6c06086fc8273))) (q (q (w 0x115422c8235147e 0x16c40dc81ed8b1e 0x4fc3e141b98a6e 0x9b40dc80bd0e02) (w 0x1744155824b052e 0x244c04381390532 0x1efc0c8826904d6 0xf8a09cc5b10496)) (q (w 0xee41f585c108aa 0x1b6a0dcc7710ee6 0x163c22c822d147e 0x7b44d0421f8dca) (w 0xa6410f80c10372 0x1efc15589130a6e 0x6441258269016e 0x1f0c10d826c8373)))) (q (q (q (w 0x10cc09f80c10d8a 0x2f43ce88df09ca 0x9ac04381b90dd6 0x1efc155819104d2) (w 0x96c2e887430496 0xfba05ec1390b62 0x2f40dcc299052a 0x222449040bd8272)) (q (w 0xbc426541398092 0x13c0d141ed85da 0x187c32b868d0726 0x11c41b2813900f2) (w 0x59209cc191056a 0x18840de81bb0cae 0x59609480dd00f2 0x1ccc2c784390272))) (q (q (w 0xacc48980870a6e 0xaac12d88ff04d2 0x2f412587bf056a 0x16c4272819103da) (w 0x21404581bc8437 0x86c48d40859196 0x64427281648117 0x10840e0840882cb)) (q (w 0xf6c34d86990846 0x86e060815108e6 0xe04024808f1241 0x86c23385e50a0e) (w 0x1ccc2e881650272 0x244c043808b0dd6 0x23fc134826b0566 0x92c3df82b504b6)))))) (q (q (q (q (q (w 0x13940c881ed017a 0x244c4fd408b8b62 0x22e0dc808a8273 0xde44d0851b0ac1) (w 0x4e40458a370ba2 0x1efc15580bd0186 0xd842f8408b8496 0x9b205ec43908ae)) (q (w 0x82c3fb40c383e2 0x25e413641398412 0x6c02941658546 0x14e46e842101ca) (w 0x41e4b98323020d 0x9b20dcc04f03d1 0x60413641e98466 0x7c6298826c8303))) (q (q (w 0x9b210fc52904d9 0x7cc13641fb83f6 0x1be037826c83e7 0x9b20fbc1f704d9) (w 0x54c13641f583ea 0x60e0f3818282a7 0x9b2117c22f04d9 0x78c136406d80da)) (q (w 0x1ce0f3807283c7 0x9b2112c22504d9 0x1ac13641e183c2 0x8ce3f3826c80d7) (w 0x9b2140c7c704d9 0x8d413641118222 0xab63e1826c846b 0x9b20fcc1f904d9)))) (q (q (q (w 0x14cc13642af8ed2 0xad60f388168563 0x9b216bc75104d9 0x79c14642d988ca) (w 0xa3638d826c83cf 0x9b20e7c1cf04d9 0x250c13642db8ac2 0x46008826c8673)) (q (w 0x9b219dc6d104d9 0x24136433f8d82 0xd5625c826c8013 0x9b21aec90304d9) (w 0x281413643618822 0xdae422826c86cb 0x9b21b7ca3d04d9 0x5d413643819486))) (q (q (w 0xae015826c82eb 0x9b20c2c18504d9 0x42c1364105820a 0xdcc1bb83ce8217) (w 0xdce09488f684db 0x125a1c9c2990e15 0x176c1c343ab89fe 0x130c0eb438786be)) (q (w 0xf3e273895683af 0x4021eac1f10cd9 0x11bc0ad89c9054e 0x10842e584411022) (w 0x9f4011819c8203 0x289a0cec23d09fe 0x2ec06f43db8732 0xe740c8878087c3))))) (q (q (q (q (w 0x9f413b439d89d6 0x253c4fd4277847a 0xf9627888cc87c7 0x271c10d8a230e4d) (w 0x80c01b85bd0252 0x13c50488d5120e 0x15941c584fd0eb2 0x22c0f685370ad2)) (q (w 0xf9402684e50322 0x14ac1f182d5044e 0x80e2d8825b0a12 0x86e39388730ec9) (w 0xde01b881b0da9 0x1fea10dc08b0435 0xd241a5800d002a 0xdc41c385dd0f36))) (q (q (w 0x260c28f88b50aa2 0xd262df854909ee 0xaac490811b0559 0xe1e0f889f88697) (w 0x1f142b983e705b6 0x1ba443780830f1a 0x1d64125877b0b62 0x15240d982270692)) (q (w 0xb6c2ee838687cb 0xf941558a3b07ce 0x1d640b682990df2 0x6cc11383490f1e) (w 0x46c47385bc85b7 0xd2c15688890402 0x10e4155890705aa 0x8062a482ab0b1e)))) (q (q (q (w 0xd2e16d89590559 0x89c0d982850d21 0x1bdc12586e8870f 0x1b1c51643e58de6) (w 0xf9e4b482990872 0xf9c37f816d07c9 0xb2c0418239070e 0x13c100834b0f8a)) (q (w 0x16c412d80db05b6 0x89c1a48a010a92 0xacc2de42018366 0x1bcc35a8a0d0f2a) (w 0x20c11c83e70df2 0x16f216dc5490b62 0x1e54159834b9112 0x1be437986b5141a))) (q (q (w 0x1f142c7843912d2 0x152416a85b105b6 0xb6e0d982270692 0x80416d82851171) (w 0x142406d82270436 0x806101825b0366 0x279c21e89c90c19 0x2409b86e28407)) (q (w 0xdfa10dc2a3052a 0x1a4c21f873110e2 0x1a14123803f0206 0x77c0c9853e85b7) (w 0x1e4003860d0d52 0x101c105843f02b6 0x40c16d89e7087a 0x7fc2de4079807e)))))))))) (q (q (q (q (q (q (w 0x77e1c88279141a 0x442105c5d90d91 0x1fea029c0530236 0x13ec031819f019a) (w 0x4161178104833f 0x217a16dc3b91009 0x10c424143498a56 0x78e0f181f886ff)) (q (w 0xb920fcca4105c9 0xab2136c26d08f6 0xa0c38143879482 0xf9e152872687cb) (w 0x14209fc13f00a1 0x7840ab4407854e 0x10cc0284157834e 0xfd42e2819e834f))) (q (q (w 0x10260ae87fe833f 0xb6028825d0059 0x1c4a057c0af00a1 0xa64383425d808a) (w 0x3bc286890e8823 0x112c34c86330d26 0x277439444338496 0x15dc1ff856e8897)) (q (w 0x23fc0a489c90a7a 0x172c1bc850a87ff 0xffc2f588bc889b 0x1cda026c0ff009a) (w 0x1144e140ff8546 0xf9452740ff81fe 0x115e0a288b087ff 0x88a1ecc3d90e75)))) (q (q (q (w 0xadc36942238926 0x1694218883488cb 0x10a613e842888f7 0x5da0d4c5b10351) (w 0x5de2c9859d0bae 0x162c1df85af11b1 0x8a4066882b05ee 0x142114c5c7065a)) (q (w 0x10bc02840b38166 0x10be2e5893e877f 0x101a249c2970dc5 0x11450e4407885a) (w 0xa5c39344978e4a 0x60c2e3826e8973 0x6fc0588725081a 0x1b7c1dd83a70b4a))) (q (q (w 0xcfc41b83170ed6 0x60e18a85a5092a 0x12020dfc1550a31 0xe940408453079a) (w 0x290418d842b098a 0x1694403854b0a86 0x36c10d88ba84df 0xfc422784848437)) (q (w 0xda61b485e48637 0x21f21d3c23d08ad 0x115428443bb8b36 0xc401a81ba879b) (w 0x25442ce847a889f 0x13f446b831705ea 0xf4c1fb8315073e 0xa9439a43158b4a))))) (q (q (q (q (w 0xf4e1c281f4862f 0x1afa229c38b0701 0xce0198035110a 0xd6e2d2835b12a1) (w 0x16ac49982b90bdd 0x114428444558bae 0x26541e8832e88a3 0x1724340405780ae)) (q (w 0x3362e280cc88f7 0x42a0e2c27f0389 0x9c011410b8a56 0x8fe11f8a248047) (w 0x1af2146c1e90519 0xff411044c389e2 0x9613e80248443 0x78a0abc17902ad))) (q (q (w 0x15d412f41e386be 0xf161d683c484bf 0x28820f5c2ef03d5 0x16e41e744c585d6) (w 0x139e2dc8a4c879f 0x692093c5b3024d 0x109c183405780ae 0x676013819c834b)) (q (w 0x17b2183c2bd1345 0x108c1b444278b56 0x141e24589d086d3 0x4b228cc2511239) (w 0x16d4080412d9126 0x10fe081843e8203 0xfea22fc8a908bd 0x13d405f43fb89be)))) (q (q (q (w 0xfb61f687d4817f 0x142226fc5c30a11 0x176c28444f58b82 0x14a62ee85088a3f) (w 0x1422297c5bf0a11 0x152428445318bfa 0x14fe2a285088a67 0x14222a2c54d0a11)) (q (w 0x17ec28445498bf2 0xb2616485088a9b 0x142222dc45b0a11 0xb3428442cb8596) (w 0x153e2a78508859b 0x142222cc4590a11 0x180428445518b1e 0x158630185088aa7))) (q (q (w 0x118a284c5ff0a11 0x179c1c444638bce 0x11862f384608713 0x1422b7c5e70bbd) (w 0x10dc02840f781ee 0x1be0378050886f 0x142055c0ab00a1 0x4dc02840a7814e)) (q (w 0x4ee09d8050826f 0x142056c0ad00a1 0x1ac028406d80da 0x4be097805080d7) (w 0x142216c42d00a1 0x4f40284435886a 0x4c60988050827b 0x1c2028c0fb00a1)))))) (q (q (q (q (q (w 0x3cc039407181e6 0x3ce10f838080e7 0x120a07dc22b1429 0x20209ec13d085a) (w 0x25e24080970262 0x1cca037c06f03f5 0xf341974131830e 0x126c2a7850909b2)) (q (w 0x15ce47188708457 0x7ea2bac2a7034d 0xc941a045158a2a 0x11e27b80468aef) (w 0x163e21c80b71039 0x28c2028c06b00a1 0x2094302459389ee 0x4dc17445958412))) (q (q (w 0x161426a459d8506 0xbd426744d58b12 0x14bc2cb85290a3e 0x137c16485608b13) (w 0x16e626f85088b6b 0x16fe294851f0d2d 0x15422e0c75d0e89 0x45c51945c38a8a)) (q (w 0x14bc284855308ee 0xe7c3ef411789f2 0xb2c04045d38a06 0x75c02e85d5859a) (w 0x136210bc2170712 0xbd400b801505f2 0x170c520400d801a 0x13d42b042f988f2)))) (q (q (q (w 0x15d410f839288f3 0xe4e0d3842b06ee 0x15d61e684f50a11 0xdbc2e1c2a50859) (w 0x12c439a816f06df 0x5be28d84191276 0xc0439a82a306dd 0x17542a8416f82de)) (q (w 0xdbe2428557074a 0xdba0b7c39302dd 0x147c4fc436f828a 0x170c39745d78a52) (w 0x5bc1bb851113f2 0x1e3451c878a8bb3 0xddc2eb85d90aea 0x1c320b7c39302de))) (q (q (w 0x28042998589022e 0x5bc26d88bf09d2 0x21843cf411786ee 0xe4c3cc84190aea) (w 0x5be1bb81170b7e 0x144434b85c30e75 0x45e1bb811702de 0x14aa0b7c17d0e69)) (q (w 0x1e8a0bec117080e 0x45c0be852b052e 0x170416480d6822f 0xfa41f98551022a) (w 0xbd41e684f507be 0x17542e040d7802a 0xd4423a80930aa2 0x542b582f3069a))))) (q (q (q (q (w 0x13f42d782f5002e 0x45c1cf83770a4e 0x15ac11385c0802b 0x5ac3b54093873e) (w 0x19b41bb851b1012 0x1a5c04984f70a06 0x5408b83770a6a 0x154c26f82848127)) (q (w 0xb24469411585ce 0xb2c17c4115822a 0x1cc0d3417d9482 0x1b3401c82450052) (w 0x5f41cf85d50596 0xdbc22c82e507fa 0xddc0be811507fa 0x24c10f8513002a))) (q (q (w 0x13dc19985030abe 0xa7c25f4029822e 0x146c27b85030052 0x24c10f8015022e) (w 0xa60f3821e802b 0x8b42ea84590aa1 0x542b580290482 0x5608b839f0126)) (q (w 0xa62a884590459 0x1e5c15080f90e6d 0x8b411088d28073 0x174c0be82cd0baa) (w 0x103420585510b72 0xa42039c117002a 0x10b401c807310c2 0x5620c80150856)))) (q (q (q (w 0x1664294851f01ad 0x561bb80150aea 0xfdc359875d01f1 0xe7c1bb87ef0ed6) (w 0x15642888555022e 0x218439b4015802a 0xc5c20c80f90073 0xe7c225817d0636)) (q (w 0x45c00a842d0856 0x24d400a842d0542 0x14c2039c565002b 0x12142b4840b08c6) (w 0x1143b04093802a 0xb2417340d78e82 0x5f62998552822b 0xcba0f3c24105cd))) (q (q (w 0x30a110c4cf0aea 0xf342b042458a2a 0xbce22c82d08523 0xc940c582230375) (w 0x5f2064c0c90f6a 0x14bc29985d50b12 0xb2426f85528447 0xe2c235833c85eb)) (w 0xcac21e814e85f3 0xa7c8d508da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019703812),(4,869282694717415468),(6,74357719610440953254690918),(7,745557),(8,7121298996447384109100),(10,15906611296),(11,128657491853475),(12,729666712316706840),(14,97926090784102505085403161),(16,65289927228437015951573145),(17,8560190076241860485289),(18,8449514115399230496870),(19,106115154387097),(20,8781519478279313014880),(21,70124486732194070666453036),(22,73752592536779440232890396),(25,12214247431),(27,1026877343580626951),(28,117653918883892),(29,968374536876777616),(30,57430765657765662059315344),(31,974901),(34,69825498636343),(35,1071986467175972960),(38,136200170558174712865529352214260090995041693040082968),(40,8117288053044708474908),(41,435784213415814263568765091865),(42,70126147015730145602445445),(43,609140252252913194481826996326),(44,117108860420124),(45,2150192940043835476612703305383940),(48,117108861247540),(50,109413689352324),(51,900803498022609028),(53,79724055724060),(54,77524495597596),(55,8707786537482548772892),(56,918813498284212253),(57,1071984269495500896),(60,6378283302549977160650065590097951841106433519715429516361732),(61,905316444572622988),(64,11678236816),(66,17281262133321416560663844531669762054),(67,60480052191273),(68,1736788),(69,56628808704041),(70,3837251568588969656337),(73,4482947377189196503172719565848672),(74,4827787950300406179649483396931681),(75,8191345279403995955228),(76,125905424130092),(79,4353823459647710191635),(81,1826971),(82,8560320698775345209508),(83,10268860444),(85,14295392284),(86,10268745756),(87,14295441436),(89,14295277596),(90,116559172534418),(94,552186244405247747142592675936),(95,160630891546948053090477305826039398866960),(97,792727003912568876),(98,963870384339034164),(99,688330328327437770552456183826),(100,2433810953971816992745018848615504049179422296183247257604),(101,905332388095271008),(102,968384431072108646),(107,963870384339034170),(108,963857191877664914),(115,941360630995689542),(117,1071974371340607590),(118,6309484598225279606834),(120,990908476992716841),(121,1071985917890379820),(122,999920077313933408),(123,88521089064988),(124,121501739647029),(125,1071971074013733022),(127,963870384339034157),(128,38386973832974675795443718),(129,4686022498754461663263),(130,8449514115398290841644),(131,70122383470058209267867673),(133,135805055344684),(134,980480551227206587906200436742),(135,60480052568134),(136,6493974536619681030188),(137,14966546578),(138,7121271975400449507454),(139,1067474621144481888),(142,119685464129957286161620998),(143,572010482681241625),(144,22541934731281),(146,869299193029853337),(147,572013784169455703),(150,29016581061174612428267542),(151,106113677910044),(152,752166012648103955),(153,12953510041),(154,106113677910112),(155,106113677860892),(156,61026586763311),(157,106113677795356),(158,8191340771404375916572),(159,106113677393948),(160,106114550341785),(161,88520954880096),(162,106113677860960),(163,106113677795424),(164,1967626492089252924174547663650822),(167,1416241616779893615192220258154435537807941657),(168,105785658232683075817701406),(169,8707917141872414392364),(170,100067035119783),(171,8449433042359063699500),(173,53332622934033),(177,1572916),(178,869287647553167413),(183,8634071634170348208180),(184,119989614136321549866778630),(186,7416419872882415575084),(187,522470543092505875709088456759),(188,125905155678252),(189,534852967017326266604579364937),(190,1126035159524556902),(191,572011034249224245),(192,125905155432492),(193,4706086068967896484779117005668376),(194,8043546120443598569516),(198,990910678767501408),(203,5963320608758734235036160794886178),(204,10847144907794660253730),(205,2068969203979851894350259825983492),(206,69218382739866198042026080),(207,7933005268139209949286),(209,752698978318211617057430175752),(210,6778691661),(211,121510329843740),(212,64987622018051469314842679),(213,100617059360870),(214,819750800968704165),(215,783718705347706983),(216,819750800901554279),(218,252553672100155831744236429318),(219,990909029500059744),(220,3837251554846148182041),(223,619041959436878880845826687143),(224,119989208389033215431745559),(225,4990047234985534171455083749498965),(226,869295344537821337),(227,21103887997606946652363135228766781446),(228,999920078052466784),(231,55617339971801877559967788),(234,1044961020786016300),(235,574459795531526292528778248295),(236,70125113998057619821199513),(237,100064081920067),(239,16118532504828590916540500399706284038),(240,96218744381484),(241,1058471817453338668),(242,1053962173263757483),(243,869299194036486289),(244,11879653420),(245,32039670540120756280557591),(246,531481937547124774),(247,490949537008263206),(248,15906480172),(249,1062946280492531756),(250,8707655929794820931628),(251,1062946280492335148),(252,869299193499730016),(253,1062946280089681964),(256,58335319812791835864408089),(257,172883715516336980510398398144829370531846),(261,4353913542086423437362),(262,1044943977483362406),(263,4353823444802960932889),(265,70124745022643749386526856),(267,325348827401290810495617364372725725077607),(269,106113140432949),(270,999917875270656096),(271,15906725932),(272,5071211539351892587326175722651744),(273,8560208090637752320102),(274,106114751782956),(275,12953460780),(276,8449577170192060063846),(277,619044377251466962980691558496),(278,12953460894),(279,106114751733804),(280,3984951630217771065385),(281,69218419556781605782618156),(282,106114751643692),(283,3726625152843020312601),(284,130855642210348),(285,70125113998062017867710609),(287,129755862343825),(290,1058442680462311468),(291,14647012061241271173124),(292,55528894308371),(298,75566940623005555088785590),(302,7895963138110584709160),(303,3837386676579804274711),(304,443777057987330707907093976387748037460002),(305,6612335433154843671788973482876936),(309,69822948237350),(310,40546261354701640139186527442914639968),(311,591806673962089726149930041440),(312,10804731912),(314,74356059205296692592320662),(315,869295344738680857),(316,328785315336847385),(320,1031425481080111148),(325,314467599763850286837285593114),(326,125908041408556),(327,828762947690086502),(328,9224480040573360652384),(329,119989909369802270039154694),(333,1805968741356404742),(342,106115624075308),(343,1058471818325942316),(344,8560320691627646812204),(345,531457195314110505),(346,12885336109),(349,572022030372134943),(356,106115691372670),(357,106115691307134),(358,106115691176062),(359,7315562573),(360,106114751733918),(361,7933005282983690838118),(363,1031411185482768428),(364,125907236102188),(365,968391031363125350),(377,8228117148920664014944),(378,1126030761679839358),(379,116009349562500),(380,4787223123837444722041542645784609),(383,262473817026188621641226010630),(385,50583239729157),(387,572022027553480751),(388,3837377681477190623237),(389,11953868503918762827780),(390,11953940561512800755716),(391,11953940565911115702276),(392,9261256435132012273865),(394,125908377215072),(399,116561655931021),(400,1416257944351127874002426289137878434924511236),(403,179226167279687),(404,968382783817932895),(405,179227241136199),(406,118210990497894),(407,14362935495),(408,13423403111),(409,14362927207),(412,1031434277172854828),(413,1071986465028489260),(415,1031441426145919020),(420,1099004214166470700),(421,240188779739528660224319930374),(423,17282012711235815049118109347317071876),(425,574473094970082794893888233608),(426,8707894634869057962028),(427,1824016129241743426),(429,1044961022799683789),(430,8707894644214906798124),(432,869295895434493996),(434,8818606645399897866284),(436,67076719484997),(437,1062963874758991916),(438,9003083092240293970125),(440,130857454641328),(441,970583377773463007312172228614),(442,9003074083387744747622),(444,67077457846357),(445,1416263397510015100891965212185630043409727494),(446,1004359347591594057),(447,8191313749810638749792),(448,1071986467646193708),(449,941364485729419361),(450,100067035111527),(451,869299193364873260),(452,1076488965479981159),(454,3837386685926659637270),(455,1328587180855132166),(458,74357129229057803178680328),(459,130857253314761),(460,14027432032),(461,468429892288421924),(462,2089338279058619450611052665053190),(463,14027399264),(464,128104446853172),(465,95043462200156187280902543173602621990832747342512132),(466,14026940512),(467,106114214731872),(468,15053092658833045274690),(469,1099007517063979172),(472,32040223973972566092587012),(473,11601985130493209167369583337635347600329226190854),(475,74357498213433237096063031),(477,1130507972424163494),(478,531485786106380338),(479,121510733455388),(480,905329640255856742),(482,53332421550148),(485,5704810525),(486,122609975935072),(487,4058747620859629346857),(489,584362711161498060632718368812),(490,8744810653109174239272),(491,75566866768464819942514851),(492,8412471961729494319149),(493,1044961021390094432),(496,47830903496723),(497,192),(498,869296443176157224),(499,475165),(501,119311441764448),(502,9076798001594171465878),(503,84118277095452),(504,119311441666144),(505,119311441272928),(507,119311307448416),(508,119311307055200),(509,160630891546965387274042839975910670090256),(510,119310501748832),(511,58337681351871520808796200),(513,977398780306587745),(514,977397680794959969),(516,30240126869539),(519,9076897086833958805682),(520,11274616861),(521,31435650392684366317953041),(525,9076798001594171441248),(527,1062975420101042345),(531,69827176546398),(532,7932969247040450404496),(534,121510732496924),(535,69826371133527),(536,121510330736736),(537,95043827653611322221783010143458772674279773407772690),(538,121509792972828),(539,121510330736668),(541,490932494578032665),(543,970583378696047932070993559558),(545,572024228724326431),(550,954832947239460909),(551,57177356402695),(552,122610244370528),(553,1071986464290119724),(554,4685941401522220113956),(555,869291496448401504),(556,122606217838688),(557,122610245099646),(558,1004422578033639521),(559,32040076422539074668691486),(560,1004420375252033633),(562,65289927305007551975219255),(571,122610379268192),(572,1126021967063269502),(573,968378385838825619),(574,122609573568608),(575,999920078052524128),(576,999920078052130912),(577,999920077515260000),(578,999917878492004448),(579,990910679237263456),(585,10200915992),(586,15369789542),(587,60755865059501410446221364),(589,15772442726),(590,17614096549201299575182042068188250142),(603,604186074354943536047022768328),(604,426029),(605,125357748199476),(606,1062977070777794724),(608,12885327917),(609,129207985897574),(610,32039855012065095822385156),(615,9076870068534930620518),(616,9076870068534930358374),(617,990902431893364832),(618,1103509465343508582),(619,34088551882774),(620,9076870065234516426854),(623,16577388670),(624,495452590638030889),(627,495452590436966473),(630,70125778116882415158607968),(632,15638241382),(633,128108474212454),(634,16577650814),(635,15638012006),(636,15637749862),(637,128106594902118),(642,1049464070926041191),(643,486445941273698309),(644,1126035162746568830),(645,14227767341),(652,4990047222293879285499063180378214),(655,16846250110),(658,32947139744651717296799788),(660,16846119038),(661,15906676780),(663,16576921702),(664,131406606360702),(665,16040050790),(671,16040943742),(672,10200784920),(673,16040943718),(674,16040452222),(676,138003676127358),(677,16040452198),(678,135804652871806),(679,131407411134566),(680,130856783429758),(681,1126035162746306686),(695,138004414546047),(697,2150175606163128568650599829413894),(698,1126030763155767392),(699,3837386685926861209608),(700,160630559239959003430020217225846764732422),(701,531481937547378695),(708,9261337509270549151846),(710,7933059319031923941522),(711,7933045818124619472919),(712,1112518865903722660),(713,1071967224045117542),(714,2251604988364841823997009664163879),(718,869291496448401436),(720,1245208),(721,1867876),(724,1491063),(730,1126021965586817150),(733,255035597656455968619560566788),(734,19344621101943064459608070),(738,16577650790),(739,16577388646),(742,7181475932),(743,7248552027),(745,1071967225186164832),(746,106115691053182),(761,468414498119122961),(770,33551602663466231138893870),(771,3800421139085892444185),(772,207996898847158477818741964804),(773,1751958535203815490),(775,423386199433338905),(776,1825580282690812405835944039596036),(777,1806001730732261442),(778,15089733908562725355524),(779,1841997538375368710),(784,1765436344710070278),(785,1783450743219552262),(786,8781695138458540515430),(787,14757800630218742456338),(790,3252503),(794,14610226646838981910546),(795,3350811),(797,3318049),(798,3350817),(799,3252517),(800,3285285),(801,3350821),(802,486445941139087396),(805,3350823),(807,3350827),(813,3219773),(817,3350845),(818,3187007),(820,55617339782617703767531593),(822,1053962173263708200),(824,14499519186090680950788),(825,3252549),(826,3285317),(829,3252551),(833,8523710556),(834,1783483732595408962),(835,3837138964855463813125),(836,15052948535398095282194),(841,1769972933713297474),(848,486445941139071012),(853,21103746043025664333762015100636700678),(854,89070240825396),(855,2576168112700570624422408457125954),(856,1053962173263822902),(857,1053962173800874068),(870,7416383839136856023180),(875,572010485097603104),(901,128657491853370),(903,69826907758642),(906,109962437927015),(918,33551602663442038795665414),(921,531454995149824019),(926,999917329072070758),(934,589330793883374830065117896774),(935,8781713156152967176329),(939,89070240825402),(941,74356059173768744743911568),(945,64987179224166896868991112),(947,53330005188633),(949,128657491853364),(951,609123930057148783290159931400),(958,6174711827),(960,3837377653436489867269),(962,53329065615377),(963,2576128492272046993798200480104454),(968,860244157367992361),(970,531457195313979417),(976,10200981528),(985,262470491963644302907209203716),(986,14647012050793696116740),(987,8227779338261177638934),(988,468429893160771625),(989,486445391383207977),(990,30529029805961730265759748),(991,463904850171019305),(997,13422362677),(998,21762362033678585266511876),(999,5839167517),(1003,1004372544080232558),(1004,968391031162069145),(1005,262470491963644309505084358662),(1006,69825297080375),(1008,128106594336820),(1009,1071986469257093289),(1010,56631627382820),(1012,97318120980524),(1013,69826908110910),(1014,7342335623273948921894),(1016,69822948237334),(1017,869295345141883030),(1019,34088551882790),(1020,163424709612943488351884935172),(1023,3691421732),(1025,8560320698775009566884),(1027,9003074085041038983270),(1028,59380540940324),(1030,8560118009301034098824),(1031,106115691372688),(1032,572024229395619902),(1040,10846928735012479344649),(1044,94019519832167),(1046,531478637602889783),(1047,7121267469050499432550),(1048,8560320698775009304709),(1053,64874877435911),(1054,1031442525658071142),(1056,40134926082070),(1057,15704875175),(1060,436899746289025041),(1061,11073396786),(1062,40134926139417),(1063,436889298781052953),(1064,7932955736791659724953),(1065,55531511914569),(1067,436901396898586646),(1068,108314177724548),(1069,50583374045252),(1075,1071965574308085862),(1078,463926292795432998),(1079,391847256133091353),(1080,50583239565348),(1081,55529028624425),(1082,32039854998554296940249104),(1083,7248511061),(1087,10133700633),(1088,15905841244),(1089,1112510068736827588),(1090,30240126844950),(1092,53332622581777),(1093,905329639316308121),(1094,88517196349520),(1095,69826907979838),(1097,204807),(1098,6510305365),(1099,869299194036560032),(1102,4686022498754461163545),(1103,11274723368),(1106,1076482915011870838),(1107,1076465322825826422),(1109,30240126869509),(1110,3837233542096906035205),(1113,70126146975197199670255779),(1118,463904850171043881),(1122,4685936913316762279977),(1124,69826370822199),(1127,12214255669),(1128,2576128491667288936085706539925510),(1129,7121262964352367198360),(1130,360328107062009881),(1133,869299193969377433),(1136,9076843043634604195911),(1138,101553347930352102320373776),(1140,572010484829044758),(1141,56631627194409),(1143,468400752277372933),(1144,436899746758762513),(1145,53331481927712),(1146,486445941138989091),(1147,14462819345579271913478),(1148,468400752277348360),(1149,3837377657284981891077),(1150,9003074083389892231270),(1151,100063477383175),(1152,6174711875),(1154,3837251568591855493145),(1156,6107603012),(1160,463922444504809545),(1163,688320655740185639014228967432),(1164,4686022466316049661978),(1169,47830433685512),(1175,40134926131225),(1176,486447590608248900),(1179,108312969625746),(1182,609136625364764877852272533606),(1187,38387305919409498479984711),(1188,55528894382085),(1190,532532),(1191,65),(1193,869295894494970001),(1194,11990680904179520684036),(1196,88515585318937),(1200,4058752127208035762198),(1203,122609573044256),(1205,117108860469276),(1206,477900472245684997228256264279),(1209,391851654649405465),(1210,3800421132487614603289),(1211,3837377684775725506565),(1214,69218936178212807294337126),(1215,45),(1216,3837359656632313913361),(1218,70126146975193350909665413),(1223,4161200135),(1225,40134322102277),(1229,1031448573777617060),(1231,436899746758729745),(1234,53331682893849),(1237,69826908110942),(1238,436900845800652817),(1239,999917328065290387),(1241,3837377684774920298501),(1243,1753207),(1244,463901001746030614),(1247,1825629815405912092242252031639556),(1249,12214255661),(1250,3984965149814424313933),(1251,436871705521209361),(1252,572024230804963375),(1253,6510256196),(1254,1490998),(1255,122608365330550),(1257,38387195193896963911598121),(1258,69825498636350),(1259,391847256133115929),(1260,54429986775078),(1261,1026937274548166740),(1263,572013781484757033),(1264,128657491853357),(1265,55531847458889),(1266,1062960024790573152),(1267,572022030372397118),(1269,436895895783735321),(1270,486445941139087401),(1272,572004985391734809),(1275,34636696854536),(1277,1572928),(1278,1572917),(1279,83015275585544),(1283,67076987985997),(1284,3800358068347996520473),(1285,14362001461),(1286,328789163828871193),(1288,14227767349),(1292,436889297707253777),(1293,106115154387040),(1294,905332933354242100),(1297,12214247475),(1300,463924643527991334),(1301,11274657832),(1312,106114550341728),(1315,572010484828872721),(1316,359033743667864827568477904900),(1317,869295895434625168),(1319,7121298997547969486944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472846,get4 s2472846 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472846 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32a18bc10306f5 0xf4419987031022 0x14844e283a88197 0x112422388d10c2e) (w 0x46c1f087b28637 0x120c0b683670dbe 0x2024254868309a6 0x15a428d801511ea)) (q (w 0xe7c4a78729044e 0x122c27286bb0e56 0x14e429b873b11d6 0x160a19ec5ad0fd6) (w 0xc1417f805b013e 0xc9443685f30316 0x111c18d833d0e5e 0x17c429c853d0872))) (q (q (w 0x16b435d872b0fd6 0x1cec245881109ca 0x1c94099816280b7 0x542b1409f918a) (w 0x1f3c394813f0906 0xe7c18a8735129e 0x3220c5c49f0fc2 0x23431588ad0176)) (q (w 0x23443498685011e 0x2354027857706c6 0x111c0c5872f064a 0x14dc29c853d0872) (w 0x23144ea87eb0be2 0x16b435d872b0886 0x27c36f805b09ca 0x7a4295874c80b7)))) (q (q (q (w 0xe9c394829f05b2 0xe9c394408d89fe 0xc0439a80af0542 0x1cec245831b0be6) (w 0x14dc29c853d011a 0xc944ea87eb0be2 0x1cac065872f09c6 0x16c38185ad0d76)) (q (w 0x2364f8872680b7 0x1cdc36f880f0e4a 0x120c1f583f9074a 0xaac44784390902) (w 0x12e4113409f8b56 0x4fc04f813f05ca 0x1cdc43786de8177 0x121c12583cd07f2))) (q (q (w 0xe9439387250906 0x32615585d50592 0x1c9436f80c107b9 0x121c07388828197) (w 0xc94065814507f2 0x10e42a982f50a5e 0x15441e68737136e 0xe64136856881cf)) (q (w 0x161c2cc851f0ed6 0x1164116845101ce 0x7c43b5418b8aa2 0x146c1ec826d843e) (w 0x140c1cf84f70ad2 0x11440c5872f062a 0x62e2a88459045a 0x1dac397851f01cd))))) (q (q (q (q (w 0x62c2b58371073e 0x15442288459045a 0x17542d587ea81cf 0x14dc1d282e50556) (w 0x14a423c87368317 0x2043b584e708b2 0x88c2a2853f0916 0x229a14fc5370baa)) (q (w 0xa7c2e582e50b56 0x1cbc2ad83a50e76 0x23c456429f873e 0x15dc1b183b10fb6) (w 0x674381804f11aa 0x124410382ab0e4a 0x13343f580c10e76 0x111c4b0810f098e))) (q (q (w 0x138c19284270892 0x172c2d586bb0e56 0x9bc14f408f8e5e 0x120c2ae855b0aae) (w 0x152c2a18a4102de 0xfdc1fc86df011e 0x67639b83c30a6e 0x150c520816f0901)) (q (w 0x15740c5426f8a96 0x724047418b890a 0x5142a386df02de 0x674137818b1482) (w 0x1f5c39b83c30a6e 0x62e29b85cb0b56 0x29020cec14712a5 0x72617082e3044a)))) (q (q (q (w 0x292a112c13b0101 0xd84097813b046a 0xdc41d2822284df 0x83a14fc5330ad6) (w 0x6243d9420f8b62 0x14dc04385328543 0x107421e8316862b 0xc1c2de431b8b96)) (q (w 0xcf60948848860f 0xd3624180150ad1 0x121a1a8c5310905 0x11442da40938126) (w 0xd9e22c823486c3 0xb7a1b7c6cd0a09 0x8d21bbc22f04fa 0xe4e171837b859a))) (q (q (w 0x11fa1d8c27f149d 0xf3406c43d9802a 0x9cc1dd82530b6a 0x4d452081a10fe6) (w 0xb2413e802709be 0x4d61b8822281b3 0xd3a129c4f70b26 0x9ce2be83af12ee)) (q (w 0x8ae297851f0455 0x3ca0c6c3fd0319 0xd3e29f845908ee 0xdc628f853f0ae9) (w 0xfc12b85e10b05 0xcee299833a84af 0x61c2a887b710cd 0x21bc10780c10556)))))) (q (q (q (q (q (w 0x279201fc03f0486 0x8721d7c39f07b2 0x13e42b541438286 0x9fc137421d8a66) (w 0xf6611388d28777 0xa14008837b05d1 0xdee1f1813f015e 0xb8e13f82c905c5)) (q (w 0x44c04b43dd828a 0x25e02880a701d2 0xe940aa80f30019 0x10b421a8185062a) (w 0x1ac1748285012e 0xb342ea82cb046a 0xab4297813f04b6 0x25c174400d827e))) (q (q (w 0xb342ea82cb046a 0x3e41568113827e 0x61638887030dba 0x3609f82d5001a) (w 0xa14089836f00e5 0x175411a806b05d2 0x44e1f1813f059a 0x44c17283670aa1)) (q (w 0x96c09f80870a6e 0xb54006818507c6 0xf8c12d837b027e 0xd34228876a801b) (w 0xc541d2823901e6 0x50c1e680928227 0xa940894143874a 0xb342ea8235028e)))) (q (q (q (w 0x5142a0411387c6 0x341f18113055a 0x5ba006c00d0822 0x39c2a88431069e) (w 0x1752089c3c3062a 0x50e0a282cd0286 0xff439a82310e5d 0x148c116814307f2)) (q (w 0x168c1f182a3059a 0xc54014416f8926 0xf8c0b7813f05ca 0x8b40a14029801a) (w 0xa9c0064143859a 0x360068a2b0052 0x2732014c2c91399 0xf8c01481c904fe))) (q (q (w 0x61609f82e482df 0xb2411381c9854a 0x5bc37083e30dbe 0x94413a416f801a) (w 0x33e06781c5035e 0x341f182c91385 0x236c39241af82de 0xf8c0a2800d0546)) (q (w 0x5bc24981af02de 0x8d406d88d2801b 0xf8c2ea8147059a 0x44c3e7873482df) (w 0x8d40c283cd0e6e 0x44e275887308b2 0xe0407981f10d61 0x290423e81130a8a))))) (q (q (q (q (w 0x1164228823505ca 0x15442a283868227 0x168c1f1816f0226 0x116411a81c88227) (w 0xf8c00681130592 0x6be14c872682df 0x116411a818502de 0xf8c00681130592)) (q (w 0x1cd41f8803882df 0x121420c84310a0a 0xe6452084830ada 0x1dac2a2853303e2) (w 0xb242a88185054a 0x44c2da851f0a52 0xf8c0b7822707c6 0x3cc3364039801a))) (q (q (w 0x175429883a50472 0xf52089c45108b2 0x11f42a2838101e6 0xb9422884591482) (w 0x44e1f182270226 0x141443783f10e25 0xd3400a85330ada 0xe941258483090a)) (q (w 0x17543838705028e 0x5be1f182ab0592 0x7162a8854503f1 0xe4113811302de) (w 0x1d1a01cc00d07c6 0x13640c3827913b2 0x1ee42448253065e 0x59c27585230f76)))) (q (q (q (w 0xf34298854d0556 0x44e166822d0592 0xe94299822d0699 0x17540a381130f76) (w 0x1e32089c523059a 0x13640c38279041e 0x94c2a9832f0b2e 0xc543dd86a10a5e)) (q (w 0x44c0b384eb0a46 0x13640c3827882df 0x154c19787470b2e 0x1eec297853304a6) (w 0x11641e6822d02de 0xf8c08981670a46 0x1eec29941678b46 0x148c0b3816f8aa2))) (q (q (w 0x59e2d183e30226 0xcbc26c81ab03f1 0x14cc0be84f70b2e 0xf3411687bb053e) (w 0xf8c089852308b2 0xe40b384df0b46 0xf8c089816f001a 0x168c01c8523001a)) (q (w 0x142006c0391456 0x91412a40398146 0x69c04d85a70396 0x1ac01c8477086a) (w 0x100400a80c88137 0x174c2b482a30126 0xb34168809b074a 0x153422885d5028e))))))) (q (q (q (q (q (q (w 0xb241e685490a62 0x26e1f1800d0506 0x26c051c29907cd 0xf8c2ea800d033a) (w 0x120c0d384008137 0x51c1d2807b0126 0x24e168845700d6 0xdc4241801502a5)) (q (w 0xb2c0358093074a 0x51c00682cd05a2 0x24e04d83e30baa 0x4f429f843513c1) (w 0x24c1d2834d0906 0x51c00682cd05a2 0x28c04d83e30baa 0x8f405181848127))) (q (q (w 0x36006809307c6 0xa42049c22f0309 0xbcc08a409b89ea 0x1ac36640c98b6a) (w 0x3c09088748227 0x11cc2e6884f034a 0x9e2007c4250246 0x1db208ac04f0ede)) (q (w 0x48c4f5412190a6 0x51e10981d68247 0x5040f380cf0101 0x33e13f82c909be) (w 0x4c05a41418a8a 0xba409d85d48027 0x214422e40b585c2 0x20ba0b3c59b0a52)))) (q (q (q (w 0x8b409a416f8b36 0x4d6299812f0276 0x1cda0cec12f0449 0x6ae05b80c105b6) (w 0x94a0e5c22f0b39 0x2020ebc533044e 0x29242ea41f9825e 0x153c26842138556)) (q (w 0xd0a112c52f0936 0x19e40a8832b01ba 0x2e40b880070d36 0x6d206ec1610182) (w 0x221426b8a19040e 0x1ffc3b380dd01c2 0x76206ec2431292 0x23fc3de415189f6))) (q (q (w 0x5c635084ab0ae2 0x6d605a81370725 0x6d405a822f0db9 0x4dc1138110836b) (w 0xa0c44f83e483b3 0xf8c0da85a107c6 0x15420dac0a312fe 0x50403f82f502ce)) (q (w 0x288c12c407f819e 0xf8c13f816b019f 0xfba0a0c5a3036a 0x1b3439785a310a6) (w 0x89c17285d500d6 0x5041f1813712fe 0x59c21083ee82cf 0x16840518141001a))))) (q (q (q (q (w 0x2d611380b48283 0x25fc1f181410146 0x4d627c81348283 0x15941c181cd00dd) (w 0x9f4019406f8ad2 0xe2c06e41678d6e 0x16ec3ac821d09d2 0x20c035894900f6)) (q (w 0x1c1c3aa87411446 0xb9415582c90baa 0xfc3b0407b844e 0x3ec22d83330eb2) (w 0x2734142870b026a 0x3cc16e855101b6 0x1514113856903e2 0xfe09d812f0102))) (q (q (w 0xe2c01f827d0e0d 0x15142a8843908e2 0x4bc09d82dd0102 0x59c14a807b0236) (w 0x89c16482e4807f 0x1064188875880f7 0x11bc08a845d0e16 0x10e42cd85290a3e)) (q (w 0x15143af855105ea 0x4ec04082c909be 0xe6c03d811b025e 0x5ac2758285052a) (w 0xf8c06d803f0366 0x340a085a312fe 0xa944bf83e3016a 0x64c1078626807f)))) (q (q (q (w 0x19d43218173000a 0x12a42c1830b0cee 0x122c26e88090a0e 0x134203dc72f03ae) (w 0x123424782ff0262 0x14bc27c85330912 0x13a440484ab0962 0x14407680c281bb)) (q (w 0x4415585d500d6 0xa6c3134011844e 0x37c02580c10172 0x122c0fe858301ca) (w 0x4bc09d81350102 0x3740ac80110236 0x179420c842300f6 0x174435d83790b9e))) (q (q (w 0x16a439287950496 0x2d4381827d0e4e 0x2234172401181b6 0x8fc1b585d50716) (w 0xcdc1fd4051844e 0x46c239846f0722 0x1ee182821305ca 0x1bc172854503f1)) (q (w 0x5640fd806b0baa 0x144397807b0fca 0x178c28e85210676 0x1c9c12580110a36) (w 0x1c0c13e85a90e4a 0x4605a82270e56 0x1dac23881f108a5 0x1544294851f0872)))))) (q (q (q (q (q (w 0x4ec040854505ea 0xa4172811b025e 0x440d98201050a 0x4606d8227016a) (w 0x1f6c31086711261 0x25fc00883e28053 0x3401f81410b46 0x3401f81ae801b)) (q (w 0x4615e87cc801b 0xc8201fc1c10d09 0x16ac12184091156 0x54401782d280a3) (w 0x168c26e84bb033e 0x1be29c850e805f 0x2e40cc8a19071d 0xe44048407b8e66))) (q (q (w 0x37a025c1290096 0x279c30240918142 0x30e15b82b31192 0x1f743f881770b1d) (w 0x3b619680dd856e 0x15ec0c881ed0739 0x4b2079c4dd0916 0x69c0db40fb857a)) (q (w 0x23dc4474115827e 0x8441c4412d8b6e 0x146c1c5836a8263 0x344bf868308e6) (w 0x444090811b0842 0x1ca4210897f0b46 0x48633182a88223 0x25fc38487e90221)))) (q (q (q (w 0x1fb41a94111929e 0x3341fa802f0916 0x61c02286ad0e6e 0x5d4392802b101a) (w 0x168c28180631116 0x25fc113800d0b56 0x1cba017c0270506 0x86c01788530436)) (q (w 0xbe08884210b46 0x89c066c0530f41 0x77448c413592fe 0x3bc154853d0326) (w 0x193c331810f0996 0xc5c1d489470c6e 0x122c26e857b0636 0x6942e585ab12fe))) (q (q (w 0x168c2108901001a 0x37409083a881df 0x1aec39b84970636 0x96c2e585ab12fe) (w 0x1a0c28e81a5008a 0x168c2108901001a 0x47c28e877d01de 0x168c36f86830246)) (q (w 0x1cbc09a8421001a 0xe2c4cf40dd826a 0x14dc29e85670f0e 0x240418b8947021e) (w 0x146c28e85210af6 0x168c24584dd06f2 0x108400685cb0b56 0x3bc1e0872481df))))) (q (q (q (q (w 0x25fc11385030dbe 0xbc09a80dd0e5e 0x168c429894f0222 0x86c088402f8842) (w 0x26ba06ec02f0e06 0x1c0a077c47b139e 0xbc06e86dd00a6 0x253c4bf8111044e)) (q (w 0x43c2f58266805f 0xc5c34289470382 0x1a0c2e685210636 0x168c2d5848b0b06) (w 0x14e121800d0b96 0x14e405c88571355 0x12a40b084c50c12 0x107421185e31012))) (q (q (w 0x16ac24584dd00a6 0x342d182431292 0x12041f5876080a7 0xaac44789d70872) (w 0x69c049813f052a 0x342d5897f054a 0x37450d89cc81bb 0x6a439340dd8f42)) (q (w 0x23439b410f801a 0x286c392800d021e 0xeba046c0dd0dbe 0x2341fb85d3114a) (w 0x7a400685cb0b56 0x2361f183a712fe 0x236046889f0e05 0x26cc0ff82470239)))) (q (q (q (w 0x25fc5068279109a 0x5ac2bf84ad05d6 0xd412c85a309d6 0x1d642d1816b04f2) (w 0x45414a86e3011a 0x27c172408d854a 0x340d3813f044e 0x2bc04680a312fe)) (q (w 0x14f43f5408d8146 0x27ea04fc5ab0572 0xa740b140dd811a 0xe02046c08d01ba) (w 0x2e421940dd8a6e 0x1e543f887dd1192 0x242439385ab13e2 0x14dc2e9872f0602))) (q (q (w 0xaac36f81a50fd6 0xb94395870307ca 0x2734113800905d2 0x4fc4bf85ab0b46) (w 0x43e00685cb0146 0x43c0048a1b0e05 0x27ec051813f12fe 0x8dc3ac410f929e)) (q (w 0x128c41641118dc6 0xacc30283ad1212 0x203c48089cd0222 0xe2c1cf83a50a0a) (w 0x1fac29b80730ad2 0x173411381850556 0x3c420c80150bca 0x25fc0d985ab011a)))))))) (q (q (q (q (q (q (q (w 0x43c50380a3027e 0x5600685cb0b46 0x1cbc18089090b29 0x14dc21c834d073e) (w 0x9ac4ef88c90fba 0x1cac11383bb139a 0x43c2758a070e4e 0x5400685cb0b46)) (q (w 0x244bf80a3027e 0xf8c051813f12fe 0x129c13983c8802b 0x54044407389d6) (w 0x56c0954015811a 0x184c31d843d0dae 0x344a7865f0cc2 0x30a046c0150842))) (q (q (w 0x273404682a913be 0x148428e894f12fe 0x108408189010d06 0x342d585a30b96) (w 0xa84134408d802a 0xf1c2c081eb1076 0x147406d8901112a 0x172c08186830a42)) (q (w 0x168c3be84eb0612 0x54210800d0b56 0x86c04682990e82 0x214c472408d81b6) (w 0x182c31e868d0256 0x203c4f380830752 0x253c09b82df0556 0x40c2d1890101b6)))) (q (q (q (w 0x342d585cb0842 0x234051827f002a 0x148428e897f044e 0x168c00a84210d06) (w 0xbc00a408d801a 0x2344fd402f8786 0x10fa046c02f129e 0x115415440c3887a)) (q (w 0x104c1d487870cc6 0x278c039831b062e 0x172c4a7897f0ae6 0x13ac34185210a3a) (w 0x168c00685ab1202 0x1ce01780150842 0x129c32983c50d25 0x1d403b81bb0346))) (q (q (w 0x16840398031006a 0x1a0c290851d129e 0x34017890109d6 0xc600a84210b46) (w 0x2404018800f0a82 0xbc00a84210b46 0x934063400f811a 0xbe31687b50312)) (q (w 0x197c32d80c30c25 0x1a0c2e682a90a42 0x542d5897f0b46 0x62018c00d0b96) (w 0x22200cc0b30156 0x2bc2d04035801e 0x18242544073806a 0x1d600785a30f7a))))) (q (q (q (q (w 0x135c07081290021 0x1d4008c0b901be 0x5c203bc015001a 0x104c20e84230bc6) (w 0xcc4e688ab00a2 0x54275816b0492 0x23600680730b46 0x1234308816d0955)) (q (w 0x2e4355828b0a3a 0xacc4f3898f0312 0x232413587f10fba 0x47c275897f056e) (w 0x342d585a3002a 0x30e039808d0e4e 0x57c20e84230f65 0x1ccc13c85390062))) (q (q (w 0x138407980370f02 0x11406189df0322 0x168c00a84eb05aa 0x23400685ab00e6) (w 0x58403b4037939a 0x37c1b984d680ef 0x1e418d80b90d26 0x25fc34185cd0a42)) (q (w 0x252414a85cb0b56 0x168c00680150486 0x178c03b8644811b 0x47c046841d0846) (w 0x342d180151292 0xaf426b40778486 0x3400280b900f6 0x148403c407b802a)))) (q (q (q (w 0x172c4bf86830b9a 0x168c0068015052a 0x1dc03d83a300f3 0x47c02285ab001e) (w 0x3400a82431292 0x12943ff40778b46 0x1ee2d1800d0d06 0x12842c18011137d)) (q (w 0x16ac00787ff02c2 0x252408f80450b96 0x13a400680150486 0x1dc03d841d0b46) (w 0x6543ed4011802a 0x2e439983b51432 0x1a0c2e680790a42 0x3c0298949023e))) (q (q (w 0x16ac00a848b0b06 0x90c00685cb0b46 0x1f6c29c842680ef 0x37c50c819508d2) (w 0x5844df80b90e66 0x107421185e31012 0x122c029858300ee 0x47c12189490022)) (q (w 0x16ac2d1800f008a 0x273400680150b96 0x4603982d50066 0x9ac3ee82090d55) (w 0x14e00680151192 0x1de2d185cd0062 0x24c4255801f0615 0x197c3398613091a)))))) (q (q (q (q (q (w 0x7e00785a30cba 0x2e448c81c10c69 0x1fc4029850d077a 0x16ac007824b1192) (w 0x3400a811f0b96 0x23dc29d87ea80a7 0x184c19589810536 0x197c32d801f0cf6)) (q (w 0x16ac4bf82a90cba 0x3400a811f008a 0x23600d80e480f7 0x14c21185e300f5) (w 0x1ee00a8077083a 0x140a586890b05 0x25fc18584af02e6 0x342d585a3001e))) (q (q (w 0x4a4234812c8173 0x12ba061c015001a 0x2e4061801d011a 0x19cc31f8613091a) (w 0x197432f865b0cc6 0x172c007897f0552 0x14c211800d008a 0x13a400a8077083a)) (q (w 0x37a029c5a300f6 0x6ac397408d8382 0x1474357846901be 0x108c03d84e900a6) (w 0x172c2d58077083a 0x4400680150b46 0x14e16a8073006e 0x97c3f2801b01c5)))) (q (q (q (w 0x1140078327003a 0x168c26e800d002a 0x93412787b51326 0x19ec061808d0b06) (w 0x3c34286930ce6 0x122c00685cb0b56 0x54211841d0b46 0xaa4320865e8037)) (q (w 0x1324464814d02e6 0x14e403788090a0e 0x172c2d5897f0a3a 0x168c26e848b001a) (w 0x20b44f3803e803b 0xc429082b70fe2 0x122c00e801b0d06 0x16ac16a800f00a6))) (q (q (w 0x168c03980370022 0x1aec4e6800d002a 0x4601a80370022 0x171c27c851900b1) (w 0x6e13e800d0b56 0xddc097887f0079 0x1f6c0418129101e 0x1cc00a827d12fe)) (q (w 0x1bc14487ea803b 0x172c2d5851d0a72 0xd62d1848b001a 0xaec20e84230039) (w 0x1c0c3938035013e 0xde00685ab002a 0x11bc155811b06ed 0x25fc006843d13ce))))) (q (q (q (q (w 0x148400e803d802a 0x27c01a80370d06 0x1c0c00d87270576 0x542d585a30d76) (w 0x6e008800d0b96 0x11042348091137d 0x7600a800d001e 0x4414a82770e0d)) (q (w 0x127201bc0730036 0x109c44789c90a72 0x58412b889d003a 0x108c2f188090a0e) (w 0x15ec14a85cb083a 0x5424585ab09ba 0x98200ec5a3001a 0xe24580031366))) (q (q (w 0x1b406a81cf0ead 0x3840fd83e90082 0x65c05081590646 0x274002858304b2) (w 0x10e40018079048e 0x19ec21f83b90b92 0x1a1434987610c96 0x9f401e896d0752)) (q (w 0x13742bd8227052a 0x17344bf848b0b56 0x742f285210a36 0x1cc2e582d504b6) (w 0x227c2d1800d002a 0xe008801b006e 0x60008043122d 0x1639b873d0e5d)))) (q (q (q (w 0x1104233832b11aa 0x1abc00680150872 0x16ac2e586850cf6 0x54211841d001a) (w 0x11a442680048037 0x3400a84390882 0x13c4fb82c0803b 0xaa432c801f0cca)) (q (w 0x7e2d184eb12fe 0x1d401480a1138d 0x13ac00a88f5001e 0x28442040298b46) (w 0x6f45238620806f 0xdc0cd8007137e 0xa1c1058029009e 0x223c4e4801f0576))) (q (q (w 0x23d4255816d003a 0x108c00d851d091a 0x13ac2e5800f083a 0x342d585a3002a) (w 0x98c0ef401b8d76 0x1a14027814f0cf6 0x10e4220843d000a 0x168c00a84eb12fe)) (q (w 0x1cb2002c6bb001a 0x1421389c902b6 0x17942e681030a42 0x168c00a85cb0036) (w 0x1635d800d0b56 0x1f940c7882113fd 0x1cbc18584cb07da 0x16ac275800f128e))))))) (q (q (q (q (q (q (w 0x1cdc21c85a30916 0x213400680150882 0x18bc33786490002 0x1104309860b06ae) (w 0x60068015088a 0x1bc3f58205003d 0x172c28e8539006a 0x168c245800d0b56)) (q (w 0x6e00a8423083a 0x1cdc000c5c90001 0x54006844108d2 0x27dc1a5401d84b6) (w 0x13ac4bf804311f6 0x12a200fc5a3002a 0x168c24584eb0bc6 0x1f6c444804a8053))) (q (q (w 0xa4262804f13ee 0x223c4e4801f00d2 0x6c305861d003a 0x172c007841d0846) (w 0x1aec16a825b000a 0x1cc00a800d0b56 0x4a4000401b92fe 0x110421e87870e6e)) (q (w 0x1aec12d8015001a 0xcd428282f88003 0x418b846f08da 0xc428d8521013e) (w 0x89c00d85e50b9a 0x96c16a86bb000a 0x168c00a81b30b96 0x25fc00685ab00e6)))) (q (q (q (w 0x13ac2f189ec8003 0x7fc3c040058b46 0x148410187db11f6 0x1734081841300f2) (w 0x113c002801b8bca 0x40b58249052a 0x96c16a800309d6 0x542d585a30022)) (q (w 0x600685cb00e6 0x444bf827d04dd 0x400787348007 0x1414a801a803b) (w 0x276c00e816b0492 0x436780030e22 0x96c16a800f0b96 0x342d585a30022))) (q (q (w 0x1d52000c073002a 0xbc4177800d02fe 0x1ca4000c0010e56 0x44fe4003929a) (w 0x1632000c0a30006 0x9fc06880a9051e 0x1624f80008007 0x4295835d0e05)) (q (w 0x2ea007c4b9001b 0xedc3934011834e 0x13c402287370b8a 0x29200ac001092a) (w 0x164c0d6832f08b6 0x133c284807d0482 0x14cc111858909a2 0x1254278835b0a5e))))) (q (q (q (q (w 0x54008401b8002 0x6bc0d987250036 0x1c9a007c163001e 0x5e4030401188ca) (w 0x14a428f876a802b 0x9413e80568037 0x238200ec0010b8e 0xbec13c8341030e)) (q (w 0x201c0ac804f09de 0xcfc29583490e5e 0x13c436f84950b4a 0x171c25c801f8002) (w 0x42d2801d0e06 0xa62948360804b 0x109c29b84f1099d 0x11042e58495065e))) (q (q (w 0x60a018c0010e6e 0x171c12d803109e6 0x169400180db003a 0x62c075401d8002) (w 0x424a84f106b6 0x7405480b10d5a 0x6c0be40038006 0x424a84f106b6)) (q (w 0x171c01280030592 0x7c0064003801e 0xd22006c4c10b8e 0x3400085a5002a) (w 0xc260800f0006 0x362d280008007 0x2007c5010001 0x13fc00040158626)))) (q (q (q (w 0x7e2958000803b 0x2012c4990001 0x12d40004031897a 0xde18e8000806b) (w 0xc3a01ec52d0001 0x14186403f800a 0x12e18c80008087 0x2029c4fd0001)) (q (w 0x143f040578966 0x1a6119800080c3 0x2036c2810001 0x754000406f9062) (w 0x1d6002852480e7 0x203bc8030001 0xabc00040798b22 0x1f616b800080f7))) (q (q (w 0x2041c4b70001 0xe5c000408d85b2 0x15602a80008123 0x204ec28d0001) (w 0x13c400040a18672 0x2a64598000814b 0x2058c83d0001 0x23f400040b992fa)) (q (w 0x31e24a80008187 0x206ac3750001 0x261400040df9336 0x1600283a081c3) (w 0x2071c4c30001 0x5e400040e586da 0x3ce158800081d7 0x2085c10b0001)))))) (q (q (q (q (q (w 0x414000410f86aa 0x26604c8000820b 0x2088c1810001 0x78c000411582ae) (w 0x47e1ed8000823b 0x2090c3490001 0x107c00041238756 0x4b611480008257)) (q (w 0x2aa000c3d70001 0x7c01a8937054a 0x48407580a5018e 0xa01ac003001a) (w 0x2d2001c0350546 0x13bc4824035854a 0x48617582ed0ef6 0x2ae14a80ab0ead))) (q (q (w 0x4d611584f70449 0x1c9209dc25d0e09 0x26406a40118022 0xcb449e80c281ab) (w 0x5062e280c709ee 0xc041c0a50105 0x504041414b818e 0x3540018359018e)) (q (w 0x30c0ac80ce8107 0x20e04180c50296 0x210c05840c386b2 0x43c0fd81f3063e) (w 0xd7c0018099045e 0x55411381f2819f 0x13dc19680b1127a 0xc7c0fd40d5818e)))) (q (q (q (w 0x212c0a5c0730283 0x288c00180a5044e 0x33c06a84050022 0xc061858b0b0a) (w 0x13541a380688023 0x7ec0f9831f1086 0x13e404c822f021e 0x1342034c35f0006)) (q (w 0xd940fb815500ae 0x118420b80f703f6 0xa94078812f046a 0x4406280690276) (w 0x31c06185850b16 0x20a02bc00306be 0x25fc1ac80570b0e 0x146c226801f00af))) (q (q (w 0x284202bc00300ae 0xb5400880c501f2 0x22044bf80570006 0xeda008c0570832) (w 0x1c942e280c7014a 0x2450840578e4e 0xc152813700d3 0x46008808380ae)) (q (w 0x30e062829501ad 0xa8c02b40118022 0x4600880ff018b 0x2641178141021d) (w 0x145c0f240cf8006 0x8bc08781f3002a 0x4c05c40158132 0x18940588215002a))))) (q (q (q (q (w 0xc00880c709ee 0x1c1c3c280508027 0xa543be86e30e82 0xcc0ed8a110842) (w 0x4c06780570b56 0x108435940138006 0x146c0f8821f0d06 0x20c00880030026)) (q (w 0x4e06280118186 0x3fa00ac2fb0061 0x461f180110026 0x29400f82270ac9) (w 0x14625c80138a66 0x4e02882a30025 0x90411140118022 0x13dc29982530122))) (q (q (w 0x4600883e280a3 0x183c083844901f5 0x3b439b40578182 0xc39a86df00ae) (w 0x15c25c810480af 0x1c9c16a84f90b52 0xe7c151809c80af 0x20c02b87248107)) (q (w 0xf8c02883e30022 0x15c4bf80a080af 0x31c299822080af 0x3942c440838a5e) (w 0x20c2c380c70a66 0x89c00f856c8107 0x10d43b54091873e 0xe7c27680e30143)))) (q (q (q (w 0x282058c4f709a6 0x4fc1ec40a1885a 0xb9445385648173 0x3060528227003e) (w 0x4425c85cb027e 0x172c06040c38b52 0xa8c008813f0b52 0x4d2061c3e30186)) (q (w 0x17540c240c5837e 0x4fc22c8039046a 0x29402880828073 0x7c02340d58022) (w 0x29404140478a66 0x29e05386ac8107 0x35606180d502c5 0xe609f80390901))) (q (q (w 0x153c28f821f0189 0x3e435940c5818e 0xe206bc42d086a 0xa1406280d701d2) (w 0x4416a8003016a 0x35406180570546 0xad402380828073 0x4406180d50072)) (q (w 0x1a0c28d80ce8023 0x11e0d780108073 0x4602382a50021 0x89c023c01f0295) (w 0x272a02bc003014a 0x4440184015802a 0xca42f640318096 0x189410685370d5a))))))))) (q (q (q (q (q (q (q (w 0x13dc0638737143a 0x1e1416788e48097 0xa4c078868f0236 0xa5438386c30dc6) (w 0x146c018804b01f2 0xde44bf89010386 0x31c04484210b96 0x13dc19a894f0b8e)) (q (w 0xc00883e30782 0xc044404b8b56 0x115420985bc8107 0x13bc02b8159141a) (w 0x1b7c38187270e5e 0x25fc01c894f0d76 0x16ac2e584210206 0x13c13880f08187))) (q (q (w 0xa543ac87070dc6 0x25fc01c80c301f2 0x20c2108003129e 0x227a01cc3e30096) (w 0x12e4a780f901e2 0x1c9c2e582970181 0x2842041c13f0b56 0x59402540c18006)) (q (w 0x4fc04180030182 0x28c4a789fb0072 0x1cda009c3e30026 0x171c063812d0386) (w 0xc39a85cb09ee 0x4c05880130022 0x9d405680648073 0xc8c15588e9016e)))) (q (q (q (w 0x10bc29b84cf13aa 0x171c00180c70f2e 0x13dc008812d0022 0x19601c80130436) (w 0x6341cf80e301ad 0x19409b82d50006 0xe602880130072 0xa5c02b8111014d)) (q (w 0x171c05285190e4e 0x4c00885cb04fe 0x1a201cc5ab0072 0x4c15181370006) (w 0x79c0b740038072 0xb2413f85c702fa 0x4400981370006 0x162001c3e30146))) (q (q (w 0x1c9a008c0b30156 0xc39287030116 0x9407580de8027 0x14615180128073) (w 0x16b4093857913a9 0xa544b540578006 0x3ac030807680cb 0xe2034c4b9004a)) (q (w 0x4600880690546 0x6f408685390585 0x1ed402481290cce 0x4e408487f9000e) (w 0x21c45e89b90e66 0x139445584090322 0x22201cc0030b5a 0x146c00a40118022))))) (q (q (q (q (w 0x3c39385d106f2 0x6cc16a80cd0132 0xe43834015845e 0xa543a080398dc6) (w 0x4c51188ff1202 0x5400185ad0842 0x564bf801105aa 0x684407819d06ed)) (q (w 0x26413e81d10476 0x1ab2007c00f045e 0x9ec069803b03c2 0x1ac42d880f0e6e) (w 0x1e417d88591052 0x1cc0f981fb0062 0xc007822700a6 0xb942a2819c8063))) (q (q (w 0x10a024c2c90aca 0x272c16788ad0cee 0x27c15d85bd0c2e 0xc40ac84130092) (w 0xde428d8061044e 0x1c0c39384e50ba2 0xcd416a86bb0dbe 0xc2d68421001e)) (q (w 0x5744aa80428063 0x21dc4e582cf02d2 0xa5438386c310e2 0x108448080310efa) (w 0x54008800f066a 0x3c15184b9001f 0x460578088801f 0x18c092823d028d)))) (q (q (q (w 0x5600180530506 0x4408280090025 0x44c4074009826e 0x9fc09b822705be) (w 0x260078009001e 0x5609b80151455 0xc27281ef0d05 0x540d980508063)) (q (w 0x17c010875a802b 0x1724068876307ea 0x404171402184fe 0x8415186bb0e6e) (w 0x2409b80db002a 0x242004c00f0022 0x2425c800f80a6 0x28c004800f0546))) (q (q (w 0x3e15280128013 0x322008c7cf08bd 0x74a00ac0d904fa 0x7cc035838500ce) (w 0x23404c81fb006e 0xc11e8009003e 0x10e00284b90043 0x159c0f981230261)) (q (w 0xa9c1c5801f0132 0x3436f8043134a 0x10e001823d000a 0x7ec036805d00e1) (w 0xa9c28d809901e6 0x38405784250d06 0x1411e80430506 0x741518020800b)))))) (q (q (q (q (q (w 0x10e00282a5000a 0x61c0e882a30131 0x273409282ab0fee 0x8f400e81370506) (w 0x12021c043000a 0x11a002c043054a 0x8bc021c099003a 0x1428580478012)) (q (w 0xb5414a8038800b 0x288c3878033139a 0x1400980030b66 0x2144d687da8073) (w 0xaf429c841d0846 0x21c02685eb057e 0x1c4412188bd0322 0x2bc3c5877f0e96))) (q (q (w 0xb5438a83ef0066 0x36c00285b30012 0x1400780030072 0x1bc2cf8428800b) (w 0x1cdc07786ad00aa 0x24198872f0cd2 0x9f411e80a90b66 0x1d3a007c003003a)) (q (w 0x48c01b80670712 0x264046806d003e 0x8c1518003001a 0x3c13e801d047a) (w 0x3e0028009004e 0x8f439a82a30085 0x462007c009001e 0x103c40780810076)))) (q (q (q (w 0x15bc0ce806b082a 0x403d811503f6 0x6012825101d6 0x341dc85c900b2) (w 0xda429c80be8047 0x15dc21784411302 0x27c0118737064a 0x172c36f872b0e4e)) (q (w 0xc2d980090e5e 0x8e0518227003e 0xeca012c43b0d05 0x16cc3c2884d113a) (w 0xc211841d0b96 0x8c0dc818f004a 0x1b7c3818715009e 0x2439586bb0e5e))) (q (q (w 0x3400040238006 0x17241dc801f044e 0x34016400180ca 0xa5402b8760801b) (w 0x1e8416a88930f0a 0x54c035808101fa 0x34128807b022a 0x7c113825b0166)) (q (w 0x1d62006c0090806 0x260402b402d8012 0xc50586c3064a 0x172c14a8103005a) (w 0xc12d85b305aa 0x5a00cc0190832 0x10dc1df801900f6 0x89c44f8001001a))))) (q (q (q (q (w 0x3c01180090e2a 0x8c1528003000a 0x8c151800f000a 0x1cda000c00f000a) (w 0x36001872f0cd2 0xb7c15589d51415 0x1f6413f8137044e 0xa9400180090662)) (q (w 0x9fc19887d9001a 0x32007c0030012 0x9fc19887d90546 0x400780030012) (w 0xf3a000c089000a 0x1600189110afa 0x18842de88f9000d 0x1c0c0278727013e))) (q (q (w 0x1cac1e182d5008e 0x1df42e581030d76 0x16cc271833d0606 0x2439786df0842) (w 0x1e25c80030002 0x1c1a007c0090f95 0xa5402586e312b2 0xf0c023800f0786)) (q (w 0x1c15180070002 0x2144798074800f 0x172c2108103038e 0xba007c0030b66) (w 0x16cc183862311de 0xc043853d0322 0x5c1c888f0802f 0x14f429c800f0efa)))) (q (q (q (w 0x1c9402280870322 0x40c34186bb0e56 0x16cc2e5842109c6 0x54a007c0030e06) (w 0x1ac03e82f7023a 0x203c16282c707d2 0x4dc0a482df0872 0x17243938299013e)) (q (w 0x9fc00680ef01a2 0xb541138047001e 0xf0c35d80db0662 0x1cbc08186830a36) (w 0x16cc2e584210012 0x762006c4b90006 0x1c00682d5054a 0x400682a30002))) (q (q (w 0x4ac3814001800e 0x8402340078716 0x2d4142801d001b 0x1a00bc001001f) (w 0x1c944d28201003e 0x400b82a50dbe 0x15a44b38550800f 0xb9408d819d0a8a)) (q (w 0x1c164801f044e 0x12e4003c0a30002 0x85a003c0070546 0x8f417380950a7e) (w 0xc0048283003a 0x6609b8013002f 0xb9415587bf113d 0x288c09b8017044e))))))) (q (q (q (q (q (q (w 0x641518003139a 0x5a00cc1af002f 0x40038019054a 0x9fc013807e802f) (w 0x1c00b80030592 0xaac45e40018002 0x1e001822705ca 0x72c049880f0019)) (q (w 0x3604e83a5003a 0x10e420d83cb0e69 0x14dc00685cb084e 0x23408587e305f6) (w 0x740048331003e 0x1cdc25c80030e06 0x3444f40178002 0x2c03840198002))) (q (q (w 0xe1410a81b103ea 0x10403681d304fa 0xbec1c583a5068a 0x27404c8565023e) (w 0x89c00f801d011a 0xa9400c400b8006 0x5a010c0170033 0x3200bc0210546)) (q (w 0x1cbc38184e30016 0x64010c0030012 0x17ac04740238002 0xc9430389730196) (w 0x16b439786df0e4a 0xa8c016c0030012 0x5c51580011436 0x1c41e940238046)))) (q (q (q (w 0xac08f83a503a2 0x3401382830132 0x89c00f801d013a 0x36010889f0006) (w 0x172c52782ab00b5 0xc38183e5047a 0x84151800c8043 0x3600080170046)) (q (w 0xbf40c2892f0021 0xe9439a8345101e 0x10e42b4841b0716 0x17bc2f885370a72) (w 0x13942e585ad0662 0x7c004872f009e 0x4600185c9044e 0x4415581af0309))) (q (q (w 0x340d982270026 0x1cdc25c80010dbe 0x5e15581c88023 0x5c00188bd119d) (w 0x440068001044e 0x8609086e6802f 0x203c2f783a501b9 0x8e00f82ab058e)) (q (w 0x172c2d682270392 0x5c00880010006 0x23a008c0110546 0x6142b487cf0a6e) (w 0x2400f82270046 0x100200bc0030b96 0x106409f84870176 0x23541c58017004a))))) (q (q (q (q (w 0xc9436f8001005a 0xf4400685ad0e5e 0xa9c00180090022 0xb446a838b002e) (w 0x439786df064a 0x24008800d0b5a 0x8c0c240118006 0x405c8017844e)) (q (w 0x340d985cb0b5a 0xa8c00882a50006 0xeec00940118022 0x1e444e6401f8366) (w 0x89c00b81851446 0x172c2d6801f0006 0x6cc00940178006 0x4c01183b08027))) (q (q (w 0xc2e585ad044e 0xc2009c017054a 0xfcc05e84810832 0x6442e581450b5a) (w 0x28a200bc0030e4a 0x5c39b89d30afe 0x2439787250322 0xa8c00981330006)) (q (w 0x4400680010026 0x4005800e801b 0x1dac1d2813c8017 0xf3404d83710baa) (w 0x12e4005400f8036 0x8f408f801b002a 0x1cbc38184e3003a 0xc000800d0012)))) (q (q (q (w 0xd42008c0190017 0xe94095856b022e 0x4e11e80090baa 0x2e00582a30021) (w 0x6c1cc803d0ad1 0x282439b85750432 0x1c940c88975062a 0x46001872f0dbe)) (q (w 0xa1400882a30069 0x4006800b0366 0x16641ca40118012 0xdfa00ac3cd0136) (w 0x143b58a410872 0x15a429b853f0a8a 0xc9439a88d50716 0x61400a87370f9e))) (q (q (w 0x13c198826d044e 0x5e00180090e5e 0xdc400780a101e9 0x12007c13f079a) (w 0x39c24185370872 0x4fc004872f034e 0x5ea00cc00f0e6e 0xe2c00c87350802)) (q (w 0x3c39b832511aa 0x400684e5027e 0xc36f80090e5e 0x6616481c4801f) (w 0x14dc2b4811701cd 0xb2400c8439000a 0xfa002c0090e5e 0x1a1c47c86150cee)))))) (q (q (q (w 0xe2c1b180050432 0x248c2bb873511aa 0x5439b87cf064a 0x1b7c0278017001e) (w 0x8419886bb0e5e 0xb24004800b09ca 0x4008802909be 0x612002c003001a)) (q (w 0xb24151800b844e 0x1400680110002 0xffa002c005054a 0x6cc00e823d0026) (w 0xdf42a8400f828a 0x99451482ab0afa 0x16b4192838d04be 0x1542008c00309c6))) (q (q (w 0x1cdc1e683f30286 0x1c0c0c883150022 0x1c94004872f001e 0x4c44b40038006) (w 0x260a2801d0506 0x3e40d380070e21 0x2c2ea82cb012e 0x51416a80b5139a)) (q (w 0xc15182a50012 0xf740008005001a 0xf8c000800d000a 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h60 h62 h64 h74 h90 h93 h120 h126 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2472846 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u7 Z1137 7),(R Z2273 u124 124),(R Z3259 u128 128)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1428,(R Z2484 u128 128),Z3661⟩,⟨(R u7 Z713 7),Z1726,Z2689,Z3979⟩,⟨Z909,(R u37 (R u7 Z1974 7) 37),(R u57 Z2928 57),Z4086⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R Z1206 u56 56),(R u62 Z2341 62),Z3384⟩,⟨(R u1 Z402 1),(R u62 (R u30 Z1516 30) 62),Z2545,Z3810⟩,⟨Z769,Z1763,(R u62 Z2770 62),Z4009⟩,⟨Z948,Z2055,(R u121 Z2944 121),Z4142⟩⟩,⟨⟨Z141,(R u120 Z1228 120),Z2388,Z3493⟩,⟨Z503,Z1574,Z2600,Z3906⟩,⟨Z801,(R (R Z1842 u44 44) u164 164),(R Z2830 u56 56),(R Z4034 u93 93)⟩,⟨Z997,(R u121 Z2106 121),(R u121 Z3037 121),Z997⟩⟩,⟨⟨Z186,Z1358,Z2433,Z3603⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R Z1654 u94 94) u128 128),Z2651,Z3943⟩,⟨Z873,(R u101 (R Z1904 u69 69) 101),(R u120 Z2904 120),(R Z4057 u93 93)⟩,⟨Z1050,Z2218,(R u62 (R u30 Z3168 30) 62),Z1050⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u7 Z1148 7),(R Z2299 u173 173),Z3317⟩,⟨(R u7 Z341 7),(R u30 Z1449 30),Z2488,Z3668⟩,⟨(R u7 Z722 7),Z1732,(R u37 Z2712 37),Z3984⟩,⟨Z919,(R u101 (R u71 Z2000 71) 101),(R u121 Z2932 121),Z4102⟩⟩,⟨⟨(R u65 Z68 65),Z1213,(R u62 Z2348 62),Z3390⟩,⟨(R u74 Z470 74),(R u30 Z1521 30),(R (R Z2562 u58 58) u178 178),Z3824⟩,⟨Z776,Z1788,(R u120 Z2783 120),(R Z4019 u90 90)⟩,⟨Z958,Z2064,Z2999,Z4157⟩⟩,⟨⟨Z158,(R u57 Z1245 57),Z2401,Z3505⟩,⟨Z519,Z1586,(R Z2616 u179 179),Z3914⟩,⟨(R u1 Z814 1),Z1849,(R u120 Z2837 120),Z4040⟩,⟨Z1009,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z3041 121),Z1009⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z1365 u28 28) u155 155),Z2439,Z3610⟩,⟨(R u74 Z588 74),(R (R Z1658 u94 94) u128 128),(R u60 Z2661 60),Z3947⟩,⟨Z878,(R u37 Z1911 37),(R (R u120 Z2909 120) u128 128),(R Z4064 u93 93)⟩,⟨(R u30 Z1087 30),Z2222,Z3226,(R u30 Z1087 30)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1171 71),(R u101 Z2316 101),Z3322⟩,⟨(R Z360 u136 136),(R u62 (R u30 Z1504 30) 62),(R u57 Z2499 57),Z3696⟩,⟨(R u71 Z745 71),Z1749,(R u101 Z2729 101),Z3990⟩,⟨Z926,Z2029,(R u121 Z2936 121),Z4109⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1220,Z2366,Z3430⟩,⟨(R u74 Z481 74),Z1560,(R (R Z2567 u58 58) u178 178),Z3868⟩,⟨Z788,Z1814,(R u120 Z2795 120),(R Z4023 u90 90)⟩,⟨Z969,(R u57 Z2076 57),(R u60 (R u57 Z3003 57) 60),Z969⟩⟩,⟨⟨Z162,(R u121 Z1276 121),Z2411,Z3545⟩,⟨Z529,Z1598,Z2642,Z3922⟩,⟨(R u65 Z840 65),Z1867,Z2850,Z4049⟩,⟨Z1018,Z2170,(R u62 (R u57 Z3112 57) 62),Z1018⟩⟩,⟨⟨(R Z295 u69 69),Z1388,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3633⟩,⟨(R (R Z651 u69 69) u93 93),(R u37 (R u1 Z1678 1) 37),(R u120 Z2674 120),(R Z3962 u90 90)⟩,⟨Z884,(R u101 Z1934 101),(R u57 Z2920 57),Z4070⟩,⟨(R Z1123 u94 94),Z2254,(R (R Z3234 u64 64) u191 191),(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1182,Z2329,Z3351⟩,⟨(R u71 Z370 71),(R u62 (R u30 Z1510 30) 62),(R u121 Z2523 121),Z3752⟩,⟨Z754,Z1754,Z2748,(R Z4001 u93 93)⟩,⟨Z940,(R u120 Z2051 120),(R u121 Z2940 121),Z4134⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z1224 120),Z2382,Z3469⟩,⟨Z496,Z1568,Z2590,Z3900⟩,⟨Z797,Z1822,Z2817,(R Z4027 u90 90)⟩,⟨(R (R Z992 u28 28) u148 148),(R u121 Z2093 121),(R u57 Z3013 57),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z182,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2418,Z3598⟩,⟨Z541,(R u30 Z1609 30),Z2646,Z3938⟩,⟨Z864,(R u101 Z1891 101),(R u120 Z2889 120),(R Z4053 u93 93)⟩,⟨Z1022,(R (R Z2193 u44 44) u171 171),(R u57 Z3123 57),Z1022⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1392,Z2465,Z3644⟩,⟨(R u74 Z696 74),(R u101 (R u65 Z1704 65) 101),(R u120 Z2680 120),Z3968⟩,⟨Z897,(R u101 Z1940 101),(R u57 Z2924 57),Z4078⟩,⟨(R Z1127 u94 94),Z2262,Z3253,(R Z1127 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1139 7),(R Z2274 u124 124),(R Z3260 u128 128)⟩,⟨Z334,Z1437,(R Z2485 u128 128),Z3663⟩,⟨(R u7 Z714 7),Z1727,(R u120 Z2692 120),(R Z3981 u90 90)⟩,⟨(R Z911 u90 90),(R u101 (R u71 Z1988 71) 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4087⟩⟩,⟨⟨(R u65 Z64 65),Z1209,(R u62 Z2343 62),Z3385⟩,⟨(R u74 (R u65 Z418 65) 74),(R u62 (R u30 Z1518 30) 62),Z2547,Z3820⟩,⟨Z771,Z1765,(R u62 Z2771 62),Z4016⟩,⟨Z950,(R u120 Z2056 120),(R u121 Z2945 121),Z4146⟩⟩,⟨⟨Z155,(R u57 Z1239 57),Z2389,Z3496⟩,⟨Z509,Z1577,Z2606,(R Z3907 u93 93)⟩,⟨Z802,(R (R Z1843 u44 44) u164 164),(R u120 Z2833 120),Z4036⟩,⟨Z999,Z2117,(R u121 Z3038 121),Z999⟩⟩,⟨⟨Z187,(R (R Z1362 u28 28) u155 155),Z2434,Z3604⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1655 u94 94) u128 128),(R u60 Z2655 60),(R Z3944 u93 93)⟩,⟨Z875,(R u37 Z1906 37),(R (R u120 Z2906 120) u128 128),(R Z4058 u93 93)⟩,⟨Z1056,Z2219,(R u62 (R u30 Z3178 30) 62),Z1056⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1149 7),(R u101 Z2304 101),Z3318⟩,⟨(R u7 Z342 7),(R Z1473 u157 157),(R u57 Z2490 57),Z3670⟩,⟨(R u7 Z723 7),Z1734,(R u37 Z2714 37),Z3986⟩,⟨Z921,Z2011,(R u121 Z2933 121),Z4105⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u120 Z1215 120),Z2356,Z3424⟩,⟨(R u74 Z473 74),Z1553,(R (R Z2563 u58 58) u178 178),Z3825⟩,⟨Z779,Z1791,Z2786,(R Z4020 u90 90)⟩,⟨Z961,(R u57 Z2067 57),(R u60 (R u57 Z3000 57) 60),Z961⟩⟩,⟨⟨Z159,(R u57 Z1248 57),Z2404,Z3506⟩,⟨Z522,Z1588,(R Z2618 u179 179),Z3916⟩,⟨(R u1 Z819 1),Z1851,(R u120 Z2839 120),Z4041⟩,⟨Z1010,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u62 (R u57 Z3106 57) 62),Z1010⟩⟩,⟨⟨Z287,(R (R Z1366 u28 28) u155 155),Z2444,Z3612⟩,⟨Z597,(R u37 (R u1 Z1666 1) 37),(R u60 Z2662 60),Z3959⟩,⟨Z879,(R Z1931 u166 166),(R (R u120 Z2910 120) u128 128),Z4066⟩,⟨(R u30 Z1090 30),Z2250,Z3231,(R u30 Z1090 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1172 71),(R u101 Z2317 101),Z3324⟩,⟨(R u71 Z366 71),(R u30 Z1506 30),(R u57 Z2503 57),Z3701⟩,⟨(R u71 Z746 71),Z1750,(R u101 Z2734 101),Z3991⟩,⟨Z932,(R Z2034 u56 56),(R u121 Z2937 121),Z4113⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z1221 120),Z2368,Z3443⟩,⟨(R u74 Z484 74),Z1564,Z2582,Z3896⟩,⟨Z790,Z1817,Z2798,(R Z4024 u90 90)⟩,⟨Z970,(R u57 Z2080 57),(R u57 Z3010 57),Z970⟩⟩,⟨⟨Z164,(R u121 Z1277 121),Z2412,Z3546⟩,⟨Z535,(R Z1605 u93 93),Z2643,Z3924⟩,⟨(R u65 Z843 65),Z1868,Z2858,(R Z4050 u93 93)⟩,⟨Z1019,Z2185,(R u57 Z3116 57),Z1019⟩⟩,⟨⟨(R Z298 u69 69),Z1389,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3635⟩,⟨Z652,(R u101 (R u65 Z1692 65) 101),Z2676,(R Z3964 u93 93)⟩,⟨Z885,(R u101 Z1937 101),(R u57 Z2921 57),Z4071⟩,⟨(R Z1124 u94 94),Z2256,(R (R Z3235 u64 64) u191 191),(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1183,Z2330,Z3359⟩,⟨Z386,(R u30 Z1511 30),(R u121 Z2525 121),Z3753⟩,⟨Z758,Z1755,Z2753,Z4002⟩,⟨Z943,Z2052,(R u121 Z2941 121),Z4135⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1225,Z2383,Z3473⟩,⟨Z497,Z1569,Z2591,(R Z3903 u90 90)⟩,⟨Z798,Z1825,Z2821,(R Z4028 u90 90)⟩,⟨(R (R Z994 u28 28) u148 148),(R u121 Z2096 121),(R u57 Z3014 57),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨Z183,Z1341,Z2420,Z3599⟩,⟨Z546,Z1614,Z2647,Z3939⟩,⟨Z865,(R u101 Z1892 101),(R u120 Z2891 120),(R Z4054 u93 93)⟩,⟨Z1023,(R (R Z2194 u44 44) u171 171),(R u121 Z3142 121),Z1023⟩⟩,⟨⟨(R u71 Z320 71),Z1393,Z2468,Z3645⟩,⟨(R Z702 u94 94),Z1712,Z2683,Z3971⟩,⟨Z902,(R u37 (R u7 Z1962 7) 37),(R u57 Z2925 57),Z4079⟩,⟨(R Z1128 u94 94),Z2264,Z3256,(R Z1128 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1143 7),(R Z2275 u124 124),(R Z3261 u128 128)⟩,⟨(R u7 Z339 7),(R (R Z1444 u90 90) u124 124),(R Z2486 u128 128),Z3665⟩,⟨(R u7 Z716 7),Z1728,(R Z2697 u124 124),Z3982⟩,⟨(R Z914 u90 90),(R u101 (R u71 Z1997 71) 101),(R u121 Z2930 121),Z4088⟩⟩,⟨⟨(R u65 Z65 65),Z1210,(R u62 Z2345 62),Z3386⟩,⟨(R u65 Z427 65),(R u62 (R u30 Z1519 30) 62),Z2554,Z3821⟩,⟨Z773,Z1773,(R Z2776 u56 56),(R Z4017 u90 90)⟩,⟨Z952,(R u120 Z2057 120),(R u121 Z2980 121),Z4147⟩⟩,⟨⟨Z156,(R u57 Z1242 57),Z2392,Z3500⟩,⟨Z512,Z1584,Z2613,(R Z3908 u93 93)⟩,⟨Z803,(R (R Z1844 u44 44) u164 164),(R u120 Z2834 120),Z4037⟩,⟨Z1000,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3039 121),Z1000⟩⟩,⟨⟨Z188,(R (R Z1363 u28 28) u155 155),Z2435,Z3606⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R Z1656 u94 94) u128 128),(R u60 Z2656 60),Z3945⟩,⟨Z876,(R u37 Z1907 37),(R (R u120 Z2907 120) u128 128),(R Z4059 u93 93)⟩,⟨(R (R Z1075 u69 69) u93 93),Z2220,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R (R Z1075 u69 69) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1167 71),(R u101 Z2310 101),Z3319⟩,⟨(R u7 Z343 7),(R u30 Z1501 30),(R u57 Z2493 57),Z3689⟩,⟨(R u7 Z725 7),Z1735,(R u37 Z2716 37),Z3987⟩,⟨Z922,Z2022,(R u121 Z2934 121),Z4106⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u120 Z1217 120),Z2359,Z3425⟩,⟨(R u74 Z477 74),Z1554,(R (R Z2565 u58 58) u178 178),Z3854⟩,⟨Z782,Z1799,(R u120 Z2791 120),(R Z4021 u90 90)⟩,⟨Z964,(R u57 Z2070 57),(R u60 (R u57 Z3001 57) 60),Z964⟩⟩,⟨⟨Z160,(R u57 Z1250 57),Z2408,Z3519⟩,⟨Z523,Z1589,(R Z2619 u179 179),Z3920⟩,⟨(R u1 Z823 1),Z1865,(R u120 Z2841 120),Z4042⟩,⟨Z1011,(R u74 Z2158 74),(R u62 (R u57 Z3110 57) 62),Z1011⟩⟩,⟨⟨Z290,Z1378,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3613⟩,⟨Z599,(R u37 (R u1 Z1672 1) 37),Z2663,Z3960⟩,⟨Z880,(R u101 Z1932 101),(R (R u120 Z2911 120) u128 128),Z4067⟩,⟨(R u30 Z1091 30),Z2251,(R (R Z3232 u64 64) u191 191),(R u30 Z1091 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1174 71),(R u101 Z2322 101),Z3327⟩,⟨(R u71 Z367 71),(R u62 (R u30 Z1507 30) 62),(R u121 Z2516 121),Z3703⟩,⟨(R u71 Z748 71),Z1752,(R u101 Z2736 101),Z3994⟩,⟨Z935,Z2048,(R u121 Z2938 121),Z4115⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1222,Z2370,Z3445⟩,⟨(R (R u74 Z490 74) u90 90),Z1565,Z2588,Z3897⟩,⟨Z794,Z1818,(R Z2804 u126 126),(R Z4025 u90 90)⟩,⟨Z973,(R u57 Z2083 57),(R u57 Z3011 57),Z973⟩⟩,⟨⟨Z179,(R (R Z1282 u90 90) u93 93),Z2414,Z3547⟩,⟨Z538,Z1606,Z2644,Z3927⟩,⟨(R u65 Z849 65),Z1869,(R u120 Z2886 120),(R Z4051 u93 93)⟩,⟨Z1020,Z2188,(R u57 Z3117 57),Z1020⟩⟩,⟨⟨(R u7 Z303 7),Z1390,Z2462,Z3637⟩,⟨(R u30 Z655 30),(R u101 (R u65 Z1698 65) 101),Z2677,Z3965⟩,⟨Z891,(R u101 Z1938 101),(R u57 Z2922 57),Z4073⟩,⟨Z1125,Z2258,(R (R Z3236 u64 64) u191 191),Z1125⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1194,(R u62 Z2332 62),Z3372⟩,⟨Z387,(R u62 (R u30 Z1513 30) 62),(R u121 Z2529 121),Z3754⟩,⟨Z764,Z1758,(R u62 Z2758 62),Z4005⟩,⟨Z945,(R u120 Z2053 120),(R u121 Z2942 121),Z4139⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z1226 120),Z2385,Z3475⟩,⟨Z499,Z1571,Z2593,(R Z3904 u90 90)⟩,⟨Z799,Z1831,Z2824,(R Z4029 u90 90)⟩,⟨(R (R Z995 u28 28) u148 148),(R u121 Z2100 121),(R u57 Z3015 57),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨Z184,Z1353,Z2430,Z3601⟩,⟨Z551,Z1638,(R u60 Z2649 60),Z3940⟩,⟨Z866,(R u101 Z1898 101),(R u120 Z2895 120),(R Z4055 u93 93)⟩,⟨(R Z1046 u5 5),(R (R Z2195 u44 44) u171 171),(R u121 Z3143 121),(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z321 71),Z1425,Z2470,Z3647⟩,⟨Z705,Z1723,(R u120 Z2685 120),Z3972⟩,⟨Z903,(R u37 (R u7 Z1971 7) 37),(R u57 Z2926 57),Z4080⟩,⟨Z1129,Z2267,Z3257,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1146 7),(R u37 Z2278 37),(R Z3262 u128 128)⟩,⟨(R u7 Z340 7),(R u30 Z1448 30),(R Z2487 u128 128),Z3666⟩,⟨(R u7 Z720 7),Z1729,(R u37 Z2703 37),(R Z3983 u93 93)⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),(R u121 Z2931 121),Z4092⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u120 Z1212 120),(R u62 Z2346 62),Z3388⟩,⟨(R u74 Z467 74),(R u62 (R u30 Z1520 30) 62),Z2560,Z3823⟩,⟨Z775,Z1787,(R u120 Z2780 120),(R (R Z4018 u90 90) u93 93)⟩,⟨Z954,Z2059,(R (R (R Z2998 u90 90) u124 124) u126 126),Z4152⟩⟩,⟨⟨Z157,(R u57 Z1244 57),Z2394,Z3501⟩,⟨Z515,Z1585,(R Z2615 u179 179),Z3910⟩,⟨Z804,Z1848,(R u120 Z2836 120),Z4038⟩,⟨Z1008,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z3040 121),Z1008⟩⟩,⟨⟨Z189,(R (R Z1364 u28 28) u155 155),Z2437,Z3608⟩,⟨Z577,(R Z1657 u128 128),Z2657,Z3946⟩,⟨Z877,(R u37 Z1910 37),(R u120 Z2908 120),(R Z4060 u93 93)⟩,⟨Z1076,Z2221,Z3211,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1169 71),(R u101 Z2313 101),Z3321⟩,⟨(R u7 Z344 7),(R u30 Z1502 30),(R u57 Z2497 57),Z3691⟩,⟨(R Z728 u143 143),Z1737,(R Z2722 u181 181),Z3989⟩,⟨Z924,Z2026,(R u121 Z2935 121),Z4108⟩⟩,⟨⟨(R u65 Z71 65),Z1219,Z2362,Z3427⟩,⟨(R u74 Z479 74),Z1558,(R (R Z2566 u58 58) u178 178),Z3866⟩,⟨Z787,Z1813,(R u120 Z2792 120),(R Z4022 u90 90)⟩,⟨Z966,(R u57 Z2074 57),(R u60 (R u57 Z3002 57) 60),Z966⟩⟩,⟨⟨Z161,(R u57 Z1251 57),Z2409,Z3525⟩,⟨Z525,Z1597,Z2641,Z3921⟩,⟨(R Z833 u145 145),Z1866,Z2843,Z4045⟩,⟨Z1017,Z2164,(R u62 (R u57 Z3111 57) 62),Z1017⟩⟩,⟨⟨Z293,Z1384,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3632⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1677 1) 37),(R u60 Z2667 60),Z3961⟩,⟨Z882,(R u101 Z1933 101),(R u57 Z2919 57),Z4069⟩,⟨(R u30 Z1094 30),Z2253,(R (R Z3233 u64 64) u191 191),(R u30 Z1094 30)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1175 71),Z2325,Z3328⟩,⟨(R u71 Z369 71),(R u62 (R u30 Z1509 30) 62),(R u121 Z2519 121),Z3706⟩,⟨(R u71 Z751 71),Z1753,(R u101 Z2742 101),(R Z3999 u90 90)⟩,⟨Z938,(R u120 Z2049 120),(R u121 Z2939 121),Z4132⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z1223 120),Z2373,Z3449⟩,⟨Z493,Z1566,Z2589,Z3899⟩,⟨Z796,Z1819,Z2806,(R Z4026 u90 90)⟩,⟨Z982,Z2086,(R u57 Z3012 57),Z982⟩⟩,⟨⟨Z181,(R u30 Z1293 30),Z2415,Z3550⟩,⟨Z540,(R u30 Z1608 30),Z2645,Z3928⟩,⟨Z859,(R u37 (R Z1888 u5 5) 37),(R u120 Z2888 120),(R Z4052 u93 93)⟩,⟨Z1021,(R (R Z2191 u44 44) u171 171),(R u57 Z3118 57),Z1021⟩⟩,⟨⟨(R u7 Z312 7),Z1391,Z2463,Z3641⟩,⟨Z680,(R u101 (R u65 Z1703 65) 101),(R u120 Z2679 120),Z3966⟩,⟨Z894,(R u101 Z1939 101),(R u57 Z2923 57),Z4074⟩,⟨(R Z1126 u94 94),Z2260,Z3251,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1199,(R u62 Z2335 62),Z3382⟩,⟨(R u1 Z401 1),(R u62 (R u30 Z1515 30) 62),Z2541,Z3756⟩,⟨Z765,Z1760,Z2760,Z4008⟩,⟨Z947,(R u120 Z2054 120),(R u121 Z2943 121),Z4141⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z1227 120),Z2386,Z3491⟩,⟨Z500,Z1572,Z2594,Z3905⟩,⟨Z800,(R (R Z1839 u44 44) u164 164),(R Z2829 u56 56),(R Z4033 u90 90)⟩,⟨(R (R Z996 u28 28) u148 148),(R u121 Z2102 121),(R u121 Z3036 121),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨Z185,Z1355,Z2432,Z3602⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R Z1653 u94 94),Z2650,(R Z3942 u90 90)⟩,⟨Z868,(R u101 Z1901 101),(R u120 Z2898 120),(R Z4056 u93 93)⟩,⟨(R Z1047 u5 5),Z2217,(R (R Z3155 u93 93) u126 126),(R Z1047 u5 5)⟩⟩,⟨⟨(R u71 Z330 71),Z1426,(R Z2482 u128 128),Z3651⟩,⟨(R u7 Z710 7),Z1724,(R u120 Z2686 120),Z3974⟩,⟨Z906,(R u37 (R u7 Z1973 7) 37),(R u57 Z2927 57),Z4085⟩,⟨(R u7 Z1135 7),(R Z2270 u124 124),(R Z3258 u128 128),(R u7 Z1135 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
