import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2475657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302066276) (lf 57349) (lf 57349)) (lf 127005875364007) (lf 565315) (lf 974899)) (node (node (lf 385041) (lf 12214460470) (lf 385041) (lf 385041)) (lf 4228259887) (lf 184723389923404) (lf 139105067049149)) (node (node (lf 101715631349911) (lf 139653412798566) (lf 101715631349911) (lf 101715631349911)) (lf 1499191) (lf 1826911) (lf 3326247)) (node (lf 35736342732817) (lf 95509714816837451367415836) (lf 7047274537) (lf 3309935))) (node (node (node (lf 1089541) (lf 126454307012636) (lf 1089541) (lf 1089541)) (lf 101716168335497) (lf 1468216364241534982) (lf 2023603)) (node (node (lf 2214731789) (lf 126456320278586) (lf 2214731789) (lf 2214731789)) (lf 16040583343) (lf 761939) (lf 1148555360443678942)) (node (lf 120409073885339) (lf 9076653869361651826838) (lf 123709958095056) (lf 3424565)) (node (lf 123708011454617) (lf 35738356244511) (lf 68726792478821) (lf 3359103))) (node (node (node (lf 7231862348606289805445) (lf 138549740404776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 102815948431523) (lf 1695949) (lf 7986798647)) (node (node (lf 1812127763) (lf 1835203) (lf 1812127763) (lf 1812127763)) (lf 12953460911) (lf 9076798001593970114710) (lf 3449251)) (node (lf 121508719730843) (lf 105016045559987) (lf 59930430972003) (lf 3408193)) (node (lf 55528894275619) (lf 140200686117047) (lf 16980484269) (lf 12214919222))) (node (node (node (lf 10268778629) (lf 12214255668) (lf 10268778629) (lf 10268778629)) (lf 90673421238059478307651620) (lf 14027432077) (lf 8255135803)) (node (node (lf 85771907383428) (lf 16913129596) (lf 85771907383428) (lf 85771907383428)) (lf 3557187603) (lf 8389369933) (lf 3227927)) (node (lf 2080595991) (lf 33539064504365) (lf 1892455) (lf 3244383)) (node (lf 1026913085091496068) (lf 1441187619047702576) (lf 17114718383) (lf 16912449543)))) (node (node (node (node (lf 286739) (lf 92369446043676) (lf 286739) (lf 286739)) (lf 8486322024707295297670) (lf 1614019) (lf 811091)) (node (node (lf 647199) (lf 125356540198966) (lf 647199) (lf 647199)) (lf 4228243495) (lf 15101206733) (lf 1139548161054572732)) (node (lf 720660063086346376) (lf 11437260579116744491030) (lf 123710025195679) (lf 3195179)) (node (lf 123705863954589) (lf 103916399599773) (lf 7315742819) (lf 3391859))) (node (node (node (lf 4630585349) (lf 11274715176) (lf 4630585349) (lf 4630585349)) (lf 792726454291169416) (lf 13356277897) (lf 1859795)) (node (node (lf 82209907429036952849055752) (lf 13087801408) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622125) (lf 761877) (lf 1148553160883421374)) (node (lf 1286173) (lf 101717107875993) (lf 123709957996704) (lf 3359031)) (node (lf 2885984291) (lf 69823350956079) (lf 68726792233005) (lf 3473791))) (node (node (node (lf 319495) (lf 102266124582956) (lf 319495) (lf 319495)) (lf 129205167055019) (lf 1794255) (lf 16577781975)) (node (node (lf 10403111059) (lf 16912449603) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 6376087579) (lf 3383707)) (node (lf 121508719730829) (lf 102816351084699) (lf 13134568226422340206628) (lf 3547567)) (node (lf 55528894308389) (lf 105015911309471) (lf 130307497500845) (lf 12886007872))) (node (node (node (lf 11342585993) (lf 647220) (lf 11342585993) (lf 11342585993)) (lf 95119232770189) (lf 15906611405) (lf 16980598971)) (node (node (lf 87421443301523) (lf 15302574180) (lf 87421443301523) (lf 87421443301523)) (lf 12550856883) (lf 139103322218715) (lf 3244315)) (node (lf 10805829783) (lf 68723570860077) (lf 108203214782563847118798918) (lf 3514795)) (node (lf 56628540153895) (lf 1441187618913386528) (lf 9372022478413690945710) (lf 11275534376)))) (node (node (node (node (lf 1335429) (lf 102265050841116) (lf 1335429) (lf 1335429)) (lf 10920688686960707141640) (lf 1613893) (lf 2023669)) (node (node (lf 1302673) (lf 105565599039546) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 1712273) (lf 2089087)) (node (lf 828750302635262088) (lf 11437512784544503480342) (lf 140202699612375) (lf 3457325)) (node (lf 88521223381137) (lf 139101174472877) (lf 8255266859) (lf 3187075))) (node (node (node (lf 10000343173) (lf 11274838056) (lf 10000343173) (lf 10000343173)) (lf 1400875) (lf 13289160840) (lf 16980549861)) (node (node (lf 11879456905) (lf 15033958464) (lf 11879456905) (lf 11879456905)) (lf 35737416605713) (lf 135804653068487) (lf 3219847)) (node (lf 85837127537679366701088780) (lf 101717040758936) (lf 7181475939) (lf 3522871)) (node (lf 11476967587) (lf 69823216705583) (lf 15906726061) (lf 10470088732))) (node (node (node (lf 1368199) (lf 11543371820) (lf 1368199) (lf 1368199)) (lf 1053944579064430763) (lf 1925339) (lf 2056315)) (node (node (lf 3556941843) (lf 1753295) (lf 3556941843) (lf 3556941843)) (lf 12953460905) (lf 16846135515) (lf 3211535)) (node (lf 8117414157133615939724) (lf 9224227824150619963546) (lf 134706081079493) (lf 3244363)) (node (lf 95119098552483) (lf 140200551833775) (lf 69826438324327) (lf 1753095))) (node (node (node (lf 95118293082253) (lf 15301640244) (lf 95118293082253) (lf 95118293082253)) (lf 6936768500368374268044) (lf 663631) (lf 16846250171)) (node (node (lf 118208171548823) (lf 15302656100) (lf 118208171548823) (lf 118208171548823)) (lf 12550824083) (lf 123709890863261) (lf 3473693)) (node (lf 12819095707) (lf 68723839311925) (lf 1108016365720846534) (lf 3457381)) (node (lf 96218610196643) (lf 106115557171377) (lf 15973843152) (lf 12483493946)))) (node (node (node (node (lf 1335443) (lf 13892812828) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 15369543813) (lf 2007219)) (node (node (lf 1433759) (lf 13893058618) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 679955) (lf 14093884496544365527102)) (node (lf 10404368998033204142098) (lf 7010591510958326464662) (lf 9371950412022486253726) (lf 3260721)) (node (lf 123705863938193) (lf 1135012671898730652) (lf 16846282987) (lf 3416479))) (node (node (node (lf 13221601413) (lf 14362673192) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318601250) (lf 745551) (lf 974951)) (node (node (lf 14027202705) (lf 139650862661696) (lf 14027202705) (lf 14027202705)) (lf 106114751783085) (lf 999917328870719638) (lf 3293443)) (node (lf 103914386186389) (lf 94902964506261946789871642) (lf 15772475619) (lf 3522875)) (node (lf 8338730055520019054755) (lf 106115691405471) (lf 16980484325) (lf 11543830572))) (node (node (node (lf 1188959098322862084) (lf 125355869110316) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 26941055131685) (lf 7315628109) (lf 8389615675)) (node (node (lf 3556941829) (lf 15302516836) (lf 3556941829) (lf 3556941829)) (lf 1466419) (lf 9224371956933029675162) (lf 3326223)) (node (lf 2214846491) (lf 35738222026805) (lf 1062975421309026468) (lf 3391829)) (node (lf 125905692598437) (lf 9371810785588483047582) (lf 17114718443) (lf 15301640199))) (node (node (node (lf 918820095555379332) (lf 102266795671606) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707709974640019669132) (lf 1712335) (lf 1711436586065690684)) (node (node (lf 7895918115861830975622) (lf 126459138850916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387141674136125460) (lf 1008927827197264028) (lf 3211559)) (node (lf 14966841503) (lf 33538661785629) (lf 1108016365720617126) (lf 3457383)) (node (lf 127005338443943) (lf 869299194305118368) (lf 15973613744) (lf 1245263))))) (node (node (node (node (node (lf 155653) (lf 15436284006) (lf 155653) (lf 155653)) (lf 6715398561535624495238) (lf 581699) (lf 1007715)) (node (node (lf 647185) (lf 13893025846) (lf 647185) (lf 647185)) (lf 7449485359) (lf 15101206733) (lf 139104664527069)) (node (node (lf 101715094462601) (lf 139654889193596) (lf 101715094462601) (lf 101715094462601)) (lf 30239992635415) (lf 1576312102422429726) (lf 3408169)) (node (lf 1297054836638056464) (lf 106115557187757) (lf 7047258153) (lf 3342703))) (node (node (node (lf 872488965) (lf 138548935098396) (lf 872488965) (lf 872488965)) (lf 101716705222821) (lf 15503909063) (lf 2056419)) (node (node (lf 2214731785) (lf 138550948364346) (lf 2214731785) (lf 2214731785)) (lf 8781505959783715651750) (lf 680005) (lf 1148555360443678910)) (node (lf 102815008776339) (lf 9076653868811560468630) (lf 1013431976714698912) (lf 3473717)) (node (lf 123708011454609) (lf 69823350956091) (lf 68726792478765) (lf 3383707))) (node (node (node (lf 1105927) (lf 139649252048936) (lf 1105927) (lf 1105927)) (lf 129204227498147) (lf 1679555) (lf 17114783975)) (node (node (lf 10134659219) (lf 15301640259) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 1794139) (lf 3482023)) (node (lf 88521223348365) (lf 105015911276699) (lf 59930430971973) (lf 3440961)) (node (lf 29140078370853) (lf 140200686117039) (lf 15906480301) (lf 12482723847))) (node (node (node (lf 11342520453) (lf 12482723892) (lf 11342520453) (lf 11342520453)) (lf 90673421238059478307602444) (lf 14832738501) (lf 17114833147)) (node (node (lf 1237015) (lf 17046683727) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 6241755165) (lf 3277079)) (node (lf 6375596059) (lf 33539064504349) (lf 61029942616163) (lf 3277151)) (node (lf 1026915284114751620) (lf 1441187619047702560) (lf 140203773485287) (lf 16912539772)))) (node (node (node (node (lf 9518817198302440767492) (lf 94568469331996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 1630403) (lf 811059)) (node (node (lf 647215) (lf 126456051843126) (lf 647215) (lf 647215)) (lf 7449468967) (lf 14027432081) (lf 1139548160517701820)) (node (lf 828750302635278484) (lf 11437512784544503578662) (lf 140202833862871) (lf 3309867)) (node (lf 106113677910169) (lf 139100906021037) (lf 7315742763) (lf 3424627))) (node (node (node (lf 2483200005) (lf 100066832859176) (lf 2483200005) (lf 2483200005)) (lf 828755251310133384) (lf 13960265924) (lf 1859763)) (node (node (lf 10805715085) (lf 12885549120) (lf 10805715085) (lf 10805715085)) (lf 35737416622121) (lf 565269) (lf 9408965512754617893054)) (node (lf 51129505521691) (lf 106115288604825) (lf 123709823778976) (lf 3408183)) (node (lf 2886000675) (lf 69823350956063) (lf 13429720636300764741676) (lf 3539327))) (node (node (node (lf 581639) (lf 105564659515436) (lf 581639) (lf 581639)) (lf 129205167022243) (lf 1925327) (lf 16577781943)) (node (node (lf 7748434236364146507923) (lf 16913031292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460909) (lf 6107586587) (lf 3178761)) (node (lf 6936696433977169445004) (lf 7010609527555859234970) (lf 13134550210374361710628) (lf 3227975)) (node (lf 55528088969221) (lf 140200551866551) (lf 139104127393965) (lf 1597575))) (node (node (node (lf 11342651529) (lf 1695796) (lf 11342651529) (lf 11342651529)) (lf 130303739125901) (lf 14832738445) (lf 17114816747)) (node (node (lf 100615582834835) (lf 15436791910) (lf 100615582834835) (lf 100615582834835)) (lf 12282388643) (lf 123709890977949) (lf 3326235)) (node (lf 12819112095) (lf 68723570860061) (lf 108203214755541699262988326) (lf 3375461)) (node (lf 56628540203047) (lf 106115691421881) (lf 16040960209) (lf 11543969836)))) (node (node (node (node (lf 1597573) (lf 105563585773596) (lf 1597573) (lf 1597573)) (lf 10920940892388331929636) (lf 6778560517) (lf 2056437)) (node (node (lf 1433745) (lf 12482797626) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 15101206673) (lf 14093884496544902529118)) (node (lf 1269787) (lf 105015642841255) (lf 140202699579551) (lf 3522861)) (node (lf 106113677893785) (lf 139101174472861) (lf 16040960235) (lf 3219847))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (lf 58827831877675) (lf 13960265864) (lf 16913440996)) (node (node (lf 14026940553) (lf 125357211287616) (lf 14026940553) (lf 14026940553)) (lf 35737416572945) (lf 122609976533143) (lf 3227907)) (node (lf 85837127663781805736230924) (lf 105565532782744) (lf 15504023779) (lf 3359035)) (node (lf 12013838499) (lf 69823216672799) (lf 139104127639781) (lf 11274616839))) (node (node (node (lf 1630343) (lf 13892943916) (lf 1630343) (lf 1630343)) (lf 1053944578930204834) (lf 1053962173398220994) (lf 8523849851)) (node (node (lf 29139004465157) (lf 1835087) (lf 29139004465157) (lf 29139004465157)) (lf 11879653521) (lf 14832853147) (lf 3244303)) (node (lf 8117414155484147122316) (lf 9224218816401005428890) (lf 130307497435301) (lf 3293515)) (node (lf 125905424130211) (lf 140200551833759) (lf 69826438291503) (lf 1753223))) (node (node (node (lf 95118293049477) (lf 15435874356) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488486564) (lf 647239) (lf 16846119099)) (node (node (lf 118209782161559) (lf 15436873830) (lf 118209782161559) (lf 118209782161559)) (lf 837769598262853778) (lf 139103322218653) (lf 3178785)) (node (lf 14966579355) (lf 35738221912093) (lf 1108016365720846502) (lf 3539301)) (node (lf 100616656707747) (lf 106115557171361) (lf 15973843120) (lf 12886147136)))) (node (node (node (node (lf 1597587) (lf 14362574876) (lf 1597587) (lf 1597587)) (lf 101716168335525) (lf 125907840311429) (lf 2056439)) (node (node (lf 1695919) (lf 14362820666) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 14698602707) (lf 14093884494345342271550)) (node (lf 10404369013426501148690) (lf 9076653869361651925158) (lf 123710025212113) (lf 3309873)) (node (lf 123708011454621) (lf 1135011022429847708) (lf 16040943787) (lf 3441021))) (node (node (node (lf 11074183301) (lf 15033761832) (lf 11074183301) (lf 11074183301)) (lf 96218878664867) (lf 876623) (lf 974903)) (node (node (lf 7674638256168252833928) (lf 1753155) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702701) (lf 1108007568553951382) (lf 3326211)) (node (lf 121506572230805) (lf 94905178124558541550665770) (lf 15504007331) (lf 3178813)) (node (lf 1351717) (lf 140200686117051) (lf 15906676941) (lf 425991))) (node (node (node (lf 84122371432581) (lf 126455380754476) (lf 84122371432581) (lf 84122371432581)) (lf 59926672416811) (lf 14027432133) (lf 8523833451)) (node (node (lf 86321931657363) (lf 15435874383) (lf 86321931657363) (lf 86321931657363)) (lf 3691421747) (lf 1810525) (lf 3490065)) (node (lf 2214846487) (lf 35738222026797) (lf 1099004218327990436) (lf 3424597)) (node (lf 125905424130181) (lf 9371806279240076607646) (lf 16040943791) (lf 15301927012))) (node (node (node (lf 918828891648401540) (lf 105565330604086) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 1695943) (lf 1711436586065559612)) (node (node (lf 7896026202252887867526) (lf 138553766936676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1387137825643986964) (lf 1135030266232520860) (lf 3227943)) (node (lf 8191210140627843104918) (lf 68723570810925) (lf 9076870067985174806694) (lf 3178861)) (node (lf 127005875314855) (lf 869299194305052832) (lf 15839396016) (lf 1695896))))) (node (node (node (node (node (lf 286725) (lf 16912679036) (lf 286725) (lf 286725)) (lf 8486285992611741450374) (lf 680003) (lf 1007699)) (node (node (lf 385031) (lf 14362787894) (lf 385031) (lf 385031)) (lf 3154468903) (lf 1712333) (lf 1139548161054703836)) (node (lf 101715094446217) (lf 34638307581975) (lf 123710025195735) (lf 3457321)) (node (lf 88521357631641) (lf 106115557187741) (lf 1925227) (lf 3482023))) (node (node (node (lf 1409359877) (lf 139648446742556) (lf 1409359877) (lf 1409359877)) (lf 6789194545579406164104) (lf 8486466157489704943750) (lf 2056403)) (node (node (lf 3288473609) (lf 139650460008506) (lf 3288473609) (lf 3288473609)) (lf 1450033) (lf 679957) (lf 1148555360443547838)) (node (lf 981871590655615122) (lf 106115288719529) (lf 123709958095008) (lf 3506485)) (node (lf 7084274890716363292816) (lf 35738356211759) (lf 68726792429613) (lf 3408255))) (node (node (node (lf 73735) (lf 11543150636) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 1794253) (lf 17114783959)) (node (node (lf 10403094675) (lf 15302418532) (lf 10403094675) (lf 10403094675)) (lf 97318390276241) (lf 6376104027) (lf 3514795)) (node (lf 103914386137229) (lf 105015911211163) (lf 59930430971941) (lf 3506497)) (node (lf 55528357437477) (lf 140200686117023) (lf 139104127590605) (lf 12483354682))) (node (node (node (lf 92919001391241) (lf 12885426228) (lf 92919001391241) (lf 92919001391241)) (lf 97318390292645) (lf 15906480325) (lf 16980599019)) (node (node (lf 10256632915856606773254) (lf 17047347326) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 3691405347) (lf 8389369885) (lf 3326231)) (node (lf 4228112407) (lf 68723570860085) (lf 57731273482279) (lf 3318163)) (node (lf 1368103) (lf 11806208975238779502624) (lf 131407411994799) (lf 17046757502)))) (node (node (node (node (lf 1106053) (lf 10469408796) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 1728707) (lf 679987)) (node (node (lf 9961593105864873607174) (lf 138550679928886) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 1843409) (lf 9335178535360133824700)) (node (lf 828746454143238280) (lf 11437512784544503578646) (lf 123710025162911) (lf 3391789)) (node (lf 123705863954585) (lf 139100906021021) (lf 7449960491) (lf 3252619))) (node (node (node (lf 4630814725) (lf 102265856147496) (lf 4630814725) (lf 4630814725)) (lf 828759099802173576) (lf 114362498449544) (lf 1728691)) (node (node (lf 14026940557) (lf 13893107776) (lf 14026940557) (lf 14026940557)) (lf 35737416605737) (lf 1531274456344330260) (lf 3187075)) (node (lf 51129237069837) (lf 105565532897448) (lf 1859683) (lf 3424567)) (node (lf 6644097059) (lf 34638576148527) (lf 15906726117) (lf 1245191))) (node (node (node (lf 1122439) (lf 11543273516) (lf 1122439) (lf 1122439)) (lf 837765199746654370) (lf 1794243) (lf 16577650871)) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (lf 11879686289) (lf 14967087323) (lf 3227913)) (node (lf 8117288054694580748428) (lf 9224227824150620029098) (lf 13134568224772871192612) (lf 3162443)) (node (lf 29140078338053) (lf 140200551866543) (lf 9298226494919463764140) (lf 1105999))) (node (node (node (lf 6198790635083801870468) (lf 1753140) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 103915728511141) (lf 15906480269) (lf 17114816731)) (node (node (lf 118207768879251) (lf 16913186940) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 139103053766813) (lf 3391773)) (node (lf 14966595743) (lf 35738221977645) (lf 108203214782563297027211302) (lf 3391845)) (node (lf 88858040197222780681601030) (lf 106115691421857) (lf 16040960177) (lf 1245236)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 10920940888539839889416) (lf 15369609413) (lf 2007267)) (node (node (lf 1302663) (lf 13087752250) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 1728595) (lf 14093884496544902529086)) (node (lf 50031738724379) (lf 100617327796375) (lf 8265145767599913156766) (lf 3178801)) (node (lf 123705863938201) (lf 139100905906333) (lf 16846266603) (lf 3375485))) (node (node (node (lf 13221568645) (lf 11274936360) (lf 13221568645) (lf 13221568645)) (lf 10994520702001000833058) (lf 13960249480) (lf 2023543)) (node (node (lf 11879587985) (lf 126456722931776) (lf 11879587985) (lf 11879587985)) (lf 11215841098488869093392) (lf 135804116066455) (lf 3252619)) (node (lf 88521223397525) (lf 1531963) (lf 15772459235) (lf 3391803)) (node (lf 11476983971) (lf 106115691405495) (lf 130307900350637) (lf 11275395112))) (node (node (node (lf 1122313) (lf 14362705964) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 1679437) (lf 8389615723)) (node (node (lf 1946329093) (lf 1835215) (lf 1946329093) (lf 1946329093)) (lf 12953460881) (lf 14967070931) (lf 3260687)) (node (lf 8117414157133615890572) (lf 9224227823600260169882) (lf 1099008066820260036) (lf 3342667)) (node (lf 125905692565667) (lf 7084410014100092207262) (lf 13503516619794991923246) (lf 1835015))) (node (node (node (lf 112710479093893) (lf 16912449588) (lf 112710479093893) (lf 112710479093893)) (lf 8707655931444491223180) (lf 778319) (lf 2072701)) (node (node (lf 118209782145171) (lf 16913268860) (lf 118209782145171) (lf 118209782145171)) (lf 11363464594523139899412) (lf 139103053652125) (lf 3277089)) (node (lf 12819095703) (lf 68723839311917) (lf 1071983720075411622) (lf 3359079)) (node (lf 127004935774371) (lf 7121298999747529801888) (lf 130857723101360) (lf 1245251)))) (node (node (node (node (lf 1597603) (lf 15033663516) (lf 1597603) (lf 1597603)) (lf 101716705222823) (lf 1026932878448541828) (lf 2023651)) (node (node (lf 927837191354318982) (lf 15033909306) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 14430134419) (lf 115457101795695841518534718)) (node (lf 102815008792731) (lf 9076653869361651925142) (lf 123710025212065) (lf 3375413)) (node (lf 106113677861009) (lf 1564735) (lf 9224444023324234498218) (lf 3473789))) (node (node (node (lf 13221666949) (lf 125355600674856) (lf 13221666949) (lf 13221666949)) (lf 102816082665643) (lf 876635) (lf 8523800679)) (node (node (lf 1204243) (lf 1753283) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 1108003719927611542) (lf 3350935)) (node (lf 103914386186381) (lf 94905178124558541550665754) (lf 15772442787) (lf 3350935)) (node (lf 29139809902627) (lf 106115691372719) (lf 15906676909) (lf 1105972))) (node (node (node (lf 9731907717) (lf 138550008840236) (lf 9731907717) (lf 9731907717)) (lf 59926403964965) (lf 14832771277) (lf 8523833435)) (node (node (lf 86321931657349) (lf 15436734566) (lf 86321931657349) (lf 86321931657349)) (lf 3959857203) (lf 8389369947) (lf 3162391)) (node (lf 4228128799) (lf 35738222026781) (lf 9003074083391570215076) (lf 3490133)) (node (lf 125905692565637) (lf 1581121) (lf 17114718439) (lf 15435874311))) (node (node (node (lf 918828892453707908) (lf 12214362166) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719403) (lf 1827023) (lf 14020088513050138345532)) (node (node (lf 7896026205551422750854) (lf 139653278580836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363464594523139899412) (lf 1135028616763637916) (lf 3260711)) (node (lf 1318945) (lf 68723570810909) (lf 7047274597) (lf 3211631)) (node (lf 127005338427555) (lf 869299194036617376) (lf 1007735) (lf 1753240))))) (node (node (node (node (node (lf 548869) (lf 17046896766) (lf 548869) (lf 548869)) (lf 8486322024707362447494) (lf 811075) (lf 1007667)) (node (node (lf 385055) (lf 15033876534) (lf 385055) (lf 385055)) (lf 7449468971) (lf 14027432081) (lf 1139548161054703804)) (node (lf 6789122479188201341064) (lf 65424633159703) (lf 140202833862875) (lf 3522857)) (node (lf 106113677910173) (lf 139101174472891) (lf 7449976939) (lf 3359091))) (node (node (node (lf 2483101701) (lf 94569274638376) (lf 2483101701) (lf 2483101701)) (lf 828759099802173604) (lf 14027382981) (lf 2056371)) (node (node (lf 3288604689) (lf 12885450816) (lf 3288604689) (lf 3288604689)) (lf 26941189365801) (lf 761925) (lf 1148555359906676926)) (node (lf 981886983952621714) (lf 106115288719513) (lf 1013431976714698912) (lf 3522869)) (node (lf 2617548835) (lf 69823350956087) (lf 59930162339885) (lf 3441023))) (node (node (node (lf 188423) (lf 100067101294636) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 1925325) (lf 17114783927)) (node (node (lf 12013707411) (lf 15436636262) (lf 12013707411) (lf 12013707411)) (lf 11879686313) (lf 6241869851) (lf 3547567)) (node (lf 121508719730837) (lf 138001528610971) (lf 57731139018789) (lf 3522881)) (node (lf 29139809902597) (lf 105015911309487) (lf 139104127590573) (lf 12885426183))) (node (node (node (lf 10268844169) (lf 1597492) (lf 10268844169) (lf 10268844169)) (lf 97318390292621) (lf 13758931085) (lf 16980599003)) (node (node (lf 1252017190627065862) (lf 1835222) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 3691405331) (lf 68725718491165) (lf 3195163)) (node (lf 10805829787) (lf 33539064438813) (lf 61029942616103) (lf 3342687)) (node (lf 30239724216359) (lf 1441187619047604256) (lf 140203773452463) (lf 10470227996)))) (node (node (node (node (lf 1204357) (lf 100066027552796) (lf 1204357) (lf 1204357)) (lf 57727649128487) (lf 1859779) (lf 13651140118577370775602)) (node (node (lf 1187975) (lf 139650191573046) (lf 1187975) (lf 1187975)) (lf 11879702699) (lf 15101206673) (lf 1139544861982818492)) (node (lf 828750302635278472) (lf 11437512780695877238806) (lf 140202833862815) (lf 3440941)) (node (lf 123708011454623) (lf 106115557073053) (lf 7181459499) (lf 3449251))) (node (node (node (lf 9463472261) (lf 105564391079976) (lf 9463472261) (lf 9463472261)) (lf 828759099802157192) (lf 114362498449544) (lf 9224480056518695862450)) (node (node (lf 10805715081) (lf 14362869824) (lf 10805715081) (lf 10805715081)) (lf 26941055115281) (lf 122609976631495) (lf 3195139)) (node (lf 85835946946058649289785356) (lf 105565532897432) (lf 6913040483) (lf 3473719)) (node (lf 11208532131) (lf 69823216705591) (lf 16980484331) (lf 1245319))) (node (node (node (lf 1237127) (lf 13087637548) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 1925315) (lf 966760)) (node (node (lf 29139004465171) (lf 1753167) (lf 29139004465171) (lf 29139004465171)) (lf 106114751733905) (lf 14832853203) (lf 3162383)) (node (lf 8117414157133615939732) (lf 9224227824150620029082) (lf 130307497681093) (lf 3195211)) (node (lf 55528894341157) (lf 140200551866527) (lf 1957999) (lf 1695879))) (node (node (node (lf 86321394720901) (lf 1835060) (lf 86321394720901) (lf 86321394720901)) (lf 130303739076749) (lf 8707854109071898083468) (lf 17114816699)) (node (node (lf 100615985504407) (lf 17047404670) (lf 100615985504407) (lf 100615985504407)) (lf 12550824099) (lf 139103322218701) (lf 3440925)) (node (lf 10671579287) (lf 35738221977629) (lf 131407143297191) (lf 3424613)) (node (lf 88859811084653856798556166) (lf 106115691389105) (lf 16040730801) (lf 12215058486)))) (node (node (node (node (lf 1335431) (lf 10469629980) (lf 1335431) (lf 1335431)) (lf 10920940892388331913224) (lf 13758931077) (lf 2007251)) (node (node (lf 1433735) (lf 12482895930) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 745555) (lf 14093884496544902398014)) (node (lf 10404224882845128286226) (lf 105015642742935) (lf 9371954918371161129118) (lf 3244337)) (node (lf 106113677893777) (lf 864795044787617948) (lf 15906726059) (lf 3391869))) (node (node (node (lf 10000375941) (lf 13892911144) (lf 10000375941) (lf 10000375941)) (lf 10994736874783114616866) (lf 647245) (lf 1040503)) (node (node (lf 14027071633) (lf 138551351017536) (lf 14027071633) (lf 14027071633)) (lf 97318524526761) (lf 1108007568553951430) (lf 3285391)) (node (lf 86322065875085) (lf 33539064422427) (lf 15369789603) (lf 3440955)) (node (lf 12013854883) (lf 106115691405487) (lf 139104127639725) (lf 11543085063))) (node (node (node (lf 22541129293829) (lf 15033794604) (lf 22541129293829) (lf 22541129293829)) (lf 1417261) (lf 7315497029) (lf 8389615707)) (node (node (lf 3557007381) (lf 15301640271) (lf 3557007381) (lf 3557007381)) (lf 7084346957107568115856) (lf 14967070875) (lf 3293455)) (node (lf 1302559) (lf 1548349) (lf 1099008066820260004) (lf 3211601)) (node (lf 95119098552453) (lf 9371810785588751483038) (lf 16040943847) (lf 1835143))) (node (node (node (lf 112711552966797) (lf 17046683700) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486540) (lf 909391) (lf 1711436586065690716)) (node (node (lf 118209782210711) (lf 17047486590) (lf 118209782210711) (lf 118209782210711)) (lf 1387141674136125476) (lf 1135030266232520908) (lf 3293473)) (node (lf 14966579351) (lf 68723839311901) (lf 1108012517094375590) (lf 3408231)) (node (lf 100617059377319) (lf 869299194305118384) (lf 130857723101360) (lf 1597592)))) (node (node (node (node (lf 873787397950718084) (lf 125354795368476) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824393) (lf 1630279) (lf 2023635)) (node (node (lf 1187857) (lf 125356808634426) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 14698569875) (lf 140203773386943)) (node (lf 102814874558611) (lf 9076626847213796245654) (lf 123709890896033) (lf 3391797)) (node (lf 123705863905425) (lf 35738356244535) (lf 1941613) (lf 3539325))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 129204361732267) (lf 12175328519692063703106) (lf 8523800631)) (node (node (lf 1543675923) (lf 1835075) (lf 1543675923) (lf 1543675923)) (lf 11879702697) (lf 1108007568553853078) (lf 3416479)) (node (lf 121506572230797) (lf 94905178115550791936065562) (lf 1876069) (lf 3375425)) (node (lf 29140078338083) (lf 106115691372703) (lf 16980484301) (lf 12214255623))) (node (node (node (lf 92919001325701) (lf 139649520484396) (lf 92919001325701) (lf 92919001325701)) (lf 90671650296583557193433100) (lf 15906513101) (lf 8523833403)) (node (node (lf 83572884127876) (lf 16912449615) (lf 83572884127876) (lf 83572884127876)) (lf 3557187619) (lf 68725718605853) (lf 3211543)) (node (lf 6375612447) (lf 68723839311931) (lf 1099008066820014244) (lf 3211615)) (node (lf 774711505958748292) (lf 11806208975238779502624) (lf 16040911023) (lf 15436144742))) (node (node (node (lf 253969) (lf 13087719478) (lf 253969) (lf 253969)) (lf 3288719399) (lf 1958095) (lf 1711436585126035516)) (node (node (lf 88520954929289) (lf 138553901154406) (lf 88520954929289) (lf 88520954929289)) (lf 1387141674136010772) (lf 1135030266232406172) (lf 3309863)) (node (lf 35736342749213) (lf 68723570745373) (lf 57731273498665) (lf 3285391)) (node (lf 127005875298467) (lf 869298094524989600) (lf 974947) (lf 1835160))))))
set_option maxRecDepth 524288 in
private def p2475657 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98c12f8459022b26b408a4235845e08b40d781e283db02940518057010201fc013802503da0c141818235060e26c41b349a1886610c422d841c86cf015c03f808103da0c0c0528027004a008c02a802106ce209c4d0882f107620cc4d2c2cb091a10d42fd85c30839268602b882f1076264e2de82cb13810d9e19b8828860f08d403f808100ae07b4181830503ca02940518027004a008c02a83671326009401380a3014a01fc040805703da0c1418189a5060e01544d089c38c9e21bc2be848d10e621b42118432938312342fd49bf8c8a12ea4d0c05503ca009401380a3014a01fc040805703da0c1418189a51329264e02a8023005200940138057014602940f2807f010207b41828303046a0d9c4c989a10fd61fcc16189a910020bec39087230d821b0c3cd8771137b1ffc24685fb0b3e17042a688050c060df4272867c934301540118025004e027c02b80a301c6079403f808103da00840528305060608d41b389a11333266419589b9916225e44dc49bb884615da4dcc8a90a7e123421a841d136f11942fd49b5915214fc21a841d08ca17d42ef8911116926661168999115a1f2442582b7136702744d1c10f031a22c24ccc2c31331268602a8023004a009c02b80a303ca01fc04081ed014a0c14181823506ce264c17d87210e4a1b0436286ef0eba14c602a809f01c6044c051807f004a00a4011800300022684298832b115a1f2442581d904520adc04e899b095a04cc265836301ce046c4bec6df0f261b9a298c22b045a07643dc88531346212a1b3c33712fa0dcc1ef825f0e821e64386433786f20bd412f87210f1e1c3a11ac367066e08d429849b1934a20a2298c057010214c403f81ed0606009c0128029000a00044d88828846b020402b8367066e01fc0f68303046a020402b8531004e0094014800500021fb44d8c2fb0e461b0c3b889b292f30b1c168884a846b020402b8367066e14c403f81ed06060794013802500520154002800113620bec4bc82351367152c2a6858b046e1c2435886f90afa07ba11ac36700fe020402b81ed060a02940518005000600043b686bf0e820f7c1ae82349363020402b853100fe009c01480050006000439186c30ee215342c58237135f1c244d6c6b10dbe039a298c005000214bc29881ef046e267437c49998a7e04a411581e3003203840864935858608b219bc36700fe020402b81ed06060c1405280a3004e00940118999134a24d4413883d105e0bec39086c10dde0cdc26d84e5108218c42e383910d1d0cde0998357066e0df441688410cd226ae31885c70d0d24d601280270146029403f808100ae07b41828303133226941b381e500aa24d43f588010fe60b0c4d4c1d9045126961b789a505ea269e4878740926b26641b3807f0102015c0f68303060a079405280a3004e009417d871f0e421afc36087410dde24d44d2c36f07bd24d6071809f00aa24d44d081d910961ee4429832b045a268e15e809d0316043a4d0c8b30656260a49ac1130146027c040807f004a008c02a80050006000449a822904560cac45687c910960adc04e899b02660cdc11ac0e7046a267e36f899d8f261c224cdc8ad1152136c27288b7116218c42e385570abe188c3148535082a114c28484d8926b22cc42c832b05860892376c9350dd926661b3805703ca01544148995932a265e11482c71089265643881d91089264e3f6897992f22646195886492f308b443282c31089045604080050e1204544bc436780fe0004001836701cd263e2468432931b14bc2be854a9317123429549898f1e1dba4c3c8950f8a007a4c2c97f021d260e08788b3034223c24c0c6ed0e1a04cc22c826292ef0684087436780fe020402b81ed060602940518083004e00940118007000a000c36f86b10dce1c243a78977022a046c4bc836700fe020402b81ed060a029405180250046015427181330dda1afc3a083df03ca25f64be87ec92ff20bc0d0883a92fb2194414832b05a208b24bdc2d10bf1045621e8115047125e63a786e7010601fc0038003023608cc21f497786f20bd439086c10dde1c3c099826308b2131c2c5843e83db0014001800101ca07b4371877f0df925d63c886dc92e7023421f86d10f261d3a4b8c6630d0d25be49983e88e630e9c1f146c78d8e1cc24b6c7a30f4125ae2808692836706cc4b4c2ed003d259e299857292cb1e9c4b1c78f0e59258627884eb08a5257e363872692bb1e8c3ca495b89ca19ea4acc19f0139255e364849512ab1e1c307495385a2062c1fe495180e209ea4a7c08d0d7a1b624a6c1c305ed252e03880ba92930dec4a3c1cf05ed2516091801e928706d41044941831e068c04e493f83920bda49ec9150f3524ee362875c92730b7417c41b184f609dc0d88254926f24cc1f149358f321d02499c74112631e643cb492f8c72193a496c4930a4d24ae31c89108ed71dac3bac7a30ee924a6185873f124f1e8c39449258016023435787930da11ace00586b50d65248e39189218f0a1dc248fc2db05f11d1e3638746923b0f041e58396923713a427784529233002c21f86b30f1a1d4248bc45109f9245636087209227196433c49118afa193a487c7990e3d1c5604682b50d9e1e4438a490d8cd619b4229490b8332062404e4909871e066c1fd490783f608b2227c44f003d241627684f508a5) (q (ReplayFast.packedGroup 6 0x211c1f68a3584be08c41aa4a0194620e0c4d14981912225dc44e44cb94020ca426588150f622064406880f13d61c7c35f8741132a0d5c1b8835906da208c408880b0cd2280c51a809d13020d341a78241128928de0b389c2946b08f41a68981873a0f9a265ca01145a132c1b98981108928ce50180c5003e0744120834d13ba05c451749818f7a2602500ca011466203211ac235021d28ce40c87b1102a26541ab837106b20db44118811101619a4518ca03021e04344e189ef82ce031404e801f056e07444f749c3869e0d4c0b589c2940328b43de84cb10ce0d744318a03021a28040874a2f856e0272500c35d10c60ddc43a866906ae21ac070886f018a06345004a2d86de1bb609786ed05fd28ae1c686889453036c00f82ef048e0d3409c8354944f0f2c18e4a25821e04340c2814301b6027400f8247056e07441384a1f8d921e8434b4a1d813a28360fb83c706310bd609782f50ddb245437744cb8dda04ba08ac05709960454414423984be098c2c58238940b120c295497d8cca1d6633384528997132c08a87ec8dd31ebc3fb899507ce0d5c1b88359073a20143f886691409132e0718055099604541b34117902625dc40e4115943e045403f8027004a000c00089eb05f6039416e86e1022e1ad437444cb941a0ca450e8861022a0294051807f09961d6435f874112f9288e2798a21832a262a4bec00300020f9c1cf897c943f1c94362875d0997045403f80250052000c00080e70dbe1ac437381190996131c2564a0d81c6015408a809f004227944e48a1d141908d64e487b110462074246818d13f207b411a809c943b045405280a300fe009c0128003000226541ac897d92fa045a50dc36d06b2212250cc3c3078a027250bc22d035e08ba50ac3b50639284e0fb809c94230dc44024a0f86e22652506c7bd101a043408780db030a007c04e81f1057e08b2505c36d06e22172504c2c703b208ba11ac2bf0469281e0ca810e940b0d3c501c2f105de007a500c353069e270e14c809c934b074c11543038a1612fa08ac11500ae20a44e1882f10660154010883b0606209c4c989a493ff171c2ab49c380ae04544e188288237269c17f4115822a046c3f649fd8b3e17d24fdc5b90aad27e616385c10bf50696290852b02da06924fbc46508c61a124fac1fb0455046e4e1811a93e3170416389c0822b046c08a89c386de02940518027004a265617f89f10e3d1dbe33186848ed7177435146ed8dda0fa20f6c48d086611ec04e82bf0edd04563de81ed01c6027c013802900aa008408a876b13030ca4430863b13860ca412b812910e221bc4c0821d132926060ec8981135127ce2118649097926062de848d0bea10d4219829f0ade10544a1807904e91dae087898110e221ac43389a1083e21bc0c6809d056e08b40fb81f910c21dac439498190d6076411782b7130127c635f874107d126f632985a50cf126d615f809c930302740c6886e8ed718ec2be852f131a1dac2b5411582360294051807f004e00940118003000221141b983e90e821afc3868981022a097a3b7c22d045e0a7c24685f50aa610d2182c6590cf506ce25686050cf504ce2b786aa82370c143f9811b064a1fbc0148025004e1fb44f587230d861dc439086c10f3626d41618133137a2002099c3050fe626d44c987fe82370c143f989b50586008402a8029004a009c04f80e3022607b43f687fb0f5e1fdc116822f035e076440089e3013a04cc3f781fb077e046c1ab83630fe206cc18e861b069d04ce31d82db13d61c74364872906160e741fe818f0ffd046e3d780a300fe009c01280290046000c000880304122634180876f0ee2039436086c30dbe1bbc39186b102660bf437384c705ba046a4f1c9cd03f21fbc4f18802938f12743fe49b5860a1fb418187ea935b1e143ce453183a20adc0f88228860b01540148025004e027c0718113135a0c140f689a3065221ec31d899105b627ac38e86c90e520c2c1ce87c9115a22c4298809d031a05ec28688ae8a63008402a802300520094013809f0146038c4d683051346264409482b70a62086c4f88297116627741ab89c709ca22dc31885c704ea157c23380788a6326b415b8305005200940108055004e027c07189a313220ca443d89eb0e4a1b143ae88b10e421b04377863b04ae14c424689b4936707cc175831e934721943e488ad1366076445989a3013a0adc11689f183f207dc45a89e310f527be0f8822493671f24456822b045e0a444d949ed8c76193a4f5c2db05f50c164d680e3013e009c012802900aa260c18249e98782191c35149e7803e2796204840b0861278e16d852f0afa0bec4e7c9230a95260e161832b045a014411781d91306273a4f0c63b13bf0b6c1854983865608b44bb89cd03f223cc44382db05f61c8c3c289830a5e15f43b8854a93bb09c4139846d00f10c16195830492fb25f407349db877202724ecc1f713a327441de89d78c420c824eac29313a705ac04e49d1877a0c624e7c10f0316272404e49cd857a07dc11649cb8d861c8a4e4c47908f610ca4e3c1330dde1b04390875b05fa271630684ac935b038c02a89ad10960cac4bb885693630af404e49ad81c60154181836793220c1443243078f321db2182c97710dd0c0e05280a300fe009c0128023000600041bc82ff0e421b04377870f0266) (ReplayFast.packedGroup 6 0x1fdc3d78a030ff60d4c1a786e9047a1d0404e86bf07921c7c4f587ee84d7047408f8999013904c61358150822f0d6c451407b81c6015408b807b026226444cd413181c6015409887c90656064c0874367879a0f3c04e421d876e059e16883f48263038c03f8055000600040b3821d0656039c37186b70dfa22c401080550052009404f821d0656009c194887b13d61c8c3618771115e1c74364872905b618ec456835713ca015c04080050002065408480db003e0d9c448813110960dec45b84f30cd2268c1ce868b061607bc4c685b911650d9e456809f00aa0d841b2884b116e13cc35e4233891a148a0b3c055013e038c4f28027004a0084119832906560bfc43d88ad0e3a18ec16d81670d920cd43948367109604c40848381832a22c2098c3891406036c00f81d1048204c41a58353073a188c18581e5037108ce02a80e3043b281c1194167822a038c041807f004e009402a8007000600041c08a07043a0ca419582ff10f6224438e872105b6196436486c10e661e6c19f86790cf6162c27084dd02cd0e061c0832b11610e0607180550467043c0c988b082cf059c073421d822a038c052808300fe009c01280290046015400380030002281c194832b05fe21ec44888b70e3a1c8439282db09e61b2436086c50e661c3c3ae80e7115e1b7c358874f043a0e0434583951096097c131823307ce0cf41ce83af1172118628586450d490f9e3028661095a116421f43818b3e098c2e0884a843b1944331833d075e22e209ac2eb12d101ee08b802100aa0094013809f01460294071813510de008402a8025004e027c05180a501c6045c09a88670f7a1c344318a030a620d5c4358195140e042406d801f00f60dd442281d1048204c41a986230ce219cc0dc8453043a01dc1384131823a04dc098809c80f7008402a8029004a009c04f80a3014a038c08b813510ce1ef40ca810901b6007c38688630a620d5c435812900fe000c00088750cd213cc4d1839d07ce1d0435f876d01ce21b436e86ad0e760e0412b89af1372027408e850d02a2148c230807a937307c41498228935f219c0e988711342263421188729347280c514834f132f047404e470d822e008402a8025004e027c05180a501c604d4386886e926b171c2ab86230a6a2414346470d804201540128027013e028c05280e3022e04d4298835b108a1ef44338195140e042419480db10c2007c31d82e3073e07441f3873f0d921ca418581e5132d14c608b802100aa0094013809f01460294071813510de008402a8023004a009c04f80a3014a038c08b813510ce1ef449a8863140621ac040807f000a000c00081950212036c1f4801f0e821afc38680e710da1b7c3588709047221141c485310482027408e850d06a6186c4bbc625097524d608b802100aa0094013809f014602940718135022a24d443a865912ee266e503886e92ef0ca41f488610e7e0b8c1cf86c90e660cf249ac117004201540128027013e028c05280e3026a04544378195140e13cc19483e910c21cfc171839f0d921ccc19e865f10da21dc372c50b0a4904d64ca835706e20d6409a87c50fc619a402987cb086610c422d87d709e61a24318841c826b0db41b88357026a0ca437289c912ee02744f28935140622344238669047a0d4c08f89998a62007a4bbc11d030a042406d8977111a21fc42386691406007c4c0c24106a525de4f5871f0d7e27943a08a0307ce0e741d38143069d24d64f5871f0d7e27943a08a0307ce0e741d38143069a0d3c123811f003d1b961ac83711436228c44e8899112a0654279810901b6007c44d86bd8a620274286852489970654084423b8242114a0a1c6690cde240a09aca07132a1f5c1b6837106ae043c086818501b6050c11d89e51392280c087810d026a289442e8669138508ee1ac8357112a226450d801f013a074411d8131856e09c208bc11501c60294051809f004e009401180550042132c098811686cf0294040807f004e00940118005000600044f587210d821c3c4d78238822f0154071811682cf1b9421f86bd0ea9045e409832b022d04c6010805500460094013809f0146029407181150996059c194832b132221ec31d82db13d60fb417a871d0e4222441ab837d06f21b2436088b70e521bbc3348131126a0d9c0844935909622a43e48a0305b622b4519834f06a60e7414c830b013a07944cc88b303b2266a1b3c6690656212c45487c9140622b451b809d056e08f44ee81d9137222ca0b3c02100aa008c0128027013e028c05280e3022a132c1b3802100aa008c0128027013e028c05280e3022a132c0b380510f9225dc1bc89350f7125de1f687c500a204bc37786c10e4227ac17e87c105b20ed418c43ed85ba0d8c17a4167804201540118025004e027c05180a501c60454265816706ae0d8c1be837913020fb4456897711a90fb61f6810e876f0edc4ed43ed87da212c0c5809d076e0af41fb43ed93ca04345018a3113de19a445b818b013a08f41db834a82cf008402a802300520094013809f0146029407181150996020403f80050006000409786ef0de21b0436187210e2227ac17e80e505b20b7436f86b10e12260411c810f139227940b3861b07da260e4238a1510950fb64c189a282cf28041f6884702ce28721f6c9c307da283404e818b079228d442543ed90f6))) (q (ReplayFast.packedGroup 6 0xbd6297854884bf194c33c42398f1e1e6a10ec0050d1216bc2df87588367108c4f986290aed04de0b984d70a2d04be34d85fd0d31045632f833a81031804303869680ff152c03dc92305ed015e2f082bf0bf100a60c98380804f0a7c14a822c804b008417e86070c1a19ec256879b00471e3c3ad40218e421c9436086c50f361d740d940078c7e0ebc18640058d16184c347400180ae01ec3f487b5106e20cc08a80e3014a028c04f808300fe009c0128029004601540108007000600044148239108204bc12f8809141e20bc0c98327105618ec4f5871d0e4a1b2436287a10eba042406d80e71072007c36f86e10d621ad43a78761043a140c002835706f60d94413882d14060edc120834d0c4a194433886730cde27cc2298843107e115421f85d10d250016014802500f6015c4148239108201540718023004e028c08a87e9025e097c40480a5141e20bc0c98327105627ac39286c50eba0874000800300fe039c36f86b10e9e1c2441c883b02121c84360879b0e1e1c7436487870e660b6c04f80830102001c09b8827071e001209bc2630b4616a421f40058f6a008441980db003e18ec41b800504ae0bd44168a03076e09044d1834b0ca2047409b809d057219e42cf827685eb196419f833d046e0ebc2c788430c1e191428584950975097e516837d105e0bd419382db1055091e303867a847301ec02b88290fd21ed441b8833022a038c05280a3013e020403f8027004a00a40118055004200140018001025e08e440483ed03260e4c1238327105a20ac16e863b13d61c7439087230e4a1b2436086c30d8a1ca4399870f0ee21d7407388390dc61adc37e825f06c2209c298839d061607bc4c6883d0c62171c343868f0cca241212fc001000601fc014802500ae01ec07187e90326039c36f86b10e9e1c2441c8021013e20cc3da88370726091c4168115014a020c04080270046001c0028339104e098c12f859f0b160f9c19e839d075e210c33189710c8a1a8c1fd861709760a54289809c8673095c298839d06720cf42c882368a631ed441b883b09e6242429282b9092f143404e43ed90521ed441b8833105e0cb409a899506b20db441688270cd20d5c19bc167013a09ae08e83c9069d08e63da8837106628b41f6882f105a0c9c50183b70cd20e1c415834d069e0b6c11883370dba209a097c12f1012281c41d4167847a1982097ca2d1309039611e899680f7059c1ab802700f6009429887f30fda03943f383850fe20b7413582fc81cb059c1ab807b0046009401380a3014a14c43f98115010201fc0028003000204bc1f686ef0de21fc436086c307061c8438887eb13d608e44cf80e485b30af41fa829d0459059e013807b0042009416c88050f5e1fdc3f68167140604d43f887ef06ca27ac135c7210e461c9436086c30d8a1c3c3b8875d092d059e03d87ed004201540118029004a009c04f80a301c6045429887f305b2201437687e70ff61ebc3fb8167064a1fbc4f587210e461c9436086c30d8a1c3c3b8875d092e0dec1b287eb0fe20edc135834f069619c4339823d08a6027403b818702a213c43ff449780f6008402a80230052009401380a50a620b6440287f3010601fc003800300021ffc07387fd0dbe1ab4358874f13261fac13185a30b5210fc10ec49709ba12b20b3c7ed0dda1f9c0b3837b0dd21faa0b3c7ed0dda1f9c3fd87af0ffe066c0b3821d0fe1059e16e865905fa1c743648733067a0e740b346ed8fda0df437642d980f6008c0128027014614c43f981150fda0b641c383930fe20fb43f342d980f6008402a8029004a009c04f85310fda1fcc16c87f70f5e1fec38687e7048e1cec3f842479406091a39dc70d0fce1fec3fb82dd06c21fac17d87230d861dc43fe873b126a1ab2386c7fb0f5e1fdc1b183790fe21fac50183b70cd20d341a786dd847a090436e42d980f600840118025004e028c08a87ed0dda1f9c3d787f70e1a0b64501813505fa1fc43f7871d0e421c8c39286c90d821b0c36287330e1e1dc43ae876c8e1b01ec0108023004a009c04f80a3022a14c43f987ed0dda1f9c3fd87af0fee091c3f882dd05fa1c7439087230e4a1b2436086c30d8a1ccc38787710eba1c3419287ef0edb01ec0108055004600a40128027014a1fec3fb8115010601fc00380030002039c3fe86df0d621d3c39d876d126a1fac131825f0b3e162c4b883e7100e0ebc19e493583b224d23b6c0290ffa009c02a80210d591cee31886ac8e1b01ec3f68055004600a40128027013e038c03d85310fe6008405181150dda1f9c38687f70f5e1fec12387f10dd21cec3f54247876e19a41a6834f023e047400f824701391cee03d80230052009401380a501c60454041807f000e000c00082dd05fa1c7439087250d921b0436287330e1e1d74131825f0b3e162c07387fd0dbe1ac43a783e7067a0e744b88807075e1fbc326831c8dd31ebc3fb82c3045e285c11681d9003e20044f189c70ffa1ba4326864904111c3630886170c62200416886e98ff61ebc50b822d13c602740c387fd07ea0efc0bc82090846130236ec945013914c603d8115014a028c04f8027004a008c02a80210a621fb235ec74f087d1ab63fb88011342263421188028a631fec3d787f7145a1f9c4ca835706e20d641b688050fe21fac334826b0a6119861e3834c8a63) (q (ReplayFast.packedGroup 6 0x20ec0e1872d064e221c4e387210f1e1c3c3cd84db14a619d4222819306f609842d2825d11e1098646a87d70cfa194432c889d070a0fec152853104c20474118835084bb087c41d872d064e221c16d81c3138e1c743d187290c76295412e830f02ca1c7c3cc870309b6294c33a8445032623543eb88d3117e1f542cf85a90b46259c29883fb070a052444e83ad14b2027c04686d90e7a1d5421f84c309ee117405d8a5100aa085252cc09d14af17842f949678c760b6c12e830f01c611140c98a5702f6050409d896707f5295e28988e684bb07940f4825c92cf295c52c81e503d223cc321896694b30a9431d8211061e015407181088e5b136c10f883b14a619d4222819306f60fe41c2872c94af0a942f785dd14a21bb44794a5586161c440f2825d91e6190c12e4a5386f60eec396c89d09ff196427dca450eb909762ee8966843f19d4222819311aa1f5c1bd825709b60cac10f88870c760b6c27d839d07760f0c1e2889d013a1964167806507fe051c08380e3061a1cb4394878f0f461cdc3cd871d067619f412e89c689f70cac33a8445032623543eb86dd07fa0fe415e8147013a13ec07888e689f701ac083444589fe111427d421f86560f0432386dd14a607dc04e80ef03160c741fe83f905d2087c1cd8147020d294e323831b0642189c07980ef0d4a133428a4a518bf617c416885dd107616044794a4f88ba17ea526ca4505f1292e2998a2894930b441fe4a478f8a0272522c721047219ea521c0e30a0212ea520c59b049d28fe31881db0aad28f60e8824104e128ee2ef857294730b4c034822c946f0c5c1164a358ca61a5a519c07103220552518c06b04591b363c686cc945b01ac21a4a298c8617742b84a258c3618442df868493b30c944ec4a1d897a12fc24d8516941f0dc445c4a0d8eaa10fa502c1e506452616297857f0dde26142a44a0185ba0d6417c49d3863e0c7414e89d293df05b4266851d0a2d0c161b2830493c701ac0c98111142e037406d801e93bb181c305867d0ee31dc42a449db80d610c24e5c4230d3215c429c8452938f0b6c37449bb839227aa49cc36512711c164e58704935b0b2415c809c8ee326b43b849b98da202324d7c39d07f9268e0628126933f05cc09346c38d861c124cdc1fb0635266607a831e932f18ec44747518ea210fa4c2c3070e0525f607984bc82df03240b7490581e60c7235fc663119a199447286bf120a25f447b88070906065429549718c7224024b4c6230c26155a4acc0f306520c7248dc07702a920964e783388d7f198c43b88250cd2198c452836301ae0b7447782f90e3e1afc3a088cd11ca25f433286270c4a186c4b488f7100e246c4ac8a050c9e22e40be83e3073a0e7c44780f3063a27cc19489010b02210a4b4c6630c4a23bc4a2880692bb10542aa446d8726064c002846d02a9256648d81a11409251631c863b1202223c49ac0f313e5248e03b827a82df05bc09347978c62188c29a891b0d091db62de86c50ab11dae20c855a8d831c8439186c10d861e6c3b8867d0c0615223aec3610eb91d861c5824504f11d7616e894c8eb306344ac473b81e60c7c085810f006204d2398c5330c9226ea388c64103d20c2a386c09305920f6c1fe46fd8c96193447546f18a92180c33c46ef8afe1bb60f48212843b0874343846312f91ba61bd82f68dbf031426981248dbb0674167832b07f91b260b680b501391b160ee81d5003d1ade28686b581e212ea07dc507031e0f1429386a507f6134c3108647073605ec1aa80fb0032093a358c5dd0c8617e429883c50a1e1aa2356c5d90d350fb601283ec8d3716bc2f84025903a206440a80251036108c324848d085610cc34c869b08a6175c29c85708d37105440f85830fce01ac40446998a0a19de24d84b68b3303bc04e41ed874e0f820dbc95d0e650096410881b103a12342be881f0b02202440c88150f621f9c0358435082a106401286170c52126c24e8453003e16b40e98556804b2074246806b086a106420a881510321ec40db80250c2218c42a881ed0a1a141433b84fd0a5512d63d087a30e3907b624687b1097603c4294806b033e04040f641b78c3a14dc29a801f08a603b428284ba804b2074246806b086a106420a8433103220543d88025036e007c07684b50a1a141425884530b5a155c33b810f0212088c06385f50b3218ba33bc19f136a17ea25ac48d0a4108d62b38694836f074c2ab85ad08a614142904025903a12340358435083210542088433102a1ec426d80250b3e16e42de8553104613f440584cd09a2134c11a801f0cee12d431781b7045604042944677891a01ac21a84190822202c11a84bb0c9a191440788250ca619dc3cb86bf0e822034070837b021205f40d08731102508d607684bb0c421934065880f019a20341bd82db00420be2012c4db103a123403584350832105420888150f62155c0dd81d303b2007c406880b01da08d441184fd06f6133426980250976033431080ca846b01ac40e848d0cea17ec169822304691a3e2d6868b8a6a1552330c5dd03f615ca1f6c3ed10391746331876a87db0fb43274591803203822c7c03700720424259842c8a630b54160809c88ab124404e43ed8702209431a86390c76208440d880f0a161f9c07983e7884612fa1c0c6370c9d0cfe05a829501390ce616e835905ed) (ReplayFast.packedGroup 6 0x25c24bfc2cb0abd1db62ec85b10bed1ca628e81a3128228642f086a68ab30cac1ff44cf9432027415c83fa84cb191428589770d49090e012884b0e5220bc43d89ed0b0622cc2c088b50f9222b4454867504ca090c26784cd115e192421184b684cb1ca4417887b13da160c4598581116a14cc012884b0b7a1f24231845d0ab215540ea861104ca177c1018731115d09962fa85730576080a121c5330b7a13dc229848d0bae17d415d82430032080c2b986110c36155c132859c848716f43b686c50832155c00f8613048616724b5c2fb0eb71c14109472990f612544f645e58ce2114a2b2c073027e280c1a944a581da12ea24ac02510961f2445688a9116222bc3f9806b0bca22d42be89791166123407dc5bd0bf5009626d837b01f6009445488ad0f921fcc45c86530c6e19ec3ca879f0f461d2439487870e4e125443d82db0c9e253417c882f019a129406b88b1115e01ac30788130996179407188b50aca0c3a24ac0fb004a22e426d837b0ca619ec3ca87a30f4218dc3f98495105e193c2c18581115e22cc45a80f309f5125607d802509b61fcc45c837b0ca619ec3cd878f0eb60ca403584db116222bc24680f30c9a28b40868495082203342564495865201ac4568495115e03cc25d89ef021d1cee34b86950a02158c3078495115e03cc25d455988c611a42ac4497863a0c6c0778a12804b19d401280278c6a18dc31d86a911ca23343f2880711de223c4b386ed084603cc2f283270e7612fc0338201092d00961bd825709b625ac40386530cf61e7c3a4872712fe009c3f481c30c9e0bfc01280d703361f9a013c48d09b6194c33d879f0e921c9c3ca87a30f421fec3d787f70cea0b442fc89710b9e13ac26884d30d2a1f9c1ce80d7004e0c9417c82db0fdd009e1fe83f712820e6c14d802706aa018c501497f8ffe25ae33a89670c9e009447386ed04c323cc2c08261065620ea012c37b091a14a423e84cd14ba25c44b581c30b061604266847d091a25c44e5802508a6175c2f885ad0fb625fc474402589b613c427f80250846035c47782ff13c7194c52249cb88fa23ac3ef897f8a1a14c24b8c5f90bf611a42c9845284c3111413087d710760b444f1496b88fa0b4416082d50f6a125c41c49678326068422249178076038238fc17501391bb6324842309fe13dc358c4cf099a12da354c63712e119f6035810e8bcb1924211869909fe10cc4e584530a36123c2f28a53097d13fe231845d085513ee32484230a6615c425f85cf12d5112e1df83bd0139087e322850b0a521174247890d12cd03ee10f84fb09fe03ec246867d08960b6c3f781a10a52142c442467d891a070c41b87e9106625fc48b86a90a51112e33a8257043e13ec07d84ff08960dec52482f70e3a1c7c39087a30f321e3c39487030f36296c24686ed0bf2178433e87e90f5e0cc43f7880312821ac41fe46ed891a0a9448b87e90fde1bb44014a5b88fe11f4441883711ba1a9c358c39d0e21112e32185dd14b6112c358853308f628a2531c9dd0d820bda225c5dd0c86296c358844108f2112c2e685f094b7014402985788d63177435884930a36296a530c2db12990c0e322830294bf20cc4b088089493292452f467d8bb211fc0d084db0cea123448b85290bf6133434f859f08d213f422983fb0cfa0e1432c889494bf1fa43d787fb0b02200c24686b094930684524847f0bb2123448b85290bf61334234845314bb1024205842a949312345244a5b94321a9a524c1a1149211f42944a498bf2245e0d085290a1e14c40268053086513ee10f87f309f61d563e488ad115e1234322850b0d4a14a435082a10eb113fe07d821f14921d54417837b09b6245c1e584ff1121245e10f8a490eaa13ec32386a50a1622ba27dc0fb105e0dec26d86510cde13ec44847558c8e095c33a81a1064e0f041fc87550c4e0c74079891708fe11f4353491784ae19d445e89168eab0f0419381a107f20ff432386a50d46146c28782950eaa02c4088810f028e030c1cd872d0dbe038417483550022093a524c64701f6087c1bd84db0fe61fa41e08a490d4a194433784fb0fe1292628587fc81f7087c12b867501f6191c52487f70fe61ebc3fd83c1064a296c35286270cde243418d84f103ee0e6c4a083f894b7147428783fd13630b3c4d84a49865229540d083c1149129661e883d3013929563e488ad0652191c457806b0a1603cc08784bb033e18b44e94a5381e202724b3ca190d491d56294847d0a1e0274027804d021d1b66294847d0a16143c3e9809c81f7087c12b86750eaa0b4407d81a106560ff41ff83bb0db20e6a07dc48d05a219d43d787fb12ce03ec1e18a51928214a207dc7fb0f5e1fdc168825701f6024c0d183fb0d4e17742ec85fb08d2243422985cd0d4a13ac269862107360d54034824f1286074c11449678ff61fdc354c4cd0bf617e423485d908a503ee07d850f00ae027207dc0fb0d4f1aa430d86a681f70b442f085d9128202741fd80fb122f19bc48684f1073503ee16886a50c8a17ec234845309d603ea3aac21f0fe612343e488ad115e142c02b87590a511cb622389168e1f12342f846d986560b441ff81470db2013c02681068db30b442af832b07fa0f141e1809d00ca04422afc47f08f217e21d6c55f0c2a1562130c443089a13da12ec5e70ae5087e45887ff043e)))) (q (q (ReplayFast.packedGroup 6 0x4fc09a80368473193407b831c826b0b2c09a41b189a213343524135826a136c1a882390ca604d40d8867509b60e0c174894b09fa11a4235827b03761f9c1be80d70cf624f417f4239826a136c11c8351897e1fc211cc1b10cea1104222838305d2252c27e846908d609dc11e823912820fea11cc04f00a21f943238322836319d4220872d088a136c1ce83c1076a1b540d882390f2a194c31b87a30f421a542e784930bf108e61df83bd076a12fc3e241358cea259c193813507f906c625f88a4826b19d44b38327026a11042228351089504d600a804f001a01340708106806f1fcc01b84db004e04fc409837d047219d42208445036220bc11f88b9073204d224ac50b0d5504d63e488a9057604d43ac809d121a143c22e852887330b3401b41b1806e00944bc40378fe600dc41784db004e04fc409837d047e22e409f8239115219d4220872d088a04d448681b108ba11a418ac5e10bed08fe32986370cf61e5445787a301e61e84534864f0b0622ca0d8c66f121a0e6423481b0826b11844574037804e04fc39d82390f9222a433a8441088a1fcc19480370eb2067c0fb8497064204d407f81d7044900de013813f0e7608e43e488a90cea11043968329047e125c17482eb026a0e640eb805f044a07dc18a8255020e00dc138423f804e19d409f844508821cb411f84948e771934457470d821e03cc457449580ca024c19489070bd2125211cc73b027e204c26d823911220b7432c8894847f19d409f844514aa009a11cc39d027e204c1be8675088a009c26d83cb1172194c31b867b0f2a1e8c3d086950b9e08e411f882e847318dc3278583047216f44594495892602ec2f9826f045d08fe31b84950c9d04fe013870d027e0b2c11f490981e612e23e2c899148d08fe484839d071e066c26d823f05ba19641b283050f2a1e7c3d187490e661c9c19e8939022603340a580710f8a1fec3d7844a8f8b0c9c1ff423f876a1fc41da88990f8a112c33a8350827f009c38688ad11522584529814911220d9432c82dd027e1f24278802509b625e416682bb105e0c1404e87950f3e1e8c3a487a10e4e0bdc0e487f3116603bc11f8a698c6e193c2c088af09f622d2529c13f0e770a4c166839d0f9222b401384db14b2027445c83c902f205d4329863711220c1416e87950f4622bc3f987870f42193425c864f0e76294a533c06b022108fe45c8647047d052617483890291159617481498ce209141a6413f94ce1c3445688a912c2009c26d85b1027e0d5c1c4814911220b74182879f0e921c9c17b81bb04ea166c11cc48d0be904fe45688a912c216c43e484db0aca04fc44882390e4108fe486817b8bb21a8a09fc8ad115225842d887c90aca22441b282dd05ee06ec3f9827b04e60654038813f047e166c04e80ef02f6146c2fb4a678e1a009c1ce88ad115225843e484db0b621db445c8a670ca60d5c1c481490cf622443ca879f05ba1e8c3a487330e4e0cec17b8231037609d2533c7c9115a22a426d856511220b7432c8365060a1e543cf87a30e921ccc393833b05ee08c40dd82728edb1db452c4a658fd20724400470d91621f5c165802711620e3c33a870d14bb239c3ff80f300520c9c1fa810f00ce112a52dc241003d294e21188b4949b16f41d64a458ce2164c2cb8a4d0d4529061c28a4114892936310834c8edb124c3b6456592c20914338827707121592520c66f07760e141608531023a0d2c1a7862105de290435149cb83ca08b24c9c9930119265e066810893271b3c3c886f2848716f40ec83ac804f00940138242912b0df406b8a4c8e5303c428684b88c3f11f423c8528897f0c143cf87490e4e0fb406b8938897312e430f84be8dab136c1828895114a0df4224c6530cf50f9e32483e68883110422484fc86a3259c24780670e52133429443318efe1b5210fc33107fd009e10f80270ffd0d2e1a8862706951bb631b8996804f087c013885684c3072442c4027843e09840268067004e19d44b3844505960e3c1fd4261843e215c10f87d70cea11144b382cb05360e3c1fd80278cea1c3450c802711ce1bb433a82610c9d25fe16d8710847308e418240e581ca09da4a5c4d109a60d3a386c441089213da36cc63b11090a6e248894a843f123410f86d912fe0a6c4c982cb09b619d4198870d14a6066c52d89cb100e1fbc32982db1499296e1ab837d06ca0fdc3d883b71021294e16583fd07fe14a40bc838f070613341ed84fd054229462e185f68e1b02440d1870d07060ffa4c9c2cb091a19d44b38529099a25c652e89708e5302ec235807109f90a6e4bf82cb091a17ec2d88729009a01ac14d80d70fee25843f3429b891a17ec2cf85f909b629744b884d109a61334294894105420a6c4c9867f0f3e1fbc3a482db0e4e0be24c9c35706fa0d941a888948e531234165897f0bf2264c394800d0026075c4b88229099a0a7c5284729891a17ec23487289397035c3f3441d88121072394ca5d083a10d236cc48d0cea213c3dc885310aa1fac4b38529099a14342988970843f1b6442787b910a61ca410f88548db3123433a897f0db2272a524c383148b0eec1fd4895912a25844084a2d809e01343d884cb0f5d284e2ee85f8836311ac0d849ef825213f24e5c48d0e52272c294850b11791b6604780970f5e259c36c49cb859612343948529099a) (q (ReplayFast.packedGroup 6 0x1d9421f408d8eca0232005c76500151b563b286f68da71e3437d46d18f1a1b82367c78d0e951af63c986bc847f1e4c11f45e98f2217a2364c7490e0d1b163a487128c1f1e3c30746af8f321aba35dc7990e6902a63b480a88d731e143bc460f8f16183a357c7890c1d10fe3a9843e81531b6c054408d8dae02322f4c6cf01191796369808c80171ae400545178a2e290224bc329092d157e2af89708b1f00bc2c7433785d20cda09ac47702690876204821c8bab18dc4a245ab93ca26822c4c40f0f2d06ce32481b288db13d423645198656254a28bc2cb1491145641b8a5e8a0706844c544c98b6e1d8217ac57d05e9059e1748166800f0b8c00344bf864a27320f7c04903dd120623b85d4884311d42814059808a0162025c04b084111c6238848081cf011c073433f88fe0cfa25ac47d0d9101b6026806c81f3013c07c40fd809e03f224fc2971285081e0288206840b0144102420380a2080a104c0510411125623e8516892711f428c442588fa14520b1c40b084904ee23f85e8826f04ec36f40e588fa04da01bc009006e03940b14479891e0272235c3c107f9058e1f684e5097e262c44e40e581ca0e0c0b183b507f50cc632484230ae1058e01b800902c60cc44c58886888b108c4ed43318ca60b6c10f83ec84cf0cc4046421f89ca22520b1c0e50012292406fc98b11ed00de01b87fb01be03940048163043e0e3c1fd83bf089601c4496815102aa135c4d1421f81be03941c78a5c81bf00dc3fd80370fde00dc072838f043e058c133803701ca0e3c00480df07f508fe357800a81bf0e3c2228a19078a0f0c038815102aa031409380df08a200440eb823e888b0e7416d863b071e149440387f10a02194c2228697096a24e20b1c03701ca0e3c004816307f5099e01b87fe847f09541384163871e058c1db42318462167c1394037801200dc23c847d0a46235201bc0e5006e0e3c19383f50536112a01bc0e5071e00dc1fd41338b0627b201bc009131600240728267047e286401b839d071e221c47b889d05b6194c1b28445127204cc390859f0f1e1e6c33c444586ca0334254814f07330c14089879f067a08ee3a48738826722741b2888705b608ec49c81130e3a053c3d180db0e6604cc19d823104e50b662c1864e84cf0e3c11f832b04ce02740ba867c84cf0cac03582d8847f00dc1ce838f012201c45198151019a036c089812709ae149411dc887113a0b6c32c836512720cf438e813f8f461cca01bc38f076e01c4519803701b6156409f8133910e230441d89ed0d8a160c47840e581ca0e64099823b10261fcc272873b115a1f2405a84bf112222c445782e90eb203cc1488322847704cc07287c9115a22c415d890a816b02d44ea4133873204cc409823b0fe504ce1338891047e0e6412b88b10fe60d940994267915208fc456800907121f24072826702a2110608e813087a70ccc18d42658a6e06e211fc8b1047e03941cc87c9115a0994149800907ae05e4292426587a604c211fc0e507321f2445683c90261039607287f282c701c401b815502a200ec08f80de81cb03944488163005208fa0b1c0e51122058c11fc81309ca12fa0b1c0e5112222c41b2839904ae058c099c13308820c143cf88af0e9203cc3938939019a042c194882f047e099445c444186ca196416e88ab114e137427084a9094224e438e87210f461e3c3c3879b0c1e193c33c85890a8206a621f874d0f221dec2d541338c6a18dc31c88b9115e22d4079850b137e12e4316862502660c8a0b1c0e511220d9432c82dd07321f2445688ab114e1f1c004839d08820c143ca879f0f461d2439987a10e4e0cf419d893905ee044c0d480cd01b20344005814d0d7601c439e8a590ece22e431b8a350992058c2814441873a039444888b10cb20e643e488ad115200242208a59117218dc254893904661c742808a1e8883024c048849307ae1db449685070d3e294422940e581ca0e6417487c9115a00a4409837d09ca1cec45888af033e1d6407983c713a60c8c194829f105e08fc45c866f092903961cc87c9115a22a400480e5102608ee1be84e5001222c445782330a1622e411f882f065201ac38640e5871203941e383c9013a01c422081510b8616c411d43998fe621ec1cc881305b6139444a86510ca622c43aa88b8873300943f942698f462552133c38900ee099c039839882630b3415d809c81cb04c407240e984820d32072c38901d21104072807700e609a41cc40e5871203940a84441871201c4519827701b6037452d439994060d2c1a681210bc904c61c485c30b62114c0908131069503a61c4827b00e203a21a8c671069903a61c4827b04e6248c039823d04820914501809d003e114c08e80db01d2127c065429b80ce0a6a09fc4930a5504d621f85d50e9e1e4c3be4037871205441a28270804b002401240278e321dfc37a4025916200a44c54009804a00dc3f584db004a009c01b884b001204d433a8967064e0fe41cd885505d2212c19383010c9a03cc4c14135876a12fc42440098fd6136c09480090cea259c19383fd07f2051c3dc88530cea259c193853101de042a004c8530f7221443db839d07820ed4225885f1092027c329863705ba0d9418287950f461ccc3d08115067a1a5451a858d050e058c264808d0da21e4c37387090232002411b4037804e) (ReplayFast.packedGroup 6 0xc7a547c1f707a20c6a019c227006608b2546c1d7045d174e31e83a90ba61a52545c0631513076c1174a8788a213e2542c3c3150717843514a818b2604ea53fc06b045d157606e80750299087631885b9043a1a1c311855c8063042c018810e806b00d420e4a7d85d6102a007c00f00320782064c4510b360d4c064812493af0df41b788b693330bb44cc48198a66076c0e9840b0aed1b9e40c86e68633275c18c4a7b8c0a1a4a2bcc649084615e22d0c6690ce621aa229c299053a06e2179c01d05e50c8642381c310550bce00d801308a60bcc3fb42cf8caa168433c42bd86560b3c15e844b013a03bc1904a058ee226f2452c6431149137e26f8a048b33192c2cc45d18cc6294432185d10a620f0c22a48a58bce0f0c3514303860624ac450430394f620b42c1889d11361fc421189ed0c9e21e431b80f30606229253dc7f100d6227444d8a798846263a4fac32913e929de19480ef021d29d6194890682d304440b4810c94e71b4c2f24a718c861742537c5ff05b129b606782f894d714cc3188554830f065c0c34a698bae14e41984a5f8e62226a0c3c1870139297629987310dae0cc24cbc631132d11565098a5108a9296e31886888ab3064c2ac4a55884603cc1814a538a161a82528c5dd0c861a840bc86a2949318e4523c5810c9d290616d82f6943f0b1c2f94a158caa168c33c49df8d2a2594188420d85b61d1c4af86c7041a0f823c3c63f0aee15c40f285cf0f0e277a502c6570cf50836185820d05ed165e018803b045509560eb807304f609c42cb8254940718a430e897c93cb097c1d3893693b70dd41f049d585d6192c0ff8322939b1a343118556936b10a408449a388c610724d0c4b9097a287431681790471196e32d865d12e50f7e1ce83de933b17ec2f8829502751ec60e487b0927f0b6c49f496b85b607a44b549978b721a1c10e86230aa9260e299857692e31afc43347a386be1e8a074c96f0e120bbc074496f85e2047c1a749678c7e035c4b342d385a626d24b3c36f074e1d224b0c2db074e0c324aac2e91429254e24684348d6f18b431086b688f31494295850f08f1254630386948b330c9c225831b063a08042cc4945849606e24a1c2eb05da1022245c2cd091629424a0c96f0cfd1e8e1b888628f3b1e8c2d289210f3a19e23d1c5a50f451b5e14f820282330cec19e858b02321b5c506492d90ae0e3c40e492581ea12744f948e191c223da491c5dd0e1d243630b855491c318d431b86a90dda1f9447288ef0a661234398842303fe15c421986990856175c01a8409082a006a06fc63701bd23562e78692919b108c47348cb884628a2463c8e711e6108c52543a18bb617da0acc3a102b20f8a3bec99d0efa1202462c65906d6256a0acc159067923062ec866b0d4122f6165803685570aac1d483e0915b192c29d81ff0ae522a61af836510c922561d78694910714cc2ab487f80e60102237c07708dd21ae470801d0026006c38447798cce19943fd80130ef1219e31885b90d091e362dc88d90b7e0074009878c90a316e442c484f8c762182419c7350ea120561ce8a048ef31fec33286670ef11fde206840f0c5d1f4e3af84208f9f05740af8696880f11dc23a8692880b101420382688f9720dc3e546cf86b21b3a3e5c013003a006c24f4789915a1e22367ca0107461b3a3e4c9a707c11b9e00986e684c3070c13046cf934e0f8a025c6cf0e6a012c17d85690f8b1ae439147b987520eac2f247b18a5e15fc2a4478b90d61e2a3d1c1c50a911e86441801d0026006c380479991d2071442a47978c8207a42bf852f0ad51db6009876c8f270e443c8c5c100091e3e42985bf08e7004c239478d80361b823c5c01d0036004c37b4789803a006c00986fa8f0f259434a47858e82243c4a6470b897212ec029849b093a0074206400b8b1a002c385823688e7006c00e84728eff108c2b8877b8c5212da3bcc01d00361c1a3b6c01d0036261a373c01d00361b9a1aec35d10160d6c408435d86ba0dcc42447698c7e0c2a3b2c6430bc615c23b0c8f10b0620ea3aac835106224923a9c38900e209c2082c229020a089a110c1e5061e038c084822102151d3e1c489508e9b038c4cb461b876a0e0c193874b07ea0ae44d680ef0c351d2e161832b07e9186e1748319063a186c325834d048208121a8c24106a200723a4c2db0e260be439ec90f0e55136633984d88e770bc4177844c8e73019c24880ba8e6b0b7c17086b28e6718dc35481ff0dbd1c9e08e83c906951c861c182b905920edc04e811d06951c6617783528e270b6c18645758aea18742bc470d84ee09c42d885bd003a004c0f0433787120cda00fc7d7003d1c263f187128e0f1ebc38647018f821c2237dc7c90e0d1bde3de87008deb1f4c37d46eb8fbe1bda373c7b10de91b863ed86ea8dbf1f94373449f8f6a1b82239c7b90dbd114e3e784528817014c205440380a2127a0b1c47b02c5012e23984030095114e3e58452803b007422940138026114a00dc01b08a5007e460801e8e27232c00f470d8fee007a384c87f003d1c1e454801e8e03219c00f46fb917a007a37bc8c7003d1bd640a801e8dd7231400f46e7919a007a370c833003d1b7e427801e889b113400f440b8816007a206c40d003d110e221801e8813102400f440f881e007a36dc73d0e011b5e39e86ea887f))) (q (ReplayFast.packedGroup 6 0x2bae24185209247248c4754ae98c7218d447686d911d6198c2ee848d115a1a6c3508adb0a0e16fc00d80130de92b9608082f695b717742f84ad9879629c20a1c37106b20d44451814305d218ba56bc04f00a612f2569ca590d4a1a8c28985e101392b46027805106312b361ce83e2813717742b940178136005a38fc09b0e3d26c604d89b08b93026c2e4470d81361c32267c09b099d2b0e04d8ac2857b026c15e421d81360872179c09b05e5115604d84549343026c4d041878136061a2e8c09b0ba1265e04d89968b33026c2cc42d381360b4a009c09b0025006e04d801a935b026c4d6470b81361c2a00ec09b0039186e04d861a8897026c22540b5813602d252cc09b14b10d9e04d83669433026c50c45178136145a24bc09b092d04c604d813093a7026c4e94a1d81362872298c09b0a61162604d85888eb3026c3ac49c38136270a19bc09b066d0ede04d83b6813b026c04e490b8136242a562c8ff06e222d21a8c351111905d60bc817509752ade0a5815509a6049a243ca0b116e0dec425405d80ba105c243843493af275c41183711025283e5078902816702cc05c822c93c7278c17b45398a7219c455b4a2f89d6126c26c49c9815e01b24d3c48d0855256642885bd10b924ce174831e920b0d6c472c39f07c1237632682e912b11d2e0c9874a91b30b0c01b48d189ce19fa1fac32703260fd241bcad105fd1da6171830a8d9b25b451a46ab8b0227b230fc0eb063d13060e182fe88ff1934482447d89e60e34002447b80b21b342f244418ef615ea18bc1d715890c461718ad2840718dc488409b88821da446c820b08f6026c23e847f106e239418888dd1452187c32186230c5214ec3558203062e1304468483788821da451e88d88ed311043b4847b08fe291c46e85330ae2192446847fb839208523d8c37104bd110622088368ed311ec31b863911ca292c46e4753856225ca393c2db074e1da2220c44113911c864af833880f701ec2a44719959a1c8a220c06b0ff50d1e0f6893304bd0c462bf892e84ef072403d87b084df21c42c18828802f0e2400b824104de0c4413b8727088109de1888389002e090413783470e4209da1a3c3110712005c120826f0e321d4c05a834703a228bc13c811d15c90d1e00b8719071209bc56c8311068e1d4c05a82a5073a20bc4158131023a052c066882906e20f844c0c9a7123d1d4e12082768e330c441c48017048209bc1a5811d088304c413b434784820e2400b8719068e110238cc3110712090413782778b8609da1a3c017016a0a941ce820b06222b641c48011130209041378adb0ea60d1c0a884f115ad081e148820686230e2400b801113020904137801d0e320474188813104ed0c4600b8011130216c400e43098622180418441018e462454490879b0de103e632581ff0032275418d810101f12b9e004882895cb11a40a84ae18c1617fc1854a43924e25b43208a430d2d2b6600b801113022b8456c8ab895c30e2400b8011130209041378adb04f209dc0e88ae5108204c43938ae095cb19a43a94ae3860e2632570c8fb0266223251ec58307011106220834a86a30dc443d426f802e00444c0838900ee09bc1a84a2f802e28f41628a2e95bf0b6447c4add949221ca56dc1d50b9209e23a9c2ef04820e241a6835302e209bc00b8011130204c43a9870c8b9316d42e44ad791e220ec437888711620dc456b453d94221fb2137c241002e00444c0838905de01dc038801d076e0d9c29e87190ce205c419b83d908a60a84137859c8ea7090400b801113020e2417781d1147a1d4c03b801d0a7a1c64229817101392b662e585b700391c3613b85c30e1917262e4801c95af0f844d3893e95ab1a1c234868895a70ebc3b44247921e24c412382f895a3034c39a468d872a171c333868c93030e2409086730e762602267c38f02a201c42674acf8c4e2a1222fc5f908be17ca566c92105e92b2e48a879b13792b26376864e952f0b7454b4ac78b5e0012562c07304f50a3634b828d0d252b0e1ff83f905aa28620bdc66b02f51c663388718958316b42ab4abf8ce62af6090834e957716bc343471f809a0ffc1fc829301621c7a252c49d0949071e47e83a7111106f60e381bd0d65229632185750ae2188c29d89e9114a080a4c9c5bb0b5a21aa4b0c32706391f164c981828ad715fc2b546418c7e25822b5c52f0c8207a44dd87c50ad52ae62e185b110d52ade12285b10bae167226cc12109b12436314890c956b0cac0328106928b14f44a24ab380a2014c2ba461f88f611fc2ba44798c3e11e2064c67101910956008825481d30e2407447558f661d521a8c2ef06a1274e54889d2939b18c44e64a8f8c8e2a3a529c64514a525f6326897c956318c44fd494585de2512557c53312b926662dd895c8f1f17043c747338e661bb244cc64d1331214e2dc8a6a90a3170442847658a721d92239c85308e51db644c876c8b4319c42d0416380a6058a556c29905421672552c8e500262a92555c1b504092aa62668492954f09141a94aa591ca007400d86de89ab05e426a84948c3b18743088556954716cc3434aa1872613d40024a9f8c5a12da54ec31f02ea0c6a54dc8050fda0dc43f94a818bf62a042fc4a998cde0f2c3514a87888e2a1a54bc37b039e0bf254ac06f02952a4e35186a102f21092548c04f00a2) (q (ReplayFast.packedGroup 6 0xf8c15987c48bcf06140a540a381461f120dac1b50bcd18d615883e88c03013458841b5864606d41a645ff89da053a2fec36d055a0f822f3c323069a0a5c10245e5855a0fa22f1c0dd0ded175615987b88b9305fc0c085e4837b06f42dac83705ed165e505887506ea21122bdc82906e221021adca1b10c60d6c422455d930e1bda03ac4f500ea0552289c7a3115221d2265c6690d0d0a3614681350d25097606d80dd0e1108e606d80dd0de905be3258201078e0c8a074c36f05fd01fe29d8b1680b7016c31c88f30d5218d44018aff0c76222c079850b0972014c569405b8c7618d403f805b047218d412e81fb01d205bc3bd807e84bb03a402d807f0fd2295441c40e980b601fc31d863501d208e636c82390fdd050e08f80ca81d309740fd816f0c6a03a407983290285097602d883a82df016c03f86350ffa20e419481fb02de0f0457e416f80b620e43fe807f115e05bc3fe805b10720ca403f863516662b44077825d00ca241a11cc239105511e636e831f965e1a9211cc42300d611143b2843308b61e84288867683ff03cc087414382860c7a0b7c39d0796226c1ac81fb065201ac4fa822d03760a943e4833881d3016c3f481fb0ffa2c0c03f405b80b6082c03f80e9114a1b62074c47900b601fc31a83c1047201fc02d83c108f20c9c56880e907ba18d447684cb0c4e19bc335866d12c2166418d8af501d605bc0ce81ff088617f43008009043e157440d44cb80b627a403f447980b6082c03f88a50ff903a602d820b00fe22940744337872226aa11cc0f312c2050e31689348203004c00e8b2081d301fc02d866313d1016e03f863b047203a402d88af14aa21ea02dc0e9047201fc31d86370bfa180431a81430202142c02d833708f2223444481c905ee24542ee8a530f362c8c335867b0f42136c575447980fe2954080442981e60f9a19bc6350c6e18ec03f8239028603a4080805b04160cdc44684790642108c52e84290d32172223cc63b00fe17f4300863505ee24543cd86790b3e10a628584230d3212dc3b2890d082a1e8219bc07f00ba040202dc35101e6016a080c07f0c7218044768371020217f4300821f1036065403f83370376070c42a86d90852288427584f115e910a62f187650b6a22b41d684190852102c07580db09950cde2fe860106e21b6403f863505ee24543cd867b09b611e4299833688f3177403f4337956615cc1008478820323a42c181c905ee04042cf8922828703a411c807f0c7618d433181430a161a842f185e7066e013c07987590dca13a427787a0866f142c4df84b90936014c3ac86e509de004c385414381d219d4574807e80b7050c1b8805a81d3239c11c863b110e01fc2118a03145101760798423126a249439883e70eca126c028820103fe144c206809d00ba004a02dc8a913ae121c3f183cb01d20cdc06e805b0322042211cc7fd0ffe17fc11c88010b06082c532857b0ee6152c2088423134d15ee31d87ef0fe601fc300895f05ee0ce45848ad90fe108e629987fd119601fa06fc327164e08044e8407f80fe18dc40388ef0dda03cc3f28635166a1d6410085d5084618a4316857b05420c8a03fc6ed0c6e201c03f832711de03cc3f2810f01be210c59980650895037e31b88070dda01fc19388ef01e6042c066810f00aa1f9430080df0472165c47e858303920bec39186c3042a07944e88b108b2f1bb431b880711de01fc079832701be08e408787e5165508e619383bf0d6e08e206fc637100e23bc37680f30c6a0c9c21189a080ff18dc47788070dda18d406f807f1085037e07987e5065207ec2cb86de80ff18dc47088fd0bfa18042c181c901be283c481807f05ee24543cd84a70cf5037e31b8b35100e23bc37680f30c6e23bc37680df124a29a40d984ef09d2004c3994b358c6e23da4c1c29b066d238631b88e091330ca40fd859713051b7e44c831f05d61b7a4c1c98314fa0c7a599c32903f60c62598c625137d2ade0388ab6960f19b45834b2f8a260272596c2d50bf50af60fd82bd04592cae29987310662019c14f809c8ee31dc433c4b298cde25ba593c19d03160272592c0f312a92c8e33685110d4121fe06e887e93ff18c40ec89fe9643006c3834b1f83220272370c013003600743704b1d87161a1a58dc4150039241e169890684bb07ec1948b15013a18ac12e4ad381e6142c25d862515a62c66246819f0a510a6e1668191053502e62f880b90be5292e52585b910a6109c56d4b1783fe15da58aca9114b2125a4d2c1f3134901fe2ff860100fd2c4e5488a5906360c7410080ef01392c46033809c8b2f017c19481fb06320c7c0198597016a041a587c05f0062043405a803b04492c3615285f4902b0f8440a8210961724c42244b0994221fca583c5110d492c1633186a08ef7142c211877b0aed22a658288a906e22242582cb05116d2c06580836f06b220420a1c6230c261894331866f028622dc4548890960b0d64451498786b2261a581c5dd0af12c06448836310252bfe31c88ea806718ac0fd8577006629f257ec31b0c4e27a257dc1f70139136628884d895f30e341a74a7d85da29f257bc20101392bd6009801b003a1bd2579c01b0026007400f4af18026077a4f4c6d90bba27a2577c01b003a004c37548a5884617744524aed85aa12442af4a538bba294a513c2e9144d) (ReplayFast.packedGroup 6 0x11d623a898082bf057c3e242b38f2a1e7c4b68747056628d2521c33b121706ac0f7434b869608f44858150930326044404a2b802e05540a78073023e1bda4efc11f13be053a510c1e5042127f633d879f0f36257c01182ff05f206ec306855b082212b24fdc5a1157a21aa016c02d0e69277e27584f1126f24dc338801a85670aac1f1815f056508e643688cf11761f444e6881b002e08e24e6c653037a1e7c491499b83ee08642fc85fb0b5e04ea4bbc06b131e043407981628eff19243bf496782c6263a4b2c06b045608bc148895b85a61d64078810e92af043c0fb87588bc7036c2f143e586e6060415883e492470ddc4ad48338b721624558481989ba19ea062c0c506a91aee325899a84b7194c35d8931022a096c33c47878d220f7411a475384fe0a0c4ef40f5893a03d425d46d18b9e27f2135c2e904d603dc4bb4225953a0b4c1124629884622122c3c5cf0be915ce3348a2a8a8b28543a9424792622854123404989ca0122123c90f048e0be426e8832899319a400b87d715e624dc2648073089d08d602087fe812f15143274041808223da040c6530469010602088b1012e020444342f3874e249c4b687270d2a07942b9408191ea239c4378653074e0dc40a6896d146a140404088f3046b032c4f6414d8e3a1e5448f80e589521122065c3a7124e25b411a8726817b0e9c1f1873302b61f3c4b28640808321bc4588097110e0e9c16d8041113a197c1ac89ed11ce02f440e80d712ce0be4071871d124e25b4393869503ca159c36840bd9162025c4438587008222741ac806b11ce27b432f83a7017a23c42be88f3119a19242228a690b561e1c20b8039007a14b43148af312ae12dc276873f01ca0f8c0be814c817b22c444e888711ce02f442b839503b20bca05ec3590c6204a432f82db074e1f5c3ea88d3147e290417c81bb019a02f42dc89fb0c3a18a43158537081e03b425280e501950bce31885b913f627344b4861d0a6a13b427a82f2817b10642dc83ac8083025c44382db1162161c05e88f10082207406b896706de0be407188e70e3a249c39389ed03ca15f4368c1b311e501064588097110e0e9c3ea88d30b0e04a4020885706da073c520871d122a249c3a187130b670f8c0ad873280830e340358923002e1b9400f81d700e61324020841715e604842768152817b01ac44382db11620e9c3ea88d31032239c2d9881d01ae259c22082f901c605f40bf871d122a042449387430e4e0f840f282a504fe08a42e481db0da2038405e80e68b6718c4334838d0286296c27684f515e616cc29a8a210aae074c00f481991620dbc1b6881d10ae248c00b8819003d28fe38e8915027e1d0c0ac8732944314d42d98a3e943b2b2c4a4449582da125250dc2db043d283e0a180170ded2746035810892af0b6c4ab89d09417076c0e9886302861bda23bc47708ea04ba2ffc38d0bfd27ce2d78af28daf180c34a4587916220ec04b8887117e234c36b88f510de083632983a7041a0b6c1b889810f3e1eac2fe867b04be1314327869509c2161c4f4c58303511b5e4ea88e70c62025c41d8a490dae23ca4eac7610c9d261e1a6898706a527461d38a42937f21741af8848937709bc327465b88320eb224cc49901cd07ae16d892704d21c9c0f5865a8f230e543c8498782e204924c0c3a7041a1eac51a49238cd20e3406d82f1023e25bc1a98245047a248c0a5814f00ee13b400d49518b5e1e3a49bc2f1023e2a9c00d48ad83d20c422bfc27f05062544185444186de035c4c083e28397072c456408192da249c21183e701c60202183c57f12fe14bc395890f060e26ec255854a81031924184830d03ca181c04086950a02173c22044d587ce27cc072862d09a9206603088188daf108c32485330dae27ea499c621153d050e06d814280930ddc024478581ae247a024c9370891011e0238049061108361b8820c82870bc407681428bfb0db43c285fc924705ac1ec4907855a276a2ffc1210bfd1b5e2bb8571035e1b5a33bc5c70ced22b6209854a90ff0e9c1d18878828712740a14837839e0bfa04bc09711ed206620c81dd10fd025e43788b1106e239c40c8097103920661b787d70652239c06b80f300d6043c0be86cf113a23741ce80b507c61d0448782ff037608ba04bc64d012d15ce2e78572815f07ec325881913e9025e19480af01b6025a25ac2d304590f5e0358329134a10cc218841913ce250c075810f016e274a18ec32900d603cc087831d063218b43d181f7097612d45454097865203cc05788ad136603742054095809e014404a809715a224cc1eb48e181d6036c086407b8c0e180c03d48cb892210ca456c0f3134120de2ea88f30c961f5c4738925084624d40798a1d097205e40b689d5081a0184084803d086106f63a3895f0379046e1b681c3023617f226ac4d5069d179e08e85e68bab292441d41bd86de17540de82e114d9175615585c907c617541f440af8c9a03cc4d080af106e0432452ca47107120de0308a7c815f1934079810d021602bc4e947e5949220ba0dac2e903691f260e282f48f4718b453e897c8ef716844e1476586da1792399c3e307c2029c15487c48dcb037406d801e830b017c06e86df020e061404e46df80ca064408346d9830a2c7a35bcad115f60c62354c4ed15e519de3348b1c852f0a5c55542b387c2))))) (q (q (q (ReplayFast.packedGroup 6 0x207c0ca863311d203cc03f88f91492145441e407f8c9a29a449a8925084618b4312849b134e01fc3fb841700250546181806302de0f740a88429115218dc348864f07da15f42c186fd0aca21042a6847c8acb0ca404a848d00d6183c37f843312a6238439e803f081511f63da883f104e20e414d80f3084606cc3948af6885318dc0b7864f07da15f42c1882906522ae4436806b131e12cc503415180c618dc0b7869107ba0542013c2b5004e060a0a8c64f0afa160c37e8151065202542144151907e20e4211848d02a22422214c3c714c90c0e0318637002a05bc094830311f6194c1bb8049124605f43ca879f11d225b43a3864d01e6123434a869707c2173c28082a5046612ec2fa849b08d213f2181c3dd08fa10a418188a901ae1f4c367817d147a2ba44208515865219f2214c63710ea218c3298429118911f6174847d06de1f4c3f18a3d10820f1c2f2447d8c6e21d4329892308531e544b686970c9e14042be8ab880c718dc0b788010c9e15f42c187fd10061fa44928423091a10cc4d3807f009a018c2044015874e05bc34880150fde28140e3401587460054181889e802b05bc1ce801505d210a424685e5107a292447c835111d110a60b7801505d218dc1ce848d0bca193c2be8583107e20e41a8c1510851005631b801507460e740b783dd10021fc417483510c9e15f42c187fd10061fa40d2c42314d216d40d24351871a11f455f85bf020213cc563401582de00541d386370d220d440e3888d10c20dc43e9880f09d613c444287a10c9e29a42be888a86a30d440b783a3073a145444f88e911ba03cc246883d149223e40a883e68a2b0e8c181863706a205bc00a839d05d21794521863705d21794327857d0b0609bc41f857b0fa620e4534851486a305bc00a83a707460e741ee88010fe21fbc40287ed153615343e987eb0fce13c40a4416f8c6e1e1a00ac3a707460e7400a88010fb2230c46b88fb1112227c174848d0bca20f443889cd103e0654119883d0746227c1d3888910020e042c088f911d20546079850d084605bc3008432802b0e9c1ce83dd002a05441ab85130bc6165c1b8835113ae15941748195002e27ec12e891a82a300541d38a050c6e0e8c1ce8a3715660e8c0a88849070215f42c188a1105a07ec19482c7146105461ce869105d217944dd87d3070215f42c1883f0f6a209c4048539032a0e2455f898304661f2c3128077126a054408e8492937718dc4dd4a378c6e0e8c1ce8a371567228c17485e514870b644204a378c6e1534327886304de28ae17485e4940b18dc327857d0b06222c415862980d618a44c7401587ba2a6c40283a70fde0e8c3f8839d0fda15343f587d30fce052400b838900ee11bc20b8707002a0d2e08f834a8fa7194c31b80d71246139410f879f0f3618344af802305fe12b42a3864e8a9b16944de81cf0f3e1e6c4af898912920bfc30584ab0a99178e2cb82570a2621d41bb85e2851b101c35e87d30519178e422880d032a005c2f18a2a835b200c0d687e88e17141438549e590b6005c49b86ea92cf211c00b89370e0106962468ab3034924fe2dd83ac8b4716a42d18a0c8f63073c3d844898dd6005c42d446f8912170c23747b18b4a28123b1c53515811d363a6891e8e7b0b4c50b46ff831a29da1e3c32907920f1c1698759013a019451b810e8c8300fc20441ed86e2016c3a0872b0f4a07b41f189e1014e09fc569460f80d6263c19489f512ca058a2f2c32900d6237435d8966868f018420c89528517194c1b8805b074e0b6c520821f0e3a2454493896d0e86278434b86950516057a046c2db074e194c1b8805b0f620d1c4f287950f36029c493896d13c21904565827f0119126649f873d12fd0526174838902922afc08042ab8d921d1c1ba82ad120e1794155839d0756028c510831a835b192c31b87870ffa193c2468925084629a42c1807f08561c1c34c810108362002046c267011a1b8c37f849903de06b430746db85c6249c09f896d0622045434a828b0b1a290c24086db0f0510f632983770092248c0bf81810f2a1e7c4b687470d2a1a5c0f6828304ce02343b18781090210f42104ae991da03cc4024ad98c0210b2532c2e908fe0c6c532883894bf228452f889e95a71f14565c15b0f9e181c1864a4385c6197c5218310957b035c1b7891e8fbb11dc3ee88a10cbe057c34b4ab990da10a4439415f87c60f84053815e8a8b0aa42a2424786f6091a15ec64b057922663258898953f191c55c4a918c9a2a7a346c6310d19012e02d804a8a8b0dd42a242f380b60bca016c4010059266e0fd899a88f3191423c422595220892065c05b01950c76326831c857b0c9415e426b8c9a09aa006c00d161d268632689a08e93016c3a449df8712277a0c2c00d03092ae61948b14956b192c58940338c4200ca07cc2eb01f12ace03488ca926f0e2449b4aab8cd22be254fc32716491a36276868c94fb067455a471380b61c4a33bc6310ced03d632680f482df0ba40b74a6d8c8a2c8a513c647144d01fe325807e92b314fc4ac4a558b822ae24c9c5b91325182630484ac81a3034417082f88b6b13bc52a40f7809e03dc04e402d8b6a00b417c451387ba144a532c1fb11d528ae1c48a2a814701140514a5b844617ea261c4c30841295627481008ef313bc3bc4a5389d21b9a4c0c4f30ae5) (q (ReplayFast.packedGroup 6 0x9c00a816f0b7220cc3f681bb014203a448a874307c20a944e040a1802a05bc2dc858913fe1fac41981bb0fda18c43fc87ad0fce13cc4c088670fe2194416e8a3f0671021e013801502de16e42c486310f5e0f741ce83a3074e1fc43f7866905d2219c2da87fd0c9a18bc558849d121a00fc22781d3035e0f4a013c01502de1ff401387e91492200c324842314d21a644d384150201009e00a80270fd616f40b786370ff21fd440280a1091a1ff4329853f03b20b1c52681510bea10543a385cf07c61a540be87a51262097c22484db09ba138429181a90a0a161408040278c6e009c3fc87f50f5a2014050865301ea1fa415989071492097c2248a150e7e16a426e843f12da0a343c08695010e120207ac16f0c6e1fe43fa87ad100a028424687af01ea055c169815102921fb20a8c6530f3e1eac12f86d10d29052632986370e8e257c1f180f70f4a1f3a07ac16f0c6e009c3fc87ad100a028424687fd0fce0054399874701e9028601387e7100a1fe43fa87ad0c6e00540b7839d07460e9c1d587f10fde05243f581510fd21fb43fe848d01ea257c05080d105621ee406cc1ad01b2073417f40f58ca61ebc3fc87f50f3e1eac12f8449142a060c2cf85a909b6137435e85230ebe062421082d30b0e1a4a050c16f0c6e1eb43fa87f9100a0e8c1d583a9002a009c3f3839d0fe20e9c3f781490fd605443f487ed091a1ff417486530f5e1d1c4af83e901ee05f43e287a5013e02840c180f50a462afc13584f102020b4c04e85ad0bb617ca0dec95f01ed06b63598735037e1ba20a4c7af0712005c0a484f108de01dc20d834b088503de498825f089216a425482ff039a091a07ac48d0c9a0ba43f380f50c26185c56b81830a4612ec27584f1028203dc080824906a9060e28085050a1a1a4c16985cf0be616ec2d6810081eb123432687e70fda0ba40c1852301ea13ac2788147020228b429a86710ec618bc0ed81d30819060e28085050a1a1a4c2e7818303761d8c0808415127d060e362895f04c60bfc2cf80cd0be628b4169415187461fc41d387ef05d20eac01388050ca61fe43fa863707ba082c3f6833303860e042c088030c960aac3cf87ab025f097c2248a150b521374146408194921ff4401853314d226640804027900a194c31b801502de06943ca879f12da1d1c24680810fd616f4013869507c2173c5864027900a06943cd802309ca194c1d387ef004e1fa40ec8a4d08221fb406b89c5043d0206402863702de12340d2879f0e8e1e544b681290ca61fe43d68081009228d434a83e107ca05f40bf85010b9e0a941548095929e148c2fa876708d2130c27e4081900a06943cf895f0e8e194c3fc87f50f5a0eac1d487ed043e03a406882df039a08fc35989b900c7172431a4027841629240d6401582de018c01388011112005440f8095107a020451188fa810302041b888708103200431b88e900d6263c21188f910e202040a64095804e005440f880102de288c013863711ae018c44488c311f608344384015804e018c444801502de0544097887106de0252097c8d711861f640c188fb10e20dbc0de87ab0f0a24543a1812e830718dc524843c82a3009c0318889002a05bc1b9815111f621c43c289150e86078a0a8c653143621c2013c183004e0054031815102de080e51183ec8307009c51e816f03060dbc1b9882913e221120c1c027002a018c51e81510c6e05bc101864f0afa060c246806b13f210cc42d842310a90b96493896d0e8e10a2101c027002a018c51e815102de0b94101848d00d610cc0f18741121e0b9c0e780e885cf21cc211886c83c712340f142e5870215f40c1c83f030620e20f1c3e107c60a940be898b09d2157a0c1c48d0c9229a421187290d3210cc3e586010b7e177c2f8409581ae247c38e8915124e25b43a18428804f078c00a8063147a054431b816f012a009c0c142b584ae165a013c027070215f41b883750a26203442285e310e613ac27885390f15009e31b802703072104327857d08f9009e31b83ed032a009c39f874112da24c451a84490a02136c11940278c6e193c2be865307c20f8c05384b5004e1eac3d286c71262112412f84a10a821abc17282e7056a021c3a9818301ce25d437942b5814e0ad438b871b0da61b540f7818302b60c22013c0a70d2a1f3c1418026896b0f841f180a70c6e26f41548795124e25b4023847715a502561c0857d012a210423ec8ff00d629e44764095834a1e54493896d008e11dc04a442988ee011c31b83e107c606040bf857f0e29078e00a8063147a054431b816f1056193c2be862911150696329892282a305bc3d687f90fde28f40a881a50fce13cc3c887eb0fda0db40e78a410e3a245449387430b661c4a0d2c16f02a21fa431b83dd0252193c2be87fd034a200a0a8c7f90f5a0f7440280950fda07b416d8b09121e24c407282f8812b18dc327857d0879018e0b7815100c60254214883d06521f6c474864d01e601fc4b2848d136625dc4fc803b03c510a63ed8a4911f201fc474409580c6054431b816f0d220f7404a40e981ae03a2181c5af14a504be1f082ad091a0f841f182a502fa262c29484e90a0204bc2e789510bed0256327857d0b061bf404a87b5107e20e403fc9350c2e01fa04ac329012a1234035860f0dfe266c25a415182de018c18181510fb6) (ReplayFast.packedGroup 6 0x5bc0278049017a027c41a806280931234329863702520694024817f0f2a1e7c0be818112da1d1c23b8a350d2a0f8448385010b9e0a0c15287b3012902f631b8829120e1cfc3a0896d126228d422483ed0a02136c0ca8232813f241c08d874109522c2a031c6530c6e1ecc41880f70e821e940a4404f804e05bc00a8347005a0e8c1d583a9009e21fc41687c31126225c43189cd01ee292444d86fd01e61e8c031404f874e05bc013802d009e023643088290f7a21b4040c07f15b9013e0b78027005a0e9c0438081009d021e3e688351102233c03f8a4911b502061d483ab0ca6069410f80d70f3e0b7c170874712be0bfc0e181cd0eaa060431a404f87520eac1d38257005a005402783210f7e21f4415888501ee0ab43a0870314921d9444580a314421cc2027c3a907560e7400a802d004e05bc17480470386013c079864d00c6243c49880e505fd018e0e182ad0e821c0c3b280a31029013e0e182ad07520eac01380150fa222ec07b8a490e821c0c37e88eb0eca14cc3e280a3013e2054108804f01de079451d809c808f0ba41a387b5101220e40ca80f30c9a01fc0a18323093e14dc0d780470b7616b438587ca808f0ba432680f306460a5c2ab83ad0c26185c0da835512fa04e44da402d804e00540b7802d008e02044ac885d058e18dc246806b00c626a42fa898f111a21d40f285cf0ade107c39388ff0e5e258c35c87a70dae15b2040c047005a18dc00a80270a7e05bc246806b00c603d40408087011a211443181d9058e0b8c114815103ca1b1c185408d8ca6082c31b814d0c9e249c06587270db6079452f40878ca618dc3df8879108e0b1c0a888610e8e08ec16e83e107c6056408a821f014e09f43e2408182de009c00a8063005a03d40358953082a263c1a3804704161a441ee8081011a108c04380bd034a1e54172879e817b009c1f68a0f1089021e32986371436053432783ed12da032c51a89e50a0228ba040c06b131e014c4a9841500c60d1c42388850b7a0764163813b084608a414e840304120f6413a8017012201e2023c0470102228c32f87e111be0054013816f00d6018c4c7888d11da108c47f88750c6e193c065871d0e7e1e1405e4081808e21d4023863702de009c035898f01022234476842311fe254c20887e11192237c016864f010e035c3c284410e3a1c940c0817f019624ec3018605095a138c0f5408782de009c035898f008e020444688ed084600544a984150b420d1c3f187e111be00b441181950286279c0e980870e7e1d04493890f0e9a1c4a043c2ef00d61a441ee83e10e660a940ab822903e2100c1ec809d06aa0d3409e8738808f00b404080f5008e060c0a087bb02de00b431b8081004e03d40238183028200540358953082a263c0de8129034a01240bf87950f3e05f40c0896d0e8e021a0dec6370c9e218c17382e3037a1eac3d2874704b60f820dec6530c6e28d434a85d30ace24a40af4183810203d43df887d10f22184329863701ee0b743a087a5043e05261f187cf0e650206013801502de018e194834700d6263c37f89a500a60b4c4f3822d01d6255a023c16f0c6e009c00a802d00c603d4040806b12a610540a481830252011a0c1c16f004e005403180f50292050419a806b131e02341a3869107ba0fb40ca814314161eec37b82ef0a6e114c1ec81570a1a1ccc119874109b62c2a0a4c16f004e0054031806b131e254c246863701ea194c3df887d110a108c445886101ee1d043d283e1146a1a542e982a50b9e057c2fa84e501ae15442a789fc81eb194c31b8407110225b40a68868810305bc01680270c6e0054031865300d6254c4c78415083e014c07a808d0846050404083ed008f0694024817f0f2a1e7c0be8181124e25b43a38047010f28d41f08501055208cc4a784fd0ece130a040c06b12a610541a3848d066a06540a18a0b10e61bdc04382330a0a1434040801d05a61eac3d485ad128a17d436386b903ca173c570856c8283194c31b8a1b05b605342028927008e07b407bc90f01ed0236329820b002a058c3e885610a6621b4145808d029a0bcc0dd859f0c3903d603589530822194c31b87bf10c203d440784e5034a035c10f879b0c1a008c2564063945601ac1e38053131d00b600a802702de0e741d183a700c600b40a4887910920ca42de81d915a228240a08a4d00be250a0a4c16f004e0e8c1d38063005a0e7400a869102921f04423813b858e07642de848d00d625a42fa898f13520a7c2b78759041204ec0b1840300320bbc00b84510e5a0d54119850d024905261ce8a2a82830ca456881d914121874032849680c70e744468a2b114500b61d18063112e00b44314063874e0e740138063005a21841ce88dd10d9018e44088dd119d00b6329816f004e0e8c1d381490752050427281a501ae087c3cf879b0c1a1d1c4af8023095a00b403187b882930e743df8a2b0f8505061d383a3073a009c31b801502de050407a880f11ba206a0a0c87911360ca4568831c81eb0654329848d068e01ac4a9898f082a014c515887d110a050c38080870a4602043d581bd0f49021e17784eb003a19c4125834d02820d52040c5010a0a1434349801d05a6173c2d685f4804f00540b7802706ae14f431885b9000a1de43434027802a05bc0138631010e1fa404080a18cce13a44334087810e))) (q (ReplayFast.packedGroup 6 0x191447541a5914221cc1ac81a5004623cc48088a105e6095c1ee8803144612341cb800509de13a43568aee834b21cc4508359100623cc3ef85af0b7e2bbc0d28023120106962748507034a17842f587590a4d0bce179890110b623cc2e088030fbe0bf43ac870f138223cc3ef81310bde143c29442fd8576295a179c87306b2008a142c8f30c620a12107c8f30c62083c1f882e78b722702172c06b01e607fc4ec8b2682cf0e44334861b02ce2c9a10ec0170fbe0872170c1930656299a0d6c1ad00fd08be035832b045d07be43983570d12053400281ef1142172c1b0885a80c7036c06e8062830f0b741b282f6825b0e1416c8197030e0edc09642d987f20b641ff42df876e027408e8aaa85b30b541db42b383920dec2d2858300f50aae33786190c2203d2154c32b01cd0a5e3228a19063d0a361c9855885170c94168846b0c8e1b745938acf153d0a261c283b507e9098e02f8a88822f07cc08b421d80e201cc03b83b70dd6098c4b741b5872208720b9c3cb0cde0ba4323838d15561a9455f817301e623740da4287891a1ab20b9c17308490a1627784e903de2a8c57742838a521434298420f8b721a1c00284ef03df199c3328aee825b0b041fb412b865203ac17686df153d02a601188eb01422402000c65906be18ec327823b0f3e19e433d8459073e0b8c186830b04fe1cfc3a2813f067a0cec0b080c1098e0a140d5858b0232246435e8973025604b437c8757000207bc1078471015109fe1cf82e30c760c2c186865906be19e433d845911ca0f8c13f820f014e056c38a87c509be151211dc39f05c618ec3a386c7047623941f1830b0676056413f80a7041e29cc48541b7867a06dc33c42378efa08da135c12113c9098e339867115dd084e2d685bb0025028e364874707c2084c10b815d0512028a124c24910c9096e2eb85f284ab03c4084424991621fcc45b80290012262a123c67f012f016c04b407f942a01fc0288750847f016c24d84b70d321444020423989ae267a01cc03908ce10720d3c05b05ba197c134403380661aea0a9c49d01da12f2073c3ff07ee06741db40bf8242054c02180730e7500ae187830b02ca039a005c15f00560ebc0038311022a1a5405f81a7001508d64d889ae8467016c436420d82a221da03dcae500f6182c3b842098cbe2252101c5dd153103d61b380f50d4a05cc1a740b1816207c60498491150107b64e782fc813f191c04f41eb83860b6c0f4875b0dd1078e1c384ca837f0b740e7836105ed06f602d87ec834b141c582418386521ffa0c0c647063628e452c416b80b6198c11a415f87620cec143869482af016c16c409b8c86026a0a8c05b0c9d05363348688829319c44c341418c8e198209ec5a50de1049e336866b0036049a09dc3a50552276a062c2f1018904e604982c504a9046e182893d1271045e0e9822681ef073c52040ab82a602ac0a740f5813a0d9c54140e592e213e42dc89f708ba296c1d640b38bba0b4c05985f8819716bc3c640bd82d60f52034c069085d0286246850b0a51027e1e5831a812b16ec2f840878bb2021c579408f93ee1714535408d913a0e7c44340878b7e13d43b74085904613c447a4081919e22ec3e8897280ff13842d4867e80a3195c40c404f8cd21a1c3448ad513020c0a024c5b90d0d011e3388aa68087054c0a7807700e21dea016c9bf06ea045a011c02d0416008c013801502de1a441ee86310b72028424683470b12265c2fd85f115621554136829505ae023c048819f00ce2c644c5843309261a0425784b30962043c3178943065900b60168023004e00540b781290c620f742dc848d0b1217c42fd89970aae15542e7829504da10441cb81bb054a1234334868509b6010c414886d0f7a01ac111895a808718dc06b80e9132a1c74392817d12da24ec29484ad0a0229ea016c16f004e080c011c02311da00b401188410fc6009c00a816f149223fc324842314d201fc52e86991636269a011c653005a18dc00a816f091a01240118043034a1e543cf896d0e8e28d434a83e10a02173c15285f50b7a209c42a8a490efe216a021c16f004e0054246802d008620a40278301149221b443982e7008e1cc2027c02702de21b443087bd0101011e52e8729086607f4300404382de18dc0138023009200541a3802d008e027c043804f00a211243ca879f056625b43a38043010a1efc3e88a4900fe1f72028c16f004e005429f83ed14920654046889b10f2297c450805100fd013e0b78027004600b400a83470092011c04f8095009d027e329863706020b6c0a68475080a083204ac16f004e012400a8347091a00b41f6809506a2297400b8846808f18dc41a87b31012209c0ca8839008e20b416e808d08921e543cf813f12da1d1c08a8a3507c209f40af408d8c6e136c254823314021404366871c808f050c00b849e804700b4013816f074e02341d38049002a194c016802702de011c27281a5043e035c3cf879b0c1a021c4af8023095a03a420884010376293441387b71399011e1d383a3073a0124013816f002a0d1c0168047013e21fc44d87a301e61934191805100fe2924450409f874e0d1c02783ed012a1924398842300a21a644d3807f082a259a04ac3ed1492050c2444063802e1baa027c855103608e40ca801713be1bd2023c82b008e20b2024c02d004e) (q (ReplayFast.packedGroup 6 0x12ac5714007836a082c3ff83dd0faa234c47b803f11e21d844738281072600a41a38887025a0b7c1fd839d060e0d3418e83f1113a001c1b081df10ae03343c9846d0d510fc633483f1076e040c46542df8ffe0e4c1ee8029068e221c0da88f70faa234c15282cb05aa0b04211885701e20d8444e866905be0fc430c89850b3e078a1b0c0070eb904b63ff83dd00520d1c44387d511a604b41ff889d0596001c0df8856868f0c9c1fc83ff05aa10f2140c20b0ffe00fc3b088e7036a23c447b87d511a6207406b81df0e3a1c8c4908281113a001c443832701e6268418e82fb931a14bc25181a6800f1c744938311000e0bec0f280e303650a063ff81b500b6082c01f876111ce207406b81df0e46248438e892711e21f544698669070e2a4444382db05f60c741f88281046a038c2cf830f0a92079429681ee85030e1c00281e30c32184430b828109fe13e217dc72312421b0c38e8927131a104c0524281899a252c25b839d060e0c720efc9eb05f6221c16e81af9522227201fc20b0c6216e44cb839105020c241a3803f03be239c0d782e6850306d431885b903c6227414082dd05ee265c1c9871d124e23dc47383610d0a2a1c1d1848509f2133421388ad110d109e19380f30c9a2684213890d09750d8631886230cce19944cc8af2836b06ec0e481c311e206d442b43178c622a8a0c2c6a90d1104e60778318825704ac194836105d6007c09c8317056e0614077809c86c30ca40958a8f153e11c40488ab685030d5c1b0836310ae20742e389ab15421a343328af2814b07a416d805b061e25fc0b286ef0ff60a04052847a88eb00641208017130d013602688bc85cb0134172412d809a04b216cc04d05b10b7e02682de8557013415542a9809a0aa214bc04d052d0a2e026828a81eb013407a40bf809a02fa238c04d0db10606026818088df013432040e7809a039a233c04d11b102ce02680b28087013402143d7809a0f5a230c04d164d037e02680de88ab013423c42bd809a0af21d8c04d0761114e02689b0889f0134267444d809a2b0a1aac04d06a90c860268320863f013418f42d3809a0b4a225c04d0e75111602689ac88130134204440f809a103a221c04d0899110602689e6887f0134227440d809a103201bc04d006d10f6026844a816b013405a442f809a29621b3c04d06cd10a60268a18884b013428b4131809a04c219fc04d067d108e0268530884301343ac441b809a270a1dbc04d076d0276026809c880f139433f44058f4603cc193803088070de4260404f8dee0f7438386370d22010400a80230c620d5c1b7804f0ab901a6248806884b717841e186a683e315840f841738ac205ca058c5610161018e12d80628407080c03140338066018a0a0c14100c5026e04d8062816702cc031408f811e018a200ca7500c50fd63bf8062815f02bc03143f189aa018a1f3cab500c5017602e806287cb2ccc03140df81be018a1eccadb00c50f4e5258062878f111403142bd857a018a1d8c89900c5081e2b0820681f303e403143ab87ce018a1d4c93500c50e962bc8062874715844ce435588aa018a198c33100c50d4652e8062869b29a4031434b94e2018a1a3c85300c50cce4fa80628647294403143218ba2018a18fc59900c50c76466806286372abc03143099106018a181ca1300c50bf627d806285e728a403141b38366018a173c73100c507f60fe80628403080403141f983f2018a167c56f00c507d60fa8062850f108c03142858bbe018a141c5d700c509ae29d806283f707ec03142478c86018a11ac64900c508762b08402840b1584102420f8aea018a0f7c57700c507062b88062835b177403141678a66018a0b1c56102c504ce16d8947039e1c62029c5ad0be10136029804d131e1f5a054c39d0e91018e439805b00c620fc327816711d5018e031888b038202a445a88030fbe06b2031c1c10266033447980a9116a018c40181a110e61f7c0a888eb02ce20fc035810f01c603c411a874882cf23cc05488b502ce200c0d087df0b0623e4173848d050507060b380a9116a200c0e088728267059c05488b5100621cc09981c1865620fc0a88583041e23e2099c873015222d40b388f310060684088810b0e3e0e1c45082dd01c604cc279882101ae13bc2748aef00c60be438e892711d603cc4458007050e24020b3c16711fd06b617288ea82cf21cc0548009026723cc40180a90a0622d2031c13300c623fa099c87300b606b441f813303de18c456f413391e602a445a81ad107e0d5c40188730fbe13cc142882111f20de41b1885b1142059c099888a80c70d5c054887300120dec1be836510b6208403188a0835b200c05488b506560d5c47981a110e61f7c1ff83f913620b0c1dc885b06c222820d2c0d10359018e4798803015222d40d08063043a0552054c1a511fe09ac450865910e60b74054821f104102a64798803032a21cc0d283dd158a02a2069c5a50d8227744a640cf859e137c48f8a4101a6033c12381c109ce2462135c873034a0f745628023120219bc0d2887307ba2b1440188f30fbe008c1798900834b21cc0d2830304d620841b782fc84d7216c1c5880311e60654279806302aa053c03b807304d50c0e439836d05fb008c48081a511e619a440187df05e723ac230850b16320d9a0d2c87311420d640d280231202) (ReplayFast.packedGroup 6 0x4d61bd857d0a5e1ec2097c8f1000e0dec41d876114de1e72095c0f311cd043603582bc80b3016400188870ffe239c1438a0305e501663ff8003110e01640798647000e05442c0883b065201ac09589b3144e043444e86e50cb2087c40e405990ae001c097805911e104be1bd85a5039e15f403d405982c6000c44386470ffe0f5c41d80338b020542015c1fb064a0b4451c843d0065000e001883b0056215c09a839d0602001c1bd805b11ce1ffc035805902860594097815b103a129c3c289150f36112447b817b8c8a2c1a0b2c06b086a121457985ad075a1a2c0b281d303b61844020801f065603b42528495021d050e035805b000e104420c841502b62bcc0b288f700820ebc32982d10656227450d8a17103a050c00f4165873a19140bd415b8602001c02d812f103a1e1406b815389ca0082097c06b025e0b4419582e1142e1b92097c49b1162010426c808c80b30e7402d80070cea00241ee80410c8a01640d884f680b3118c22e84348057215c09a88f1000e0dec1ce85a505b625240da89150f3619e450e865102d623da001c20b00061d840a8400390ae04d4001800706f6298448a879b0e3a25b402d88bf118e23dc32983b3025d000e003837b14c21c8c361871d124e070c16d805b11a61f542c081e903d6085418782af054e05942f482670d961b8c02c8003005504d6180800710ae0dec0ad89e103ca04d40a981bb039a065c45881a507c20a94113822900d60cba0d2c00706f6234c45f87d50e82243c49881a4832f27840f282d1044e0cac3ff4153800e215c02d82db02b60c344f0813503ca234c45f87d5138e24543a1879b02a6065c45841b586f61694099419785a21ffc0c2c32b146104d60ad89e103ca0b6c003885706f6016c45f883b14c21c440f3871d122a25b43cd813511ee27540b9c167013504d61bd805b0ca628d434a8a150892097c26284590269056e395890f1262001c42b82db0dd207340ad416b848e06b4351415b800e0dec46988bf0faa06920a9c37b07c20f8c09d8a15014e056c4a7873309be28342d188d0829b207400383b7032e0f7401b886e825b0df420340f786ca244a003c00710dd03d6096818b084503961438152818b16e418440bf835a1a8205cc57d035a0e92043c5c50635018e16885af00c500fe2be8150800f23d400388b1007e20ec05c8087017e239c2cf805b0f0e23dc3ff812b05f21c8c49085c110ae16e42df89f311e229b40e782f5035902fe47a8007007e20ec05c808711621ffc0b5836f06b20db440e889d10ae005c37280be810f22c43ff816b010e1a1c00286110c62239c062836f06b20db440e889d01ea215a043c05b11621e1c47b816b06ae03dc043863111ce031602d88b10f0e23dc0da88f10a5e15f43ff812b05f21c743ba806b0092173c2ec8569083e08fc2d58431082e2bca043c16b00b622c43c388f706ae03dc0da87ff0ede239c09582f900921c742e78775018a23c42be852f0ad2107c11f84ff010e13e2062c8f7009217643ff806b0ede0314558865b075a14dc20789f7094a133457940c591ee01242f085d90ede1ffc0ed81d903a6007c0c2824f094a03b41cb869f099a0314072810c82570b6c16e8887113a0f2c46e40f78c8a239a07ac38b002e13b427a81430256132205cc03f1076016c00388b10f0e23dc3ff88f502d6033406b881d01ea03dc1ca8687000a185430c861109da13d405c8af28257075c00f40b98bb2230405c86a30b3a05e4095829907a903de06b881d00b622c43c388f70ffe05ac42b814d0c2218c447881cf036a03dc39189210956263207bc1cf06da0ce407b889d02e6221a0dac1ad0091053642b80d7103a016c458878711ee05ac0a688f1030b1dbc27a84ed15e614d4343838d1562021c2f981d30b3a0afc126414d81ae20740b58687071a227402d88b10f0e23dc3b784f509da2bcc0e781bf0e46248447384ab131a0d3207fc57d048e012207ac0d7103a033401f883b00b6001c458878711ee23d40b585b911e203fc44e838d0b7e03d40a684ed13e503d6341838d01ea11444f940f595e6048405582aa817f23d41c685b70b9603d45798683017d03fe07f85c110ad03fe2cf805b0f0e23dc0e781bf0e46248417a81ad06960c8c1698355053a0c7410740f58b6e0e542e58184817303d42ec81910d462a4c2ce8143068a092c54a801e807f001c47a805b11621e1c47b803f0c9d012635186a10be602e40bc8367052610bc1ea403f841616041e98760800f23d43ff800710760cac168803f0092221c0da86dd0a320ff435b809d01fe12fa0dac2d1087a01940f88400825b0d1c1fb83bd08c1012619582d1051a2074024803f11ee1e1438e8927025a0e1c44e831103ca28c2096c2d101cf0cac1ff83f708c20a74518404986ae0d8c073889c807f0b44146881d0656016c331803f110e0b6c4738645150a118422a8297089a0e7403283570f0a1c7449389cb061500fe1e0828a80730de441b40078ffe23d400388e70cc61a443228a8508c20a5c16a812d110e077c01c88f10c6225c42dc804907260fac54381b1149e2bca01cc6630c8a2a14230829705aa04b444381b50a7e0c8439c849100ce00e4216841f007d077e16d86630c8a2a1414b82d5036a0ffc1fe8357073a0bdc38e892712fe0c82096c32708d500fe3cb856b0eee)))) (q (q (ReplayFast.packedGroup 6 0x14407b804e849f0dc4436424d80a6064c00184cd15e908361b8802283fb07a404441a5900e06940fe820d0b0223bc0f4c0f305ce0a1c25c820103d10826079832702de043c2028067087a11fa0fec8fd0b0608320d2ca49100e1bb4105864f0b0623f4477808982a60d3411a828704120b9c1a88433082a07f400e86010d62062c044403582a60a1c05f8209032610cc27f8034817f06340c381a480a70a0c029400b848e02fa003c00b000d01560058054814b002c05240a38016028a000c00b000101fe005807e8497002c2d1423b80161c5211cc00b0e65046600581188353002c0d4423180162832113c00b129d087e00587508437033c0c9420f85ee0bfc16e820e83d716e4311863112ba07aa10ac16f032d07ae2dc81eb0cce1994311863100360074237855483d7199c33286230c6207ac00d801d002610242ad420f81ae20420f5c6230c6217142ab404f8f12006c00e8013009d03d600e8af0811703d41a3408982560662040c11b096d002e00580808107056c0c68002810307ac21d8439086e022c044808301020a1c0a9820f086600d42318465032a064c2f885fb026a0cfa108c11b0329083e21d8439086e022c044808303fe0202104c287085507fe14381ef82a610aa0f5c7f9119e0a1c173816706620a7c0f581e9826a07a20f5c287075603c40f4c09d0c02232a05bc197016e0652005c00b10d1079e322811b1181077e07b800483a3054c0ca41cd82a617ea0dbc4330862116c00941b182a606be0ca819302da06340d2c09d0846068e14285f8834305bc0c940d38386034a026c3dd0099057e32f815e833f0f74233415d82ba2b2a059c091016503d619380f4833718fc1044095890a0252001c529000506662938002832f149400141958a42000a0c9c52b0005063e0cf8002831b068c00141898312000a0c5c18d0005061e0c7800283071414001417189d6000a0b7c1a10005059628f800282b7123c0014153891a000a0a6c51d0005050e28d8002826b1434001412f8a1e000a095c5090005049e28380028237142c001411389e2000a07bc4ef0005033e24180028173065400140ab8332000a050c4f30005021e0cd800280bb0a0c34d405189d2000a020c631010d00a611a828703dd002e02d800b1222235a005c033106a000c3fc806b091a254c21981630016238c01488ab05a227042a9822e8053008c1b8836f11be288c40b400b891a015c21080a08007014400188b102de23dc437800b02a2231c3b0400786e204d40a8400380a21ffc014881d0006095c00383dd059624b40c9886f00b601040048247035a10941fd83c50852113c519848b01b6049c11c86a080a3002c2ea40418ffe00a440e8003000e23dc020816f03260132014c86f0ffe001c1be8029110e1e1448a879b01ae1394005883b0006095c46988bf143600840a8867f00a2195422b89e88053035c003805b09ca002c41d811b11ce2274548864f1492010402e8760803f0b1415b809c8017002c40e8007003e227432c886f05ba087a00fc01f1162000c1c182c305521ffa005c7ff0006007c458838f02520b0c00380290e9621bc1ce814d113a19641b282dd00160334372893903a21c7448a813f0f360cec11880f680170b7400383650cb20e74001838f04ae22fc3ea80ab00e210a421e88f7110e002c26d814f022605c40db833d013a167c39b8299122a09cc0dd818680170b741b2865900b60c1408d89e30f2a249c09f896d001502ae16e83650cb205540a584db07310236055841b029d007e4378003058e02343ff83dd000e016c02080b903b229342de8411083229fc19488870256207400b80cf003d04ae1b880df81ae054c55e40cf87121d3c1b38b288173016c1ee87ff008223c406f8329110e033c10d89ed0172239a067c7ff11e2037c1948887000e016c1ee804106e2000c163808d11a622fc3ea812b073a0d9c09781e50536278440e872b121e24c4067412f80d608a2095c7ff11e2023402d83dd008219bc01f816a81bf04bc02d83dd0ffe0104046800303a2075c00f80df110e27b42be824701ca239a06fc0eb144d02363ff812b000e19d406f889d0cb2144c00188d3117e1f54097864f065221bc44381350afa23c4163806b13520794046872b121e24c449c84a90cf504d632c823b00021e7c395867b121e12a449c412f8ffe000c1638a7e811b2274443808d0ed104ae02d886e81bf001c44e87ff07ba000c46988bf0faa06ec0e881d703b2007c43788f100b601040c3871d122a249c3a1879b0c9e01542be8887048e07ec0c1805985da187a02ac27f0c9d000e4378857000e016c1bd8003110e1ffc02c88f70082194c193812b00aa23c409789bd026a1e7c37e83e512be255421e889d14fa033454b40558006221c3ff805900b6010406f818b00aa20ec0358a7680ab1ffc001888700b60164020832710ae23dc09580df077e0c640f2818b000e0dec0e1815b054a043c0858055019a084438282fe81bf215c00187ff00b2221c47b805b00820c9c06f81431076108c0adc12b000e194c02d815b103a0a2444e875d0e3a239c4b68a4905f9056e00384e501ae239c08d81ae81bf000c3ff8059110e016c020832701be20ec17288e681bf2924001888705da1ffc02c805b008204ac19380df063e019c0ff88e68287114c08b8a8b003d) (q (ReplayFast.packedGroup 6 0x85205ac1530cc617ec3fe811b016a09fa0acc5b91002170401685af0b7e04042cf8357004e201c3318127001604cc3f6400185c60e7c1af865900020f8c47280a7027e0cec0ac827d047504fe31d8737027e258c3ca8054842b014410a422580121fb20dec1bd0c9d085607b810083f7046c35341f98b7a00b20b9c15302e507de0b8808483b3054c05f81a103ab133400140418082265c1ab8023115e054c05f824c8357093c01141a98a020ebc34e41a182a606820cdc1d50059062600e80130036102a0c2c1d9005902160c280f70109061643580a10dcd0606097800280af276c1588375142a08e411384df04962344118403f90ca0dd44368057023600fa0b9c0d10005015e3f68173149220a401f81530006015c068417390da0fd40d6803e82c3044c3c5415f859600b208cc1310e19031e14986a2816318c40f5899702a61a142fd85f10142014407b82950f1203443b185d900ba14d4001826d01620b5c04e8059026a058a058c0910162124c46584b1096612bc084862f018e245a08ac391005903fe2d282a880930c8c12381ad0be6108c02440bd83120af2055c665062d027e0fc8184805b02ac05e885d013e211c42286531436202c3f5802d0183002404b40bd805a212c42a8153055e108c016884b0fd605bc0a9819300a2157a055c85510be02ac42e86bf005a212c08d827f010610a2055c845005a212c004811b042a1faa016c02d10be0454011402d815600b4424866f04fe2152055c0c1005a21241b380ab02b6064c0b881130179030642a80c110ba202c1bb802d10921fac011885f0cde046c07f41158182165a07fc27f03ea0d9a060c8450182005442f885902a605442be86ad035a0f6442a8a6d0f1d0306422802d10920a2c334824910be014407b80bd88e6079c42a402d866a0d6c05e87b7109a027c423802d000221741cf82e30c761cfc493830b03ca25b409f83dd01fe217c331800b0182049c4a840ff85c6066c0af81150b1a06ac11b40c1813e211c3318173035a216407f89ec816b02d400140bd813e211c1cf82e3005a1cfc49387b7109a000442e863b061625b419a83dd0c9e15f42b3885110b2066c42f899703020e5a000c63b073e0b8c39f8927061a1d04498813f0cb20d7c000833d0cf219ec0b080c10352131c22c8118805b027c423839f017a0cd401683e302fa008c42f815310aa046c00140bd83ee0a9419a80bd00a203dc050847306ba008c42f89510bb2054c2fb40bd817a217c1458014817b198c0fd8951024e0f7405e885483f70cd41ee8005072e025c3f541f7813e211c19a835b11c907ce2ff80dd089506760ce82d5017506ee0a9800281670fe40dd83f6813f027c05941bb830e108a079c25b052e0662059c7eb01662164425884501e621740f5824910be09ac42a40f3909621143f583710046217c42a80f302362cc413541818c6202843b740b38166055c42241418cde05aa059c827001a1faa04fc7eb0412215204dc12700a20662034c581013501660358288807f008c43b400d807e19340798329001a1e8c02c89d30cf90166032818f021d003601f80590c9a03cc1948031001a063c18989d280b300fc32680f3065211fc31687a3097600c409a818f0d6d00fe1288647021a22bc194828f11d201a4208803f00320bac0f981f7013e226c02c852f0afa08940dd882510d9016601f82eb03e6094419480b2807f01a41288647065200fc02c81f708de08aa01fc1fb10da0a3c01f88e880d309441948141153e0604034816303f5050603582510c5605040b18430851f0944323806b015e058c1eb4251821a22bc477886d04a223a401188af06da0dc41ac885511da19dc44d4251821a22bc47782198a7e00520fbc05f00ca1bd41758a9e83e3017c546411786520bac0f981d304ca045c14782d3058e03bc54e83190c220f243b18250821b01ac194810d0272114c116410d83ee0f0421e82e7043207c408641f785ce07dc230821906520ff209cc3bf02710b9e19482d114fd03460c7818b013901fe49880d100fd0b0e06e82c28493005401182490a7e0d5c1b688510d0d02f6322827f0d4202dc05e81968507184435086a5017b10bc1b382a1017909ae08d81f5085e09fa0fac18f050500a613581f500510b0e0308108849318c400a422f82a6064a0edc1530be1072e1248812825b076c3b540df82de0ff203dc5a500f5035606a84130c12072a03dc1cf00f5025e0a980b90325008633a8021012e22e2010c2e710be008409681bb0392210c161822f100d025e48180df0043025c01040df920604b40e488430376240c1be81510afa151c403806b0666037c44742e7839e169409642e5859e17d2010c37d00b6035c27282ff0042150c327412d86fa04b406b82fe825b24543cd812c85c3169433f40eb80a22a9206cc1530869034606880d8815f0ec407580ae816702cc1f342df82a60172083c0ef020d0af6055809c856f049c00542af830e04d400142ab85a2157a154c36912250a9e23184fc83530e7c17186590e7e1d0409f893106760a9c33d89ed0b1611642be81a8854f0dac26f429d846a0a1c358429b8c6e28d214cc1310bed0a5e0c3818d01390a360c18194851707ac433428982a610ca141c15b00050a061c2808707f509fe322811b0d49099e16985f8811b19cc090808c84bf) (ReplayFast.packedGroup 6 0x5ca05bc0c10cc602da072c0c10cc6049c02880b7832e02dc141876e818316fc05a807581820744028801d0026006c03a86450de9030608d812715e902e602880f715e902ce0a9836d0046008442082ad038602cc1f680e9122a1d0c476811b02e6000c2f0817d07be07ea059c1530172000c08d88ec81030aa401180210f5a1fd440287fd00fe046c3a081d102a6000c0be83e907c60a941ce817b0abd01fe487807e80eb103420580810de9009630c82ef05e2009437b8075004202cc060820d0df5030617882ef004a186405986f707ba0302059c43f088604a438480850ae501d617782f1004a102c37a811b126500960aa802480df05c40b0402f825207da012c0dd01720094017806f070a02cc1fd82c1004a05ca037c86503ce22da017c0b9005e07cc06e838d00ea004c037802101560052037c0b9005e07cc06e838d00ea004c099813a805f0f7401280e5017203743138621007e01bc01081330d49009617480dd0172009409982f10c4e00bc08d812f02d603f4355810900d620e2017c11b11090096017802507ba039401f802100df0f741548022805f02e406e86270c320e340f980751576004a012c0b901ba00941c280b3005e053c08e8280805f02e40128385028600bc037815c81670e1408c83b680df0e1421180b307f6040c1db806f0339057605c82c2805f03740bb85e7005e0422012c86502aa009445b41558c3202842b9413b8c4e1864522868682670d9c1a0811986862a5207fc865001222da072c23700e6037405c81550296134c1a485e7014f046400fc01f03ae085201fc03f10e9017611b822b0231015e02d884e8093108c06f400b8afa012437e800b108208640108203105a03fc3cf895f037e20a2005c1530afa14fc005404982a615f429f882b014e015c005c05d002a008435f80490266002a053c39d074e0e7c01081411059015e420882b00ae0dd42d2863b0e7e1d0449389310cf2193c303830b061a07940d9405790820dd431d853f0f6604ec1f189db02fa029c15280570f2a249c4b6864f0afa054c04b80210ca61a5414d815d0b9e140411385f503321e0c23484810b0a09e204bc1530605015e1ba83e302761fa43d9883101ca015c26d817f012e0fb20d9c0e30afa06cc41c41cf860600820dbc2b7004104ce2df82bc809705bc0e7853f002a016c0d081530012000c26682ab108220c43d98839044603dc01a8209055e0fb43e5857d0a5e20ac21183790b0a16bc16d89eb0bee04cc0f6871d0b9e169c20984a304d2012c32e821e8073073c29f8021002a00e406b837902a622bc0ab882f042201ac0db82db086a15f4297841103d900e601c8020836f01ac1a68235050e00a411f81b680730fb401c82238142025a01cc53f002a22dc15489bd0f3e257c0f180d70071069605c83ec8347064c5548002831708e41f64021900e00840d2884281d710641e3402190ee03ac48181a30172062c06883ed05a6008447e806b02a603640e685f90aa60a7c11441a380d601640a980d90006064c23184cd0abe2a94169813502ee058c0848053046103ae11188fd05960c04564857d00d6054c06c805d01d606540c9816d01a20b4c0d140eb88c603aa014c2350051088e0f5863110ce16e402880f7154a1d8c34781d308de23bc0e680ed057e088c068867c8597201c0d28843001a223a043c08707d90b1e195882881670b1c05940e586ea0b82014c06b0052039422042c9847a0732140c42305010b1e1db818d05b10b16098824d0bf50af609387ca846300f44d1402d846200b208cc119005907c60f8802c85330a64016425788ea00b200fc01f005903d612b80f4809b013401642bb943e00b207dc0fb0059090e121802c8087010c0164047808e00b215cc79100590ac649b802c8553095c2434017802e00b214aca5500590a4e12b879884c3095c130428f888a00b2146c793005900de01b802c826304c40164289946600b2038c071005909fe166802c84fb0aec016427b857200b203ec25700f90916122802c84f3095c2e6407380e600b2120c241005909d613c802c84e709d4016407780ee00b2129c25704a509c6139802c84db09ec016426b84ae0e6a12dc5b1005909462e1802c849b1704016424b871600b20ebc1d7005907760ee802c84930b14016423d858e00b211dc2c9005908e61c7802c846f0e24016419f833e00b2118c1eb066d08ae11e802c842b09c4016421190f6003441741e78172043e00481968187043c061811083c7002404b8812837b0e1c1a7861903c506a62c181bc82b3009c3f9402b8136201c01387f302b21fb40f383870fe21e4c016828b1002073c01587e90eba1c74391892102a6064c17d80bf82a602fa015c09b100e009c3f981590fda1e4c016828b1002073c0f383870fe2016c0df871d0e4625b449080270fe60b4432f8153039a17e42cf85cf05ea02fc015819903521fba0f3c15302b200142df8ac702020a343fe41598136201c0a982150b5e009c3f980f38ffa0abc21185fa817b0b440e6409b8136085405ac1530d59026e33180b50b7e16bc080812701361a2430886a10bd6079a04dc0b50b7e16bc0808127042203cc3f9809b0cc617040ac87ef0c8e1a8435285e1017a2472108c5bf0b5e0404093866302b617ac35086a70c8e10a43f781590fe5079e3fe821103ce))) (q (q (ReplayFast.packedGroup 6 0x29e1e88020814b144401040a18782008204dc5e10041025e2ec8020812706b401040918d3e0082047c247004102363368020811319ac010407f8c8a008203dc647004101ce337802080d30dec03f406586f6034a005c583001501761bd807a80870bbc12b403980d200e2017c23d01f500961938138803f049c0104017800a0dbc1f6837106da0d5c1ee88a9002e284412e802501120174032801f005e010a00fc017023e0474384809d00e608ac00f4065802e0974038806505120644124814b0176048422e886a80bb022450883dd11520dbc1f6837106da0d5c0178025002e09740468289008621ac08e807700ba0272044c3dd11520dbc1f68a11004a0dc41b6801706ae111c2288245008e0ac408e870900e6029a042c0cf136d015632c839f05c604fc482805506761e7c12c872080fb08dc1f6407982360082003c00700fa227c35580790cde0eec0b5407d800e227c02d88b3005a01f4010864f0cde16040b5809704fe0d9a003c20b0fb2230c04288b3000e018c4f6408587ba00240d0880080fb0c0443882db0bfa27b41ce839f038e16040a0889e80f3008401c838080eb01d400288fa80eb2004036c02d002a019e00481a0809f019c0c781108073013c2c0803900da01be105800502a603fc03788af050e07f40ff8433082a10644e4878903060662037c34d115d01b602780210c6e16040368153000a014c43a865300ea07342f8815f0582173c03783ed09ca0dfc224879512da1a4c28081730fd901be03781b080eb054c02985bb0f1607643f6406d8b02013c01c81b10b02002405f815303aa054c029802f000a0a9c0ff88ec80a3054c05f828703fa10cc0c9806d053a2bb2027c5830b0200e403e88b2808300bc1f640398042160c1ee802d004200e402085810416022401340418046093c00288ec8073008401c8041035623b2020c0210b02160c01c804111d100e62c183dd0072013c2c081e90055013e0168020807300842c183dd005a00842c0802303d214f2009c2d30451003e07c82850402094c15140058056001402881a1000a00ac03a80510516004c126800f0041004e0a980130bf500c60a9805900d617e4167822c802700ac009807500420014028828b005a00544328039026204ac0cb401380ea00840028051051600ac068827d001f00b400a803910c9001600980750042001402780cf04be003c016801510ca086c0ca802b02da00e41624005800a0b7a007c005002601d4010828b05be097a002c0750042004c00286310b7207ac3438357004616e4058802a800b01d40098079010a16bc3328013011e1a1c30c800501420b240188245008e0524091800f026209c2018c075004200b42be8031002a2c04432408f80ea0084016857d06ae023c164824b0061023e03a8078810b054c03a80210026013c2df83a280f30084016801500f100c603a8021005a14bc00a889110ca20bc01881c9010a083c38e872312420242042c0a1057101e64328031807200aa016c0151165004e0188013005a15f42c080cb02a6073421182af107100b600980790c6200b40f5808f018a0b7c07a407980f201f601a88e880f3004c0188583006a20e2031c57d0b0220f2009c07900c602f42df801d0026006c20481ff15e901e6018857d019602f2018c0310055011621181cc806301e416f816f00f2024c02281150b5e111c0188153055e000c21185f70bb6027439c858f00f900c603c804b064e04340b7809300ea054c0d1809901de04e408580310b220812025c9ed1109011604985af0cca01d400286870c2a1864022809b07f62ab4015808b01520f6c0bc8172808b012c2d786650d0e001426d80ab01260fb4152842302be00ac0458045014a21b2022c02b01ae0984201871d0e4a1c8c493893b0d86248410b8045014a221447480d50109029630b8611026a1ad2025c0a50156024c1f6883d105202b40af80d700ea0084025802a815b16bc33280a50d0e185c30886190c2a0014049807501360fec55688390056022c054817507b502a604d83fb076e0ee40ad85f70b3603241a98067026e0422052c5af0179026e14b81650741024e0508393158d02460d384a30a9502160e480a505bd01e604d80a900f2021400283f304361e2a042c0f70f1501e605a820b01360214146802d022a057c05080f7003a004c00d81e1083a102c136802b00f202b4049809115b1021604d8675016e0d5c1bc8085000902de054809b018200ac0b780b907d60fbc00281df014202dc3b68739076d02e60b7809b0cea08bc05080f70172006c3b681530b4206f41578124818302d4105802b02de030411780f7003a004c00d80f50dc2103c55840c18a7e02a405a8075004205bc193822f01ee02e43d083af093200d2054c0c1003a004c00d80a903421c1a054c10102de19d404280a10026007400d840b081a1e2c07080d7017225f408581110f42038c078871f00920d5c05440b5816a030607b821b02de00aa05ac7cb05a2073404dc5bf003a004c00d8409081607ba03ac0b5013616fc03a40b7802601f204dc09b02a6031c05b80c0818f0b0418a40c1813a0a5c0c040b78136054c596409b8cc6030405b80f7019e289410d80c701a2026a063c5e1018e17da05bc0b7016a039408d8af4816f02d405b80e90c8a02e2074c663016a039408086a10bc2) (ReplayFast.packedGroup 6 0xc0058007001a1fbc3f687e9014201ec0e285830b4a0dec53184db045e061c14b8423013601b407b80b70fe2022403c82dd04ee003a006c00300160f740b7800d1056028419383fd105200240248129016a17bc0cc400d801a007c0058003004a21841938099009100961598006801b0034005401f8006002c00f809d111a05bc03d80a1064e0ff411d828f04f604640778025040a0bac4b0401f8006002c00f87ef0142015c00587ed07ba012c087401f8016003400f803510c1007e0b783dd003e043a01ac15f00c5007e0b780b500f20a3c1fe83271109000e00580070006027401a81a08007000c0058007003e20a40da80930071007e00380030016007c0428127016e02d421187ed036a0492042c00b02de021200fc00b015603f40c681270846056c00f400d8156108c00640858016049c04c81530846007e117805b0bed000e005801f013a05bc04288ed00fe01e400180c1019e0234044886a810b0274055828f001b05bc055800d01f9007e00583dd003e20a403387e8803f002c0af801e80af05bc14b809b016e012e03c87fc803f29240938124801b056c0fa80790121002e0028085001a002c04087ec8017001c005892b00e50036003800b010a007c0068079047a006e0a98123039900363fe800d003623b200fc23d02a6007c0e6401b80360ddc272804b0afa029a00dc1a5009615f402b801b045d021604287f280e7054c049809904cd008603c807f00e6008405680c0810b01bc00580a30cea01ac0a9809901b2099c1698085012e09e40e640a3800e2194005897902a215f4090405781260aea005c0570fd2015c02e8057105e002c051882b00e320e403c8070814713941bb863b023a029a02bc0570145007e0328295003e0652053c1530126076c2fc859f00360a944a0817d045d015e003858302ae193c31c80e900ad01c60b9809b00e1026604c812a8017002c3f4800b014706a4003409d80562012038c0a7016d017600288408017002c0028153015223b2005c007016201c4005805d10520dd40e282ad01461dcc3cf813c80e306940a981930006016c05a81310532026c3008071013903e6039804281d308cc03c8ab88163078c43240a38e8e028c1f440ad854202b404e406d80e602c40744007900221c400288fb00da001a03ac0f90341001e03a8007001a200203ac0751111048e00d819480eb21c4400800511f601d450d88e90ca201e4010809b02e5037e193808b00920394077895480c70c9c06f403982a6076c00d81ae800f20f4438800511f62004003815100c6048c0a9809303b6006c0c980d1052203dc3118038825b09f4098812b816a05ca03ac0750255001e4388889000a23ec003883c825720040d288e900f206ea021c2ef008502460488192825302dc05a8048824f1aac04941258bf2117c0ad80b88247082c031812182a6073a06bc16f000502e6047809301fa035c05c411f80f2030208dc2f105de1bda086c875021a055c4204119863e18b41d488ec8173024c05c41158c2e1274096840c81d703ac014409f813e1182089c023002e21d2062c05b0179024602d80030bee13340628090806b00144208a49006902a600288b7100a00540d28079000500d6002853f0152024c00a88b7006a23b2054c1db00b7001403280a90036264c02d8015116d016e00d800508d202a4435859301f621044c988fb0b060e04032402d80b620ba00dc065070202a4234800513de006c1ee808702a6157c0018423026a046a00dc153003600540168789115e15f41a640a9822a02a403280db0226133400288b702de06ea08ac0a9099a054c001816f01b6019400280ff02130ddc01140a980ca009c00282251009019600280650136045426684d101b605cc0548109100902a608a84cd000a054c07f80a90005045603285ed02a6157a032c46900ca0084312808d01120462032c06509a204540db411b801221b208ac63902c61ff402c88a480cb054c234859f09b6001408d88ed15ea23a412d8065115e0dd433f879b1312047c133883900161f2408a411f813202d40b987fc80cb11a457a825b023623a400288ed09b603ec41c858300ca21b208ec0630c9d03de03d80a7017102a614b80a901ed046e0a98469003716b41098189003a006c204842a8233062403c807f096d008603c807f00410456002846904f2164c2ca859f09b6023c0108079052623a4531886c81ef053407b829682270054011837303f104262f585ed0b3e136c1bb867f0f3e1d1c3fe810900fe05f456680c08213000c266855e82072104355888c81fb02ac054809c81f7054c4bd40f980d6299c11880d88193035c0db808f019103de04d80b681eb001443a40d7811e188c0468089019306240e0407580ea21c205dc24101ea010a037c005116d016e02d8157116601bc327404380fa090402180c906a5011e063804680c3018406b811080e301c405d40f58c4606e2078c0d701961bea074c09b017101be2c0806e81cb04a413540e182520382071c14f07d9037608983ec81b705c41f6407180e20fb206bc0dd07d903560a283ec81a7051c1f640cb81b60fb203bc07707d9032609083ec818f047c1f640c58d22124a010c6a100410306352802081731a8c01040b78d4e008205ac12f004102c61e68020815b0f3c01040ab878a0082054c3c30041)) (q (ReplayFast.packedGroup 6 0x2003c0070036000c00082b5007e00ec00f80b280030004001802f000e006c00b807300a601f4063800d034a032c02b80e28007001c432802d000e22dc0008033000e006c10588650032012c45781a501e203b44e8400180260004007808d002a025434380d301c2002401e802880030074000802b002100060038003003a004c0668001056a00fc01b801f111a21042c082ad0386002a00fc0030036008c31c802710561ecc41880690e821cac41c805500f201fc416806d02e500760038865005a006c00e80910069007601c80070036000c432887b05b622dc07f8013019a18e400e82a9123e00c438e891501c225b43cd81a502a600cc0cc8653004a112428084a10d26158c134401d8036000c00f809b047a011c082803d043a038413880d504e5004e002801d00260084015c2b500460104015801b004e01c2020c2b50077008c01940218006001c00987e5000e006c19480910df6017c03782bf05a603440834013800e006c00e803f0552004c01b832d0166000c00d80170c72009c41587b3106201a43a0872b009e20e402a8021105900de00b80338036026401982d300b6073201ac01b00d600c42204013800e007401f80ff116e21ec0098035105d004e003801d00621bec01b80130067006c001815300b2065403c81628027000c003801b041621ec16d87c7114e18e402588af00d2069403582550e56088400940318036017c01880d8803b0014008c01f002200cc00e802f8036007c09681cc803b001c04b801700e6008c029824100860d5c339867104ea01dc00e4011800e000c00887e5003608f40238329012207c42044011800a00060018639005e00cc0088a47000600ec04b801f00ba20ac3d98831000220b412082ef009a081c0e6403b800e007c417887b024e076a008c003012e004400f80390226005c03981090236090403e80bb040e09c2019c02f0066007c02440338006127c01986f6805f054c017402b800e00fa00dc003000e00ec01587ed013a02043fe8a4900361fa201dc0070fe500e600180070fc900964978002801725ac001400980760382003c005000600244028007000600260058163001206840a984ff01ae13344f7400b8342054c157805b0089001e01c87fd00f201fc04180fd004a002c3128089096e001c0c440398072194c004808f02a60dfc224879512da010402d80f28083000c31e8195032614040c3842311aa17e201cc4e50011009e01980028013009c01c80030012021c0d0815301ae016c0e68423020605dc193808b01a6042a01cc009010e0cac0358061018611041688a16804f000c0048a49004d00d63558002804f0f740d0815301b60aac5734009900a1fb41ee8009010e08ba003c6230c2600e2001c005000e000c0138051006a010403d805390ea042443240418006009c01a8041002e072a028c06b00e90106042886c806b01040018027006a023a013c00702b2027401380a90fd90126018809f0051000e0028003000f018c04981530092014c0644003800602940038017116e01444764007802e02a401640038156019c001887502121fb400388648007000c05080ad0146029c0168081034a024c117806503b5028e05080a2815b0284055c0a3007e029e049801f03b50286001804100ce01ee00b802c80cf1fb403d886c80af036c0504041814e015c03381a102a6014c020406787ba019a02bc0a701560272028c05700220142055c3dd015300240d840a78fda06840a981d900a6028606e878a811f054c0af801f0bf501ce28980228007029405380a1000601cc3f78805011e082c3f987f50f5a00043f8400380e60284001808f81021fca001c0f90ffa023c0318079050e000c25b40a18fda028443640a78146029605280a7002e056405088ae802f005c01140a790ca00fc013809b003e01ac0a98059047a0b9411440a5817a016c0d840a38126049402482d50171000e08a8002814303ac001405180a2000a04fc1dd0005026e0c28002812f066c00140958516000a048c117000502360f58002810b07a4001405380a6000a03dc1fd000501d6057800280df098c001406382ce000a02bc351000501361328002805f00bc0014049812a000a023c243000500e64cc8002806f074c00140318832000a014c3ad0005007e0fc8002802b16e4001400f8c62000a003c01f10d9000e00380310006003c00a803910ca20bc014804712f200dc0d28158807300e40148087008e062c0af804d07fe0b1c3f640398052011c0c5800502be2104073809c8053001c0188029009200e402380070fd21fb40cf81510afa02fa024c09d0053001c0188039009205bc023804d005220a2024c039000a00a442040398092000c00a803910ca01bc025c65314360842024c1590005006e11e82c90036094412d8183020100a6195816f00e9007e4c883c7005200f400f40478092011c3f6867500060e04003857d04de054c01f81a103b20aaa024c0f5008f011c003837b0a9a000a023c00f0073001c018ca3d0005003e04e8003002a003c00288b710820b441958030806b1bf404580df076a0392012c07f011a0294060401f80d604440b48453013d003e4958006801b0bc40234003800a000a005c07f023d000e0058003001a0314117400d852e026c07d40038016001c001800d013a0434446400d803e) (ReplayFast.packedGroup 0 0x1400180070056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475657 : (runProg 6 (evenMask 217) (s2475657,get4 s2475657 0) p2475657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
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
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h42 h44 h58 h60 h64 h90 h100 h106 h116 h120 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u44 (R u42 Z2226 42) 44) 60)
  have u48 := (R u60 (R u44 (R u42 Z2235 42) 44) 60)
  have u12 := (R u60 (R u44 (R u42 Z2239 42) 44) 60)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3954 u12 12),(R u1 Z3 1),(R u1 Z3 1)⟩,Z961,(R u37 (R u1 Z1666 1) 37),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z305 7),Z4039,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1137 7),(R (R (R Z2032 u36 36) u48 48) u56 56),Z3194⟩,⟨⟨Z578,Z4161,Z578,Z578⟩,Z1341,Z2382,Z3506⟩,⟨Z772,Z1525,(R u60 Z2656 60),Z3824⟩⟩,⟨⟨⟨Z35,Z3975,Z35,Z35⟩,Z1004,(R (R Z1787 u36 36) u43 43),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z336 7),Z4060,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1175 71),(R u44 (R u42 Z2118 42) 44),(R Z3258 u128 128)⟩,⟨Z635,Z1392,(R (R Z2482 u108 108) u128 128),Z3566⟩,⟨Z803,Z1556,Z2758,Z3880⟩⟩,⟨⟨⟨Z87,Z3997,Z87,Z87⟩,Z1054,(R u101 Z1889 101),(R u57 Z3014 57)⟩,⟨⟨(R u1 Z398 1),(R Z4090 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 Z1217 120),Z2222,Z3333⟩,⟨Z688,Z1474,Z2542,Z3615⟩,⟨Z873,Z1586,(R u120 Z2794 120),Z3906⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4017 u90 90),(R u100 Z182 100),(R u100 Z182 100)⟩,Z1098,(R u101 Z1935 101),(R u57 Z3124 57)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4129,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R u57 Z1245 57),(R u42 Z2346 42),Z3425⟩,⟨(R u7 Z716 7),Z1505,Z2594,Z3753⟩,⟨(R Z914 u90 90),(R (R Z1628 u28 28) u64 64),(R u120 Z2841 120),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3960,(R u1 Z15 1),(R u1 Z15 1)⟩,Z969,(R u101 (R u65 Z1692 65) 101),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z315 7),Z4044,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1146 7),(R u120 Z2051 120),(R Z3207 u128 128)⟩,⟨(R Z594 u108 108),(R Z1362 u28 28),Z2412,Z3519⟩,⟨Z788,Z1534,(R u37 Z2706 37),Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3981 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1019 u116 116),(R u100 Z1848 100),(R u121 Z2942 121)⟩,⟨⟨Z360,Z4066,Z360,Z360⟩,Z1184,(R u44 (R u42 Z2130 42) 44),(R Z3262 u128 128)⟩,⟨Z652,Z1428,(R (R Z2486 u108 108) u128 128),Z3572⟩,⟨(R u1 Z817 1),Z1562,Z2773,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4001,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1064,(R u101 Z1895 101),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z424 65),Z4099,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1222,(R u37 Z2291 37),Z3341⟩,⟨Z698,Z1490,(R Z2563 u58 58),Z3620⟩,⟨Z879,Z1591,Z2798,Z3910⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4023 u90 90),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1108,(R u101 Z1939 101),(R u121 Z3138 121)⟩,⟨⟨Z520,(R Z4141 u43 43),Z520,Z520⟩,(R u121 Z1274 121),Z2358,Z3445⟩,⟨(R u71 Z736 71),Z1509,Z2615,Z3763⟩,⟨Z926,(R (R Z1632 u28 28) u64 64),Z2858,(R Z3940 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3964,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z991 u28 28),Z1712,(R u121 Z2930 121)⟩,⟨⟨(R u71 Z320 71),Z4050,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1161 71),(R u120 (R u100 Z2056 100) 120),Z3211⟩,⟨(R Z598 u108 108),(R Z1366 u28 28),Z2420,Z3531⟩,⟨Z795,Z1541,(R u37 Z2720 37),Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3985,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1023,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2977 121)⟩,⟨⟨(R u71 Z366 71),(R Z4072 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1196,Z2213,Z3320⟩,⟨Z674,(R (R Z1444 u90 90) u124 124),(R u57 Z2493 57),Z3579⟩,⟨(R u65 Z843 65),Z1568,(R u120 Z2783 120),Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4006,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1073 u69 69),(R u101 Z1901 101),Z3105⟩,⟨⟨(R u42 Z450 42),(R Z4117 u43 43),(R u42 Z450 42),(R u42 Z450 42)⟩,(R u120 Z1226 120),(R u101 Z2310 101),Z3384⟩,⟨Z702,Z1497,Z2584,Z3665⟩,⟨Z891,Z1597,Z2817,(R Z3923 u43 43)⟩⟩,⟨⟨⟨Z287,(R Z4028 u90 90),Z287,Z287⟩,Z1123,(R u37 (R u7 Z1962 7) 37),(R u121 Z3149 121)⟩,⟨⟨Z526,(R Z4147 u48 48),Z526,Z526⟩,(R u121 Z1280 121),Z2370,Z3455⟩,⟨(R u71 Z745 71),Z1513,(R Z2641 u116 116),Z3780⟩,⟨Z944,Z1643,(R (R u120 (R Z2906 u116 116) 120) u128 128),(R Z3944 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3970,(R u65 Z31 65),(R u65 Z31 65)⟩,Z997,(R u100 Z1754 100),(R u121 Z2934 121)⟩,⟨⟨(R u71 Z330 71),Z4055,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),(R u57 (R u42 Z2074 42) 57),(R Z3235 u64 64)⟩,⟨(R Z621 u5 5),Z1388,Z2434,Z3548⟩,⟨Z799,(R Z1549 u90 90),(R u101 Z2740 101),Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3991 u43 43),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1049 u5 5),(R u37 Z1879 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u71 Z370 71),Z4078,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1210,(R Z2218 u108 108),Z3325⟩,⟨Z684,Z1468,(R u121 Z2525 121),Z3596⟩,⟨Z859,Z1582,(R u120 Z2790 120),Z3902⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4011,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1077,(R u37 Z1913 37),(R u57 Z3112 57)⟩,⟨⟨(R u42 Z460 42),Z4121,(R u42 Z460 42),(R u42 Z460 42)⟩,Z1235,Z2325,Z3390⟩,⟨(R u7 Z707 7),Z1501,(R Z2590 u116 116),Z3708⟩,⟨Z903,Z1604,(R u120 Z2834 120),Z3927⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4034,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1127,(R u101 (R u71 Z1988 71) 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z541,Z4153,Z541,Z541⟩,(R (R Z1311 u28 28) u58 58),(R Z2377 u106 106),Z3500⟩,⟨(R u71 Z751 71),Z1517,(R Z2645 u116 116),Z3789⟩,⟨Z950,(R Z1655 u128 128),(R (R u120 (R Z2910 u116 116) 120) u128 128),(R Z3949 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3955 u12 12),(R u1 Z5 1),(R u1 Z5 1)⟩,Z964,(R u37 (R u1 Z1672 1) 37),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z306 7),Z4040,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1139 7),(R u100 Z2048 100),Z3201⟩,⟨⟨Z580,Z4167,Z580,Z580⟩,Z1355,(R (R Z2404 u43 43) u48 48),Z3509⟩,⟨(R (R Z780 u12 12) u48 48),Z1528,(R u60 Z2662 60),Z3825⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3978,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1007,(R u100 Z1799 100),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z339 7),Z4063,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1177,(R u44 (R u42 Z2119 42) 44),(R Z3259 u128 128)⟩,⟨Z637,Z1393,(R Z2483 u108 108),Z3568⟩,⟨Z804,Z1557,Z2762,Z3881⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,Z1056,(R u101 Z1890 101),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z415 65),Z4091,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1219,Z2276,Z3335⟩,⟨Z689,Z1485,Z2553,Z3616⟩,⟨Z875,Z1588,(R u120 Z2795 120),Z3907⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4018 u90 90),(R u100 Z183 100),(R u100 Z183 100)⟩,Z1102,(R u101 Z1936 101),(R u121 Z3132 121)⟩,⟨⟨Z493,Z4130,Z493,Z493⟩,(R u57 Z1248 57),(R u42 Z2347 42),Z3427⟩,⟨(R u7 Z720 7),Z1506,Z2595,Z3754⟩,⟨(R Z915 u90 90),(R (R Z1629 u28 28) u64 64),Z2843,Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3961,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,(R u101 (R u65 Z1698 65) 101),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z316 7),Z4045,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1148 7),(R u120 Z2053 120),(R Z3208 u128 128)⟩,⟨(R Z595 u108 108),(R Z1363 u28 28),Z2414,Z3524⟩,⟨Z790,Z1535,(R u37 Z2710 37),Z3837⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3982,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1020 u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z362 71),Z4068,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1187,(R u44 (R u42 Z2132 42) 44),Z3263⟩,⟨Z656,Z1437,(R (R Z2487 u108 108) u128 128),Z3574⟩,⟨(R u1 Z823 1),Z1563,(R Z2776 u56 56),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4002,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1067,(R u101 Z1896 101),(R u121 Z3040 121)⟩,⟨⟨Z436,Z4100,Z436,Z436⟩,(R u120 Z1223 120),(R u37 Z2294 37),Z3351⟩,⟨Z699,Z1494,(R Z2565 u58 58),Z3645⟩,⟨Z880,Z1592,Z2799,Z3914⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4024 u90 90),(R u100 Z187 100),(R u100 Z187 100)⟩,Z1112,(R u101 Z1940 101),(R u121 Z3142 121)⟩,⟨⟨Z522,(R Z4142 u43 43),Z522,Z522⟩,(R u121 Z1276 121),Z2359,Z3449⟩,⟨(R u71 Z739 71),Z1510,Z2618,Z3775⟩,⟨Z935,Z1633,(R u120 Z2888 120),(R Z3941 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3965,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z992 u28 28),(R u42 Z1732 42),(R u121 Z2931 121)⟩,⟨⟨(R u71 Z321 71),Z4051,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),(R u120 Z2057 120),(R Z3232 u64 64)⟩,⟨Z599,Z1378,Z2427,Z3534⟩,⟨Z796,Z1542,(R u101 Z2729 101),Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3986,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1032,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩,⟨⟨(R u71 Z367 71),Z4073,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1199,Z2214,Z3321⟩,⟨Z678,(R (R Z1446 u90 90) u124 124),(R u121 Z2516 121),Z3589⟩,⟨(R u65 Z845 65),Z1572,Z2784,Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4007,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1074 u69 69),(R u101 (R Z1904 u69 69) 101),(R u57 Z3106 57)⟩,⟨⟨Z457,(R Z4118 u48 48),Z457,Z457⟩,(R u120 Z1227 120),(R u101 Z2311 101),Z3385⟩,⟨Z703,Z1498,Z2586,Z3668⟩,⟨Z894,Z1598,Z2824,(R Z3924 u43 43)⟩⟩,⟨⟨⟨Z290,(R Z4029 u90 90),Z290,Z290⟩,Z1124,(R u37 (R u7 Z1971 7) 37),(R u121 Z3150 121)⟩,⟨⟨Z529,(R Z4148 u48 48),Z529,Z529⟩,(R Z1282 u90 90),Z2371,Z3469⟩,⟨(R u71 Z746 71),Z1514,(R Z2642 u116 116),Z3783⟩,⟨Z945,Z1644,(R (R u120 (R Z2907 u116 116) 120) u128 128),(R Z3945 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3972 u43 43),(R u65 Z32 65),(R u65 Z32 65)⟩,Z998,Z1757,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z332 71),(R Z4057 u43 43),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1171 71),(R u121 Z2102 121),(R Z3236 u64 64)⟩,⟨(R Z625 u5 5),Z1389,Z2463,Z3550⟩,⟨Z800,(R Z1551 u90 90),(R u101 Z2742 101),Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3992 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1050,(R u37 Z1880 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z386,(R Z4087 u43 43),Z386,Z386⟩,(R u120 Z1212 120),(R Z2219 u108 108),Z3327⟩,⟨Z685,Z1469,(R u121 Z2529 121),Z3598⟩,⟨Z864,Z1583,(R u120 Z2791 120),(R Z3903 u90 90)⟩⟩,⟨⟨⟨Z178,Z4012,Z178,Z178⟩,Z1080,(R u101 Z1932 101),(R u57 Z3116 57)⟩,⟨⟨Z467,Z4122,Z467,Z467⟩,(R u57 Z1239 57),Z2329,Z3397⟩,⟨(R u7 Z710 7),Z1502,(R Z2591 u116 116),Z3710⟩,⟨Z906,Z1605,(R u120 Z2836 120),Z3928⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4035,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,(R u101 (R u71 Z1997 71) 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z543,Z4156,Z543,Z543⟩,(R (R Z1312 u28 28) u58 58),(R Z2378 u106 106),Z3501⟩,⟨Z754,Z1518,Z2646,Z3810⟩,⟨Z952,(R Z1656 u128 128),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R Z3950 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3958 u12 12),(R u1 Z6 1),(R u1 Z6 1)⟩,Z966,(R u37 (R u1 Z1677 1) 37),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z312 7),(R Z4042 u43 43),(R u7 Z312 7),(R u7 Z312 7)⟩,(R u7 Z1141 7),(R u120 (R u100 Z2049 100) 120),(R Z3205 u128 128)⟩,⟨Z586,Z1358,Z2409,Z3512⟩,⟨Z785,Z1529,Z2700,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3979,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1017,Z1817,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z340 7),Z4064,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1182,(R u44 (R u42 Z2121 42) 44),(R Z3260 u128 128)⟩,⟨(R Z647 u69 69),Z1425,(R (R Z2484 u108 108) u128 128),Z3569⟩,⟨Z805,Z1558,Z2771,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3999 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1058,(R u101 Z1891 101),(R u121 Z3037 121)⟩,⟨⟨(R u65 Z418 65),Z4092,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1220,(R u37 Z2278 37),Z3337⟩,⟨Z695,Z1487,Z2554,Z3618⟩,⟨Z877,Z1589,Z2796,Z3908⟩⟩,⟨⟨⟨Z184,(R Z4019 u90 90),Z184,Z184⟩,Z1103,(R u101 Z1937 101),(R u121 Z3136 121)⟩,⟨⟨(R Z514 u12 12),Z4131,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u57 Z1250 57),(R u42 Z2348 42),Z3430⟩,⟨(R u7 Z722 7),Z1507,Z2598,Z3756⟩,⟨Z917,(R Z1630 u64 64),Z2845,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3962 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,Z971,(R u101 (R u65 Z1703 65) 101),(R u57 Z2928 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4048,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1149 7),(R u120 (R u100 Z2054 100) 120),Z3209⟩,⟨(R Z596 u108 108),(R Z1364 u28 28),Z2415,Z3528⟩,⟨Z791,Z1536,(R u37 Z2716 37),Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1021 u116 116),(R (R u100 Z1866 100) u108 108),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z364 71),Z4069,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1193,(R (R u42 Z2142 42) u58 58),Z3318⟩,⟨Z661,(R (R Z1442 u90 90) u124 124),Z2488,Z3575⟩,⟨(R u1 Z827 1),Z1564,(R u120 Z2780 120),(R Z3895 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4003,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1070 u69 69),(R u101 Z1898 101),(R u121 Z3041 121)⟩,⟨⟨Z440,Z4102,Z440,Z440⟩,(R u120 Z1224 120),(R u101 Z2304 101),Z3353⟩,⟨Z700,Z1495,(R Z2566 u58 58),Z3661⟩,⟨Z881,Z1594,Z2804,Z3919⟩⟩,⟨⟨⟨Z188,(R (R Z4026 u43 43) u90 90),Z188,Z188⟩,Z1113,(R u101 Z1941 101),(R u121 Z3143 121)⟩,⟨⟨Z523,(R Z4145 u43 43),Z523,Z523⟩,(R u121 Z1277 121),Z2365,Z3452⟩,⟨(R u71 Z740 71),Z1511,Z2620,Z3776⟩,⟨Z938,Z1635,(R u120 Z2889 120),(R (R Z3942 u12 12) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3967,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z994 u28 28),(R u100 Z1750 100),(R u121 Z2932 121)⟩,⟨⟨(R u71 Z327 71),Z4052,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1165 71),Z2064,(R Z3233 u64 64)⟩,⟨Z609,Z1381,Z2430,Z3545⟩,⟨Z797,Z1546,(R u101 Z2734 101),Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3988,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1044 u5 5),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2999⟩,⟨⟨(R u71 Z368 71),Z4074,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1205 u56 56),Z2216,Z3322⟩,⟨Z679,Z1447,(R u121 Z2519 121),Z3591⟩,⟨(R u65 Z849 65),Z1580,Z2786,Z3900⟩⟩,⟨⟨⟨Z141,(R Z4009 u43 43),Z141,Z141⟩,(R Z1075 u69 69),Z1905,(R u57 Z3110 57)⟩,⟨⟨(R u42 Z458 42),(R Z4119 u48 48),(R u42 Z458 42),(R u42 Z458 42)⟩,(R u120 Z1228 120),(R u101 Z2313 101),Z3386⟩,⟨Z704,Z1499,(R Z2588 u116 116),Z3670⟩,⟨Z897,Z1600,(R Z2829 u56 56),(R Z3925 u48 48)⟩⟩,⟨⟨⟨Z291,(R Z4032 u90 90),Z291,Z291⟩,Z1125,(R u37 (R u7 Z1973 7) 37),Z3158⟩,⟨⟨Z535,(R Z4151 u48 48),Z535,Z535⟩,(R Z1309 u28 28),Z2375,Z3472⟩,⟨(R u71 Z748 71),Z1515,(R Z2643 u116 116),Z3784⟩,⟨Z947,Z1653,(R u120 (R Z2908 u116 116) 120),(R Z3946 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3973 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1001,(R Z1763 u106 106),(R u121 Z2936 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4058 u48 48),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1172 71),(R u121 Z2106 121),Z3237⟩,⟨Z628,Z1390,Z2465,Z3563⟩,⟨Z801,Z1553,Z2748,Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3993,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1051,(R u37 Z1885 37),(R u57 Z3010 57)⟩,⟨⟨Z387,(R Z4088 u43 43),Z387,Z387⟩,Z1213,(R Z2220 u108 108),Z3328⟩,⟨Z686,Z1470,(R u121 Z2532 121),Z3613⟩,⟨Z866,Z1584,(R u120 Z2792 120),(R Z3904 u90 90)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4015,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1083,(R u101 Z1933 101),(R u57 Z3117 57)⟩,⟨⟨Z477,Z4123,Z477,Z477⟩,(R u57 Z1242 57),(R u42 Z2335 42),Z3422⟩,⟨(R u7 Z713 7),Z1503,Z2592,Z3713⟩,⟨Z909,Z1606,(R u120 Z2837 120),Z3929⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4036,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1132 7),(R u101 (R u71 Z1999 71) 101),(R Z3183 u58 58)⟩,⟨⟨Z545,Z4157,Z545,Z545⟩,(R Z1313 u58 58),(R Z2380 u106 106),Z3503⟩,⟨Z758,Z1519,(R u60 Z2649 60),Z3820⟩,⟨Z956,(R Z1657 u128 128),(R u57 Z2919 57),(R (R Z3952 u12 12) u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3959 u12 12),(R u1 Z7 1),(R u1 Z7 1)⟩,Z968,(R u37 (R u1 Z1678 1) 37),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z314 7),(R Z4043 u48 48),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1145 7),(R u100 Z2050 100),(R Z3206 u128 128)⟩,⟨Z593,Z1361,Z2411,Z3515⟩,⟨Z787,Z1530,(R u37 Z2703 37),Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3980,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1018 u116 116),(R u100 Z1845 100),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z342 7),Z4065,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1183,(R u44 (R u42 Z2128 42) 44),(R Z3261 u128 128)⟩,⟨(R Z651 u69 69),Z1426,(R Z2485 u128 128),Z3570⟩,⟨(R u1 Z814 1),Z1560,Z2772,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4000,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1060,(R u101 Z1892 101),(R u121 Z3038 121)⟩,⟨⟨(R u65 Z421 65),Z4094,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u120 Z1221 120),(R u37 Z2285 37),Z3339⟩,⟨Z697,Z1489,Z2557,Z3619⟩,⟨Z878,Z1590,Z2797,Z3909⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4021 u90 90),(R u100 Z185 100),(R u100 Z185 100)⟩,Z1105,(R u101 Z1938 101),(R u121 Z3137 121)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z4140 u43 43) u48 48),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,(R u57 Z1251 57),Z2349,Z3443⟩,⟨(R u71 Z733 71),Z1508,Z2601,Z3757⟩,⟨Z922,(R (R Z1631 u28 28) u64 64),Z2850,(R Z3939 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3963,(R u65 Z21 65),(R u65 Z21 65)⟩,Z977,(R u101 (R u65 Z1704 65) 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z319 71),Z4049,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1158 71),(R u100 Z2055 100),(R Z3210 u128 128)⟩,⟨(R Z597 u108 108),(R Z1365 u28 28),Z2418,Z3530⟩,⟨Z794,Z1540,(R u37 Z2719 37),Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3984,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1022 u116 116),(R (R u100 Z1867 100) u116 116),(R u121 Z2945 121)⟩,⟨⟨(R u71 Z365 71),(R Z4071 u43 43),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1194,Z2207,Z3319⟩,⟨Z673,(R (R Z1443 u90 90) u124 124),(R u57 Z2490 57),Z3577⟩,⟨(R u65 Z840 65),Z1566,(R u120 Z2781 120),(R Z3896 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4004,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1072 u69 69),(R u101 Z1899 101),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z446,(R Z4116 u43 43),Z446,Z446⟩,Z1225,(R u101 Z2307 101),Z3382⟩,⟨Z701,Z1496,Z2573,Z3663⟩,⟨Z882,Z1595,Z2806,Z3920⟩⟩,⟨⟨⟨Z284,(R (R Z4027 u48 48) u90 90),Z284,Z284⟩,Z1121,Z1957,(R u121 Z3144 121)⟩,⟨⟨Z525,(R Z4146 u43 43),Z525,Z525⟩,(R u121 Z1279 121),Z2369,Z3454⟩,⟨(R u71 Z742 71),Z1512,Z2639,Z3778⟩,⟨Z940,Z1637,(R u120 Z2895 120),(R Z3943 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3969,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z996 u28 28),(R u100 Z1751 100),(R u121 Z2933 121)⟩,⟨⟨(R u71 Z328 71),Z4054,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1167 71),(R u57 (R u42 Z2070 42) 57),(R Z3234 u64 64)⟩,⟨(R Z620 u5 5),Z1384,Z2432,Z3547⟩,⟨Z798,(R Z1547 u90 90),(R u101 Z2736 101),Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3989,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1046 u5 5),(R u37 Z1873 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 Z369 71),Z4077,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1209,(R Z2217 u108 108),Z3324⟩,⟨Z683,Z1455,(R u121 Z2523 121),Z3593⟩,⟨(R u65 Z851 65),Z1581,Z2788,Z3901⟩⟩,⟨⟨⟨Z153,(R Z4010 u48 48),Z153,Z153⟩,Z1076,(R u37 Z1911 37),(R u57 Z3111 57)⟩,⟨⟨(R u42 Z459 42),Z4120,(R u42 Z459 42),(R u42 Z459 42)⟩,Z1229,(R u101 Z2317 101),Z3388⟩,⟨Z705,Z1500,(R Z2589 u116 116),Z3690⟩,⟨Z902,Z1603,(R u120 Z2833 120),(R Z3926 u48 48)⟩⟩,⟨⟨⟨Z293,(R Z4033 u90 90),Z293,Z293⟩,Z1126,(R u37 (R u7 Z1974 7) 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z538,(R Z4152 u48 48),Z538,Z538⟩,(R (R Z1310 u28 28) u58 58),(R Z2376 u106 106),Z3473⟩,⟨(R u71 Z749 71),Z1516,(R Z2644 u116 116),Z3786⟩,⟨Z948,(R Z1654 u128 128),(R (R u120 Z2909 120) u128 128),(R Z3947 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3974,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1002,Z1765,(R u121 Z2937 121)⟩,⟨⟨Z334,Z4059,Z334,Z334⟩,(R u71 Z1174 71),(R u121 Z2109 121),Z3257⟩,⟨Z631,Z1391,Z2476,Z3564⟩,⟨Z802,Z1554,Z2753,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3994,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1053,(R u37 (R Z1888 u5 5) 37),(R u57 Z3012 57)⟩,⟨⟨(R u1 Z389 1),(R Z4089 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u120 Z1215 120),(R Z2221 u108 108),Z3331⟩,⟨Z687,Z1472,Z2541,Z3614⟩,⟨Z869,Z1585,(R u120 Z2793 120),Z3905⟩⟩,⟨⟨⟨Z181,Z4016,Z181,Z181⟩,Z1097,(R u101 Z1934 101),(R u57 Z3118 57)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4128,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u57 Z1244 57),Z2339,Z3424⟩,⟨(R u7 Z714 7),Z1504,(R Z2593 u116 116),Z3752⟩,⟨(R Z911 u90 90),(R Z1627 u28 28),(R u120 Z2839 120),Z3930⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4037,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1135 7),(R u101 (R u71 Z2000 71) 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z577,Z4160,Z577,Z577⟩,(R (R Z1314 u28 28) u58 58),(R Z2381 u106 106),Z3505⟩,⟨Z761,Z1520,Z2651,Z3823⟩,⟨Z958,(R Z1658 u128 128),(R u57 Z2920 57),(R (R Z3953 u12 12) u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475657 ok2475657)
